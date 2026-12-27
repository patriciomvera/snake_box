import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
import Mathlib
namespace Q7.Orbit013446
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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 6 z).toNat + (adjacent 36 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 6) +
      (l.filter w.contains).countP (adjacent 36) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 36 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 6, 36, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 6, 36, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 6 (by decide)
  have h2 := bound 36 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit013446
namespace Q7.Orbit013446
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
    (ports : Ports p a b c d e len = [0, 6, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit013446
namespace Cert013446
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
end Cert013446
namespace Cert013446
open Q7.Orbit013446
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 6, 36, 56]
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
end Cert013446
namespace Q7.Orbit013446
open Cert013446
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
end Q7.Orbit013446
namespace Q7.Orbit013446
open Cert013446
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
end Q7.Orbit013446
namespace Q7.Orbit013446
open Cert013446

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 6 36 56 = [0, 1, 3, 4, 4, 6] := by decide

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
end Q7.Orbit013446

namespace Q7.Orbit013446
open Cert013446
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 6, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit013446


open Q7.Orbit013446 Cert013446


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

theorem spliceBase {f : Nat → Bool} {depth n : Nat} {s base : Store4} (hb : Good4 f base) (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth base a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hb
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

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s2442044 : Store4 := (node (node (node (node (node (lf 286725) (lf 29140078370853) (lf 110514274869385) (lf 3326235)) (node (lf 385041) (lf 1044931881915941000) (lf 123709622509781) (lf 13422878792)) (node (lf 117108525670533) (lf 797232803100295312) (lf 59380406452260) (lf 14228488236)) (node (lf 990878240020267148) (lf 11732412989545260630046) (lf 60480387940400) (lf 15302557796))) (node (node (lf 4630683653) (lf 99517413499043) (lf 7315497029) (lf 3350935)) (node (lf 3288604689) (lf 97318390292645) (lf 1728667) (lf 92369177608216)) (node (lf 100615582834835) (lf 12282388627) (lf 127008828350631) (lf 138550545711156)) (node (lf 12819095703) (lf 140200551833759) (lf 15168323762) (lf 138553901154406))) (node (node (lf 1237127) (lf 30239724216359) (lf 1745107) (lf 3244381)) (node (lf 3422724115) (lf 11879702695) (lf 1826911) (lf 94568469331996)) (node (lf 396330512580509704) (lf 531458844581576742) (lf 1941613) (lf 14228602938)) (node (lf 106113677910169) (lf 55530236715013) (lf 2072812) (lf 106113677910169))) (node (node (lf 92919001391241) (lf 8486285992611741450374) (lf 47834326425623) (lf 10201653272)) (node (lf 29138736029701) (lf 35737416605737) (lf 1013431976446263456) (lf 100066832859176)) (node (lf 102815008792731) (lf 105015911276699) (lf 16913375460) (lf 14228717640)) (node (lf 2617548835) (lf 117661167575174) (lf 3350935) (lf 2617548835)))) (node (node (node (lf 1204357) (lf 55528894308389) (lf 8560262142083443769540) (lf 3227941)) (node (lf 9961593105864873607174) (lf 102816082665643) (lf 123709622509721) (lf 1736839)) (node (lf 7822230218758660702340) (lf 3959857203) (lf 1062977070778040484) (lf 138550008840236)) (node (lf 2214846487) (lf 140200686117051) (lf 974947) (lf 15034138710))) (node (node (lf 13221568645) (lf 95119098552453) (lf 647239) (lf 3211591)) (node (lf 10805715085) (lf 8707655931444491223180) (lf 191321264979996) (lf 102264782405656)) (node (lf 118209782161559) (lf 3557179428) (lf 1044962122311188646) (lf 109963377180726)) (node (lf 18144022470681) (lf 4362584112) (lf 7986798679) (lf 18144022470681))) (node (node (lf 22541666164741) (lf 56628540203047) (lf 1728659) (lf 3244383)) (node (lf 10403094675) (lf 12819226795) (lf 15101321375) (lf 105563585773596)) (node (lf 84122774184073) (lf 855784546461073558) (lf 68726792478821) (lf 138550948364346)) (node (lf 106113677893785) (lf 117111478853765) (lf 17114710206) (lf 106113677893785))) (node (node (lf 7379382255801213173892) (lf 26940786647049) (lf 4353854988144777674774) (lf 11275395112)) (node (lf 99516071190675) (lf 3288702993) (lf 6778806307) (lf 14228455464)) (node (lf 102815008776339) (lf 104466155389082) (lf 7449960551) (lf 126457259802696)) (node (lf 11476967587) (lf 44535120453701) (lf 3178765) (lf 11476967587)))) (node (node (node (lf 1335443) (lf 55528357404677) (lf 8560262142083443769480) (lf 3211559)) (node (lf 1302663) (lf 102266259734699) (lf 119311307448473) (lf 1835143)) (node (lf 30238650343447) (lf 3691405347) (lf 1892455) (lf 105565196386356)) (node (lf 6375858207) (lf 140200686117039) (lf 1007667) (lf 17047404630))) (node (node (lf 13221798021) (lf 125905424130181) (lf 5436448841) (lf 3244363)) (node (lf 11879456905) (lf 3288719399) (lf 15101304989) (lf 14228324376)) (node (lf 6715326495144419672198) (lf 12148162724) (lf 128108608430249) (lf 15033876534)) (node (lf 35736342732825) (lf 106115624206496) (lf 8389615675) (lf 35736342732825))) (node (node (lf 40133852274697) (lf 96218610196643) (lf 119311307415701) (lf 3309923)) (node (lf 12013756563) (lf 16040583343) (lf 17114587351) (lf 117658213859356)) (node (lf 7969714099905612644488) (lf 104465886920854) (lf 7315693613) (lf 14228652096)) (node (lf 123708011454621) (lf 125357748953220) (lf 3162371) (lf 123708011454621))) (node (node (lf 9887797112474236461060) (lf 26391030824968) (lf 972895731106496662) (lf 12080701492)) (node (lf 117110136283283) (lf 4362477585) (lf 15504023779) (lf 138549740404776)) (node (lf 18143888236565) (lf 35738356244535) (lf 16040902830) (lf 14362001487)) (node (lf 8338730055520019054755) (lf 48933703852041) (lf 3260687) (lf 8338730055520019054755)))) (node (node (node (lf 2483101701) (lf 88255274414894044026257412) (lf 5436448837) (lf 3195179)) (node (lf 1187857) (lf 216197523944275980) (lf 1810643) (lf 16912539772)) (node (lf 84022336846697872777953286) (lf 12148170915) (lf 531481387455791142) (lf 117659824472116)) (node (lf 14966595743) (lf 140200551866551) (lf 549504032302579762) (lf 2080992))) (node (node (lf 188423) (lf 125906229436549) (lf 14027391120) (lf 3178833)) (node (lf 14027202705) (lf 4228243495) (lf 139103322218709) (lf 126454038577176)) (node (lf 18143619768341) (lf 12148048020) (lf 7449976939) (lf 17047142454)) (node (lf 10625612834976808796176) (lf 106115624206496) (lf 8389607516) (lf 10625612834976808796176))) (node (node (lf 84122371432581) (lf 127005338443943) (lf 972894631594852500) (lf 3252619)) (node (lf 29138736029715) (lf 3288719405) (lf 1013431976714764496) (lf 138548935098396)) (node (lf 972865490711117960) (lf 549473243359494186) (lf 68726792429645) (lf 126456722931776)) (node (lf 123708011454609) (lf 12027664488512367419398) (lf 3260675) (lf 123708011454609))) (node (node (lf 95118293049477) (lf 1044931881915957412) (lf 5973401673) (lf 12483354682)) (node (lf 99516071190661) (lf 106114751766697) (lf 59930162274341) (lf 102266124582956)) (node (lf 720662262378037388) (lf 35738356211743) (lf 7315529777) (lf 16912449615)) (node (lf 55528088969251) (lf 396360752573235208) (lf 3227927) (lf 55528088969251))))) (node (node (node (node (lf 286739) (lf 24741763391493) (lf 128107132035269) (lf 3178785)) (node (lf 647185) (lf 1400875) (lf 119311441764553) (lf 647175)) (node (lf 117110136348821) (lf 864788446912544912) (lf 130307497681093) (lf 117659287601196)) (node (lf 990879889489035404) (lf 106115691405495) (lf 7382630448) (lf 15436775526))) (node (node (lf 4630814725) (lf 125905692565667) (lf 7315628109) (lf 3178821)) (node (lf 5436088337) (lf 130304007577741) (lf 122060556353690) (lf 94568200896536)) (node (lf 118207768879251) (lf 12550824099) (lf 131407143297191) (lf 17047126068)) (node (lf 14966579351) (lf 9371810785588751483038) (lf 974951) (lf 17047535718))) (node (node (lf 1368199) (lf 56628003282983) (lf 14295916691) (lf 3277149)) (node (lf 5570207763) (lf 12819243183) (lf 192420910841886) (lf 98966515908636)) (node (lf 396334361072549896) (lf 531458844581576726) (lf 7315742821) (lf 117660227125306)) (node (lf 123705863954585) (lf 1459208065542299652) (lf 2072796) (lf 123705863954585))) (node (node (lf 110512261177481) (lf 8486322024707295297670) (lf 4353854988144777773126) (lf 10469212167)) (node (lf 29139004465157) (lf 3288703017) (lf 1013430876934635680) (lf 102265856147496)) (node (lf 102814874558611) (lf 102816351084699) (lf 15906668716) (lf 117661166649416)) (node (lf 2885984291) (lf 126457260597382) (lf 3211529) (lf 2885984291)))) (node (node (node (lf 1335429) (lf 55528088969221) (lf 7969930299079227113608) (lf 3309861)) (node (lf 1187975) (lf 102815948431523) (lf 119311441666201) (lf 14362001415)) (node (lf 1237015) (lf 3557187619) (lf 1044961022799544484) (lf 17047060524)) (node (lf 4228128799) (lf 106115691372719) (lf 974899) (lf 125358687682646))) (node (node (lf 13221601413) (lf 125905692598437) (lf 778319) (lf 3227975)) (node (lf 11879456909) (lf 1062946280693858444) (lf 1567320846287601692) (lf 105563317338136)) (node (lf 100615985488019) (lf 3557179412) (lf 1071983720075411622) (lf 12214460470)) (node (lf 35736342749213) (lf 4362584096) (lf 7986798647) (lf 35736342749213))) (node (node (lf 40133852209157) (lf 88858040197222780681601030) (lf 119311307530437) (lf 3277151)) (node (lf 12013707411) (lf 16040452267) (lf 140202833862871) (lf 109961632350236)) (node (lf 119307280507029) (lf 104465887019174) (lf 68726792478765) (lf 17047175226)) (node (lf 123705863938201) (lf 125907571875973) (lf 17114579134) (lf 123705863938201))) (node (node (lf 7379454313395251101828) (lf 26391030841380) (lf 4353854987594686316566) (lf 11543085063)) (node (lf 117108257235091) (lf 35737416572945) (lf 7181492323) (lf 117659019165736)) (node (lf 12550627475) (lf 102816283967642) (lf 7449927727) (lf 138551887888456)) (node (lf 12013838499) (lf 40136939708425) (lf 3162383) (lf 12013838499)))) (node (node (node (lf 89070240841860) (lf 55528894275589) (lf 647245) (lf 3227943)) (node (lf 1433735) (lf 102266259726498) (lf 123709622395033) (lf 15301640199)) (node (lf 47830836387863) (lf 3691405331) (lf 61029808136231) (lf 109963242962996)) (node (lf 10805829787) (lf 140200686117023) (lf 811091) (lf 15302656100))) (node (node (lf 7231862348606289805445) (lf 99517413499013) (lf 5436416017) (lf 3260747)) (node (lf 14026940553) (lf 4228259887) (lf 16980353237) (lf 117657945423896)) (node (lf 7895918115861830975622) (lf 12148162708) (lf 128108474212521) (lf 125356540198966)) (node (lf 35736342732817) (lf 12953567408) (lf 2072701) (lf 35736342732817))) (node (node (lf 40134926016521) (lf 100616656707747) (lf 121510330671253) (lf 3342691)) (node (lf 7748434236364146507923) (lf 1450033) (lf 17114587295) (lf 15033663516)) (node (lf 972865490711134356) (lf 855784546461073558) (lf 8389501005) (lf 117660629778496)) (node (lf 106113677861009) (lf 125358554259588) (lf 3195139) (lf 106113677861009))) (node (node (lf 86321394720901) (lf 97318121824393) (lf 999917878962077846) (lf 12214255623)) (node (lf 86321931657349) (lf 97318524526761) (lf 15369789603) (lf 17047027752)) (node (lf 51129505521691) (lf 35738356244527) (lf 7449976913) (lf 1835087)) (node (lf 1351717) (lf 396360752573235268) (lf 3326223) (lf 1351717)))) (node (node (node (lf 4630585349) (lf 95119098552483) (lf 6241787981) (lf 3244351)) (node (lf 2214731785) (lf 486415151055323172) (lf 1810587) (lf 2080775)) (node (lf 84023517438318590189256710) (lf 12148170899) (lf 531485236082032678) (lf 15033860148)) (node (lf 10671579287) (lf 140200551866543) (lf 1859795) (lf 126459138850916))) (node (node (lf 319495) (lf 8412490009117514285188) (lf 1728595) (lf 3211601)) (node (lf 7674638256168252833928) (lf 7449468967) (lf 123709890928797) (lf 138548666662936)) (node (lf 18143619751945) (lf 1499191) (lf 7315742819) (lf 105565599039546)) (node (lf 88521357631641) (lf 12953452704) (lf 68727664902236) (lf 88521357631641))) (node (node (lf 92918464454789) (lf 127005875314855) (lf 990909030104334484) (lf 3187075)) (node (lf 29139004465171) (lf 35737416622121) (lf 8302034753247350751392) (lf 17046929436)) (node (lf 1269787) (lf 549473243359494170) (lf 68726792429613) (lf 138551351017536)) (node (lf 7084274890716363292816) (lf 12027736546106405347334) (lf 3285391) (lf 7084274890716363292816))) (node (node (lf 85771571798148) (lf 8560081976655523119240) (lf 48934106505241) (lf 12885426183)) (node (lf 117108257235077) (lf 97318390276241) (lf 59380406698052) (lf 105564659515436)) (node (lf 8117288054694580748428) (lf 34638576148527) (lf 7382859856) (lf 2080847)) (node (lf 29140078338083) (lf 396360752573218824) (lf 3277079) (lf 29140078338083))))) (node (node (node (node (lf 1161947396767268868) (lf 55528357437477) (lf 114912455598217) (lf 3244321)) (node (lf 647199) (lf 10994736881380318601250) (lf 119311441764505) (lf 1105999)) (node (lf 117110136283269) (lf 1466419) (lf 130307766132933) (lf 15033794604)) (node (lf 1302559) (lf 106115691405487) (lf 7248412720) (lf 16913170556))) (node (node (lf 10000343173) (lf 125906229436579) (lf 6241755149) (lf 3227973)) (node (lf 5436219409) (lf 792728653582860428) (lf 1810525) (lf 98966247473176)) (node (lf 100615985504407) (lf 12550824083) (lf 1071984270166999238) (lf 102266795671606)) (node (lf 14966841503) (lf 1581121) (lf 974935) (lf 17047715964))) (node (node (lf 1630343) (lf 56628540153895) (lf 1761491) (lf 3342685)) (node (lf 1812127763) (lf 16040468655) (lf 15101321431) (lf 100066027552796)) (node (lf 396334361072533512) (lf 531454995955236886) (lf 8389501035) (lf 15033909306)) (node (lf 123708011454623) (lf 1459221259950268420) (lf 16980476124) (lf 123708011454623))) (node (node (lf 110512261243017) (lf 1384489) (lf 4353854988144777773078) (lf 10470088732)) (node (lf 10182728842672787832836) (lf 35737416605713) (lf 1859683) (lf 105564391079976)) (node (lf 10537361555) (lf 104466155454634) (lf 16913375404) (lf 15034024008)) (node (lf 6644080675) (lf 126458200121478) (lf 3227913) (lf 6644080675)))) (node (node (node (lf 1204359) (lf 29140078338053) (lf 8560226109437932765320) (lf 3326245)) (node (lf 1302673) (lf 102816082649251) (lf 123709622493385) (lf 14362402902)) (node (lf 30238247673875) (lf 3557187603) (lf 1062975421309026468) (lf 100067638165556)) (node (lf 4228112407) (lf 106115691372703) (lf 1007715) (lf 126458199326806))) (node (node (lf 11074183301) (lf 99517145063557) (lf 909391) (lf 3342663)) (node (lf 14026940557) (lf 1433647) (lf 15101305045) (lf 109961363914776)) (node (lf 118209782145171) (lf 29140413874196) (lf 128108608659657) (lf 14228570166)) (node (lf 35736342749209) (lf 35738289045536) (lf 7986667575) (lf 35736342749209))) (node (node (lf 40134925950981) (lf 88859811084653856798556166) (lf 121510330785989) (lf 3318163)) (node (lf 10403111059) (lf 12819226791) (lf 123710025162911) (lf 10469629980)) (node (lf 88520954912905) (lf 104465887019158) (lf 8389501029) (lf 109964048269376)) (node (lf 106113677893777) (lf 125908377182341) (lf 140203706269886) (lf 106113677893777))) (node (node (lf 1155085) (lf 22542538801160) (lf 999917878962176198) (lf 11543830572)) (node (lf 99516339626131) (lf 4362477609) (lf 6913024035) (lf 15033761832)) (node (lf 837756402579759250) (lf 855786745484361882) (lf 13503516619794991923246) (lf 17047289928)) (node (lf 11476983971) (lf 44535120453641) (lf 3211535) (lf 11476983971)))) (node (node (node (lf 1089541) (lf 88253503491431971867082756) (lf 876623) (lf 3309863)) (node (lf 1433759) (lf 1417261) (lf 1008925627905540248) (lf 15301927012)) (node (lf 47832447000599) (lf 12282405043) (lf 531485236082262086) (lf 12080242740)) (node (lf 10805829783) (lf 105015911309487) (lf 811059) (lf 15436873830))) (node (node (lf 1105927) (lf 125906229502117) (lf 12396576851988690042896) (lf 3293515)) (node (lf 11879587985) (lf 7449485359) (lf 14832803997) (lf 15033630744)) (node (lf 7896026205551489900678) (lf 99517749035156) (lf 128108541542600) (lf 126456051843126)) (node (lf 35736342700049) (lf 12953567392) (lf 68727664902236) (lf 35736342700049))) (node (node (lf 40134926082057) (lf 127004935774371) (lf 990910679573217476) (lf 3285391)) (node (lf 1220629) (lf 26941189365801) (lf 123710025212065) (lf 125354795368476)) (node (lf 972861642219094152) (lf 1531963) (lf 8389500973) (lf 15033958464)) (node (lf 123705863905425) (lf 1630279) (lf 3227907) (lf 123705863905425))) (node (node (lf 95117487743109) (lf 128104984289447) (lf 999917328870719638) (lf 12214919222)) (node (lf 99516339658901) (lf 106114751783085) (lf 15504007331) (lf 98967589650476)) (node (lf 51129237069845) (lf 35738356244511) (lf 7449976881) (lf 15301640271)) (node (lf 24741763391523) (lf 360328107062231048) (lf 3178773) (lf 24741763391523)))) (node (node (node (lf 2483134469) (lf 99517145063587) (lf 7315529805) (lf 3277119)) (node (lf 3288473609) (lf 486415151055323148) (lf 1827027) (lf 2080903)) (node (lf 84023517546408279781031942) (lf 12550856883) (lf 131407277777095) (lf 125356405981236)) (node (lf 12819095707) (lf 140200551866527) (lf 1859763) (lf 138553766936676))) (node (node (lf 581639) (lf 1368103) (lf 5839151123) (lf 3244369)) (node (lf 1204243) (lf 7449600047) (lf 139103322218653) (lf 17046896664)) (node (lf 144128933447761928) (lf 34638307680279) (lf 7315742763) (lf 109963645616186)) (node (lf 106113677910173) (lf 1613893) (lf 8389492828) (lf 106113677910173))) (node (node (lf 92919001325701) (lf 100617059360931) (lf 990910679573102740) (lf 3219847)) (node (lf 15944596496389) (lf 3288719401) (lf 1013431976714764448) (lf 94569274638376)) (node (lf 1270031589472165906) (lf 549473243359428634) (lf 68726792233005) (lf 17047224384)) (node (lf 8265006124671624741008) (lf 12027736550504854511622) (lf 3293443) (lf 8265006124671624741008))) (node (node (lf 94567664820356) (lf 1044928033423917192) (lf 5973401625) (lf 12886007872)) (node (lf 117110136316053) (lf 106114751766673) (lf 59380406698020) (lf 109962706092076)) (node (lf 990879889489084564) (lf 34638576148511) (lf 7382859824) (lf 14363033686)) (node (lf 55528357404707) (lf 114912455614661) (lf 3195163) (lf 55528357404707))))) (node (node (node (node (lf 1106053) (lf 29139809902597) (lf 128107668906181) (lf 3178789)) (node (lf 647215) (lf 96218878664867) (lf 123709622509769) (lf 1736711)) (node (lf 6641530511650192507012) (lf 3691421747) (lf 1062977070778040516) (lf 125355869110316)) (node (lf 2214846491) (lf 106115691405471) (lf 1007735) (lf 2080980))) (node (node (lf 11074084997) (lf 99517413531813) (lf 663631) (lf 3342661)) (node (lf 9731940489) (lf 1062946280693907620) (lf 68725718491165) (lf 100065759117336)) (node (lf 118208171548823) (lf 1482805) (lf 1071984270166999206) (lf 105565330604086)) (node (lf 1318945) (lf 35738356162593) (lf 974903) (lf 1318945))) (node (node (lf 1122313) (lf 56628540137507) (lf 14430134419) (lf 3211615)) (node (lf 10134659219) (lf 11745452199) (lf 17114603743) (lf 102265050841116)) (node (lf 88520954929301) (lf 531458844581478422) (lf 7315742765) (lf 125356808634426)) (node (lf 88521223381137) (lf 125908377215173) (lf 17114710238) (lf 88521223381137))) (node (node (lf 6198790635083801870468) (lf 26940786663461) (lf 4353827965996922093590) (lf 11274616839)) (node (lf 86321931657363) (lf 4362477613) (lf 6913040483) (lf 11274936360)) (node (lf 12550643867) (lf 104466155454618) (lf 1957999) (lf 125357748158536)) (node (lf 11208532131) (lf 1646665) (lf 3326217) (lf 11208532131)))) (node (node (node (lf 1335431) (lf 55528894341157) (lf 8560262138234951729288) (lf 3162407)) (node (lf 1433745) (lf 95669055742114) (lf 123709622493337) (lf 1835015)) (node (lf 47830433718291) (lf 3959873587) (lf 1062977070777794724) (lf 102266661453876)) (node (lf 6375596055) (lf 140200686117047) (lf 1007699) (lf 138552827412566))) (node (node (lf 13221666949) (lf 125906229469349) (lf 1712209) (lf 3195211)) (node (lf 10805715081) (lf 3288719403) (lf 16980386013) (lf 10201194520)) (node (lf 118209782210711) (lf 3557064724) (lf 128108608659625) (lf 117659958689846)) (node (lf 18143888220177) (lf 4362469408) (lf 8389615723) (lf 18143888220177))) (node (node (lf 22541666230281) (lf 88859811120685952352403462) (lf 121510599237829) (lf 3342687)) (node (lf 12013723795) (lf 16040452263) (lf 140202833862815) (lf 14228357148)) (node (lf 720660063086346376) (lf 100617260679318) (lf 7315693645) (lf 12885549120)) (node (lf 123705863938193) (lf 116561655931012) (lf 140203706269886) (lf 123705863938193))) (node (node (lf 42334217805837) (lf 26391030841352) (lf 999917878962176150) (lf 12080021511)) (node (lf 117108525670547) (lf 3288670225) (lf 13060772241828668530722) (lf 125355600674856)) (node (lf 1286173) (lf 1564735) (lf 140203773452463) (lf 1736783)) (node (lf 12013887651) (lf 44535120437257) (lf 3244303) (lf 12013887651)))) (node (node (node (lf 1409359877) (lf 88255274378863047984037892) (lf 181426532761676) (lf 3326247)) (node (lf 95668115996806) (lf 59926672416811) (lf 1827037) (lf 16912449543)) (node (lf 47832446984211) (lf 12550840499) (lf 531485236082262054) (lf 14228553780)) (node (lf 12819112095) (lf 105015911309471) (lf 679987) (lf 16913268860))) (node (node (lf 73735) (lf 125905692565637) (lf 123709085524113) (lf 3342667)) (node (lf 14027071633) (lf 3154468903) (lf 16980353181) (lf 125354526933016)) (node (lf 1253401) (lf 99517749035156) (lf 128108541313192) (lf 138550679928886)) (node (lf 10625473221738958618640) (lf 106115624206496) (lf 8389607532) (lf 10625473221738958618640))) (node (node (lf 79791760533807327459983364) (lf 100617059377319) (lf 990910679573217428) (lf 3309935)) (node (lf 15944596496403) (lf 35737416622125) (lf 123710025179297) (lf 126454307012636)) (node (lf 972865490711134344) (lf 279255615845777434) (lf 7315497005) (lf 125357211287616)) (node (lf 123708011454617) (lf 56630687899719) (lf 3252619) (lf 123708011454617))) (node (node (lf 95118293082253) (lf 792726454291169416) (lf 1777753) (lf 12482723847)) (node (lf 117108525703317) (lf 106114751783081) (lf 1876069) (lf 100067101294636)) (node (lf 51129505521685) (lf 35738356211759) (lf 7449747505) (lf 15435874383)) (node (lf 29139809902627) (lf 396356904081195016) (lf 3211543) (lf 29139809902627)))) (node (node (node (lf 2483200005) (lf 125905424130211) (lf 6241755205) (lf 3326271)) (node (lf 5435957257) (lf 486415151055273996) (lf 1826971) (lf 85772107743256)) (node (lf 87421443301523) (lf 12282388643) (lf 128108608413863) (lf 126455917625396)) (node (lf 14966579355) (lf 140200551833775) (lf 1728691) (lf 17047519332))) (node (node (lf 1122439) (lf 30239321546787) (lf 14430150867) (lf 3342673)) (node (lf 1543675923) (lf 11879702699) (lf 139103053717661) (lf 92369446043676)) (node (lf 396334361072549908) (lf 279253416822489110) (lf 8255299691) (lf 12482895930)) (node (lf 123705863954589) (lf 55530505183301) (lf 16980476124) (lf 123705863954589))) (node (node (lf 110512261111941) (lf 127005875298467) (lf 1761367) (lf 10200743943)) (node (lf 29139004497941) (lf 4362477615) (lf 1013431976714698912) (lf 98967321215016)) (node (lf 87421711769747) (lf 549471593488007194) (lf 139104127590573) (lf 13422420040)) (node (lf 1335331) (lf 127008023060679) (lf 3326211) (lf 1335331))) (node (node (lf 94568470151309) (lf 1044931881915957384) (lf 5973286937) (lf 13422362631)) (node (lf 99516339626117) (lf 106114751733905) (lf 55531914428452) (lf 11543371820)) (node (lf 990879889489084556) (lf 11732417495893935505438) (lf 60480387940400) (lf 1835220)) (node (lf 55528894275619) (lf 119310502125765) (lf 3244315) (lf 55528894275619))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x11523d3c2e70751 0x165c1a147a9878e 0x15ac28b47ab88ca 0x8b400947ad8492) (w 0x6fc04b47af843a 0x16c42db47b1839e 0x1ed625c85be8f67 0x105c2ea86590c61)) (q (w 0xc1c19547b7800a 0x1eee22284748f73 0x142eac5d70ba9 0x174c32e85ec8baf) (w 0x8ea3dec0050112 0x168211dc0090022 0xc2419547bf8892 0x1f0e10483288f83))) (q (q (w 0xd642db82970751 0x7140ec8096852f 0x1f1e0f682628f8b 0xca23e4c20f0651) (w 0x74c04b47cb8402 0x17842f947cd8382 0x17ce31685e18112 0x16ac28b85950689)) (q (w 0x1f4608183368f9f 0x142a3e9c1d5012d 0x110c22b47d5879e 0x15042db47d781d6) (w 0x1f6e21f846c8fb3 0x145a3eec47d0ec5 0x15042e047df848a 0x1f8e22085a08fc3)))) (q (q (q (w 0x11ba3f2c4bf0b89 0xc8400947e7887e 0x3c408280128fd3 0x89411c80128fd7) (w 0x1fbe0d883ae8fdb 0x1fc60cd80cd0261 0x1fce278852f0a4d 0xcca3fac0f10025)) (q (w 0x11c23fbc31b01e2 0x12e422b47f9887e 0x1ff625f85c28ff7 0x115a3ffc4b30b85) (w 0x112c28548018976 0x684099444b8b36 0x1432401c34b069e 0x197431748058aca))) (q (q (w 0x201e04484170bda 0x1e4a404c4f30b41 0x4a405c75703ae 0x110c069480d8cf2) (w 0x20460758012901f 0x1712409c689012d 0x197430c48158abe 0x124407581548c33)) (q (w 0x20662af85c0902f 0x206e17c822704ed 0x207618d80e90665 0x14a22fec65d0bf9) (w 0x204422c481f87be 0x542408c59b09e6 0x110422b482183ae 0x20961c485ca9047))))) (q (q (q (q (w 0xd9a413c3190661 0x87419848298712 0x20b617b80969057 0x20be129831f069d) (w 0xb0c418c197012d 0xe1e1c380968587 0xcb2419c38f0b91 0xf1c2854835860e)) (q (w 0x148e29185ce906f 0xdb241cc5b10b71 0xdc43a2483b86de 0x20fe2218458907b) (w 0x172a420c3df08e1 0xc941b348438332 0x211e12d827c908b 0xcc2424c3a10699))) (q (q (w 0x157c284484b8442 0x213e1108336909b 0x9f2428c4f10a0d 0xb2404b4853843e) (w 0xc94191801290ab 0x216626384dc90af 0x25a42dc257012d 0xed442ec3910726)) (q (w 0x21863ff86d890bf 0x115a431c5a50f11 0x12f42e148658b36 0x95c1ca834890cf) (w 0x21a61cc834c8693 0x2152435c2f3012d 0x21561b3836b032e 0xd321c3c385070d)))) (q (q (q (w 0x72c0a8486d872e 0x21c6145836a90df 0x1712439c4cb09b9 0xc7c3f44875896e) (w 0x21de26585ca8fd3 0x21e61cd839d012d 0x6640cb85cb0f31 0x8bc19a41998386)) (q (w 0x21f61ca836490f7 0x1712317c62f082d 0xf1c283487f8a82 0x220e252845a9103) (w 0xd9a43ec28910f9 0x21f404b8161072e 0x22162c885b8872f 0x25a443c28b06c9))) (q (q (w 0x222e0e388898376 0x22361f2853107c1 0x13f2447c65d0ba5 0xc24194489189ce) (w 0x2d416280969127 0x225e1c785ca912b 0xeaa44cc0fb08b1 0x1114236489b834e)) (q (w 0x142a44fc4c5113b 0x1682450c231079a 0x14b428548a3887e 0x116a452c4f1078e) (w 0x22a625988a78882 0x3942e8865b0be9 0x2d404b40e5800a 0x22ae118827c8beb)))))) (q (q (q (q (q (w 0x1872456c54d0b6d 0xe04457c5f10caa 0xc5c19848b18112 0x74c17f83b89167) (w 0xc741c18366916b 0x22e6122826c916f 0x22ee27e858d0b6d 0x22f601c803b0689)) (q (w 0x1e4245fc52f04f1 0x15543d948c1822a 0x16ac12283409187 0x231e094834e918b) (w 0xf3a0e1c1c30fa5 0x8c413e850b0052 0xc243e547d39142 0x232e2c684fc9193))) (q (q (w 0xf2c28545bb8b76 0x15423f8140919b 0xb1c0f68292919f 0x234e122851891a3) (w 0x2356120837b0681 0x190c20b85db0c65 0x80e10182708bb7 0x1422319c2530695)) (q (w 0x4a41a646438a5e 0x23662d187a291af 0xeba46dc0550289 0x154427e48dd85ce) (w 0x4a423848df89ce 0x238e0d883aa91c3 0x1ce2318c631082d 0x4b41a748e58b4e)))) (q (q (q (w 0xc3c1b888c491cf 0x23ae11a833691d3 0xd2a476c22f0661 0xafc14848ef84b6) (w 0x23c61de83f6857f 0xcca479c1030665 0x139c28a48f581fa 0x17b62f6808891ef)) (q (w 0x25a47cc54d09f5 0x146247dc2fd05ea 0x16b41a148fd87ae 0x94c40148ff822a) (w 0x2406104879e9007 0x240e1de85410a19 0x2416088810d0f79 0x227a483c3070651))) (q (q (w 0x13b43db490987be 0x167c22c490b89d6 0x167c19b490d866a 0xd341668830921f) (w 0x123422e4831869e 0xc1c1a249118976 0x245610482709227 0x105a48bc317066d)) (q (w 0x37c0a246378c6e 0x117421f84949233 0x246e25f849588b6 0x2bc012814d00d1) (w 0x247617c83b2829b 0x179248fc4f50b41 0x42c23345e58cb2 0x248e08a81409243))))) (q (q (q (q (w 0x12312c6590c49 0xcaa492c65b0ba2 0x18c13f4927910a 0x24ae0b1817c9253) (w 0x25a496c28b03e1 0x17c45546798cf2 0x9642b785269157 0x24c606a87b8925f)) (q (w 0x24ce1cf83a1012d 0x24d6237859f069d 0x1224265812904b6 0x20b617f882c926f) (w 0x25a49cc201120d 0x216a49dc38d0716 0x24f61a6834b024a 0x11ba49fc5410a1d))) (q (q (w 0xc1c3e141238246 0x250e1c483b69283 0x1cba4a2c07702f1 0xd9a397c5a50b4e) (w 0x1e442b49478936 0x252e18388c49293 0xaaa4a6c5410b69 0x19542f8494f8a82)) (q (w 0xdfc45780888be3 0x25461ef8472915f 0x2242f5865b0c05 0xe5e18e83968bd7) (w 0x24ea301c06502b1 0x11ca4a9c38f0d3a 0x4bc1a649558252 0x25660b3817c92af)))) (q (q (q (w 0x57400285d50bfd 0x17fe42b836a8bab 0x34a4adc16702fd 0x58c1b3495d8892) (w 0x148e291835292bf 0x85c2e8865b0c0d 0x59c1b345d1800a 0x13f24b1c31d12c3)) (q (w 0x13cc0f849658b2a 0x9ce139814e92cf 0x173a161c0b50585 0x16c13b49698982) (w 0x174e2e9800492d7 0x175a4b6c1150689 0x25be186830b040e 0x223e002888f0bed))) (q (q (w 0x11922f8c5f10111 0x139c28b4971822a 0x25d621b809692e7 0x5323f8c0410fe1) (w 0xb2c147414d807e 0x98e021826292ef 0x1f1a130c04304c1 0x10409a47c7858e)) (q (w 0x4c60208130826b 0x1a2099c0410265 0xfc0334069807e 0x1ae01f806a80cf) (w 0x173a425c3191095 0xe408d49798732 0x47601c811c8237 0xf6221ac4270869))))))) (q (q (q (q (q (q (w 0xf41ed43d9807a 0xf7601e83dc87b7 0x130a02bc03700ad 0x10b42b644c38856) (w 0x93601d824c8adb 0x92a08cc0390231 0xec127424b8076 0x213e18c884e849f)) (q (w 0x21f21a4c31d0691 0x16ac3d6487d863a 0x241601c89048f5b 0x122efc5df0009) (w 0x177400245d98bb2 0x2262f78088800b 0x13ba20bc635082d 0x194427745dd8ca6))) (q (q (w 0x17be32d860e89df 0x18ba2e9c65d0ba5 0x1964315460f8cba 0x17e632c85f88c57) (w 0x184a304c6590c11 0x19542ec46138cb2 0x1632680048bb3 0x179a20bc64d082d)) (q (w 0x188430045e78c42 0x1836310860c8c03 0x187a30bc6210c2d 0x18842ef461f8c42) (w 0xf6621483d88bbf 0xf721edc42907b5 0x10c3e343dd8852 0x18be02280128c43)))) (q (q (q (w 0x4a31ac6810025 0x19a4009464d8cda 0x194e34e80128ca3 0x4a32ac6950025) (w 0x1a3400946598cca 0x197634480128cb7 0x4a332c6710025 0x19d4009466d8cfa)) (q (w 0x25ee33080128f8f 0x4a4bec6990025 0x156410b46918d22 0x24942eb86070c62) (w 0x1ee015807a92ff 0xd020b5c16b0025 0xc1c1a14981860e 0x1afc10486d49307))) (q (q (w 0x261e2cf845a930b 0x18c22ffc49b0bfd 0x16f42db84a70b5e 0x25c0b083689313) (w 0x5a4069498b870e 0x47e1928443023e 0x175a4c6c05b0175 0x22da4c7c30b061a)) (q (w 0xe641b6499182ce 0x11fc3b24993863a 0x11fc35949958d6a 0x1f74356499788f2) (w 0x11fc3b647dd932e 0x11f435a49978d7a 0x11f432d49998f12 0x1584155499b92f6))))) (q (q (q (q (w 0xec24cec3cd0062 0x18404b499f85f2 0x47c0a783491343 0x9da08fc0eb0242) (w 0xe5404b806105f6 0x94c1a7834b024a 0x128a4d1c31d0436 0x201a4d2c441098e)) (q (w 0x1ef24d3c2df0a8a 0x1cba4d4c7730d1e 0x81413847e78fce 0xc0604683009357) (w 0x17ce21485f307b9 0x26b611f81f504d9 0x241412082d504dd 0x26be171858485ab))) (q (q (w 0x24124d8c2051121 0xea24d9c241047e 0x166c23649b585c2 0xc6c0768332936f) (w 0x26ee18c897c9373 0xcaa4dec2ed0751 0x12413649bf81be 0x4fc02789049383)) (q (w 0x15413849c3828a 0xeec17e885e938b 0x271e273851890bf 0xef44e4c3d507e5) (w 0x15042b385070a4a 0x272e27885850b06 0x1b4a4e6c3150661 0x42c0a049cf8362)))) (q (q (q (w 0x8f419a834f01aa 0xc54138826f03e6 0x274e26385ca93a3 0x5024eac2011389) (w 0x23ea4ebc039006e 0x27661dd83b5071a 0x15f41b785670b91 0x32408449db8752)) (q (w 0x276e17389da8213 0xce22a7c54f0c61 0x17ac0dc49dd8466 0x223e447811c8373) (w 0x277e16d83730751 0x27860d683750755 0xaf413584f90af9 0xeb227cc2dd0572))) (q (q (w 0xbb41d749e385da 0xdd40d689e293cb 0x109c216858293c7 0x27a618a833293cf) (w 0x27ae01c80370285 0x9c24f6c05504d9 0x8d43c949ef8276 0x6413749f18e0a)) (q (w 0x6d40a249f384d6 0x7e427e49f5809e 0xb8c17686fa93ef 0x27ee2d3870c93f3) (w 0x5124fec4c709bd 0x10d24ffc04f035e 0x8244494a018832 0x28160d888dc9407)))))) (q (q (q (q (q (w 0x1452503c37d0685 0x93c1374a098b46 0x9c40f0826e9417 0x283e0d683aa941b) (w 0x222508c4f30a19 0x170c3c24a13836a 0x285e3038218942b 0x28661a089b30685)) (q (w 0x7d60fa823f04d5 0x175c101c0490405 0x11142d04a1b83ea 0x287e1c78876943b) (w 0x28863ba8693100d 0x17b42a985450c1d 0xebc0da89df0b6e 0x1a1c17685b113c6))) (q (q (w 0x14b428449e38ede 0x13a44fb4a2389e2 0x109c216857a93ef 0x289e45e8672944b) (w 0x201a514c31b0f8d 0x12450c837d06f6 0x176c2544a2b809e 0x28b623f87608bb7)) (q (w 0x28be16e824104dd 0x28ae1878a2b100e 0xeba518c2d30af9 0x28d61758a33836a) (w 0x201a51bc68f100d 0x7dc2e94a398d36 0xca42f680d901c2 0x277c4f08a350f82)))) (q (q (q (w 0x108c3db4a3b8612 0x16dc06c80e103ee 0x16c43e083291072 0x8d41984a3d8612) (w 0x56e0ad817c947f 0x1dda520c663100d 0x10a427284f11412 0x249450b4777885a)) (q (w 0x1462504ca0d04e2 0x4445034a178b26 0xc3c46a4a07861e 0x61e0c3835a91ab) (w 0x1df426e84cb0f0d 0x290e23b847d0efe 0x291607f80ed0cb9 0x278e50a89e30ea1))) (q (q (w 0x1614523c41b0bb5 0x169c5038a2a9493 0x28ac4ff85da9457 0x154c2a2876f0d0e) (w 0x292e1b788769457 0x1cb42d88a2b0b71 0x1a242aa870113b2 0x15406b8a088d13)) (q (w 0xaac3b086cf05a6 0xac00a83cb0306 0xc6c18c850d0cba 0x1a2406a83370b3a) (w 0x15543c08701046a 0xc9c3d985410a9a 0x28544f18a430d0e 0xdd40c383aa8d13))))) (q (q (q (q (w 0x1a2634486b0830f 0x16c451e85450b6d 0x285438b876f0d0e 0x1662344c6b10d12) (w 0x1a243a049e38626 0x28263b98a368d13 0x28562ae854b0c6d 0x28ae224831b0b41)) (q (w 0xcd251bc2ed0fdd 0x3b419b4a3d862a 0x4b422388409487 0x293e11c864c949b) (w 0x14f40ae86010c6d 0x1162528c35906b6 0x132c3ed4a538b36 0xf1c529850a94ab))) (q (q (w 0x296607e891694af 0x174a52dc115068d 0x1ef252ec3110626 0x1eda52fc113021e) (w 0x3740a24a61887a 0x12b442c4a638092 0x138c267897490b3 0xbc1e8497589ba)) (q (w 0x299e22a8a6588ae 0x167c25d80f708ad 0x6540984a69891e 0x29b611388b294d7) (w 0x257a537c1ed051d 0xc8c443495f864a 0x29c64af897d110f 0x29ba539c2130659)))) (q (q (q (w 0x18a41ec42c7858e 0xb3c2e446298ba6 0x16c439b42cd859a 0xf340094a6f8e4a) (w 0x29de248845894eb 0x22a253cc22f0671 0x12cc22b4a7b879a 0x29fe2cf845694fb)) (q (w 0x29d2540c4f10a51 0xcd4486831b0632 0x2a0e25785c294eb 0x1ea2401c3191005) (w 0x4144064a858882 0x12cc2df4a8781e2 0x171c16885709513 0x2712545c4c70b96))) (q (q (w 0x12dc2e14a8d85c6 0x2a4617f83ba951f 0xe7c2b84a93839a 0x2a5e2a8857c952b) (w 0xf3a54cc5df0c4d 0xf2444c4a9b8062 0x11640148154953b 0x164c28a4a9f81f6)) (q (w 0x2a8e21f84549543 0x141a2a1c5430a9d 0x89c19845079536 0x68c06381308a9f) (w 0xcda54dc47108da 0xef427d4aa583e6 0x16d2554c40b154f 0x8d453a4aab8b1a)))))))) (q (q (q (q (q (q (q (w 0xf5c1fc4aad81fa 0x94016827c955f 0xcbc4b7832a9563 0x2ace2d785b692df) (w 0x2ad616f89a7100e 0x116a559c5451565 0x8241354ab7877a 0x2aee05b840a9573)) (q (w 0xca255ec5490c61 0x3641954abf92ca 0x17b404485d3131e 0xca4070898e9583) (w 0x129422b4ac3865e 0x163427d4ac581aa 0x2b260d3814e958f 0xca2565c54d0a01))) (q (q (w 0xea41a08acd84ce 0x16442db4acf860e 0x2b4e081880095a3 0x203256ac59708cd) (w 0x172a56bc3190636 0x11cc22381310342 0xd1256cc4cb08da 0x11ec1eb84670b2e)) (q (w 0x168256dc5ab022a 0x2b142dc40cf819e 0x68c0984ac58656 0x90411f87bc8263) (w 0x2b7e32384c295bb 0x269a570c3d708d1 0x16da4d3c2f10aa6 0xca2571c5af0a96)))) (q (q (q (w 0xf5c28d4ae583c2 0x9142ca851695cf 0xc1c4df4ae9918a 0x2b1e56385b695d7) (w 0xed41d988431129 0x27c2c24843871e 0x6f404b4aed813a 0x36c2e94aef839a)) (q (w 0x7fc2eb4af18656 0xca42ca84fe95e7 0x2bde06d832a95eb 0x7fc109898f15e1) (w 0x1f0e2ca87c295e3 0xfec1fa847907b9 0x1c9449b874a87bb 0x24de2d285a70e86))) (q (q (w 0x145a43fc87f09f5 0x22257cc2b50562 0x6540aa4afb8c26 0x4940ab4afd82b2) (w 0x2c0617883ae95ff 0xf7c52a4b038366 0x15bc1c885c894ab 0x249431183c2960b)) (q (w 0x2c1e56883288c47 0x2af2584c20f0ab6 0x175c585c5b7094e 0x38c2c8830b110a) (w 0x2c36197832901b6 0x1644442898f1615 0x26242ac8abc9617 0x2c2c19580db0bae))))) (q (q (q (q (w 0x1d2458681ff0426 0x2a0e33b873f1506 0x2af609484850ff1 0xd42585c121102d) (w 0xc1c3e44b0f824a 0x2a0e54187449623 0x2c4e2d785490b6d 0x128a58ac24515b5)) (q (w 0x1eea064c4490192 0x4c32d862f0082 0x2c5e11288268f77 0x299a0c9c1930be9) (w 0xc5c1b345f58972 0x87c31785289633 0x239a58dc4f10462 0x37c35848e78642))) (q (q (w 0x9e4058827c963b 0x2c7e18f862e8163 0x2c860a9802502ad 0x2c8e18f825f069d) (w 0x5123fdc4810ff5 0x1172592c0e10096 0x4ca593c0f70922 0xe0c1d9419b8336)) (q (w 0xfc021827e9653 0x1fd63fa84569657 0x2cb618f83210cd9 0x1c02597caef0761) (w 0x1c0a598c75105ce 0x264a599c75305ce 0x8b419c4b3592ee 0x2ce62b38580966f)))) (q (q (q (w 0x194a415c3191055 0xa0259dc21d045a 0x262a59ec05f0462 0x2cbc17c82ff051e) (w 0xe0c1a5825704a6 0x18c49d428f863a 0x262e595834b04fe 0x10320cdc0cd0335)) (q (w 0x119a02fc05f0796 0x166c22d440d942e 0x2cae4508101142f 0xa02319c31f0c65) (w 0x16e17d805b0452 0x2cbe13c802704fd 0x2cfe12b839f0695 0x2d0613c80b10605))) (q (q (w 0x290a4c9c19b1325 0x10c1a74a438636 0xf4422c4b438082 0xf3425a8b2a968b) (w 0x110c3d7890e9657 0x1ce03981788f5f 0x4ca487c36f0b95 0x10c1a84b478642)) (q (w 0x15c42e44b498082 0x154410788909697 0x2d3e0148276969b 0x2bba54aca950b8d) (w 0x2d461dd83b30722 0xd2a5a9c3990b91 0x1eda5aac34f0342 0x23f25abc3bf0782)))))) (q (q (q (q (q (w 0x4b423a4b5989ce 0xbdc5774b5b888e 0xd2a5aec3b3076a 0xe5618e8257072a) (w 0x1a6058806904f9 0x255e49d8957012d 0x255a1f0c04507c1 0x15342da49578b3a)) (q (w 0x2a062978a8096bf 0x24ee5ae8a931275 0x262a549c1011235 0x262e2ce825b0a62) (w 0x2d7618f83210cc9 0x207a455c5331155 0x207e12d85311316 0x14a417f82f712ad))) (q (q (w 0x14c412d83df103e 0x207e114896a85ff 0x255e1c1831d0695 0x119a4b5c25b1501) (w 0x84c27f498b9542 0x163c2db44ff8782 0x2d861b883aa9543 0x19a5b1c3c708b1)) (q (w 0x8b419a4b658166 0x58c3294b6781f2 0x2da60c1817d00f2 0xf921f1c04507c5) (w 0x11444643e5808a 0x2b5e18b8ad6911b 0x17ca522c1031489 0x12b44d245f3807a)))) (q (q (q (w 0x2cf62998b3c934b 0x207a02fc53300bd 0xc244df481f85f6 0x2c6e2978b1a937f) (w 0x20c23e9c8ab0fa5 0x1b3452048319686 0x28e63bd8a389157 0x262a401c0111005)) (q (w 0xe452f498b8b52 0x296e2d68a5a9483 0x2b7252fc5ab15d1 0x16b43d54add8076) (w 0x2676015899c8f57 0x1fea55ac2f11569 0x3c4d147fb887e 0x200e00788029347))) (q (q (w 0x15c208fc00d023d 0x59c2514ae9811e 0x2db60b3818096d7 0xc8c27a821b1259) (w 0x17ae2f581b6925b 0x2dbe265848909b9 0x2dc610381f70bad 0xd2c0f882c90745)) (q (w 0x17ec08e42c996aa 0x8244bf4b738be2 0x132c223812296eb 0x2dde14482a48247) (w 0x50a5bcc0550e51 0xc645144b7b809e 0x2df611283369453 0x261a5bfc2350fa1))))) (q (q (q (q (w 0x12c44fe4b81879a 0xe161c2836893fb 0x27f25c1c38906c9 0x2d441da885d0172) (w 0x1cc439c867503a2 0x174c308824e93fb 0x59c42b8870970b 0x2e1e071898e90e3)) (q (w 0x1f25c4c3170665 0x1f60be81810152 0x1f425c5c5870b6d 0x2c4384b8d8442) (w 0xc1c47f4871801e 0x2e4617686ec971f 0x188a496c2551259 0xcfa5c9c01b07de))) (q (q (w 0x4fa19fc3470b16 0xe5404b4347831a 0x158c2e04b9596aa 0xc4c0868344972f) (w 0x29d607e8a749733 0xd125cdc2e5100d 0x40c4f44b9d817e 0x2e861138338973f)) (q (w 0x245a5d1c245067d 0x90c1374ba5846a 0x2ea6100832e974f 0xce25d5c121069d) (w 0xc5c47940f581ea 0x8e42218012975b 0xc3c1a04baf844a 0x2bee57d824e9763)))) (q (q (q (w 0x16da5c3cb87065d 0x2b741a24bb38aaa 0x2ede25385bc976b 0xac1544bb98aa6) (w 0x1ef60f087bc8553 0x2ad25ddc3d708c5 0x8525dec3a9030e 0x29d2305c0050c16)) (q (w 0x3842ef4a75890a 0x177c3164bbf81b2 0x2f0e04f85829783 0xb9c5e2c3710751) (w 0x2f2618e834e978f 0x2f2e3c284b50db1 0x2f363c5855f0e05 0x22b25e7c3c708b9))) (q (q (w 0xbc3f44bd18b0e 0x6c448c4bd388ae 0xf3e01583ce9233 0x1ea2196c58b0659) (w 0x1f4c0344bd58906 0x115a5ebc4f11636 0x2f5a5ecc455005e 0x2c6c45f4bdb8a5e)) (q (w 0x2f761de845c917f 0x172a5efc39912c1 0x126c0c14be189a2 0xc8c48f4be382f2) (w 0x2f5621f8bd497cb 0x154c2ed4be78976 0x2fa62db85b91566 0x11b25f5c5410a11))))))) (q (q (q (q (q (q (w 0xc9434841318262 0x166c226850c97db 0x2fbe1b789d2889b 0x2fc625c844114cd) (w 0x2fce2c3858b1589 0x11b25fac4a508b9 0x2fde21f846d89a2 0x2fe63c288190e01)) (q (w 0x2a562658a9510ed 0x21dc2e38ae91265 0x128a574c0450996 0x7cc5f54bfb81a2) (w 0x13c4115850a97d7 0x2fd61de8bf497fb 0x50a5ffc3210cb9 0x12f436d4c01831a))) (q (q (w 0x12f43674c038f32 0x210c41944bd8efe 0x210e3d889749067 0x25d6020804508e1) (w 0x168419684f11201 0x1fec5ec80d50fd2 0x2364472869d0972 0x16943c88481087e)) (q (w 0xcb45f987a4865b 0x16943c8843f0902 0xcb637987870f32 0x120e24183df17ed) (w 0x168c3ca832d10c6 0x246454986d28ff7 0xc7c1908691079a 0x1e2402a843f0b42)))) (q (q (q (w 0x13c43aa87650e62 0x4dc4ca85a70b4a 0x8245c889c49203 0x24043c987550eca) (w 0x168c3ca47fb8ff6 0x22023fdc6ed0ff6 0x161c29684f10fb2 0x246606a89269203)) (q (w 0x116a549c31d0b41 0xc8431a83cd0202 0x301639486cb063e 0x277c19481f71351) (w 0x38406c8187146a 0x10fc54987450656 0x1e54398878909e2 0x168c2c3858b0eaa))) (q (q (w 0x1e4a4d4c5a70b4a 0x161c3cb8c07915a 0x1dfc37689a90ff6 0x41e06381068ff7) (w 0x210a36bcbe70dad 0x1041cf86cf097a 0xf7c4a887db15b2 0x210e43b84870996)) (q (w 0x9bc01d82b915f5 0xca40c5813b03ee 0x26f41d7832b146a 0x168c2c582ed13ce) (w 0x12e42e149518b4e 0x12ec5ee83f69353 0x233c06a80df0d92 0xf7c085874d00aa))))) (q (q (q (q (w 0x12043ed846f07aa 0x132c2d18759087e 0x2b663a885a50ea6 0x2b62434c31d10d1) (w 0x25463fd832d12a2 0x1e143d08a550f1d 0x1df43fe86d08f43 0x210c4d4878295b3)) (q (w 0x4dc51b87a115b2 0x1e8623b85a50b46 0x1e843b089a90ed5 0x2f443c547a188fe) (w 0x1df43c689011087 0x1e6a56cc5a50b46 0x28dc48487830dae 0x11dc2d18ad917a2))) (q (q (w 0xcb43fd89510f42 0x12ec60285a08daf 0x28dc3b386cb09e2 0x1d8c3b4843f17a2) (w 0xcb43d086d70ec2 0x169c2d285a30ff6 0x1d3236bc95108fe 0x1d643a9875114aa)) (q (w 0x254423b847f0dae 0x16942d187fb065a 0x1bc421f8bf2865b 0x169437584811352) (w 0xcb4374832d0ff6 0x1b5e5ec8652865b 0x1e24398838f17c1 0x1e642d385a5065a)))) (q (q (q (w 0x16845e98aa28eb3 0x1d8e25c843f0902 0x2f6422c84a51231 0xc8418f8653079a) (w 0x239421f84810b42 0x16943c888d909e2 0xe443e288588ed3 0x10fc240897510ee)) (q (w 0x136421783f88f07 0xf7c3b6899700aa 0x1204262889f07aa 0x16943c888d9026e) (w 0x1e6e3ac8787095a 0x1cb23d0c75913a6 0x132c3e284dd0902 0xe442d3872f0cea))) (q (q (w 0x1d643cd87a1071e 0x12b439647a1865a 0x1e842d389d3071e 0x1e6e19687590f36) (w 0x1b841c789d30eb1 0xcb43cd86f30b4e 0x1d661908b1e865b 0x6040ca80a903b9)) (q (w 0x13445ad41dd82fa 0x1e862598bca8f37 0x1f1612d87591501 0x1fee1cc831d06a5) (w 0x258a44fc41f07e5 0x1d642d049098732 0x13c45408b2b1233 0x1e4a4a8c25b0a5e)))))) (q (q (q (q (q (w 0x246c1de895110fe 0x35406f86d3097e 0x1cc43cb84830656 0xcb409b85890b16) (w 0x1e5421f85a70f32 0x1682241c5a310c6 0x14bc27888a10f8a 0x24041f08a8090ff)) (q (w 0x22b443f87929203 0x218c21f84830b0e 0x1e542d38731065a 0x159c5a944838b46) (w 0x14a459787589237 0x16da4a8c59d04b6 0x161c2c5832917d6 0x168c2d2878c92c7))) (q (q (w 0xa3c02189568f1b 0x120e241877e851f 0x13d40098a4d14cd 0x10fc3b18bd910fe) (w 0x120c19684b90902 0x1d8e2d287910d3a 0x274c2414a4d8f0e 0x299e4d4848294ab)) (q (w 0x14a256cc5a50ef9 0x121c29883df136e 0xd6c0e7815a890f 0x35406f84bd0d9e) (w 0x162c40987410656 0xe7c53384830b0e 0x29541b783a10732 0x22b43cf415b949a)))) (q (q (q (w 0x1e1c24187690b0e 0x1e2a1d0c15b0f4a 0x161c3c78901115a 0x200436c47698b4a) (w 0x10fc24080d501be 0x2006241858b0656 0x2002480c43f10fd 0x1da4240843f17e6)) (q (w 0x56c196825b0906 0x14ac44685268ed3 0x26de5e887809003 0xfcc09d8579075d) (w 0x150428783bd07ee 0xcac1948b8b03e6 0x14bc516858b0ec2 0x96c54083d5065a))) (q (q (w 0x121c3c289b7065a 0x96c2418ad90996 0xe843b48751065a 0x33c3e3415b82b6) (w 0x1cca067c43f1142 0x148406783a1915a 0x1f9c2c382550a3e 0x1cbc26584810fb6)) (q (w 0x4406744878b4e 0xe8429784f117ae 0x1cdc3ed83df090e 0x132c4d484810fce) (w 0xcb42c385a70e5e 0x56c47281370906 0x33c2d3872c819f 0x2a543c640cf82b6))))) (q (q (q (q (w 0x169c39a848311b2 0x2d1a067c0cf0b46 0x225c1a8834b099e 0x2f6a0adc25b071e) (w 0xbfe12d88e705fe 0x1e1c472876311b1 0xe8445687a48743 0x23643c882ff0f3e)) (q (w 0x4dc2c3869d11ca 0xbfe2d280cf065a 0x1e0c0adc15b0e5d 0x33c17f8483026e) (w 0x132c44b872d065a 0x169c196813702b6 0x56e067848305fe 0x56c3c68a1f0e69))) (q (q (w 0x33c2d185a705fe 0x56e35a80cf8906 0x554161802d04ed 0x1f4a17fc05d1642) (w 0xb0c0a7432d8a5e 0xd441a789511562 0x1cda1d0c05d04b6 0x121e399848397a2)) (q (w 0x1b5202cc05902b1 0x159c4b4451f8a9a 0x94c429452186de 0x2d0c499893c8ec7) (w 0x162e2c583288ed3 0x11ba3c1c55f0a19 0x132c24487d3888a 0x132c574847290a7)))) (q (q (q (w 0x200244bc1290912 0x25c2ce89b78ade 0xea250fc25b0ed2 0x29561bb8a4d85be) (w 0x54c0ac81271341 0x2136115884c9343 0x70c533c4af16dd 0x2ac621783fa952b)) (q (w 0x2b661e682370a19 0x1be2ab806f053d 0x2122574c4d108dd 0xf3444c4849824a) (w 0x10fc262846e9133 0x1e443cc87870252 0x239406786bd0b4a 0x2cbe12d8350963f))) (q (q (w 0x1e4458f84890f31 0x2c7e06786bd0b4a 0xe845408759069d 0x2fcc35d43a184b6) (w 0x1acc21f815b1352 0x33c35880cf0b4a 0x13c448c8abc968f 0x169c398843f1132)) (q (w 0x2466431877f168e 0x162a57dc03b15f5 0x24643c98b5b8412 0x2dbe0d383ae9233) (w 0x162c10088190e05 0x2d6c3c54b8b8b4a 0x1f4a5adc5a51716 0x10454a4b8b8996))))))))) (q (q (q (q (q (q (q (q (w 0x132c2e3856f1716 0x24645a38b1f16b6 0xc7c19087ba952b 0x131c22088990b42) (w 0x16943978b1f09e2 0x16943be85a51086 0x26f23ddc5a50f1e 0x167c291884386de)) (q (w 0x132c094846f08e6 0x128a239cb1f0f76 0x1684534816d095a 0x226409387c717ca) (w 0x48c265843f0fce 0x1cb42d384f1163e 0x2a5448c87bb08e6 0x1e02091c5a7168e))) (q (q (w 0x11bc21f858b0412 0x2c7c3dd84cb0252 0x169c54a8123090e 0x1f4a091c919168e) (w 0x1d4c39384cb0252 0x16945a389190246 0x1df2091cb1f0b4e 0x33c3598863091e)) (q (w 0x1dfa093c1230b4a 0x49c091815b090a 0x1aac421887688e7 0x48c09384730912) (w 0x20ca091cb1f019e 0x48c093c38f1692 0x169c3988473963e 0x2af45908758890f)))) (q (q (q (w 0x1cb2291c129090a 0x1a9c24481d710b2 0x121c2d380cf0e5e 0x48e2398123163e) (w 0x1c0c2a8820f09f9 0x287c196881f0f16 0x484092859d0cb6 0x2cbc5a4834b0c66)) (q (w 0x1bac12d8b1f0b12 0x224a239c5a50246 0x194298884703e6 0x162609186ec890f) (w 0x167412d832d0f89 0x2af454f862e865b 0xc7c3bf8129090a 0x96c473834f0b3e))) (q (q (w 0x56c43181290b12 0xf7c268889c82b7 0x56c398448b8916 0x11cc359415b8b4e) (w 0x214a239c0cf0b4a 0x33c35086eb0252 0x56c0918b1f0b4a 0x2a042478bf089a3)) (q (w 0xe6449b848707c2 0x96c06786b308e6 0x2c7c0ad85a509a2 0x1e3a2c4c5a50efa) (w 0x2a043c5858917a2 0xe6449b848707c2 0x1acc268825b08e6 0x2c7c0ad85a5019e))))) (q (q (q (q (w 0x11cc48086b088e7 0x1ac2243c0cf09a2 0x1626067815b1352 0x1adc2c48bd10d75) (w 0x24d2243c0cf090e 0x132c24381290912 0x2c7c268825b08e6 0x258c39b447382b6)) (q (w 0x14bc49781c314ce 0x1b840ad867509e2 0x1cbc06786a70246 0x48e2d38473163e) (w 0x122421f85f50905 0x33c353848b02b6 0x48c3998b1f0e5e 0x11cc39684730b4e))) (q (q (w 0x225c3ca41238b4e 0x1e3446c86b90e6a 0x33c2d185a70246 0x48e2208b6a819f) (w 0x3dc07380f30cb9 0x70e03c865c82b7 0x2bda239cb870651 0x2dc42394483861a)) (q (w 0x6ac0d98088890f 0x134654187468917 0x19b22c4c2e1075d 0x25a2c5c0e901f2) (w 0x17d60068163128a 0x1ae601c803d08d1 0x17aa39ac3d70d95 0x6ec0bc478d8136)))) (q (q (q (w 0x8e4112869082f3 0x2d2442d83508377 0x1f1606a8ac88f77 0x1f4e03081c7029d) (w 0x175a3f3c4650e85 0x22240a74833841a 0x214e02e80f30fa6 0x216e07480f90cb5)) (q (w 0x218e10e822d0cb5 0x222610e822d0cd9 0x225e2e986110495 0xea405082d70bd5) (w 0x8b4348489d8756 0x95c13b48d9843a 0xbcc17d80969203 0x146248cc21b04ee))) (q (q (w 0x2fc233493583c2 0x15342de4937887a 0x167c3ac88e0928b 0x238617580888eb3) (w 0xc2c210c4210c45 0x121e241848692c7 0x7c20bcc16102f1 0x2dc41849a98506)) (q (w 0x4c3f4812102ae 0x1d8c208840f0796 0x1d82208c0650a66 0xfc0aa476387ae) (w 0xf1c299840e943f 0x2c6c4234a6780ca 0x19b2534c25b0a5e 0x3ec3174a9581f6)))))) (q (q (q (q (q (w 0x83c1974817902e 0x21c45d4870a953f 0x1682564c7c10e96 0x28c2f54af7862e) (w 0xf6e5e083da963f 0x2f12015c02b07a1 0xec19f4b4785da 0x27cc02b4b5b8072)) (q (w 0x2e2e1228972970f 0x27723dfc3250f7d 0xc8c2d049dd81f2 0x2a560758a949783) (w 0x11ca5e5c2f316ed 0x2bc62f6808915e2 0x29f2532ca651545 0x3a419a4a7d8882))) (q (q (w 0x2f5e3488bd38636 0x23825eec1ab15e1 0x1ef2470c3af090e 0xeac4c080a10562) (w 0xb941d747bd8752 0x2fae07d881097cf 0x24345d7cbaf08b1 0x2ebc4524bf1878e)) (q (w 0x8e419c4baf878e 0x194c602c0f917e7 0x2fc3de4c09962e 0x24fa3dec01f1306) (w 0x108c280493f83e6 0x12dc4ad4c0b883e 0x303631283c292b7 0x18fa5cdcae31735)))) (q (q (q (w 0xae428b45e78bce 0x153e18a854e981f 0x11ba50cca5d1431 0x2dca096c447025a) (w 0x7744ae4b738072 0x6d42f641dd82c6 0x8cc110865092bb 0x8b43264c118dba)) (q (w 0x30466088227043a 0x304e35f822d0cb1 0x1b54383822701e9 0x305610e897c81eb) (w 0x2d9e27a8b670025 0x2bde57b84a106d5 0x56254bc2e7152d 0x57c0694c1780c2))) (q (q (w 0x1dc42a412b8256 0x154137415f82fa 0x282e5068a0a9833 0x245a509c1ad1425) (w 0xb7c5ee4c1b8466 0x2f761d483ab05e2 0x1e324aec1ad12b9 0x29741a1478d806e)) (q (w 0x30760d983ae94bb 0x4be020812f012d 0x15f42c1841d0869 0x199c176826e883b) (w 0xcaa01bc0370076 0x18413b4c1f861a 0x2136278884c9843 0x2e32514c3151451))))) (q (q (q (q (w 0x33c4c04b8d8632 0x260e06789829303 0x2d625fec52f17f9 0x124454e4b598b52) (w 0x4ae190812a953b 0x214a48cc00f1231 0x21c45b44853800e 0x2e565a18b9496d3)) (q (w 0xbfa1d0c52f0741 0x109c58f42ff800e 0x2b3e0678ace963f 0xb2257bc31715ed) (w 0xc5c51f42c9863e 0x2e2e2d58b8a9847 0x2e6a5cac31d1729 0x14bc4264b9b85ae))) (q (q (w 0x309658f8584909b 0x3052613c227122d 0x8e419a4c15845a 0x2942615c0f91853) (w 0x3c44bd4a518846 0x1745a24c2d820a 0x12d40ee4b4580ca 0x3bc080897a83bb)) (q (w 0x16607d8058985f 0x4a618c31f0cc9 0xbac60e40318062 0x20dc5f58a5685d7) (w 0x29125f5c3c70a66 0x30ce19c83310632 0xb260f8828b0591 0x30d65ec80ef0025)))) (q (q (q (w 0x23fa3facbd90fe9 0x4043484ad595aa 0x4040c14c3781de 0x30d661a84569873) (w 0x29164388a451749 0x30ee5b880d912dd 0x45456a4c3d9586 0x30fe275851495ab)) (q (w 0x310608280f10d21 0x2dfa621c4230bb5 0xc5c3e84b7f862a 0x1fc63f884a2988b) (w 0x19c013802514ad 0xf1c20784090166 0x9241238904804b 0x16da013c3410686))) (q (q (w 0x1c4bd40678ab6 0xf7c38c4249801a 0x48432e471f8e3e 0x263c0fd832892f7) (w 0x8341974c478bae 0x141e28385089893 0x7c20afc15f0301 0x15642de41f184a2)) (q (w 0x312e25085a084a3 0x15f2626c55d0b79 0x127c2e54c4f857a 0x314e32584c298a3) (w 0xa7414d801d00e1 0x1c63458806803b 0x196a614c0ff1851 0x31563d8800710ee))))))) (q (q (q (q (q (q (w 0x28f262bc49d0b41 0x28cc4034c59845a 0x1dc40384a33956a 0x28ce2d78a3280e3) (w 0x2f821a3c18b068d 0xf5c3b54c5b86de 0x317e0da8b0098bb 0x1cc2165c2cb0ae1)) (q (w 0xdc439b483d907a 0x219e43386da98c3 0x172a631c3990695 0x16b456a44d389a6) (w 0xc1c184872495ab 0x24cc2b785c898cb 0x16444564c67812e 0x15c6288857098d3))) (q (q (w 0x219e3cc81b110cd 0x5f2222c44515d1 0xd4a635c1810152 0x194a636c257073e) (w 0x2bca076c0ff01da 0x83456040ff8426 0x2bce48381fb120e 0xa7414f81e30509)) (q (w 0x16f42db8a33084a 0x2f52142cae30aaa 0x7842e8429f894a 0xcac06c8c469467) (w 0x2dc0ed4c6f931e 0x66e0cd8b3483b7 0x21ae058886b04f1 0x21ca59ac9a70b6d)))) (q (q (q (w 0x78c2eb48738902 0x31ce2a6878098e3 0x1a440eec32503b9 0xca63ac871186e) (w 0x2db24cec079133a 0x2d2a5b6c079096a 0xc741cc839511de 0x29361b98a4c9697)) (q (w 0x96c477859d0a51 0x21dc1b787a698ef 0x257430c828498f3 0xebc0d687a706ee) (w 0x1cb459882859186 0x1c04343876f074a 0xe645f046198f0a 0xddc50988dc98f7))) (q (q (w 0xcac0708c6f171e 0x16c45d9870098fb 0x18643c28c7b0e82 0x17240cd87409767) (w 0x16dc1b785b1069a 0xc5440185550f4e 0x2ecc30c8701026e 0x15742ed419b8f0a)) (q (w 0x16c441c89bf0b6e 0x291c2de4bb395c6 0x2cc42aa85810fde 0x1d041cc85c90ace) (w 0x2b8c3b783a51766 0x18640cd87170e02 0x6d4579419b8f0a 0x29543d383af06f2))))) (q (q (q (q (w 0x13640ca81da8c33 0x132c21f846f10e6 0x2b4c25681db8902 0x1ec2523c481087e) (w 0x76c43b85c705a2 0x15542de84a510e6 0x1204265843f12ea 0x21ca0edc137074a)) (q (w 0xeac36081a70976 0x76e0ed8a4b11c6 0x11f42f88c5308c9 0x2a8436886cd022a) (w 0x198c57188ab0aba 0x1ec616b83a88d9b 0x130c232487386ee 0x16da455c58f10ef))) (q (q (w 0x192c4558975942a 0xa5a525c5f10bc2 0xa5e2d8830f06e2 0x40c622892b1821) (w 0xc3c1b888fe9257 0x12ec49586f91543 0x24ae0d381b10d82 0x19dc39f82e70509)) (q (w 0x21cc5d686cc850b 0x6b40d88297050a 0x29bc2db4285836a 0xa143628555175a) (w 0xa1639788dd0362 0x17c432588ab1669 0x19ac1d783ab06f2 0x317c4958a550dfe)))) (q (q (q (w 0x1bdc381811508fa 0x66c0ed872f050a 0x10a42158468850b 0xc1c45e42979496) (w 0x11f443982970cde 0x8345614297822a 0x186438c464b98de 0xe943458b330ee2)) (q (w 0x23740d681b5052e 0x2ecc62788b0852f 0x237462f87a7035a 0x1cac38682e70aaa) (w 0xa5e39782970ce6 0xde40f08c5f1581 0x2e3c1a2890706ee 0xc1c08a832b01c2))) (q (q (w 0x1bfc37b86f50e06 0x1cbc14282970cd6 0x30520edc19b03b6 0xdc43a48c4512be) (w 0x3174126428586de 0x284c26e8613091a 0x1eac16b83110982 0xea456a88ff067e)) (q (w 0x6c436c84bb050a 0x1a5c3bc88dd034e 0x291c3c7847d022a 0x1c240cd83a5026e) (w 0x1e3a142c1db0e6e 0x1c841838c7918fa 0x1a5c3848737050a 0x16620edc1db0ef2)))))) (q (q (q (q (q (w 0x257c46c42858186 0x1d141b789cf188a 0xb9c46183a9075e 0x66e0ed819b0e0a) (w 0x1dcc14bc64b1425 0x21cc5ad83ab0e36 0x1dcc347829685af 0xb5c1bb88dd0e36)) (q (w 0x66e0ed819b0e0a 0x283a14bc1b517cd 0x66c39842d786f2 0x66e0ed879703b6) (w 0xd2a0edc18b1801 0x169447e4311862a 0x18660ea8798867f 0x79e0f381eb0695))) (q (q (w 0x7ae07e848f02b1 0x310a366c5b11779 0x16dc1ac85b90a7a 0x8e4317453d8b62) (w 0x128a397c8a5044a 0x1c1a39fc441096a 0x19a455cb1315c6 0x9644db40678b62)) (q (w 0xfc02e8012917b 0x24ae0208a1e91fb 0x1cea4dbc55b1175 0x1d5c3ad86fb00ce) (w 0x283e132819a80cf 0x245a50fc2531231 0x3bc0ee4a4781e2 0x1d6c2b185c483bb)))) (q (q (q (w 0x89437d8757136e 0x3c4336822103e6 0x19f42ff4a4b805a 0x2b4c259806695a7) (w 0x89411081e91496 0xb601680f10cda 0x1c440f980d5065d 0x1534583402d805a)) (q (w 0x1bec4fc89d49497 0x21ee18a887a93ab 0xe1250bca170a19 0x1f221c2caef0512) (w 0x6ac55a4ad38612 0x30fa579c3a90756 0x311434f4b358ad2 0x16142b58b1e9767))) (q (q (w 0x8f44d44bbd8afa 0x26a6187834106b2 0x1a8a5f3c18b0f19 0xb2c2e44c0190e2) (w 0x189431e4c1186ca 0xbbc16e8806982b 0x99e1338344987f 0x11a24a7c2d3129d)) (q (w 0x45456a898b0a42 0xc3c5038bb48a43 0x4041e6845c95ab 0x314e100826a976b) (w 0x9ba164c31f0591 0x31be0298c5d85de 0x90e2b582430a35 0x167c21d8921069d))))) (q (q (q (q (w 0x31e600f8ac09243 0x260263dc2e70b09 0x87c3174c7d847a 0x2fac2998a671142) (w 0x31fe63283288c5f 0x29ae0a380c714d5 0x2ee44038ab51839 0xde45794c819566)) (q (w 0x320e52a8bb91902 0x46a42cc1d110b1 0x46e1a28341031a 0x59c0c0894902bd) (w 0x6062a0850682bf 0xeec1d981d3070d 0xb7417785f08a0f 0x20bc40b81548be3))) (q (q (w 0x1942428129157a 0x190e2788642902f 0x20e45898c430b6d 0x14c413e49498b62) (w 0x15545834c4380ca 0x307e06c8c1e990b 0x2442642c2011909 0x9145b94911878e)) (q (w 0xf5c2904b738be6 0x43c1ed45218b46 0x1b32087c46508c6 0xc242d885b70aa6) (w 0x26de10289b687b7 0x9c40c582b90f19 0xb52643c3a904d6 0x29242de42d5935a)))) (q (q (q (w 0x5fa4d6c5551566 0x1e461c4385870a 0x2f144a785b69493 0x5cc528494f8b62) (w 0xeac2db85b9018a 0x169c1a1835b030e 0x3162d88371061e 0xc7c1298c210ed1)) (q (w 0x1e8c545879482e7 0x3e41e9840a86b7 0x1e8e2ad8ac68f2b 0xeec1da838d1059) (w 0x3086082833894a3 0x30e608881a9027d 0x2e0a5bdc1af16f5 0xb8c1014b83862e))) (q (q (w 0x26be2aa89ae8407 0x259a644c36f0685 0x3846244c8b847a 0x3236184835e9893) (w 0x323e21f848508ad 0xe1a5f5c49117d5 0x32461dd83b505fa 0x1f653d816700f9)) (q (w 0x1e0a533c49114cd 0x2a9c45447838456 0xe0c18e83649153 0x113c229815894f7) (w 0x83c2a88964889f 0x35453e44538f92 0xdee1bd824c92cb 0xcbc18582130f6d)))))))) (q (q (q (q (q (q (q (w 0x15242ac8c1f0656 0x121c318454981be 0x122c41984728ab3 0x7bc4bb48338906) (w 0x172c24f836906ce 0x2ee42ac41ef8b92 0xaf458f449f9566 0x15662be85850316)) (q (w 0x55a53ecc87075d 0xfc020848f1136 0x19e43fd869c954f 0x24404580430082) (w 0x2d0a649c6750126 0x12043484a299452 0x1c020800d0ff2 0x1a725a1c045001e))) (q (q (w 0x10c0208351071e 0x2d0c32e4c958cea 0x2d0e0078007001a 0x204c1a8836f154d) (w 0x24402186750082 0x34348808b0126 0x1f02553c00f000e 0xfc02083ab0f8a)) (q (w 0x1a1401a8a3a8f8b 0x242c29c85149477 0xd6c34083d70bb6 0x252434a896b1222) (w 0x19d40228685006a 0x22c04980911026 0x26fc32c84230b4a 0x1c006800f1926)))) (q (q (q (w 0x19a406a80e10d22 0xc2451d832b183e 0x3400385b90b6e 0x16c4346800f0492) (w 0x28a433840359926 0x19d40038aa7006a 0x19f201acb430d32 0x2d2201ac035192a)) (q (w 0x1ff432c4681871e 0x1f141d582490362 0xc541b786711026 0x10c020834f06a2) (w 0x19d404980910116 0x1c33680351926 0x266a01ac00f001a 0x1a0432946858ff2))) (q (q (w 0x3c003800d006a 0x1c34840358cea 0x197233ac00f001a 0x1a060078007001a) (w 0x24ac34ac0d50655 0x19c401a830708ee 0x1a6407e892a8d33 0x3434284770d02)) (q (w 0x11400780070082 0x1fe2340c68108ee 0x208a022c0450082 0x384539449b8936) (w 0x224401184fa8d0b 0x1f1602a88b88d33 0xe24414cc511051 0x244045867915ae))))) (q (q (q (q (w 0x7aa33cc0070126 0x2fbc47f41eb83ae 0x24440981eb0492 0xfc33a808b0126) (w 0x1a3401a830f001e 0x7ae34e86791686 0x19f20bbc1770285 0x23cc40941eb83d6)) (q (w 0x19e604580930122 0x6c409f80d50665 0x3c00686790cb2 0x454550800715ae) (w 0x7ac01a8b430d1a 0x123c41141eb8d02 0x7ac33080fd0cea 0x22c04980911026))) (q (q (w 0x2444098675095a 0x19b20f5c08b0126 0x5440d381d716c2 0x1984195848f01aa) (w 0x1c020800d137e 0xc1c33a803f001e 0x19e601a81eb0ce2 0x1a0601f804110dd)) (q (w 0x2a8433e88590ca5 0x11434686810492 0x203433c8659006a 0x19d4003800d001e) (w 0xdbc4e98652808b 0x1204124868d171e 0x7ac3388675091e 0x1c006800f006a)))) (q (q (q (w 0x1a0606a87c08cf3 0x7ac3388679008a 0x3c003800d101a 0x6260c483aa808b) (w 0x1c00680450cb9 0x123c4104045801e 0x10406f88130cc2 0x24c048808b007e)) (q (w 0x12ec4ac404181aa 0x10432c81d101aa 0x19c401a83070656 0x34007867503d6) (w 0x1974022867d000e 0x1060078007001a 0x1984247849b1349 0x24c048881301be))) (q (q (w 0xcac06a86530116 0x1c006800f0cb2 0xd40f58671060e 0x99c334408b8cea) (w 0xb4c62a8277022a 0xeac1d7824906de 0x10c01f81a70396 0xc1c19481f30126)) (q (w 0x10433a808b0ca6 0xd40f586710b4e 0x25640078007001a 0x22c258832b01aa) (w 0x7ac3388307008a 0x1722003c0350cea 0x144429b400d8712 0xd628883e2801f)))))) (q (q (q (q (q (w 0xf9201fc5110a69 0x13c41ad40418a22 0x116292835a8087 0xd6a045c52906b5) (w 0x14ac1ad40918a4e 0x7ae28882628127 0x1882124c51104c1 0x14b41ad42618a22)) (q (w 0x99e298835a84c7 0xd6a1f1c52f06b5 0x96c1ad43e58a3a 0x126e27a835a84b7) (w 0xd6a278c56f06b5 0x97c1ad43df87be 0x95612a835a84bf 0xd6a12cc25906b5))) (q (q (w 0x22941ad44f59082 0x149648f835a8a3b 0xd6a293c92f06b5 0x288c1ad45299396) (w 0x14b6423835a8a57 0xd6a297c85106b5 0x2c6c1ad4531960a 0x14de540835a8a6b)) (q (w 0xd6a2b7c92d06b5 0x2f941ad462197b6 0x19a645f835a8cc3 0xd6a338c80106b5) (w 0x2ff41ad43a18742 0x19e643f835a8ceb 0xd6a33ecb2f06b5 0xcb41ad468d92a2)))) (q (q (q (w 0x1a763f9835a865b 0xd6a3f9cb2306b5 0x2ebc1ad480194d2 0x204e426835a901b) (w 0xd6a410c96b06b5 0x2d9c1ad484191de 0x213663b835a908f 0xd6a428cc6706b5)) (q (w 0x310c1ad472f8e5e 0x21be2888c1090b3 0xd6a321c64306b5 0x1444165435b917a) (w 0x14462888a8a8597 0x11c2009c0070025 0x96c04541318262 0x1a140ff8b748117))) (q (q (w 0x2c2444285bd0652 0x223a238cb13183e 0xdcc3d8487f8072 0x7ec19589e118f2) (w 0x25d23d8c3090652 0xa5c3d8488f8b62 0x15416a8140852f 0x36c62342d593fe)) (q (w 0x241c3dc8989041a 0x25e00380968f63 0xe1a408c0071021 0x1c1cb4387800e) (w 0x21560038854872f 0x24f244ac0071129 0x1c42e48a5800e 0x21e6003887890bb))))) (q (q (q (q (w 0xb0a45cc0071265 0x1c2ff42c3800e 0x215e00388568bff 0x5aa45ec00711f5) (w 0x1c4ec416b800e 0x217e003885e917f 0x2bba3f4c0070fd1 0x1c55648ef800e)) (q (w 0x64e003819291e7 0x20b247dc00716a1 0x1c53a482d800e 0x1fae00387ea9217) (w 0x26821d0c0070741 0x1c3e64911800e 0x104600384108f9b 0x2fc23d7c0070f5d))) (q (q (w 0x1c406491f800e 0x211e0038846901b 0x30d23fac0070fe9 0x1c428492b800e) (w 0x21ae003886a90a3 0x18ba283c0070a0d 0x1c018462f800e 0x222e003888a8063)) (q (w 0x1fb20afc00702bd 0x1c1c247ed800e 0x24b60038bea870b 0x24ea497c0071921) (w 0x1c5284933800e 0xc8c14681f0800f 0x141c0e088bc83e3 0x2d404b41c1925e)))) (q (q (q (w 0xa361da82c1032a 0xddc47084870915 0x1ef2160cacf06f2 0x15ac60741898312) (w 0x1ef609280968a0f 0x96c42c493b90a6 0xebc1008c86927b 0x25661b78c7c92a3)) (q (w 0x2fb24b5c1611059 0xb8c62949758646 0x18ee31d841c9337 0xeaa4d0c38706cd) (w 0x145a4d2c3750356 0x272e2b381e103ca 0xea23cbc7ff0f2d 0x2694578837315f2))) (q (q (w 0x20524e9c4e7019e 0xd455e49d98966 0xc7c2d04a23902e 0x6bc4824a298936) (w 0x18ba51dc1450282 0x110c334462f8922 0x2d3a334c25b0cf2 0xbdc0c94a518062)) (q (w 0x2ca41c188b7076a 0x217426980968327 0x1f6259807c85ef 0x1fdc34888d91841) (w 0xb7c1bb83ac8707 0x12ce41e88e2875b 0x1682269c3151855 0xa545cb48b78086))))))) (q (q (q (q (q (q (w 0x1e5e3cb877e94d3 0x1cbe39780f11019 0x29ce18c831b0d21 0x25da53ac49b0fc5) (w 0xecc2e481e90542 0xa8645983891706 0xf1c52b844b08b5 0x1c1464286ec8897)) (q (w 0x10942de49778f2e 0xadc3d8829d003a 0x17a4126808105b2 0x2fc00289250c2a) (w 0x1e5c2aa87730d1e 0xc1c10681fb0656 0x9a002c90704ca 0x106c072858505d2))) (q (q (w 0x16bc05f87b70b7a 0x15542db832b0f62 0x91c06783070686 0x14483820d1302) (w 0x1a3c1a1898112ee 0x1e5c38280cf0ee6 0x2c7c1d74005860e 0x172464185670b02)) (q (w 0x1e643cb87730d1e 0xdbc173837906ee 0x763cb81370aaa 0x5f2013c4a50b79) (w 0x72425283b112d6 0x35436987450b7a 0x16dc19587b10b62 0x1dcc347801d0eaa)))) (q (q (q (w 0x1554002836f060e 0x1e5c3828c850dda 0x16cc2b28642803b 0x2c243c98c850dda) (w 0xfca123c7970e0a 0x1e245ea8765132a 0x6441a2851308d6 0xdfc252857b031a)) (q (w 0x1eb42de841f0836 0x16bc3cc87b70336 0x16dc447858d0b1e 0x1dfc2ef861b048e) (w 0x192c0f9820d03f6 0x2c243c98907183e 0x1dcc3478c850dda 0xc1c19d80cf0b66))) (q (q (w 0x1e5c3828555000a 0x1d52002c01d0d6a 0x18c4147841b18f6 0x16f43d986d30e8a) (w 0x1bb4325898915c6 0x1dcc3478555190a 0x1439887970e0a 0xc74631401d8d6a)) (q (w 0x1da445a87548337 0x1d1418e839913b6 0x1bb42aa85b70b62 0x743828797190a) (w 0x163cc80050e62 0x1e4a00ec5b11159 0x236437681bb136e 0x134c1178bd68377))))) (q (q (q (q (w 0xa3e2538c4c848f 0x16dc2d88b890e89 0x74c60b42b78f2e 0xb6629988cc83a7) (w 0xba600288270e35 0x2ee44c480231819 0x16dc2c684fb09fa 0xec617189ac86ff)) (q (w 0x1e5c38281bb05d1 0x6ee002871b0022 0x10d2174cc410669 0x106620c83c3182a) (w 0x6ec3bf8c41056d 0x1c6c38287970aaa 0x12cc3694005800a 0x221c1b783aa8377))) (q (q (w 0x89c4e789171882 0x238a15bc77f000a 0xc54174863306de 0x1b4c3bf82b70376) (w 0x16da0ddc005044e 0x37c19585910a92 0x266414f8994856f 0x1e5c09b813f124e)) (q (w 0x129c0c68ab4853f 0xa7c49383af0756 0x1a3c3b982b70f26 0x1b4c0dd871b01be) (w 0x6ee3bf8797139e 0x1ecc1b985531411 0x1dcc34783db13c2 0xa7e3cb8ab318be)))) (q (q (q (w 0x125215bc1e31919 0x30dc34883cd096a 0xa7c3a2887103ba 0x1dfc09b83a5000a) (w 0x12d461b845a83bb 0x14cc285859b09e6 0xa7e002822b078e 0x20f43a283050a79)) (q (w 0x1c6c5bf8c450fa2 0x1dcc115829f03ba 0x5bc3bf80050f2e 0x1e44a741dd8376) (w 0x153c3a28a730e62 0x143cb8c450fa2 0x16345ab88f8853f 0x307c55988ad03fe))) (q (q (w 0x1d9414f871b1496 0x1e5c3bf87730d1e 0xba60ee87930376 0x11c4212c41f0c45) (w 0x7fc2c684fb183e 0x153452585b70426 0x11ac14f871a88d7 0x1dcc34782e907ce)) (q (w 0x1e4c0dd87970efe 0x31d4002429f83ba 0xba44a4874485d3 0x7743c9829f0452) (w 0x4dc3bf81bb02de 0xe9400287970ee6 0x77645687968377 0x1c6a14fc3211755)))))) (q (q (q (q (q (w 0x140f982271126 0xb340f542e98e8a 0x167427987990ed2 0x184166c6430a12) (w 0x2ec213cc2790502 0x11c63a28731107a 0x143434882cb0551 0x22e42ce83210b92)) (q (w 0x1e640b980050ed2 0x61c1b98a088553 0x26438d830907b6 0x11c40b982a9048e) (w 0xba43b9868f047a 0x16e42db84230a82 0x16c40ee87931566 0x6ec35a87990e8a))) (q (q (w 0x1b32123c5a30f2e 0xaa4398883d061e 0xf8c123827700c2 0xba43b9868f04f2) (w 0x16e42db84230a82 0x1d142d881dd0f26 0x91e3cb81bb0d6a 0x4941a882750599)) (q (w 0x2f141d4873106de 0xba40dd86b50e8a 0xbec179809705a6 0x7743c98247000a) (w 0x1d142d885b70a82 0x48443441dd8f2e 0xcac0c48342848f 0x62618380cf120e)))) (q (q (q (w 0x9d62db85910655 0x1b4c6418b4b0e61 0x1e5c0ee87730d1e 0xe6443742798f32) (w 0x21540be42a9863a 0x58c25a82cd98d6 0x1443889750d22 0x2f2c17d809685d3)) (q (w 0x17403c899d02f2 0x9e407b82e90452 0x6ec35a81dd0efe 0x6ee00287970b66) (w 0x1417c88fb0f31 0x29220eec1bb0eaa 0xf6e3488279896a 0xbe41d983890f31))) (q (q (w 0x6ee0dd8755000a 0x38c0ba82b7042d 0x5d62d888930f82 0x5d438d80fd1741) (w 0x16e43bf86310c12 0x16dc2a685530a8a 0x99400282950ee6 0x1b4c0dd87450b62)) (q (w 0xe0a0bac79703ba 0x26fc38d877f162e 0x5d435a88ad0f26 0x1b4c0dd87450b62) (w 0x25a0bac79703ba 0x2dda0ddc2fb05e6 0x7760de88ef117a 0xf6a15bcb6f0305))))) (q (q (q (q (w 0xdbc0d3887112be 0x2d1c4de83af0e8a 0x1b4c5c8877f000a 0x1a3c0ba86ed0582) (w 0x9e417442c18ee6 0xba213cc77f000a 0x2f143a28c450466 0x1c6c64186d30206)) (q (w 0x1e5c3b9868f0582 0x5d45c8877f000a 0x1dc61b82b68583 0x141cb8871096a) (w 0x127c38d42b78efe 0xae413581f314b2 0xebc35a818b1162 0x1b4c1758a370752))) (q (q (w 0x1dfc3b9868f056e 0xd5416087311722 0xade0ba86ed0f2e 0x3f419a88ad13e1) (w 0x1d142d88005052a 0x1cc418a8797056e 0x1ad2160c77f0582 0x127c38d82c1146e)) (q (w 0x1bb43b9868f0da6 0x2fa2160c79702ea 0x1dcc16085b102de 0xade3cb82b70e8a) (w 0x151424f85db0b71 0x1dcc34785b70aa6 0x1e5c0ba86ed0b62 0x8dc0ee82788583)))) (q (q (q (w 0x21c461b82e900f2 0x2c1a0eec77f000a 0x1b4a13cc54d0412 0x9e43c981dd093e) (w 0x1dcc34782c10e8a 0x1d540ba86ed0f2e 0xef456541dd856e 0x3c40f989f108b6)) (q (w 0xa543cb8a470886 0x77438d877f000a 0xa2c5c187988583 0x77438d80050d22) (w 0xade16082b70eaa 0x16ea160c1051835 0x7cc4f882e98a9a 0x12943cb8295122e))) (q (q (w 0x77438d82c1056e 0x17fa1c1c0050efe 0xadc1c18c410516 0x1c6c3bf80050582) (w 0x26544ff42b783ba 0x281c5088a09078e 0x154c2a2879311aa 0x169c2db85410a9a)) (q (w 0x1ad411089cd0e62 0x40c07e8c410da6 0x1c6c3bf800501aa 0x16c40ba86ed03ba) (w 0x5d63cb82b70e8a 0x261c28684a51299 0x301c110c59d079a 0x1d142d8833714e6)))))))))) (q (q (q (q (q (q (w 0x1c6c3bf8175056e 0x16d21c1c79703ba 0x15341de84431106 0x8cc4f88acb0d22) (w 0x5d4427838303e6 0x1c6c15b87450b62 0x1414a879703ba 0x82458640058efe)) (q (w 0xf1c248881082eb 0x21c4220892a83bb 0x10a42168514856f 0xf6e23c8bba8707) (w 0x11c600285110ef5 0xe0e23185930705 0xfe224aca990789 0x279a259c47f00aa))) (q (q (w 0x1cac1838345159a 0x132c237810b0252 0x14460678771087e 0x11e4002876f0ef6) (w 0x10a425986af08ee 0x7dc24a453d884e 0x165c21e83290412 0x14247851108c6)) (q (w 0x1a0c21584290ef6 0x1343b780cf0826 0x1abc29e83f907e6 0x13621484270966) (w 0x1de224ac22b0c85 0x14462a684b38f6a 0x125437f85550965 0x11c451285110eea)))) (q (q (q (w 0x136002804d0dce 0x1dbc02685411449 0x12be2578004809b 0x12246c48d0009) (w 0x12e400241d183a2 0x123e24780048967 0x120e7c1cf0009 0x12ec00241cb8396)) (q (w 0x12ee26580048973 0x12263c4c70009 0x133c00244c98992 0x133626680048997) (w 0x12267c4d50009 0x124c0024437886e 0x122624480048927 0x12240c4810009))) (q (q (w 0x75c00244d589ae 0x12b6256800483af 0x12258c4b10009 0x71400244c5898a) (w 0x6fe0df8004838b 0x120ecc1d90009 0x138c00241d583aa 0x136626c800489af)) (q (w 0x1226ec4dd0009 0x136c00244df89be 0x16270800489b7 0x48a25ec4b30979) (w 0x16a45dd4123896a 0xee01d889689c3 0xf6a03ec81900f9 0x10a45b944e38b52))))) (q (q (q (q (w 0x148623d85208a23 0xdfa29ec2b3189d 0x12bc2e1437f8a9a 0x11b61ef846c8a93) (w 0x27122c0c4bb12a9 0x12ec03845b585da 0x10ac21483828b77 0xb442b843838b52)) (q (w 0x137405b84d88b53 0xb4404b84ad016f 0x11bc2e585c70342 0x6863bd8481087e) (w 0x2202168c4ad08a9 0x28842f4c2630086 0x21404185410a9a 0x1de420a8413010e))) (q (q (w 0x1343af84710a92 0x3f45b2404d944a 0x103c204822f0472 0x1cbc1e3851d101a) (w 0x15345124409891a 0x1dd42a4877908e3 0x76405680048c37 0xaac16585cd10ba)) (q (w 0xb4c37f8235054e 0x15ec4f385410aaa 0x15243bc842d084e 0xb2e30d804d0e2a) (w 0xb42204c2630811 0x118c1f9843b077a 0xb2c204875f08f2 0x1c542158429084e)))) (q (q (q (w 0x186c3b885a5009a 0x1d7a165c77b0342 0x14241c1853308f2 0x1bfc3738235092a) (w 0x279c2a0855505da 0xb2c3a787770af6 0x13438a842d084e 0x1de40d0861b0ee2)) (q (w 0x208437342cb8a92 0xfe408a80550e56 0x1d7c1f0838308d2 0x11dc247848d0d5e) (w 0x1dc430d85a50596 0x10ac21484270342 0xb2e21f8a648343 0x11521c1c5bb0ef5))) (q (q (w 0x15ea215c497093a 0x109c3bb83f31206 0x1aba1f9c42d0852 0x11e423f80711216) (w 0x214041822f07e6 0x1c620a8413010e 0x20c1f984790705 0x10542098087010a)) (q (w 0x8d44d786fe8107 0x109c03886e70106 0x13438a85490ef2 0x12341e3842a809b) (w 0x1360d0804d0ebe 0x1de402684710ee9 0x8bc5e9404d8a92 0x136026876e80e3)))))) (q (q (w 0x23fa041c4930821 0xc02042c30f06de 0x2c743674087812a 0xc060d384d68343) (w 0xf821c1c25b0d39 0xfce410825b11ce 0x2412208c04d1161 0x1344c44413809a)) (w 0x109e02689a6882b 0x214c04d12fd 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,122060287901856),(3,106115154387104),(6,140203706032315),(7,128106527785063),(9,10872832132),(14,8389435451),(18,574473397201542202150809305240),(19,14832083052),(21,125357748953229),(22,959372284820365376),(24,108312969625746),(26,13423403111),(27,11274821639),(29,16322195845417702990692356),(31,128108407095399),(32,14362927207),(33,15369789542),(34,1071984269831225446),(38,79),(43,9740205143287027277828),(44,7969952794534355280005),(45,1044930232648343685),(47,8449545644995675234437),(51,9298185939430254411840),(52,70125076996477583451422852),(53,900812294115631236),(55,346803562606788637),(56,1031423831812808851),(57,5903665253400882323589),(61,108312365498509),(62,9335083942722239963284),(65,8449514118148009566361),(66,860235361543446553),(67,97318323159199),(68,14610172612439680614406),(69,8560307172580951138406),(72,1071984269830963302),(73,1071980969417031782),(75,11678236816),(88,1044928033423917201),(91,122060556402833),(98,562992838737354807),(100,122060555853971),(103,974901),(114,10276902592490412856885252),(118,1144013822027341973),(122,68915450200581002192322588),(127,14647169687227289714694),(131,6641530511650326749316),(132,7822230220408129495172),(135,160630226750393618919425751951376499392516),(140,10256632915856673923090),(141,688330328327437770552456183826),(142,10256777044239291965458),(143,64382199801014222205427859),(145,122060086403229),(147,17114341559),(149,7748456757111532191891),(150,999917878961954963),(151,968374536876777616),(152,65289927305006456155340946),(153,963857191877664914),(154,963870386419859607),(166,109961968525449),(173,89070979195029),(175,990894733969825940),(181,102815210102916),(185,77075773301490041740353689),(186,37782658456569961783730182),(187,28110772063615235758661640),(188,6899798442230055862412),(192,8560320698774942449773),(195,549474892626935839),(196,2877984843563021017094),(201,106115422937257),(204,10805829785),(205,140200283398310),(208,954848893110493205),(220,193137990638882247014594248710),(221,97318390276254),(223,10805829789),(224,106115422855321),(225,7822198699059364118669),(226,12953329823),(229,10805813401),(231,10805813393),(232,12953329821),(233,7969862727489610219665),(234,10805780625),(235,12953329817),(236,12953329809),(237,396351403905458184),(238,8449631219985866236036),(243,104465886912675),(245,819750800901554279),(247,140200484757676),(248,8338770590665645785251),(250,247724370804678691),(257,24741763293189),(272,567040919897271695007047196794),(285,1026915284316102803),(289,531481385576554537),(291,1148520721598849171),(292,783718705347706983),(293,10846928735012546469922),(294,10847144907794660253730),(295,10847144912193109418018),(296,68726255485005),(298,92919941062758),(300,96218610196582),(301,100616656707686),(303,100616522457190),(304,100067035111527),(305,128108474212454),(307,128106594902118),(313,53501203269633363779174548),(314,68726724927508),(316,68726255165481),(322,4501537032620585689107),(326,869299193566781591),(327,68724644487197),(331,23576451824956369241579526),(335,100616455266451),(336,140200686084277),(340,140200283398247),(347,8117540287062253871261),(351,102266461061291),(352,959369537115234437),(353,12819243169),(355,11544125607),(356,628941851350155384352299843747),(357,8412706208291262996680),(358,8117409663429593219220),(360,118761551708356),(362,14623090162339029558311796998286770180),(363,35737819144217),(364,8449626709787021705349),(372,68726255484964),(373,35736879603729),(379,140200685977744),(383,65289041676625739242455173),(384,120960776273953),(392,104465887043750),(406,1031424931995656294),(415,463924643527991334),(419,396351403905458196),(420,842273747377660054),(429,9408857408767146664038),(445,727939573032759270589312852002),(447,563005483993595933),(449,1071982617677865062),(450,66498041364285305107202188),(451,106115691405456),(458,102816619552937),(459,842273747243344016),(464,8449433037409784873062),(470,35737819275296),(472,562992837395030044),(487,116561655931021),(492,179226167279687),(493,4353895523839958990921),(494,12027736547205984059400),(495,118210990497894),(496,14362935495),(497,128108473950310),(498,131407277514854),(505,8449509606301105283174),(516,1031441426146566246),(518,35667112104275345483808790),(520,19042721724462630468452358),(521,16624427273292065200537604),(522,217711691792413),(523,222658218803276),(524,364831156866252804),(526,1513269952768245776),(528,32945885226412326380421124),(530,28110181947953809681596420),(531,4612176946524187770886),(532,20771398479242696534620752542689181700),(538,1513254010118275088),(539,14027399313),(546,140202229817494),(549,70126147137343280607690900),(550,8707894648615906992292),(551,8154420255612885737608),(553,6778429485),(565,37782658456580407949467654),(566,9408812373322977845350),(569,1787958191540379654),(576,14564384981),(577,3557007379),(579,1787958191875923974),(580,14564384921),(581,119686534126683053747314694),(582,14564368585),(583,14564368537),(585,14564270233),(586,1062975417752035430),(589,15235047526),(591,4612037328338132639750),(598,1810645),(599,2072797),(600,1810589),(604,14832803997),(605,17114587351),(606,16980353052),(609,23488880670),(610,1827031),(611,2089183),(612,1826975),(613,17114587295),(614,14967038111),(615,14967087265),(616,1026922973514604573),(617,1031424932129742981),(618,14967054497),(619,120960776274080),(620,122060556402896),(621,999920078052524192),(622,122060556402848),(623,122060556337312),(624,3800452665933491224649),(625,463922444504809545),(631,14905446649199623692322),(632,140203772993638),(634,7969961829224621981798),(636,454901499743821865),(639,454917443333562373),(643,531481387455733807),(648,1744463027303781914697658664108048),(654,1031441426146426982),(655,1026906485336940572),(656,9408303396187145691161),(657,7933059319033064849561),(658,115460667629670),(659,9408884436961980653670),(660,70126146605849796980318256),(661,1062975419631042662),(662,8560113501852780265574),(663,1062977070777794662),(664,140200685985894),(666,8449369985366539518054),(667,1031433177661751398),(670,7248273455),(673,217710617993294),(676,253),(679,100617462063273),(684,32643321635539201055457286),(694,1648378493627318318),(695,842268249416818790),(696,16040444007),(704,9408812373322172391577),(708,35737148137504),(709,7084364964907732607040),(724,16040583271),(730,328798509677707289),(744,247601307516997993676629131268),(745,1769933346462285828),(746,10276976397484404739457028),(747,1787947744971767812),(748,1805962143481249796),(749,477432693027078172),(750,15053020601789300105250),(751,1841990940500213764),(752,15089787958356128956422),(754,3252489),(755,2760969),(756,1062975420436652134),(757,193132549993065123368197554182),(758,14462598659850004201478),(759,3186983),(760,14794640054826781884422),(761,3763523139640452431888),(762,463042169349179571497212215443),(764,3252503),(766,3219739),(767,121508585619588),(768,3350811),(769,7969898756287098986644),(772,3252517),(773,128759063745601487286313205764),(774,3350821),(775,216061149036620),(777,3252519),(779,3350823),(780,139648782508177),(783,3350847),(784,69218382631766610765037670),(785,22972247214591635689095172),(786,3252549),(788,25994561772635407880601604),(789,3252551),(791,69219342060636069860417682),(792,217710416478284),(793,104465886945443),(794,900808995714924616),(795,224307486244940),(797,1765471531900993552),(801,1062975417483559014),(806,774708206148550700),(808,756693807639068712),(809,139648849559684),(810,1026909785281298532),(812,729668911339962396),(813,963859390498111574),(814,116559105376388),(816,115461271609446),(818,810737003167514676),(820,8449568153096731041894),(822,864780198695960640),(824,8781668110260619231334),(826,1031432078418583654),(828,8449568167940607778918),(830,855784545856962662),(832,9999704117),(834,454892702778204165),(836,8117522257818525302825),(838,8560113507351143981158),(842,9999654962),(844,486445391383642117),(846,1071982616738316390),(860,531476438982516743),(875,76774907085816016391127186),(911,7416487432919978786868),(922,7379400247656378327068),(927,122060086157466),(940,7969961814379738636420),(945,954873079078248519),(948,9408663734191557648528),(961,9335083949869669654697),(966,23575750731575332442406921),(970,37887379405293939354674200972111290504),(973,1148536115768516755),(976,121510330073116),(977,68726255288365),(979,4362584109),(980,8449599696438547857609),(981,3468384250457521315862),(983,959382731254734996),(984,309517653696414466330771824646),(985,8389492795),(987,32039412254155436405604356),(988,3691421716),(989,7010586999660775391376),(990,824254399589310608),(991,15168135315),(992,3959857172),(993,55531981414441),(994,3800358072196287201305),(995,819744202422255670),(996,55528894382125),(997,29140413947945),(998,106114550341785),(999,495452587550883862),(1001,6235706646178032681105),(1002,70126147164364328548991108),(1003,990910679572750483),(1004,15905824890),(1005,999917878962200774),(1006,117661167190105),(1007,4353927053985890885673),(1008,2072685),(1009,15168348338),(1010,139104060350621),(1011,529894556218609826057891037206),(1012,12282388612),(1013,117110136389781),(1014,125906229436562),(1015,35737349365785),(1016,8191345276105998401687),(1017,100616253915238),(1018,8117540287063797440674),(1019,14295670931),(1020,972895731307823254),(1021,1148520721598955670),(1022,16980287645),(1023,2072789),(1024,8449433037409314996326),(1025,7896030721796641939608),(1026,9298190461722250543268),(1027,32039412254162034280759302),(1028,125908175700131),(1029,1026909235994984512),(1031,7859114700806403817619),(1033,1139536611417333862),(1034,139103590645933),(1035,7933059328928938008729),(1036,16980418733),(1037,7121258459103539544200),(1038,12147957907),(1039,779215655408902277),(1040,1031433178601300070),(1041,120960776315028),(1042,140202632290491),(1044,1148524020603773106),(1045,12148088995),(1046,106114751733918),(1047,100616656674966),(1048,824256599149428880),(1049,1582188897309901805532917474238470),(1050,30240126828564),(1051,8560320698775009566884),(1052,8389361723),(1053,842270998262923327),(1055,972894630654935187),(1056,855784546461098086),(1057,12818325545),(1058,104466155258003),(1059,68613218786218541195608166),(1060,1148518522240098457),(1061,12148121763),(1062,8560181067393338253414),(1063,99517413482644),(1064,1148518520897798246),(1065,6420228132309881241733),(1066,842270997658943632),(1067,12550824068),(1068,7416352317238737576038),(1069,7896021704150952878166),(1070,140200686117008),(1071,140200685969568),(1072,117108458356764),(1073,7896021708000048857174),(1074,1022438076189417620),(1075,1144053397935366169),(1076,140200283398294),(1077,8560068465856641007774),(1078,842273747578904726),(1079,1148522371134931047),(1080,102815948365981),(1081,35737819275309),(1082,16980476061),(1083,105785363044246049708556310),(1084,140200551866512),(1085,1031424932129874068),(1086,102816619552941),(1087,25993897523213369436422148),(1090,8389361715),(1091,104466155413667),(1092,7084364968756828586048),(1093,95668317429913),(1094,128107467563177),(1095,1837537372678873133),(1096,59380540940324),(1097,3959857188),(1098,131403519107230),(1100,8449581680390569140357),(1101,10805059646),(1102,193138293460687004226122088454),(1103,3431490758462818295878),(1104,8560320698775009304709),(1105,124259244089522),(1106,7010587004609315938448),(1107,120960574849172),(1108,9335011849388772073570),(1109,125355869315179),(1110,8389607525),(1111,193137991266184144307630505990),(1113,12550840484),(1115,125908175700070),(1116,140200551833744),(1117,68726725320740),(1118,106114751766686),(1119,106115154419872),(1120,1144031956787470359),(1121,8389091373),(1122,463904850171019305),(1123,968374537145335961),(1124,32439150157865),(1125,67627213692964),(1127,328785314464317460),(1128,12483649703),(1129,4353895526037841174569),(1130,531457195314110505),(1131,968378385771675801),(1133,3246955742287815188500),(1134,4362444832),(1135,56631627194404),(1136,1582188897309901787517419251802118),(1137,35738288889881),(1138,17047142519),(1140,463906499706937385),(1141,1031423832416952468),(1142,125906229543081),(1144,887257510003130376),(1145,8449581680388623147161),(1146,117110136520857),(1147,531485236082286662),(1148,68726255534148),(1150,761197407736316041),(1151,391847256133091353),(1152,6752301060730723270792),(1155,3691421732),(1156,140200283398301),(1158,7969952814327443783828),(1159,17114579007),(1160,65289927142860925175013524),(1161,531454996156563478),(1162,454892702644117512),(1163,102816485245076),(1164,6383334649110935617672),(1165,140200283398255),(1166,106115624181929),(1167,8449581680389965389972),(1168,63777589240665081897476166),(1169,3247018800378709966856),(1170,1751918947952803844),(1171,68725651185684),(1172,8560194570494699421841),(1173,8117540287063797285021),(1174,8449568162991865888921),(1175,106115422855328),(1176,9999671349),(1177,106115154387101),(1178,4353895526037841027107),(1179,4353827965996116385811),(1180,30240126902313),(1181,55314776475501594624000133),(1182,7416415369282788204646),(1183,1044961020785565733),(1184,55529028624425),(1185,1148524020402356384),(1186,8389435484),(1187,121508787085490),(1188,563005483993489436),(1189,463904850171043881),(1192,193138293128659129945441927192),(1193,106115691372688),(1194,8191327264457341984921),(1195,106115422937254),(1196,105014568083509),(1197,1139513520800637068),(1198,118477608307068424572575750),(1199,104466155282579),(1200,104466155454621),(1201,269892691774855364244077068292),(1202,139102718173205),(1203,8449410519962276364451),(1204,140203706007647),(1206,4353823444802960932889),(1207,1787958191875850246),(1208,35666780062882019517325337),(1209,531485236082286630),(1212,1148548761762881719),(1213,7822243735055369429124),(1214,1134996176338190460),(1216,34088551882790),(1217,34088551882774),(1218,8412471988114417819676),(1219,990909029164671124),(1221,4058747615362071183382),(1222,62870636635070970534658181),(1223,1787958192546824196),(1224,106115422937245),(1225,77076917049169904617586839),(1227,139651399745625),(1229,29140078370854),(1231,869299193298362528),(1232,869297544366342288),(1233,6899906537418279641241),(1234,35738087579677),(1236,4584265326651235903461798242115639),(1237,454889953663721480),(1238,562992837596389404),(1239,68724845813801),(1240,486445391383207977),(1241,193135270371347692210505252868),(1242,35738289020969),(1243,68726255099945),(1244,12147990675),(1245,9297974263098257735804),(1246,4362584105),(1247,32439150026777),(1248,184668477859241989),(1249,14623090117770467913338498048474644484),(1250,328789163828871193),(1251,531481387657117734),(1252,896264709727658052),(1253,1076425189040103459),(1256,55315034365067125839831048),(1257,2089338276640509525438464673316870),(1258,58034785350261517198893081),(1259,48380189507591),(1260,139103590588589),(1261,140194980831277),(1262,99517413400709),(1263,35738087710761),(1264,35738087579673),(1265,4501537032622733451283),(1266,4362412064),(1268,12282405012),(1269,48380659310599),(1270,328785315336847385),(1271,1771072098454263242773),(1273,26391030841349),(1274,3246919713490326421521),(1275,59380406231075),(1276,105564659392553),(1277,100067638698036),(1278,106115087179830),(1279,3246811620502199762961),(1280,1513254009849815056),(1281,55529297059881),(1282,35737148039193),(1283,531457195313979417),(1285,88859811120687052333850632),(1286,26391030816776),(1287,77078318979195461024882713),(1289,119686534126683053747281926),(1290,1837537374759403565),(1291,71335072956957909446852756),(1292,65300718810404609661559406686137008132),(1293,982941015693701755022071709702),(1294,15168364722),(1295,6752287546632903573640),(1297,7933059319032393703527),(1299,100063477383175),(1300,115461003173990),(1301,15168086163),(1302,116561655046169),(1303,30239724216328),(1304,11879170156),(1305,247601307517007002525151313924),(1306,35736879570961),(1307,35736879603737),(1308,9371423412789482602512),(1309,14623090117770467655061559169777729540),(1310,100617461989524),(1311,125906229543085),(1312,215425142586392244015402713092),(1313,99516809453715),(1314,1031427131153162397),(1315,959369537115160723),(1316,8117526754271327133829),(1317,68726255165476),(1318,4362559535),(1319,69217681669002059599462444),(1320,59546090631134039979999365),(1321,1022435876964696212),(1322,4362526767),(1324,959369537115160729),(1325,391847256132993049),(1326,118781315487992126812241924),(1327,495452588020785193),(1328,262469585527588075253608267780),(1329,3246811622151735681029),(1331,8449568162993812086937),(1332,16980410413),(1333,100066363891861),(1334,102816485318825),(1335,1135009372893569078),(1336,76169337240737896247361660),(1338,117109935071334),(1339,7859258841836089974932),(1340,125906229469332),(1341,106115422937258),(1342,23576451775410175666782232),(1343,990910679572963476),(1345,837725059920863261),(1346,1031445275444158665),(1347,7859150744447635071034),(1348,16980476117),(1350,328787514561429529),(1351,2072733),(1352,106114214789265),(1353,124258908332215),(1354,7859177755599434850368),(1355,60479918055469),(1357,65289927305006456155340949),(1358,959382182840967301),(1359,55528894341140),(1361,990910679707459780),(1362,99517748903973),(1364,534852968530387144605004767330),(1365,68726725304412),(1367,3800425643785501351944),(1368,941300705531559944),(1369,1024107),(1371,990909030103941189),(1372,454892702644117542),(1373,65289410742128095838478472),(1375,59380406329380),(1376,1582159184632895982664006456360964),(1377,1787958191540346886),(1378,65289853517990025115377714),(1379,68726725320772),(1380,9371680162498933497876),(1381,68726255288356),(1384,8389492787),(1385,55529297059885),(1386,19607695111870142834064411744687751172),(1387,99517815881786),(1388,8707894651364685750405),(1389,3800421132487614578713),(1390,193135270371347694958948777988),(1391,26307452958),(1392,35667112131297494144983062),(1393,8389484589),(1394,29140413898787),(1395,4353927053985152835622),(1396,1148536666665402518),(1397,30240126771225),(1398,7247896585),(1400,250087463944691354689222082566),(1401,37781809897341970368667654),(1402,55529901039652),(1403,124257364779178),(1405,252563344060155608334577418256),(1406,972864940955304072),(1407,7969817686545936883848),(1408,4362338321),(1409,4362313745),(1412,68726255165485),(1413,7859218299540953260168),(1414,37782658456569961448185862),(1415,855784545655709849),(1416,55529028624429),(1417,8389484645),(1418,3800421132487614603289),(1419,15369412771),(1420,104466155479194),(1422,954846687443263509),(1424,972865490711134341),(1426,3246955748884884955141),(1427,8117526769666905841817),(1429,8560320691625230835845),(1430,864791745782644800),(1432,116561118855217),(1433,963875884916981809),(1434,64878367531078),(1435,99517144924293),(1436,131398887931952),(1437,1144013822497169554),(1438,1031434827398979717),(1439,1148518522240229545),(1440,70124781871093701105991844),(1442,564565947767651419570452988041),(1446,56631627259949),(1449,140203705983159),(1450,100617260679327),(1451,262473816583466763872196771846),(1452,463926292795432998),(1453,4161200135),(1454,824257699868868660),(1455,68727664844892),(1457,8449581680390569533588),(1460,76774906955189633609343124),(1461,999920077649698973),(1462,7859155243648880377989),(1464,14646953507848106164230),(1468,7379517314305567694857),(1469,3246811620502199779345),(1470,1031423832416870548),(1472,8449599694786998206597),(1473,1148524020402397354),(1474,252556090210058487432931753988),(1475,653654103178505948025053118473),(1476,12550840468),(1477,495452590638030889),(1478,959366238043398301),(1479,391847256133115929),(1481,24483552063062511833915398),(1482,842273746974982288),(1484,531454995149824019),(1485,309508586679025414114373779462),(1486,4353679326865300561939),(1487,117110270763165),(1489,463904850170945558),(1490,1031427131153162388),(1491,463897153052680200),(1492,29140078370836),(1494,117110539198621),(1497,64382199792004273633722392),(1498,8449599696438547423365),(1499,68726725124125),(1500,8389238813),(1502,267426180096533282437833359366),(1503,15089675361768039424006),(1504,124258908332195),(1505,60476360892425),(1506,35738087776304),(1507,35738087776301),(1508,102816619479190),(1509,6899870508621260685452),(1510,9335119972063175688236),(1511,8449599696438547783828),(1512,8389582949),(1513,99516809420947),(1514,1031445275377049801),(1516,990910679573217413),(1518,30528254930112949547933702),(1519,1148520721599053981),(1520,17114521790),(1521,87971467526284),(1523,23576377979422282990419977),(1529,125906229297285),(1530,972894627433259077),(1531,1148536666665427142),(1532,125908309475372),(1533,999920077649633427),(1535,954863738330300548),(1536,6899816456628497383448),(1537,139654957080604),(1538,125906229338245),(1540,1144040211581444242),(1541,55531578957860),(1545,54709981492775205646696476),(1547,7969754636150751002769),(1548,328789163828887577),(1550,35737349365777),(1551,3556974611),(1552,117110136406149),(1553,125906632220845),(1554,267409557292726604991842942982),(1555,842272647731814548),(1556,1031423832416821381),(1558,7859128216003466666008),(1559,7859042644861767557144),(1560,6752319077326712242228),(1561,12148048029),(1564,3246874671996763054100),(1565,14646953507848106221574),(1566,1787958191875891206),(1567,32039412254163684286513158),(1570,959369537115160733),(1571,14646953510045854253060),(1572,29140078239749),(1573,15168061595),(1579,15168430258),(1580,824258248953725061),(1581,17114521663),(1582,22542538645512),(1583,4362280977),(1584,9297978736455878959163),(1585,1148520721599053990),(1586,102266795630643),(1588,8389435443),(1590,9408663734191960432790),(1591,40134926188561),(1592,14646908469651534036996),(1593,125358553669741),(1597,59378997141549),(1599,102266795630628),(1600,37781809847791926959644678),(1601,4612037334936141930502),(1602,68723033874473),(1604,860252403705200662),(1605,8449410519962142138407),(1607,990910129816936596)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2442044,get4 s2442044 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2442044 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x222215c04d1385 0x1343184089809a 0x115602689b2885b 0x1782231c04d0bd9) (w 0x13431b4469809a 0x125e026860e88e3 0x176a20bc04d082d 0x134403449d809a)) (q (w 0x6e602681b88b77 0x22ba2edc04d1481 0x13453045e1809a 0x183e0268ac08bdb) (w 0x2c3230dc04d15b9 0x1345ab4631809a 0x17ae02685ea8c6f 0x2272245c04d0915))) (q (q (w 0x134470464b809a 0x1a3e0268a188d07 0x2bc2348c04d1735 0x1343c646af809a) (w 0x1b360268a128d6b 0x2f72369c04d12b9 0x1343db46e7809a 0x1bfe0268a148ddb)) (q (w 0x3202382c04d15e5 0x1345f34715809a 0x1cae02689488e37 0x30fa397c04d15a9) (w 0x1342a14731809a 0x17c602685f08a87 0x29f23a2c04d15f5 0x1343d8474f809a)))) (q (q (q (w 0x1d7e02689ac8eab 0x223a14bc04d052d 0x1340624765809a 0xb5602682d4818b) (w 0x320a3b7c04d1065 0x1344a84771809a 0x1dd602689d28ee7 0xdfa3bbc04d1475)) (q (w 0x1341d8437f809a 0x11ae026846a8763 0x127a0c4c04d0311 0x1340ba449f809a) (w 0x5d62b38044809b 0x1c523bcc7c10e2d 0x15542be875f057a 0x213a3bdc3af0316))) (q (q (w 0x1894216477f81fa 0xc542d047898786 0x110425687a88f1b 0x1e5e07e81528f27) (w 0x1e661e384b9164d 0x170a166c1670599 0x11f43be47ad897a 0x1ed612989668f63)) (q (w 0x5f40c181630385 0x13bc14241c390e2 0x25bc4c784170dda 0xe1a142c0cf085a) (w 0xe1e49783b303b2 0x25a277c1d1076d 0x1e1a3dbc1c503b2 0x210c2e547d1898e))))) (q (q (q (q (w 0x1d4453686e90fa2 0x15243c242a18542 0x1d443b8872c8fa3 0x201e34383890732) (w 0x1972150c2a10f0d 0x2172406c9dd103a 0x1ecc3a0481183b2 0x20ce3e882a1104f)) (q (w 0x1432408c8110765 0x31cc021852b079e 0xf3e41985410556 0xf3c17a82fd05ed) (w 0xf3e11a8c7285ef 0x3143a8878705ee 0xbde41982a10e82 0x23b21e7c3cf1065))) (q (q (w 0x1ee03d850d0b3a 0x98403d80a71035 0x1dc43a882a70556 0xbe439686870d9e) (w 0x30cc36787710ea2 0x203203dc72d0d0e 0x13c10c86b103be 0x9ac13789f30c1a)) (q (w 0x1a1c39884710b76 0x23541be8295064e 0x1ec3748245118a 0x31cc2a685450aa6) (w 0x1d0418788330a82 0xf3c17b85a70542 0xdcc382407b8e5a 0x1c52053c9a50e2a)))) (q (q (q (w 0x27944de818b06e6 0xc5451f8c7284c3 0x1e1203dc83300f6 0x20cc2a0807b0b82) (w 0x6c1f7841880f7 0x9c4280858515da 0x6e2a8820505c6 0xecc1da81c51059)) (q (w 0x254c0ec80068543 0xfc11e80b08557 0x10641f483e7138e 0x13ec2c281f30422) (w 0x168c04c85511122 0x1ecc3c2409989ce 0xbde3ca81588423 0x19721e7c3151091))) (q (q (w 0xfa658b881d180a 0x16c43a0880703dd 0x1ec38085550b6e 0x10663e887870d9e) (w 0x230c3a0838903dd 0x2a3c3c2807b0e02 0x2cc43af47958832 0x1ec380816f0f2a)) (q (w 0x1ee20c8a8f0f0a 0x1e1a20cc1cf012d 0x1dec1d4407b80f6 0x29c559849c8f2b) (w 0x1a1c3d988390846 0x276c38040a78e82 0x1f462df85410abe 0x1dd4403ca8f0d9d)))))) (q (q (q (q (q (w 0x1d0405387850d0e 0x201a406c07b0e2e 0x29c3c2880d1606 0x1e1425e87d0900f) (w 0x174c4e585c8897b 0x1a1c1b7837308c6 0x1f4603d8717019e 0x5c42458c7106ad)) (q (w 0x7c1d483ab05be 0x5c458187d082e3 0x1e0425e80db134a 0x1e1c00f80a7100e) (w 0xc24343832b1126 0x29e03d87170e82 0x145225ec3710311 0x48440047d187ae))) (q (q (w 0x7c2eb43a18742 0x307c15781e30d9a 0xea41d588930f82 0x1e021acc30906b2) (w 0x2fe416f86cd01fe 0x16c41d483ab0f4e 0x307c449868706b2 0x222400c07b0e2e)) (q (w 0x201e07f86cd1602 0x20e4406c5530939 0x20f655988338f66 0x201c3c0829717f2) (w 0x307c40089bf06e6 0x1c5c34389e11126 0x1a1c0c4480180f6 0x1745ff87689087)))) (q (q (q (w 0x96c0b9827700c2 0xb4c0f988430e5a 0x1c02421c3a91126 0x1e04428881f15a6) (w 0xc8419681250cba 0x96c420867d0c66 0x210c1b783710e5a 0x1ec38b88010d62)) (q (w 0x22424385ea9003 0x1ec38b86871087 0x185c2ee85989093 0x282c2d88ab30186) (w 0x2c0c04d8bf901ca 0x1de41d786871092 0xc243e58bc513be 0x81c17683a906ea))) (q (q (w 0x280c3c0889303ee 0x1c5c40086e9019e 0x6d4307477980f6 0xdd410381f70ef2) (w 0xebc4ef83a91126 0x1e1c40086e905da 0x1d0438b8687014e 0xc8432940a780f6)) (q (w 0x83c57a4779863e 0x8c010832e9003 0x1f4c09580968043 0x1d72095c12101ce) (w 0x2bf23e9c6db0ee2 0x15cc5544849891e 0x15243d24573885e 0x2cec610865290a3))))) (q (q (q (q (w 0x21763c387f71056 0xf42440c55b0b79 0x3c43fa845b091a 0x392441c0090022) (w 0x20843b783d7126e 0x1a6c3c883e108f2 0x1db442e8723019e 0x1dbc29188d68edf)) (q (w 0x7cc10681fb125a 0x224c1b783730d7a 0xebc0d383a9052e 0x2174391869b0f82) (w 0x78419f452385ce 0x1db423185d303ca 0x288c49683730f22 0x2c0c06d86bd02e2))) (q (q (w 0x7c36d89bf134a 0x204c11588930fca 0x1f04291870b0abe 0x2174391869b0612) (w 0xf5c02388f082e3 0x1e440ac845d08f2 0x24b43b68a23091e 0x1f436d80df0d7a)) (q (w 0x12cc42e872301aa 0x187428383808a47 0xc2c186820d0bb2 0x1a6c195832f0b2a) (w 0x47c35e45d9819e 0x8c436d865301be 0x1c8c291807d043e 0x21042ec80d510ba)))) (q (q (q (w 0xebc1b7818b034e 0x206438582e70f4e 0x1c8c0b8874b063a 0x1f4203ec33b10ba) (w 0x16dc08fc53b0a72 0x14d45a041718b5e 0x2d5422182c50376 0xe0c1f18669065a)) (q (w 0x20da162c25b0cf2 0x18dc31145238a66 0x13ec2de80db083e 0x16442c685af0656) (w 0x7fc10985398b6e 0x1a6c29dc54d1496 0x18760278c5c8bb3 0x194a311c0cf1225))) (q (q (w 0x19a640e89dd1096 0x194a105c20b1381 0x215c4d0476f92be 0x59c1c2807700f2) (w 0x5ac42243858962 0x1a3a3f2c0110012 0x1a3e34d84630bc2 0x1e1a41bc0d5122d)) (q (w 0x11dc4cb84f5087e 0x6a430d44f5826e 0x1ddc22a80d70286 0x2fcc329423f847e) (w 0x3b658b89b901da 0xb7401185f307ed 0x211602489f304da 0x1e1c21f848105a1))))))) (q (q (q (q (q (q (w 0x90428883f7077a 0x1240868111108a 0x4543c8810b09ea 0x166c26284748093) (w 0x15dc1fd83bd0a16 0x7cc0fc879f0a2e 0x104c3e284ed00aa 0x91409b899705ba)) (q (w 0x1e44132800f006a 0xb46085876d162a 0x1cbc5d1818b0d1d 0x50c00f82451732) (w 0x13ac23844758282 0xfec21885770a2e 0x44416884690046 0x187416e82ed08ea))) (q (q (w 0x1a6c12287c51832 0x1db402a8137132e 0xb44024876c85a3 0xfe421883c48093) (w 0x104c13681f907ee 0x17cc23480490c4e 0x265c34d82dd05de 0xb443b68055026e)) (q (w 0x1ce408a811111ca 0x7e612d89568093 0x3082168c9fd0d89 0xf163fb86590466) (w 0xaac0e2882d0765 0x212c1e242ab800e 0x165c19e8464878b 0x11d60218508867b)))) (q (q (q (w 0x1ea216cc23105b1 0x2eb437444f58922 0x1ac2288c6e30d7e 0x300461745779766) (w 0x11922f9c6a90d3e 0x180a313c43d022e 0x12cc3eb46038926 0x175c245468f891e)) (q (w 0x211625a82cc8faf 0xe6c1ce81c70be9 0x39e073895f10f2 0x17d607781010025) (w 0x2112341c48b0d05 0x10e426c4845864a 0x25a27ac48f09ea 0x75404b488f886e))) (q (q (w 0x131c1cc85ca912f 0x22be2218012913b 0x205c53380410741 0xf5c490481780ca) (w 0x25a162c2c504a6 0x1e4a458c1d50332 0xf3450b4793891a 0x87c29148b58462)) (q (w 0x112e299844a919b 0x158a46cc48117ed 0x131423748e1852a 0x10e4059815891cf) (w 0x23be0eb83b891db 0x23c63c280fb12f9 0x103247dc8b50025 0x240e23c83d70b46))))) (q (q (q (q (w 0x2416032849302ad 0x135a485c48f02b1 0x75c003444f889e 0x94c10e827c9227) (w 0x22440608962922f 0x83c54f87c91002 0x1fc25f876a8183 0x143425282a31072)) (q (w 0x2e542ce89870e7a 0xf3401980ab0ed2 0xfc13b876d01f6 0xbec15f407f84fa) (w 0xc7c4b3876918c6 0x9f401f807f0c6a 0x1bf203fc76d04ee 0xfc3b3805b08a6))) (q (q (w 0xcc054890a8157 0x1c4c07d80ab079a 0x2ac42480968157 0x94c31a80fb18b2) (w 0x1bf203fc07f04ae 0x8a438987670182 0x19fc00a822d0462 0x1d9c46f86fc8157)) (q (w 0x2ac31a821f0436 0xc7c3b440ab83e6 0x17403086350183 0xa8c055807e8547) (w 0x240203fc7610eda 0x3e462c40ab85e6 0x3ac24781548547 0xafe03f81210ec2)))) (q (q (q (w 0xafc03087690ed9 0x53a03fc07f0642 0xc841a6836f1136 0x1f043a042bf8242) (w 0x91c15f80d501d6 0x3ac3c342bf80c2 0xafc30c814f097f 0x1e1a15fc0610242)) (q (w 0x177c3b287a500fa 0x224c3cf801f03f6 0x1a6c05e8ad30f82 0x1f619082bf0ed2) (w 0xd261a4886d012d 0x1da4090807d0e96 0xd2203ec321057e 0x13b42e843498642))) (q (q (w 0xe8a30cc33f16b2 0xd4401d819d055a 0x1e4430c823d03c2 0x38c3c38a23101e) (w 0x2f4489833b04ca 0x67634d81210642 0x231c22382570255 0x784072412b8642)) (q (w 0x1b6c09587910c32 0x1f04449819d003e 0x1f425f83490e96 0x48415f87690d36) (w 0x4dc13280bd0642 0x165c572407d80fe 0x262c23382bb0076 0xcac07185a3081a)))))) (q (q (q (q (q (w 0x11e42338597087a 0x2cca095c5a307ae 0x7541d780970156 0x6764898159034e) (w 0x17403080c10cb5 0x304247819c8183 0x8f448d8516857f 0x1654184874318c6)) (q (w 0xafa1a4c5a3060a 0x7cc060848f15fa 0xcac06a877d0652 0x160215fc34900fa) (w 0xafe01a82bf0912 0xd263c889130ea6 0x17a1d1c2a30e32 0xe8c02fcb3d0172))) (q (q (w 0x210431980410cb6 0xc741cc82470ed2 0xd2441043a38f22 0xa8e151871907c2) (w 0x1c41a4c07d0e31 0x244c3a982a30cb6 0xa42038c3e11042 0x2cfc5aa89671232)) (q (w 0xc7c129821f0182 0xe8c3c880710022 0xe84020808280e3 0x1c6038808380ca) (w 0xa8e0208493081d 0x114c38143a180ca 0x9fc43182fb0e32 0x96c42c83a3853e)))) (q (q (q (w 0x194038878b0742 0x1a3411483028743 0x244c12d852710b2 0x196c15187690b3a) (w 0xe843b48321063e 0x1e2a151c79100ca 0xc5438c8071169a 0x22e415f884c8743)) (q (w 0xf843c889130ea6 0xafe18a87190546 0x16c38183a10115 0xc8418f865b057e) (w 0x22e15183e10b3a 0x1e2c12d83a30a59 0x1e443b4806100e2 0x3e454f8718857f))) (q (q (w 0x123c3be40f981aa 0x3e607c81d502b2 0x245c1d0cb4d0e31 0x1da403080710f16) (w 0x3a438c43a38f22 0x754090807d029e 0x244c3a980f90cb6 0x1da43c5870300c2)) (q (w 0x1c438183a30f22 0x89c1a440e9857e 0xbec02d82810cb6 0x18415f80e9143e) (w 0xa8c0458769011a 0x22e3c889130ea6 0x672074c1d502ad 0xca406a81f315fa))))) (q (q (q (q (w 0x10dc3b483050656 0x22343c884930816 0x1d4c045803f00ca 0x180a07cc0711226) (w 0xc543c8876903aa 0x1c641e78a1f10b6 0x1e4401f806501f2 0x196a07cc08b00e2)) (q (w 0x1da45aa881f143e 0x53e3c8829f0182 0x22e404b81250cf9 0xc7c1ad865b103e) (w 0x96c14f814f0b3a 0x1d0a07cc79101f2 0xc5418e871915a6 0x19c42b38a96833b))) (q (q (w 0x211c56987188547 0x67463187430546 0x1e4412d829f033b 0x1c0c3a980710f16) (w 0x102a15fc91301f2 0x218c13b80b90926 0x1e2c3b48b4d0e32 0x19407c8703111a)) (q (w 0x22c03882bf007e 0xe8205cc791053e 0x124c2b94349862a 0x8f427389730b0a) (w 0xfc03283490172 0x2ccc2a882bf0b46 0x223448980f90e06 0x22e038878b0116)))) (q (q (q (w 0x1dd41788c1d0ee9 0x1d4c345854f0e32 0x1d0c038878b1226 0x1e4412d82a904b6) (w 0x101c01f40b98e06 0x222c49d815900b6 0x1c412d80b90da2 0x304045802f0156)) (q (w 0x2c3a05cc7030f22 0x9dc40f81bb1172 0x30401880130172 0x2e6381808b0f22) (w 0x241e88b0b07a5 0x2e4190876900c2 0x2e604580710f22 0x2e41de855109f5))) (q (q (w 0x1c43c5825b09ce 0xd241a540f98116 0x1e2c20381590586 0x9f413b80b900e2) (w 0x4c01780c10062 0x22c3c880f9053e 0xc413e8071007e 0x3e414f80c10116)) (q (w 0x3e414f819d0f22 0x1e4448987530172 0xa8a017c0710f16 0x244c3a980b98936) (w 0x53c38180710f16 0x3e6017831f04a6 0x52c07e840305ed 0x87451e803f028e)))))))) (q (q (q (q (q (q (q (w 0x20bc5a68719122e 0xc7c020814f0e06 0xbc12980110182 0x1e2c07c87910116) (w 0x95c44b402f80e2 0x1eea038c2ff032e 0x11bc59084cd03aa 0x235c2cf84890eb2)) (q (w 0x2c82045c02f0252 0x1224045812900e2 0x1840744071805e 0x69401a89548183) (w 0x3044188097120a 0x1d64463825704b6 0xbc094848900e2 0x16441ae402f8116))) (q (q (w 0x22e157807186ae 0x3a61e682310065 0x18440f8a1f0cc9 0x173a07cc1250242) (w 0x3e4148414b9172 0x2cfc3b48c6312ce 0x199418f882f043e 0x1c5a07cc723053e)) (q (w 0x4843b480c1091e 0x3e412986650642 0x125c56f40f98e46 0x123c2208898829f) (w 0x229207cc0f90e2e 0x52c39141978b3e 0x22540cb8bd9099e 0x25c12b82770586)))) (q (q (q (w 0x123c57e815903aa 0xc4256845c8297 0x554090800b0296 0x1da4391414b891e) (w 0x696332831f033b 0x56409081d50296 0x30c20a5c48f02aa 0x1c8c12b8b3f053e)) (q (w 0x54a0aac14b00ba 0x55404b81250332 0x52e247814b00c2 0x6720aac61708e1) (w 0x3ac332831f00c2 0x55a0cec14b01f6 0xc7c24780c11062 0x52c07d80eb0cca))) (q (q (w 0x3ac0d240c1833a 0x2e20d2c14b01f6 0x3e438e802f08be 0x49450f86f504a6) (w 0x3ec07586650182 0x26205cc19d0296 0x94c38e827f05a6 0x3040928a1f0dea)) (q (w 0x52c07d80eb0cca 0x3e405c81a5033a 0x75621b803e8133 0x123c01f844f0815) (w 0x2e404c81d50082 0x6740608147034a 0x3e4017845f0296 0x240c03f40998e2e))))) (q (q (q (q (w 0xd6c3de407f805e 0x1da445c859d06a2 0x2e612d802f08be 0x1e1a060c9b70f49) (w 0x23d207cc31511ea 0x12bc26f4147862a 0x2aec02c414b898e 0x173a02cc4910792)) (q (w 0x20b4494419d898e 0x115a0d2c38d12a6 0x21a2083cbd9020e 0x44c56f41d59326) (w 0xf5c23384e1092e 0x41c237411388f6 0x9fe25c8822820f 0xa8e3fb81050c99))) (q (q (w 0x2b1a157c2450c45 0x51c37a42bf8a9a 0x6c44f286dc828f 0x1c045cf86f485ef) (w 0xbfc17b86c085ff 0x1bec38081470d46 0x20ac15189e8828f 0x51e37a8701028e)) (q (w 0x1ebc151c4ad08ad 0xbfe631870a85ef 0x293a190c4f30a45 0xc543f14349844a) (w 0xd6e335846a86af 0x1c2c1aec4c70b95 0xb7c231438d86de 0x1c40ae85fd036a)))) (q (q (q (w 0x17440f183ab0752 0x38406c89e11126 0xc24335832b01be 0x51c37d838d0df2) (w 0x183c2ea808a80e3 0x238c1d583a9036a 0xc2419580d901c2 0x224c0ff838d13c2)) (q (w 0x1be437d866b00e2 0xdcc3574071828e 0x24dc51986188117 0xe3600e86f8836b) (w 0xf5c194801f0369 0xf8423c88210656 0xe3438388170dfa 0xbc22f87ff0e12))) (q (q (w 0x33c33580710d46 0x51c37c83090dba 0x96c17f40718e02 0xbfa1c6c31d036b) (w 0xc741c68b59047a 0xe3636e802f00e2 0x1c021d0cbdf0e15 0x1da4319864d00b2)) (q (w 0x1c418e82470732 0x1041c686fd00ca 0x16636e802f08be 0xc2c18680210841) (w 0x861948af5157e 0xc740da80590e15 0x2c202cc6dd00e2 0x96c14f8b950a6a)))))) (q (q (q (q (q (w 0xc7417f40b187c6 0x17c03f41b580e2 0x1da4434864d0216 0x2c4020831d048e) (w 0x117c03880590e0e 0x6d4129823d005e 0x25e2020c70b0dba 0x4cc41081a30ae2)) (q (w 0x7c43fd843f07c2 0x87c1298a930a46 0x15c2008c01109e6 0x119c4bc810b18da) (w 0x20841eb84e30982 0x1c0c37e87dd07c2 0x166c21d843f0a46 0x1c2c18e8147019e))) (q (q (w 0x1b7403880410e02 0xec1858ae480b3 0x15c428b82ad183e 0x545a980cf0ace) (w 0x44351833b0c9a 0x1c0433c8a9309ca 0x1b74038870b0082 0x5ac1b6405f828e)) (q (w 0x3341b340098012 0x2600482c70ff6 0xe6418e805900be 0x104380870b0022) (w 0x4a02cc6dd00e2 0x4402c82310012 0xc7436e870b0732 0x26020870100e2)))) (q (q (q (w 0x12042d084f31255 0xaec1254059887e 0x1c2202fc5150a32 0x12e425986c106fe) (w 0x2dac083407f88fe 0x1c0c21f807f098a 0x51c193847708fa 0x10438086a300e2)) (q (w 0xea203fc0090e0e 0x51a066c2bd056a 0x1c1c02086a306b6 0x1eb2083c3e70012) (w 0x4ce16f83af0362 0x84c43f809d0bb5 0x5141a383af0616 0x238c195832f027e))) (q (q (w 0x1b0406f81b10906 0x1c2409983a10347 0x51c37d833b020e 0x1043518071063a) (w 0x1c603f80090e0e 0x68a083c4811545 0x1c0419d81330ffa 0x2438386fb00fe)) (q (w 0x1fe02086a3028e 0x16340ff863709f5 0x4ce4568a4b0a9a 0x1fc3848b13183e) (w 0x2438380710dfa 0x51c33580410d46 0x26c15c84108013 0x2ae44f289bd0316))))) (q (q (q (q (w 0x19ac50189f9122a 0x2437d81470676 0x4ec06d871a8083 0x224c3e0808916e2) (w 0x26c4de818b13be 0x1bec0a3800913ca 0x12e464740718cd6 0x35449b87010e06)) (q (w 0x121c4b78b710d82 0x1c0a03fc0cf0cd6 0x2a4c451843b08ce 0x4643808043063a) (w 0x6dc24185d30bee 0xfb428d807f0c0a 0x1be4020870707e2 0x7dc15e858313e6))) (q (q (w 0x1c420882b904d6 0x26c0c5833b0cd6 0x33c4fc89bd13ca 0x1a8c0a380090df6) (w 0xf1c529850c80ff 0xcac38080d50922 0x15c2f185d3061a 0x1c1c351807f0dfa)) (q (w 0x7dc0f989f30082 0x15f42a082b904d6 0x19ac0388411057a 0x279404d818b0676) (w 0x1bec00489f9137a 0x174c31d4057828e 0x7dc02b8c1f00aa 0xae415e826b13e6)))) (q (q (q (w 0xcec33580710822 0x26c4de818b13f2 0x240a386fb13ca 0x24c23c8aae80af) (w 0x21942b3870307c2 0x12e42478583191e 0x1b042f583e70146 0xcac38080d501b6)) (q (w 0x27940c5866b061a 0x15c13782b9047a 0x51c00489bd13f2 0xfd2038c6a30df6) (w 0x1504289850f077a 0x28c5de800f0b06 0x1844231848b049e 0xf9c03885d30bae))) (q (q (w 0x1c1c132833b0cd6 0x28344f2818b0082 0x7cc4de826f0572 0x27e402b8271040e) (w 0x3e0a380090df6 0x6cc36087990e01 0x3c37e884313ca 0x104383866b0d46)) (q (w 0x9bc15c89e50316 0x1bec4fc8057137a 0x183a007c1470012 0x81c0078041946a) (w 0x9bc1388a0d0572 0x27944de818b00ae 0x1bec00489f90cd6 0x129450b4009828e))))))) (q (q (q (q (q (q (w 0x1f0441c81f301aa 0x1a5422d400f9126 0x121c559842c80af 0x26093800880e3) (w 0x224a03fc31f1011 0x99c0d240939876 0x24385409b84b6 0x46614683b28013)) (q (w 0x1f7a0a3c7b90de9 0x109c2db41a38b4e 0xc3c2d88bc5030e 0x6961898b9c830f) (w 0x6d600b801f04d9 0xeba0f8c5af0859 0x12b426e4231984a 0x35407e8146849f))) (q (q (w 0x13d2133c0090dee 0xb2c21f84c5016e 0x11fc38186a3095a 0xa361f3847708f2) (w 0x141428181750af5 0x123c22b41758a82 0x135a133c2670882 0x243c47f42ad91da)) (q (w 0xc1415ac0090dee 0x99c35184f30b42 0x1be418782b48597 0x131c25182cb02d6) (w 0x208c24087030882 0x2437b82670d46 0x45457042b5879a 0x2a6c06487030982)))) (q (q (q (w 0x10c27980350c9a 0x1a8c14683e70b4e 0x110400486f704ce 0x193418c81468597) (w 0x114416585a10196 0x2437b82b501aa 0x11ba065c441079a 0x110424084c50fe2)) (q (w 0x32e065870a828f 0x2f0215ac0431009 0x148433042cb89e6 0x1a8c07881050c9a) (w 0xbfe00486f704ce 0xbfc37a830700ad 0x1bdc22d81070e06 0x32c38584410012))) (q (q (w 0x2b6c1488c8a85ff 0x193415a80950632 0x128c082834902da 0x1104263845b0192) (w 0x1a8c17f81070e06 0x32c00486f704ce 0x25408188a6812b 0x1b0204ac5c30196)) (q (w 0x99c35189bf0ffa 0x16c43ec800e856b 0x1bd415a87090693 0xbfc37c80cb012a) (w 0x64426140958e16 0x45447f80cb88ca 0x41c24b87030c8e 0x163c27d83bd077e))))) (q (q (q (q (w 0x22ac2db85910b1a 0x169c04a8707051a 0x2437b82670d46 0x8fa133c5c30e12) (w 0x23541a281b901ba 0x50c0a0830f140e 0x1c1c2a682668373 0x2562e18709012a)) (q (w 0x1bdc2a480c50e11 0x12343d4423f8012 0x29541bc86ae84cf 0x1172146c6e71606) (w 0x2e1c13742b581fa 0x131c091870085ff 0x19ac3b886c10e16 0x8fc37c80090dee))) (q (q (w 0x115a004c5490e12 0x16ea091c43f0902 0x7cc194423f8356 0xafc5fa85bc86b7) (w 0xe363dc80d50a9a 0x137426b84cb111d 0x22541d943a18f6e 0x13742e681c5838a)) (q (w 0x2437d84c7095a 0x12942dc43a3891a 0x16c41c8848d0742 0x1bec1d183890df2) (w 0x1c2c3ff87090012 0xe86531842a8013 0xcf652d833d0689 0x2437e84ad0129)))) (q (q (q (w 0x120447340098e02 0x17b42334095887e 0xf3e0058a508747 0x16821e8c21f0641) (w 0x6fc20c43d390ae 0x92e15c824a87e3 0x50a1fac4c50fb5 0xfe602883f90146)) (q (w 0x20b2203c9bf09a1 0x102e1da83bb0726 0x102c40882f90ac5 0x304c61086588817) (w 0x102c2e0440d8fee 0x22b436a440b8db6 0x102e20586d90b62 0x1036132882b0819))) (q (q (w 0x16fa207c62b0111 0x13b4209441991c2 0x9142d587df0f9e 0xfcc12d86208843) (w 0x109e45f800887e7 0x10ae0e7843709b5 0x1c3a223c8790b9d 0x10ac223844f803a)) (q (w 0x1c7427385150ace 0xf5439084b917aa 0x10ae2d184bb0fb6 0x1c845ea837f0e39) (w 0x12b4389842b0d86 0x11dc25d87db0e3e 0x11f438c847f0e26 0x1362215c7230e2e)))))) (q (q (q (q (q (w 0x2a8c25d87db07fa 0x1c4c21587230966 0x11f423f87190e2e 0x1dc4118442b88ee) (w 0x8c6439855505ce 0x1c4433787a706f2 0xb843bd4447826e 0x283c36f84bf936a)) (q (w 0x19bc39184470d4a 0x1c4419d82950b66 0x130e2468716888f 0x11a437f8bb708e1) (w 0xea41728ae30c96 0xcb6196884085cb 0x1b82266c5550af9 0x8ac00444d196f2))) (q (q (w 0x3064500857e8457 0x249416e856b0c72 0x15344fb84fb0826 0x1874273810d0072) (w 0x4a105c2450416 0x11045b1449b8936 0x88e111800889b3 0x1592270c2390ca5)) (q (w 0x3bc32a44f5852a 0x26438645038202 0x143e2d188f68a0b 0x144e198802d0665) (w 0x22bc1f085350641 0x22190c43f0886 0x212c0044515902a 0x8d611a80088a47)))) (q (q (q (w 0x14b62a085550a1a 0x63e233818f029d 0x2ce22b1c8e11511 0xdbc26f85cd085e) (w 0xb9c46e87a7034e 0x22e4d2808a8acb 0x2daa04dc09b0659 0x131426e432d898e)) (q (w 0xb3c0f682488ad7 0x66e0cd8b5303aa 0x18fa0eac31916f9 0x294159843508d2) (w 0x2aac2bd857d0836 0x197c1f383c70a5a 0x236435e40a589ca 0x29435683d70d66))) (q (q (w 0x146c0c683d50d62 0x68c2ca88c5068a 0x152435d8b8b0d6e 0x9ba052c2450b4e) (w 0x152435d41ed8d6a 0x6960d280e48493 0x13b407242cf836a 0xcac05f81a3036a)) (q (w 0x197c1838245055e 0x197c24f80a50d4a 0x152435d80a50d4a 0x30644f98628814b) (w 0x44416e840e836b 0x13b401e81b507b2 0x2e640d1851b0f9e 0x6d6122861d0b4e))))) (q (q (q (q (w 0x8c1fd84310b75 0x30643e282dd0842 0x444275847f00aa 0x68c30e81b50072) (w 0xe605282450f9e 0xe412281150f9d 0x2d8c01a4039814a 0x121421f87f9014b)) (q (w 0x103e2f28088836b 0x108607e87ed1219 0x772242c07b0e2d 0xbfa0eec59b153a) (w 0x9bc04f83ed081e 0xf41bb82ed0b06 0x1d343c98750813f 0x2e2c3a9875715ce))) (q (q (w 0x146c3e7818d013e 0xe409b8a5f0b4e 0x23bc01c440f848a 0x297c169840f06de) (w 0x15c6122826f081f 0x1c6215bc4b9056d 0x1df441a848f11e6 0x160c4d782690012)) (q (w 0xbbc5e1426987da 0x10d42f382fe8ae7 0x15f42c1855307da 0x106c555457f8ae6) (w 0x1cc221ac579086a 0x13ac21a857b0aa6 0xb74234863f0346 0xf401c81370afe)))) (q (q (q (w 0x1f3c0c685730a36 0x10d652f82450b4e 0x1e2c08d80bf04d1 0x17c42fd843507ae) (w 0xf40c685710afe 0x68c28d87cf0b2a 0x9142d38a5f1716 0x2b9a0d1c039026e)) (q (w 0x1702134c2450b4e 0x107221ac78f179a 0x160c1f682ff0bce 0x169c207851b0ae6) (w 0xbfe01c8137048a 0x1dfc2c5848f123d 0x1c443a8874d0eae 0x45c0448b7111de))) (q (q (w 0x146c3e7803d031a 0x297c1b780390b4e 0xb7417782d304da 0xbb421a82690012) (w 0x91417f826f05c6 0x146a01ec1a31716 0x27e52f8379013e 0x11c0ab810b0f9d)) (q (w 0xdbc1dc82d304de 0xf4244824514be 0x27a0abc03903ae 0xe409b82450b4e) (w 0x111204fc1570eba 0x2f841b78ba30216 0xe401e8489013e 0x1a7c08a86d08073))))))))) (q (q (q (q (q (q (q (q (w 0x132c45e84ef007b 0x2ba204fc5cd0976 0x1d443a9843f0902 0x68e5dc85ba82af) (w 0x45430e8157013e 0x55e46180090216 0x77c2468c2d179d 0x1a9408b86ed0d5a)) (q (w 0x1adc25289f318de 0x1cc42dd80710d66 0x2ee425d88ad0b72 0x1aac358809f0b9a) (w 0x15a4461800902ae 0x23a42d88567048a 0xdf41b78a2711aa 0x9141878345118a))) (q (q (w 0x30643b6409f8676 0x82c3cf8bd50092 0x1e44122833b0972 0x2ee451c4049822a) (w 0x12436d8ab30c3a 0xe404f86bd0f0e 0xdf4122834511aa 0x1262d3830f118a)) (q (w 0x224c10381f70349 0xc3c19d8a270f82 0x2cc014806a813f 0x135c22e8151080a) (w 0x1ae24784b901ee 0x123c03587970d85 0x1aa08bc48503ae 0x45c3a886c90396)))) (q (q (q (w 0xd140858265013e 0x1662035c137061e 0x79408d851908c2 0x17dc30682190006) (w 0x125c238826b13e6 0x230c5dc857500e2 0x1ac45685b71566 0xe42d88049026e)) (q (w 0x289c122834511d2 0xe18785a70676 0x170a024c7ff0f0d 0x674428406b9806) (w 0xdbc01c85670006 0x4a038c30f118a 0x2c5c210809f879a 0x1a9208bc3e9103a))) (q (q (w 0xadc004411b8856 0x55e20f849c82a3 0xa94004419d8b7a 0xaec15e8980834b) (w 0x86614480088417 0x7c2134c48108dd 0x22136c55d188e 0x10a429c41c18382)) (q (w 0x3f424782f68513 0xade40c8008854b 0x2215dc4b70599 0x89c00442cd85fa) (w 0xbbe17d8008844f 0x2211bc2370011 0x86c00442338466 0x8a611480088437))))) (q (q (q (q (w 0x2217bc55f0011 0xa5414842a7854e 0xbee14a83028523 0x2217cc2f90011) (w 0x1e4004428b8516 0xbce179800880f3 0x2217ac2f50011 0x1d40044287850e)) (q (w 0x1de03b800880eb 0x2217ec81b0011 0x213c00442ff872e 0xdf643e80088607) (w 0x221cbc9a30011 0x267c00443e9917a 0x101614a89f887db 0x22207ca710011))) (q (q (w 0xa54163442990be 0x16e02d8008858f 0x2221ac81f0011 0x2da40044445910e) (w 0x11be5c6800888c3 0x22275c8eb0011 0x21c400444ef974a 0x14e648c80088a37)) (q (w 0x222afcc230011 0x21ac00445699026 0x153e2a780088ae3 0x19a2b9cbcb0011) (w 0xb240044067852a 0x15e650f80088593 0x222c0c29513a9 0xa5411d415f82be)))) (q (q (q (w 0x7be14a81ee8477 0x222c1c7830011 0x2924004458b925e 0x15be2b780088b57) (w 0x222dfc6750011 0x24740044495892a 0x6ee0dd80088b83 0x222eac2951661)) (q (w 0x277400442c18582 0x21e14a80868bc7 0x2214acb6d0011 0x276400445e595b2) (w 0x17ae33480088bcf 0x220e1c1c30011 0xe1c00443c5878a 0x39e0738008870f))) (q (q (w 0x221c2c3850011 0x291400445f1984e 0x2605580088bf7 0x1e92055c23b17a5) (w 0x8cc457423b8ffe 0x183607e8c2c8bfb 0x17f618185fd066d 0x1d2a30bc98708b6)) (q (w 0xcbc3e08201070a 0x1d2c0c987388c3b 0x188606f89bf0f72 0x41407885230ca5) (w 0xc6c07884ea8c53 0x17942ce84ea81e3 0x274439c462b820a 0x2174379826f0c36)))))) (q (q (q (q (q (w 0x87c12a827a8c37 0x135c1de8ab0843f 0x194a26bc481020e 0x40c07787231592) (w 0xd9a31bc0d50202 0x250a0b5c16b10ae 0x14c426587b707d2 0xbd41d94531904a)) (q (w 0xe2e21387cd0716 0x109e2b3800d0db5 0x161231cc3890db5 0xc2c19440a18142) (w 0xb6c5d3463b83ee 0x18fe2a486d885b7 0x15962a084c70ac9 0x16ea323c2a90db5))) (q (q (w 0xe240f745bb86f2 0x132e26583e883df 0x250a325c1ef0db5 0xe243db85cb0996) (w 0x19365c182190997 0x10a232dc43307f5 0x13d423a442983ae 0x1e52334c22f07c6)) (q (w 0x1034367466b85ce 0x126c0f48af68ce3 0x2e2419881050026 0xcc636783170fee) (w 0x97c13587eb1549 0xdbc18a834b047a 0x1b3c5e389b50d8a 0x1b2419886c705c2)))) (q (q (q (w 0x1b3c1e286710d7e 0xba46058b928663 0x15342c289f71596 0x126e18f8a7485d3) (w 0x1b3c33184bd0d8a 0x1b3c22086608ce3 0xcc436186710d8e 0x4ec07246618d92)) (q (w 0x16241388017061a 0x5e1008ba90f96 0xbb44de855913c9 0x2f432c85e50a82) (w 0x7dc367866301ca 0x4ee1328985040e 0x184404080531415 0x18140c585d3036e))) (q (q (w 0xcac4b783af061a 0x1b0c33189bd0f72 0x198409d86c90662 0x1b2c021820703ee) (w 0x261436782ed0a3a 0x7cc19886c304ca 0x2f2436240538d92 0x27d4363810b08aa)) (q (w 0x8f423f87c1119e 0x2dc415c86cc8277 0x4ec06c89bd13ca 0x198c029805504de) (w 0xbb428e86cb040e 0x1b0c13289850d9e 0x14e36481f30662 0x22bc3d983d30d8d))))) (q (q (q (q (w 0x15a445085410db2 0x1b3c02183e3092a 0x67415f413b8cc2 0xf4e2a68b13036f) (w 0x18fa22aca4d100d 0x1afc09d86d507a6 0x1794457405380a6 0x16442db85410b42)) (q (w 0xadc36c8329060a 0x14c33086cf0086 0x292a09dc3310d86 0x1b5419886c300a6) (w 0x22da029c63f0276 0xc14367813b8882 0x1b521e9c6c30652 0x1b0c1e9855988a6))) (q (q (w 0x28c15e808887a7 0xebc2c2857d0316 0x2f42eb82e70f4e 0x10c2a088a10cb2) (w 0x1afc36a864307c6 0x80410681fb041e 0x198402983d303e6 0x1b3c33183310d86)) (q (w 0x52c36d40538d92 0x28e2a08585085e 0x1b3a00bc63b002d 0x1e5436c80a31512) (w 0xb9c1d781a70cc6 0xb8400b40a38d92 0x127420d889e802f 0x19642ce85e48297)))) (q (q (q (w 0xc0c27582f701e2 0x1b1c36281870db2 0x1b2433184ef10f6 0x1452198c0a30d9e) (w 0xf4e36786d90f42 0x19642f2859d10dd 0x111436780530fca 0xf340b5441b8146)) (q (w 0x16f4252844108b6 0xdbc222841b0a82 0x1b3c1e981890db6 0x1b0c25e86c70146) (w 0x5ae33186c90662 0x78419f879b0da1 0x196427280bd0ba2 0x13dc331807f0b42))) (q (q (w 0xf343f480350d96 0x99436784410d9e 0x1b642a087b280ff 0x106e11585830a1a) (w 0x166c22d83490f41 0x1b0c05186cf0836 0xf1c03f43498662 0x224c00f86db0692)) (q (w 0x28c02986cf0f82 0x5ac36283310d86 0xd2640685b680ff 0xcac2c88ab3124e) (w 0x196403a80e88837 0xe5c123876900c2 0x1bb203ac31d0d9e 0xca42a9833f03c2))))))) (q (q (q (q (q (q (w 0x16e444285bd0b1a 0x1b4407087350296 0xd423f88d90836 0x2acc36786630d96) (w 0x1d434f8793183e 0x1fc36386db07a6 0x1b0c05186cf00a6 0x1d60b586c50662)) (q (w 0x104a03fc0a307a5 0x7dc10382cf146a 0x9140c482af06ee 0x3a62d187b9120e) (w 0x1b2403a89bd0d7d 0x187c2a9847082d7 0xbb40408381177a 0xb6a040c18b1566))) (q (q (w 0xaf415c82430afe 0xbb42d180810822 0x66a040c9e50316 0x3a43628081026e) (w 0x198c36480530d7e 0x29446c408186aa 0x1b6c040843f0902 0x1d4367807f02d6)) (q (w 0x4a40da407f80a6 0x277c4f080408103 0x106449820703ee 0x1b2c39a847908cd) (w 0x124426c40a58b46 0x2fc06186d1014a 0x10434f80e50102 0x1f0444981f7040e)))) (q (q (q (w 0x3a4362807f0d8e 0x1afc36780530cc6 0x1b1203fc6c900ea 0x13bc3638071147a) (w 0x8d402980750d7e 0x1d6051807f0d86 0x1b1c03fc4411525 0x1b3c1ab86c30f82)) (q (w 0x31c434408181aa 0x129449387a0814b 0x108c0b881128187 0x12342db86d10d96) (w 0x249c2c885970902 0x17145ec86d90656 0x196407d869f0186 0x1b0c3e086c7014a))) (q (q (w 0x2042cd84f30fd6 0x35436780530b46 0x2022040c6db00ea 0x1fac22080a58632) (w 0x1f0436140c38d9e 0x30e03a80d50186 0x204362893100e9 0x2042af86c28103)) (q (w 0x20605180c30d8e 0x1fac3d982cb0d8d 0x1b3c220854100ea 0x28c04082f70db2) (w 0x30c13a86c28187 0x2042a082f70db2 0x1d6051807501aa 0x1d436a8c690655))))) (q (q (q (q (w 0x20636780d510c2 0x1b6454485411151 0x1b5402984e70d9e 0x206361808100ea) (w 0x28e04080750a3d 0x139c051819d09f5 0x1b540408b1300a6 0xf14367408180ea)) (q (w 0x154436a40818102 0x12aa051c08100ea 0x1e24312864115c6 0x278a061c41f0786) (w 0x175c02f853f087a 0x190439a87d10c26 0x127425483e70da2 0xef420f80c3020e))) (q (q (w 0x13f427d869903fa 0x168c36786631362 0x1d436a805309ce 0x14e05184a50102) (w 0x1d436a88810c7d 0x1082029c0530102 0xf1c24880fd107e 0xa2c2ff8a8480eb)) (q (w 0x3ac3e086590d8e 0x1b0c24880d501f6 0x1b3a03ac6cf00ea 0x10fc3c640818882) (w 0x1b0c02186d10d8a 0x33c2d185a50b4e 0x7bc29840a38d9e 0x30c41e86c68187)))) (q (q (q (w 0x20e2061c6db00a6 0x192c02940c7893a 0x4a62aa87b30d8e 0xf40d3847d027d) (w 0x35403a83b50d3e 0xf1c246808108b2 0x1b1436886cf00a6 0x2aac46986be807b)) (q (w 0x1a7c0a581d707da 0x1cd423c8521166a 0x1b44362803d0d96 0x14c1c48be10552) (w 0x1b6c06181290146 0x1d6240812c807b 0xe2040c6470185 0x1b1402986bf084e))) (q (q (w 0x1edc4a186da8073 0x1b1a051c2a70432 0x30c35f80030072 0x150405140038d8a) (w 0x4a417c822b007a 0x20cc363403980a6 0xe55980030072 0xc41e80810d8d)) (q (w 0x27240ba40038c7e 0xacc4c04039877a 0xf6105857d0562 0x1b1c36d882900a5) (w 0x20602980030816 0xbe41148561054d 0xd8c32c87ff1622 0x1b1404083250646)))))) (q (q (q (q (q (w 0x102c36386d50d9e 0x1702040c0530006 0x1b5404081f9169a 0x14c001840b0d8e) (w 0x86426586da8103 0xc20586c706d2 0xc2ac40a380a6 0x30c04080a28187)) (q (w 0xc20586c70c72 0x292c36a405380a6 0x18fc0018053130a 0x14c20686c280a7) (w 0x6c1e240818d9e 0x14c36180810d7e 0xe36780030daa 0x1bca029ca031505))) (q (q (w 0x2e243a540818036 0x1ce407e869b030e 0x9c2051c23b01f2 0x4c0f980bd05d2) (w 0x1d2c2378c450582 0x153451b87b30006 0xbb434d87ff0f4a 0x28c35e885d0de6)) (q (w 0x1e1c42e86f30036 0x16c45af40a38f3e 0xa061c3850e96 0xf9c06180f986fe) (w 0x27a2061c4a50f4a 0x1fd2094c7870c52 0x4b606188af091a 0x3e61f3846f01f1)))) (q (q (q (w 0x4b408283c90c2d 0x30e06187a501f2 0x1e1a07cc1d10005 0x30e3ae85490186) (w 0x302040c85d0101 0x1e7c05180c30092 0x185a051c85d0de6 0x186a013c54d004e)) (q (w 0x4340d7877705ba 0x233c46d80030222 0xf0401380d50206 0x1542a689f7077a) (w 0x1bcc04080a30eda 0x1ce415f879f10ba 0x1af44cb80810252 0x9e3d280a30f3e))) (q (q (w 0x1e7c01389b70bd5 0x1e1c42e86f30f4a 0xccc29187ea804f 0x9e02480268103) (w 0x28e013881d1811 0x30601380ed0005 0x22cc58b87f709c1 0x4a446187870e96)) (q (w 0x30e2a487a5004e 0x194c20a80bd1435 0x89411c855505c6 0x304013869b046a) (w 0x28c35e85490f4a 0x30c39c885d0de6 0x51c46088ce81db 0x110425682670eda))))) (q (q (q (q (w 0x30c39c80ed106e 0x1bcc01380a30d7a 0xef432d40ed90ba 0x14b4027876d132e) (w 0x2acc51c80430812 0x235403887b31772 0x9c076874b140e 0x1af42a487a50182)) (q (w 0x1ce442e86f30146 0x9e3c380c311ca 0x9c391869b093d 0xb8c100806e809f) (w 0x13c15b87a480df 0x1be013872300de 0x8243e1854309f9 0x1c4037879e80e3))) (q (q (w 0x9c391869b090e 0xc744a3851480df 0x277c15c874b1336 0x26f44f2836f0916) (w 0x9c391869b090e 0x29ea038c04f0f4a 0x151c3a5829b0506 0x1c8c46482e30402)) (q (w 0x1c43ae82b7004e 0x121c216804f0f4a 0x1bc01387230d36 0x8243f08abe80df) (w 0x13c3d2806f0f3e 0x13e01387230e72 0x1ecc04985530859 0x321455983850e96)))) (q (q (q (w 0xc01387230d36 0x1c6247827e80df 0x9c391861d01aa 0xc03786bd0f0e) (w 0x23244c8874a8127 0x13c07c875c8147 0x9c05187228183 0x1ce4027875d0006)) (q (w 0xe1425b86888187 0x1e943fe80c10186 0x13c001875d0126 0x28c1c5875c8127) (w 0x9c391875d0126 0x24e02780030e72 0x1e92051c04f00d5 0x28c0138723190a))) (q (q (w 0x306176874e8147 0x24c061c1370412 0x3b602780270e46 0xc03b81c717c5) (w 0x97414389668223 0x4b62f685988253 0x4941a9823d03d9 0x44409b8129012e)) (q (w 0xebc4de818b06de 0x224c0f989df05da 0x392088c0270e46 0x7dc0888653017a) (w 0x1a6c44987c1040e 0x9c3918779026e 0x1d2c28d876e817b 0xc4de836f017a)))))))) (q (q (q (q (q (q (w 0x39614a8786817b 0x1e1c2a083cd001d 0x1d2c01387230f66 0x1e1c07b80bd01ca) (w 0x1e7c00182b70f4a 0x13c39c80a301da 0x12d43c3400f8126 0x1d2c0d384608147)) (q (w 0xbb434d8041075e 0x9c39186370146 0x2f600180a38f0e 0xc744b0836f1369) (w 0x394464874a81cb 0x1af405e80270e46 0x13c0018093001e 0x37c001400f8e72))) (q (q (w 0x54c03087bc809f 0x1caa049c8b102b2 0x2f601387230bb2 0x20e017845f0105) (w 0x115c03e82c511f5 0x16dc3c38541091e 0x11e441085b9094a 0x117c067876d07c2)) (q (w 0x16c40138723005e 0x244c3ae80bd0f3e 0x3c37987a50e72 0x1f440b878680fb) (w 0x1bcc3d280bd0f3e 0x24a03ec739001e 0x12e400140bd872a 0x1e1c24780bc81cb)))) (q (q (q (w 0x1bcc06a807d0e96 0x118203ec739001e 0xc3c381cb01ee 0x9c39185d9153e) (w 0x5c40aa805e817b 0x2f43cf80b107ae 0x12942db874b0846 0x16442ca830b0612)) (q (w 0x33c3b6832b124e 0x3c379802f0f4a 0x1f401387230e72 0x1f4041873880fb) (w 0x1e1a058c00f0de6 0xc0e5860301ee 0x1f4058879f0bb2 0x1c8c3d2800f0de6))) (q (q (w 0x1a6c235407d804e 0x22ba058c0270e46 0x2cac133859b119a 0x1e7c29987870972) (w 0x1f435e83e70162 0x2f600786f30f4a 0xf1c2db893f065d 0x37c19587870b22)) (q (w 0x1e7c29980bd0006 0x1e9437983e70162 0x1f435e80270e46 0x44c08e40bd801e) (w 0x150424a81a90282 0x16dc1068b250096 0x16442cb85f9131e 0x2ee4195832f085a))))) (q (q (q (q (w 0x1db4379869b01be 0x2f44cb8ab3183e 0x1e940138723019e 0x3b6007807d0d7a) (w 0x2c9402581a709ad 0x155408985d10f22 0x165c18585b70846 0x1a6c19589270b22)) (q (w 0x1c8c0678ab3183e 0x12e25c87a5004e 0x1d2c17f81cf08c1 0x16e42de883904da) (w 0x48c3c883d70296 0x307c34d80d501c2 0xc25c80270e46 0x444025832e8223))) (q (q (w 0x265c559876d0e72 0x1e940138723017a 0x13dc007807d0d7a 0x162025c0ed0006) (w 0x208445083e10ef2 0x12e4025804307c6 0x2f400786f30e72 0x12e3c380ed0006)) (q (w 0x2acc02581330f3d 0x1af405e876d183e 0x1c8c34d87a500fa 0x176c08e404b804e) (w 0xebc09f83470566 0x1d740d88c5f11c6 0x3c37980df0c42 0x1c8c60f85d30bee)))) (q (q (q (w 0x12c035869b004e 0x1c8c3cf821303fe 0x139c02f4059804e 0x1e441ec83f507be) (w 0x11fc23e89970f0e 0x18b4308805908ee 0x1a6c60f85df0ba6 0x84c0ff8137019e)) (q (w 0x1e7c0138723001e 0x17e3fe800280b3 0x1ae0e7807712b5 0x2afc3c385411511) (w 0x1f601387230096 0x2f60138723041e 0xe5c247868f0dad 0x110400786f30e72))) (q (q (w 0x1f2076c04b0966 0x1e1a02cc79f00b2 0x23f203ec0bd01da 0x219412b80090592) (w 0x12cc247868f0126 0x3540f987871226 0x1f43a587c11126 0x1ce405e80590d7a)) (q (w 0x1e7c025800f0de6 0xc0202cc0270e46 0x31ec46e807d885e 0x123c544854105ee) (w 0x16402587870966 0x3c37989130eba 0xacc20840bd8e72 0x26fc47187ef068e)))))) (q (q (q (q (q (w 0x219c46e40ed81be 0x4463c38a8905ee 0x64c00189bf0e95 0x1c8c088875d1266) (w 0x12c3798739004e 0x3c05e86bd00b2 0x19e44508320801f 0x20841f1825b0086)) (q (w 0x15540e0874a8097 0x241a02cc5bd1072 0x146c00140bd83e6 0x72c0eb87d28223) (w 0x15243d2800f0d36 0x3ac2218a768227 0x562075c3c70c5e 0x3c183832b01aa))) (q (q (w 0x47608980270e46 0x542094c48f0f0d 0x1d2c1bc80030462 0x1a6c25e81890ee2) (w 0x4ce00780270e46 0x1d7402c84a50559 0xcac06a87870266 0x44c094811d00ca)) (q (w 0x1c8c09b800f060e 0x1662a487a5004e 0x1a6c24f80710005 0x1c8c00787b901aa) (w 0x1e1c02c86f3004e 0x44e2f387a480e3 0x9c391893900e2 0x1c602c86f3001e)))) (q (q (q (w 0x1bcc03889410f3d 0x9c391800f00b2 0x1c6257856a80b3 0x32a02cc0590f0d) (w 0x2e3c08a85b70b1e 0x112c09189970f22 0x175c00186490972 0x7c0fd80d501be)) (q (w 0xca43dc8c1f03e6 0x1e9464285550de6 0xc1c067869b0092 0x1af400780270e46) (w 0x1d72024c78700b2 0x7842e880a300de 0x48c3c881150c46 0x35406f80030972))) (q (q (w 0xca43dc8c1f003e 0x1af400783070d36 0x1e7c024878700b2 0x12408980270e46) (w 0xa024c79f0f0e 0x364376406f95d6 0x8c1df85af03fe 0xafc2db8a4b0656)) (q (w 0x1a6c3d280b10a9a 0x3c0138723060e 0x152402c86bd0092 0x9e07b8002801f) (w 0xb92024c1cb0005 0x21cc1d588e30356 0xea41b781e680b3 0x29605280128147))))) (w 0xde41d7828f0d21 0x5980b2 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1277980),(2,122060287901856),(3,106115154387104),(4,6752296553832225243180),(6,140203706032315),(7,254),(8,631418638897872126866049228952),(9,10872832132),(11,2398315445104255664134),(13,6778363945),(14,8389435451),(16,454903148340084742),(18,574473397201542202150809305240),(19,117108257234972),(21,125357748953229),(22,959372284820365376),(23,100616656592982),(24,108312969625746),(26,13423403111),(27,11274821639),(28,71637304308217745167220809),(29,16322195845417702990692356),(30,59377319321647),(31,128108407095399),(32,2398342471100066373638),(33,15369789542),(34,1071984269831225446),(36,10805780508),(37,1031441424938508390),(38,4612140911129562161158),(39,85765463941141),(41,837725059585220637),(43,8117526774614707314738),(44,37781330187409464616001542),(45,1044928032014377004),(47,16980287516),(51,9298185939430253527085),(52,70125076996477583451422852),(53,1139513520599212076),(55,85765598388249),(56,139102718189728),(57,5903665253400882323589),(58,999917329071923347),(59,86321394720812),(60,86321126219820),(61,1736885),(62,120960775233569),(63,124259109658807),(64,117110136520748),(65,1031434827868741785),(66,860235361543446553),(67,97318054649901),(68,1783450743219552262),(69,250083535304771048058134855686),(72,1071984269830963302),(73,7969817694243189366932),(74,14430150806),(75,11678236816),(76,6752319071829623316532),(77,8449514115399230496870),(79,1031441425877975186),(80,59378996879377),(81,824249452457369648),(82,1031439775536660612),(83,14228602945),(85,8412530541513355190317),(91,122060556402833),(92,9408663729242681507942),(94,11073413173),(96,292756518183600152),(97,5645158585855172223004),(98,68723839295543),(99,563008232638341148),(100,122060555853971),(102,7449616431),(103,974901),(114,14832803868),(115,9408681737044121247788),(116,31132238179533402805600262),(117,8449626716386238996633),(118,217897093951282732791813505030),(120,1031441424804110380),(122,68915450200581002192322588),(124,12953329692),(127,14647169687227289714694),(131,120960709206212),(132,7822230220408129495172),(135,160630226750393618919425751951376499392516),(136,102815276302364),(139,125908578377881),(140,106115624132759),(141,98966247776308),(143,4353922552585622577225),(145,120960709206164),(147,17114341559),(149,255041944922832813094984720406),(150,20273120522526108180050030025536225284),(151,968374536876777616),(152,65289927305006456155340946),(154,963870386419859607),(157,125908377026662),(163,990910129817174168),(166,109961968525449),(167,58280492236830),(168,972894630051029036),(171,58280357961756),(173,89070979195029),(175,990894732896010284),(185,77075773301490041740353689),(186,8744788124117867741264),(187,28110772063615235758661640),(188,6899798442230055862412),(192,8560320698774942449773),(195,562985691509088262),(196,292768064330964998),(199,292185889310847271155605798982),(203,7785381783651287769232),(204,10805829785),(208,954848893110493205),(209,37782842779882865614258182),(210,792727003912568876),(219,563009334163578908),(220,160627899992856897011900103907801579978758),(221,97318121750572),(223,10805829789),(225,66498742340552959244533804),(226,131404593086625),(229,10805813401),(231,10805813393),(233,7969862727489610219665),(234,125906229420180),(235,12953329817),(236,12953329809),(237,396351403905458184),(238,1031449123533430937),(245,819750800901554279),(248,217711691915340),(250,247724370804678691),(252,869297544702009446),(257,24741763293189),(264,138552693063739),(268,102816082649132),(269,92919806844972),(271,70126146939160705197211750),(272,567040919897271695007047196794),(273,125905155678252),(275,99517145063468),(276,92919806599212),(277,125905424130092),(281,99516876365868),(282,125906229436460),(283,125905155432492),(287,262466260317357209541922652166),(291,1148520721598849171),(292,10201563160),(293,10846969271807239315490),(294,10847144907794660253730),(295,122060287942816),(296,68726255485005),(298,92919941062758),(300,96218610196582),(301,100616656707686),(303,100616522457190),(304,4611978784841511706630),(305,128108474212454),(307,1031445275242807497),(308,999917329072144534),(313,53501203269633363779174548),(316,68726255165481),(322,20272877123707948102699750413073170436),(324,1393940871414316947698861377338917273036963844),(325,102815814148140),(326,3726535067105235279878),(328,102266259726381),(331,2398342471100334809094),(335,100616455266451),(336,12953567401),(337,118761551708308),(338,117110136447129),(340,140200283398247),(341,12953510057),(343,463901001746030614),(346,8117540287062857916569),(347,16980418604),(349,1139513522008596628),(351,8389435460),(352,959369537114906668),(353,12819243169),(355,11476983853),(357,125908175773859),(358,106114751537196),(360,106115086336028),(362,1785032800991473074158807715840004),(363,35737819144217),(364,1031448572972048517),(373,35736879603729),(375,97318121644076),(377,97318524493868),(378,106114751782956),(379,139104127590444),(380,106114751733804),(381,864788446912315437),(382,7121258456904314716204),(385,99516742271020),(392,104465887043750),(406,1148538865352925341),(414,292182262275129489041381335062),(419,396351403905458196),(420,563017030744907804),(427,124259109626037),(428,36874635854231388117213190),(429,11073396786),(430,2089150),(445,727939573032759270589312852002),(446,102816619552812),(447,68726255321117),(449,1071982617677865062),(451,106115422879788),(454,7969952775289411395637),(458,102816619552937),(464,1784988232429828100859858172190740),(465,19608263091149240057420008985509019652),(470,35737819275296),(472,68722496970780),(487,7268809891495854358661),(488,1031441426146468003),(493,4353895523839958990921),(494,12027736547205984059400),(495,118210990497894),(496,14362935495),(497,128108473950310),(498,131407277514854),(500,106114751643692),(504,11678261405),(505,8449509606301105324134),(508,3246955758230264004625),(514,105556404969513),(515,1026922973178863641),(516,1031441426146566246),(519,76169337240729098476552236),(520,19042721724462630468452358),(522,217711691792413),(523,27179958348),(524,139103523536941),(526,1513269952768245776),(530,28110181947953809681596420),(532,140200685805612),(533,98962019614745),(534,26575978572),(538,761199606222594092),(539,14027399313),(546,104466155331628),(547,7084360440960562659373),(549,69219120699707185345888404),(550,8707894648615906992292),(551,837768495126847540),(553,6778429485),(554,2048684320007537173091683370418182),(561,1765436344710070278),(564,1841997538375368710),(566,9408812373322977845350),(569,1787958191540379654),(570,1062977070777532518),(576,14564384981),(577,3557007379),(578,1736756),(579,1787958191875923974),(580,14564384921),(581,14610114065644726231046),(582,14564368585),(583,14564368537),(585,14564270233),(587,26374651980),(589,117110270615654),(590,58280358019100),(591,562979093231149062),(598,1810645),(600,1810589),(604,14832803997),(605,17114587351),(606,292766415063523334),(607,562985690569449478),(609,119310501969972),(610,1827031),(611,2089183),(612,1826975),(614,68726859104301),(615,14967087265),(616,7379517376978602893321),(617,1031424932129742981),(618,14967054497),(621,999920078052524192),(622,122060556402848),(623,122060556337312),(625,463922444504809545),(629,1031423832416747564),(632,140203772993638),(634,16913375277),(636,454901499743821865),(639,454917443333562373),(641,8412674653403164614756),(642,6641589058989466239028),(643,531481387455733807),(647,60480052568134),(648,815243895423434780),(649,959372285894344768),(650,139103590645804),(653,102815277228076),(654,1031441426146426982),(657,12148039724),(658,115460667629670),(659,9408884436961980653670),(660,70126146605849796980318256),(661,1062975419631042662),(662,8449626707039047622765),(663,1062977070777794662),(666,8449369985366539518054),(667,1031433177661751398),(668,6235747184072773926956),(669,563005482315522054),(670,7248273455),(676,253),(679,100617462030380),(687,125906632220716),(689,139103523479597),(690,1148548211871850541),(692,1139536611148349484),(694,1648378493627318318),(695,842266049990410284),(696,8560050449808729817132),(697,6899870506421901688876),(699,6899897525270080618520),(700,6752269528935523483692),(704,58031132854396478210514969),(709,106115422748716),(724,16040583271),(725,8117526747124300029996),(730,328798509677707289),(733,262466260317433782831356706822),(735,1031432078149599276),(736,106115624149036),(744,247601307516997993676629131268),(746,116561117847597),(750,15053020601789300105250),(752,19345137664821423367127046),(753,99516071059500),(754,8707894651364685422636),(756,1062975420436652134),(759,3186983),(760,842272647463206956),(761,64380908375745644525223960),(762,117108861280405),(765,1031427131153031212),(766,7859263334439393067052),(768,3350811),(772,3252517),(773,128759063745601487286313205764),(774,959366237305085976),(775,131235548065689596120856051716),(777,3252519),(779,8117526766917120065580),(780,17115575196118854954555363392942555140),(785,30240126844950),(787,4353854988144777551891),(789,8707894644215712358444),(792,4612140911129226616838),(793,104465886945443),(794,900808995714924616),(797,3557105699),(801,1062975417483559014),(806,1148524020402397228),(808,756693807639068712),(810,1026909785281298532),(814,116559105376388),(818,810737003167514676),(820,9298190436981426405421),(821,68723839180806),(822,864780198695960640),(832,9999704117),(833,980468158114151975382268747782),(834,454892702778204165),(842,9999654962),(844,486445391383642117),(846,1071982616738316390),(860,531476438982516743),(870,14610114065644726198278),(873,14462540113055049785350),(883,3726535070953525977094),(886,3911052035891010781188),(898,4612028327737356951558),(906,4611978777693947928582),(919,2393470426779775550215495604109316),(927,122060086157466),(930,30829600855720030204313616),(938,37782916607404202556366854),(943,68722698330140),(945,954873079078248519),(952,562985691240439814),(953,19647000139807061178548248),(954,255046175868076077115141914630),(969,15369674953),(970,562985690770808838),(977,68726255288365),(979,4362584109),(981,3468384250457521315862),(982,2072604),(984,117661971980313),(985,8389492795),(986,69217755483002701450870947),(987,12953436321),(988,3691421716),(991,15168135315),(992,3959857172),(995,819744202422255670),(997,29140413947945),(1002,70126147164364328548991108),(1003,160946109008552235716474617860),(1006,117661167190105),(1009,15168348338),(1011,529894556218609826057891037206),(1012,12282388612),(1013,117110136389781),(1015,35737349365785),(1016,8191345276105998401687),(1017,100616253915238),(1023,2072789),(1025,7896030721796641939608),(1027,2048684318193890189252707674636294),(1029,1026909235994984512),(1040,1031433178601300070),(1041,120960776315028),(1043,116560715817068),(1045,12148088995),(1046,106114751733918),(1047,100616656674966),(1049,68726590758940),(1052,8389361723),(1053,842270998262923327),(1056,855784546461098086),(1058,959369535504416915),(1065,6420228132309881241733),(1066,842270997658943632),(1067,12550824068),(1082,16980476061),(1083,105785363044246049708556310),(1084,140200551866512),(1088,68726255484973),(1089,8412706206641659748499),(1090,8389361715),(1092,7084364968756828586048),(1093,95668317429913),(1096,59380540940324),(1097,3959857188),(1098,131403519107230),(1100,8449581680390569140357),(1102,17114292407),(1104,8560320698775009304709),(1105,124259244089522),(1106,7010587004609315938448),(1110,8389607525),(1111,117112149655684),(1112,11678261401),(1114,71335072956957907634782341),(1115,125908175700070),(1117,68726725320740),(1121,8389091373),(1124,32439150157865),(1125,67627213692964),(1128,12483649703),(1130,531457195314110505),(1132,140202162692294),(1133,3246955742287815188500),(1134,4362444832),(1137,35738288889881),(1144,9297888680411887976572),(1148,68726255534148),(1151,391847256133091353),(1153,463918595274227734),(1155,3691421732),(1156,140200283398301),(1160,65289927142860925175013524),(1161,106115154387097),(1162,454892702644117512),(1169,3247018800378709966856),(1171,68725651185684),(1178,4353895526037841027107),(1180,30240126902313),(1181,55314776475501594624000133),(1182,7416415369282788204646),(1184,55529028624425),(1186,8389435484),(1189,463904850171043881),(1196,105014568083509),(1199,104466155282579),(1202,139102718173205),(1203,8449410519962276364451),(1204,140203706007647),(1206,4353823444802960932889),(1208,35666780062882019517325337),(1212,1148548761762881719),(1213,7822243735055369429124),(1214,1134996176338190460),(1217,34088551882774),(1219,990909029164671124),(1222,62870636635070970534658181),(1223,1787958192546824196),(1236,4584265326651235903461798242115639),(1237,454889953663721480),(1242,35738289020969),(1245,9297974263098257735804),(1246,4362584105),(1247,32439150026777),(1250,328789163828871193),(1259,48380189507591),(1264,35738087579673),(1266,4362412064),(1268,12282405012),(1269,48380659310599),(1270,328785315336847385),(1271,1771072098454263242773),(1275,59380406231075),(1277,100067638698036),(1279,3246811620502199762961),(1282,35737148039193),(1283,531457195313979417),(1286,26391030816776),(1294,15168364722),(1299,100063477383175),(1300,115461003173990),(1301,15168086163),(1302,116561655046169),(1303,30239724216328),(1304,11879170156),(1306,35736879570961),(1307,35736879603737),(1310,100617461989524),(1313,99516809453715),(1315,959369537115160723),(1317,68726255165476),(1322,4362526767),(1324,959369537115160729),(1326,118781315487992126812241924),(1329,3246811622151735681029),(1332,16980410413),(1333,100066363891861),(1335,1135009372893569078),(1340,125906229469332),(1343,990910679572963476),(1347,7859150744447635071034),(1348,16980476117),(1350,328787514561429529),(1351,2072733),(1352,106114214789265),(1354,7859177755599434850368),(1369,1024107),(1371,990909030103941189),(1372,454892702644117542),(1375,59380406329380),(1377,1787958191540346886),(1378,65289853517990025115377714),(1381,68726255288356),(1384,8389492787),(1387,99517815881786),(1393,8389484589),(1397,30240126771225),(1407,7969817686545936883848),(1409,4362313745),(1412,68726255165485),(1413,7859218299540953260168),(1416,55529028624429),(1417,8389484645),(1420,104466155479194),(1422,954846687443263509),(1429,8560320691625230835845),(1430,864791745782644800),(1435,99517144924293),(1442,564565947767651419570452988041),(1446,56631627259949),(1450,100617260679327),(1453,4161200135),(1454,824257699868868660),(1464,14646953507848106164230),(1469,3246811620502199779345),(1472,8449599694786998206597),(1474,252556090210058487432931753988),(1477,495452590638030889),(1484,531454995149824019),(1492,29140078370836),(1498,8449599696438547423365),(1500,8389238813),(1503,15089675361768039424006),(1506,35738087776304),(1507,35738087776301),(1512,8389582949),(1513,99516809420947),(1516,990910679573217413),(1520,17114521790),(1521,87971467526284),(1532,125908309475372),(1533,999920077649633427),(1547,7969754636150751002769),(1548,328789163828887577),(1551,3556974611),(1554,267409557292726604991842942982),(1556,1031423832416821381),(1564,3246874671996763054100),(1566,1787958191875891206),(1572,29140078239749),(1573,15168061595),(1579,15168430258),(1581,17114521663),(1583,4362280977),(1584,9297978736455878959163),(1586,102266795630643),(1588,8389435443),(1599,102266795630628),(1602,68723033874473),(1604,860252403705200662)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2442044 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b8a058c6670cd5 0x40c00140cb9186 0x40e326800e81ef 0x27ea089c2290ae5) (w 0x111c390411d819e 0x8a40d241298e1a 0x72c5f141338376 0x1ca09fc07901e6)) (q (w 0x3a039c87906c2 0x3c039814b86ba 0x3a039c0f30396 0x172c00740f3898e) (w 0xc8c039801282a7 0x29c3a84155864a 0x22c4244891082d7 0x29ac091813482e3))) (q (q (w 0x1ee43964135832a 0x113c39041938e2e 0x37c0728122832b 0x13b449a419b81aa) (w 0x6be46c800e833b 0xcac09e8019131d 0x10b40d880df1586 0x66c1954019893a)) (q (w 0x18d42628074836b 0x28b421f847717b2 0x28a203ac1370fba 0x1d400788d9006a) (w 0x4dc3ee8a2d087e 0x12ec3f8826880eb 0x1d43ee8a2d087e 0x28b4256800f026e)))) (q (q (q (w 0xbe446881a480eb 0x12c400141a585fa 0x72e11b850a8383 0x3a0c1c1830005) (w 0x39c00141d18732 0x79e214800e81cf 0x21e404b81691631 0x110424782a282d3)) (q (w 0x29fc2fe41ed81fa 0x1dc41d841ef88ae 0x82e2a4879d0d26 0x1d1a006c00d001d) (w 0xae4044420f8b62 0xae460c841c844b 0x30f431e86cd019a 0xbb44de89e5006e))) (q (q (w 0x172a118cc5f04ca 0x257c00985ab09aa 0x54625c851b02a2 0x2c4c0b7854d036d) (w 0x6de634832b009e 0x47c1eb81e10745 0x6dc242411f9206 0x2c0c07642378f02)) (q (w 0x1ec4547800315d6 0x3c242868717c2 0x1b9c035800281db 0x1214076836f10f2) (w 0x1e140078687014e 0x1972035c781046e 0x23403084350af2 0x23612d80b9053e))))) (q (q (q (q (w 0x7cc11389070e2d 0x3b617780b984ee 0x12f414680e70e81 0x1d02073c00f0d0e) (w 0x39c38b8169178a 0x3b405c82d305e6 0x2e6007808d0e5a 0x1c5c146813f0005)) (q (w 0x23439686870bc6 0x148c38b40ed801e 0x19742b78741097a 0x1a1c05c80ed027f) (w 0x2e6007808d0e5a 0x188c001810b10a5 0x1a1c2f18717051a 0x8f4007808d0e5a))) (q (q (w 0x2f4a076c0b904b2 0x1cb40738717044e 0x5a6007808d01cf 0x2e412a80ed0cba) (w 0x1740b4813e8173 0x23439686870172 0x1ac3588781001e 0x3c123816a811b)) (q (w 0x197205cc0e7074a 0xf3a073c5e30a46 0x5e401981eb0376 0x17411480790226) (w 0xc28d865d02b6 0x1c5c25e828d0e82 0xcec05c868701ce 0x2634201803e81cf)))) (q (q (q (w 0x24ec44582ef00b6 0x8a403c80090066 0xce32e815b00ba 0x5cc02dcb550375) (w 0x17610d831f04a6 0x2c0c3ba82a90e81 0x1214001800f0d0e 0x39c396805d0066)) (q (w 0x1ac404680b9001e 0x2ae2019c78100d6 0x6ac37384110572 0x82448383af0366) (w 0x1a1c1aa807b0e2e 0xe943c0816b05da 0xaea02ec0330dd2 0x29c28d815502b6))) (q (q (w 0x9e4242408d8d62 0x174001808d0f0a 0x1e0403580330dd2 0xb9c34387948067) (w 0x114c242405d8f0a 0x25ea019c0330f02 0x134c1a5834d04be 0x16fc01c864280d7)) (q (w 0xe629482e70456 0xa42a08a3104f5 0x8ac2df86430faa 0x1e9a014c3e30086) (w 0x159c1f0802918b6 0x3c1c1825b1042 0x7ec30740298066 0xca452a82d701c2)))))) (q (q (q (q (q (w 0x121403d83070326 0x16f2046c72d0d0e 0x15045598771093a 0x8ac2b486430f0a) (w 0x1a1c2188433011a 0x1d84014872d0066 0x11fc01983e30072 0x1cc50e40398ec2)) (q (w 0x1dc43a087d50006 0x1e1402e81870456 0x1cb4343848900e2 0xe435888b10052) (w 0xcc1f180430a4e 0x10c424e4039801e 0x5d43b88ab30b7a 0x16fc32187850a82))) (q (q (w 0x1cb4343822b0ad2 0xcc01c83e10052 0x6042be40298ec2 0x1142b380290baa) (w 0x10c1f1803907c2 0x892014c3a50066 0x9ac58181ab090e 0xebc2da8773136a)) (q (w 0x1a1c24282ed0402 0x146c61480128073 0xc3a081551486 0x8d43438771018a) (w 0x1d8401486e90072 0xc5403540458066 0x26f41b780450e5a 0x11601980290dd2)))) (q (q (q (w 0xd9c035c8330e81 0x2acc02185a10942 0x1a1c24f89bd06de 0x1c5c01486e90066) (w 0x1aa038c6b1008a 0x127c001807102aa 0x1a1c35880450e2e 0x11601486e91566)) (q (w 0x17ec3a280c50e81 0x283400187170572 0x28dc51a823104de 0x62c01c82ed00aa) (w 0x11401989e5137a 0x2fe43b080290dd2 0x1ba401987610072 0xc940b540298052))) (q (q (w 0x95432e84490b42 0xcc02182d9074a 0x2d426d40398052 0x10041fe821f05f6) (w 0x1974285856f07fe 0x315c22484990a6a 0xe9405388570b42 0x10c16c82630a4e)) (q (w 0xcc01c85370052 0x25643964039801e 0x1164bc80910b9e 0x88c0f4883b0f4d) (w 0x1504295852f0062 0x312c02285670afa 0xbb4014826318ae 0x10c3df80390dd2))))) (q (q (q (q (w 0x72a022c00f0066 0xc1442b87cb0796 0xa41318043008a 0x11601c86e90066) (w 0x14ac2a082f70421 0xcc464889303e6 0xa601c86e90052 0x121401480450e81)) (q (w 0x3c44e80a68053 0x2dc434180e88073 0x1ee41bc8377017e 0x1a1c4a58907055e) (w 0x1ba401c872d0052 0x36c3eb4039890a 0x241c00f81fb0f5a 0x175452a87b9075e))) (q (q (w 0xe9444e82b70e5a 0x3c05380330d0e 0x11602e801f890a 0x15cc1f884b10385) (w 0x146c4af865d00f2 0x62400180d506de 0x11411587710f72 0xe405380330d0e)) (q (w 0x11600f8785090a 0x29c02289090e59 0x20c3b1405d801e 0x7940d08519005e) (w 0x263c10b832b03c2 0x9942d184f70d0e 0x15d41d7406b8c12 0x16dc28b85070da6)))) (q (q (q (w 0x91c2c885950d62 0x38c32e824b0656 0x11cc03580150002 0x1c1421684970c26) (w 0xcc02e80031772 0xe413280a70b46 0x19ac00780450e5a 0x1e140148ab30d0e)) (q (w 0x1ed2000c485003e 0x4115831d0516 0xe401986870cd6 0x114396801f0f0a) (w 0x1a643054001814e 0x77c2b784e71122 0x49c007401f84ca 0xc4408c834c8053))) (q (q (w 0x3bc4be4033862a 0x16d43b540398202 0x146c2fa815e808b 0x1ae2c881b480bb) (w 0x33401d82d7100d 0x84c2878519183e 0x33c448820903fe 0xee27381b70d2e)) (q (w 0x15d407f86cd075d 0x143c60f8021019a 0x236423683d50076 0x6dc34b878f087e) (w 0x66c00c89268077 0x9a408585450aa6 0x16da00cc43f0976 0x1a4c3c5801900d6))))))) (q (q (q (q (q (q (w 0x11f403a803b0f3a 0x1d43c9847708fe 0x274208401988fe 0xc1c0a2834713ae) (w 0x238c19582b30612 0x3a01dc1b101be 0x6600085490032 0xee0d883af0076)) (q (w 0x224a035c6930cd5 0xcac06c89e108aa 0xc242a481b70d2e 0xfc41cd815080e3) (w 0x1743a440738b56 0xc00084b900e2 0x1760db85490076 0x140c42280730ca9))) (q (q (w 0x1c600084b90a36 0x12a40ae86010c89 0x174421181e306be 0x224c41c87b301c2) (w 0xc244f087c10082 0x307c03887470b62 0x152402e86930f3a 0x17601d8003001e)) (q (w 0x1e72038c4b90831 0xc00080710f2a 0x17417386930076 0x249a02ec05d08a6) (w 0x13e25284b9009e 0x1c6220832d001d 0x1cfc02b8165013d 0x3c2c88057898e)))) (q (q (q (w 0x3a039c4410b6e 0x154c24e888500ae 0x5bc2208ab300e6 0x15e000804f00ba) (w 0x2acc2c883491109 0x1744173875e80e7 0xca407080710cee 0x8c441980730656)) (q (w 0x13dc02b81df1566 0x40278c1f00ba 0x1cda01dc03b0006 0x7844b686191042) (w 0x6d4194878f07c2 0x33c044860f131e 0xa027c76b183e 0x1d2400780df02a2))) (q (q (w 0xec0008375068e 0x15e2a4836f0032 0x40a8806f0821 0xb7c4f5836f18be) (w 0xec3a48057075e 0x3c00c88dd0a92 0x13e225804e80df 0xc06a80e10972)) (q (w 0x8ac03789bf0f82 0x27ac62f803b0002 0x1742a483af05be 0x1bc400c88dd00ae) (w 0x13a02bc03b0a92 0x1f041b980d501c2 0xc25c81ad18be 0x1a5c00080570362))))) (q (q (q (q (w 0xec2a486f10456 0x16ac207404f80ba 0xec2a4804f0e92 0xc25c81a706de) (w 0x13e00080570362 0x15042ab811f0c85 0xa6414e81f3041a 0x5ec085828300da)) (q (w 0x58c3b580d306da 0x33c457801304ce 0x215c091878f0d2e 0x4439b406d8972) (w 0x4dc3078a55001e 0x1a5c62f805d0002 0x3a008c1df0076 0x15f41ed856712d2))) (q (q (w 0x15041f1843b0ed6 0x2cac3c7845b091a 0x48c1e68bb5116a 0x1d24008803900da) (w 0x17434b86f1052e 0x6b40d3836f0076 0x6c400184b9074e 0x13c624800100ae)) (q (w 0x21d2008c019019e 0x3c00084b90aca 0x6c4001804f0022 0x2114009401180ae) (w 0xe628d80390b56 0x4e42c788770f1d 0xc243e08359036a 0x11a432780390e92)))) (q (q (q (w 0x69c0d684b90d2e 0xeac001854905be 0x447187a70752 0x640678c5f0076) (w 0x5c01c87488033 0x99401b803b0082 0xc25c89e5034e 0x400c8011146e)) (q (w 0x2ea410089ee802f 0xbb44f28017056e 0x4602e80190022 0xa00bc4ad0001) (w 0x117c1f0401987e2 0x3aa01cc02f1042 0x123c15a403b83ba 0x11f408a833c8083))) (q (q (w 0x15e0008750809f 0x1d202ec0ad0871 0x16b4313406d88fe 0x1c623f88da80df) (w 0x1602039c4431105 0xe41f940758022 0x20e5ad8a5c8073 0x43a027c5ad009d)) (q (w 0xe3c00740898d72 0x2461c4800e811b 0x3a04ec4f1001d 0xe44007409f873e) (w 0x2b61c9800e814f 0x3a05ac39d001d 0x173400740b98736 0x3362e4800e817f)))))) (q (q (q (q (q (w 0xa007c5c7001d 0x59400140d382c6 0x36e0b0800281b3 0xa070c1670005) (w 0x71c00140e38392 0x3a60e6800281cf 0xa075c1010005 0x1dc001407980f2)) (q (w 0x3b60de800280ef 0xa077c1cf0005 0x5f400140ff837e 0xe0bf80028203) (w 0x2152087c16f02d9 0x3fc04b411381de 0xa2205bc4dd016e 0x18c4026848303fe))) (q (q (w 0x54a026cb131612 0x2ea07fc00f0b52 0x2ee031843700ee 0x159c05f411981de) (w 0x49e3c98056823f 0x35409cc47b1245 0x3841b5413f8ea6 0x39422e41458516)) (q (w 0x12b44114151804e 0x56e072882282ab 0x142207fc0f301fd 0x5762a085550456) (w 0x16dc55985530509 0x19ec25285150eb6 0x113445b415f8eae 0x1d6a0b0c51505ee)))) (q (q (q (w 0x15c0af8161124e 0xcac2c883050eae 0x824100820703ee 0x25940afc32f03e6) (w 0x127c0ad4161891e 0x19ec24781610eb6 0x56e02b815f01aa 0x123c01380e508ad)) (q (w 0x5861048abe82bf 0x15c3a983df0049 0x11dc036847d04c6 0x49c3ab40258d56) (w 0x1aaa093c54102c2 0x1d63a6815b00ea 0x127c39d80e10945 0x11043d980f3095a))) (q (q (w 0x19ec03a82f70eb6 0x49c2a081610eae 0x1efc336412780ae 0x1ee408587270fe6) (w 0x4020a0c0430282 0x51433680d30226 0x35406f80e510ae 0x44e02185e50282)) (q (w 0x10c455985dd0259 0x18b43a983bd07ba 0x81c5df819b0a1a 0x16c444987c103e6) (w 0x18ec02184f70cf6 0x1d4089873b0612 0x17a43a68055019e 0x994093802500ae))))) (q (q (q (q (w 0x1d6a012c15b0d56 0x17a403a8025056e 0x2e12012c12700ae 0x24544f684ff0562) (w 0x250431d8595061a 0x1aac33d832900aa 0x943ab820902b6 0x1d433d802080eb)) (q (w 0x8601287570412 0x23fa001c0770005 0xb0c1a8402598d2 0x14e413b812515fe) (w 0x1d6129849100ca 0x33e09281490af1 0xf4449e8b4d0ead 0x3f43888a95005a))) (q (q (w 0x49614889668227 0x9f4092803f0935 0x20bc0e8809f0292 0x3ec596802d0696) (w 0xb61f38a9504a6 0xb601681130e99 0x94c01680cf069d 0xb607d8a95165a)) (q (w 0x54a01fc0e30775 0x29c04b40cf811a 0x1860308113815a 0x138a092c4810261) (w 0x11e41eb83bf031e 0x49e2c785af0b4a 0x1d5a096c4c5001d 0x1b92098c7330416)))) (q (q (q (w 0x20ac3f540218042 0x51601581828283 0x7ba0a4c4450fd5 0xcda0adc0f701ca) (w 0x17c20b0c319043a 0x5140a841498292 0x1d240fc873682c7 0xd9a0b2c309060e)) (q (w 0x594194416781a6 0x8bc39080110eb6 0x1aec3c2851d03e6 0x1e120b2c6f10ed6) (w 0x1dac3ce81650076 0x8641b2403b8de2 0x5a602a89aa82cb 0xf9c1f083e50259))) (q (q (w 0x261c2618144825b 0x69c0728b8117b2 0x167c47183ab01d6 0x51600883a500ae) (w 0x3ac5c081950e39 0x1c3c2d885b9094a 0x19bc38a80570e42 0x1c3c0a289e106e6)) (q (w 0x5161d280110e42 0x3cc251877101c1 0x19bc02b859f095a 0x4418e870d0e42) (w 0x1992070c145074a 0x61a0a2c3250646 0x2d74386416b8cde 0x3840a2870f02d6)))))))) (q (q (q (q (q (q (q (w 0x170c070c0110e42 0xe9402b80e10966 0x1d245e3873681c3 0x230c15f874682db) (w 0xef45c0831502da 0xc6c00987eb130e 0xc5c1d280570632 0x1cca0b6c5c301c2)) (q (w 0x74349816f830e 0x4c3f58b81062a 0xe9402b83190636 0x6c40c1417381c2) (w 0x17bc1264175834e 0x182c10a8b990c0e 0x23e456584e709d2 0xef400a8011075a))) (q (q (w 0x169c33b802b02ea 0x1d1c4c383c90e4a 0xc5c18a87eb1702 0x38418c831b0026) (w 0x1d0a00ac3a500ae 0xfdc08a83d5024a 0x1c9400a80550286 0xc5418b81730e7a)) (q (w 0xef42cf8bd908ee 0xf24015816d02ea 0xc6c0098b81130e 0xe9402b87eb026e) (w 0x1e3a00ac0e10632 0x1cdc1b888ff0902 0xc142e180150e92 0x167c5ec8315062e)))) (q (q (q (w 0xe9402b831b0026 0x1e7200ac0e10632 0x5c00a402b82de 0x5e6308748802b) (w 0x20b2070c4c502a5 0xc6c4dd41258992 0x5be03b809682db 0x1e020b9c0db06cd)) (q (w 0x1ffc3ce417581ee 0x2e40b241798f02 0x2d605a81728173 0x1bba0b2c1ed0001) (w 0x5960b286b7146e 0x8cc00980e500e5 0x5d41818315066e 0x202039c00102ca))) (q (q (w 0x1d1a0b2c0010636 0x59432a82c10056 0x16cc34981750606 0x1dc4039800102f2) (w 0x5e434980730e66 0xeac1b7814880e7 0x452c86b70362 0x4f20b2c073044e)) (q (w 0x9dc023834f0216 0x1adc12981b100b6 0x28f406a80fd0fd6 0x5943a3802b062a) (w 0x40bc85b30d26 0x1ada015c073044e 0x5d407a8337002a 0xae03982270056))))) (q (q (q (q (w 0x195202dc8c30e8d 0x5d418c831b166e 0x1cc09886ee80e7 0x1ce01583a5062a) (w 0x7441b282c70695 0x4f604f834a81eb 0x1ce03981750665 0xc20b2c1d10699)) (q (w 0x2ac247845d0146 0x1bbc1708131147a 0xac1d280fd054a 0x23740154031895a) (w 0x1cc01886b70362 0x764548402b8002 0x1d5c048805a8063 0x2254066405b8056))) (q (q (w 0xa841d983b5010e 0x16e015875700b6 0xecc1da82f50f6d 0x1d5c05387b680e7) (w 0xb3408940878056 0x1cc04380a38776 0xae015875700b6 0xca02dc0e9012d)) (q (w 0x169c4b64033811a 0x29e04e80cc810f 0x1c72015c02b02f1 0x54a055c02b0656) (w 0x3cc26e40e98122 0x2c14981328263 0xddc1bc8c248017 0x4ce0088189075e)))) (q (q (q (w 0x5d63ab80f90b15 0x28e03980f90145 0x44c03b86810305 0x58a0bcc02b0e3a) (w 0x58e072848f004e 0x1d1c3c080e502f1 0x5e63ab80f902ea 0x137c05b848d00b9)) (q (w 0x3540808183033e 0xedc1f482f50656 0xc243c080e502f2 0x1d5c07c81750e8e) (w 0x405bc02b0e3a 0x39424781308003 0x1adc024800102eb 0xac38e80b70022))) (q (q (w 0x2de60b88a48003 0x1e72071c0e302e9 0x1d5c035c54900d6 0x38e000878101c6) (w 0x3e40bac0910769 0x1c7449c86ee82f3 0x36c416417b8056 0x3540488101076e)) (q (w 0x4461832b0e8e 0xac38e80110eae 0x39407c85490f3a 0xac38e80110eae) (w 0x15742a580c681b7 0x36c0bd40c78f66 0x1adc18380010f02 0x1ccc071802b0e3a)))))) (q (q (q (q (q (w 0x1c7464286ee81b7 0x42a4879d0056 0x1e07c80068003 0x29fc049809f016d) (w 0x1adc0248027091e 0x1d5c3c0801101ca 0xac38e8001000e 0x1a4c24f400181b6)) (q (w 0x1e74015871d0002 0x1dc2003c6ef0a92 0x15243ce80010d26 0xee40e98112816f) (w 0x1adc3c0880b091e 0xac38e80d501be 0x1ee43ab80070002 0x2dc3ab800705f2))) (q (q (w 0x1d5205bc02b0e3a 0x1e7434980db8aaa 0xac38e80010a92 0x2b1205bc733016e) (w 0xc142cf831d041e 0x15243ce802b0e3a 0xd34085812a81c7 0x2ee4382836f1082)) (q (w 0xcec13280010d26 0x1d9c00886b7005e 0xac2a4879d0e3a 0x1adc3c0848f01c6) (w 0x1c015871d0022 0xe1c203402f816e 0x4015871d05f2 0xbc3ab89130d6e)))) (q (q (q (w 0x2aa071c0b7000e 0x15243ce855515a2 0x244c35b80df01c6 0xac38e802f0eae) (w 0x605b80070002 0xbe10d82290ca9 0x2432a80fb0125 0x2c2c249802f00ea)) (q (w 0x4435b80650f02 0x2dc003802b0e3a 0x1d5a000c06b0002 0x1c05b80010556) (w 0x1e220815e8003 0x60a004c2790001 0xae05a80b902de 0xbe08880d30cc9))) (q (q (w 0x123c0a883bd057d 0x1bc2032c00100ae 0x1eb43ad406b8f5a 0x1d600080650186) (w 0x123c0ad805f0e41 0x1ac032807500ae 0x1d6000801b00ca 0x3e2b380f3001d)) (q (w 0x1ae032807500d5 0xce41de81f31595 0x39403ac0f70c2e 0x4004871100ae) (w 0x22444fb80888157 0x2ac3ad40898b4a 0x1d435240ab8f5a 0x3ac017407584f2))))) (q (q (q (q (w 0x3bc001802f8306 0x2e405a809700ee 0x15343d980b78e1e 0x20400a827901ca) (w 0x15c0728075002a 0x1d6000806b0156 0x30610480110181 0xce424681f30089)) (q (w 0x39439080f703de 0x1d4060824900ae 0x1ac055805700be 0x116000801b0002) (w 0xcca02fc01b0001 0x1b7c37480f7002a 0x1b9403586a10022 0x19ec24f4045808a))) (q (q (w 0x15243ad406b8e22 0x144a035c06b00eb 0x1ac3d9873b062e 0x4022854d00ae) (w 0x13e411f406b80ea 0x26f44f280371772 0x2ae58982eb057e 0x30603580450002)) (q (w 0x122a061c4a704a1 0x121c55c83af0572 0x38e17687210dce 0x2a242a0800f0af9) (w 0x114176803701c6 0x403580c100ae 0x922007c05703da 0x1aa201bc0ab146e)))) (q (q (q (w 0xdc00040ab803a 0x3e022806b001e 0x129402680410dbd 0xafc2de83bd0782) (w 0x15c333854d06fe 0xde000800f008a 0x3c01b85490de1 0x4404086de806f)) (q (w 0xdc35080150dd2 0x1b9201bc00f0dca 0x10601b800f0162 0x3c0208a690de1) (w 0x59c336400f806e 0xde088822910ae 0x3bc33680eb0305 0xd9c04b80d300ee))) (q (q (w 0xdf40e8831d016a 0x15c2020c11101ca 0xdc05f818507ca 0x188c1b785e1047a) (w 0xd408583f91306 0x13140d7809507aa 0x1cec02087270cf6 0x28201ac47f07ce)) (q (w 0x50c0ed85e10866 0x17840c281ba808b 0x114023805104ee 0x4541b7823d006e) (w 0xd43a988ff010e 0xf4183867b08fe 0xd639d80410e4e 0x16f460f81ff0849))))))) (q (q (q (q (q (q (w 0x1a1401a8a4b057e 0x1cec0208727060e 0x1c4433d854d0f66 0x400780650d56) (w 0x95c09e403580ae 0xf60498a7f006f 0x1c4433d853b0001 0x12b453f4035806a)) (q (w 0x10624780fd066a 0x169c189810d1911 0x19b4393801f088a 0x1cec1608a470a9e) (w 0x89c193867b0f66 0x402086ab0a9a 0x3c01a822700ae 0x2c44388401f80ea))) (q (q (w 0x15c152800e806b 0x1c9c00f80350083 0x133c0a940358002 0x65c5a28a7f02b2) (w 0x24c047809f114a 0x15c2478035005a 0x59c444402d801e 0x1d4c012833706de)) (q (w 0x3dc0338123062e 0x1aac0078b090e22 0x15c0728727005a 0x1524000801f0eb6) (w 0x21c29e824c806b 0x184c3a98025024e 0x7c4252810703fa 0x16f41de85911196)))) (q (q (q (w 0xdfc15f88ad0186 0x994000875b0ab6 0x1c9c355801f001e 0x158c01a8057005a) (w 0x19a012c057003e 0x2c24388831501ea 0x1d6c0008025003e 0x7e00f80570ac6)) (q (w 0x9605a80b9012d 0x5cc01281bb0231 0xd62298128805b 0x11602e80f309bd) (w 0x2023c0ef0305 0x13602b848f071a 0x194026866f0ee1 0xb40b1404d803e))) (q (q (w 0x29fc0c4836f002e 0x3c024802701ca 0x1a5c19d8057091e 0x1a5c390828d003e) (w 0xd400f8001009a 0x117200bc33b0002 0xef42c884a50d2a 0x415f88ad128a)) (q (w 0xf2016c057091e 0xd6247802701ca 0x594049812111e1 0x22c3a48395063a) (w 0x1b9c581836f0c66 0xb439b80350d2e 0x141402b848f0002 0x7c0078041002e))))) (q (q (q (q (w 0xbc416f85ba802f 0x4cc0c4841f0b5e 0xafc45689450ee2 0x1aec32f80010a9a) (w 0x2aa016c01f002e 0x1a9411387710aee 0x197c000800f005a 0x19ac00f80170d76)) (q (w 0x5c32f86bb003e 0x9403b8046805b 0x39435485f3063a 0xd41aa80aa806b) (w 0x1201ac65f0a76 0x14e4031814d0166 0x2d542628481025e 0x1fac129882f1006))) (q (q (w 0x89c18a8a3d006e 0x1a9c22980350d4a 0x15c00b86bb005a 0x27a2002c001001e) (w 0x1435280358282 0x3c00b802d0d4e 0x5ac05b400580ae 0x5400880e50102)) (q (w 0x6c44f58770802f 0x5a016c06d002e 0x5e01683e706fe 0x220457181570f45) (w 0x1644513866a805b 0x156c2d3833b0b6e 0x15c00f8001002e 0x20402b4017800a)))) (q (q (q (w 0x4400b8721002a 0x2ada01bc01f000a 0x7cc1168501115e 0x3dc2a88161066e) (w 0x54007800101ca 0x1400880170e42 0x281401b8057003e 0x5e00f8005006e)) (q (w 0xd9c03b80ef005d 0x1ecc38781d1004a 0x2042a680e50e1a 0x54008800100ae) (w 0xbe00f8017000a 0xb6017802d0001 0x8542bd819d0ad9 0x182432b83ef07d6))) (q (q (w 0x105c011837f03b6 0x2f4438a84151176 0x19bc2a68bb9057e 0xebc47182b31626) (w 0x6c400881370236 0x6343f3402384ca 0x41c23181490322 0xef424b836f13d6)) (q (w 0xafc06183ab094a 0x16bc16f82f1128a 0xebc2c3858f0b62 0xdfa017c1b1115a) (w 0x2374011802f08fe 0x15c007802d0362 0x8e00f80050002 0x8c39080350e6d)))))) (q (q (q (q (q (w 0x3c0028011002e 0x15c3ff8057003e 0x52a007c0a3000b 0x1edc1db40178122) (w 0x25409a84dc803f 0x11ec0bb4023898a 0x8a016c1150272 0x47a011c481095a)) (q (w 0xb4c1f4857d0992 0x199c29d86de805f 0xde029870e806b 0xdc01ec09100e5) (w 0x93a020c54d0f66 0x136247804781e6 0x3c00280410001 0xd60078001006a))) (q (q (w 0xd408181e70155 0x92201ac0050002 0xd6002803503ce 0x4c2028c7b30d51) (w 0x6c01a4053894a 0x2c2436f401b8002 0x5d400e86e2806b 0x400d86a103ae)) (q (w 0x1343c2801b800a 0x6c124800503ae 0x7607c83b68037 0x1eaa026ca6f1159) (w 0x13143a1847d022a 0x764127405d8982 0x154016894480c7 0x120424687430e7a)))) (q (q (q (w 0x1ecc02e807b00c6 0xdbc000854d001e 0x13400281130122 0x140008091032a) (w 0x7ba02ec01b0012 0x135412083a101aa 0x11f402781a7099e 0x13141f48743076e)) (q (w 0x18e08184c10992 0x2e2c169809d003d 0x18c05f85670afa 0x153402089f70f66) (w 0x1c34081804c8083 0x17400784850082 0x400d80050012 0x3e1be801e8013))) (q (q (w 0xbc00e87b3006e 0x1534004808d0066 0x1b8a004c001000a 0x1534048801f8f66) (w 0x7a01bc001000a 0xdc2a6802f070e 0x2600480050002 0x163c456402f80be)) (q (w 0x45423e85a708ca 0xde26084c50dd6 0x156c3d980e90dc5 0xde0008005006e) (w 0xdc37080330069 0x140008009005e 0x298c39740098036 0xe1c5bd81a70e92))))) (q (q (q (q (w 0x1bc1b7801d0772 0x1e3c23e81150f56 0x130426484c507d2 0xbe39b85a70de2) (w 0xd0c08580950f09 0x1d2418788ff0f1e 0x54c2d3836f0122 0x1439b802f006b)) (q (w 0x101a017c01b0012 0x13241f4801d001e 0xcc390808d0036 0x33c0048005005e) (w 0x222007c005005e 0x80c0b484fd0b26 0x11f410282e30aa2 0x426084c50f1e))) (q (q (w 0x3c00d80090de2 0x33c01a87368003 0x1400d80090002 0x260e283b48003) (w 0x554064810f0945 0x2007c4ad0882 0x52c00281130062 0x6e17c801c8003)) (q (w 0xe00181090305 0x760a981250039 0xeec1668a690001 0x6002811303b2) (w 0x1400080090199 0xac07380248003 0x1c32002c02714fe 0x118a004c6a70022)))) (q (q (q (w 0x16a012c5e10106 0x133416983b701da 0x24400680a70ace 0x9e17c803e801b) (w 0x44c05480af0349 0xbe42e083bb0122 0x1f042f9402b844e 0x1e4009402f81aa)) (q (w 0xc6080818301a6 0x29e2019c4f70001 0x201ac00101ee 0xf3432840378f26) (w 0xd407b81d50c2e 0x214387403f81e2 0xfc2c583b50e32 0x3940a380f905a2))) (q (q (w 0x7201fc001026e 0x1b7c387801d8122 0xd400686e28083 0x3601f88c30082) (w 0x1c64260843b12e1 0x51407081530b42 0x5743d9870f0122 0x10ac08e83e31142)) (q (w 0x4021870d0dbe 0x26a41bd804e806b 0x1bac30a81df0632 0x18ac20b8013029e) (w 0x15042a28a07028e 0x16e42db84a5094e 0x1b8437185a70b62 0x8d4015810301e2))))))))) (q (q (q (q (q (q (w 0xae00081370086 0x7a01fc6690001 0xac2aa803f002e 0x28a006c00d006a) (w 0x7e0bc870f1186 0x92011c1370045 0x6e40a180dd0352 0x15408a813916f6)) (q (w 0x940118718804b 0xdc3898055145e 0x1c34215811d003e 0x228a00fc3a50cde) (w 0x8e0008043062e 0x3c427582210f8d 0x9600081d5046a 0xae2d882210025))) (q (q (w 0x3e40c184090089 0xd600080e501ee 0x2b5c022c4ad1701 0x13ac015800109d6) (w 0x40ea823501e2 0x1bb406b82d48057 0x7d45dc86770e7a 0xb8c461820315c6)) (q (w 0x2a1c56b8524809b 0x68a027c1050882 0x30e402788d51566 0xac06a89d713fe) (w 0x102403685a7009a 0x1c2026c001002e 0x114406a83fb00fa 0x14b42528025077a)))) (q (q (q (w 0x29bc46187b31072 0x13439484d10e4a 0xd4204806d002e 0x341328043003e) (w 0x13d4286400d8002 0x543f1401f879a 0x9600080430e22 0x411a80f70671)) (q (w 0xfc4618510806b 0xd601a83b1006a 0x22842208a2b0149 0x136000804307c6) (w 0x13e37280150101 0x11d43a9812d035d 0x16dc2dc8541005a 0x1d3439d80550b62))) (q (q (w 0xb6000851d0e4e 0x134027855f146e 0x162026c001046a 0x1b9437086670362) (w 0x4fc19a403f807e 0x15401683170046 0x439384090e9a 0x7cc20289c48047)) (q (w 0x4204874d0046 0x8c17087ee8047 0x9401a804d007e 0x1144be400d801a) (w 0x4078830309d6 0x11040b685a08047 0x10c0118105004b 0x2011c0010e42))))) (q (q (q (q (w 0x7c0b6402d8276 0x7e0008043005a 0x8c00f82390049 0x3400087210086) (w 0xa0403083b8801b 0x41f1822b05f2 0x1c3c0298838803f 0xb42cf8899028a)) (q (w 0x8e000848f03ae 0x1c3c3b880e50009 0x1c44094848f030e 0x19bc352870d0046) (w 0xc5c3f14005801a 0x183418c87e28047 0x9600080430056 0x15543d980170d51))) (q (q (w 0x123c08b4017804a 0x4002800d002e 0x8c06286a8802f 0x8e00086ab0086) (w 0x1a9a012c4bf0d41 0x3400b81ed0046 0x7b435d4005800a 0x1600680050e42)) (q (w 0x36000809b0071 0x4ea00bc0290009 0x438886a5002a 0x4021807e802b) (w 0x1c3c13080068047 0x26436f866f0046 0x5c3888721002a 0x22840004007800a)))) (q (q (q (w 0x5e44c8000802b 0x2011c51d0001 0x10c000402b8a6e 0xd63218000805b) (w 0x201cc69d0001 0xb2c000403f87c6 0x1162f280008087 0x2026c22b0001)) (q (w 0xcc01d40018096 0x1c01683568067 0x8045464005800a 0xd627a8034800f) (w 0x128c05680d1021d 0x12b4079885702a6 0xfc00a84410fc6 0x127c350403b805a))) (q (q (w 0xec3dc80df0cbe 0x364251404b8146 0x95422080f30026 0xb401f801500d2) (w 0x82027c0e50046 0x44401840538022 0x3144f286a9034e 0x14c355802f0d42)) (q (w 0x1402580e5009e 0x3cc5fd8012805f 0x95422087e3095a 0xb401f801500d2) (w 0x197c3b840158046 0xbc00a80210022 0x32a00ac0050096 0x8e0bc89070402)))))) (q (q (q (q (q (w 0x155464286670ea9 0x5400280350046 0x4449c86a08047 0x5401180350042) (w 0x127c3704015800a 0x1c9c33980a30076 0x1b82011c3270012 0x8c01a802f990a)) (q (w 0x28a00ac005002a 0x243708727093e 0xc9c02689070ce6 0x8e00a81f3000a) (w 0xcbc63f80df0039 0x1a9c393802f03e6 0x8c00a80bd0012 0x262d98005064e))) (q (q (w 0x28c4df803d0e91 0x2435d80110eb6 0x1bc41ad8034802b 0xdc3b58015000e) (w 0x1aec39b8005060e 0xa4003c5490012 0x600080068013 0x1400880090042)) (q (w 0x1143f487e28013 0x142008c007005a 0xb4008854100fe 0x4600486bb000e) (w 0x360068c850d41 0x3435580010049 0x2435d865f0022 0x62a48005000e)))) (q (q (q (w 0x1efc02180170025 0x24e437840058882 0x2612c8038800f 0x140cc800f0091) (w 0xb4247804701e6 0x27400440018002 0x261328032800b 0xbe400d80bb0225)) (q (w 0x3e0638740801b 0x2400e800d0002 0x15c002801907ce 0x70400140098002) (w 0x2b408980770016 0x1400c8001076a 0x230c0204003803a 0x74007400b8e42))) (q (q (w 0xe00080030f0a 0xeca006c555104d 0xd141b7810b04e6 0xf84015823d0682) (w 0x1cdc19580d502e2 0x9c0058c65001a 0x408e801d0006 0x1400c800904ca)) (q (w 0x1c5a001c00100ae 0x321437440098002 0x2c00387368017 0x2400180010146) (w 0xc00080568007 0x1a1c24f86e88007 0x7c58e87b8800f 0x402b80050f6e))))) (q (q (w 0x16000868701b6 0x1600280010e59 0x14005c0010f09 0x1a002c0090006) (w 0x24002800b0002 0x403d40038006 0x15c01485490006 0xff0002)) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h33 h42 h48 h52 h56 h58 h60 h63 h64 h92 h94 h109 h120 h122 h123 h125 h128 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u102 := (R u109 (R u101 Z1891 101) 109)
  have u103 := (R u109 (R u101 Z1895 101) 109)
  have u97 := (R u109 (R u101 Z1898 101) 109)
  have u117 := (R u109 (R u101 Z1901 101) 109)
  have u45 := (R u109 Z2276 109)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2442044 := ⟨⟨⟨⟨⟨(R u1 Z6 1),Z875,Z1848,Z3449⟩,⟨(R u7 Z305 7),(R Z1022 u92 92),Z2250,Z3916⟩,⟨Z484,(R Z1231 u120 120),(R (R (R Z2567 u52 52) u58 58) u178 178),(R Z4008 u42 42)⟩,⟨(R Z703 u94 94),(R Z1579 u63 63),(R (R (R u56 Z2883 56) u64 64) u184 184),(R Z4134 u42 42)⟩⟩,⟨⟨(R u1 Z44 1),Z895,(R u37 Z1911 37),Z3613⟩,⟨(R u7 Z342 7),Z1103,(R u109 (R u101 Z2320 101) 109),Z3940⟩,⟨Z522,(R u121 Z1277 121),Z2636,Z4032⟩,⟨(R u71 Z748 71),Z1598,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z4160⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z922,(R u121 (R u109 Z2096 109) 121),Z3745⟩,⟨(R u1 Z395 1),(R u71 Z1161 71),Z2382,Z3961⟩,⟨(R (R Z570 u28 28) u140 140),(R (R Z1363 u28 28) u155 155),Z2753,(R Z4056 u42 42)⟩,⟨Z790,Z1728,(R (R (R (R Z3206 u94 94) u122 122) u125 125) u128 128),Z790⟩⟩,⟨⟨Z184,Z966,Z2185,Z3896⟩,⟨Z454,Z1193,(R Z2486 u128 128),Z3982⟩,⟨Z628,Z1485,(R (R (R Z2800 u102 102) u117 117) u120 120),(R Z4105 u42 42)⟩,⟨(R u1 Z814 1),(R (R Z1813 u97 97) u103 103),Z3328,(R u1 Z814 1)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z879,Z1865,Z3491⟩,⟨(R u7 (R Z317 u5 5) 7),Z1051,Z2256,(R Z3922 u42 42)⟩,⟨Z490,(R u57 Z1242 57),(R Z2589 u122 122),Z4015⟩,⟨(R u7 Z710 7),Z1583,(R u57 Z2920 57),(R Z4140 u48 48)⟩⟩,⟨⟨(R u65 Z65 65),Z902,(R u37 (R u7 Z1971 7) 37),Z3644⟩,⟨(R u71 Z362 71),Z1125,(R (R (R Z2351 u42 42) u45 45) u48 48),Z3944⟩,⟨Z529,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z2644 u123 123),Z4038⟩,⟨Z759,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R u57 Z3013 57),Z759⟩⟩,⟨⟨Z155,Z935,(R u121 (R u109 Z2109 109) 121),Z3753⟩,⟨(R u65 Z418 65),(R u71 Z1169 71),(R u109 Z2412 109),Z3965⟩,⟨Z574,(R Z1388 u92 92),Z2758,Z4063⟩,⟨Z796,Z1753,(R (R (R Z3259 u123 123) u125 125) u128 128),Z796⟩⟩,⟨⟨Z189,Z982,(R Z2195 u171 171),Z3900⟩,⟨Z469,(R u56 Z1198 56),(R u57 Z2497 57),(R Z3990 u42 42)⟩,⟨Z637,(R (R Z1497 u94 94) u125 125),(R u56 Z2807 56),Z4109⟩,⟨(R u65 Z843 65),Z1819,Z3372,(R u65 Z843 65)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z883,Z1869,Z3500⟩,⟨(R u71 Z327 71),(R (R Z1073 u69 69) u117 117),Z2264,(R Z3926 u48 48)⟩,⟨Z499,(R u57 Z1250 57),Z2594,Z4019⟩,⟨(R u7 Z725 7),Z1588,(R u57 Z2925 57),(R Z4146 u63 63)⟩⟩,⟨⟨(R u65 Z71 65),Z906,(R u56 Z2023 56),Z3665⟩,⟨(R u71 Z366 71),(R u7 Z1135 7),(R u109 Z2359 109),(R Z3951 u42 42)⟩,⟨Z540,(R (R (R Z1336 u92 92) u94 94) u122 122),Z2683,(R Z4043 u48 48)⟩,⟨Z770,(R (R Z1653 u92 92) u94 94),(R u57 Z3112 57),Z770⟩⟩,⟨⟨Z159,Z944,Z2158,Z3773⟩,⟨(R u65 Z430 65),(R u71 Z1175 71),(R u109 Z2420 109),Z3972⟩,⟨Z594,(R (R Z1392 u92 92) u123 123),(R u56 Z2766 56),(R Z4070 u42 42)⟩,⟨Z800,(R (R Z1761 u97 97) u102 102),Z3317,Z800⟩⟩,⟨⟨(R Z269 u5 5),(R (R (R Z996 u28 28) u52 52) u148 148),(R Z2220 u123 123),Z3904⟩,⟨Z476,(R u56 Z1202 56),(R u121 Z2516 121),Z3997⟩,⟨Z653,Z1554,(R (R (R Z2855 u103 103) u117 117) u120 120),Z4116⟩,⟨Z859,Z1836,Z3386,Z859⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z889,(R u37 Z1906 37),Z3519⟩,⟨Z334,(R (R Z1097 u30 30) u150 150),(R u109 (R u101 Z2307 101) 109),Z3936⟩,⟨Z514,(R u121 Z1270 121),(R (R Z2618 u52 52) u179 179),Z4026⟩,⟨(R u71 Z740 71),Z1592,(R (R (R u57 Z2929 57) u58 58) u185 185),(R (R Z4152 u48 48) u63 63)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z910,(R (R (R Z2060 u102 102) u103 103) u120 120),Z3689⟩,⟨(R u71 Z370 71),(R u7 Z1146 7),Z2367,Z3955⟩,⟨Z547,(R (R (R Z1340 u92 92) u94 94) u122 122),(R u37 Z2703 37),(R Z4049 u63 63)⟩,⟨(R Z782 u48 48),(R (R Z1657 u92 92) u128 128),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190),(R Z782 u48 48)⟩⟩,⟨⟨Z178,Z950,(R Z2167 u122 122),Z3854⟩,⟨Z443,(R u56 Z1186 56),(R Z2482 u128 128),Z3978⟩,⟨(R Z598 u92 92),(R (R Z1469 u30 30) u157 157),Z2770,Z4074⟩,⟨Z804,(R Z1787 u33 33),Z3323,Z804⟩⟩,⟨⟨Z290,(R Z1018 u92 92),(R u60 Z2231 60),Z3908⟩,⟨Z480,Z1219,Z2560,Z4001⟩,⟨(R Z699 u94 94),Z1559,(R u56 Z2875 56),Z4128⟩,⟨Z868,(R (R Z1843 u52 52) u164 164),Z3425,Z868⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z876,Z1856,Z3469⟩,⟨(R u7 Z306 7),Z1023,Z2251,Z3917⟩,⟨Z485,(R Z1232 u120 120),Z2573,Z4009⟩,⟨(R Z704 u94 94),Z1580,(R (R (R u56 (R Z2884 u52 52) 56) u64 64) u184 184),(R Z4135 u42 42)⟩⟩,⟨⟨(R u1 Z45 1),Z897,(R u37 Z1913 37),Z3632⟩,⟨(R u7 Z343 7),Z1118,(R (R u109 Z2325 109) u125 125),Z3941⟩,⟨Z523,(R u121 Z1279 121),Z2639,(R Z4033 u63 63)⟩,⟨(R u71 Z749 71),Z1603,(R u60 (R u57 Z3001 57) 60),(R Z4161 u63 63)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z924,(R u121 Z2100 121),Z3746⟩,⟨(R u1 Z396 1),(R u71 Z1163 71),(R (R (R Z2406 u45 45) u48 48) u63 63),Z3962⟩,⟨(R (R Z571 u28 28) u140 140),(R (R Z1364 u28 28) u155 155),(R u56 Z2754 56),Z4057⟩,⟨Z791,(R (R Z1734 u33 33) u42 42),(R (R (R (R Z3207 u94 94) u122 122) u125 125) u128 128),Z791⟩⟩,⟨⟨Z186,Z969,(R Z2191 u171 171),Z3897⟩,⟨Z457,(R u56 Z1195 56),(R Z2487 u128 128),Z3983⟩,⟨Z631,Z1490,(R (R (R Z2802 u102 102) u117 117) u120 120),Z4106⟩,⟨(R u1 Z817 1),(R (R Z1814 u97 97) u103 103),Z3352,(R u1 Z817 1)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z880,Z1866,Z3495⟩,⟨(R u71 Z319 71),Z1054,Z2258,Z3923⟩,⟨Z493,(R u57 Z1244 57),(R Z2591 u122 122),(R Z4016 u63 63)⟩,⟨(R u7 Z713 7),Z1584,(R u57 Z2922 57),Z4141⟩⟩,⟨⟨(R u65 Z68 65),Z903,(R u37 (R u7 Z1973 7) 37),Z3645⟩,⟨(R u71 Z363 71),(R Z1128 u94 94),(R (R Z2354 u42 42) u45 45),Z3945⟩,⟨Z531,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z2646 u123 123),Z4039⟩,⟨Z761,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R u57 Z3014 57),Z761⟩⟩,⟨⟨Z156,Z938,Z2145,Z3754⟩,⟨(R u65 Z421 65),(R u71 Z1171 71),Z2414,Z3968⟩,⟨Z576,(R (R Z1389 u92 92) u123 123),Z2762,(R Z4064 u63 63)⟩,⟨Z797,Z1754,(R (R (R Z3260 u123 123) u125 125) u128 128),Z797⟩⟩,⟨⟨Z190,(R (R (R Z992 u28 28) u52 52) u148 148),(R Z2196 u171 171),Z3901⟩,⟨Z470,Z1199,(R u57 Z2499 57),Z3991⟩,⟨(R u109 Z644 109),(R (R Z1498 u94 94) u125 125),(R u56 Z2813 56),Z4112⟩,⟨(R u65 Z845 65),Z1822,Z3382,(R u65 Z845 65)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z884,(R u37 Z1873 37),Z3501⟩,⟨(R u71 Z328 71),(R (R Z1075 u69 69) u117 117),Z2267,Z3927⟩,⟨Z500,(R u57 Z1251 57),Z2613,Z4022⟩,⟨(R u71 Z733 71),Z1589,(R u57 Z2926 57),(R Z4147 u48 48)⟩⟩,⟨⟨Z87,Z907,(R u56 Z2030 56),Z3666⟩,⟨(R u71 Z367 71),(R u7 Z1137 7),(R u109 Z2361 109),Z3952⟩,⟨Z541,(R (R (R Z1337 u92 92) u94 94) u122 122),Z2689,Z4044⟩,⟨Z772,(R (R (R Z1654 u92 92) u94 94) u128 128),Z3158,Z772⟩⟩,⟨⟨Z160,Z945,Z2161,Z3774⟩,⟨Z436,Z1182,(R u109 Z2424 109),(R Z3973 u48 48)⟩,⟨(R Z595 u92 92),(R Z1393 u123 123),(R u56 Z2767 56),Z4071⟩,⟨Z801,(R (R Z1763 u97 97) u102 102),Z3319,Z801⟩⟩,⟨⟨Z284,Z1002,(R Z2221 u123 123),Z3905⟩,⟨Z477,Z1209,(R u121 Z2523 121),(R Z3998 u63 63)⟩,⟨Z656,Z1555,(R u56 Z2862 56),(R Z4118 u48 48)⟩,⟨Z864,(R (R Z1839 u52 52) u164 164),Z3390,Z864⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z891,(R u37 Z1907 37),Z3609⟩,⟨(R u7 Z339 7),(R (R Z1098 u30 30) u150 150),(R u109 (R u101 Z2311 101) 109),(R Z3937 u63 63)⟩,⟨Z515,(R u121 Z1271 121),(R (R Z2619 u52 52) u179 179),(R Z4027 u48 48)⟩,⟨(R u71 Z742 71),Z1594,(R u121 Z2942 121),Z4153⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z913,Z2064,Z3690⟩,⟨Z386,(R u7 Z1148 7),Z2368,Z3958⟩,⟨Z557,Z1341,(R u37 Z2706 37),Z4050⟩,⟨Z785,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z3183 u30 30) u58 58) u190 190),Z785⟩⟩,⟨⟨Z179,Z952,(R Z2168 u122 122),Z3866⟩,⟨Z446,Z1187,Z2483,(R Z3979 u63 63)⟩,⟨Z599,(R (R Z1470 u30 30) u157 157),Z2771,Z4077⟩,⟨Z805,(R Z1788 u33 33),Z3324,Z805⟩⟩,⟨⟨(R (R Z295 u69 69) u102 102),Z1019,Z2232,Z3909⟩,⟨Z481,Z1220,(R (R (R Z2562 u52 52) u58 58) u178 178),Z4002⟩,⟨Z700,Z1564,(R (R (R u56 (R Z2880 u52 52) 56) u64 64) u184 184),(R Z4130 u63 63)⟩,⟨Z869,(R (R Z1844 u52 52) u164 164),Z3427,Z869⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z877,Z1857,Z3471⟩,⟨(R u7 Z315 7),(R Z1049 u5 5),Z2253,Z3919⟩,⟨Z486,Z1235,Z2579,(R Z4010 u48 48)⟩,⟨Z705,Z1581,(R (R (R u56 (R Z2885 u52 52) 56) u64 64) u184 184),(R Z4138 u42 42)⟩⟩,⟨⟨(R u65 Z63 65),Z899,(R u37 Z1914 37),Z3635⟩,⟨(R u7 Z344 7),(R Z1123 u94 94),Z2329,Z3942⟩,⟨Z525,(R u121 Z1280 121),(R Z2641 u123 123),Z4034⟩,⟨(R u71 Z751 71),Z1606,(R u60 (R u57 Z3002 57) 60),(R Z4167 u63 63)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z926,(R u121 (R u109 Z2102 109) 121),Z3749⟩,⟨(R u1 Z398 1),(R u71 Z1165 71),(R u109 Z2409 109),Z3963⟩,⟨(R (R Z572 u28 28) u140 140),(R (R Z1365 u28 28) u155 155),(R u56 Z2755 56),(R Z4058 u48 48)⟩,⟨Z794,(R (R Z1737 u33 33) u42 42),(R (R (R Z3209 u94 94) u122 122) u125 125),Z794⟩⟩,⟨⟨Z187,Z970,(R Z2193 u171 171),Z3898⟩,⟨(R Z462 u42 42),Z1196,Z2488,Z3984⟩,⟨(R u109 Z632 109),(R (R Z1495 u94 94) u125 125),(R (R (R Z2803 u102 102) u117 117) u120 120),(R Z4107 u48 48)⟩,⟨(R u1 Z821 1),(R (R Z1817 u97 97) u103 103),Z3353,(R u1 Z821 1)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z881,Z1867,Z3496⟩,⟨(R u71 Z320 71),Z1060,Z2260,Z3924⟩,⟨Z496,(R u57 Z1245 57),(R Z2592 u122 122),Z4017⟩,⟨(R u7 Z722 7),Z1585,(R u57 Z2923 57),Z4142⟩⟩,⟨⟨(R u65 Z69 65),Z904,(R u37 (R u7 Z1974 7) 37),Z3651⟩,⟨(R u71 Z364 71),Z1129,(R u109 Z2356 109),Z3948⟩,⟨Z535,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2676,(R Z4041 u42 42)⟩,⟨Z764,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u57 Z3015 57),Z764⟩⟩,⟨⟨Z157,Z940,Z2148,Z3756⟩,⟨(R u65 Z424 65),(R u71 Z1172 71),Z2415,Z3969⟩,⟨Z583,(R (R Z1390 u92 92) u123 123),(R u56 Z2764 56),Z4067⟩,⟨Z798,Z1758,(R (R Z3262 u123 123) u128 128),Z798⟩⟩,⟨⟨Z247,(R (R (R Z994 u28 28) u52 52) u148 148),(R Z2217 u123 123),Z3902⟩,⟨Z472,(R u56 Z1200 56),(R u57 Z2503 57),(R Z3992 u48 48)⟩,⟨(R Z646 u69 69),(R Z1499 u125 125),(R Z2832 u63 63),(R Z4113 u63 63)⟩,⟨(R u65 Z849 65),Z1825,Z3384,(R u65 Z849 65)⟩⟩⟩,⟨⟨⟨Z35,Z885,(R u37 Z1880 37),Z3505⟩,⟨(R u71 Z330 71),Z1076,(R Z2274 u124 124),Z3928⟩,⟨Z503,(R u121 Z1265 121),(R (R Z2615 u52 52) u179 179),Z4023⟩,⟨(R u71 Z736 71),Z1590,(R u57 Z2927 57),(R Z4148 u48 48)⟩⟩,⟨⟨Z88,Z908,(R Z2033 u48 48),Z3668⟩,⟨(R u71 Z368 71),(R u7 Z1139 7),(R u109 Z2362 109),(R Z3953 u48 48)⟩,⟨Z544,(R (R Z1338 u92 92) u122 122),(R (R Z2694 u120 120) u124 124),Z4045⟩,⟨Z775,(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z3179 u58 58) u64 64) u190 190),Z775⟩⟩,⟨⟨Z161,Z947,(R Z2164 u122 122),Z3823⟩,⟨Z440,Z1183,Z2465,Z3974⟩,⟨(R Z596 u92 92),Z1447,(R u56 Z2768 56),(R Z4072 u48 48)⟩,⟨Z802,Z1765,Z3321,Z802⟩⟩,⟨⟨Z285,Z1003,(R Z2222 u123 123),Z3906⟩,⟨Z478,Z1210,(R u121 Z2529 121),Z3999⟩,⟨Z659,Z1556,(R u56 Z2863 56),Z4120⟩,⟨Z865,(R (R Z1841 u52 52) u164 164),Z3412,Z865⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z892,(R u37 Z1908 37),Z3610⟩,⟨(R u7 Z340 7),(R (R Z1100 u30 30) u150 150),(R u109 (R u101 Z2313 101) 109),(R Z3938 u63 63)⟩,⟨Z519,(R u121 Z1274 121),Z2626,Z4028⟩,⟨(R u71 Z745 71),Z1595,(R u121 Z2943 121),Z4156⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z917,(R u57 Z2080 57),Z3691⟩,⟨Z387,(R u7 Z1149 7),Z2371,(R Z3959 u63 63)⟩,⟨(R (R Z567 u28 28) u140 140),Z1353,(R u37 Z2710 37),Z4053⟩,⟨Z787,Z1712,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190),Z787⟩⟩,⟨⟨Z181,Z954,(R Z2169 u122 122),Z3868⟩,⟨Z451,(R u56 Z1189 56),(R Z2484 u128 128),Z3980⟩,⟨(R (R Z621 u5 5) u45 45),(R (R Z1471 u30 30) u157 157),Z2773,(R Z4078 u63 63)⟩,⟨Z809,(R Z1791 u33 33),Z3325,Z809⟩⟩,⟨⟨(R (R Z296 u69 69) u102 102),(R Z1020 u92 92),(R u60 Z2233 60),Z3910⟩,⟨Z482,Z1222,(R (R (R Z2563 u52 52) u58 58) u178 178),Z4005⟩,⟨(R Z701 u94 94),Z1565,(R (R (R u56 (R Z2881 u52 52) 56) u64 64) u184 184),(R Z4132 u42 42)⟩,⟨Z871,Z1845,Z3443,Z871⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z878,Z1858,Z3488⟩,⟨(R u7 Z316 7),Z1050,Z2254,(R Z3921 u42 42)⟩,⟨Z487,(R u57 Z1239 57),(R Z2588 u122 122),Z4011⟩,⟨(R u7 Z707 7),Z1582,(R u57 Z2919 57),(R (R Z4139 u42 42) u63 63)⟩⟩,⟨⟨(R u65 Z64 65),Z901,(R u37 (R u7 Z1962 7) 37),Z3641⟩,⟨(R u71 Z361 71),(R Z1124 u94 94),Z2349,Z3943⟩,⟨Z526,Z1288,(R Z2642 u123 123),Z4035⟩,⟨Z758,Z1614,(R u60 (R u57 Z3003 57) 60),Z758⟩⟩,⟨⟨Z141,Z932,(R u121 Z2106 121),Z3752⟩,⟨(R u65 Z415 65),(R u71 Z1167 71),(R u109 Z2411 109),Z3964⟩,⟨Z573,(R (R Z1366 u28 28) u155 155),(R u56 Z2757 56),Z4059⟩,⟨Z795,Z1752,(R (R (R Z3258 u123 123) u125 125) u128 128),Z795⟩⟩,⟨⟨Z188,Z971,(R Z2194 u171 171),Z3899⟩,⟨Z467,(R u56 Z1197 56),(R u57 Z2490 57),Z3988⟩,⟨(R u109 Z635 109),(R (R Z1496 u94 94) u125 125),Z2806,Z4108⟩,⟨(R u65 Z840 65),Z1818,Z3359,(R u65 Z840 65)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z882,Z1868,Z3498⟩,⟨(R u71 Z321 71),(R (R Z1072 u69 69) u117 117),Z2262,(R Z3925 u48 48)⟩,⟨Z497,(R u57 Z1248 57),(R Z2593 u122 122),Z4018⟩,⟨(R u7 Z723 7),Z1586,(R u57 Z2924 57),Z4145⟩⟩,⟨⟨(R u65 Z70 65),Z905,Z2011,Z3663⟩,⟨(R u71 Z365 71),(R u7 Z1132 7),(R u109 Z2358 109),Z3949⟩,⟨Z538,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z2677,Z4042⟩,⟨Z769,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u57 Z3110 57),Z769⟩⟩,⟨⟨Z158,Z943,Z2154,Z3757⟩,⟨(R u65 Z427 65),(R u71 Z1174 71),Z2418,(R Z3971 u42 42)⟩,⟨(R Z593 u92 92),(R (R Z1391 u92 92) u123 123),(R u56 Z2765 56),Z4068⟩,⟨Z799,(R (R Z1760 u97 97) u102 102),(R (R Z3263 u123 123) u125 125),Z799⟩⟩,⟨⟨Z267,(R (R (R Z995 u28 28) u52 52) u148 148),(R Z2219 u123 123),Z3903⟩,⟨Z473,(R u56 Z1201 56),(R Z2511 u33 33),Z3993⟩,⟨Z652,Z1553,Z2850,(R Z4114 u42 42)⟩,⟨(R u65 Z854 65),Z1831,Z3385,(R u65 Z854 65)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z887,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u45 45),Z3506⟩,⟨(R (R u71 (R Z333 u69 69) 71) u103 103),Z1080,(R u109 (R u101 Z2304 101) 109),Z3935⟩,⟨Z509,(R u121 Z1268 121),(R (R Z2616 u52 52) u179 179),(R Z4025 u42 42)⟩,⟨(R u71 Z739 71),Z1591,(R u57 Z2928 57),(R Z4151 u48 48)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z909,Z2055,Z3670⟩,⟨(R u71 Z369 71),(R u7 Z1141 7),(R u109 Z2365 109),Z3954⟩,⟨Z546,(R (R Z1339 u94 94) u122 122),(R (R Z2698 u120 120) u124 124),Z4048⟩,⟨(R Z780 u48 48),(R (R Z1656 u94 94) u128 128),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190),(R Z780 u48 48)⟩⟩,⟨⟨Z163,Z948,(R Z2166 u122 122),Z3824⟩,⟨Z441,Z1184,Z2468,Z3975⟩,⟨(R Z597 u92 92),(R (R Z1468 u30 30) u157 157),(R u56 Z2769 56),Z4073⟩,⟨Z803,Z1773,Z3322,Z803⟩⟩,⟨⟨Z287,(R Z1017 u92 92),Z2223,Z3907⟩,⟨Z479,Z1213,Z2541,Z4000⟩,⟨Z665,Z1558,(R u56 Z2869 56),Z4122⟩,⟨Z866,(R (R Z1842 u52 52) u164 164),Z3424,Z866⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z894,(R u37 Z1910 37),Z3612⟩,⟨(R u7 Z341 7),(R (R Z1102 u30 30) u150 150),(R u109 (R u101 Z2317 101) 109),Z3939⟩,⟨Z520,(R u121 Z1276 121),Z2630,Z4029⟩,⟨(R u71 Z746 71),Z1597,(R u121 Z2944 121),(R Z4157 u63 63)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z919,(R u121 Z2093 121),Z3696⟩,⟨(R u1 Z389 1),(R u71 Z1158 71),Z2374,Z3960⟩,⟨(R (R Z569 u28 28) u140 140),(R (R Z1362 u28 28) u155 155),(R u37 Z2714 37),Z4054⟩,⟨Z788,Z1724,(R (R (R Z3205 u122 122) u125 125) u128 128),Z788⟩⟩,⟨⟨Z183,Z958,Z2170,Z3895⟩,⟨Z452,(R u56 Z1191 56),(R Z2485 u128 128),Z3981⟩,⟨Z626,(R (R Z1472 u30 30) u157 157),Z2797,Z4103⟩,⟨Z811,Z1799,Z3327,Z811⟩⟩,⟨⟨(R (R Z297 u69 69) u102 102),(R Z1021 u92 92),(R u60 Z2243 60),Z3915⟩,⟨Z483,Z1225,(R (R (R Z2565 u52 52) u58 58) u178 178),Z4006⟩,⟨(R Z702 u94 94),(R Z1577 u63 63),(R (R u56 (R Z2882 u52 52) 56) u184 184),(R (R Z4133 u42 42) u48 48)⟩,⟨Z873,Z1846,Z3445,Z873⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
