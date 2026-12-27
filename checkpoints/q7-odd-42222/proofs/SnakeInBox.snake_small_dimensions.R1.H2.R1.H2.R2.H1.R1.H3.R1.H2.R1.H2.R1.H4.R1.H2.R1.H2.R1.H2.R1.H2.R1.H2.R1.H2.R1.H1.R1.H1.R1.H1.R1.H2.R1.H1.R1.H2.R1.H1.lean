import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2376014 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 4362477609) (lf 202317387923504) (lf 141839281831940)) (node (lf 1812127763) (lf 103916399599773) (lf 3490065) (lf 1812127763)) (node (lf 121506572230805) (lf 15906611405) (lf 3277149) (lf 121506572230805)) (node (lf 99517145063587) (lf 1576312102422495262) (lf 1572928) (lf 99517145063587))) (node (node (lf 11074183301) (lf 12148170915) (lf 974935) (lf 11074183301)) (node (lf 29139004465157) (lf 1532063) (lf 3408169) (lf 29139004465157)) (node (lf 35736342732825) (lf 1761367) (lf 3539301) (lf 35736342732825)) (node (lf 2751782947) (lf 1859747) (lf 2751782947) (lf 2751782947))) (node (node (lf 110512261177481) (lf 170427658059798) (lf 2072701) (lf 110512261177481)) (node (lf 5838659603) (lf 125907840344261) (lf 3506487) (lf 5838659603)) (node (lf 106113677893777) (lf 136904298930329) (lf 3219847) (lf 106113677893777)) (node (lf 32438747504683) (lf 16712016073) (lf 32438747504683) (lf 32438747504683))) (node (node (lf 1294480) (lf 1116994424494424216) (lf 3252619) (lf 1294480)) (node (lf 32437673631771) (lf 110514274869385) (lf 3227975) (lf 32437673631771)) (node (lf 24741763391523) (lf 68725987057755) (lf 94569274638376) (lf 24741763391523)) (node (lf 8707709976289488486540) (lf 8389501005) (lf 8707709976289488486540) (lf 8707709976289488486540)))) (node (node (node (lf 872488965) (lf 97318390276241) (lf 974947) (lf 872488965)) (node (lf 12013707411) (lf 106115557138589) (lf 3424537) (lf 12013707411)) (node (lf 8117414157133615890572) (lf 6510223433) (lf 3318163) (lf 8117414157133615890572)) (node (lf 125906229436579) (lf 1585320401457348640) (lf 125357748158536) (lf 125906229436579))) (node (node (lf 22541666164741) (lf 1482805) (lf 25233924214) (lf 22541666164741)) (node (lf 86321931657349) (lf 21475369008) (lf 3391789) (lf 86321931657349)) (node (lf 53328528744465) (lf 12618104422856248573974) (lf 3482023) (lf 53328528744465)) (node (lf 11342766243) (lf 1603336999258325028) (lf 11342766243) (lf 11342766243))) (node (node (lf 24740957888517) (lf 170432221462550) (lf 1711436586065690716) (lf 24740957888517)) (node (lf 1253401) (lf 1630279) (lf 3440955) (lf 1253401)) (node (lf 123705863905425) (lf 1117015867454570648) (lf 3441021) (lf 123705863905425)) (node (lf 102815948431523) (lf 136904835899561) (lf 102815948431523) (lf 102815948431523))) (node (node (lf 3288473609) (lf 11585104749883086422042) (lf 3416479) (lf 3288473609)) (node (lf 50031738707987) (lf 1786060) (lf 3457353) (lf 50031738707987)) (node (lf 55528894275619) (lf 53332555702301) (lf 1376296) (lf 55528894275619)) (node (lf 3154468903) (lf 68726792429613) (lf 3154468903) (lf 3154468903)))) (node (node (node (lf 4630618117) (lf 1466419) (lf 811091) (lf 4630618117)) (node (lf 12013756563) (lf 139101174472861) (lf 3326235) (lf 12013756563)) (node (lf 6375596055) (lf 123709085524113) (lf 3473761) (lf 6375596055)) (node (lf 99517145063557) (lf 123709823778976) (lf 1867876) (lf 99517145063557))) (node (node (lf 40134926016521) (lf 1387137825643986964) (lf 16712007896) (lf 40134926016521)) (node (lf 810731505810817156) (lf 175926222913568) (lf 3375413) (lf 810731505810817156)) (node (lf 87046201075363972919820304) (lf 123709622509769) (lf 3375481) (lf 87046201075363972919820304)) (node (lf 1333091880732508196) (lf 8707908163813707907236) (lf 1333091880732508196) (lf 1333091880732508196))) (node (node (lf 86321394720901) (lf 101716973658265) (lf 16980345020) (lf 86321394720901)) (node (lf 1261025489527685128) (lf 1646665) (lf 3440961) (lf 1261025489527685128)) (node (lf 8265006124671490523280) (lf 6241869851) (lf 3383707) (lf 8265006124671490523280)) (node (lf 11068532859376786292772) (lf 1941613) (lf 11068532859376786292772) (lf 11068532859376786292772))) (node (node (lf 14026940557) (lf 846779546229620890) (lf 3547567) (lf 14026940557)) (node (lf 120409073868947) (lf 7315497029) (lf 3195211) (lf 120409073868947)) (node (lf 29139809902597) (lf 139103322218715) (lf 109962706092076) (lf 29139809902597)) (node (lf 35737416622121) (lf 139104127590573) (lf 35737416622121) (lf 35737416622121)))) (node (node (node (lf 10000343173) (lf 3557187603) (lf 1859763) (lf 10000343173)) (node (lf 29139004465171) (lf 139100905906333) (lf 3326241) (lf 29139004465171)) (node (lf 35736342749213) (lf 14698602707) (lf 3309923) (lf 35736342749213)) (node (lf 125906229502117) (lf 6778806307) (lf 125906229502117) (lf 125906229502117))) (node (node (lf 92919001325701) (lf 828761849185206420) (lf 136904768684216) (lf 92919001325701)) (node (lf 47830433718291) (lf 1613893) (lf 3506485) (lf 47830433718291)) (node (lf 106113677910169) (lf 119311441666201) (lf 3473785) (lf 106113677910169)) (node (lf 6789194545579406164104) (lf 127558517047462) (lf 6789194545579406164104) (lf 6789194545579406164104))) (node (node (lf 918828892453707908) (lf 136902151184553) (lf 3187075) (lf 918828892453707908)) (node (lf 7969822190145161576596) (lf 1477224663142154308) (lf 3547567) (lf 7969822190145161576596)) (node (lf 2886000675) (lf 14832853147) (lf 117657945423896) (lf 2886000675)) (node (lf 130303739125901) (lf 59930565189677) (lf 130303739125901) (lf 130303739125901))) (node (node (lf 7674638256168252833928) (lf 139101174472891) (lf 3162383) (lf 7674638256168252833928)) (node (lf 51129505521691) (lf 14027432077) (lf 3342667) (lf 51129505521691)) (node (lf 55528894341157) (lf 123709890863261) (lf 123157382692916) (lf 55528894341157)) (node (lf 26941055115281) (lf 138554371571884) (lf 26941055115281) (lf 26941055115281))))) (node (node (node (node (lf 1335429) (lf 3288670225) (lf 24696717360) (lf 1335429)) (node (lf 82814444134824463330082835) (lf 139100906021037) (lf 3358995) (lf 82814444134824463330082835)) (node (lf 6936696433977169445004) (lf 15906480269) (lf 3211615) (lf 6936696433977169445004)) (node (lf 125905424130211) (lf 1843297) (lf 125357211287616) (lf 125905424130211))) (node (node (lf 13221666949) (lf 12148170899) (lf 2039929) (lf 13221666949)) (node (lf 86321931657363) (lf 12886425758) (lf 3424553) (lf 86321931657363)) (node (lf 53328528777241) (lf 12618104422856248672326) (lf 3408241) (lf 53328528777241)) (node (lf 3154452519) (lf 1876069) (lf 3154452519) (lf 3154452519))) (node (node (lf 110512261243017) (lf 170432221560870) (lf 1711436586065690716) (lf 110512261243017)) (node (lf 118207768879251) (lf 125907571875973) (lf 3522871) (lf 118207768879251)) (node (lf 123705863938193) (lf 136903761928345) (lf 3375485) (lf 123705863938193)) (node (lf 32438613270563) (lf 16712016041) (lf 32438613270563) (lf 32438613270563))) (node (node (lf 1187857) (lf 1116998273120665752) (lf 3285391) (lf 1187857)) (node (lf 32437539397651) (lf 7969930299079227113608) (lf 3342663) (lf 32437539397651)) (node (lf 29139809902627) (lf 53332555816989) (lf 98967321215016) (lf 29139809902627)) (node (lf 8707709974640019669132) (lf 8389500973) (lf 8707709974640019669132) (lf 8707709974640019669132)))) (node (node (node (lf 1409359877) (lf 106114751766673) (lf 974899) (lf 1409359877)) (node (lf 14161191059) (lf 139101174472885) (lf 3490073) (lf 14161191059)) (node (lf 2214846491) (lf 53331750363153) (lf 3342687) (lf 2214846491)) (node (lf 99517413531813) (lf 1585320401457250336) (lf 138551887888456) (lf 99517413531813))) (node (node (lf 40133852209157) (lf 1387137825643986964) (lf 25233924214) (lf 40133852209157)) (node (lf 99516339658901) (lf 21475368992) (lf 3440941) (lf 99516339658901)) (node (lf 53330676293657) (lf 118761685926086) (lf 3539313) (lf 53330676293657)) (node (lf 11275657378) (lf 1603340847750348836) (lf 11275657378) (lf 11275657378))) (node (node (lf 42334217805837) (lf 106115288703145) (lf 208915598770268) (lf 42334217805837)) (node (lf 18143619768341) (lf 21878194247) (lf 3350935) (lf 18143619768341)) (node (lf 123708011454617) (lf 1117015867454455960) (lf 3473789) (lf 123708011454617)) (node (lf 12483649698) (lf 128108474212521) (lf 12483649698) (lf 12483649698))) (node (node (lf 5435957257) (lf 12685107379) (lf 3449251) (lf 5435957257)) (node (lf 10404368998033204142098) (lf 5436448837) (lf 3490121) (lf 10404368998033204142098)) (node (lf 29140078370853) (lf 68725987057693) (lf 125355600674856) (lf 29140078370853)) (node (lf 1360113478899417126) (lf 59930162339885) (lf 1360113478899417126) (lf 1360113478899417126)))) (node (node (node (lf 2483200005) (lf 434227) (lf 811059) (lf 2483200005)) (node (lf 1220629) (lf 103915996946589) (lf 3391773) (lf 1220629)) (node (lf 1319071) (lf 114912656949392) (lf 3490145) (lf 1319071)) (node (lf 125906229469349) (lf 1013430876934635680) (lf 2031736) (lf 125906229469349))) (node (node (lf 40134926082057) (lf 169328347742228) (lf 16712007864) (lf 40134926082057)) (node (lf 810733704834072708) (lf 12953559225) (lf 3391797) (lf 810733704834072708)) (node (lf 88521357631641) (lf 136904298930391) (lf 3408249) (lf 88521357631641)) (node (lf 1333088032240467976) (lf 1044961022799544484) (lf 1333088032240467976) (lf 1333088032240467976))) (node (node (lf 95118293082253) (lf 136901614280873) (lf 139104060407996) (lf 95118293082253)) (node (lf 1261025489527668744) (lf 44535120453701) (lf 3473729) (lf 1261025489527668744)) (node (lf 1335331) (lf 6376087579) (lf 92369177608216) (lf 1335331)) (node (lf 11068532859376786243596) (lf 7315742821) (lf 11068532859376786243596) (lf 11068532859376786243596))) (node (node (lf 11879456905) (lf 106115557187765) (lf 3211529) (lf 11879456905)) (node (lf 981871590655615122) (lf 5167947789) (lf 3244363) (lf 981871590655615122)) (node (lf 55528894308389) (lf 123709890977949) (lf 1409068) (lf 55528894308389)) (node (lf 3288719401) (lf 130307497500845) (lf 3288719401) (lf 3288719401)))) (node (node (node (lf 13221568645) (lf 483379) (lf 15168323762) (lf 13221568645)) (node (lf 15944596496389) (lf 12953542815) (lf 3178789) (lf 15944596496389)) (node (lf 35736342749209) (lf 14430134419) (lf 3391845) (lf 35736342749209)) (node (lf 125905692565637) (lf 1594332548917125154) (lf 125905692565637) (lf 125905692565637))) (node (node (lf 110511187370117) (lf 846776247694688404) (lf 8389615723) (lf 110511187370117)) (node (lf 2080579607) (lf 55530505183301) (lf 3522869) (lf 2080579607)) (node (lf 123708011454623) (lf 136903762043033) (lf 3506553) (lf 123708011454623)) (node (lf 8560118009301034123428) (lf 16712016101) (lf 8560118009301034123428) (lf 8560118009301034123428))) (node (node (lf 385041) (lf 136902151184537) (lf 3195139) (lf 385041)) (node (lf 7969822190145161576584) (lf 1477224663142154248) (lf 3178821) (lf 7969822190145161576584)) (node (lf 11208532131) (lf 14698569883) (lf 136349643374616) (lf 11208532131)) (node (lf 130304007577765) (lf 68726792478765) (lf 130304007577765) (lf 130304007577765))) (node (node (lf 1543675923) (lf 103916399665325) (lf 3211535) (lf 1543675923)) (node (lf 51129237069845) (lf 14832738501) (lf 3244369) (lf 51129237069845)) (node (lf 55528894275589) (lf 139103322218653) (lf 138550545711156) (lf 55528894275589)) (node (lf 3288703017) (lf 24696946768) (lf 3288703017) (lf 3288703017))))) (node (node (node (node (lf 1335443) (lf 4362477585) (lf 202317387923504) (lf 1335443)) (node (lf 10134659219) (lf 139100906021021) (lf 3375385) (lf 10134659219)) (node (lf 8117414157133615939732) (lf 1712209) (lf 3244383) (lf 8117414157133615939732)) (node (lf 99517413499043) (lf 53332555735073) (lf 136352327729216) (lf 99517413499043))) (node (node (lf 7231862348606289805445) (lf 12550824099) (lf 25233924214) (lf 7231862348606289805445)) (node (lf 99516071190675) (lf 1581121) (lf 3457321) (lf 99516071190675)) (node (lf 53330676293661) (lf 12618104422856248672278) (lf 3441009) (lf 53330676293661)) (node (lf 3154436131) (lf 1603340847750594628) (lf 3154436131) (lf 3154436131))) (node (node (lf 900803498022609028) (lf 170432221560854) (lf 208915598884972) (lf 900803498022609028)) (node (lf 118208171548823) (lf 112163609419908) (lf 3359035) (lf 118208171548823)) (node (lf 123708011454621) (lf 1117015867454570696) (lf 3391869) (lf 123708011454621)) (node (lf 58826892337187) (lf 15638012073) (lf 58826892337187) (lf 58826892337187))) (node (node (lf 1140957193) (lf 1414197357163462698) (lf 3326211) (lf 1140957193)) (node (lf 50031738724379) (lf 8560262138234951729288) (lf 3408201) (lf 50031738724379)) (node (lf 55528088969251) (lf 68725718605853) (lf 102265856147496) (lf 55528088969251)) (node (lf 8707709976289488437388) (lf 7315497005) (lf 8707709976289488437388) (lf 8707709976289488437388)))) (node (node (node (lf 2483101701) (lf 106114751733905) (lf 1007715) (lf 2483101701)) (node (lf 12013723795) (lf 106115557073053) (lf 3522841) (lf 12013723795)) (node (lf 2214846487) (lf 6510223377) (lf 3408225) (lf 2214846487)) (node (lf 95119098552453) (lf 1585320401323032608) (lf 1753174) (lf 95119098552453))) (node (node (lf 22541666230281) (lf 169328347856932) (lf 3080313) (lf 22541666230281)) (node (lf 99516071190661) (lf 175926222913568) (lf 3457325) (lf 99516071190661)) (node (lf 53330676293649) (lf 972895731106496662) (lf 3359091) (lf 53330676293649)) (node (lf 1384489) (lf 1062977070778040516) (lf 1384489) (lf 1384489))) (node (node (lf 9887797112474236461060) (lf 106115288703129) (lf 16980476124) (lf 9887797112474236461060)) (node (lf 1261025489527685140) (lf 14430052551) (lf 3375425) (lf 1261025489527685140)) (node (lf 123708011454609) (lf 1794139) (lf 3506557) (lf 123708011454609)) (node (lf 1417261) (lf 136904835670185) (lf 1417261) (lf 1417261))) (node (node (lf 3288604689) (lf 12550824091) (lf 3482023) (lf 3288604689)) (node (lf 102814874558611) (lf 6241787981) (lf 3539273) (lf 102814874558611)) (node (lf 24741763391493) (lf 68725718491165) (lf 136350717116456) (lf 24741763391493)) (node (lf 1450033) (lf 68726792233005) (lf 1450033) (lf 1450033)))) (node (node (node (lf 4630683653) (lf 3959857203) (lf 679987) (lf 4630683653)) (node (lf 15944596496403) (lf 139100905971885) (lf 3490077) (lf 15944596496403)) (node (lf 1302679) (lf 6107619411) (lf 3514795) (lf 1302679)) (node (lf 125905424130181) (lf 1859683) (lf 2064508) (lf 125905424130181))) (node (node (lf 9740205152083120300036) (lf 846777897163571364) (lf 16711876792) (lf 9740205152083120300036)) (node (lf 1237015) (lf 12953526433) (lf 3424565) (lf 1237015)) (node (lf 106113677910173) (lf 123709622509721) (lf 3424633) (lf 106113677910173)) (node (lf 1333091880732508168) (lf 1062975421309026468) (lf 1333091880732508168) (lf 1333091880732508168))) (node (node (lf 95118293049477) (lf 136901614280857) (lf 139104060407996) (lf 95118293049477)) (node (lf 119309428007061) (lf 40136939708425) (lf 3506497) (lf 119309428007061)) (node (lf 2617548835) (lf 6107586587) (lf 102264782405656) (lf 2617548835)) (node (lf 130304007577771) (lf 8389501035) (lf 130304007577771) (lf 130304007577771))) (node (node (lf 11879587985) (lf 106115557187757) (lf 3178765) (lf 11879587985)) (node (lf 981886983952621714) (lf 7315628109) (lf 3260747) (lf 981886983952621714)) (node (lf 55528088969221) (lf 139103053766813) (lf 102266661453876) (lf 55528088969221)) (node (lf 4362477615) (lf 139104127393965) (lf 4362477615) (lf 4362477615)))) (node (node (node (lf 10000375941) (lf 417811) (lf 8121147479) (lf 10000375941)) (node (lf 29139004497941) (lf 1581243) (lf 3227943) (lf 29139004497941)) (node (lf 53328528793625) (lf 14698569875) (lf 3424613) (lf 53328528793625)) (node (lf 125906229436549) (lf 1876195) (lf 125906229436549) (lf 125906229436549))) (node (node (lf 110512261111941) (lf 846777897163456660) (lf 8389615707) (lf 110512261111941)) (node (lf 47830836387863) (lf 55530236715013) (lf 3359031) (lf 47830836387863)) (node (lf 88521223381137) (lf 136904298930377) (lf 3539321) (lf 88521223381137)) (node (lf 8560118005452542083208) (lf 15638241481) (lf 8560118005452542083208) (lf 8560118005452542083208))) (node (node (lf 148437157003280) (lf 136901614182553) (lf 3219847) (lf 148437157003280)) (node (lf 7969822190145161560200) (lf 1477224663142137864) (lf 3195205) (lf 7969822190145161560200)) (node (lf 8338730055520019054755) (lf 120960977617050) (lf 138548666662936) (lf 8338730055520019054755)) (node (lf 6936768500368374268044) (lf 8389501029) (lf 6936768500368374268044) (lf 6936768500368374268044))) (node (node (lf 1812111379) (lf 103916399665309) (lf 3244303) (lf 1812111379)) (node (lf 10478164982626875818004) (lf 15906480325) (lf 3359063) (lf 10478164982626875818004)) (node (lf 88255274378863047984037892) (lf 139103053652125) (lf 1523770) (lf 88255274378863047984037892)) (node (lf 35737416605713) (lf 24696946736) (lf 35737416605713) (lf 35737416605713))))) (node (node (node (node (lf 10872832132) (lf 106114751766697) (lf 1007735) (lf 10872832132)) (node (lf 10403094675) (lf 106115557138605) (lf 3408153) (lf 10403094675)) (node (lf 8117414157133615939724) (lf 6510223437) (lf 3277151) (lf 8117414157133615939724)) (node (lf 125905692565667) (lf 1585320401457348688) (lf 1638472) (lf 125905692565667))) (node (node (lf 1122313) (lf 12550824083) (lf 25233924214) (lf 1122313)) (node (lf 99516339626131) (lf 175926222913568) (lf 3522857) (lf 99516339626131)) (node (lf 35736342700049) (lf 12618104419007622332438) (lf 3457393) (lf 35736342700049)) (node (lf 1324083581899038754) (lf 1603340847750594596) (lf 1324083581899038754) (lf 1324083581899038754))) (node (node (lf 24740957921293) (lf 1396180759026647062) (lf 208915598884956) (lf 24740957921293)) (node (lf 117658348609682) (lf 125358017388676) (lf 3391803) (lf 117658348609682)) (node (lf 106113677861009) (lf 1008925627905540248) (lf 3416479) (lf 106113677861009)) (node (lf 58827831877675) (lf 136904835899593) (lf 58827831877675) (lf 58827831877675))) (node (node (lf 5435957261) (lf 1414197357163462682) (lf 3350935) (lf 5435957261)) (node (lf 50031738740763) (lf 181426532859980) (lf 3424585) (lf 50031738740763)) (node (lf 29140078338083) (lf 68725987057741) (lf 105564391079976) (lf 29140078338083)) (node (lf 3288719399) (lf 68726792429645) (lf 3288719399) (lf 3288719399)))) (node (node (node (lf 4630585349) (lf 105564995911824) (lf 1007667) (lf 4630585349)) (node (lf 14161207443) (lf 139101174472877) (lf 3244315) (lf 14161207443)) (node (lf 6375612447) (lf 12396644407632368042000) (lf 3440993) (lf 6375612447)) (node (lf 125905692598437) (lf 123709823844512) (lf 1835104) (lf 125905692598437))) (node (node (lf 40133852274697) (lf 169328347856916) (lf 136904835801273) (lf 40133852274697)) (node (lf 99516339626117) (lf 175926222913568) (lf 3457327) (lf 99516339626117)) (node (lf 87045020344130017658339344) (lf 118211594469526) (lf 3252619) (lf 87045020344130017658339344)) (node (lf 10920688686960707141640) (lf 1062977070778040484) (lf 10920688686960707141640) (lf 10920688686960707141640))) (node (node (lf 9887797121270329483268) (lf 136902151184565) (lf 16980476092) (lf 9887797121270329483268)) (node (lf 1261021641035644936) (lf 14362935495) (lf 3408193) (lf 1261021641035644936)) (node (lf 8265006124671624773784) (lf 6376104027) (lf 3539325) (lf 8265006124671624773784)) (node (lf 59926403964965) (lf 7315742763) (lf 59926403964965) (lf 59926403964965))) (node (node (lf 82209907429036952849055752) (lf 12550758555) (lf 3514795) (lf 82209907429036952849055752)) (node (lf 120409073885339) (lf 6241755205) (lf 3162443) (lf 120409073885339)) (node (lf 55528357437477) (lf 12839366271999406604316) (lf 138549740404776) (lf 55528357437477)) (node (lf 35737416622125) (lf 139104127590605) (lf 35737416622125) (lf 35737416622125)))) (node (node (node (lf 4630814725) (lf 3557187619) (lf 13651140118577370775602) (lf 4630814725)) (node (lf 29138736029715) (lf 139100905971869) (lf 3178785) (lf 29138736029715)) (node (lf 1318945) (lf 5839151123) (lf 3539297) (lf 1318945)) (node (lf 99517413499013) (lf 7181475939) (lf 138555109113976) (lf 99517413499013))) (node (node (lf 92918464454789) (lf 846777897163571348) (lf 136904768684216) (lf 92918464454789)) (node (lf 1677910035) (lf 869298094524989600) (lf 3473717) (lf 1677910035)) (node (lf 123705863954589) (lf 136903762043081) (lf 3449251) (lf 123705863954589)) (node (lf 1333091880732491784) (lf 1908963) (lf 1333091880732491784) (lf 1333091880732491784))) (node (node (lf 112711552966797) (lf 106115288604825) (lf 3162371) (lf 112711552966797)) (node (lf 6789122479188201341064) (lf 44535120437257) (lf 3522881) (lf 6789122479188201341064)) (node (lf 2885984291) (lf 14832853203) (lf 1245208) (lf 2885984291)) (node (lf 130303739125925) (lf 68726792478821) (lf 130303739125925) (lf 130303739125925))) (node (node (lf 14027202705) (lf 106115557187741) (lf 3244301) (lf 14027202705)) (node (lf 1286173) (lf 15906513101) (lf 3293515) (lf 1286173)) (node (lf 29140078338053) (lf 139103322218701) (lf 1474612) (lf 29140078338053)) (node (lf 35737416605737) (lf 130307430383788) (lf 35737416605737) (lf 35737416605737)))) (node (node (node (lf 13221601413) (lf 12550840499) (lf 991351) (lf 13221601413)) (node (lf 29138736029701) (lf 1581215) (lf 3375401) (lf 29138736029701)) (node (lf 53330676293663) (lf 119861130453138) (lf 3457381) (lf 53330676293663)) (node (lf 1368103) (lf 15369789603) (lf 1368103) (lf 1368103))) (node (node (lf 92919001391241) (lf 7986274327) (lf 8389615675) (lf 92919001391241)) (node (lf 5838675991) (lf 1459208065542299652) (lf 3408183) (lf 5838675991)) (node (lf 106113677893785) (lf 123709622395033) (lf 3187075) (lf 106113677893785)) (node (lf 8560118009301034107016) (lf 15638241449) (lf 8560118009301034107016) (lf 8560118009301034107016))) (node (node (lf 1302673) (lf 864792845361676440) (lf 3227907) (lf 1302673)) (node (lf 1269787) (lf 119310502125765) (lf 3227973) (lf 1269787)) (node (lf 1351717) (lf 1810525) (lf 1277980) (lf 1351717)) (node (lf 8707709976289488486564) (lf 7315693613) (lf 8707709976289488486564) (lf 8707709976289488486564))) (node (node (lf 5570207763) (lf 139100906021045) (lf 3326223) (lf 5570207763)) (node (lf 10478164982626875768844) (lf 13758931085) (lf 3490135) (lf 10478164982626875768844)) (node (lf 95119098552483) (lf 52232909938719) (lf 109964048269376) (lf 95119098552483)) (node (lf 4362477613) (lf 202317387923504) (lf 4362477613) (lf 4362477613))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe322ccc1ff0551 0xc9a183c30706d2 0x1821b4c421017e 0x12ca2cdc143026e) (w 0x167e299859d8a8e 0x15142d0c5470a65 0x11142d2c4270b47 0x16a621f84448b4f)) (q (w 0x113a2d5c46b0969 0x14bc27945ad8516 0x16be00082e708be 0x135a2d8c05f0545) (w 0x84c11745b388e2 0x16de10a822c8b6b 0x12dc2dcc5290a3d 0x117a2dec3a70b77))) (q (q (w 0x1186000845f88c2 0x13e02780e308ee 0x17422d854108f5 0x38c07084778002) (w 0x170629b84d08b7f 0x154425e45c38a6a 0x10ca2e3c4cd0b8b 0xc7420d45c984a6)) (q (w 0x17362e285308b97 0x133c2e7c5470a89 0x1e22e9c2ab0ba3 0x85411745d5804e) (w 0x17662d585488baf 0x176e10a8449045e 0x14f22eec1730459 0x12ec2efc42b08e2)))) (q (q (q (w 0x178e0bc822c8bc3 0x11fa2f2c16b0459 0x138c233c05d08ce 0x105e296841688ff) (w 0x1112296c5510a85 0x151c243454387a2 0x11c425d45e78966 0x17ae1e8844e8bd3)) (q (w 0xac22f6c30507fd 0x14dc29a45ef8242 0x130e23884c28be3 0xac22f9c5cf0a45) (w 0x145428945f5899e 0xac22fbc4d50a27 0xeec21945f98ba2 0x11ec2a084f08bf7))) (q (q (w 0x12122fec05d05ce 0x121606684bd0aa2 0x10c225ec3c90871 0x9442b345ff8776) (w 0xa2c2284567849a 0x147629b851c8c03 0x10e2301c3430b25 0xf3421c46058686)) (q (w 0x181e2ce84ce8873 0x8da304c3f1089d 0x1836111860b814a 0x12a2307c3cd0c09) (w 0x177c26b44a98a8e 0xe322efc2af09af 0x113a286c4690a1a 0x143a308c3f1051e))))) (q (q (q (q (w 0x8d2287c38d08d6 0x60411a46138442 0x185e2a3851a8c2b 0x12b22d0c5a10a35) (w 0x11b425b44ad8a52 0x186e08980608c33 0x90a14dc29b00c1 0x84c118461d8426)) (q (w 0x81c0c581be8c3f 0x188e294854a8c43 0x17d2312c43f088d 0x11a611984b308d2) (w 0x1132259c2950469 0xeca17dc2fd05f6 0x151c24945f5873a 0x12ce0c284b28927))) (q (q (w 0x1142313c39d0759 0xa7c0304629851e 0x18b620f84288c57 0x1142317c29108a1) (w 0x9743074631852e 0x18ce14284508c1f 0x18231ac1c904e1 0x107c2ef46378542)) (q (w 0x11be23784948c73 0xcba24ac4f105cd 0x92c31044f1859a 0x18ee12d84348c43) (w 0x54231ec5bb0459 0xb9a0a7c14f00be 0x13120a8c45909de 0x6540de44598a5a)))) (q (q (q (w 0x14b62d1844489df 0x3ca2d1c3dd0b4d 0x13f2079c08706b2 0x167c11644fd8aa2) (w 0x1112320c42d0c7f 0x1514321c3a7081a 0x1744154451b8a36 0x8ba322c43f088a)) (q (w 0x107c323c4250b3e 0x1912325c2130c93 0xee2326c1ff07c6 0x193e1ce82cd077a) (w 0xb12328c30905b5 0xebc1d982fd0036 0x1792329c195037a 0xcec2ff4655842a))) (q (q (w 0x112420683a68caf 0x11ac23685490a3e 0x1222235c4b5096e 0x33415384b58b82) (w 0x196e16183b28cb3 0x14ec245c5150915 0x90a32ec42d019a 0x11ec02e865f8346)) (q (w 0x107c000845b08ba 0x117610d80b70176 0x13d2330c05703c9 0x1404231c2e708c6) (w 0x5b60b681b689eb 0x16da280c3bf075d 0x34a331c42d0b3e 0xf1c21846658066)))))) (q (q (q (q (q (w 0x19a609186648ccf 0x96c335c33b0869 0x19be09082aa8cdb 0xe32279c4f305cd) (w 0x170425146718612 0x19ce17f83b48b83 0x6da251c5370945 0x93c21945c18b82)) (q (w 0x334016845c8ceb 0x49431c445d81a6 0x11b623684a48cef 0x10aa33cc3c10861) (w 0x1674272463f8c7e 0x11ee23d805c8cf7 0x123233ec1ff0c71 0x167c216447188e2))) (q (q (w 0x122629b8488891b 0x147a2cfc3dd0889 0x82c030451f8c46 0x2fc21082448c47) (w 0x11142f984048cff 0x1a0e19984348d03 0xb72252c6190949 0x5cc30f46198612)) (q (w 0x2ec05b84768c3f 0x1a1e109822c8d0b 0x86c15385c70cfd 0xb9602182e4854f) (w 0x112428fc51f074d 0x14d2344c40f0826 0x143e184842d0a1e 0x14b61ee852d0859)))) (q (q (q (w 0xc2c16d468b887e 0x1a3604e822e85b7 0x146a347c213048d 0x5cc0db451b8a8e) (w 0x87c13d823a8d23 0x1a562e382aa8d27 0x8f227cc4f905cd 0x14342a246978496)) (q (w 0x15161e184328a1b 0x106a34cc2530479 0x14dc292469b8742 0x107421445358a6a) (w 0x137e29784de8d3b 0x115e29f84570001 0x111a34fc1c902b9 0xf427746a18b4a))) (q (q (w 0x107c2f08686807b 0x1a8e184840489df 0x112a352c3e30895 0x24c11745a58b4a) (w 0x1aa610680608d4f 0x1792355c16b09dd 0x11ac11646ad8426 0x17842f246898d12)) (q (w 0xe741d845e1883e 0x63c2fa43b1831e 0x16961ee85a48beb 0x12ee26c84bb0459) (w 0x1abe20f81730c7d 0x14c08146b18426 0xc3410184028d67 0x11e429f84968d6b))))) (q (q (q (q (w 0x1ade02e812f092f 0x123a24bc49700b9 0x117e075800108be 0xe9a20bc551082d) (w 0x1d430d448f8826 0x13162a884c48d73 0x77235dc5cd0485 0x116c00046bd8396)) (q (w 0x85c0b8846088b7 0xb3417246bf8432 0x3ce08080f285cb 0xec2080c2210965) (w 0x119400043b1877e 0x119623e805c8003 0x1ba02ec47900b9 0x120c041406f8902))) (q (q (w 0x7ae25781ea8107 0xe6a173c4f705cd 0x1544041439b8a32 0x11e629484e88107) (w 0x7aa23ec5290a4d 0x145427541eb8a52 0x120e28a84fe8903 0x131a037c51500dd)) (q (w 0x14dc27344af8a8e 0x129e26c84a68967 0x137202ec53f00b9 0x150422d44c78a82) (w 0x12562a0849488b7 0x127226cc52f09c1 0x1424173449d8a5e 0x1246265849085cf)))) (q (q (q (w 0x224cc4cb0931 0xf9c0be40018996 0x115c230849b09e6 0x3c6078800682fb) (w 0x1c078822704e1 0xf9e109824481e3 0xd64078822504e1 0xdb421d84f281e3)) (q (w 0x126e225844506ca 0xa6a265c3dd0ad5 0x864230429b8416 0x89400344dd842e) (w 0x167425f44e1844e 0x84c1f3822f09cf 0x13ae233850a89d3 0x13de0fa83d50bf9))) (q (q (w 0x13fe140805303b9 0x704121840704c9 0x161a284c21b0346 0x5840d745158cf2) (w 0x5bc0db41af8342 0x145401985ff0b22 0x19bc0fb84d10946 0x11c185806e8a2b)) (q (w 0x1bc0d7868480df 0xcc33480d10136 0xcdc19985870b1e 0x1224251858d0a12) (w 0x135415385c5098a 0x4840fb84cd09a2 0xbf4162406f8cde 0xc2e1d983af035f))))))) (q (q (q (q (q (q (w 0x101228cc3bb073a 0x11fc165452783fe 0x14a60fd840488ff 0x1a12297c24f0869) (w 0x194229bc1a30342 0xb34171453f8066 0x15060fb82a885c7 0x151e22882970aed)) (q (w 0x157a28ac5150abd 0x155c2b9851500de 0x15da037c5470afa 0x1be0378451052a) (w 0x145611180a7046d 0x8d22a3c29908a1 0x10c22a8c221030a 0x19461e0856b866e))) (q (q (w 0xaa2037c06f0b29 0x167426786c18402 0x1b0c346855e8d87 0x151e10985570a8e) (w 0x1504267859d0bc9 0x1b0c2f285728d1b 0x1bc2ca82130a8e 0x129c276406f8b26)) (q (w 0x160430085768a8f 0x18bc04e855e8d8b 0xe3a317c59d0456 0x11c0e946c78666) (w 0x16fc13346c983f2 0x70c34283e7080e 0x74c0e880470092 0x12dc25684b1098a)))) (q (q (q (w 0x7ec10d809d0456 0x12fc25884c50a12 0x5ac04e862f0456 0xa441e885730abe) (w 0x1604228844d051e 0x1bc2ab86c50436 0x12601981b6808f 0xadc037c20b0c55)) (q (w 0x11e023857c8387 0x1652115c4b30a49 0x11f42014047808e 0x14261e883fc8967) (w 0x16fe1ce83bb075d 0xe9a047c08f0835 0x54423a462f82de 0x74c0e8804d038e))) (q (q (w 0x181e303822c82a3 0xeb2013c02701a5 0xe9a160c2c1077a 0x2c21e9c3d3072e) (w 0x13c07f4087810e 0x8f2027c0fd060e 0x11c2b440b1832e 0x3f624b8130808f)) (q (w 0x4c608d81110199 0x6d20f8c1f10551 0x80431c44978346 0x198417446858236) (w 0x4941554661830a 0x1b2e05780068d8b 0x18e20b2c165074d 0xcc41c746cd8256))))) (q (q (q (q (w 0x7e60fc81b68663 0x1982367c1210c71 0x3d4003805f041e 0x42408380a7015e) (w 0xaaa07ac2e900ae 0x5cc33146618256 0x1b46090867c8cc7 0xa5c2c085730abe)) (q (w 0x1952369c28b052a 0x11341f88573091a 0x1b4c2bb86630b22 0x11c2be855708a2) (w 0x123602a8024808f 0x165232ac12708c9 0x2ec1224047808e 0x90c29b82448cc7))) (q (q (w 0x5840d081b08a6f 0x5b6014816c82c3 0x15a2369c3190835 0xa4c07a4047808e) (w 0xf5424a8573069a 0x11ec1e883e307c2 0x16cc2e781f1088a 0x14f4299855f024e)) (q (w 0x10b434286cf0c72 0x3d610082a5087e 0x7c61ce83bd075d 0x110a0b2c39902c9) (w 0xa429b439987c2 0x13d41b74639805a 0x125e0f9849686df 0x13d610d86390bfa)))) (q (q (q (w 0x18e608e80bb01a1 0x13cc342c35104cd 0x27c0b182f508c2 0x8b43128445012e) (w 0x13142f485cf0bae 0x10fc298853d0a66 0x88436546cf842a 0x1b2e11a823d0446)) (q (w 0x197a331c21b0cc5 0xe5c1d2465f8436 0x14cc2e785a88dab 0x42c13346d7885a) (w 0x1b662e786248217 0x1b6e05780a7000d 0x3d602380f50b01 0x86c21f868509e9))) (q (q (w 0x18aa27ac41f0cc6 0x13142e284f500c6 0x10b429e84a70a62 0x10fc22383e107aa) (w 0x1b5c21685330b9e 0xaaa07ac04701ea 0x3d42ab410b8216 0x173c1ea844481eb)) (q (w 0x10b421f85330d9e 0x155c07a80470aee 0x3d61cb862e808f 0x17ba023c0470af9) (w 0x6bc1d943978402 0x6ac001815b0b7e 0x70a0d7c39d0772 0x7ec34041c3850e)))))) (q (q (q (q (q (w 0xeec0d744f587c6 0x3ac24884f88bdf 0x3ae1328267079e 0xee2248c3330861) (w 0x176411646858356 0xf740b985d9888a 0x11142f983fa8d9f 0x1b7612781c28be7)) (q (w 0x11ca2fcc5f90895 0x11da263c2bf098e 0x119205cc0bd0172 0xc5c23084f306fe) (w 0x3d205ec3270652 0x26c06940f587b2 0x23406340298052 0x87c13d8234811b))) (q (q (w 0x134a04dc2530316 0xab4202837f88fa 0x47e08f82aa855b 0xee21ecc5c10561) (w 0x2441ae45c1873a 0x1b7e1bf82b08123 0x1442370c2010091 0x604003447988f2)) (q (w 0xf2421941818322 0x332371c2530a23 0xdfc1fe46e58246 0x1ba60bc86868dcf) (w 0x122375c4a50091 0x83415b46ed83f6 0xabe09582ae8ddf 0x1142378c5b30561)))) (q (q (q (w 0x1bce1fb83018602 0x84c2ee46f5889e 0x1bde1ef83fc8bbb 0x199a201c3090805) (w 0x16742da46678686 0x27433446f9899e 0xfc40c785be8cd3 0x17423a804c8df7)) (q (w 0x1760b581b6809b 0xf9a23ac6f10a2d 0xc241c54485890a 0xebc1f782c48a2f) (w 0x18121cfc39f0766 0xcdc21c460584aa 0x6401081bc8873 0x8cc35f822e8033))) (q (q (w 0x1afe21d84448043 0x13de0fa84f70bfa 0x8b21eac3d50d7d 0x167430b86bf891e) (w 0xf740b986910942 0x137404b822e8de3 0x1bf623d846508b6 0x8cc116809f09b9)) (q (w 0xeec16781ae8dff 0xaa2380c657035f 0x1014381c52b0b66 0xbd41b084f28e0b) (w 0x111a383c447088a 0x9742884709887a 0x1c3612e84328e17 0x18ea387c33b086d))))) (q (q (q (q (w 0x103c222463b8686 0x1c4e26882a88e23 0x11da20ac415064d 0x19fa38ac1a30342) (w 0x130c33f47178b8a 0x27c04b845a8e33 0x8ae11584048e37 0x1c7619983c30861)) (q (w 0x1c7e21d83db0889 0x112a390c2590a89 0x1ac202450d8a1a 0x84c33f406980d2) (w 0x50409a806080d7 0x1c8e0b983aa826b 0x118231fc1790c7d 0x104c1d4472582d2))) (q (q (w 0x2641174727845a 0x5ec26e845b0e53 0x814158472b82d2 0x16862d083a68e5b) (w 0x115e22b84db057d 0x18fa26dc3650e11 0x10aa31fc41f0426 0x1c2620584130b42)) (q (w 0xf5e21d83d70889 0x5cc10c80970461 0x88c126860a8e5f 0x184e0c486128c17) (w 0x155a181c3030ce5 0x1cc0de4673813a 0x4ac33241bb8376 0x1cc6149823c8ccb)))) (q (q (q (w 0x1cce2c081ff0ae5 0x1a62163c2fd058d 0x9f411b47358322 0x2be05787348e6f) (w 0x6fa30ac2210c29 0xf442004735832a 0x48c1b5850c8e73 0x173c1af844a8e77)) (q (w 0xdac092850c8e7b 0x14602881028a1b 0xab239dc3090e75 0x113a39fc12b0612) (w 0x4d415b4741852a 0xaec15e85ae826b 0xf5e1eb87068e87 0xde1068037037d))) (q (q (w 0x1160dd80450379 0xf20ddc3bf0b81 0x31c06d403d8796 0x187202fc05f007e) (w 0x2fc372420d8d2a 0x2b40c882388b83 0x1296252822c8d2b 0x194a160c39d0581)) (q (w 0xc1cf403d807a 0x194e1258544873f 0xd72102c20509ed 0x5fc34f435d81de) (w 0x11820bfc2250742 0x1cda27bc17102c6 0xd9c225469f8156 0x4a401680d08e8b)))))))) (q (q (q (q (q (q (q (w 0x8b40e7844481a3 0x13142f485cf04d2 0x854298853d0a66 0x9a63848230839f) (w 0xa0407784e10c69 0x13862f3823281df 0x11ea2f3c0a109b9 0x33e06880cf0e36)) (q (w 0x1112018c03105b5 0xc0422742db880e 0x18d612985448603 0xcee19d8343059d) (w 0x11a604e812108d1 0xba2384c3f305d1 0x15c174471b87ea 0x78a3a3c00301de))) (q (q (w 0x5fa0c3c1870e12 0xb5c22b417f8352 0x1b0428d84ce8e93 0x170e2e1862c8e97) (w 0x10140db83050ba9 0x7840ee83d102be 0x67c1ca815c8bab 0xb8a1cac1b1074e)) (q (w 0xdf417442e3866e 0xa04229800301de 0x102412144538b2a 0x1c6c2ca474d8826) (w 0x114e00180ef08a6 0xf7438dc74b0b01 0x57c3a381e10536 0x78614081c908a6)))) (q (q (q (w 0x57c0f083d10e35 0xb6c121429b88a6 0x133426785c50b9e 0x5740f6819f0552) (w 0x5fc2b4471b83ba 0xa6e14e829a8e97 0x78a3a7c29d0b01 0x1d1c0e4828103c2)) (q (w 0x16e42a4864283c3 0x8b23a8c4b70b56 0x1d2c3a782130d86 0xf44109871a8d87) (w 0x57c0b981e30b06 0x61c112874b0d86 0xc07781c90e8e 0xa741d084530502))) (q (q (w 0x107c35d862c8b07 0x1d1c0c385908d77 0xa0400180ef0392 0x83e10781dc8d87) (w 0x8741d282eb0e91 0x5d435d874d036a 0x76c0ae8395033e 0x185c23e85d5080a)) (q (w 0x14e408b85c5094e 0x177c298853d0a66 0x8040a9841f0c5a 0x102c120415387ba) (w 0x12d415741b58492 0x161c2c785570cca 0x3cc05582e30d8e 0x1a6c349831f0126))))) (q (q (q (q (w 0x8042c180050aee 0x1d413882a1058e 0xa6c0ee807700e6 0x1b0c00180ef030e) (w 0x72414086370e8e 0x54c2c94005844a 0x8940c281e3041e 0xe8414081c90e8e)) (q (w 0x114c361829d02fe 0x1d62e281b480e7 0x173c221840f0485 0x14c4299835f0b8a) (w 0x107c05584270212 0x67c11a858504c6 0x1cc0ee815d0d72 0xa742b483a1030a))) (q (q (w 0xa040e4874702fe 0x15dc22983dd044a 0x782039c6c30b06 0x160403986c3000a) (w 0x160bf8569053a 0xfea039c2530c29 0x1ec12340778612 0x3ce0c5869681df)) (q (w 0x8f20a9c16b0465 0x179c119415d815a 0x6d60b98268830f 0x112a0e4c3e30889) (w 0x1d120f0c3e106da 0x55423b41e387c2 0x5760c8815c8483 0x19f2124c12d0e59)))) (q (q (q (w 0xa0c22742638256 0xa0e13c844e84d3 0xa6e1c482ed0715 0xb1e20586070561) (w 0xb8e20584a5036d 0xb1218fc3df0c5d 0xc7a181c01f0606 0xc641ae431f8812)) (q (w 0x102c25d435d86e6 0x19ec116436d82e6 0xebc15c815f05ba 0x6fa16ec40b075a) (w 0xdd4174439583da 0x8b21f0c451075b 0x173c16d44438b7a 0xb7427283d108a7))) (q (q (w 0x16ac26882aa85bb 0xd3c1c044778256 0x142c28b84a5871a 0x92415881f508ce) (w 0x16ac28984d1023e 0x3fa08fc3090972 0x174c16d40118022 0x92614785ea81ff)) (q (w 0x162418f83a70ae2 0x16ec204858b0afe 0x102c2c48173045a 0x12d60b9859088cf) (w 0xcc25a820105c5 0xa6430444bb8b0e 0x13962ca85730abe 0x7ec1d382490ae5)))))) (q (q (q (q (q (w 0x5cc25b82e30b72 0x10242ca85910bba 0x92615284670066 0x101c20586cf0b21) (w 0x17fc21883c10492 0x15a4064822904be 0x119e0ff82ae85c7 0x13b42b985e90bc9)) (q (w 0x102c159853f0c12 0xb7429f450b8b0e 0x142c2ca80330612 0x163c2f785870592) (w 0x10842c684910ad6 0x8a412f82e3085e 0x33a16ec39d0192 0x6cc0d1823f0342))) (q (q (w 0x163c2c380330c72 0x12442b5848b08da 0x17742c684b9096e 0x10bc2c8842102e6) (w 0x33e2b482dd05c6 0x57c23e87390b7d 0x7fc15782c709a6 0x1bec2b9812b0612)) (q (w 0xc041f041a18b0e 0x6ce2b981a38532 0x2740bc823f8abe 0x1644205822f045a) (w 0x15ac248858f0342 0x16041e184210b1a 0x161c08f80cf04b2 0x12442c7812b0ad6)))) (q (q (q (w 0x16041e184210b1a 0x3fa08fc0cf04b2 0xf5a07fc5bf07a2 0x16440b484610ba6) (w 0x27c04b815f01fe 0x165423b822f045a 0x12442c7812b023e 0x160421083c30b1a)) (q (w 0x33c12c84070816 0x163c1bd855e819f 0x47e1e0858681ff 0x15a20d0c0cf0866) (w 0x10cc1e185fb0976 0x6860d082d1019e 0x5cc1d3836d0a41 0x16541ee84090b22))) (q (q (w 0x9242c042998b22 0xf0c2fd81a10ad2 0x110406784330782 0x68414c85688343) (w 0x33c21983c30bf6 0x686210858c819f 0xeb2124c6830b1d 0x8b214cc55f06fa)) (q (w 0xfbc22642c78ea2 0xbbc16c42dd86ee 0xa6614c845085c7 0x164a1b6c3d100ed) (w 0x100a067c41f019e 0x33c2ab437b8402 0x134c23e837a87af 0xf8618082e886f7))))) (q (q (q (q (w 0x102c11685ab0e25 0xf5c32b84b50402 0x101e2c085690342 0x1562204c25d0e1d) (w 0x4f4030440b8842 0x33c386840a885f 0x7d415440cf8786 0x31401f806083eb)) (q (w 0xf5a062c0d901ba 0x101c1e180cf0812 0x366054848c819f 0x682067c0cf0b25) (w 0x33c1eb825b0cd6 0x51c09c8060819f 0x33e06785928273 0x74a0a3c51f0889))) (q (q (w 0xeca025c3e50096 0x107c06740238046 0x28c0548006819f 0x61e0c3822c87af) (w 0xf9610c80990c8d 0x1a203c4f7030d 0x7dc1584409831a 0x3b435980608817)) (q (w 0x10be099842e88ef 0x122e01f813d01ad 0x122c06b813300c1 0xc9a099c0390152) (w 0xe32193c31700f6 0x5cc2db4305860a 0xbc617884568917 0x101e20382190e51)))) (q (q (q (w 0x110a246c3090b0d 0x362221c40f081a 0x9a206cc2c30336 0x87c20d449187e2) (w 0xee40ad81aa896b 0x6ae17a83aa82b7 0x36225dc40d0b41 0x1be4155403b8076)) (q (w 0x95410f873681b3 0xf04302450b8156 0x148610f869e8a3f 0x10d22acc2270b95) (w 0x2b4058457184aa 0x13740b3822c8163 0x7fc23a86708aff 0x18340ae800688eb))) (q (q (w 0x149a0aec2510c2a 0x61a293c3df0612 0x61e23d84650e56 0x29611180a50471) (w 0x7d40368119030d 0x8e20c3c2a90556 0x79c12041f58832 0xaa4155861d00da)) (q (w 0x2b40ce823c80db 0xf9c03d806c83cf 0x2ac398406d8026 0x90612e84bc80f7) (w 0x11520d5c2ef0355 0x24026445587de 0x64411180068013 0x1cc1298699046e))))))) (q (q (q (q (q (q (w 0xdf61be84548323 0xb1222ac3370869 0x86c2be401f803e 0x65c0c28006858b) (w 0x1ea0c2c1810ac2 0x7fc37b44bd8316 0x6600c80448ac3 0x160e1b9837905d1)) (q (w 0x41a2c2c0ed020a 0x5640d345898b36 0x69e08d865482b3 0xfda2c5c26f0205) (w 0x17a40c343f7839a 0x7d401e41878b66 0x94c0c980450032 0x1c241d740198792))) (q (q (w 0x11612884bc807b 0x109a079c28701e5 0x33c30e41f5819e 0xf9e06783e6897b) (w 0x1a522d0c3bf0be9 0x33c27445bb84a2 0xb9619c82e489d3 0x11a2c2c2810b09)) (q (w 0x33c2424047835a 0x11de1408476890b 0x221f2c0cf07c9 0x33c106400980ca) (w 0xb961e282e4841b 0x1a0e7c43f039d 0x9442dd860d0c2a 0x8c18545bb843e)))) (q (q (q (w 0x3aa2dec23b0047 0x1436d40eb85ea 0xd3c18a832285eb 0xc8e20a867e862b) (w 0x3620fbc1f707b1 0x8206cc121013a 0xd3e37f84f7012e 0x2fc2e284fd0645)) (q (w 0x1d603a84cc8647 0x13fa0fbc16f03ed 0x162220ac0530b16 0xf6c27c405780ae) (w 0xdc417444f787da 0x13e613f84510602 0x2bc28a8073000d 0x7da039c253052e))) (q (q (w 0x173c2cf40af8066 0x13fe14b815c83ef 0x7a2bfc57f08c1 0xe0414d401f85fe) (w 0xbfe0ce823a8537 0x173c2f882db0851 0xd1e1e683468b13 0xe32275c4eb0701)) (q (w 0x1714035458b861a 0xf342b545cb8962 0x145c01784ea8bab 0xbec1f78626805f) (w 0x133c2c484d085f7 0x1112275c3e30552 0x1c4433f45898ba6 0x133426785c50b9e))))) (q (q (q (q (w 0x17960ff83e30552 0x10c421a83cd04bd 0x1c7412f45e7867a 0x44c151425f8d06) (w 0xc8e21083228227 0xe442d882f70625 0x112a17bc1130662 0x1c0c1fe43318ba2)) (q (w 0x160c02b82e88843 0x2fc242405781da 0x166c1048414890b 0x5ec392441580c2) (w 0x166e2e383e68b07 0x60436545d18556 0x60613e82530a2a 0x10f42d782ed0809))) (q (q (w 0x111404b809f02ce 0x11f42da868707aa 0x133c269859d0b9e 0x1ccc1f182b10bf2) (w 0xa942b985950aee 0x17d605f85d08bd7 0x164c2b481810bd5 0x660cf80188c0f)) (q (w 0x15f42b9864d0b29 0x69a303c6070c13 0x13342bf82a903de 0x166e2cd8598834f) (w 0x185634381770df9 0x25c04f859d034d 0x1ac27484bf0b8a 0x1c742c641a7817e)))) (q (q (q (w 0x1be20d3c577034e 0x15e42cd85990196 0x18242b98181034e 0x69e30385930ad2) (w 0x13dc2d783670bf1 0x11840008707087a 0x1c7c0b38177012e 0x16742e786870b6a)) (q (w 0x13a609582af099e 0x163412184390031 0x167c33f82db0b22 0x15f410d843f07c6) (w 0x3242b4818104a6 0x60621f81c88033 0x133c2e285cf0031 0x165409582ab099a))) (q (q (w 0x7bc30a40198ae6 0x13a405d816703fa 0x16742bb83e70d0e 0xaac26685c5099e) (w 0x164c00c85950256 0x15a200cc573034e 0x16c4189407380e6 0x1ba42c882dd0722)) (q (w 0xa9c25f81170b3a 0x15f42c6873300d6 0x113431985e705ee 0xa9406480ff0b1e) (w 0xab20d3c57701ee 0x11d41af844d07a2 0x16342ea85870612 0xa9439985d1017e)))))) (q (q (q (q (q (w 0x15a42bb81a70256 0x15cc00c859300e6 0x1ce176836e8033 0x69e279843d0e0d) (w 0x726233837f0a4d 0x94c34185e50b19 0x15cc09085eb0b1e 0x119a0f7c55f0b2a)) (q (w 0xdac2b983e30662 0x164c0f7855f0b2a 0x7140f541ef8032 0x140c2308495034a) (w 0xac05b83810a0a 0x34c0668131005e 0xc1c1b1851703fe 0x144c26981210ce2))) (q (q (w 0x134424485c109aa 0x274242402b88ce 0x4c6153857c805f 0x163a00cc0190abd) (w 0x1b8c34185910392 0x6962ea858704a6 0x274015871d0b1d 0x161c2b981a50aee)) (q (w 0x13e41a3402b8baa 0x69612985c9086a 0x4c40d2802f0aed 0xa9406487330b1a) (w 0x164c00c802b0242 0x1cea00cc56903de 0xd4c192402b87ba 0x27c0be402f86aa)))) (q (q (q (w 0x55c1e7807d06a2 0x175c2db8625088a 0x16742e7826504ce 0xaac26684cf098a) (w 0x174a098c215087e 0x16442c7859f0256 0x5f621f85110d06 0x173c2cf85110b21)) (q (w 0x5f42c6867f097e 0x16420d2c43f0436 0x6942be41c587ba 0x6962bb82530136) (w 0x8a4152825f0b1d 0x16ac26880c90cc2 0x164c2b481a50b6a 0x172c2da41c98032))) (q (q (w 0x16540d281c90b1a 0x69600c85930ad2 0x94c04d817d0af9 0x15c204417d8aee) (w 0x141ae82a1082a 0xa6c2d740578502 0x11842818707087a 0x1a1c1ea815508b6)) (q (w 0x2ec2ce85cf0a26 0x174410684cf09aa 0x25c04f83210cc2 0x19cc2af80570b1e) (w 0x556064809302fa 0x15c0aa812b0b1d 0x24c0be86730abe 0xd7c36c40578192))))) (q (q (q (q (w 0x163c12286c7097e 0x4c408b812b0196 0x33c10980570afa 0x164c00c81cd02fa) (w 0x15e0d285950ad2 0x157c33f85c70cdd 0x64411c82930422 0x32e2bb82530316)) (q (w 0x163406585f50b19 0x1c0c6841482ab 0x4ac2c785850542 0x141408155022e) (w 0x46c017845e82ab 0x99413381570262 0x167425784830d0e 0x10fc03584bf0982))) (q (q (w 0x84c2af81550afa 0x32c339809f012e 0x15c2c681a1017e 0x164c00c81cd0192) (w 0x69404985950ad2 0x15e1b58670805f 0x18d42bb80d90abd 0x164c01780190346)) (q (w 0x1fc20b40978ad2 0x32e08883e680ff 0x36621684bb0b4d 0x190a088c43f0b4d) (w 0xdac350413187d2 0x17c418f842682ab 0x110c2d341578a3a 0xac20bec3dd019e)))) (q (q (q (w 0x8542f14191824a 0xaac08c82048343 0x13ca08cc4db0552 0x69638f844b06ce) (w 0x17f20e4c4df09f5 0xea20f5c20303e6 0x2742e041ef85e2 0x110c209814683fb)) (q (w 0xbcc1d54147858e 0x1012101c3eb03a6 0x8160ff842d0a6a 0x51a08cc1e10231) (w 0x1a920a3c3dd02e6 0x30c196420d86d6 0x65401b40c38636 0x8461ce8500806f))) (q (q (w 0x8a602183c50379 0xf8c116840f0b4d 0x8ca12fc0cf02d6 0x97a04fc171013e) (w 0x33c214853d0bd2 0xa4e0af868684bf 0x4c214dc43f0a85 0xa9e2e7861702de)) (q (w 0x101421e838500e5 0xf8c1ea85a70896 0x14e423e85330b9e 0x11642224073884e) (w 0x3e407542ad84ce 0x169c223808106a2 0x914133810b0556 0x171426285b30b9e))))))))) (q (q (q (q (q (q (q (q (w 0x107c298853d0a66 0x8a040c43f0436 0x8e11e82350832 0x14a2075c1fb02d9) (w 0x16cc08c40f987c6 0x42e29985cf0a7a 0xaba08cc0390e69 0x95c0df42b18402)) (q (w 0x8040c842c78086 0x15e092805685b7 0x178c0bc83df091d 0x197216ec5e90c2e) (w 0xc4a05dc0bb023a 0x434155411d85f2 0xbce04e86e4821b 0x18940e7835109ed))) (q (q (w 0x14cc2e7843f088a 0x5dc04c857e85ef 0x173c34385b50936 0xbe629e85330bd2) (w 0xc4e33884790a7d 0x9740ad839f0d09 0x17ec1dd833b0686 0x19e218dc39d0bfe)) (q (w 0x43403643218686 0x4360af864080db 0xc9620f84d70b31 0x1664196c15709a1) (w 0x2b605682fe8663 0x30a17fc39d0835 0x73437a40c3859a 0xd1e0d680968677)))) (q (q (q (w 0x10fc1a8c29d0af9 0xd5621f85a286a7 0x196a1aec5c30551 0xb34195437f8796) (w 0xafc0e4830e8657 0x1b412241c985d6 0x14c429e85c50b66 0x33c21384ef0c92)) (q (w 0x824030406d8426 0x91612680b08413 0x163a15fc0bf0651 0xb341dc42eb867a) (w 0xca61f782c0861f 0x163a0a2c1450b1d 0xd042c743338666 0x50e0a1858e867b))) (q (q (w 0x163a1a0c3770b1d 0xc442c7437786f2 0xcfe19f858e8623 0x163a19ac3350b1d) (w 0xdc42c7414b8296 0xdce1b9858e86e3 0x163a09dc13b0b1d 0x5342c74137826e)) (q (w 0x5260a4858e829b 0x163a1bcc3930b1d 0xe442c74385871e 0x53e1c1814e871f) (w 0xd2a1a4c3830691 0xe0c1a2434b8706 0x30e19c80c2868b 0xab21c1c43f0d9d))))) (q (q (q (q (w 0xf0433a42ad887e 0xe4e19e84348723 0x9221d4c5f70d89 0x10fc0aa43cf849e) (w 0xd6e1ad841a82ab 0x7ec0b586eb02a5 0xf9e190870082a7 0x164a040c0810c59)) (q (w 0x131c01a43eb8726 0x1242a3853e8813 0x105e1448514882b 0x10520a9c09d02a5) (w 0xba220ac16b03f6 0xa5c2af443586e2 0x16bc1cd807e8873 0x13cc01084dd05ce))) (q (q (w 0xccc167407f819e 0x3cc2bb42e785d6 0x99a079c093013a 0x24032815101ce) (w 0x1c8c101800f0382 0x16e434881d103a6 0x12dc262846d095a 0x110c24582150962)) (q (w 0xcf421b40e782e6 0xe6e134859482a3 0x1a21bc43f0bb5 0x93430680ad0c26) (w 0x572056c21f04e6 0x362139c5950516 0x4942af40d9883e 0x11441808434888f)))) (q (q (q (w 0x116605f858c886b 0xf842ca445f8cba 0x119e085862c88c3 0x182230c27b08c1) (w 0x1aca09dc13b029a 0xf7437344758db6 0x164423cc2010d82 0x11440eb80f08907)) (q (w 0x120c2ca84610736 0x26c2b481970332 0x164c13d829d0b02 0xdc437382ae81e3) (w 0x11841cd845107a2 0x8d412a85570b2a 0x1604100821f01e2 0x26c2b4827b053a))) (q (q (w 0x26c2b484790b26 0x75e2c9829d0b02 0x2fc2de83370b19 0x24c2188659073a) (w 0x8ec17a855f0242 0x9ec11a82550aae 0x26c2b48201043e 0x3c40eb85910776)) (q (w 0x26e2c9829d0b02 0x3c614e84670b01 0x1040a7830500f1 0x76410085690b76) (w 0x9c42ef858703aa 0xdc41ac81250a1e 0x1184134845106be 0x18dc07b80f10b2a)))))) (q (q (q (q (q (w 0x18b429d8513083e 0x87c14e85810136 0x6140ee414f84f6 0x80423a847704de) (w 0xaac154811703da 0x157c002805305ea 0x18b429e85b3029e 0xa8431b829d0b02)) (q (w 0x26e04d827b039a 0x161c1f580570abd 0x94c1e6855700f6 0x15a4017818b0b92) (w 0x110429685930d82 0x144c2a785b30b22 0x15f421f84450a9a 0x1b5c2be40578136))) (q (q (w 0x1a0a7c09b00f7 0x61614382450c16 0x18ac0a6802b023d 0x76c15b802b8866) (w 0x88c20b82350abe 0x15440c285570b22 0x53c2c9824f050e 0x161a0eac0570b02)) (q (w 0x2fc019858d08aa 0x121a066c0cd01a6 0x15a408b80cd03ee 0x8f404986530dba) (w 0x155c0ea8007032e 0x164c1278551030a 0x15c2c08287029e 0x26c2be843f0b22)))) (q (q (q (w 0x33612785fa80af 0x160408bc2010c89 0x75604d857d019a 0x15c0ea86e30ad1) (w 0x8841bf800680af 0x164a0ebc4190446 0x116a02bc057029e 0x5d423d845d012a)) (q (w 0x107c331865f02ca 0x18840798026812b 0x160418680950ad2 0x11c428986c5071a) (w 0x14f429d85c50b66 0x155c09184290a62 0x4040c24027883e 0x16cc3628581049a))) (q (q (w 0x5d620f84270a7a 0x118c283867f0701 0x76620f86630436 0x7642dc802707a5) (w 0x171428983070712 0x10a4298853b0a72 0x107c0ba85570246 0x86c33f40278b2a)) (q (w 0xea42c041db8b8a 0x10cc2c3824f0ce2 0x16020fbc1230ad6 0x1334219824f0d8a) (w 0x76e0fb858d03b6 0x40430680b1000d 0x76c2ab81f784aa 0x26c2be80270b26))))) (q (q (q (q (w 0xd7c1a683f10b22 0x157c14a845106e2 0x16541fa82e90346 0xa540fb402780ae) (w 0x1ae435e41db8b2a 0xd1c10741f78dba 0x7dc2c085b10396 0x26c0cb823d003a)) (q (w 0x760808593052a 0x1c11183b70835 0x11441ab8101003a 0x155c1fa82e9052a) (w 0x80439f811e803b 0x93c12985810ad2 0x76c2ab8027003a 0xa5422883710b26))) (q (q (w 0x15c2ca83f505d2 0x102407980d2803b 0x1b5404a80170ad2 0x160418681d907a6) (w 0x1b14183838d0712 0x16cc23886170a26 0x14f4299853b0b8a 0x48c212850f0a62)) (q (w 0x7420f81750aae 0x68c1af83710abe 0x1644174834d08a2 0x165414a83f107ea) (w 0x7604d857d00ae 0x53c2ca40278e82 0x1b5c2ca4027804e 0x26c08b857c80af)))) (q (q (q (w 0xfac2238588812b 0xbc1298557008a 0x165421f80950ad2 0x7401385930e82) (w 0x157a017c09b0afa 0x164435c81350056 0x155c329856903aa 0x93c36e8551030a)) (q (w 0x16540178581050e 0x9c2c9801d0e82 0x7140cc85be804f 0x9c1e887410b2a) (w 0x7c418183b48057 0xf440f281c5073a 0xbe143806f004e 0x160401781990389))) (q (q (w 0x9c04d857d0102 0x1652015c02b0b26 0x9c1e8802b0e82 0xae37985ac804f) (w 0x14cc2e781810b2a 0x107c0138573084a 0x1654013802a805f 0x14cc2e781810057)) (q (w 0x98c2c0841f084a 0x1be01385730aae 0x165411e815f01b1 0x25605584ff04a2) (w 0x157c04a83310ad1 0xcb4205409587be 0x26c0ae85688137 0xbc2c08095024a))))))) (q (q (q (q (q (q (w 0x1644013857300de 0x3c16b81c8805f 0x6dc1d5840500d2 0x185c1ef816f03f6) (w 0x14f42998525094e 0x10d42ca400f82ae 0x3e007842680d3 0x1be07180e50b5d)) (q (w 0x15cc1ef86d700d1 0xbe2c8802f004e 0x9c2c0873306b9 0x1a4145805680d3) (w 0x1644013857307be 0xc942b9402f805e 0xbc2be874f004e 0xd1c0ae8556805f))) (q (q (w 0x49436f852680af 0x147c2af833d0b0e 0x15cc0ff850b0ae2 0x14da034c593004e) (w 0x12422b8065043a 0xeac0b0816d036e 0x128c0e98203063e 0x13442e284a90c2e)) (q (w 0x5bc1ef84cd099e 0x9c2b981ff0d82 0x15c2b480690aae 0xe5c15384ce80af) (w 0x1432032c3470ad2 0x15c41f58603091a 0x157c032855704aa 0x15c13f827d0b2a)))) (q (q (q (w 0x164c013857307be 0x7fc0c8843880af 0x165437a80270ae6 0x148c2d985cf0302) (w 0x180c2c385270a56 0x9c2b98571067a 0xbc02b857d0b26 0x11f42b040658b22)) (q (w 0x1a60ff82af09a6 0x13204ac2eb0cf1 0x2bc09381210236 0x80c1d581c1057a) (w 0x12a430b81d103a6 0x2542c386e10942 0x15f40ff83df00d2 0x9c2b9816f00ae))) (q (q (w 0x164c1a385690b22 0x1360328557005e 0x19c16980b90179 0x5940e082bd07fe) (w 0x80c18f83ab01ea 0x185c29281d103a6 0x128425184fd0952 0x1240b783df093e)) (q (w 0x1262c3859102de 0x12402bc6350ad1 0xcf42ab80270ae6 0x164c1e7858d0a5e) (w 0x1260268581005e 0x164c02481fb00ad 0x1260138573005e 0x161c02483090be5))))) (q (q (q (q (w 0x16041a9859107be 0xf040138573009a 0x1342c0824f0866 0x16041a8802f0b26) (w 0xa2c015402f809a 0x1342c0802f0b2a 0xbe1a0844c8057 0x1261b8834105d1)) (q (w 0x8a405281a9000d 0xe740c9825106fe 0xac0668592809b 0x18340f3800680af) (w 0xac2fd859280cb 0xb9c17585ee80cf 0x12cc26982ae80d3 0x9c39985870612))) (q (q (w 0x1a403382550aae 0xac2c986e30bfe 0x133204dc0570b02 0x1ccc16482af0646) (w 0x19c12a8557004e 0x160437185ff00d2 0x26c328858d00ae 0xaba055c5930056)) (q (w 0x2ac1dc819f00ea 0x26c328858d017e 0xe741dd85ff00d2 0x1b8c03382550aae) (w 0x164c02b85810e66 0xd7202bc02b004e 0x7c2033c57303f6 0x6c41fe815f07a2)))) (q (q (q (w 0x14f429c84a708fa 0xd2c327842d033e 0x14240f840758846 0x108c1a283bd02b6) (w 0x14e423e81ad073a 0x9c2b981fb085a 0x165204dc0570056 0x101407c83d10b5a)) (q (w 0x1d419c85870612 0x10b429c847d0136 0x15cc0fd80670b02 0x1d602b802b004e) (w 0x45415182730695 0x1b4c25a832f03ae 0xfe417484410632 0xbf402b8423004e))) (q (q (w 0x8441ce83bf0766 0xac03a85690326 0xd2402683448137 0xac03a85690136) (w 0x157a03ac0570846 0xa242be859502aa 0x160430580ad0516 0x6240ce8067000e)) (q (w 0xb7c02683b30ad2 0xb3c1a4841d077a 0x26e1ce84230b1a 0x192055c43f09e9) (w 0x2ac2ca828b0c26 0x1604056824d0afa 0x8aa032c57300ce 0xae408c82d903da)))))) (q (q (q (q (q (w 0x8441d9830b07a2 0x15a40c983bf04a2 0x161c1a5830900ca 0x1d4164809b059a) (w 0xac1ce8423004e 0xe54202406580ae 0x14e42c0847d0496 0xc2c00d842d040a)) (q (w 0xefc1d982d10612 0x64c10883d1073a 0xcac091845e80cf 0x1c36d808b0abe) (w 0x1d604985570352 0x1d40de82e10375 0x1341df83b30472 0x64c1ce837f03ae))) (q (q (w 0x160439986cc80eb 0x1342ab80750496 0x9c2b980670b0e 0x13603280570056) (w 0x19612684eb0b01 0xa5c2c086770abd 0x9c2b981fb0516 0x19e02b804d0ad2)) (q (w 0x14e403ac47d07f9 0x19c22783d1085a 0x15a4013857303f6 0xd42033c057009a) (w 0x165404dc3e30dae 0x9c2b9805700ce 0x194290807a8157 0x2ac2c086cd0aae)))) (q (q (q (w 0x19c2ca83e303f6 0x15cc02b804d0ad2 0x1d42a54065804e 0xf8c032855f041a) (w 0x15a40fd80670b2a 0x1360138573009a 0x18041c2827f0225 0x10d2032c371086a)) (q (w 0x15f2033c5810516 0x15cc1f186d701e2 0xba03ac057004e 0x165403282e907de) (w 0x13419a855f00ea 0x42c2c0402f8056 0x173c0c0857d015a 0x1082032c4250a66))) (q (q (w 0x1ccc024844d07a2 0x9c21a828b0b02 0x1942ca407b809a 0xbc2c6841d00f6) (w 0x157c01580270ae6 0x1d42af402b80ae 0x16543688066805f 0x157c0158557005e)) (q (w 0x13402b80270ae6 0x3dc07f86308057 0x173c0c08350805f 0x15ca032c4250a66) (w 0xbc2ca80270136 0x19e02b804d0056 0x10b403984530a65 0x19c2c087330cfa))))) (q (q (q (q (w 0x9c2b983e301ee 0x134015802f0b2a 0x50c030402780ae 0xbe03685768057) (w 0x54119404d804e 0x1d0c22b4017802e 0xe94225809905de 0x10f430b85cf0c92)) (q (w 0x14cc207840d0876 0x5ec06784270b4e 0x15e1ee817d02d2 0x1772030c0cf0d1d) (w 0xe741d7406788d6 0x1d60ca837e80e7 0x1ee1d081a9061d 0x18dc150813d08ed))) (q (q (w 0x52430d409b8146 0xf741b5844a8157 0x2b62c8855f0b2a 0x2be07280e10bf9) (w 0x189a05cc35f0709 0xf1403d40bd8776 0x86400b82f080f7 0x8b439386bf042e)) (q (w 0x3360af8072802f 0x136c20383d509e5 0x107c2d240d983c2 0x3be10e80ee81cb) (w 0x3c621d843d09e5 0x1192079c3d107f5 0x185c00b40f9893a 0x42e096858a802f)))) (q (q (q (w 0x44e21e83610d41 0xe0208ac1230a1d 0x48c08a851706c6 0x5e41d541158a0a) (w 0x11441be83ac822f 0xae09b802a8233 0x15fc20781770459 0x1aa208dc1a5088a)) (q (w 0x15ca08fc2b7053e 0x4e408f4121851e 0x9d42b9411f84ae 0x49e3148572824b) (w 0x1462096c70b07cd 0x16840c781bf0036 0x6e1e48259040e 0xe6209ac3330861))) (q (q (w 0x25c2a9413786ce 0x5260c785728287 0x53e0fe809d09c1 0x17fa0abc3e30bb1) (w 0x63c163406980d2 0x4042b9415d8796 0x58630885728203 0xb6a0b6c2950ae5)) (q (w 0x173c06c417586f6 0x14f429985e901b3 0x5f6252838a82f7 0x70a0c2c0270aed) (w 0x21406e4189849a 0x7742b9408581b6 0xfb42bf80f081b7 0x3c617c842681bb)))))))) (q (q (q (q (q (q (q (w 0x7e2066c0cd0459 0xa042b9418f805a 0x64e14685728323 0x15ca0cac20b0ae5) (w 0x66c2b9418b8316 0x6360c68572832f 0x15ca0ccc3f10ae5 0x77c2b9419b83ca)) (q (w 0x6961f985728347 0x15ca0d8c2070ae5 0x73402c405580aa 0x14e029857280b3) (w 0x15ca0dbc6230ae5 0xec2b94005800a 0xf601e85728077 0x15ca0dec4910ae5))) (q (q (w 0x73400c4045808a 0x5fe0bf85728033 0x15ca0e1c3b10ae5 0x73439941d58412) (w 0x2c60588572839b 0x15ca00ec01d0ae5 0x6c2b9409b8136 0x5760ae85728037)) (q (w 0x15020c4c1890ae5 0x37438341d78b66 0x37608d871f0afe 0x133c019859d002d) (w 0x4ac10082b107b2 0xc041fb401782e6 0x58c10b86408237 0x11fc29f86b683b3)))) (q (q (q (w 0x1ec061800683b7 0x52e0a581888187 0xb8a0aec1b102b9 0x62618a836f05da) (w 0x59c1b780e90001 0x189417b81cf02ee 0x173c29e85e90b6e 0x11f407940018a66)) (q (w 0x159c2b140e98a72 0x15f2079c2a504ae 0x5142af41678916 0x5de0bd842c828b) (w 0x12e0fd816b0095 0x1a8a06cc59d01b1 0x69a0bdc1fb07c6 0x173c1a783d503c6))) (q (q (w 0x80415784cf0b3a 0x85421f8156834f 0x9602a802482af 0xb920eec0050abd) (w 0x1ad423241df8586 0x5f4186803483c3 0x116c282811508e6 0x14ec28981690b06)) (q (w 0xbcc05b81fd0176 0x11c409180d3001a 0x14f42f482130462 0x64c2af400d8c5a) (w 0xfc042805e806b 0x21609e863680bf 0x2de0ea818d01b5 0x18dc135826d00a1))))) (q (q (q (q (w 0x15ba028c0a9010a 0x1a02ec57b00ba 0x146113822500a2 0x2162c9804d0b01) (w 0x99413381c1015d 0x2ac19a80c4815f 0x3161ba855e8177 0x34e2af81930209)) (q (w 0x21206dc1090abd 0x11a42af4085854a 0x5cc0a385950366 0x9c2bb81430402) (w 0x1644064804d068e 0xf5c01c8024809b 0x140af82b9000e 0x190c1d280ad0136))) (q (q (w 0x10fc30b85cf0afa 0xfec2f98523081a 0x16442ca81c50612 0x51c2b4825d0726) (w 0x1342ab85910882 0x962c980270aee 0x12423e85ed06f1 0x8042ee84b70156)) (q (w 0xcf41c9825d0ad2 0x9742a240ab8b22 0x2ac056c1750ad2 0x2b42c941098b26) (w 0x4241e8844d0092 0x942ca81b30abe 0x9c2bb804d0aae 0x941908586804b)))) (q (q (q (w 0x962c9804d0aae 0x57c0c584ef0aed 0x7b41ae40498372 0x119c2ca40498092) (w 0x114058855f02da 0x16540808576808b 0x5fc2be808100da 0x2d40994081800e)) (q (w 0x17140c380610abe 0x15dc31685310a7a 0x116024819f008a 0x1b42bb818b0149) (w 0x6a4022800700c3 0x18404040458092 0xba01cc0450072 0x1644012803904a2))) (q (q (w 0x15da017c04d0aae 0x164401380398d62 0xbc2b48025008b 0xbe31f8184804b) (w 0x148a024c0250b22 0x1361ef85270a36 0x544026860f0b0d 0xd1c1e1855704ba)) (q (w 0x6140bc81470ad2 0x164402485930b2a 0x5c00c404d804a 0x12401285910aae) (w 0x14ac16e8522802f 0x5c19085870a4e 0x164c0c280250b22 0xf7c05540178092)))))) (q (q (q (q (q (w 0x13400b8185004a 0x662c880490b26 0x39c07f86330af9 0x155c04b81530abe) (w 0x5c04a85870032 0xa940e6804d030a 0x1644024859307be 0x7343824017804a)) (q (w 0xd0c2c38309054a 0xd1c2ab824107c6 0x150200cc0170846 0x9600c8569099e) (w 0xf1c30286ad0aed 0x155c0d381848093 0x5c012859d0092 0x14aa012c0190ad2))) (q (q (w 0x942c3817b03ae 0x1a3200cc0190ad2 0x464142857d042a 0x6142ca80170abe) (w 0x199c2c340198032 0x6423481750aae 0xa940e6801702d6 0x1c2c2ab4019830a)) (q (w 0x642b48025868e 0x9200cc423002e 0x133a012c0170846 0x1a024c2db01b2) (w 0x13a026c09b000a 0x5c40b1835f0216 0x124c289844d0afa 0x6640de8469013a)))) (q (q (q (w 0x165427284cf09aa 0x5c09581a70562 0x80400c80270aee 0x332027c0250ad2) (w 0x191426783d10b3a 0x18610982010d82 0xec030804d0af9 0x1654024855f0776)) (q (w 0x5c02785570636 0x9c2bb80250ad2 0xd6c081403b8032 0x65c02a842f007a) (w 0x644028800707ae 0x16da002c09b000a 0x1cc0af84b3096e 0x15f421f868107a2))) (q (q (w 0xec2c38309000a 0xc6c2ca80490abe 0x13c2ab83bb073a 0x15dc01285690402) (w 0x1600b8019004e 0x1a200cc12d002d 0x108c0028017068e 0x214002c0190aae)) (q (w 0x28404c85ae802f 0x96015855e8033 0xae06784c30c39 0xee063808d011d) (w 0x160201ec25b0725 0x1c408e4017802e 0x1360f481588093 0x5a00ec3d10039))))) (q (q (q (q (w 0x8541c1404f824e 0x1860ed80fc80a3 0x157a036c0ed0abd 0x28c2af4071814e) (w 0x206144855e80e7 0x157a042c2910abd 0x4fc2af408d84ee 0x25e0a0855e811f)) (q (w 0x157a04cc0a90abd 0x14c2af405580aa 0x26e1b9855e80a7 0x157a050c3770abd) (w 0x41c2af40a3820a 0x29e081855e814b 0x2ca02cc0f700b1 0x12406d40a981ee))) (q (q (w 0x2ae18880788093 0x104188805300f1 0x19e0b9806680f3 0x2b60b9863d0e45) (w 0x2e00a800b0c31 0xada00ac0530149 0xada052c257011e 0x18aa058c1450102)) (q (w 0x147435f403f807e 0x153c2a485e90167 0x2ce2d580b2818f 0x36a061c1df0185) (w 0xba204cc0550132 0x53437740c5818a 0x39e0ca862a819b 0x173412340ed856e)))) (q (q (q (w 0x107c05f842b01ef 0x3f60db82b6817f 0x2da080c121023d 0x3b2001c0030396) (w 0x2de01a808f04b6 0x204bc0970c55 0x10a408883ed07b6 0xf8c0784001819e)) (q (w 0x3c61aa855481db 0x155c00b80b70b25 0x15a42ce85dc816f 0x1ae2c6806b097e) (w 0x2e403341038b22 0x40e08185768173 0x164c2b483330171 0x16441ee81030b22))) (q (q (w 0x165400b81450aee 0x62205bc027016e 0x12042dc82d501ea 0x12e425b86f109fa) (w 0x19c0fd80ad0962 0x15a42c3858d0d5a 0x33c00b85570cda 0x16441f485770426)) (q (w 0x19c190855680cf 0x161a033c0b70b2a 0x12dc23685690dda 0x2e62c881790bc6) (w 0x45c0c781c90801 0xb442b481fb01d6 0x11b42dc847d0172 0x5e41f485e3096e))))))) (q (q (q (q (q (q (w 0x19c1098591016e 0x9c2c985950aee 0x1bc060808280cf 0x6415e87430b1a) (w 0xd942be85870cda 0xa742ab863b0822 0x2b41e981650356 0x5c1ee83a70d12)) (q (w 0x12dc2dc81730426 0x15dc2c885dd0962 0x7ac01686f08033 0x125432f866308f6) (w 0x6ac14e83650afa 0x33c1ee868907a6 0x171425b85b902e6 0x164400c85dd0962))) (q (q (w 0x16542b48577002e 0x662c9802700ce 0xb614e82c50cfd 0x642c880390ad1) (w 0x2c412680f08073 0xa7420f829f036e 0x6400b85910072 0x11602280188073)) (q (w 0x164402280570ac5 0x155201cc0190072 0xe414e814b0d16 0xe600c80170b22) (w 0x155c0a586b10af5 0x5c2c880390ade 0x107c00740398032 0x3e2c880390032)))) (q (q (q (w 0x3c14e83550ac9 0x6420f80170b22 0x12c0e380ae801f 0x110c26484ab04ca) (w 0xe61ef816f0166 0x11a007c00f0b29 0x18ac0a6829d0e7a 0x14cc2c883dd002e)) (q (w 0x3c064841f084e 0x1b5c2b2400f8032 0x164400b83dd053a 0x1592007c019001e) (w 0x165200cc5a9053a 0xd7c069400f801e 0x112404980df01f6 0x12bc2e785d704ce))) (q (q (w 0x164a022c43f0b3a 0x19fa023c05f067a 0x15dc1098045097e 0x18ac0a6802707ba) (w 0x1a1a022c29d0afa 0x614016817909ce 0x9240238556805b 0x11e12c862b029a)) (q (w 0x1632016c02d0b19 0x11c12c8249008a 0x9641248047005a 0x164400b800f0b26) (w 0x13407080f8801f 0xb613282670382 0x164420f83550af9 0x165400b829d001e))))) (q (q (q (q (w 0x15a43578184801f 0x3c1598434808b 0x46c1414047802e 0x5404380da8097) (w 0x13619d800e802b 0x15b42bb82130071 0x65202bc5910afa 0x53402382b7009a)) (q (w 0x155a026c0170c56 0x1644124803d00d6 0x15dc02b8017008e 0x9e404281210516) (w 0x18ac031800f009a 0x86c022403d802e 0x13401e82790afa 0xf62c8800f002e))) (q (q (w 0x164a022c0cd0c55 0x114090802f0a8a 0x3c023803d0b22 0x11f403b400f802e) (w 0xdac072402f8a72 0x3604e800c807b 0x1642022c31909e1 0xbc21540478c7e)) (q (w 0x1363438576805f 0xcea02bc097056d 0x15b202fc017010a 0x12f2033c25704b6) (w 0x12c426485c5005a 0x5e411684430166 0x5c3158063042a 0x15dc02f859107be)))) (q (q (q (w 0x12e13c804a805b 0xb600b802d0afa 0x4c2035c7210ad1 0x12dc2d585b90a92) (w 0x15dc0bc8597009a 0x5c390802d0b22 0xa740ab857c809b 0x5e400b804d0ade)) (q (w 0xb601685910aee 0x17c2cb859100a2 0x13600b83510aee 0x165421f848d0d01) (w 0xa742be83df03f6 0x5c007804d0c76 0x13602f802d0b22 0x1740e086630011))) (q (q (w 0x16e40e981d10406 0x12dc25585c508da 0x15740d080b30962 0xf7c0d68179019e) (w 0x17c026805103f6 0xd442c88577005a 0x1b2401c4009802e 0x5e410980b30956)) (q (w 0x12c00b403987be 0x12c01c857c8097 0xb42c885770012 0x31c1068594805b) (w 0x2401683df02f2 0x11c00785910aee 0x60414e85748013 0xb621385330b9e)))))) (q (q (q (q (q (w 0x2601380090aed 0x29201cc595047e 0x3f2023c0350362 0x484033829f0272) (w 0x16ba025c009002e 0x99c1e9816501c6 0x13142dc82bb057a 0x12c425b80ad0886)) (q (w 0x15f42c38167069a 0x18ec10983d107c2 0x5cc2c9844f053a 0xe42c885770096) (w 0x12e00b80090242 0x5c00481010ad1 0x12c2bb85910d62 0x15a439085928097))) (q (q (w 0x2b40088536809b 0x12c425c85c508de 0x18ac109861f00c6 0x113c1e8804f06be) (w 0x19cc02685570246 0x3c2c88577019e 0x2400b81210072 0x342ab40118096)) (q (w 0x3600785910aee 0x19a4209821703dd 0x1cbc0da82310052 0x14cc2f484710c2e) (w 0x7d40b981230a7a 0x342bb85570ce6 0x3c2c8804b0022 0x16b2006c5950072)))) (q (q (q (w 0x4600b8009003a 0x165200ec0e700ad 0x156a006c00d0022 0x46033855304b2) (w 0x4400ec0350039 0x173c26580188023 0x3cc06784270a66 0x155c006801704ae)) (q (w 0x7400b80090022 0x161a008c009002e 0x11f42c9860f00ee 0x16441ee844b0a96) (w 0x15a4006800f06d6 0x3a00cc0110aae 0x640068591007a 0x51c00640118022))) (q (q (w 0x462bb80110b22 0x37c2f486a7014d 0x14c2d482ad0a9e 0x18ac15a857d0426) (w 0xf7400cc035053a 0x2400b8591001a 0x260048017003a 0xdac1ee843706a1)) (q (w 0x3c2c88009013a 0x15dc008800d002e 0x36029862a8013 0x1a004c0270011) (w 0x36c051805500da 0x22007c017006a 0x14140be40118746 0xb2c23f84d90252))))) (q (q (q (w 0x95c01f81be8053 0x241df81490362 0xf60d280088073 0x2201fc2c30011) (w 0x60c004404b833a 0x13e1d98008809b 0x22028c39f0011 0xdc00440558c26)) (q (w 0x15e1608008806f 0x2202ec3bb0011 0x16fc004405f835e 0x19e28c800880c7) (w 0x22036c64f0011 0x6ec004406f877a 0x20e17d800880ef 0x22011c0230011))) (q (q (w 0x8440044087873a 0x2761df8008812f 0x22051c5ef0011 0xca400440a58bf6) (w 0x1d603a8008814f 0x1fa056c31b0011 0xbfc00440118022 0x2be096800880ff)) (q (w 0x22034c0690011 0x70c00440b1817a 0x2de0b080088167 0x2200dc01b0011) (w 0x52400440b982ba 0x3060cb8008817b 0x25a004c0c30011 0x9781d2)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,37783396407401002798784540),(1,56826376471878199004930092),(2,2039873),(4,118210990252185),(5,1477234008990588933),(6,106112334790684),(7,66497819890759282477858844),(8,68627642566643616093758425968094232580),(10,36557583422797449802879177699969302556),(11,192),(12,58337496654722460820013084),(13,1121506271331426348),(14,106115220471836),(15,13423386765),(16,1788098380413870100),(17,8560190073493148573860),(18,10805313564),(19,181),(20,871539107281233675970452635673),(21,29058572326),(22,58337312187288874912219181),(23,545000433346420809),(24,12101501001654193168401),(26,106115556016156),(27,8560158546095726796933),(28,106114214731820),(29,124259176530071),(30,15906480172),(31,13490495621),(34,120410953293974),(35,869287647083069468),(36,66498631718650705507155996),(37,12148056197),(38,11342749859),(39,127558517031076),(40,1139538262496673955),(41,79724055724060),(42,103366442524835),(43,15839371465),(44,918811848412078109),(46,2040041),(47,136903560593576),(48,54500092295166055078777023647128453136),(49,16712040612),(50,869263455680380973),(51,136902620774532),(52,16711483488),(53,16711688232),(54,14430052518),(55,1908937),(56,99515802738716),(57,84122639949852),(58,124258304204933),(59,13288939686),(60,497705094764506066768378560540),(61,118210990252195),(63,1720498),(64,106115557138460),(65,16980443341),(66,139101174472732),(67,227),(70,106115557187612),(71,106113677860892),(72,990912328639078547),(74,16711753824),(75,207269284577360),(76,66497856775236381344890908),(77,121510732496924),(78,1908905),(79,1387137825039917061),(80,121509792972828),(81,136902621053096),(82,2039992),(83,16980222153),(84,810729856341934109),(85,60755016410204726159802464),(86,16980582553),(87,2039961),(88,16712040644),(89,129755526799404),(91,16980123692),(92,905329639316201516),(93,7932928706945544781920),(94,11342749740),(95,544983387023392793),(96,11074052140),(98,139103053643804),(101,170430678081567),(104,10330613552982870114321),(108,1878069767647338525),(109,8117414157133011845148),(110,7708078258234345492009861253316612),(118,4612231018857042911261),(119,1396180758221201427),(123,1697921934060470294),(127,139103052759068),(134,90717829898290),(136,563016481794523195),(137,563016481794433115),(146,106115557187628),(154,136904768675936),(155,1711436586065600589),(156,12953329817),(157,12953329760),(162,106113677393948),(167,3579060192606708539417),(169,2693463350283608498201),(170,4612231018859995815965),(173,1044959371652825253),(187,563016477431898141),(205,8707709976288884260908),(209,8707709976289287110700),(216,106114751733804),(231,13909408013969573388314),(236,66524010586147),(238,102815276302364),(240,14611478684370238513182),(254,10330613578273516658713),(303,563016477431930921),(329,20670881845),(332,16980082716),(333,208923115102267),(351,12618104422856248573977),(393,29319845655365578500866073),(403,12618104419006816624659),(415,119310501748832),(424,1581114),(436,1540278906820018201),(438,202326045106249),(440,139103053766752),(450,120960775880800),(455,120960239009888),(456,136902688121013),(490,25502392427),(498,66524010487827),(513,202316649668656),(522,29319144665570633075466265),(556,14361501719),(568,3547417),(574,3481969),(576,3514697),(587,162730875363336),(588,3350817),(595,3547433),(620,3252551),(638,3383639),(647,544988887400390688),(649,3514721),(671,12101501001654193168409),(684,124259512311955),(725,3449141),(738,3383607),(743,3416445),(747,169328750534676),(752,544964695325777961),(756,3547445),(786,208915598639163),(789,1581200),(790,3080313),(796,1261061224058265608),(804,66524010659860),(805,8120606740),(808,16711868617),(825,83566440718357),(826,136904768495797),(831,170430141186073),(835,20669964324),(846,25233924183),(852,106114751733918),(853,66524010618921),(854,169328347815977),(899,14611532742964030554209),(906,1512808670923533189124),(907,227054990016537),(908,238050106294297),(912,16711688361)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2376014,get4 s2376014 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2376014 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (w 0x1c1c008800b0041 0x2e09b83d503b2 0x25a002c0050b01 0x1aac2b74011821a) (w 0x7e00f819a8043 0x25e1af86250af9 0x2f40d8801f0165 0x1ec14e81ca803f)) (q (w 0x2f40d8801f0346 0x67c05a80f680f7 0x11603680450c5a 0xba4022802f0b0d) (w 0x84c03d83d1007a 0x19fc2ab402f80ca 0x7a022c58d0172 0x116022858706da))) (q (q (w 0xc9c0cf82c900ed 0x192400980dd01de 0x11f402286870226 0x171427e85e90b9e) (w 0x14c429e85330a72 0x107c017858d0d3a 0x15f2017c5770426 0x11601a812502aa)) (q (w 0x1f404681cf0af9 0x8b400980dd07ca 0x14f429985e90b9e 0x11421481130c92) (w 0x16542bb802f0426 0x7cc2014013883e 0x4ba017c03100c2 0x136424c81e100b6)))) (q (q (q (w 0xbe01782cb09c6 0xae036819f0055 0xda406583170e29 0x67c1dc82c9057e) (w 0x27c22c80bf01a2 0xc62c68213010e 0x23c01a800d01b5 0x1c0ee857c801b)) (q (w 0x3404980730bae 0x3604780350132 0x155c006829d012d 0x5dc12f802b0062) (w 0x17a429884fd0b8a 0x14cc2e7853d08e2 0x15dc0378569084e 0xa2006c013083e))) (q (q (w 0xcc29f8639092e 0x77400740298612 0x15f421f800a801f 0x3c03980068017) (w 0xd8404c800b03ba 0x2e0bb825f06be 0x143c1c3810f005d 0xa42ab808f0016)) (q (w 0x97c0bb8035054a 0x129c23885e90a62 0x120429985cf0a7a 0x14e423e853b0a26) (w 0x1c62007c309084e 0x18941a840298426 0xa42ab808f0016 0x12040068587001e))))) (q (q (q (q (w 0x14ec01a85e90b9e 0x5dc298853d0a66 0x107c2b4825f084e 0x13a005c0130aee) (w 0xf402b400d8182 0x2e0058594801f 0x1fa009c29f0075 0x35c05480890116)) (q (w 0x1d400480430026 0xa62004c139010e 0x95c0044013810a 0x19cc32440098026) (w 0x42004c0130012 0x242c3842b0612 0x3142284009883e 0x15a2008c0a7010a))) (q (q (w 0x2410980138bc2 0x2c05b85770426 0x262c98017004e 0x2e0d880790c55) (w 0x15f2014c1110ae9 0xf8c01480018002 0x107c2ca829d0016 0x2e00b8009004a)) (q (w 0xc174809b0029 0xa7c315803d00a6 0xa740128035003e 0xb42bd40038012) (w 0x165414e8000802b 0x2c20f8003002a 0x67c12140018012 0x24c05d82cf00ee)))) (q (q (q (w 0x14f42e285e9045e 0x54109842b0a62 0x107c0008257008e 0x600b80090016) (w 0xe12001c0d50091 0x284174400b828a 0xcfc00140158136 0x98400a800b071e)) (q (w 0x240a28035003a 0x8412f85688007 0x5c2bb80010006 0xe0bb85688003) (w 0x5c01c86730c95 0x42ca841f01da 0xc2ca400b8aee 0x9c00085770016))) (q (q (w 0x3fc04284508003 0x2e02680508007 0x1d402c80410155 0xc74048807e802b) (w 0x11441598037000e 0x5400582e906e2 0x4ec14f862b0d52 0x2dc043809d0106)) (q (w 0x2dc10980130006 0x5c00480010aee 0x32000c593004e 0x7740034003807e) (w 0x242ac82e88013 0xf4400c4009810e 0x174219800b80c6 0x152414d400d8002)))))) (q (q (q (q (w 0x1a1c16f85ab0162 0x1654006815f02b6 0x15f439084310aee 0x17400180050012) (w 0xe000800f010e 0x84c35687170961 0x15dc2ab85690b1a 0xc00080050e42)) (q (w 0x19a001c0010ca2 0x2600085770526 0x17a400480c10015 0x155c2b4853f09da) (w 0x10cc2bb85950b0e 0xc05182c900ba 0x2600080050e42 0x161c2ab84150ad1))) (q (q (w 0x28c16480090017 0x142bb87210006 0x2bc00040038002 0xc39080688013) (w 0xe00080050012 0x161118071046d 0xc00b83910001 0x140258006801b)) (q (w 0x20412780550046 0x3400b800100ba 0x19442c640038006 0x15a406c848703fa) (w 0xc00485950aae 0x15dc3908001012a 0x48c18940058002 0x161c2ab856906d6)))) (q (q (q (w 0xb2409a80030b2a 0x17400d80a300be 0x1e00280090002 0x161c2ab815300d5) (w 0x1400380030002 0x17433a85770012 0x53a001c0170002 0x155c2c6856902d6)) (q (w 0x443288069015a 0x93c2bb80b70e42 0x160008003014a 0x1405182c90015) (w 0x93c03480b70aee 0xc0568721014a 0x170002 0x0))) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h27 h28 h30 h42 h44 h52 h56 h58 h63 h64 h106 h111 h117 h120 h122 h123 h125 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3921 u42 42) u106 106)
  have u67 := (R (R Z3922 u42 42) u106 106)
  have u33 := (R (R Z4085 u42 42) u106 106)
  have u97 := (R (R Z4086 u42 42) u106 106)
  have u39 := (R (R Z4114 u42 42) u106 106)
  have u103 := (R (R Z4115 u42 42) u106 106)
  have u127 := (R (R (R Z4139 u42 42) u63 63) u106 106)
  have u119 := (R (R u127 (R (R (R Z3258 u111 111) u123 123) u125 125) 127) u128 128)
  have u95 := (R (R u127 (R (R (R Z3260 u111 111) u123 123) u125 125) 127) u128 128)
  have u87 := (R u119 (R u95 (R u71 Z1175 71) 95) 119)
  have u31 := (R u95 Z1553 95)
  have u55 := (R u119 Z2806 119)
  have u115 := (R (R u119 (R (R (R Z2855 u87 87) u103 103) u117 117) 119) u120 120)
  have u51 := (R u115 Z2594 115)
  have good : Claims4 f s2376014 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R u56 Z1200 56),(R (R u56 (R Z2883 u55 55) 56) u64 64),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,⟨(R u1 Z398 1),Z1534,Z3397,(R u1 Z398 1)⟩,⟨Z685,(R u101 Z1939 101),Z3746,Z685⟩,⟨Z892,(R (R Z2408 u39 39) u63 63),(R (R Z4070 u42 42) u106 106),Z892⟩⟩,⟨⟨(R u65 Z69 65),(R u121 Z1270 121),(R u57 (R u27 Z3015 27) 57),(R u65 Z69 65)⟩,⟨Z457,(R u127 (R u95 Z1595 95) 127),Z3509,Z457⟩,⟨Z770,Z2170,Z3783,Z770⟩,⟨(R u27 Z919 27),(R u121 (R u115 Z2529 115) 121),(R u27 Z919 27),(R u27 Z919 27)⟩⟩,⟨⟨Z186,(R (R (R u27 Z1362 27) u28 28) u31 31),Z3158,Z186⟩,⟨(R u27 Z509 27),Z1750,Z3578,(R u27 Z509 27)⟩,⟨Z798,Z2268,Z3868,Z798⟩,⟨Z1025,(R u115 Z2681 115),Z1025,Z1025⟩⟩,⟨⟨(R (R (R u71 (R (R Z333 u67 67) u69 69) 71) u87 87) u103 103),(R Z1444 u91 91),Z3322,(R (R (R u71 (R (R Z333 u67 67) u69 69) 71) u87 87) u103 103)⟩,⟨Z602,Z1848,Z3645,Z602⟩,⟨Z865,Z2332,Z3980,Z865⟩,⟨Z1126,(R u56 Z2767 56),Z1126,Z1126⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1220,(R u57 Z2920 57),(R u1 Z36 1)⟩,⟨(R u65 Z421 65),Z1538,Z3434,(R u65 Z421 65)⟩,⟨Z704,(R u56 Z2028 56),Z3756,Z704⟩,⟨Z899,(R (R Z2458 u44 44) u64 64),Z4108,Z899⟩⟩,⟨⟨Z155,Z1288,(R (R (R (R Z3075 u28 28) u44 44) u58 58) u64 64),Z155⟩,⟨Z477,(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),Z3528,Z477⟩,⟨Z776,(R Z2195 u44 44),Z3830,Z776⟩,⟨(R u115 Z947 115),(R (R Z2565 u52 52) u58 58),(R u115 Z947 115),(R u115 Z947 115)⟩⟩,⟨⟨Z264,(R (R (R u27 Z1366 27) u28 28) u31 31),(R (R Z3183 u30 30) u58 58),Z264⟩,⟨Z546,Z1765,Z3593,Z546⟩,⟨Z802,(R Z2272 u106 106),Z3876,Z802⟩,⟨Z1054,Z2688,Z1054,Z1054⟩⟩,⟨⟨(R u7 Z340 7),(R Z1472 u30 30),Z3331,(R u7 Z340 7)⟩,⟨Z618,(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103) u117 117),Z3656,Z618⟩,⟨Z873,Z2344,(R (R Z3990 u42 42) u106 106),Z873⟩,⟨(R u7 Z1141 7),Z2771,(R u7 Z1141 7),(R u7 Z1141 7)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1235,(R u57 Z2926 57),(R u1 Z42 1)⟩,⟨(R u65 Z430 65),Z1542,Z3449,(R u65 Z430 65)⟩,⟨(R u7 Z723 7),Z2055,Z3761,(R u7 Z723 7)⟩,⟨Z904,(R (R Z2485 u111 111) u128 128),(R (R Z4134 u42 42) u106 106),Z904⟩⟩,⟨⟨Z160,(R (R Z1312 u28 28) u58 58),(R (R (R Z3099 u122 122) u123 123) u128 128),Z160⟩,⟨(R Z490 u106 106),(R (R (R Z1632 u28 28) u30 30) u64 64),Z3563,(R Z490 u106 106)⟩,⟨Z782,Z2254,Z3858,Z782⟩,⟨(R (R Z992 u28 28) u52 52),Z2590,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩⟩,⟨⟨Z284,Z1434,(R (R (R Z3207 u122 122) u125 125) u128 128),Z284⟩,⟨(R (R Z571 u28 28) u44 44),Z1818,Z3616,(R (R Z571 u28 28) u44 44)⟩,⟨Z810,(R u37 Z2285 37),Z3881,Z810⟩,⟨(R Z1098 u30 30),Z2753,(R Z1098 u30 30),(R Z1098 u30 30)⟩⟩,⟨⟨(R u71 Z364 71),(R Z1498 u125 125),Z3339,(R u71 Z364 71)⟩,⟨Z644,(R u37 Z1911 37),Z3663,Z644⟩,⟨Z878,Z2358,Z4005,Z878⟩,⟨Z1187,Z2797,Z1187,Z1187⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u57 Z1245 57),(R u121 Z2943 121),(R u65 Z63 65)⟩,⟨Z446,Z1546,Z3475,Z446⟩,⟨Z761,(R u121 Z2102 121),Z3773,Z761⟩,⟨Z908,(R u57 Z2497 57),Z908,Z908⟩⟩,⟨⟨Z181,(R Z1338 u122 122),(R (R Z3104 u122 122) u128 128),Z181⟩,⟨Z497,Z1712,Z3569,Z497⟩,⟨Z790,Z2258,Z3862,Z790⟩,⟨Z1017,(R (R u115 Z2644 115) u123 123),Z1017,Z1017⟩⟩,⟨⟨(R Z298 u69 69),Z1438,Z3318,(R Z298 u69 69)⟩,⟨Z595,(R (R Z1839 u44 44) u52 52),Z3620,Z595⟩,⟨(R u1 Z823 1),(R u101 Z2311 101),Z3952,(R u1 Z823 1)⟩,⟨Z1112,Z2760,Z1112,Z1112⟩⟩,⟨⟨Z386,Z1530,Z3382,Z386⟩,⟨Z656,(R u101 Z1935 101),Z3670,Z656⟩,⟨Z882,Z2370,Z4027,Z882⟩,⟨Z1194,(R (R Z2803 u117 117) u120 120),Z1194,Z1194⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u56 Z1201 56),(R (R u56 (R (R Z2884 u52 52) u55 55) 56) u64 64),(R u65 Z22 65)⟩,⟨Z410,Z1535,Z3401,Z410⟩,⟨Z699,(R u101 Z1941 101),Z3752,Z699⟩,⟨Z894,Z2435,Z4073,Z894⟩⟩,⟨⟨(R u65 Z70 65),(R u121 Z1271 121),Z3052,(R u65 Z70 65)⟩,⟨Z467,(R u95 (R (R Z1600 u87 87) u91 91) 95),Z3510,Z467⟩,⟨Z771,(R Z2191 u44 44),Z3827,Z771⟩,⟨(R u27 Z922 27),Z2541,(R u27 Z922 27),(R u27 Z922 27)⟩⟩,⟨⟨Z187,(R (R (R u27 Z1363 27) u28 28) u31 31),(R (R Z3179 u58 58) u64 64),Z187⟩,⟨Z523,Z1754,Z3579,Z523⟩,⟨Z799,Z2269,Z3873,Z799⟩,⟨Z1028,(R u115 Z2682 115),Z1028,Z1028⟩⟩,⟨⟨Z334,(R Z1445 u91 91),Z3324,Z334⟩,⟨Z605,Z1866,Z3651,Z605⟩,⟨Z866,Z2333,Z3981,Z866⟩,⟨Z1127,(R u56 Z2768 56),Z1127,Z1127⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1222,(R u57 Z2922 57),(R u1 Z37 1)⟩,⟨(R u65 Z422 65),Z1539,Z3437,(R u65 Z422 65)⟩,⟨(R u7 Z707 7),Z2029,Z3757,(R u7 Z707 7)⟩,⟨Z901,(R (R Z2460 u44 44) u64 64),Z4112,Z901⟩⟩,⟨⟨Z156,(R (R Z1309 u28 28) u30 30),(R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58),Z156⟩,⟨Z478,(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),Z3530,Z478⟩,⟨Z777,(R (R Z2217 u111 111) u123 123),Z3832,Z777⟩,⟨(R (R (R Z964 u67 67) u87 87) u91 91),(R (R Z2567 u52 52) u58 58),(R (R (R Z964 u67 67) u87 87) u91 91),(R (R (R Z964 u67 67) u87 87) u91 91)⟩⟩,⟨⟨Z267,Z1431,(R (R (R Z3184 u30 30) u58 58) u64 64),Z267⟩,⟨Z547,(R (R (R (R Z1791 u3 3) u33 33) u39 39) u51 51),Z3613,Z547⟩,⟨Z803,(R Z2275 u106 106),Z3877,Z803⟩,⟨(R (R (R Z1075 u69 69) u87 87) u117 117),Z2689,(R (R (R Z1075 u69 69) u87 87) u117 117),(R (R (R Z1075 u69 69) u87 87) u117 117)⟩⟩,⟨⟨(R u7 Z341 7),(R u95 Z1474 95),Z3333,(R u7 Z341 7)⟩,⟨(R Z621 u5 5),(R u37 Z1906 37),Z3658,(R Z621 u5 5)⟩,⟨Z875,Z2345,Z3993,Z875⟩,⟨(R (R Z1151 u31 31) u55 55),Z2772,(R (R Z1151 u31 31) u55 55),(R (R Z1151 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u57 (R u27 Z1239 27) 57),(R u57 Z2927 57),(R u1 Z43 1)⟩,⟨Z440,Z1543,Z3452,Z440⟩,⟨(R u95 (R u71 Z739 71) 95),(R (R Z2060 u103 103) u120 120),Z3762,(R u95 (R u71 Z739 71) 95)⟩,⟨Z905,(R Z2487 u128 128),(R (R Z4137 u42 42) u106 106),Z905⟩⟩,⟨⟨Z161,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z3100 u122 122) u123 123) u128 128),Z161⟩,⟨(R Z491 u106 106),(R u95 Z1633 95),Z3564,(R Z491 u106 106)⟩,⟨Z785,Z2255,Z3859,Z785⟩,⟨(R (R Z994 u28 28) u52 52),(R Z2591 u122 122),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩⟩,⟨⟨Z287,Z1435,(R (R Z3208 u125 125) u128 128),Z287⟩,⟨(R (R Z572 u28 28) u44 44),Z1819,Z3617,(R (R Z572 u28 28) u44 44)⟩,⟨Z811,(R u37 Z2291 37),Z3940,Z811⟩,⟨(R Z1102 u30 30),(R u56 Z2754 56),(R Z1102 u30 30),(R Z1102 u30 30)⟩⟩,⟨⟨(R u71 Z366 71),Z1527,Z3352,(R u71 Z366 71)⟩,⟨(R Z647 u69 69),(R u37 Z1912 37),Z3665,(R Z647 u69 69)⟩,⟨Z879,Z2359,(R (R Z4008 u42 42) u106 106),Z879⟩,⟨(R u56 Z1189 56),Z2798,(R u56 Z1189 56),(R u56 Z1189 56)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u57 (R u27 Z1248 27) 57),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R u65 Z65 65)⟩,⟨Z451,(R u95 Z1582 95),Z3488,Z451⟩,⟨Z764,(R u121 Z2106 121),Z3776,Z764⟩,⟨Z909,(R (R Z2511 u33 33) u51 51),Z909,Z909⟩⟩,⟨⟨Z182,(R Z1339 u122 122),(R u57 Z3110 57),Z182⟩,⟨(R u27 Z499 27),Z1724,Z3570,(R u27 Z499 27)⟩,⟨Z794,Z2259,Z3863,Z794⟩,⟨Z1018,(R u115 Z2675 115),Z1018,Z1018⟩⟩,⟨⟨(R u7 Z305 7),Z1439,Z3319,(R u7 Z305 7)⟩,⟨Z597,(R (R Z1843 u44 44) u52 52),Z3632,Z597⟩,⟨(R u65 Z840 65),(R u101 Z2320 101),Z3957,(R u65 Z840 65)⟩,⟨Z1115,Z2762,Z1115,Z1115⟩⟩,⟨⟨(R u1 Z389 1),Z1531,Z3384,(R u1 Z389 1)⟩,⟨Z659,(R u101 Z1936 101),Z3691,Z659⟩,⟨Z884,Z2371,Z4032,Z884⟩,⟨(R u56 Z1195 56),(R (R u56 (R (R Z2880 u52 52) u55 55) 56) u64 64),(R u56 Z1195 56),(R u56 Z1195 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u56 Z1202 56),(R (R u56 (R Z2885 u52 52) 56) u64 64),(R u65 Z31 65)⟩,⟨(R u65 Z415 65),Z1536,Z3432,(R u65 Z415 65)⟩,⟨Z701,Z2011,Z3753,Z701⟩,⟨Z895,Z2450,Z4076,Z895⟩⟩,⟨⟨Z87,(R u121 Z1279 121),(R (R (R (R Z3073 u44 44) u52 52) u58 58) u64 64),Z87⟩,⟨Z469,Z1606,Z3512,Z469⟩,⟨Z774,(R Z2193 u44 44),Z3828,Z774⟩,⟨(R u27 Z928 27),(R (R Z2562 u52 52) u58 58),(R u27 Z928 27),(R u27 Z928 27)⟩⟩,⟨⟨(R Z189 u67 67),(R (R (R u27 Z1364 27) u28 28) u31 31),(R (R (R Z3180 u30 30) u58 58) u64 64),(R Z189 u67 67)⟩,⟨Z526,(R (R Z1760 u97 97) u106 106),Z3589,Z526⟩,⟨Z800,(R Z2270 u106 106),Z3874,Z800⟩,⟨Z1030,(R u115 Z2683 115),Z1030,Z1030⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z1469 u30 30) u31 31),Z3327,(R u7 Z335 7)⟩,⟨Z609,Z1868,Z3653,Z609⟩,⟨Z868,Z2339,Z3983,Z868⟩,⟨Z1128,(R u56 Z2769 56),Z1128,Z1128⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1225,(R u57 Z2923 57),(R u1 Z38 1)⟩,⟨(R u65 Z427 65),Z1540,Z3439,(R u65 Z427 65)⟩,⟨(R u7 Z710 7),(R u56 Z2031 56),Z3759,(R u7 Z710 7)⟩,⟨Z902,(R (R Z2461 u44 44) u64 64),(R (R Z4132 u42 42) u106 106),Z902⟩⟩,⟨⟨Z158,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z158⟩,⟨Z480,(R (R (R Z1630 u30 30) u31 31) u64 64),Z3531,Z480⟩,⟨Z778,(R Z2220 u123 123),Z3833,Z778⟩,⟨Z970,(R Z2588 u122 122),Z970,Z970⟩⟩,⟨⟨(R Z269 u5 5),Z1432,(R (R (R Z3205 u122 122) u125 125) u128 128),(R Z269 u5 5)⟩,⟨(R (R Z569 u28 28) u44 44),(R u115 Z1799 115),Z3614,(R (R Z569 u28 28) u44 44)⟩,⟨Z804,Z2276,Z3878,Z804⟩,⟨Z1076,Z2693,Z1076,Z1076⟩⟩,⟨⟨(R u7 Z342 7),(R u95 Z1485 95),Z3335,(R u7 Z342 7)⟩,⟨Z631,(R u37 Z1907 37),Z3660,Z631⟩,⟨Z876,Z2349,Z3996,Z876⟩,⟨Z1182,Z2773,Z1182,Z1182⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u57 Z1242 57),(R u57 Z2928 57),(R u1 Z44 1)⟩,⟨Z441,Z1544,Z3456,Z441⟩,⟨(R u95 (R u71 Z748 71) 95),(R u57 Z2076 57),Z3763,(R u95 (R u71 Z748 71) 95)⟩,⟨Z906,Z2488,(R (R Z4138 u42 42) u106 106),Z906⟩⟩,⟨⟨(R Z164 u3 3),(R Z1336 u122 122),(R (R (R Z3101 u122 122) u123 123) u128 128),(R Z164 u3 3)⟩,⟨Z493,(R u95 Z1638 95),Z3566,Z493⟩,⟨Z787,Z2256,Z3860,Z787⟩,⟨(R (R Z995 u28 28) u52 52),(R Z2592 u122 122),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩⟩,⟨⟨Z290,Z1436,(R (R Z3209 u122 122) u125 125),Z290⟩,⟨Z588,Z1822,Z3618,Z588⟩,⟨(R u1 Z814 1),(R u37 Z2294 37),Z3944,(R u1 Z814 1)⟩,⟨Z1106,(R u56 Z2755 56),Z1106,Z1106⟩⟩,⟨⟨(R u71 Z368 71),Z1528,Z3372,(R u71 Z368 71)⟩,⟨(R Z651 u69 69),(R u37 Z1913 37),Z3666,(R Z651 u69 69)⟩,⟨Z880,Z2365,Z4018,Z880⟩,⟨(R u56 Z1191 56),Z2799,(R u56 Z1191 56),(R u56 Z1191 56)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u57 (R u27 Z1251 27) 57),(R u57 Z3002 57),(R u65 Z66 65)⟩,⟨Z452,(R u127 (R u95 Z1583 95) 127),Z3501,Z452⟩,⟨Z765,(R u121 Z2109 121),Z3778,Z765⟩,⟨Z910,(R u121 (R u115 Z2516 115) 121),Z910,Z910⟩⟩,⟨⟨Z183,(R Z1340 u122 122),(R u57 Z3111 57),Z183⟩,⟨Z500,Z1728,Z3572,Z500⟩,⟨Z795,Z2266,Z3864,Z795⟩,⟨Z1020,(R u115 Z2676 115),Z1020,Z1020⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1440,Z3320,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨Z598,(R (R Z1844 u44 44) u52 52),Z3633,Z598⟩,⟨Z859,(R (R Z2325 u111 111) u125 125),Z3958,Z859⟩,⟨Z1123,(R u56 Z2764 56),Z1123,Z1123⟩⟩,⟨⟨(R u1 Z392 1),Z1532,Z3385,(R u1 Z392 1)⟩,⟨(R Z675 u30 30),(R u101 Z1937 101),Z3716,(R Z675 u30 30)⟩,⟨Z887,Z2375,(R (R Z4056 u42 42) u106 106),Z887⟩,⟨Z1196,(R (R u56 (R (R Z2881 u52 52) u55 55) 56) u64 64),Z1196,Z1196⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z1219,(R u57 Z2919 57),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨(R u65 Z418 65),Z1537,Z3433,(R u65 Z418 65)⟩,⟨Z702,(R u56 Z2025 56),Z3754,Z702⟩,⟨Z897,(R (R Z2456 u44 44) u64 64),(R (R Z4105 u42 42) u106 106),Z897⟩⟩,⟨⟨Z141,(R u121 Z1280 121),(R (R (R (R Z3074 u28 28) u52 52) u58 58) u64 64),Z141⟩,⟨Z472,(R (R (R Z1627 u28 28) u30 30) u31 31),Z3515,Z472⟩,⟨Z775,(R Z2194 u44 44),Z3829,Z775⟩,⟨(R (R Z940 u3 3) u51 51),(R (R Z2563 u52 52) u58 58),(R (R Z940 u3 3) u51 51),(R (R Z940 u3 3) u51 51)⟩⟩,⟨⟨Z261,(R (R u27 Z1365 27) u28 28),(R (R (R Z3181 u30 30) u58 58) u64 64),Z261⟩,⟨(R (R Z545 u67 67) u91 91),(R (R Z1763 u97 97) u106 106),Z3591,(R (R Z545 u67 67) u91 91)⟩,⟨Z801,(R Z2271 u106 106),Z3875,Z801⟩,⟨Z1032,Z2687,Z1032,Z1032⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z1470 u30 30) u31 31),Z3328,(R u7 Z338 7)⟩,⟨Z615,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3654,Z615⟩,⟨Z869,Z2343,Z3984,Z869⟩,⟨(R u7 Z1135 7),Z2770,(R u7 Z1135 7),(R u7 Z1135 7)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z1233 u87 87) u120 120),(R u57 Z2925 57),(R u1 Z39 1)⟩,⟨(R u65 Z428 65),Z1541,Z3445,(R u65 Z428 65)⟩,⟨(R u7 Z714 7),(R Z2033 u39 39),Z3760,(R u7 Z714 7)⟩,⟨Z903,(R (R Z2484 u111 111) u128 128),(R (R Z4133 u42 42) u106 106),Z903⟩⟩,⟨⟨Z159,(R (R (R Z1311 u28 28) u30 30) u58 58),Z3098,Z159⟩,⟨Z483,(R (R (R Z1631 u28 28) u31 31) u64 64),Z3540,Z483⟩,⟨Z779,(R (R Z2222 u111 111) u123 123),Z3854,Z779⟩,⟨(R Z991 u28 28),(R Z2589 u122 122),(R Z991 u28 28),(R Z991 u28 28)⟩⟩,⟨⟨(R Z270 u5 5),Z1433,(R (R (R Z3206 u122 122) u125 125) u128 128),(R Z270 u5 5)⟩,⟨(R (R Z570 u28 28) u44 44),(R (R (R Z1813 u67 67) u97 97) u103 103),Z3615,(R (R Z570 u28 28) u44 44)⟩,⟨Z807,(R u37 Z2278 37),Z3879,Z807⟩,⟨Z1083,(R u37 Z2710 37),Z1083,Z1083⟩⟩,⟨⟨Z360,(R u95 Z1487 95),Z3337,Z360⟩,⟨Z635,(R u37 Z1910 37),Z3661,Z635⟩,⟨Z877,(R Z2351 u42 42),Z3997,Z877⟩,⟨Z1184,Z2796,Z1184,Z1184⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u57 Z1244 57),(R (R u57 Z2929 57) u58 58),(R u1 Z45 1)⟩,⟨Z443,Z1545,Z3469,Z443⟩,⟨Z758,(R u57 Z2080 57),Z3764,Z758⟩,⟨Z907,(R u57 Z2493 57),Z4165,Z907⟩⟩,⟨⟨Z179,(R Z1337 u122 122),(R (R Z3103 u123 123) u128 128),Z179⟩,⟨(R u27 Z496 27),(R Z1658 u128 128),Z3568,(R u27 Z496 27)⟩,⟨Z788,Z2257,Z3861,Z788⟩,⟨(R (R Z996 u28 28) u52 52),(R u119 (R u115 Z2621 115) 119),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩⟩,⟨⟨Z293,Z1437,Z3317,Z293⟩,⟨Z593,Z1831,Z3619,Z593⟩,⟨(R u1 Z817 1),(R u101 Z2307 101),(R (R Z3951 u42 42) u106 106),(R u1 Z817 1)⟩,⟨Z1109,Z2758,Z1109,Z1109⟩⟩,⟨⟨(R u71 Z370 71),Z1529,Z3375,(R u71 Z370 71)⟩,⟨Z652,(R u101 Z1934 101),Z3668,Z652⟩,⟨Z881,Z2369,(R (R Z4025 u42 42) u106 106),Z881⟩,⟨Z1193,(R (R Z2802 u117 117) u120 120),Z1193,Z1193⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u121 Z1268 121),(R u57 (R u27 Z3003 27) 57),(R u65 Z68 65)⟩,⟨Z454,(R u127 (R u95 Z1589 95) 127),Z3508,Z454⟩,⟨Z768,(R (R Z2112 u97 97) u106 106),Z3780,Z768⟩,⟨Z917,(R u121 Z2523 121),Z917,Z917⟩⟩,⟨⟨Z184,(R u27 Z1361 27),(R u57 Z3112 57),Z184⟩,⟨(R u27 Z503 27),(R (R Z1734 u33 33) u42 42),Z3574,(R u27 Z503 27)⟩,⟨Z796,Z2267,Z3866,Z796⟩,⟨Z1022,(R u115 Z2677 115),Z1022,Z1022⟩⟩,⟨⟨(R u71 Z320 71),(R Z1441 u91 91),Z3321,(R u71 Z320 71)⟩,⟨Z599,Z1846,Z3635,Z599⟩,⟨Z864,Z2329,(R (R Z3971 u42 42) u106 106),Z864⟩,⟨Z1124,(R u56 Z2766 56),Z1124,Z1124⟩⟩,⟨⟨(R u1 Z396 1),Z1533,Z3390,(R u1 Z396 1)⟩,⟨(R Z678 u30 30),(R u101 Z1938 101),Z3722,(R Z678 u30 30)⟩,⟨Z891,Z2395,Z4067,Z891⟩,⟨(R u56 Z1197 56),(R u56 (R (R Z2882 u52 52) u55 55) 56),(R u56 Z1197 56),(R u56 Z1197 56)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
