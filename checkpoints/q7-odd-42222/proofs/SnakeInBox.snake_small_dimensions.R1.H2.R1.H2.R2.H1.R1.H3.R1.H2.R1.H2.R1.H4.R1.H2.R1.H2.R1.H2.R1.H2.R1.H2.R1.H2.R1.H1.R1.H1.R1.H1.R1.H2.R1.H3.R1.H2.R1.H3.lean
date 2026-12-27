import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s2189203 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 138551351017536) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3020202019) (lf 7896134315035445444742) (lf 3358995)) (node (lf 95118293082253) (lf 102266259726498) (lf 1540282755446259734) (lf 3342667)) (node (lf 117110136316053) (lf 4228309031) (lf 1843297) (lf 12080701492)) (node (lf 10478164982626875818004) (lf 1564735) (lf 131407076245678) (lf 126455112319016))) (node (node (node (lf 1409392645) (lf 13422420040) (lf 1409392645) (lf 1409392645)) (lf 99517413499013) (lf 8560262138234951729288) (lf 3244321)) (node (lf 1187857) (lf 7449485359) (lf 136903762043033) (lf 3408225)) (node (lf 118207768879251) (lf 136902151184567) (lf 23891312676) (lf 16912449543)) (node (lf 2080595991) (lf 140200686117023) (lf 843863) (lf 100067638165556))) (node (node (node (lf 319495) (lf 16913129596) (lf 319495) (lf 319495)) (lf 127005875298467) (lf 15906611405) (lf 3375413)) (node (lf 1204243) (lf 35737416622121) (lf 14832853147) (lf 3441009)) (node (lf 1261025489527668744) (lf 9150418326558640242840) (lf 128108608430249) (lf 123155503644696)) (node (lf 53328528777241) (lf 1441187619047604256) (lf 139104060407996) (lf 105565330604086))) (node (node (node (lf 92918464454789) (lf 138553498501216) (lf 92918464454789) (lf 92918464454789)) (lf 8560118009301034123400) (lf 6510223377) (lf 3375425)) (node (lf 29138736029701) (lf 106114751766673) (lf 139103322218715) (lf 3375485)) (node (lf 32437673631771) (lf 139101174472891) (lf 8389500973) (lf 126454307012636)) (node (lf 106113677893777) (lf 1630403) (lf 3482023) (lf 12482895930)))) (node (node (node (node (lf 1597573) (lf 14362001475) (lf 1597573) (lf 1597573)) (lf 29139809902597) (lf 44535120437257) (lf 3277079)) (node (lf 112710479093893) (lf 11068532859376786243596) (lf 118761685827734) (lf 3342673)) (node (lf 7822230218758660702340) (lf 105015777091735) (lf 1585320401457348640) (lf 12483354682)) (node (lf 121506572230805) (lf 35738356211759) (lf 202317522141232) (lf 98967589650476))) (node (node (node (lf 4630683653) (lf 126457259802696) (lf 4630683653) (lf 4630683653)) (lf 30239321546787) (lf 12175328519692063703106) (lf 3309863)) (node (lf 5435957257) (lf 7449600047) (lf 136903762026697) (lf 3375461)) (node (lf 118209782145171) (lf 106115288703145) (lf 1612349146650951718) (lf 85772107743256)) (node (lf 6375858207) (lf 140200551866543) (lf 2039929) (lf 13087703092))) (node (node (node (lf 1368199) (lf 123159530176596) (lf 1368199) (lf 1368199)) (lf 8486322024707362447494) (lf 663631) (lf 3506485)) (node (lf 1234000593027235859) (lf 3288703017) (lf 68725987057755) (lf 3228023)) (node (lf 119307817394327) (lf 172627486793770) (lf 136355079848104) (lf 17046896664)) (node (lf 53330676293657) (lf 106115691421857) (lf 17114710206) (lf 12214460470))) (node (node (node (lf 92919001391241) (lf 17047535718) (lf 92919001391241) (lf 92919001391241)) (lf 32438747504683) (lf 123709085524113) (lf 3522881)) (node (lf 46732801122309) (lf 169328347742228) (lf 123709890928845) (lf 3473789)) (node (lf 120407194837147) (lf 139100906021021) (lf 7315497005) (lf 94569274638376)) (node (lf 123705863905425) (lf 4899512325) (lf 3227913) (lf 123157785346106)))) (node (node (node (node (lf 1597587) (lf 15435874371) (lf 1597587) (lf 1597587)) (lf 3557072901) (lf 1477224663142137864) (lf 3490073)) (node (lf 9961593105864873607174) (lf 130304007577765) (lf 119311441764553) (lf 3490133)) (node (lf 47830433718291) (lf 101167352037526) (lf 1013430876934635680) (lf 14362001415)) (node (lf 6936696433977169445004) (lf 106115691405495) (lf 2039989) (lf 109962706092076))) (node (node (node (lf 13221568645) (lf 14227767375) (lf 13221568645) (lf 13221568645)) (lf 88859811084653856798556166) (lf 1679437) (lf 3424553)) (node (lf 14026940557) (lf 11745452199) (lf 136904298930329) (lf 3506533)) (node (lf 7896026205551422750854) (lf 136901614280873) (lf 131407143297191) (lf 100065759117336)) (node (lf 10671579287) (lf 7084410014100092207262) (lf 16711884985) (lf 116560312827956))) (node (node (node (lf 22541666230281) (lf 17047388244) (lf 22541666230281) (lf 22541666230281)) (lf 1333091880732508168) (lf 1712335) (lf 3506487)) (node (lf 84672462880915) (lf 3288670225) (lf 68725987057749) (lf 3408249)) (node (lf 101715094446217) (lf 105015911211163) (lf 8389501035) (lf 100066027552796)) (node (lf 106113677910173) (lf 869299194305118384) (lf 3195139) (lf 123157516910646))) (node (node (lf 7379454313395251101828) (lf 58827831894059) (lf 186923151433796) (lf 3342663)) (node (lf 117108257235091) (lf 169328347742228) (lf 123709890863261) (lf 10200743943)) (node (lf 120409073901723) (lf 106115557073053) (lf 15906472108) (lf 105564391079976)) (node (lf 2885984291) (lf 117111747289221) (lf 3244301) (lf 17047175226)))) (node (node (node (node (lf 872488965) (lf 16912449603) (lf 872488965) (lf 872488965)) (lf 99517413499043) (lf 119310502125705) (lf 3440925)) (node (lf 1302663) (lf 8707709974640019669132) (lf 136904298930391) (lf 3244383)) (node (lf 84023517438318590189256710) (lf 101717107974313) (lf 1013430876934635680) (lf 15435874311)) (node (lf 8117414157133615890572) (lf 106115691372719) (lf 138555109834932) (lf 126455380754476))) (node (node (node (lf 13221798021) (lf 15435874383) (lf 13221798021) (lf 13221798021)) (lf 100617059377319) (lf 14832771277) (lf 3440941)) (node (lf 11879587985) (lf 16040452263) (lf 9150593986187708924056) (lf 3309935)) (node (lf 10330320810210796666888) (lf 136902151184537) (lf 1071984270166769830) (lf 13087473688)) (node (lf 35736342749213) (lf 1441187619047604256) (lf 25502392428) (lf 136351522422836))) (node (node (node (lf 79790579942186610048679940) (lf 138552827412566) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 6789194545579406164104) (lf 6510223437) (lf 3473723)) (node (lf 29139004465171) (lf 106114751783085) (lf 68725718556749) (lf 3506553)) (node (lf 7969822186296669536392) (lf 103366643761306) (lf 1024109) (lf 13892812828)) (node (lf 123708011454623) (lf 869298094524989600) (lf 3326211) (lf 17047142454))) (node (node (lf 42334217805837) (lf 102816082665643) (lf 1531274456545656852) (lf 3490121)) (node (lf 99516339658901) (lf 12416622741) (lf 9298167940976811344076) (lf 11274616839)) (node (lf 1286173) (lf 139100905971885) (lf 7449927727) (lf 11274936360)) (node (lf 93469629776035) (lf 1630279) (lf 3244303) (lf 117660629778496))))) (node (node (node (node (node (lf 1106053) (lf 17047224384) (lf 1106053) (lf 1106053)) (lf 3557072931) (lf 8486430125394151096454) (lf 3424531)) (node (lf 112710479126669) (lf 1417261) (lf 119311441649815) (lf 3178833)) (node (lf 99516339626117) (lf 4228309015) (lf 53332689952801) (lf 12214255623)) (node (lf 10478164982626875817996) (lf 35738356244535) (lf 139654017433774) (lf 136350717116456))) (node (node (node (lf 2483134469) (lf 116561655005256) (lf 2483134469) (lf 2483134469)) (lf 774711505958748292) (lf 8560262142083443769480) (lf 3326241)) (node (lf 1140957193) (lf 4228243499) (lf 123709622493385) (lf 3440993)) (node (lf 100615985504407) (lf 101717107875993) (lf 195720318058532) (lf 16912539772)) (node (lf 4228112411) (lf 105015911309487) (lf 843831) (lf 102266661453876))) (node (node (node (lf 581639) (lf 2080847) (lf 581639) (lf 581639)) (lf 127005875364007) (lf 14832738445) (lf 3391797)) (node (lf 1543675923) (lf 3288719401) (lf 14765744282) (lf 3457393)) (node (lf 84122774184073) (lf 9150449853405433495704) (lf 136904835670185) (lf 126454038577176)) (node (lf 35736342732817) (lf 175926222913568) (lf 2089198) (lf 12214362166))) (node (node (node (lf 110510650499205) (lf 17047486560) (lf 110510650499205) (lf 110510650499205)) (lf 8560118009301034107016) (lf 101553310987325458780586000) (lf 3408193)) (node (lf 46730922074117) (lf 106114751733905) (lf 123709890977949) (lf 3391869)) (node (lf 32437539397651) (lf 103916399665325) (lf 7315497005) (lf 136349911810076)) (node (lf 123705863938193) (lf 1613893) (lf 3514795) (lf 13893058618)))) (node (node (node (node (lf 1204359) (lf 14362894422) (lf 1204359) (lf 1204359)) (lf 3557105701) (lf 1477224663142154308) (lf 3408153)) (node (lf 112711552835717) (lf 130303739125925) (lf 118761685827734) (lf 3391829)) (node (lf 7822230220957683957892) (lf 105015642742935) (lf 1585320401457250336) (lf 12886007872)) (node (lf 88521223348365) (lf 35738356211743) (lf 202317387923504) (lf 100067101294636))) (node (node (node (lf 4630814725) (lf 136352864600136) (lf 4630814725) (lf 4630814725)) (lf 30239724216359) (lf 1794253) (lf 3326247)) (node (lf 9731940489) (lf 11879702695) (lf 119311307448473) (lf 3391845)) (node (lf 118209782210711) (lf 106115288703129) (lf 131407277777095) (lf 92369177608216)) (node (lf 10805829787) (lf 140200551866527) (lf 3080313) (lf 109963242962996))) (node (node (node (lf 1630343) (lf 126458065109076) (lf 1630343) (lf 1630343)) (lf 1384489) (lf 647239) (lf 3522869)) (node (lf 10134659219) (lf 4362477613) (lf 68725718605909) (lf 3252619)) (node (lf 101715094462601) (lf 172627486793754) (lf 7449976939) (lf 92369446043676)) (node (lf 53330676293649) (lf 106115691389105) (lf 17114710206) (lf 13893025846))) (node (node (node (lf 110511187435657) (lf 138555109113976) (lf 110511187435657) (lf 110511187435657)) (lf 32438613270563) (lf 941365585509941392) (lf 3547567)) (node (lf 83417800140907063963435012) (lf 20669964324) (lf 139103322218709) (lf 3506557)) (node (lf 102814874558611) (lf 106115557138605) (lf 68726792233005) (lf 98967321215016)) (node (lf 123708011454617) (lf 5704884293) (lf 3326217) (lf 126456320278586)))) (node (node (node (node (lf 1597603) (lf 15436636262) (lf 1597603) (lf 1597603)) (lf 88253503491431971867082756) (lf 114912455614661) (lf 3522841)) (node (lf 1187975) (lf 6936768500368374268044) (lf 136903762043093) (lf 3539285)) (node (lf 30238650343447) (lf 855785096552431766) (lf 123709823844512) (lf 14362402902)) (node (lf 8117288054694580748428) (lf 106115691405487) (lf 2072789) (lf 116559775957036))) (node (node (node (lf 10000375941) (lf 14228774996) (lf 10000375941) (lf 10000375941)) (lf 88859811120685952352403462) (lf 5167947789) (lf 3457321)) (node (lf 10805715081) (lf 12819226795) (lf 136903761928345) (lf 3539301)) (node (lf 1253401) (lf 136901614280857) (lf 130857454854342) (lf 102264782405656)) (node (lf 12819095707) (lf 9371810785588483047582) (lf 136904768684216) (lf 117659824472116))) (node (node (node (lf 40133852274697) (lf 123159664394326) (lf 40133852274697) (lf 40133852274697)) (lf 1333091880732491784) (lf 1695943) (lf 3522871)) (node (lf 1220629) (lf 4362477585) (lf 53332555767837) (lf 3424633)) (node (lf 119309428007061) (lf 104466222637226) (lf 8389501035) (lf 105563585773596)) (node (lf 123705863954589) (lf 869299194305118368) (lf 3227907) (lf 126456051843126))) (node (node (lf 1155085) (lf 58827831861283) (lf 186923151433748) (lf 3408201)) (node (lf 99516339626131) (lf 169328347742228) (lf 139103322218653) (lf 10201653272)) (node (lf 120409073868947) (lf 139101174472877) (lf 1957999) (lf 11274838056)) (node (lf 11208532131) (lf 954875284611965122) (lf 3326221) (lf 13087801408)))) (node (node (node (node (lf 1409359877) (lf 16913031292) (lf 1409359877) (lf 1409359877)) (lf 99517413531813) (lf 128106595147913) (lf 3490077)) (node (lf 1433735) (lf 8707709976289488437388) (lf 123709622509721) (lf 3277151)) (node (lf 84023517546408279781031942) (lf 101717107974297) (lf 7315431461) (lf 15436144742)) (node (lf 2214846491) (lf 106115691372703) (lf 991335) (lf 136350985551916))) (node (node (node (lf 7231862348606289805445) (lf 16643981391) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 127005338443943) (lf 15906513101) (lf 3457325)) (node (lf 14027071633) (lf 16040583343) (lf 1794139) (lf 3342703)) (node (lf 1261025489527685140) (lf 136901614182553) (lf 130857387475110) (lf 109961363914776)) (node (lf 35736342749209) (lf 175926223028272) (lf 25502392412) (lf 138550545711156))) (node (node (node (lf 79791760533807327459983364) (lf 17047404630) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 8560118009301034123428) (lf 6510223433) (lf 3522875)) (node (lf 46732801122323) (lf 106114751783081) (lf 68725718556701) (lf 3539321)) (node (lf 7969822190145161576584) (lf 106115557187765) (lf 893005) (lf 116558702215196)) (node (lf 88521223381137) (lf 565315) (lf 3350935) (lf 105565599039546))) (node (node (lf 9887797112474236461060) (lf 102815948431523) (lf 990910679573102740) (lf 3162443)) (node (lf 117108525703317) (lf 12685058213) (lf 53332690034775) (lf 11275395112)) (node (lf 18143888236565) (lf 139100905971869) (lf 13503516619794991923246) (lf 116559507521576)) (node (lf 1351717) (lf 98530627489893313900199942) (lf 3260687) (lf 123158187999296))))) (node (node (node (node (node (lf 1204357) (lf 13422362691) (lf 1204357) (lf 1204357)) (lf 29140078370853) (lf 8486466157489704943750) (lf 3490067)) (node (lf 112711552868493) (lf 11068532859376786292772) (lf 14497276102) (lf 3211601)) (node (lf 117108525670533) (lf 3691307031) (lf 53332555735073) (lf 12214919222)) (node (lf 10478164982626875768844) (lf 35738356244527) (lf 202317522370640) (lf 138549740404776))) (node (node (node (lf 4630618117) (lf 117661166649416) (lf 4630618117) (lf 4630618117)) (lf 810742502000967812) (lf 8560262142083443753096) (lf 3309861)) (node (lf 2214731785) (lf 4228243495) (lf 136904298930389) (lf 3490145)) (node (lf 118208171548823) (lf 136901614297257) (lf 195720318058532) (lf 2080775)) (node (lf 4228112407) (lf 105015911309471) (lf 712759) (lf 105565196386356))) (node (node (node (lf 1122439) (lf 2080975) (lf 1122439) (lf 1122439)) (lf 6715398561535624495238) (lf 15906480269) (lf 3424565)) (node (lf 1812111379) (lf 4362477615) (lf 1810525) (lf 3482023)) (node (lf 119307280507029) (lf 9150449853405299277976) (lf 136355080093896) (lf 136349643374616)) (node (lf 53330676293661) (lf 106115691421881) (lf 17114710206) (lf 13087719478))) (node (node (node (lf 92919001325701) (lf 136354877866086) (lf 92919001325701) (lf 92919001325701)) (lf 1400875) (lf 123709085556937) (lf 3440961)) (node (lf 46732801155093) (lf 864788446912512144) (lf 121510733455517) (lf 3416479)) (node (lf 50031738724379) (lf 103916399665309) (lf 8389501005) (lf 138548935098396)) (node (lf 123708011454621) (lf 5167980613) (lf 3547567) (lf 116560715481146)))) (node (node (node (node (lf 1335431) (lf 15033172035) (lf 1335431) (lf 1335431)) (lf 2751766533) (lf 1477220814650114056) (lf 3424537)) (node (lf 112711552966797) (lf 130303739125901) (lf 14430027926) (lf 3424597)) (node (lf 1237015) (lf 104465954168998) (lf 1585320401323032608) (lf 14227767303)) (node (lf 121506572181645) (lf 11732417495893935505438) (lf 2072825) (lf 105564659515436))) (node (node (node (lf 10000343173) (lf 138551887888456) (lf 10000343173) (lf 10000343173)) (lf 56628540153895) (lf 1794243) (lf 3375401)) (node (lf 10805715085) (lf 12819243183) (lf 136904298930377) (lf 3424613)) (node (lf 6715326495144419672198) (lf 136902151184565) (lf 131407277777063) (lf 94568200896536)) (node (lf 10805829783) (lf 140200551833775) (lf 16712016089) (lf 12080242740))) (node (node (node (lf 1122313) (lf 136353669906516) (lf 1122313) (lf 1122313)) (lf 1333091880732508196) (lf 778319) (lf 3359031)) (node (lf 10403094675) (lf 35737416572945) (lf 68725718605853) (lf 3342711)) (node (lf 119307280507017) (lf 172627285327898) (lf 1941613) (lf 94568469331996)) (node (lf 87046200935750735069642768) (lf 106115691389089) (lf 3162371) (lf 116560447045686))) (node (node (node (lf 110512261177481) (lf 17047683192) (lf 110512261177481) (lf 110512261177481)) (lf 58827831877675) (lf 1744981) (lf 3211591)) (node (lf 86321931657363) (lf 20669964308) (lf 123709890928797) (lf 3539325)) (node (lf 120409073885339) (lf 106115557138589) (lf 139104127393965) (lf 100066832859176)) (node (lf 123708011454609) (lf 5704818693) (lf 3178765) (lf 136351925076026)))) (node (node (node (node (lf 873787397950718084) (lf 16643981379) (lf 873787397950718084) (lf 873787397950718084)) (lf 95119098552483) (lf 128107132035271) (lf 3375389)) (node (lf 1302673) (lf 8707709976289488486564) (lf 119311441764505) (lf 3359063)) (node (lf 47830836387863) (lf 104465886920854) (lf 123709823778976) (lf 15033171975)) (node (lf 8117414157133615939732) (lf 106115691405471) (lf 2072757) (lf 117659287601196))) (node (node (node (lf 11074183301) (lf 14362001487) (lf 11074183301) (lf 11074183301)) (lf 100616656707747) (lf 7315628109) (lf 3522857)) (node (lf 11879456905) (lf 16040452267) (lf 9150593986187843240136) (lf 3359079)) (node (lf 18143619768329) (lf 106115288604825) (lf 130857454854310) (lf 105563317338136)) (node (lf 12819095703) (lf 1581121) (lf 2072701) (lf 123157382692916))) (node (node (node (lf 40134926016521) (lf 126458199326806) (lf 40134926016521) (lf 40134926016521)) (lf 92919941079177) (lf 1958095) (lf 3359035)) (node (lf 29138736029715) (lf 91880723694654925561987088) (lf 68725987057741) (lf 3449251)) (node (lf 6789122479188201341064) (lf 104466222637210) (lf 7315742765) (lf 10469531676)) (node (lf 106113677910169) (lf 869299194305052832) (lf 3252619) (lf 136351656640566))) (node (node (lf 24740957921293) (lf 10994736881380318601250) (lf 186922681532436) (lf 3424585)) (node (lf 117108525670547) (lf 101716973625493) (lf 121510330736797) (lf 10469212167)) (node (lf 981871590655615122) (lf 139101174472861) (lf 7449960551) (lf 13087604776)) (node (lf 11476967587) (lf 954873085387358340) (lf 3162383) (lf 109964048269376)))) (node (node (node (node (lf 2483101701) (lf 2080835) (lf 2483101701) (lf 2483101701)) (lf 95119098552453) (lf 7969930299079227113608) (lf 3522845)) (node (lf 1433759) (lf 3288719403) (lf 136903762043081) (lf 3318163)) (node (lf 87421443301523) (lf 106115288719529) (lf 23891640388) (lf 16643981319)) (node (lf 2214846487) (lf 140200686117047) (lf 991319) (lf 138550008840236))) (node (node (node (lf 73735) (lf 16644694136) (lf 73735) (lf 73735)) (lf 127005875314855) (lf 14027432077) (lf 3522861)) (node (lf 14027202705) (lf 8781505959783715651750) (lf 6241869851) (lf 3375473)) (node (lf 1261021641035644936) (lf 7084382990303170461848) (lf 136904835915977) (lf 116558433779736)) (node (lf 53330676293663) (lf 175926223028256) (lf 208915598770268) (lf 17047126068))) (node (node (node (lf 79791760605864921497911300) (lf 126458870415456) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 8560081976655523119240) (lf 53331750363153) (lf 3277119)) (node (lf 29139004497941) (lf 106114751766697) (lf 68725718491165) (lf 3187075)) (node (lf 7969822190145161560200) (lf 106115557187757) (lf 892973) (lf 117658213859356)) (node (lf 106113677893785) (lf 581699) (lf 3416479) (lf 12482797626))) (node (node (lf 9887797121270329483268) (lf 95669055742114) (lf 1761367) (lf 3195211)) (node (lf 99516071190661) (lf 846777897163456660) (lf 53332690001951) (lf 11543830572)) (node (lf 51129237069845) (lf 139100905906333) (lf 140203773452463) (lf 117659019165736)) (node (lf 29139809902627) (lf 98531217821735768159698950) (lf 3293455) (lf 126456722931776))))) (node (node (node (node (node (lf 1335429) (lf 14227767363) (lf 1335429) (lf 1335429)) (lf 3020234789) (lf 1646665) (lf 3277077)) (node (lf 95118293049477) (lf 11068532859376786292748) (lf 14497276054) (lf 3244369)) (node (lf 117110136348821) (lf 1396149973036613654) (lf 1585320401457348688) (lf 12482723847)) (node (lf 88521223397517) (lf 35738356244511) (lf 202317522370608) (lf 17047027752))) (node (node (node (lf 2483200005) (lf 123158724870216) (lf 2483200005) (lf 2483200005)) (lf 1368103) (lf 745549) (lf 3227943)) (node (lf 3288473609) (lf 7449468967) (lf 123709622493337) (lf 3514795)) (node (lf 118209782161559) (lf 136901614297241) (lf 1892455) (lf 2080903)) (node (lf 6375596055) (lf 140200551866551) (lf 1684412238180040758) (lf 12080144436))) (node (node (node (lf 1237127) (lf 117661971955796) (lf 1237127) (lf 1237127)) (lf 8486285992611741450374) (lf 8707854109071898083468) (lf 3473717)) (node (lf 1812127763) (lf 35737416605737) (lf 53332555817045) (lf 3539313)) (node (lf 88520954929289) (lf 1531963) (lf 128108541313192) (lf 138548666662936)) (node (lf 35736342700049) (lf 106115691421873) (lf 2089150) (lf 109963377180726))) (node (node (node (lf 110511187370117) (lf 138553901154406) (lf 110511187370117) (lf 110511187370117)) (lf 25841543503907) (lf 123709085556881) (lf 3473729)) (node (lf 46732801187861) (lf 1482805) (lf 139103053766813) (lf 3441021)) (node (lf 102815008792731) (lf 103916399599773) (lf 8389500973) (lf 17046929436)) (node (lf 106113677861009) (lf 5704851525) (lf 3178761) (lf 117660227125306)))) (node (node (node (node (lf 1335443) (lf 15033983072) (lf 1335443) (lf 1335443)) (lf 3557138469) (lf 1477224663142154248) (lf 3473689)) (node (lf 253969) (lf 97318390243469) (lf 123709622509781) (lf 3473749)) (node (lf 30238247673875) (lf 104465954168982) (lf 123709823844560) (lf 14228185172)) (node (lf 121508719730837) (lf 11732412989545260630046) (lf 2040021) (lf 13087637548))) (node (node (node (lf 11074084997) (lf 17047289928) (lf 11074084997) (lf 11074084997)) (lf 88858040197222780681601030) (lf 119860593524930) (lf 3408169)) (node (lf 11879456909) (lf 16040468655) (lf 123709622395033) (lf 3457381)) (node (lf 7895918115861830975622) (lf 101716973658265) (lf 128108608413863) (lf 98966247473176)) (node (lf 12819112095) (lf 140200551833759) (lf 16712016057) (lf 13893009460))) (node (node (node (lf 40133852209157) (lf 138552693194836) (lf 40133852209157) (lf 40133852209157)) (lf 1333088032240467976) (lf 909391) (lf 3408183)) (node (lf 10403111059) (lf 4362477609) (lf 53332555767885) (lf 3375481)) (node (lf 88520954912905) (lf 1414164371814563866) (lf 893035) (lf 98966515908636)) (node (lf 88521357631641) (lf 7121298999747529801888) (lf 3187075) (lf 117659958689846))) (node (node (node (lf 110512261243017) (lf 17047715964) (lf 110512261243017) (lf 110512261243017)) (lf 32438747488291) (lf 51132995510293) (lf 3227975)) (node (lf 99516071190675) (lf 169328347742228) (lf 139103322218701) (lf 3383707)) (node (lf 102815008776339) (lf 139101174472885) (lf 16913375436) (lf 102265856147496)) (node (lf 1335331) (lf 117111747322053) (lf 3195149) (lf 138550948364346)))) (node (node (node (node (lf 1089541) (lf 16644595832) (lf 1089541) (lf 1089541)) (lf 99517145063587) (lf 128107668906183) (lf 3391773)) (node (lf 1433745) (lf 8707709976289488486540) (lf 123709622509769) (lf 3391835)) (node (lf 47832447000599) (lf 106115288719541) (lf 123709555343520) (lf 15033491552)) (node (lf 8117414157133615939724) (lf 140200686117051) (lf 1745077) (lf 123156845821996))) (node (node (node (lf 13221666949) (lf 15033172047) (lf 13221666949) (lf 13221666949)) (lf 127004935774371) (lf 14027432133) (lf 3309867)) (node (lf 14026940553) (lf 12819226791) (lf 9150562459341049888920) (lf 3285391)) (node (lf 18143619751945) (lf 136902151184553) (lf 127558852591782) (lf 10201096216)) (node (lf 1318945) (lf 35738356162593) (lf 208915598770268) (lf 126455917625396))) (node (node (node (lf 40134926082057) (lf 136353804124246) (lf 40134926082057) (lf 40134926082057)) (lf 97318121824393) (lf 1712209) (lf 3440955)) (node (lf 46730922074131) (lf 97318524526761) (lf 68725987057693) (lf 3473785)) (node (lf 7969822190145161576596) (lf 855787295844155546) (lf 68726792478765) (lf 13087506460)) (node (lf 123705863954585) (lf 869299194036617376) (lf 3293443) (lf 138550679928886))) (node (node (lf 24740957888517) (lf 96218878664867) (lf 1531274456545656852) (lf 3457353)) (node (lf 86321931657349) (lf 12416622757) (lf 139103053652125) (lf 10470088732)) (node (lf 981886983952621714) (lf 103915996946589) (lf 7449960495) (lf 109962437656616)) (node (lf 11476983971) (lf 954875284410613892) (lf 3211535) (lf 116561118134336)))) (node (node (node (node (lf 4630585349) (lf 2080963) (lf 4630585349) (lf 4630585349)) (lf 99517145063557) (lf 8560226109437932765320) (lf 3178785)) (node (lf 927837191354318982) (lf 4228259887) (lf 119311441666201) (lf 3342687)) (node (lf 100615582834835) (lf 106115288719513) (lf 23891640356) (lf 16644104312)) (node (lf 4228128799) (lf 140200686117039) (lf 991287) (lf 17047060524))) (node (node (node (lf 188423) (lf 16912449615) (lf 188423) (lf 188423)) (lf 127005338427555) (lf 15906480325) (lf 3211569)) (node (lf 7674638256168252833928) (lf 1450033) (lf 1558297154291458074) (lf 3408241)) (node (lf 1261025489527685128) (lf 9150449853405433594008) (lf 136904835915945) (lf 117657945423896)) (node (lf 35736342732825) (lf 1441187619047604256) (lf 208915598770268) (lf 102266795671606))) (node (node (node (lf 84122371432581) (lf 136354475212896) (lf 84122371432581) (lf 84122371432581)) (lf 8560118005452542083208) (lf 5436416017) (lf 3350935)) (node (lf 46731190542357) (lf 97318390276241) (lf 123709890978005) (lf 3219847)) (node (lf 1269787) (lf 106115557187741) (lf 8389501005) (lf 123155772080156)) (node (lf 123705863938201) (lf 1614019) (lf 3449251) (lf 109963645616186))) (node (node (lf 95117487743109) (lf 102266259734699) (lf 6376054807) (lf 3244363)) (node (lf 117108257235077) (lf 1499191) (lf 12913148743045081579550) (lf 12080021511)) (node (lf 51129237020685) (lf 9298010295745849426076) (lf 139654017630414) (lf 123156577386536)) (node (lf 2751766563) (lf 127008023060679) (lf 3326223) (lf 136352327729216))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11c2438c2cb0775 0x1f7c3f2887387ce 0x78c0e9809e90eb 0x21e6372864290ef) (w 0x1b94368487b8da2 0x177c322487d8dc6 0x174c365867e90ff 0xec2440c0010852)) (q (w 0x1a2a441c095012e 0x179433448858dca 0x221e36286ae8cd3 0x222e28f88898c8e) (w 0x174e00085d50ba5 0x60403e81630be2 0x1b7c2fb45d5830a 0x223600080910ba2))) (q (q (w 0x1992447c16302c2 0x224e36988918daa 0x2256002800f0445 0x1ad2326c6ef0c99) (w 0x1b9437146b58dde 0x16ec44cc663112f 0x22641de489b877a 0x226e0e4889a913b)) (q (w 0xa6c14b81f50501 0x227e02680be83eb 0x1b9a450c5e30d21 0x128441248a390fe) (w 0x229e10582ea914b 0x22a60ec81ed013d 0xbaa455c1e1013d 0x81417548ad841e)))) (q (q (q (w 0x2442ed85fe915f 0xa6a2ffc6710bb7 0x13142db48b18102 0x17d436e85e69167) (w 0x4fa02ec09100ba 0x7a404f48b5809a 0x22e626d85ba916f 0x1b8245dc8a10c91)) (q (w 0xe742e348bd8dde 0x190c372860a917f 0x192a461c13d1183 0x138c21748c58bca) (w 0x6fc1e148c789e2 0x232e36a86d29193 0xc3a329c5e50ca5 0x225c35f48cd823e))) (q (q (w 0x234633183c2919f 0x1b8c469c6e50d41 0x1a9246bc50911ab 0x22641e146a58d4e) (w 0x236e1c085c691b3 0xc3418881b5025d 0x17dc36f867c91bb 0x15d446fc0910852)) (q (w 0x127c42b48e18af2 0xcbc3c148e38966 0x165c42743338666 0xcbc3b848e58b2a) (w 0x1b5435648e78656 0xa24291863911d3 0x1c3c419809e91d7 0xcec19a87fe8e1f))))) (q (q (q (q (w 0x12cc255884c9067 0xcec19787b891db 0x12ac078815891df 0x23ce43c866291e3) (w 0x1aac2ee86630771 0x1434469868a91eb 0x23de1ff853691a7 0x16fa449c8930781)) (q (w 0x1a8428648f989b6 0x177c35148fb8bba 0x10dc1fb46a38a1a 0x1aaa21bc4230842) (w 0x23f635f86ab8dca 0xb6c04f48ff8a4a 0x18ee362863a9203 0x179430e49038dd2))) (q (q (w 0x24162f086468c3b 0x27a483c2350621 0x242e1568909835e 0xc4a486c6a70dd5) (w 0x244611c890f8732 0x1a3e35786c50d1d 0xbca1cac395013d 0x11d434885e30c92)) (q (w 0xbbc44485209227 0xf7c1f08420922b 0x171248cc015122f 0x191c178491b873a) (w 0x1ba248ec6af0bc2 0x240c2dc491f8d8a 0x1b5430c49038512 0x12cc2d946198d1a)))) (q (q (q (w 0x177c33283c29243 0xffc24449238da6 0x190c2ee88d0924b 0x190e2e388628bbb) (w 0xc3a468c23d04bd 0x1b9430b4927875e 0x24a62cf876c8c2f 0x11d2495c27b0529)) (q (w 0x150c2d9492d9176 0x8e404f492f8966 0x24ce1c8830e9263 0x24d613081f304c5) (w 0x24de1cf83a1013d 0x119428c493987a6 0x24ee1c083be88cb 0x24ba49ec5670b7d))) (q (q (w 0xea41a9492f8676 0x25061d3830e927f 0x21b24a1c59510d5 0xb5c04f49458b8e) (w 0xe561c98394928f 0xd624a4c27b06b1 0x85412c494b82ce 0xea41d5809e929b)) (q (w 0x75c0d78642929f 0x186e2f1861a8c87 0xd524a8c3a306a5 0xe0c1a5495386c6) (w 0x19f633e842892ab 0x12324abc8fd0b15 0x9e44a8495987fe 0x59c1d2835492a3)))))) (q (q (q (q (q (w 0xd4a4a8c951013e 0xb744a6495b84f6 0x178c348847692bb 0x1b5434645e38c92) (w 0xefa4b0c6e712bf 0x258e1c185bb1132 0xbaa4b2c20b0f71 0x25a629089679112)) (q (w 0xd4a4b5c0e505d9 0xad62c182bb056a 0x16e24b6c6d50dcd 0x1504200496f9146) (w 0x49c4924971880a 0x173c33d842892e7 0x2e4157809e8b9f 0x25d61ff84848cf7))) (q (q (w 0x14da4bbc127090d 0x22f432a4979847a 0x25ee0db83bc917b 0x27a4bec123013d) (w 0x21f42dc497f8172 0x17ec35b865c90fb 0xe3e048838f0cbb 0x79c171833507ad)) (q (w 0x33426081749303 0x26161c883549307 0xbca34ac6ef0d29 0x21ec17542f381ca) (w 0x16e24c4c5ab130f 0x9324c5c1c911b2 0x22641dd498d845a 0x26461c1898f8b72)))) (q (q (q (w 0xf441ec83a11155 0x21ec17648ab86e2 0xb2c2b0899090f7 0x265609383109327) (w 0x22da4cbc45b081d 0xfe429d41d783ae 0x22de2c4840b0ae6 0x177c4ccc6e70b79)) (q (w 0x224430645df8c8a 0xe0409d83b91337 0x2676188830d021a 0x1b644cfc6a70c21) (w 0x268602b85ab027a 0xa024d1c1b102ed 0xa6a158c2b103ee 0x21ec2d549a5811a))) (q (q (w 0x26a611a830c934f 0x11d20a3c14704b1 0xc8c18749ab81ca 0x166c43449ad824e) (w 0x26c61b985c0935f 0x11e24d9c127061d 0xf9c23a49b587ce 0x26e62ae851e936f)) (q (w 0x26ee07384d31369 0x4ea4d1c0cf1345 0xf9c29249bd8392 0x27060938488937f) (w 0x14944e1c6ab0c5d 0x18cc362860e938b 0x19fe33f8428938f 0xc424e4c59f0fb1))))) (q (q (q (q (w 0x1a3c23a49cb8252 0xfe429b49cd8a42 0x116c28649cf844e 0xf04448867493a3) (w 0x274e22d81c90822 0x22461e088910c61 0x18c2491c9230b55 0x71449146318daa)) (q (w 0x275e11e830c93ab 0x24434186dd0be9 0x17862f0863293b3 0x19ca4edc2cb13a9) (w 0x17dc04849dd90f2 0x277e16589228bef 0x18322f2c5e50c25 0x15642dc460d8daa))) (q (q (w 0x278648686108c27 0x16dc357c91f0d5d 0x278e357851c923f 0xb6404f49e58b72) (w 0x7841ca49e785c2 0x27ae11a88dc93d3 0x16e44f6c8cf0b15 0x27c64b0847293df)) (q (w 0x241431949f38b7a 0x241622d84108c67 0xbba4fac3e70a39 0x43c44649f78416) (w 0x12b42d941138226 0x27ee268847293f3 0x10822bac5751101 0x12cc2a189fd80de)))) (q (q (q (w 0x2806347851c93ff 0xbf2501c3e708ea 0x1a8c3694a0586da 0x21ba351c45b0b56) (w 0x16544374a078b26 0x282e16789229413 0x25864fd89610b75 0x1564506c87d0b55)) (q (w 0x284636885aa941f 0x2422509c6e30dca 0x2426188830f056e 0x285627684a308f5) (w 0x1844353864905d9 0x270c28f46118282 0x94a4c6c98d1387 0x3943084a178416))) (q (q (w 0xbb446081388c23 0x2306190830e8273 0x10a250cc59710a1 0xca417e44298d02) (w 0x286e26b85ba8d03 0xbb450ec8bb08e5 0x288624c8486943f 0x1f6247dc8fb0dc5)) (q (w 0x1f62511c85b0b4a 0x2442512c8690b46 0x170c4014911863a 0x1b8c2df4a278ae6) (w 0x1bc21246e389a2 0x17a2514c4b30a86 0x289c2c245e98d96 0x156437186e50d7e))))))) (q (q (q (q (q (q (w 0x1b8e2c787f70ff6 0x1b8c513c59d0ffd 0x28ae105851e8dc7 0x39439a892f0ee2) (w 0x1b5434686ad13f6 0x15642df85590dce 0x16443d2845b0fea 0x1a362c787f709a2)) (q (w 0x1564356c4d10b7d 0x1b54517c6e7145b 0x1a3451346d38da6 0x2346c7fb0dc6) (w 0x6622e6c6dd0b9a 0x652371c08103b6 0x9ec0fc4a2782d6 0x85413d82929463))) (q (q (w 0x19144b685ba9467 0x12c246464585da 0x394322496d808e 0x28de11e8312946b) (w 0x14d251cc04d049d 0x16fa51dc23b0afa 0x24342df4a3d9426 0x49c0ad46918d22)) (q (w 0xeb41d7809e921b 0x290624d8976947f 0x2402521c59d0ff2 0x22fc39a490185c6) (w 0xe6c1cc809e948b 0x292624f8974948f 0x42a525c1b5013d 0x47c0aa4a4d806a)))) (q (q (q (w 0xc340918930949f 0x114c29c4931861e 0x484243453988aa 0x294e2cf87c094a3) (w 0x18ce17786330499 0x2956335864b05d5 0xfda52bc33507b1 0x2040c843f787be)) (q (w 0x16742cf87ce94b3 0x297649b89c894b7 0x17ea52fca130b75 0x197404845fb8d6e) (w 0xb4616182d1071a 0x1e2a1c6c4c514bd 0xd041e9465d8b3e 0x13142dd46b785ba))) (q (q (w 0x298e092848a94c3 0x299622b85730b11 0x231a533c0e70c89 0x187a463c7c50f96) (w 0x187e04885f50dba 0x21ca534c5730b09 0x172a345c6e50d16 0x29b62c48a6b8ae6)) (q (w 0xd9c4a84a6f88b6 0x287650e82ee92a3 0xc4a538c0e5134d 0x82c3954a73873a) (w 0x29de037815c94eb 0x291a53cc31f07b1 0x29ee1ce8727108a 0xc5253ec9f10b75))))) (q (q (q (q (w 0xa5a53fc0470092 0xc3a221c4410886 0xd441494a818256 0x27a541c367032e) (w 0x5ac1aa4a858576 0x2a2616f809e950f 0x297a533c4db14cd 0x126c2434a8b89a2)) (q (w 0x1fec5218a52951b 0x136c52f4a439516 0xd40b58108951f 0x2045418199032e) (w 0x290c53887349507 0x2a46094830e9487 0x2722485c0b91215 0x13443224a93872e))) (q (q (w 0x2a5637786548c8b 0x1fa4176834b0c82 0xf640a98512952f 0x34c0af8645152e) (w 0xdc404086e3032e 0x196a0a9ca930702 0x57c376834b0cd6 0x54c52e465b8b76)) (q (w 0x2fa0a9ca43071a 0x54c1ea4a5d82a2 0xdc453c8a4306e2 0xe7442241539486) (w 0x167c3e5831f079e 0x54e521837102a6 0x29e61b88a830729 0xa4a541c06104b1)))) (q (q (q (w 0x29e41ea4a938502 0xdc41c6846d05ce 0x253cc1531486 0x57c0cb45d18ba2) (w 0xe0449b834b0102 0x190437783d50caa 0x1efc07282ed0fb2 0xe3453c859f0e62)) (q (w 0x19560a98a4306e2 0x195632a859f0f95 0x290c1b8839107a9 0xd45494a798caa) (w 0x6640668109000e 0xe645238081032e 0xb9c53c83d506e2 0x290c1b8838d08da))) (q (q (w 0x21120a9c65502a6 0x19540a984551236 0x17ec04841539486 0x27f22fdc6090733) (w 0xffc299465587fe 0x39418f872893fb 0x192c1ce82ed07ae 0x167c33587510ece)) (q (w 0x192e53385ab0db6 0x192a53cc39d07ad 0x14520a9ca4302a6 0x260a325c5c914ca) (w 0xf8420141898312 0x10061f084008807 0x160a202c3e10809 0x11542bf458388aa)))))) (q (q (q (q (q (w 0xfd61ef83f48aff 0x9121efc3df07e5 0x11542c042458092 0x91e024824687e7) (w 0x4b2124c0490491 0x11c098412d808e 0x4be023812e8263 0x1c2228c45108d5)) (q (w 0x115433d4071808a 0x46601f811888d7 0x118a08dc03f0235 0x10c1fd44638892) (w 0xff602183fc87f7 0x16a02cc03d00b1 0x113427f405b807a 0x15ee227857a89ff))) (q (q (w 0x8ba118c0410461 0x104119422f8082 0x16061f089708467 0x10da02ec03d00b9) (w 0x115415a4437922e 0x44e01f8112856b 0xb4233dc3231261 0x176400042d1859e)) (q (w 0x62eb80008bb3 0x2422ebc5f90121 0x17f404845f58bea 0x17e630280c88123) (w 0x3222fec6030191 0x1a5c25f40c98c02 0x180636685a6897f 0x3222d3c6c90b4d)))) (q (q (q (w 0x1b1433b40c98dde 0x181636286c28c07 0x17e233bc6a70cf1 0x1b9425f45f98d4e) (w 0x19d636a8674897f 0x18f22fec6d50bf9 0x19ac31a463d8cd6 0x17d636e85f48c6b)) (q (w 0x17422f7c6df0bdd 0x1b7c33e45d18dbe 0x19be365866e8cd7 0x169a313c6cb0c4d) (w 0x1a7400045a78d96 0x24634e80908003 0x17ca2f5c65f0bd5 0x197c31145f38cbe))) (q (q (w 0x18ae32f862a8c47 0x522ecc65f0bb1 0x10b400a43e187c2 0x197e3c78014885b) (w 0x5233cc7750029 0x1d5c00a467d903e 0x1a7640980148d2f 0x52353c80b0029)) (q (w 0x1fcc00a46c38f52 0x1b263e280148d8b 0x52365c8170029 0x206c00a46cd8e72) (w 0x5640780148dab 0x10ba008c011085d 0x4c21740098012 0xfee1ee83fa8027))))) (q (q (q (q (w 0xfea1eec3dd07f9 0x112c1ee43fb8896 0xff6229840287bb 0x1012200c4530801) (w 0x12c1f0440388a6 0x1016229858087c3 0x19e2217c6fd0cbd 0x1c9c33e44538df6)) (q (w 0x197e37b86968b03 0x1a9a33cc71b0d39 0x1c04361467d8e26 0x1a7638586c48d2f) (w 0x1b2a353c7050d91 0x1bcc36646c38e3e 0x1b2639186d48d8b 0x19fa00ac7170029))) (q (q (w 0x10b2365c5d30aca 0x59c1ab417382e6 0xb84216c395013e 0x2fa16cc35d05b2) (w 0xe9c1a946cd80c2 0x59c1d283568dab 0x26bc1208580874b 0xa34145803a8dbb)) (q (w 0xa362b7829a8517 0xf3c4f38123061d 0xd761c8835d063e 0x22c234fc5db0d3d) (w 0x154446f46df86ce 0x20414946e5858a 0x33c09846ef86ce 0x1dcc44646f38362)))) (q (q (q (w 0x7140c046f78ef2 0x9a41a446fb89ae 0x20ac2c6882c8dfb 0x16342c887ba8e2f) (w 0x1ce6165858a8e37 0x112e22585ff07b9 0x162a2ffc6310d81 0x16343f747578592)) (q (w 0x4c00886c28eeb 0x1ea626384fe8f1f 0x1ef23e2c8db0f79 0x15c4cb47f38b8e) (w 0x4c008865e9017 0x203e1ff841c8cbf 0x5da409c2c70775 0x205e0cc819701e6))) (q (q (w 0x183a40dc1030331 0xb3c4e946038c06 0x15744df460f80ae 0x22c616783ba903f) (w 0x245e17688790cc6 0x1d1c3f780e50706 0x24c638d858d109e 0x25c608180f30d85)) (q (w 0x21ac4c1c5950f71 0x245a4e9c931132f 0x1fb41c189d301ca 0x245e498884d0e8a) (w 0x4c00880090d2d 0xbbc4ee84109263 0x144a4e9c20b07ce 0x223c1a549dd8932)))))))) (q (q (q (q (q (q (q (w 0xa1403a807704d6 0x18ec3208a950512 0x1d606e82e90c8e 0x32203bc5c70f3d) (w 0x15c12940c9821e 0x223e2a685c085d3 0x24e23c7c0090f1d 0xd0449cc3d905c2)) (q (w 0x1c7c41e83730b2a 0x1ee444588ae9487 0x17042a6859512ca 0x299617f8a430f36) (w 0x2a5437e855d00e9 0x1d8c10288af0c82 0x29941b783750f72 0x20ec38e88150592))) (q (q (w 0xbfc521879b0e8a 0x251203ac7ff10da 0x163403a86fd8702 0x14f429a4075922e) (w 0x1d43ba87ec915f 0x1dd61f3852080eb 0x394327887913ed 0x25160868306922f)) (q (w 0x127429b8489044e 0x274a521c53d07fe 0x290c416805708b6 0x16942d1885910ce) (w 0x213c46d891701ca 0x169442c49178e8e 0x245c43089dd13a7 0x1d4435871b10de)))) (q (q (q (w 0x245e22b851480eb 0x10a2521c5730b0d 0x1764532c4c7099e 0xf5c15783f29527) (w 0x91a54bc39d0b8a 0x134c2394a99856e 0x443534a9b81be 0x2a763e580130012)) (q (w 0x170a3e2c7c50775 0x147a54fc5870ae6 0x1ebc4984aa1840e 0x1f1616787c49263) (w 0xbb2551c6ab0ce5 0x290c2e24aa58bba 0xfc01e813c954f 0x197e004865e9553))) (q (q (w 0x17b2555c4830621 0xa1403d826d0b9e 0xe0453545cf8512 0xbaa556c3bb0b0e) (w 0x2541724aaf91e6 0x131c239409d813a 0x2ace2a7851e9563 0x21b2066c0cd0211)) (q (w 0x2ade3ea8ab5917e 0x21e433186fd0775 0x2adc3ff82cf05da 0x1d1442687b901ca) (w 0x1bf603a858d0b2a 0x21ba55cc8bf10dd 0x198c1dd83810b8e 0x200416782ed10f2))))) (q (q (q (q (w 0x213c3dd80e51572 0x2ae62c887d70e8e 0x21aa55dc20b0ee9 0x1d603a86fd1572) (w 0xbf237ec54d14d1 0x16343c14a698442 0x1d603a8ab98f0a 0x2acc29283eb0cd5)) (q (w 0xb041c283ba957b 0x2b061ed8474957f 0x133e22c84cf0a0d 0x141e224844d0a15) (w 0x16aa561c3850781 0x6ec449c2cf1126 0x113c2c44ac5870e 0xf409f4ac78892))) (q (q (w 0x4dc1294ac9807e 0x17dc2bb867e9597 0x942566c5d10ba6 0xef2567c24d003a) (w 0x71c0a04ad1838a 0x7fc28f405180a2 0xb24167878c83ff 0x2b561c085c495a7)) (q (w 0x25ac0e487bd1126 0x2b5e2d586db118a 0x1e8256cc9f70f49 0x27dc3de4adb8b3e) (w 0xb3c5218ad695bb 0x290e2d586d70c0a 0x2b7436b8605153d 0x2a7e2d586db118a)))) (q (q (q (w 0xf641ea839d0681 0x2b6454f8ad7857e 0x231456e85a91486 0x1ed254fc5ab0db6) (w 0xb3c4b5858b122e 0x2b5c2c34adf8a9a 0x2b7c56c85c30ae6 0x17042a68add153e)) (q (w 0x181436d88c50b52 0x2a7e2ca85ab0dae 0xb3c56bc1c91245 0x25ac33487c495b3) (w 0x1f162d586db118a 0x1e2456ec55d1541 0x25ac3e287a506e6 0x1b6c4628595153e))) (q (q (w 0x1f162d586d10d56 0x2a7e1ba8ad90f49 0xd04570c0af07b1 0x2b8e2e2891b126e) (w 0xafc040893707a9 0x2b8c2b985870ae2 0x15342228a430f4a 0x1d3c54f85c10332)) (q (w 0x165438087af0f7a 0x16ac36b86050b52 0x15cc48b8584888b 0x153456f87a515c6) (w 0x1ebc38085c10332 0x81c56547af8f6a 0x1e9456987891246 0x1d3c3d7837506fa)))))) (q (q (q (q (q (w 0x37c22285950f7a 0x16a43e280d301ca 0x181436d88c50c6a 0x210a222c5ab0dae) (w 0x144a3d7c3810b8e 0x6fc49147c5892e 0x11162228074922f 0x16543978a7505d5)) (q (w 0x11142d586db118a 0x82c4c4444580ea 0x222c17587b09487 0x153447287b10416) (w 0x6fc4ef4a9f8b82 0xdec3fb87930eb6 0x1f32565c36f06f2 0x290c3d84ad3917e))) (q (q (w 0x111439e8a9f1596 0x44364444580ea 0x210642080130012 0x162c15389d908c5) (w 0x166c2bd49d98b0e 0x1ae615380910d72 0xc3254fc39d061d 0x19aa565c317073a)) (q (w 0x2ace5598abd0ab6 0x16ac36886ab15b9 0x15de2bb8586957b 0x39436d88c513ed) (w 0x7245614adf8b56 0x40c043803a9587 0x46c12080c10d92 0x13430481fb062a)))) (q (q (q (w 0x17dc559810d0702 0x26f444981410732 0x19a40e48ac31562 0x245c3b28ac50d56) (w 0x16742f28051059e 0x11d41f1859b10ce 0x2af43ce86d1110a 0x1b6c462896b0f76)) (q (w 0x20fc2cf87d70b56 0x94208dc7211032 0x20b42a580570d72 0x115c24b85890b16) (w 0x46c43085150a26 0x20fc390859d10b2 0x2b1436b86050c6a 0x1b6c2f28051059e))) (q (q (w 0x46e3a387ef0b56 0x1454289849708a1 0x2340408ad910c2 0x1b443558add0f3a) (w 0x216416789170eca 0x34c0cc85ab0b3a 0xb3c48b87650236 0x2af43ce411b8e8e)) (q (w 0x245c3b2811b06ee 0x23144b587bb059e 0x213c3a385ab0db6 0xf4a08dc075088a) (w 0x1eec3b2831706da 0x1b444428adf1536 0x18262cf87d70b56 0x1814304864b10c1))))) (q (q (q (q (w 0x1f5c1ce85ab0dae 0x25ac3dd46098b3e 0x1822325c3d7062e 0x1f5c1ce864b057e) (w 0x16ac36d88c50b3e 0xa36215828c8c13 0x1d1c427860910dd 0x1d4222811b1002)) (q (w 0x25ac2ca876a8237 0x23143c2877b0e56 0x1db2222c5ab0db6 0x1d2304c59f117e) (w 0x237a03ac11b088a 0x16da08dcaa91582 0x52222c4d90abe 0x192e3af80f30206))) (q (q (w 0xb3435cc1c70785 0x1c9440e88de922f 0x2b060fe85d09553 0x1aac1f6820d0a41) (w 0x2b1612085349587 0x1d256fc15f0329 0x16ac36888970b72 0x15da03ac0750ab2)) (q (w 0x66c1a542c38586 0xa9c150824c8aef 0xe1c2bb83bc95c7 0x2b9636d85aa8aef) (w 0x226a573c3dd081d 0x23a428e489b89a2 0x1eac29e87b695d3 0xc841ce83d295d7)))) (q (q (q (w 0x118422c88e095db 0x2322230c58b0b0e 0x4a449248c9859e 0x24e61b5893891c3) (w 0x14dc29982b90489 0xae62b38aa0848b 0x16ec373895f10e5 0xbaa578c4d115df)) (q (w 0x82c451c5b91146 0x233c2c24af38ab2 0x1ba42dc4af58b72 0x2be62b38af7910e) (w 0x25bc1794afb8572 0x161a179c5590416 0x23144b54afd919e 0x27ec580c69315ff))) (q (q (w 0x23642df4b0381ca 0xb242ae898c960b 0x4444464b07840e 0xc6c1884111822a) (w 0x15562aa8aa0822b 0xc34187824312f9 0x144a4bec31f148e 0x234c4da4b0989be)) (q (w 0x82c48a48d388b6 0x1f42f785f6922b 0x17be0c081850346 0x1212585c5a30fad) (w 0x7c4894b0d8932 0x844177401d803a 0xbbc01589aa803f 0x5043058879110a))))))) (q (q (q (q (q (q (w 0x1492015c0e1003a 0x182e1f389b50d1e 0x16e2489c8f312d5 0x18143334b0f9132) (w 0x18460e486109623 0x56c0ac81db0215 0x2c560de83bc9627 0xb3c1744b178716)) (q (w 0x27ae18c89ea9633 0x245258dcb110b0d 0x1a3c238491581ca 0xaec1f94b1d8a3a) (w 0x1fc258fc5c70b86 0xb8c1ec4b21917e 0xfca592c1e11647 0x2c9e2e185c7075a))) (q (q (w 0x2a92594c55d0b0d 0x1ea552c1c501ce 0x142a595c5f50bda 0xf9c4d54b2d88b6) (w 0x2cc64f383d0965f 0xc84576839d03a2 0x106c0f3815a95db 0x2c8659087da8837)) (q (w 0x2cce2c786ad0fc9 0x14642e281b71275 0x115c3f885bf098a 0x1b042c3858b0ae6) (w 0x1e8a49dc6650dce 0x147c1058b358b22 0x12b4167893b11d2 0x2cde2ac89ee9277)))) (q (q (q (w 0x2ce6018803904bd 0x2cee016803504bd 0x16ea46ac8d50b75 0x3944fd48d791ae) (w 0x25862688960967b 0x16e2372c6e50b71 0x82c1264b3f8aa2 0x14925a1c2cf1683)) (q (w 0x2d1e1058b4595ee 0x14fc5a4c5a10fd5 0x2d2c24287e69697 0x1c242a18b4b87fa) (w 0x1b9c5994b4d8b66 0x24ec28f87e911d2 0x2d343b785470416 0x16cc2c687ef0ab2))) (q (q (w 0xf9c5a345479642 0x1dbc3ef893b8ab2 0x16cc2a3853f0a7a 0x147a2a3c58d0fde) (w 0xbcc3994b218ab2 0x151c19283270ede 0x24522a3c58d0fde 0x12743ef4b3387ce)) (q (w 0x21d25a6c3e70fce 0x156423684d11402 0x25e243ac3e7080e 0x1dbc5a48b4f8a7e) (w 0x1fa425887331666 0x1c243f3840110ea 0x101c2c687ef0a8e 0x126443a87e89693))))) (q (q (q (q (w 0x16343f785471692 0x2cf426886909693 0x12cc25687330fd2 0x1fbc2ac8b490fbe) (w 0x16fa2a3c5470b1a 0x291c59849ed93da 0x28aa598c1e103a2 0x21e41754a2b8ab2)) (q (w 0x2d2650b862f167b 0x17dc2e880d505d9 0x2d4e276851296a3 0x151c5aac58f0fc9) (w 0x27b616489ec8a8f 0xe7448d852d0619 0x151e2a38b349237 0x13ee27e84fb11bd))) (q (q (w 0x2d5e16681cb0785 0x2d6635988c5114d 0x1e8a5adc20b137e 0x163c3f285911276) (w 0x149249dc58d0fde 0x72c46f4b5d8ab2 0xeec1e18b170712 0x2d86442847096bf)) (q (w 0x16e421a84c90cfd 0x13242dd44358b76 0x2d9629f85b296c7 0x2d9e2c685590fdd) (w 0x2d2a5b4c4d50dc9 0x1fa425885b30a7e 0x16343f7870910ea 0xcec2c787e5080e)))) (q (q (q (w 0x1474551840a90eb 0x24ec43a876e9547 0x12842d948758e66 0x21d449787de9277) (w 0x2bcc3d148758e66 0x2d2e2c687ef0b22 0xeea43ac8750ede 0x15cc2e48b6b8702)) (q (w 0x35c07185d08b93 0x2dbe33483ba96db 0x28aa284c4d10a11 0x25d2444c9f71112) (w 0x8a44464b71893a 0xcdc2d94b738456 0x4e40728b5496eb 0x1dbc43a83310f46))) (q (q (w 0x230c4b541399696 0x1efc59a811701ca 0xcc65aa88750a8e 0x1fba461c88513f5) (w 0x16443d1858d1606 0x1f7a5bbcb5510ea 0x1dbc5b3854313ea 0x298428947df9696)) (q (w 0x121c0868139036e 0x16343f787df0b66 0x21fc3738647110e 0x21d42c887a312d6) (w 0x2ddc3f4849916aa 0xf6209cc3310fce 0x6d4542433183ca 0x171c2e184871106)))))) (q (q (q (q (q (w 0x1c242d287e70932 0xed42a387bf0fc6 0x1f8e0e483c28e13 0x1f8c441c7090fd1) (w 0x28b43f24a6190ea 0x225c38487e90b1e 0x16343f78a610cc6 0x13445b385be8e13)) (q (w 0x16e2530c58d0fde 0x13245b44a858aae 0x2d525b3c38b0b76 0x13445aa4a6194c2) (w 0x1744e8858d0fde 0x1a9458b83bd0712 0x298437686eb0cd2 0x2d2c2a387bf0fc2))) (q (q (w 0x21d40e48709014e 0x2d5200dc1390036 0x7241de86631186 0x29862c687ef10ea) (w 0x1bb446282ed1669 0x29c00d8a6116ce 0x151c3df87090272 0x1f74383858d0fde)) (q (w 0x2d3200dc8830fc2 0x1f7c2d984750b4a 0x192432388a1110e 0xcdc43a80e512d6) (w 0x6c3ed8b4b0ede 0x2cd45aa85470f7e 0x23ec2df401b8fe2 0x151e0b484c28273)))) (q (q (q (w 0x2a605480a50a15 0x142e00d85ab0fd9 0x1c260f081d1013d 0xbb23efc2030ba5) (w 0x80c10885d101b2 0x6c49187ec8fdf 0x1f9c52087be90eb 0x6c3f6859d0b3e)) (q (w 0x8f4191830c9107 0x6fc441873291f7 0x1fb44ea87e910ea 0x21ec28548758036) (w 0xe2c16985d690f7 0x1c1c3f088fb0f7e 0x1dbc14f83810e66 0xb142fb4a618fd6))) (q (q (w 0x29841de81b90386 0x36406e85d30ba2 0x142c36d866910f6 0x1c1c3ee87e110ea) (w 0x36610582110406 0x1c1e00d859b0fd9 0x3623eec6270bad 0x261c28540d98e0e)) (q (w 0x6b40ac40d981b2 0xb4c1e1470782ba 0x234243ac1c30fc3 0xe7c2e2487b8646) (w 0x39c17748d18afa 0x142c105898694c3 0x13342dd450b8ede 0x8f40938a72899b))))) (q (q (q (q (w 0x16743f587e70fe2 0x261e00d87ed0b36 0x29ce09384950915 0x27c59ac1230625) (w 0xcd417182db148e 0x1ccc06e89a69697 0x167c3df831d130e 0x3643ed801b0fda)) (q (w 0x83c4c440d98a16 0xacc15b81f88a17 0x6ae0d5897e8fb7 0x100232fc7590cbd) (w 0x1aac29044198832 0x1d661f385890d7e 0x1cf24bfc2ad1511 0x8924c3c0e701ba))) (q (q (w 0x984002800f05be 0x120c20c88dd04be 0x16cc112c04b0622 0x12c18881b5013e) (w 0xc3429a82bb0a72 0x14fc11e859112f2 0x96c05a825e8833 0x242c526815c8907)) (q (w 0x1a420082610966 0x120c20c811f024e 0x12c15d81b5013e 0x25e429a8311061a) (w 0x8f429c858f0b22 0x1a3440044198a7e 0x136c23945398ff2 0x14be29783fc8d1b)))) (q (q (q (w 0x26260ab802d02b5 0x9c633f82710bad 0x13e070804f0281 0x64a097c1b1025d) (w 0x2232044c0f70112 0xedc1a481f1053a 0x1b413141b18396 0x163c2c887b0853b)) (q (w 0x29361bb82fc8cff 0x982544c8bf0fad 0x1c225a6c0450092 0x1e525aac3cf057a) (w 0xfda5b4c7f90596 0x136c53e43f7887e 0x27ca5bbc0df14fb 0x2dd24f9c0df09b6))) (q (q (w 0x16025bac543095a 0x8925bcc217043e 0x233c2db4225847a 0x233e2ac84d10b0e) (w 0xc42097c0cf025d 0x8741314b7b847a 0x156457b8b2096fb 0x8e41d6830c95ef)) (q (w 0x70426b813896ff 0x11c02483108273 0xfc61f8803a8383 0x1afa5c0ca3f0b8d) (w 0x116c268858516c2 0x2e1629585c29707 0x16f25c3c20f05e1 0x116c09c49e393c6))))))))) (q (q (q (q (q (q (q (q (w 0x83c48e851e8273 0xfcc2e14b898aba 0xf441cf87089717 0x2aac2004b8d87b2) (w 0x2aae5a7823d0096 0x2e3e18881b50619 0xf961f283e91101 0x117622e81cb0a19)) (q (w 0x16fa440c1290919 0xb6c3844b91912e 0x98a5c9c3d107a6 0x26e25cac2e300c2) (w 0x12c2004b97841e 0x23760e088dc8803 0x2c965c98b25148d 0x8f447bc54111ed))) (q (q (w 0x123420b84869733 0x2a0e10e8a82882f 0x1e6a5cdc3910619 0x22043614b9d841e) (w 0xa76171829c9103 0x16025a3c559168d 0x2e7e42280130022 0xfa61f482110a41)) (q (w 0x254034813102b5 0x103c301813e9743 0x2d865b086728c07 0x287607384d31439) (w 0x2e7e4228009173d 0xf0c1c281cb0bad 0x6c3f64ba38776 0xff602583fc8037)))) (q (q (q (w 0x1012201c04b0805 0x12429744058096 0x1e3e41e878e8a5f 0x112a36ec6dd1391) (w 0xc9420c40438086 0x112e16f8a828833 0x24223f6c49f12e5 0x1be437b483d8382)) (q (w 0xd7e1af842c8def 0x27aa216c8431551 0xdc45764909801e 0x2a0e18e8b2493d7) (w 0x44200ec0e90039 0x1045b94111807e 0x113622684fa9553 0xf9227dc3711661))) (q (q (w 0x113c56643e587b6 0x11865638460959b 0x1b924eccac713b1 0x35c06446e585a6) (w 0x35e00689088193 0x2762484c09707e5 0x39c50f49d98082 0x22441284aed89a6)) (q (w 0x2c9610a8a309123 0x2cc610c82210d91 0x2dce2c88b330f75 0x44c336845f15cd) (w 0x4fc0718b6d022e 0x8a430686750282 0x2244332822d0456 0x38e16780570782))))) (q (q (q (q (w 0x732089cb731059 0x126c28941178c3e 0x8b618f830e8453 0x174a30fc5eb0ce1) (w 0x237a0fec20903fa 0x13542df42098992 0x2dc49b466d8aca 0x292a573c0450a2e)) (q (w 0xf641e982ad016a 0x5b41aa4a4b808a 0x2dce13c829296db 0x16ca2efc5df05e1) (w 0xa4a5d2c3390962 0x231c28a4ba784ee 0xd5e1c98356918f 0x231a5d4c39706a5))) (q (q (w 0x2e341e98937017a 0x1f2e38287cb03ca 0x147c06981fb1409 0x1b9c4af88e913f6) (w 0x1f62463c4d10b6e 0x156446387d10f96 0x1f323e5c5950fae 0x147a3e5c7cb0b2e)) (q (w 0x39423948c791d2 0xd9c0b68948940b 0xeec47988a69293 0x1284259840091e7) (w 0x8fc377835e971b 0xba2377c1f303ee 0x20043b88559138a 0x2d72174c7350fea)))) (q (q (q (w 0x2d1c3d549c58d56 0x27164e2862f1632 0x27164e28b470e5d 0x27143b5891d16b9) (w 0x27161b3895a923b 0xeca5a3c4f50025 0x26325d5c2ad05b2 0x15b40094bad859e)) (q (w 0x2ec64a48012975f 0x28cc5d9c08d0025 0x2eca5dac94906ce 0x100429d4bb39292) (w 0x1fd416788f2976f 0x23cc3fd4bb98f56 0x662479c77f0f6a 0x2d1c0cb4bbb968e))) (q (q (w 0xeea5a3c94906ce 0xb3c3b54bbd955e 0x198c3558a2a977f 0x168c3e04bc19162) (w 0x2c4658883ba9787 0x14425e2cbc30ff9 0x2f043de451189da 0x2f1e4378bc19006)) (q (w 0x1f525e4c7870702 0x2f0e5e188930b46 0x21945e5c59f0fa5 0x24a43c14bc39786) (w 0x2f241d38bc3179b 0x2ed44f481b70702 0x342c785971216 0x2ed64d7886c93d3)))))) (q (q (q (q (q (w 0x19925e1c3671752 0x1e1a5e4c8b1118e 0x166c5e54bc7978e 0x1e0c5d687d49797) (w 0xe9c5e587ff10ca 0x164c5e18381178e 0x2f0e2ac886a975b 0x2f0c2ac859b10cd)) (q (w 0x9ec2c78bad0b1e 0x1eda5d6c5970b26 0x1e025e3c20b0b36 0x1e0a5e3cbc70b36) (w 0x163c5d68bc712ca 0x25fc5194bad8b2e 0x27a45a381b3175a 0x2ecc1b3800d0b26))) (q (q (w 0x15340fd851e92ff 0x251a4f4c2970526 0x251e0068a3305be 0x25fe1b3897f12b5) (w 0x2eb63c386d51251 0x9ec5d64bc786ce 0x2eb62c7878306ce 0x1ee2592c2371649)) (q (w 0x270c1264bcb95b6 0x1f5a5e5cbcb0416 0x2f464358bcf8b3e 0xa6415f854d1795) (w 0x89c0f982410526 0x163c2cb836704f6 0x25fc5928bb3175a 0x164c2c78bd09797)))) (q (q (q (w 0x2f4c36a886e97a7 0x2f4e13d859306ce 0xf8c1f7891d05d1 0x3ec0c48013088e) (w 0x6cc0fc81fb01a6 0x27c05e8bd31776 0x242c1568b470366 0x252415f82d90522)) (q (w 0x164c2cb8367001a 0x7e44e28b251766 0xba613d897f1796 0x2f243ff8ba910d9) (w 0xe444e443ef8702 0x2f24401491d9752 0x1b545e48a52968f 0xfbc1c0891d168e))) (q (q (w 0x7ec17482970a9a 0x163c4e28bcb03f2 0x2ecc5d6836704f6 0x21ba174c97f164a) (w 0x2ebc43743ef9752 0xb644bfc297123b 0x344a4827b1766 0x247414c4b4786ce)) (q (w 0xd9c4a4827b1766 0x34c1f189cc923b 0x4c27b8199088e 0x242c15682e5017a) (w 0x7ec5a3886f06a6 0x2ecc48e8291042a 0xd9c006894904f6 0x2ecc4bf82e910a2))))) (q (q (q (q (w 0x24761b3894904f6 0x162c1298457113d 0xa5c149854d03f6 0x93411381f8913f) (w 0x2b941c08b6e92ff 0x2ebc14b82bf14a6 0x1b545d48949179e 0x9ec1b383531766)) (q (w 0xc9c4ca491d923a 0x203e24e880e939b 0x1ec43da83e70c1d 0x4a307c72f0f56) (w 0xd9c2e0894909ee 0x1cd459987f495cb 0x2dbe2c1853a968f 0x2eb636a89cd0802))) (q (q (w 0x116c2e185730eb1 0x2eac00984f110c2 0xab41728095175a 0x21ac15f81f303f6) (w 0x1d1c14b82d9123a 0xba4427882d1666 0x8643dd800d1292 0x9ec14c82150f0a)) (q (w 0x1d6657283671766 0x256a157c2af0b05 0x4a3acc3670eb2 0xba41fa8759088e) (w 0x1d665d980071292 0x2f417282ad12b5 0x3414b82d90eb2 0x2ecc13d8299042a)))) (q (q (q (w 0x16943eb475986ce 0xffc42c82af0daa 0x1d6429e85350a6e 0x2474435829703e6) (w 0x2ecc13d829915ca 0x1b54585475986ce 0x1d645d6c86710de 0x1d661b3827b15ca)) (q (w 0x270a572c38112b5 0x9ec105897f0416 0x65a4bfc2bf0e36 0x252c4a349c38882) (w 0x1534148897f0f0a 0x1d6448e8baf10d6 0xd9c4a4827b1766 0x1784302889e9297))) (q (q (w 0x21bc4a789f70c8e 0x1e143dd8801059e 0x2ebc0cc80d306a6 0x28cc00689490eb2) (w 0x2ecc4a582930432 0x1d1a44fc36704f6 0x20b42008b33139a 0x25fe29a853b0a7a)) (q (w 0x227c5ddc4430025 0xd9c13d89491296 0x20b447a89be913f 0x200416785350a7a) (w 0x23d60db83810f0a 0x44c2d2880f10b1 0x10ec0ed80b30e8e 0x23d415a8013129e))))))) (q (q (q (q (q (q (w 0x21ac427854d0fae 0x1e1417483f7123a 0xa4c0f981fb1466 0x1d645d78bb31296) (w 0xd4c00680071292 0x44e1b3827b113e 0x44c36a82b512fd 0x247443582e9109e)) (q (w 0x1eec0f98a330f0a 0x2ecc4a582930432 0x1d645d7827b06ce 0x9ec1b38bad1292) (w 0x44e4a48759175e 0x44a44fc3211735 0x9ec3ac8baf07de 0x1ef2089c3671292))) (q (q (w 0x131448f43ef8432 0xfd43d58447137e 0x11921fac7b10ab2 0x233c47984f1095a) (w 0xfd429e85350ae6 0x253c05e83810f62 0xfbc1a980131216 0x1c4a4821503f6)) (q (w 0xa5c16c82bf05d2 0x9ec0068bb306ce 0x6621fac1130432 0x1b9c4fb80d31166) (w 0x156435988e9118a 0x203c278853888cb 0x26fc1f187f5088e 0x2d405e846516ba)))) (q (q (q (w 0xab45e482e50fee 0x16d41a983811216 0xa5c16c8559042a 0x44c0fd800d1766) (w 0xfd41b3827b05d2 0x2b945e443f59762 0x14f415a853488cb 0x15cc4e68bb68eb3)) (q (w 0x1b0458c85870e5e 0x26fc35988e90c6a 0x1e943d88bbf0f56 0x11945a387f6901f) (w 0x10041d18b6e9167 0x22cc19389cd061a 0x1b5444f8759101e 0xe8e2a6827b06ce))) (q (q (w 0x203e1b384651005 0xb3c12985ff0b0d 0x56c289804d0a72 0x14dc2d685af0ae6) (w 0x16d437984010a76 0x134430545ff83f6 0x2ee45e487f70ff6 0x66406985ff13ba)) (q (w 0x17fe1c081fb03b6 0x21dc459860f0f49 0x2eec2ff81090332 0xd641c083a9129e) (w 0x1534007880f06a6 0x9ec1fa82910746 0xd9c00680071292 0x44c0fd8219042a))))) (q (q (q (q (w 0x14e22ffcbb305d2 0x146229cc5b51792 0xaec29c8877095a 0x110c0fd81130702) (w 0xd9c00689490026 0x4c21d895b04f6 0x14f429a853707fe 0xfd4148854d0bfe)) (q (w 0x256a29cc3671292 0xd9c00687090726 0x13e622184f88727 0xf541ec8a5d0729) (w 0xa5c5d8843b0bff 0x16d427c81990212 0xa4c10c89490226 0x9ec1b38bb305b2))) (q (q (w 0x341748007001e 0x16bc29a44f98726 0x1bbc5d48331056a 0xd9c00682d909f2) (w 0x167c436433184f6 0xcc4305c7d909f3 0xcc613d83671752 0x4c08484430331)) (q (w 0x8641c9833106ba 0xd9c00782d90526 0x9ec00680071292 0x1662198c2e91766) (w 0x44c2da82e90eb2 0x9040fc82190daa 0x1e1a1aec36704f6 0x7ec10c82970746)))) (q (q (q (w 0x9ec36a824103f2 0x2b121c9cb2506ce 0xd741c98549056a 0x1b5459282e91766) (w 0x2b1215ac27b06ce 0x1b545928549055e 0xd761b3827b056a 0x1b5459283f50f0d)) (q (w 0xad412081f90522 0xd761ae836704f6 0xad414883f50b31 0x9ec12081f90432) (w 0xa4608985b505d2 0x2f1c3c182af115d 0x90415a835d0522 0x2c941b3827b0daa))) (q (q (w 0xa4c15f898e8523 0xabc0fd88a2855f 0x9ec2ac83530702 0xd9c5d981130ee2) (w 0x14e2157c331164a 0x109215ac1f30662 0xfd21aec4ad0a7a 0x9ec1b3829903e6)) (q (w 0x2bcc15743939766 0x271c09e42af8226 0x256a1d1c05704a2 0xcc404b80950766) (w 0xb921d9c3670522 0xb9614981f90556 0x9ec1b383b307de 0xabc1988b251766)))))) (q (q (q (q (q (w 0x19ac16185f48767 0x15c23186850d06 0x181412884cb0b16 0x7240dd86351722) (w 0x224c36d86d10dae 0x1f52161c2cf0b56 0x3e439882c30b22 0x156421884410332)) (q (w 0x1f0c3e687030f92 0x7e405c82270026 0xa443d082190526 0x2ecc1748113055e) (w 0xd4c4a780a11292 0xb0e006827b06ce 0x174c02d810f060d 0xfbe01e86870bd2))) (q (q (w 0x6742f486210399 0xfd606485fd00b6 0x179c02d8135060d 0x1af436083f50b9a) (w 0xf041f784630b16 0xfd601e86690ca6 0x194402d810f0bf1 0x1a1c1f785e90ba6)) (q (w 0xfd4363858b08c6 0xfb45ae43f5807a 0x188c0e6420d841a 0x118c56686890192) (w 0x162c2c3803f033a 0x18c432686c1060e 0xfd444882510c5a 0x13642ac82cf041a)))) (q (q (q (w 0x118a064c4d10996 0x944567858b07de 0x23a432686350d82 0xb3c06486a90d66) (w 0x32626884d90ab2 0x2054406835d1009 0x2f40cc80d30192 0x7cc14980b9016a)) (q (w 0x2840f78179044e 0x1ee2064c4d1098a 0x7361578219056a 0x18bc2c38ac31599) (w 0x9440ce810f0d82 0x15c1d180e315d2 0x1c7441d80f90e8a 0xf9c16787b9102a))) (q (q (w 0x12c428c40e381a6 0x16443da810f8212 0x1344064819901c6 0x3c26284d90996) (w 0x2842ac81ef000e 0x62408740c9844e 0x4a071c007001e 0x38c087c1990882)) (q (w 0x62635589f481c7 0x1ed422d858b0d7e 0x1ec42ac82cf01c6 0x107c29885c281c7) (w 0x149c07187ab15d6 0x2d405c800707ee 0xba41578591017a 0xa4c0fc83590756))))) (q (q (q (q (w 0x44c161859f039a 0xd4c4a78bb31292 0x341d9827b06ce 0xc1c09a825081c7) (w 0x198c327862f0782 0x43c07c87451722 0x167c0af884d0192 0xecc11382c306b2)) (q (w 0xb9405c80bd07ee 0x864149829903f2 0x1c4a4827b1766 0xcc459282e906ce) (w 0x44c2ac82cf055e 0x43e10587b68193 0x1f6c12486d50f0d 0x2bda09ac27b03f2))) (q (q (w 0x4d609a819d83f6 0x167c0e6c5910f05 0x1e842ac898c83df 0x2abc45842498f6e) (w 0xafc1248381178a 0x9261b3811312b6 0xa5c2a684651789 0xd9c13d8bb30492)) (q (w 0xad62d187a08493 0x43e124810f0416 0xd4c1568b8b1755 0x43c10c8293013a) (w 0xd9c006827b1766 0x28cc09a409d8496 0x2741b38134821f 0x270a09ac9c50226)))) (q (q (q (w 0x8544a3829902ce 0x2714087890b026a 0x3413d8bb3013a 0x2765d8811306ce) (w 0x2fc0cc81510211 0x2d5415e835f0e12 0x110c1748007001e 0x7cc5d882970876)) (q (w 0x3416c82930432 0x2fe13d83671766 0x7840cc85ff0211 0x8642bf80bf072a) (w 0xa5c14984430876 0x3c04e82d91752 0x34003827b1766 0x2765d882e906ce))) (q (q (w 0x1e1a05fc391017d 0x16445da41099782 0x44c2bf80bf0212 0x2741d289470daa) (w 0x2b941b38bb304f6 0x324529409d86ce 0xa441a98bcd0702 0x9ec04e8b250662)) (q (w 0xba42da859906ce 0x3243ff40bf8226 0x2f341c080bf0f72 0xcc414882af06a6) (w 0xd9c13d809d164a 0x32657280e2817f 0x1e92071c591017d 0xd9c1c980e30192)))))))) (q (q (q (q (q (q (q (w 0x2fc04e82af0662 0x3242c8876a8193 0x27459282af017e 0x3262688b04817f) (w 0x38e25684990801 0x2e5c084c20f12cd 0x11542e18844821f 0x4d622d89568227)) (q (w 0x12320a8c21b0d01 0x13140ca4249824e 0xa5e08f83108523 0x7f621a80d503f9) (w 0x2702156c69108e1 0x1f7411942af8942 0xb0e2b085b8857b 0xb662af84dd0b7d))) (q (q (w 0x84e00086250425 0x2d42172c1cb0fc1 0x7244ef42e98406 0xd7e1c183ba8663) (w 0xe4e4fa88fd0b09 0xe561928aab0b65 0xffc1d1c4910909 0xece55783c2874b)) (q (w 0xfbe27784e10f1d 0xfd62e0854d0a3d 0xfde4128b33108d 0x10c629f853d0eed) (w 0x156459783e71401 0x10d63bd87770f0a 0x110605b80bd04c1 0x25aa221c69113f5)))) (q (q (q (w 0xdd41ec44558bba 0x119645d8b2e88c7 0x974018802d08f5 0x3944de402d843a) (w 0x1196232896a8063 0x1f5a26ec3e308f5 0xbcc3e6453993a6 0x13040bb457f8eda)) (q (w 0x1212260c1910332 0x44c43b45dd87fa 0x27e089809e8bd3 0x22aa2fcc11312a1) (w 0x44c45445fd8226 0x75e08981d68bff 0x19ea307c1131079 0x44c49b46218226))) (q (q (w 0x1896089894e8c47 0x242a316c113147d 0x44c523464f8226 0x4e08980128ca3) (w 0x42329c11313cd 0x44c00440118226 0x19ae089897c8013 0x1c2233dc1131271)) (q (w 0x44c4f546818226 0x13ee08984fa8d07 0x2e02342c1131505 0x44c5c946878226) (w 0x1a460898b4a8d13 0x24020d5c1130355 0x44c57346bd8226 0x1b560898a4a8d8f))))) (q (q (q (q (w 0x2fa04ec1130139 0x14c09f40bf8226 0x1f8c1de830316ce 0x21fc4cf86650dce) (w 0xeca089c1c90c92 0x1152181c2cf0416 0xbb222ac84f059e 0x198c43c889703fa)) (q (w 0x262c3f183b30aa2 0xb3c418870d100e 0x7f60e484551606 0x7f43c28b030ef5) (w 0x1156579877e83fb 0x1b9c309455190c2 0x2d443348b168ddf 0x1bce16982c50dda))) (q (q (w 0x1994381c8db0779 0x219a384c1c910fe 0x16943e847598b42 0x16843e747c390a6) (w 0x1d663ac88588f93 0x1f763e985a510a9 0x214a3e4c5a30f91 0x1df23f0c85d0b42)) (q (w 0x2092402c7810b42 0x19f2407c7c70b4a 0x17242c4483d8026 0x191c43f86050cca) (w 0x211657988048b93 0x20a443bc5a11049 0xc842d2876c9123 0x1ff244fc7710efa)))) (q (q (q (w 0x1f72451c7f90b42 0x168c3b647c98f92 0x170c484862c8fbb 0x2242454c04b0b8e) (w 0xa7c02e48ab9666 0xef417283c3034a 0x72430889bd0056 0x1994324899f01ca)) (q (w 0x212a015c96b10fe 0x219a0d2c7cd0b46 0x12b43f048af9616 0x168442348b3893a) (w 0xb2c3f148cf9096 0x21742d187d091e7 0x169e2d385d691eb 0x20a2410c8210055))) (q (q (w 0x168442d48298b46 0x13fc162869e91fb 0xc459687e3034e 0x131c4cf86a50cca) (w 0x287c029864910fe 0x724072861105da 0x131e47e8868834f 0x2cfc26a82c50899)) (q (w 0x143459687e305ca 0x21fc35286650dce 0x113622d81c90c92 0x18465a881a91659) (w 0x19a446286a5077a 0xb4c16286ed0dd6 0x2cdc2dc82110406 0x2cb234fc55915ee)))))) (q (q (q (q (q (w 0x267c352813b08fe 0x208a23fc2ed0c92 0x1c840d347e39042 0x1a7a0d3c84f107e) (w 0x2c0c41888070e1a 0x69e0e4845b034e 0x1a7e42484f30eb5 0x2012390cb2f1091)) (q (w 0x10c2402c8cf1156 0x208629e882d15e6 0x22cc41384991121 0x212458087209157) (w 0x240623288ce8e43 0x242e4378af30f0d 0x213a48ec8bf0a71 0x2bc43fb493795e6))) (q (q (w 0x124c44849399002 0x2c0c3ac44938952 0x2c0c41144a9919e 0x124c254849d105a) (w 0x251e58187f68927 0x2c0c0d249499002 0x253e45f894b915e 0x254641682f31045)) (q (w 0x255e40082f30fed 0x213a4bec57f0a71 0x16943e6497f9666 0xbcc428498d908e) (w 0x16344378787131f 0x7f44a449bd8b1e 0x14e24e1c58f0b1a 0xc8444f89c595e6)))) (q (q (q (w 0x270e2c689c3076a 0x15424e3c957113d 0x11a434345518b1a 0xf8c026835d13a7) (w 0xb3c10589151692 0x1c8c427897f105a 0xd76579858f0b1a 0x24562ac896f12d5)) (q (w 0x16341ae877b0f0a 0x4cc173833d0b1e 0x271c4de89c30aa2 0x211a19ec58f0b1a) (w 0x25f42d2888901ca 0x227c2c685390b1e 0xcf619e83b50642 0x7f442482f310c1))) (q (q (w 0x27e21aec58f0b1a 0x16344bf882d1042 0x14f44fc489f8b1e 0xd74579889e92df) (w 0x27e43bf435d867a 0xd7421a81fd0a7a 0xd7619e858f0b1a 0xd7444fc9570ee1)) (q (w 0x1e721aec58d0b1e 0x191c341888715ba 0x213c576896b0eca 0x163439188610a72) (w 0x15fa341caf30b1e 0x25442d2897f117e 0x163c341896f07ee 0xcf44de858d06ba))))) (q (q (q (q (w 0x3944b0877e86bb 0x10d43bd878512de 0x163c2c6833d06ba 0xd7643f86ee867b) (w 0x14e41fbc9151319 0xcf42c7858d064a 0x2d3c07188628d07 0x21bc4288a231606)) (q (w 0x1a0c2d9858f0b1a 0x2d3a071c33d0a7e 0x14e4112c687044a 0x1a1e29f85b30e46) (w 0x14fc2d981c10449 0x38c34383f7044b 0x163c2c6813305ce 0x227a071c683067a))) (q (q (w 0x154219ec58f0b1a 0x25fc41641fd83fa 0x2bcc21a43f78f0a 0x16c44ba855187ee) (w 0x1a0e2c6858f01c6 0x1542343cb851619 0x163c2c685b30a7a 0x2ccc42445518d06)) (q (w 0x1a0c58189368d07 0x163c1fb843512a2 0x154424c849d0b1a 0x245442843f781c6) (w 0x10d62c7858d10de 0x163442784651059 0x2c5c5a845518b1e 0xb4c334804f0406)))) (q (q (q (w 0x1bb430682eb058a 0x72437781131316 0x212441185590c26 0x20c4403870d0f9a) (w 0x209a027c5510b1e 0x13a341c58f0e42 0x251c34185511606 0x13e2a8858f0d06)) (q (w 0x115c334897b0a2d 0x15643098af50dda 0x11943fa46ef8aa2 0x170c2b986ef0fee) (w 0x10d402785c70702 0xfdc2d8832512ea 0xfda377c58f01c6 0x2a4a377c6ef16ca))) (q (q (w 0x126402747218a9e 0x14fc071849d072a 0x20ba027c3f70dde 0x21bc428886315e2) (w 0x16cc24e85508ddf 0x14fc071804f066e 0x22b43c9489f87ee 0xafc4628b4d0bfa)) (q (w 0x16e44f7875b0dda 0x208c2ac845b0272 0x1bbc44f8a3b1092 0x16cc0718499093a) (w 0xfdc02783370a7e 0x1a0a2fec58d0b1e 0x227c2fe80e50c8a 0x14fc2d9849d0932))))))) (q (q (q (q (q (q (w 0x38c1fb804f066e 0x38e4548420809f 0x16bc1fbcb6b0619 0x148402683e301c6) (w 0x17844438665142e 0x18cc323887f044e 0x82c07282cf05de 0x16343c288af109e)) (q (w 0x7f2071c04f0b1e 0x21120fec58f0b1a 0x38e07185af809e 0x6d415d8909013d) (w 0x2c340258a210b86 0x13c0fe80e30b8e 0x1d62071c33d086a 0x38c2ee45fd908a))) (q (q (w 0xcf42fe81fd0932 0x1f82071c04f0b1a 0x12c24441fd9606 0x163c402433d808e) (w 0x27e43f045dd809e 0x233c3ac83251606 0x13c2c7858d0f92 0x16ca319c0e30a86)) (q (w 0x16344578645864a 0x12740718543009e 0x24540d248058c66 0x13c2c785b3064a) (w 0x134422148458a86 0x127442280e28887 0xc2071c8050c66 0x218408686930bca)))) (q (q (q (w 0x20b45868489165e 0x16343ac8801109e 0x13c07183fd0b1e 0x163c0fe88ce8c67) (w 0x69c41141fd809e 0x163c2c686831606 0x1fec49c87f4834f 0x16340fe847d034e)) (q (w 0x69e31980e30b1e 0x7f658689011121 0x38c1fe858f034e 0x38c2a841a7809e) (w 0x12f406a86ca8aa3 0x16e459f85bb0406 0x2cf41a582ed07d2 0x2a5443c86ab112e))) (q (q (w 0xef400d86610cc6 0x1c342e38381074e 0x7244a58831100e 0x16a43418b030926) (w 0x124e027858f0b1a 0x140424c89011155 0x124e027858f0926 0x228c58689490ff5)) (q (w 0x69c2a884350926 0x163c2c680e307fa 0x22fc45740e3809e 0x38c21a804f0b1a) (w 0x163425487e0834f 0x692249c04f0b1e 0x13c2c78b03117e 0x12f60d380e3086a))))) (q (q (q (q (w 0x12f442482f30efd 0x69a179c1a70b1e 0x24242e141a78b5e 0x69c19e85c70c46) (w 0x69e0718435009e 0x69c24e84a91165 0x69e027858f0b1a 0xbca254c7dd0f01)) (q (w 0x69c1fe85dd161a 0x127424941a7809e 0xcdc2a18b750b66 0x1a0c0d3c0e3034e) (w 0x13c2c7858d129e 0xff40fe80e3086a 0x13e027858f034e 0x38e2c98af310dd))) (q (q (w 0x21b40718a7110a1 0x21aa071c787009e 0x164c02781a795e6 0xbce0e4830283fb) (w 0x164c1798af310c1 0x1b443558b2085e7 0x124e10584358b56 0x164c0fe82f31002)) (q (w 0x135426486e485e7 0x283c3c244bd8b76 0x164c17987830aa3 0x139c3c742f3809e) (w 0x13de3b184e789ee 0x1e0c3ea83051685 0xafc13289e8860b 0x18b41dc83490102)))) (q (q (q (w 0x704187801b0702 0x1e6a2d7c37d1282 0x1d8c18285af11e6 0x19940188a9b021a) (w 0x267c45085e1110e 0x1924323887f152a 0x21ac4b282ef0c82 0x21340e480e51606)) (q (w 0xd143c187ff10be 0x38c099804f05ce 0x177656c85af85e6 0x1774319ca710ef5) (w 0x1fda2eec5af05e6 0xbcc2ee868394e2 0x29c442445dd8b5e 0xbcc2d785dd0d97))) (q (q (w 0x4ec4ce830485e7 0xfd41be8763037e 0x2b745a0879b044e 0x267c0998345059e) (w 0x228450284c50bc2 0xbbc32388870c92 0x25942c9884d01ca 0x13c3c187ff05ce)) (q (w 0xd1612088dc860b 0x16be4358af30f05 0x25d2182c04f060a 0xe0445845dd892e) (w 0x1b6c33480e30b8e 0xbaa071c3050b56 0x137420647dd9116 0x1b643a9867709da)))))) (q (q (q (q (q (w 0x26842d580d301ba 0xffc08687f500ae 0x123c242848707f2 0x16743fc859b0ffa) (w 0xc1417980e30d06 0x38c2c9855081c7 0xc140718633060a 0x13c0fe884c81c7)) (q (w 0x4f6069813c83fb 0x1d8c262837507e9 0x27ec54d8a0510d6 0x192432388a1110e) (w 0x38c173896505de 0x217c0fe80e5009e 0x124c43741fd809e 0xbce42881fd0b26))) (q (q (w 0x93a182c8bf0fa5 0x152402b880b139e 0x18d433b83a5105a 0x13c2d586db0db2) (w 0x167442c859b10ce 0x7f42c988610416 0x2b4a1fac1fd0926 0x7f41fa80e30b3e)) (q (w 0x7f60fe8a7105e6 0x4400480130029 0xfd62a689b085e7 0x171c2d1839d0fa9) (w 0x4441e449390ca 0x22fc52d44dd8012 0x13141fa879e8aa3 0x221c5028add0a3e)))) (q (q (q (w 0xbbc32486471142 0x82c2c9885101ca 0x1f521fac0e310de 0x13c319c5a5117e) (w 0x125c4ba88648d07 0x2ccc3ea882b0b46 0x164c2e3884d073a 0x13c435868310ae)) (q (w 0x11a424b85168d07 0x2ccc2ff809f0f8e 0xe841cf87cd0e0a 0x15442c985c7073a) (w 0x1a0c2cf8a890b3e 0xfd60fe80e307ea 0x180a341c9751055 0x144c28781b708ae))) (q (q (w 0xffc086882f00ae 0x123c242848707f2 0x21b42ce885b135e 0x263c1fa4603809e) (w 0x1d9c06e88888fc3 0x7f43f0860309da 0x1f862e3860387ea 0x123c4158b331099)) (q (w 0x169442b85130f8a 0x13c38f87d50bfe 0x144c247857e8f8b 0x167c52d87050bfe) (w 0x1f841ce839f0f8a 0x38c0fe860307ea 0x1b9c5e185bc83fb 0xb9c4b282eb10fe))))) (q (q (q (q (w 0xe3426285b5009e 0x38a0fec3f503fa 0x7f43c187870c12 0x283c50340e3809e) (w 0x21b20fec04f10da 0x2144072804f134e 0xb2c1d941fd83fa 0x21aa1fac20f071b)) (q (w 0x17fe027857f8b26 0x80c12e81111169 0xbb417580e103f6 0xb1416988c50bca) (w 0x184c4c586ed057e 0x205441d85411786 0x1f5411e85b50392 0x38c2d088650b4a))) (q (q (w 0x13f45964603809e 0xb4c37585d70d4a 0x2cdc30985d3058a 0x38406a82eb0406) (w 0x20ac22d847f089a 0x1c7440a883b0c06 0x113602788570392 0x1f7223fc70905d9)) (q (w 0x3542ec8bc30406 0xbfc300847f01c2 0x11f42da871d102a 0x11fe027844d0a4e) (w 0x2cdc30982030de5 0x44c17582ed01c2 0x20ac22d847f0faa 0x1c7440a883b074a)))) (q (q (w 0x1ffc42f85ff089a 0x16e2089c1fd009e 0xbb443f86e71786 0x14a223fc04f0b6a) (w 0x8bc1fd838114d6 0x19a43148671077a 0x42ec82c50d6a 0x80c4c586e10dda)) (w 0x101c5e18af70c26 0x1c7440a80e30496 0x113423e85b50392 0xc04f0b46))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,347121413648349665943254918182290736693252),(4,14631403653),(8,14631403667),(9,14631403683),(10,1008895386771816544),(13,12483231802),(14,46732801024005),(15,169328347611141),(21,240186060173046954609938333721),(22,4706063786954326470570747131904133),(24,84628386424216047893815318),(33,3763523139640452431888),(39,16710541337),(40,10330469437794794242065),(44,9740061028098951421956),(45,9740205143287027277828),(46,193140408490553001469529890820),(56,900812294115631236),(58,66498742336053757865033849),(59,12752093228),(68,66498483964537087903080581),(72,14942214005766452543494),(78,1035930730243580061),(79,95668115996806),(84,1585320401456734217),(95,102815948365981),(100,37782916796572980434305056),(102,7822230220408129495172),(107,7896030721796641939608),(108,102258474131485),(113,11274723353),(132,23958298669),(135,434221),(136,1764762774112797123438590556241924),(137,69823731183462138518085657),(138,824258248752439446),(139,1947304454500553425822304321011718),(140,10256777031044749778962),(141,3791507817615253956627998588333557120564887568),(150,819742003801809042),(151,117658147291287),(152,963870386419851410),(154,1607844447109324848),(156,4612172460518357049369),(158,1261089810957910024),(163,455615133428830169469295992983),(168,7121289988699246108820),(169,3570132465858263811203232050970677),(185,8080516166485946712196),(196,229255422845001),(206,1351805),(210,126458065764436),(211,1135043453592707113),(213,797232802361991302),(216,28683051324940164433770421453618362038192623894532),(224,12349530247),(230,99517077585960),(235,1013405584475758726),(247,99517077053480),(250,71333560170801135491588236),(254,17046085657),(255,195720317837347),(260,170158797699037393845380075860786378047494),(262,1603350192525221893),(265,1338767792904755849467804898082820),(274,631424684191039475867322753176),(276,1013430876867133593),(278,869299193969320086),(280,10847144907794660253730),(281,10847144912193109418018),(290,8560329690579020873890),(291,1035923583082487970),(292,118210789040281),(312,65798611401359282513404559324264660998),(325,71636086715060426458071173),(326,76170407156399421370171532),(328,6936696433977169444957),(331,828762947891437715),(334,70125113998062017867710609),(342,563009333223923780),(343,1121514518004293785),(344,12483649703),(346,100067638566964),(348,195721458720809),(350,2068998914540794743476858210353158),(353,25502392365),(360,23576378033474275484352518),(364,208915598516253),(370,175928370536465),(372,419240837358325359305824946515857868111876),(377,123159933714528),(385,35737685008416),(386,1148544361769517110),(408,544988885588221977),(409,833265447134494760),(414,14497276039),(418,69823362117971330217476242),(427,7121289991997915218074),(430,2531453),(431,1441187618846335024),(454,292763115857412128),(455,193137688850243785514731831302),(457,495455338343563337),(458,9187523510827922940073),(460,14794640053176776130566),(465,118211795820742),(466,127008023158985),(473,292763116058738720),(494,179227241136199),(495,116561924391109),(496,109412279795844),(498,262470492037462823641966329862),(500,195717969125381),(503,1139547060267884664),(504,64382863798220936614838405),(505,16040902830),(506,35737685041184),(507,11806744970122003750960),(510,15436677319),(512,14362935495),(513,15436792007),(514,128107467563177),(523,128107534688406),(524,1121523313090568348),(525,4726336288503675602130811822981265),(532,15053020595190753755202),(534,76770700660638330011238416),(535,774708206148550700),(536,1121524415822626856),(538,8389599268),(539,70125667485961969869062276),(544,8560230603689764896913),(545,563009333559468052),(546,208915598581837),(549,6789181034780523896965),(552,114912656949392),(553,756693807639068712),(554,1008898683897118773),(558,12986944727637813633041),(560,7464194160325719286939221154316294),(561,9334921797191997849757),(562,46734143561753),(565,1076457628526428294),(575,563015927675953172),(577,8560118005452542083217),(585,1148554259857940600),(596,126456052383784),(606,7707625163716785221172249269354502),(607,1878052727834763290),(608,465521675725584822268471689356),(611,17047535830),(614,208915598630941),(615,1585320401457291341),(622,119861130395734),(627,1139547059998924920),(635,1139547059998621724),(636,17047683127),(637,58337460022478833164984454),(639,1576312102422495262),(643,193520556695584),(644,12987070831177568526368),(645,8120606765),(648,8302007727800758567069),(663,128106528039079),(668,138552827887740),(675,120960977199261),(680,140202095419513),(682,195720250761257),(698,18445127752557667787647279751185350660),(699,1441324508446679071),(701,1648378493627318318),(703,136353737048184),(704,139648849559684),(705,17047609518),(723,2434141718200997725459446180741126),(727,1135043456814481461),(740,1391752477959266352),(742,14351864145614343290884),(743,27404360062709763976092039114932252269254893764612),(744,14499438098204019703812),(745,14647012050793696116740),(746,25942680000359466078481550488527759928556655788036),(747,14610172612439680614406),(748,15089733908562725355524),(749,15089787958356128956422),(750,127008694264009),(751,4612172457768235859988),(752,3481897),(753,1391662868097171476),(754,3547417),(756,1013405584475791494),(757,3350793),(759,25942680003083386629978382538154258800297690316804),(761,3350797),(762,14351918195407746891782),(763,14462598659850004201478),(764,6899906537417474179206),(765,10293634499191645536262),(766,1135033564297232437),(767,959334898404335641),(768,1837534625510637622),(770,3481969),(773,17047683254),(774,3449113),(775,828762947555868816),(776,2157984203362595551389901848225672014235128529056205684740),(777,3113085),(779,3416349),(780,2793757),(781,3514653),(782,3547421),(783,2679049),(784,7010586999660439797894),(785,1148524020670529670),(786,1148522920890466438),(787,3252519),(789,3350823),(790,1148522920622030982),(792,3449129),(793,1148554257374314583),(794,3547433),(797,3481901),(798,3547437),(801,88521357598816),(802,1121523865061089449),(805,8264956585624875040796),(806,3383607),(807,105015240040582),(808,869299743725060230),(809,869292046472691846),(810,574474001664461016664517189785),(813,698126667893686331),(814,100067101843500),(815,119860458913820),(820,3547457),(821,8523265057397478129798),(822,208915598680141),(823,3252551),(826,3449161),(827,3514697),(828,1035916984536039526),(829,77076142272406910624071814),(830,963859390498111574),(831,16710795316),(832,869290396399935622),(833,9150625510835545374792),(834,7121289989798489202822),(835,9408961002007695204567),(836,58337681405931763667280006),(837,229254349103177),(838,1531292598487195668),(839,2924885),(840,58337423101966889293914246),(842,3383639),(843,810737003167514676),(846,864780198695960640),(847,9335047913369357680668),(849,544988887400390688),(850,3514721),(851,819744202422255670),(853,3416421),(854,1711436585126076501),(855,3121509),(858,3383655),(859,41209982844859937989801820802660958360),(860,1441187618107891729),(862,869292046204256390),(865,1116981777828708472),(866,729666712316706840),(867,77077323008149414388957321),(868,1134996176338190460),(869,8265096174669778034713),(870,62870636635070970534658181),(873,207266331238485),(874,7121289990347640987785),(878,1144006124372000889),(879,71333523232275341860118673),(881,66497856833785376866992273),(882,63140865323836744350787136037151031302),(887,1144052858851328200),(891,415961757322706005379592093700),(893,85838345315541998721253396),(894,202326180470864),(897,175938973736992),(899,7969822189595405746312),(903,954858789118541908),(907,109959485259848),(909,16711122996),(912,18112699066583572839082367847896236036),(924,1657384041869484077),(939,1657384041869320233),(940,138553901891708),(954,195718774595620),(967,136354073247864),(980,105784588312523450102751262),(983,647231),(993,123159665098848),(996,15436791990),(997,58337607600939971613270070),(1005,105015105847459),(1006,7248191524),(1007,119988322805680797674160132),(1009,524947026526974613226472669209),(1014,1040449724912951449),(1015,118788325268753436446531590),(1017,12752158772),(1031,117661167435848),(1033,1441187619047579689),(1035,4462669911486872444990746554245260),(1037,66497856869815823421767813),(1039,1603328201487392804),(1040,9298280537565436641333),(1044,126457259556919),(1049,833258850064728128),(1056,138553096503420),(1080,175926223028269),(1081,186923151433801),(1082,175926222757905),(1083,117661166788680),(1084,3416373),(1085,70126220757662197494259848),(1086,25301065836),(1087,3449141),(1088,74961333807872046344994936),(1089,123707541626938),(1090,3416405),(1091,3481957),(1094,1582191371073917402547305542893572),(1095,139102986403949),(1096,126458200129608),(1097,544971293200818208),(1098,94569275629715),(1099,3416445),(1100,3121473),(1101,4612122914324849606681),(1102,209461327675424),(1104,3514709),(1106,9187455939787927240776),(1107,20669964329),(1108,140203169210551),(1110,20669964333),(1111,138553901629564),(1112,175926223028265),(1115,911223009354391685495402299440),(1116,208915598581789),(1117,2793781),(1118,3121467),(1119,17114341559),(1120,1121502422839517334),(1121,1878069770600488980),(1122,3547445),(1123,28253716516),(1124,1441187617638162457),(1125,3449209),(1126,855785096552325267),(1127,126458200227924),(1128,140203236270255),(1129,3579082728199514488852),(1130,23690453084),(1131,563003286044246048),(1132,209461327560736),(1133,2089023),(1135,2150158270771006118235229424582662),(1136,8523368657784315240595),(1137,977391630326628438),(1138,12147720276),(1139,833265447134036008),(1140,3449189),(1141,3984802991087223603212),(1142,977391630326628436),(1143,833258850064728116),(1144,64382716314343088936083592),(1146,126458871070816),(1147,1040449724912836774),(1148,1711436585125978141),(1149,1040435979809530009),(1150,17047404647),(1151,202867143639076),(1153,4612172433578443177996),(1154,1477234008990973960),(1155,828762948092846230),(1156,16040902801),(1157,139654889537589),(1158,65289927187904618030112904),(1159,7121271975400382447766),(1160,869295345141883030),(1161,176477320945689),(1163,1441187617638129681),(1164,574469467638996418572978274436),(1165,9408888943311595176119),(1166,1148556457807454332),(1167,196271215050844),(1168,1121523864054464665),(1169,66524815949856),(1170,1040450275608436886),(1171,1148519072331456662),(1172,100066833408040),(1173,71333560175304735051776163),(1174,169880251301908),(1175,136902687924377),(1176,119860459110452),(1177,869297544769233046),(1178,8560118009301034098824),(1181,1121523864993988761),(1182,208915598639149),(1183,1148521271623278762),(1184,1148520721666203798),(1185,136351589564536),(1186,1396198901773951014),(1190,55617081735402543207702664),(1193,855786745685713050),(1194,1414166021082112026),(1196,127008023060630),(1197,855787295844180131),(1198,58337459977440638203617416),(1199,3449173),(1200,68725986992148),(1201,37782326356633139330547744),(1202,1116991671687782437),(1203,23958298660),(1204,4563836964),(1205,169330495365145),(1206,1761415),(1207,1121523315909402808),(1208,9150400301163470823544),(1209,8523368657784315240601),(1210,127008090284233),(1211,118761685704857),(1212,1044962120432017577),(1216,869299193029795985),(1217,139104864895028),(1218,869298094726373530),(1219,954846687443263509),(1220,7969822190145161576581),(1222,117661972742228),(1224,4612172442925231693872),(1225,562985691509088301),(1226,968375087236694169),(1227,136347764326452),(1228,230905831325788),(1229,2629913),(1231,3514649),(1233,119859250946199),(1234,71334187369106840803901597),(1235,8120606740),(1236,855785096552456355),(1237,1531270607113986073),(1238,968378385771602073),(1239,17047535737),(1241,968378385838825625),(1242,1531274456545697812),(1243,186922681573396),(1244,23891124260),(1245,12544222866020493598749),(1247,1603340846676647972),(1248,972895730301067417),(1250,1135024766055784489),(1252,17047142521),(1253,968375087236694163),(1254,1121514516997521561),(1256,1585320401322975264),(1257,9408852902420485169286),(1258,544988885588246557),(1259,1040435979876753577),(1260,7464194158209324258287834796113936),(1261,544988885588221981),(1264,3121433),(1265,68726725247044),(1266,8389492804),(1268,13134928553979780874380),(1270,4612172457770047873065),(1271,68726725148720),(1272,209463139803156),(1273,563009332753702937),(1274,195720318197833),(1275,169328347783188),(1276,1121523865665216696),(1277,1531292599292960788),(1278,1071984270166909129),(1279,9187383881097264046233),(1281,59379332751380),(1284,17047134332),(1285,66524815892512),(1286,8389599340),(1287,1024121),(1288,3407993),(1289,3121273),(1290,8301994210404001357972),(1291,1333094629981364232),(1292,17047134292),(1293,208915598680093),(1294,436895896656183325),(1295,50583239565332),(1296,136904298913942),(1297,17047404726),(1298,17047535798),(1299,66497856896837421186056339),(1300,9187415407943923081369),(1301,195721458786345),(1302,208915598680149),(1303,230905831235669),(1304,842268249215500451),(1306,563000536660877337),(1307,8523251547150365302934),(1308,1333140808999944228),(1309,1148545463831879849),(1310,68727597793372),(1312,123709488029849),(1313,8120606761),(1314,1148518520494489624),(1316,127008023060633),(1318,6789217065776431997076),(1319,55617339931263982684496008),(1320,118761685459091),(1321,105565331071040),(1322,29058572324),(1323,7121289985950198530201),(1324,56825896815999337094086801),(1325,14362787961),(1327,8389599324),(1328,1387155418031357981),(1329,972895730300870809),(1330,123314344747336099095494722),(1331,68725181423645),(1332,6936804533563640938629),(1334,1657464863356223536),(1335,13577952160615324262448),(1336,66526158168089),(1337,968391031162069145),(1338,756688303839027224),(1339,65289410679062857581273236),(1340,9408708773487305949344),(1341,106115691372688),(1342,68725181227028),(1343,12752183431),(1344,968378385838825631),(1346,208915598762029),(1347,855787295844049043),(1349,68727597703253),(1350,123709487784086),(1351,68727597604893),(1352,968378385838825619),(1354,3383611),(1355,9408875411621388148896),(1356,1035932928931324066),(1358,119860459126838),(1359,1148524020201087126),(1360,195720317870121),(1361,486432745120645188),(1362,3579051192005664571421),(1363,1657464863356452912),(1364,1582191373794258791636246970105860),(1366,13578244930325969379376),(1367,21542379556),(1368,1531277205727518740),(1369,118790096264288498558189604),(1370,136352395354232),(1371,136352394838070),(1372,92367299215400),(1373,1603328201487458345),(1374,8120541225),(1375,1441187618846269481),(1376,973040820109872077192202076164),(1379,24696709168),(1380,153933775577095),(1381,1148524020133961894),(1383,1333091880732508165),(1384,1441205211435089949),(1386,17114710079),(1387,544988885588246553),(1389,100067638714420),(1390,23891124265),(1391,8117414157133615890459),(1392,7121289990347640938637),(1393,1333126515751460900),(1398,53332018634781),(1399,68725651447881),(1400,68725986992201),(1401,8389042217),(1402,68726859595856),(1403,1024036),(1404,23958888493),(1405,8388976681),(1406,209464347951152),(1407,238049972101145),(1410,4612172457769041264672),(1411,56628540186665),(1412,1013430327178862752),(1414,136904298913990),(1415,21542969452),(1416,202864257908784),(1417,35893456212645044486814573693890527364),(1418,1441205211435089951),(1419,1441205211435032607),(1421,176478999117872),(1422,59379802611780),(1423,2089190),(1425,7121289990348245041297),(1426,1040434329870999715),(1427,17114644663),(1428,202317521879085),(1429,1582216129874555527191914881269764),(1430,1585320401457192992),(1431,1531270607449530393),(1432,9297974259800998035580),(1434,7010591510957521100953),(1435,8389263408),(1436,8560176560494236450949),(1437,8560118005452541960325),(1439,25502392427),(1440,1333094629981364262),(1442,68726725050404),(1444,238717171281461256),(1447,1121523314097316009),(1448,419240837358325359305714266051415610802180),(1449,1013428677709660317),(1451,1441205211434917905),(1452,23958298665),(1453,486435493899575337),(1455,435579043897361967706576557386363226685446),(1456,180875837481028),(1457,208915598680155),(1458,1121523315305283753),(1460,963875884916981809),(1461,175934678769712),(1462,986392784616775837),(1464,136904701567177),(1465,56826413396900891879309452),(1467,68725181227033),(1468,1144013822497169554),(1469,1040432681274646678),(1470,70124486732196270763475077),(1471,1148519072331587753),(1473,37782990633095469585735748),(1474,140203370799303),(1475,169328347815956),(1476,3557138452),(1478,136903761911961),(1479,101167352037535),(1480,229256563884124),(1482,70124818809616195195641989),(1483,23891189805),(1484,1040449724912951465),(1486,1116987273641369637),(1487,17047437516),(1488,4381530368342878032642343640907921),(1489,8032626513990533241755717719015430),(1490,1121523865665151129),(1491,56826007564026570526187660),(1498,17047683302),(1502,292768064196706340),(1503,810740296265924657),(1505,138555109081197),(1510,136351657033768),(1511,138550679928953),(1512,138555109589116)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2189203,get4 s2189203 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2189203 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8be27a84e50021 0x2bd21fdc8d513a1 0x2f0c57b82030aea 0x116c1fd84d50992) (w 0x38406a80011056 0x1c7440a883b08fe 0x217c2ff85b50392 0x44c43281fd0ffe)) (q (w 0x164c42c4001809e 0xc52089c0010b3a 0x2e6407143fb874e 0xb4c1018610889b) (w 0x7242838819105a 0xbac5648593053e 0x23142f286a5077a 0x38436d86d90cd2))) (q (q (w 0x11344d389230b56 0x164c3eb444d8392 0x11362cf844d08ff 0x1136226859310c1) (w 0x113426ac59310cd 0x44e000859b0226 0x44e08985931001 0x60898a0f0001)) (q (w 0x13c089c63310ad 0x40fe8551089b 0x15d656a83068a0f 0x2bd402982a105a9) (w 0x20ac22d8b37081e 0x19c431f83dd074a 0x35410185d90ba2 0xbb445682eb01c2)))) (q (q (q (w 0x1bb437388c50cea 0xed41258bc30b72 0x1c7440a847d0a4e 0x13c071859310d6) (w 0x141c000804f10be 0x7f445f800080a7 0x283c029859f08fe 0x1684432405380a6)) (q (w 0x167442a42a190ae 0x124a150c2a10b36 0x7f40008053009e 0x42cf830485ab) (w 0x14c16a859b03fa 0x14e2b6878e8003 0x19244508b2f0055 0x20ec071824b12d6))) (q (q (w 0x442687ff009e 0x251216ac04f10be 0x89c2e3848d0702 0x169442b83ff0a6e) (w 0x20ac34285410faa 0x21ac3b18b2f06ea 0x1344269864d1142 0x25ac50f86410c92)) (q (w 0x217c38f80e305aa 0x7f4000884d01ca 0x101c01542d5809e 0x13c071883b0496) (w 0xff425c84888057 0x43415081330056 0x25ac324899f0062 0x217c000884d05aa))))) (q (q (q (q (w 0x22fc3ff402b809e 0x21942d187d50056 0xae0fe804f05aa 0xe3a018cb99108d) (w 0x1a941de8b2d0352 0x1b6416982c50cd2 0x1f8c2d589230db6 0x167412583470062)) (q (w 0x1c3441880e30b3e 0xc60e4802b0002 0x23142bb82e905d5 0xb4c1628a950cd2) (w 0x248c07086cf0db6 0x201c41889a70b56 0x72401580010e1a 0x1fdc01880010fca))) (q (q (w 0xc60158a710002 0x4070ca710f99 0xc6018802b0b3e 0x40188a711095) (w 0x4365802b0b36 0x3840fe88bf0056 0x6015859f0002 0x2dc1f0821504b9)) (q (w 0x17a416f8511005a 0x13b42be852b013e 0x2e64597882e8057 0x21444b586491142) (w 0x167442d80e30b26 0x171c016c04f10da 0x13c597882a8063 0x15b4165879a81c3)))) (q (q (q (w 0x2b43c783b9088e 0x11a428a84c3036e 0x6c1a5815f01c2 0xc41c083a70c5a) (w 0x228433289ab07c6 0x192443f84c5152a 0x3944b58a1f0c82 0x40168593109a)) (q (w 0xc602787ff0e3e 0x57c3c9837d0329 0x1d6c1a5887103c6 0x37454a86690d3e) (w 0x269c36786db01a6 0x1c3c3f287f70b56 0x164c53880010a02 0xe041d783a7075a))) (q (q (w 0xb601680310b8e 0x21bc0278a0f10d9 0x17a42884031805a 0x25e450a8a3b0826) (w 0x1c7c06980dd0ec6 0xbb2070c5410946 0x402780e106ba 0x6ec09f40e181c6)) (q (w 0xb142e981110bae 0x161c06a82030812 0xbb417583e90a3a 0x23142f288e90c0a) (w 0x1bb437386e908be 0x15cc5e1861315ea 0x8f442b84010a76 0x1c7440a883b01c6)))))) (q (q (q (q (q (w 0x13c43580e11056 0x35410185d881cb 0x23a417682eb07d2 0x184c37686e7118a) (w 0x20ac072847d0c02 0x205417f852701c2 0x1664027886b0e3a 0xb402782e70ffe)) (q (w 0x101429a40d58062 0x283c42c40e18a76 0xc2088c59d01cb 0x83c3ce413f8b86) (w 0x23143b282eb0056 0x16ac4d386db01ba 0x4fc507800101c6 0x121419e81290256))) (q (q (w 0x4088848f090e 0xc401680e3047a 0x29c4427402b81aa 0xb406a802b141e) (w 0x1b8432685748057 0xb140dd8b50805b 0xeec1de820305a6 0x23a418082eb07d2)) (q (w 0x1b9c0168669118a 0x205441d86130dda 0x164c43587ff0e3a 0xffc4158487021a) (w 0x4247860b090a 0xac3ea85a510ae 0xafc12d402d809e 0x1814175858703f6)))) (q (q (q (w 0x184c37686e9118a 0x15cc298852b1786 0x123c242886b005a 0x1f542d288570b26) (w 0x4cc19f800101c6 0xb6027802b05ce 0x164c018ca0f0fad 0xb6015802d0b3e)) (q (w 0x215c59785dd1055 0x228402787d50b4a 0x4426896b0c92 0x356016804f0056) (w 0x228459785dd0f8d 0x296c3e6896b0c92 0xac01680d50b3e 0x2c9c5da402b8002))) (q (q (w 0x21942d187d5005b 0xb206ac04f0056 0x166c2cf87d3009e 0x4b2015c02b01aa) (w 0x11ec28980cb03b2 0x14742de83e3098a 0x191c43f88870dce 0x2d4a016c48f090e)) (q (w 0xb206ac48f03ca 0x374176886b1786 0x164c45f80d50ec6 0x13c4368133089a) (w 0x20aa016c02b0002 0x213408985dd08ca 0x4027886d005a 0x13c43684930056))))) (q (q (q (q (w 0x11943e6402d8056 0x22fc2ee87c70b26 0xb42cf81fd0aa2 0x22fc01880010056) (w 0xb42cf802b03fa 0x166c2cf81fd060a 0x1b0a000c02b005a 0x1b8c2fc402b9522)) (q (w 0x13e1f38968805b 0x213c41680d58416 0x1c0358b1281c7 0x43a44111801e) (w 0x214406a882e8253 0x105c1fe40d58f0e 0x4fe1f389e4825b 0x21b40fec58d1215))) (q (q (w 0x97629f864484b7 0x97612e8b8d12f1 0xb56263853f0e92 0xba629f854307f9) (w 0x1284093848b0b66 0x416a8129060b 0x156409f4129864a 0xb561918b7a827f)) (q (w 0x4a612d812910d9 0x1f343eb813f0f8d 0x7f419d8b6484b7 0x288c00087490942) (w 0x4a6094886d144a 0x22c42f382a50be9 0x1784332805b1682 0x1cac579874683fb)))) (q (q (q (w 0x2bf42dc433d8002 0x1ddc579882c867f 0x38e071878486bb 0xd745798af10ef5) (w 0xee6071845501c6 0x27a204c1db02b9 0x6f40d8440f80d6 0x90c091809e8363)) (q (w 0x704316830d061e 0xcf419389208827 0x17c0ae44178b1a 0x163c20b83b880bf) (w 0x163c1dc44178b1a 0xee620b853d0b1a 0x82c2c7804f0fed 0x2b0220bc7710fea))) (q (q (w 0xbb4175802701b6 0x1cfc2d08742804f 0x11362c685fc888f 0x163c43f8a2f0e79) (w 0x1d043a38a7505d6 0x444123445f8002 0x70418783ad0c5a 0x49c2508327139a)) (q (w 0x117c15783fd0b1e 0xee422682e70b1a 0x163419e41118252 0x16ec2628518855f) (w 0x21fc2e486e708ae 0x57405b8516867b 0xb3c19e82ed01a6 0x4fc3bd433d83d2))))))) (q (q (q (q (q (q (w 0x163c0718821067a 0x12c420985b312de 0x4442c682af064e 0x2dc28c40e38252) (w 0x34c238815d098a 0x280c0f480b79142 0x28ac2ac84130d62 0x1fdc3fa880107ce)) (q (w 0x12c42c7896f0b1a 0x38c39a8771064e 0x113409481110002 0xabc24c897681c7) (w 0x892071c11101c6 0x972088c32505ce 0x1882088c1110a7e 0x2242112c1c10c5a))) (q (q (w 0x24bc3ac88cf027e 0x444223858d0b1e 0x18b454041118002 0x2bc439d425d813e) (w 0x1d1c24c849d0e82 0xcf639e858d0b66 0x1d1a1dcc58f0002 0x2c343a08af10b1a)) (q (w 0xee42a182e90e76 0xc942c780010e7a 0xc9408883050222 0x7f2071c12901c6) (w 0xfb41f381bd0396 0xecc5a4864710fe 0xb2088c2eb12d2 0x72c1d9402d86ce)))) (q (q (q (w 0x2afc2bb85db059a 0x10a407d802d0036 0x1344264879b109a 0x1d8c2b28567098a) (w 0x286c2dc8b3f0b76 0x164c088884c805b 0x438e883b059e 0x1e0c088c2e712ca)) (q (w 0xc1638f89d283fb 0xc1420e8b850849 0xf9c026882b095e 0xb3c4b48b4907c6) (w 0x43a28593109a 0x259415081fd10be 0xb20fec2e70f06 0x1c7c38e88151076))) (q (q (w 0x190454a80010e8a 0xbac43f86e70cca 0x4a40fe81a6805b 0x69e07187ff0f06) (w 0x4440feca8d10bd 0x4460008745024e 0x7f417389650059 0x1e0c3ff811110d6)) (q (w 0x38c3a281a7024e 0x22a4245402d8002 0x382088c1270936 0x23a436085850ae6) (w 0x1b0a0d3c2a10a3e 0x7f622582df129a 0x892182c57d01c1 0x15740d343b98646))))) (q (q (q (q (w 0x2caa0d3c82b08b6 0xe1c223c433004a 0xd2c1448523070a 0x191c54a863b110e) (w 0xfac2e7444d8c82 0x1964474863b0a46 0x9ac446445f8cae 0xd2c1a68385070e)) (q (w 0xbc407480db08be 0x6c4d184bb089a 0x64c0cc815f06d2 0x205441d817909ce) (w 0x28743b141938e3a 0x9ae057855d0326 0x21321a6c3230621 0x34c2c982f1125a))) (q (q (w 0x2e4212815d07c6 0x150403782610882 0xa8411e83b90646 0x1d8a226c0010e8a) (w 0xbc44dd80d30812 0x1acc35888c51142 0x164c42683e70a42 0xee422680691056)) (q (w 0x102600087450646 0x9aa226c2d50541 0x15044768261057e 0x1e6c0508149028a) (w 0x8f408f814d03fa 0x69c00087450646 0x5341dc81fd0f36 0xc8c204844d023e)))) (q (q (q (w 0x43a282a1047a 0x1a40fe8b9c829b 0x8f4191811f0772 0x9ae11e83230622) (w 0x10942b083e31689 0x7f43cd85410882 0x1026191823d00d2 0x174c27e82670be9)) (q (w 0xfe42f885ed0902 0xf8c1f5841f00f6 0x39c06d828508e2 0x1a5431e895f01d2) (w 0x1bb437384d112c2 0x16e422088ed0dc2 0x158448185410812 0x7f43cd82cb034e))) (q (q (w 0x21ac1dc80a100d2 0x11340a6810d023e 0xc8c38e88151076 0xa84135823d10ae) (w 0x42a0a6c0010e8a 0x144c59d84f309d6 0x207c42641a78a82 0x221c0d3882b0b26)) (q (w 0x57406982f10c8e 0x1e6c0f4826b05ce 0x1a411e811f03fa 0xc8c150844d0772) (w 0x1d8a0d3c0010e8a 0x23ac07380730326 0x20ac2ae83e71406 0x129c2578145109a)))))) (q (q (q (q (q (w 0x7f43cd82cb034e 0xee4050806903d2 0x8f4191844d023e 0x43a282a104d6) (w 0x20aa0a2c14d10be 0x129c257884d103e 0x23a417880d302ba 0x16e437686e7118a)) (q (w 0x7a40fe879b0ac2 0x113408f83b900d2 0x53442f814510d6 0xc8c150823d04d6) (w 0xb520a2c0010e8a 0x2acc2fb414d824e 0x14a40b281610af2 0x107426983f90302))) (q (q (w 0x20ec07f8037109a 0x34c037871d102a 0x9bc13988de8327 0x10cc01282710ba6) (w 0x5940b08477030a 0x21341a5834909a6 0xac06080f10702 0x228444381930d86)) (q (w 0x191c54a86b50c36 0x20ec17886410c92 0x8d4113871d102a 0x2840db815901a6) (w 0x56c0ed87630176 0x1d14191812700de 0x1a3c23b41938002 0x174c13841a78a3a)))) (q (q (q (w 0xd240b1816502c2 0x15cc56a82678696 0x185454a86b50a52 0x134c0d383eb0baa) (w 0x175430c8476834f 0xfe40d3855b0a36 0xdc426841d09a6 0x1c7440a883b01fe)) (q (w 0x84406980010e8a 0x1852135c203041e 0x156c2ea8267152a 0x270426983f9034e) (w 0xac0788381109a 0x83c101826b0d86 0x76c3b181930422 0x205441d80a10176))) (q (q (w 0x21944a0801b0e3a 0x34c11a8227029a 0x1bc0ad81b702b2 0x1d141918145024e) (w 0xff4245402b8002 0xee4093814d0056 0xae0008745028a 0x56c01581e910bd)) (q (w 0x49c19183b900d2 0xae0008745028a 0x53607b80ed0d85 0x234a0c9c1db02aa) (w 0x69e0e280e709a6 0x1d1403481930ec6 0x20ac42f82250002 0x125424f849b109a))))) (q (q (q (q (w 0x1d140a28323024e 0xc4401582350002 0xb41918145024e 0x407187450ffe) (w 0x16943be402b8252 0x1694429402d8eda 0xb42c689c481c7 0x1c0a58436828b)) (q (w 0x16cc2c782450912 0x5141ff853d0942 0x22ba0a5c02b055e 0x52c254858d15e6) (w 0x6f41e0414b8056 0xc0411580550086 0x19dc5a08a170816 0x1acc35886690c6a))) (q (q (w 0x82c16783e70eea 0x157c104419388b6 0x16e42dd8b3f0712 0x72c33286e70776) (w 0xbac1d9887f037a 0xc0415285a68413 0xecc56383bb033e 0x21fc33286470c0a)) (q (w 0x1542f0824d05d6 0xbac5a48647007a 0xd74167814508fa 0x149c105814b0056) (w 0x2c5c25e40558b1a 0x82443f86650dce 0x163c3bd414585d6 0x1b9c474851d07ce)))) (q (q (q (w 0x1e143bb85590c26 0x105c0a5858d00aa 0x20a43e340558296 0x4a402a8b1e8297) (w 0x82619d893a80ab 0x89639885a50e7d 0x96a115c001125e 0x16cc2588af101c6)) (q (w 0x8ac2c7880f131a 0x89419d858d0a72 0x2dc4071c53f0002 0x91649682ec8457) (w 0x99e1c482c50775 0x5740928069013d 0x44362412582ae 0x163c09f873c84d7))) (q (q (w 0x439d858d0e8e 0xac07182090456 0x1d0a071c0550a7e 0x23d2104c7310b46) (w 0xff40a58b0d15e2 0x163449781a5115e 0x38c3e482090b1e 0x156015800100aa)) (q (w 0x20ac22d83e71545 0x153424283f907fe 0x10cc01285ee81c7 0x19940c28477077a) (w 0x192443f861b1142 0x134c16982c505da 0x960e28aa501ce 0xa242918267088d)))))))) (q (q (q (q (q (q (q (w 0x21fc31d88870cca 0x6f40e581c50c8e 0x15741fa82cb05d6 0xe04183422b841e) (w 0x11743d480a884df 0x17ac34c8059011e 0xf7400e86710cde 0x19cc350840b0822)) (q (w 0x36c390401d8002 0x23e28e83e90406 0x1d8c1be84e70b81 0x8ac3cd802501c6) (w 0x21943ff871d1076 0x1f542d288570b46 0x1542c9884d0056 0x30c118826e804b))) (q (q (w 0x15cc2e886270b8a 0xbb457a85f70bae 0x116c1728267162e 0x20ac3268669118a) (w 0x80c1d286e10dda 0x25942cc86130422 0x4a417381451786 0x219438e88151076)) (q (w 0x1f542d288570b46 0x1ffc012886b0056 0xfbc114402580aa 0x1c7c2e1857d03ae) (w 0x30e2e181288153 0x2c243b18a671099 0x8a421c878f09c6 0x30c2be81d70a2e)))) (q (q (q (w 0x217c054886b0e3e 0x21942d28857004a 0x1d1401587d50b46 0x9602a81290002) (w 0xbac176808f10e5 0x7443c88850d56 0x16942d1845b0326 0x2134415885f07ce)) (q (w 0x9424a849f0936 0x1ffc3ea85a510ae 0x20ec40a871d0e8a 0x76000802b00aa) (w 0x28aa012c3390e91 0x1ac2015c559123e 0xf9c5158a03016e 0x20bc42887870ab2))) (q (q (w 0x1d240f3886f0dde 0x14f40e0866b0002 0x163c01285b30a7e 0x163400087491446) (w 0x12c425986ee80ab 0x1d242c7858d00aa 0x163c06a40558002 0x942d9853f0a7a)) (q (w 0x12843a4408f8002 0x1560008055011e 0x23e190891b0b65 0x402a88bf0449) (w 0x1cf4027873a816f 0x2dc2c785b112ea 0x30e000833714ea 0x1dd206ac58f0679))))) (q (q (q (q (w 0x1cac53a873b16b2 0x1cf406a853f0a7a 0x405b80c30b1e 0xf9c5c187c2816f) (w 0x14e4407898d0ab2 0x2e342998573117e 0x163c2d98ba51242 0x163405b833900aa)) (q (w 0x163430985388187 0x26343ba88e90dce 0x82c29e880f0b1e 0x23c061853f005a) (w 0x247402a408f80aa 0x13443e140d58b1a 0x28ac35888a108e2 0x203c4c6802d07ce))) (q (q (w 0x23c25880d5117e 0x163c061853f0a7a 0x572016c055016e 0x34c026876503ba) (w 0x22844fb84111376 0x1acc35888c50cee 0x116c1f3820b0a42 0x213c430882d0f0a)) (q (w 0x14f429f858d0b1e 0xce401684a10b66 0x1344015408f816e 0x14f441188270862) (w 0x163c579877a8187 0xb425085b30a7e 0x35604780b70672 0x231457888a70efd)))) (q (q (q (w 0x14fc2ac851d0d66 0x23c06180d507ce 0xce401684a10b66 0x16cc34380b70b1e) (w 0x2dc19c802d0942 0x106c1fe402d80aa 0x70411689c10ca2 0x289425081270b66)) (q (w 0x960128749098e 0x40168209117e 0x24bc01584a880ab 0xac578814a8057) (w 0x69447a88af09a2 0x942c7858d117e 0x7402a8001005a 0xce40f58a968057))) (q (q (w 0x145c20a83fc811f 0x7ac04787c9161a 0x15401584b1174a 0x74000802d004a) (w 0x79c0ea809e804b 0xed441985ae8057 0x40128745003a 0x1c7c4688124805b)) (q (w 0x50c2434055892a 0x1b0c3cd823712ba 0x34c07f80f1170e 0x16e437688c500aa) (w 0x1d1424a8af30f06 0x156012801d0002 0x5543b180b508c5 0x4a2047c0d301ce)))))) (q (q (q (q (q (w 0xa2205bc01d117e 0x4a203cc56300f2 0x25944b340c38b8e 0x1d141da88330f06) (w 0x7401282e70002 0x38e3ba868281ab 0x215c2c9884d01aa 0x259405b87d50b4a)) (q (w 0x1d141da88330f06 0xb9c012801d0002 0x20ac027884c81ab 0x259406a88e3092a) (w 0xed417388330f06 0x1f542d28857003a 0x940008745016e 0x3562c9884c809f))) (q (q (w 0x20ac0a1c3e70489 0x740ad808f00d6 0x51600080250e8a 0x215c323888701c5) (w 0x3544b282eb0b4a 0x9405b87d505ce 0x22844dd882a81c7 0xbc45ca86490a82)) (q (w 0x1d8c085820f006a 0x34c1b983750f36 0x1e0c35e812507b2 0x188c0a2812101c6) (w 0x2a442f80c30742 0x13c06a846d10ae 0xac05b87d50b4a 0x1d14094871f11a2)))) (q (q (q (w 0xb9c00e80250002 0xdcc5ce82f08153 0x27dc3c186bd07b2 0x7423a8693118a) (w 0x1302071c0250e3e 0x1d8c090837515c2 0x38c06980e7011e 0x30c1d083970c46)) (q (w 0x2a4471882b07ce 0x169442b804f01aa 0x234401580b70faa 0x1d1438f801d0252) (w 0xb4027c001004a 0x23e0918926805b 0x9400e811310d9 0x15040fd829c8153))) (q (q (w 0x231441580d305e2 0x1e0c3768af1024a 0x15457985b9109a 0x43a280a9005a) (w 0x1c7c311839f0ab2 0x21ac00e886d0186 0x1e0a02ac025009e 0x14c4295810b1676)) (q (w 0x121458484e312ca 0x119c069878f0bbe 0x145c262815d0b86 0x217c52885130d8e) (w 0x1564061862300aa 0x1d1438f801d05ce 0x21b4027886b0002 0xb601280a9005a))))) (q (q (q (q (w 0x20ac4268af110bd 0xb447184950936 0x43a280a908fa 0xb6012804f10d6) (w 0x21b401688d10055 0x943a2871f003a 0x168c55b402d8002 0x74012802d10ca)) (q (w 0x16744bb885a803b 0x744e480010e92 0xb61918a36804b 0x20bc36886ab1575) (w 0x125424f85ab10a2 0xb43c38025009f 0x167442d89c9024e 0x9600e80010e92))) (q (q (w 0x16aa02ac2d50f0d 0x22c433280a99196 0x15400e8803016f 0x167442d89c9024e) (w 0xe0400e80010e92 0x1b741884025804a 0x216c4e4812701e2 0xe6c54040c38b3a)) (q (w 0x243c20740d5863e 0x93c3ba8227105e 0xbbc32385e1110e 0x13439380d50416) (w 0x30c42880d302b6 0x216c093898902ae 0x2724012831f0b3a 0x30e00e80010e92)))) (q (q (q (w 0x1e1c01680690ca1 0x49c393815b0186 0x9418f859d10b6 0x744e480010e92) (w 0x1d242ce885b009e 0x1e1a027c01d0002 0x9418f804f16f6 0x167442d89c9024e)) (q (w 0x9600e80010e92 0x13e00e8a0b1005 0xc7c0158243121d 0x30c0db804e8187) (w 0x167442d8127004a 0x272400087490e4e 0x216c0938055003a 0x167400089c90e92))) (q (q (w 0x9c2fb4025803a 0x9e2bb8abf05ca 0x72020c0410579 0x59c04f404f9486) (w 0x1561a9835504f2 0x1cd42e38381016d 0x24009826a8187 0x38e24a897681ab)) (q (w 0x10441ee861f00b1 0xf9c482410b8816 0x179c02c8b990e76 0xb9417582030b9a) (w 0x36c33488c50cee 0x269c36d86d901d2 0x1cdc2c9873d0b56 0x1d042ce873f0de2))))))) (q (q (q (q (q (q (w 0x74000804f0e56 0xfa406281b080b3 0xd2c1dd83bd05d6 0x2a5433488c50d56) (w 0x269c36786db0da2 0x6c417541138b56 0x19a446283bb077a 0x1b6c07480db152a)) (q (w 0x742d589a70d9e 0x402c8a448253 0x23ec3be4059804a 0x51600e859d009e) (w 0x9840fd82bf1779 0xc8c037854110f6 0x44c412414b847a 0xe041d387e70296))) (q (q (w 0x2024429877d028a 0x16743fc8711106a 0x1640278025003a 0xf9c2c9877a8227) (w 0x19dc1f482e50216 0x1b4436c86690d56 0x1ddc22d85ab0db6 0xb43b8877f0fda)) (q (w 0x742ce859b0002 0x1640898127009e 0x38c094877a805b 0x13c37c87730ef2) (w 0xe0401283a70ede 0x13c3b8877f009e 0xb54016811300b2 0x22fc02c8113024e)))) (q (q (q (w 0xb94085402d804a 0x116c2c987cd07ce 0x42cf859d0b36 0x1b6433b86db0cd2) (w 0x16ac36886ab07d2 0x29243e387d1003a 0x296c02780010e62 0x166016801d0b3e)) (q (w 0xbc40be817b0a19 0x2a5446286a50696 0x147c35486b30d62 0x1e2c3a8855d041e) (w 0x1efc1ec837306ea 0xe041d083970d7a 0x234419a802b0b8e 0x116c38280590f82))) (q (q (w 0x1db452487c70fa2 0x296c0008731009e 0x742cf802d004a 0x16740a2873e805b) (w 0x39202cc001003a 0x42e00e859d005a 0x38c44b8a2d0ef5 0x439585ab0da2)) (q (w 0x1e143bf804f003a 0x38e085802d009e 0x4089ca0f0e8d 0xd320a2c02d003a) (w 0x8f40858145024e 0xb401840e381c6 0xb600e859f01c6 0x43958a410ef9))))) (q (q (q (q (w 0xb4027801d0b3a 0xd2c1be8ade8063 0x2a543ca81df09e6 0x39c367820f0eba) (w 0x269c2d5896901a6 0x20942c9884707ce 0x941d388830296 0x1cfc02c8381005a)) (q (w 0x167401887f90002 0x742ce80e5003a 0xe744c083b8809f 0x439f804f00b3) (w 0xc4012801d0b3a 0x57c0db8290809f 0xef4238872906fa 0x34c4c3872d0696))) (q (q (w 0x83c54a8669110a 0x1b3c36d86d1134e 0xf9c39985ab12d2 0x171c39e8381074e) (w 0x9447b873b0b26 0x4018823d009e 0x439a8113003a 0x290401288bf003a)) (q (w 0x2a72018c02d009e 0xf8c23d84e909be 0x23a4176851d01a6 0x184c37686e7118a) (w 0x126c2c987d70ab2 0x296c0008731005a 0x13e018801d0b3e 0x75c3a884f30451)))) (q (q (q (w 0x170c4d3857d01ce 0x1c1402787cd04b6 0x43988a49005a 0x167c018802514b6) (w 0x25c1234025803a 0x8143cc809d0bf2 0xfec53f8227049a 0x18d401387eb074e)) (q (w 0x1b6c54a8669118a 0x2a942d587610d9e 0x20e44088719135e 0x1f4c0008743024e) (w 0xb3c2d482a10b3e 0x9400e859b0f02 0x212c57984d4804f 0x742cd8781004e))) (q (q (w 0x166c01287fd004a 0x241c33c4027803a 0x1bc478815901fe 0x49c24a8a7307fa) (w 0xe04187402d8646 0x20e440887190252 0x49c19189410fd6 0xb442587fd135e)) (q (w 0x1d0c2cf87d3004e 0x942d482a10002 0x26bc45f801d0b36 0x942cd859f0fa6) (w 0x44442e4027803a 0x26bc3a187d3004e 0x166c2cf80250542 0x6000801d0b52)))))) (q (q (q (q (q (w 0x107a00ec00f0689 0x1b0a012c02f0072 0x21b2013c217043e 0x3dc33e402d8942) (w 0x3f4361403181da 0xbc038404f81de 0x2540d78155005f 0x2762c8886c80e3)) (q (w 0x2c0b58a59013d 0x116022840e81c7 0x452052c0a5022d 0x87c33e40e59532) (w 0xb7c04f410b842e 0x44610a825905ae 0x5640ab80b30c1d 0x1b0a089c1270167))) (q (q (w 0x39c176412981fe 0x16e567805a828b 0xe621b80390841 0x1e220a5c2191255) (w 0x29a20acc37b06fa 0x6cc0ba417b81fa 0xf9c5b0840a82fb 0xd4c0be83588327)) (q (w 0x69616b8b7282fb 0x6be10e82150d4d 0x15741658135103d 0x3a400f4135841e) (w 0x3a62fd8118803f 0x4662ae845b0e71 0xbf20d8c87f05d5 0x34c17e41c18436)))) (q (q (q (w 0x17dc3f782ea83ab 0xea104c1b903af 0x3e4526421580fe 0x8ae1f584788453) (w 0x2caa116c53f0729 0x9941a742318032 0x91e1328284848b 0x25c2127c1030d91)) (q (w 0x96e3cd8763017e 0x1e12135c9710ec5 0x1d92137c7d70632 0x864229424f849e) (w 0x10ba138c7690442 0x9c410d8217043e 0x15540ff827484e3 0x1dbc1b2874a84e7))) (q (q (w 0xa46013878284eb 0x75214ec4cb0b75 0x86c11441d583f6 0xf9c2ac8b44855f) (w 0x88410c86c2857b 0xb561658b288443 0x11d20bfc17f08e1 0x16e437382ef92be)) (q (w 0x662178c55907ce 0x278409d430189e2 0xce606981128623 0x93e3b280f3049d) (w 0x6fc06f83111171 0xcf614185708623 0xef416982c50411 0x82633488c50776))))) (q (q (q (q (w 0x1b0a1a2c8bb136d 0x2921a6c199010e 0x13c17e40a5807a 0x86c1978363164a) (w 0xabe19782ae869f 0xd943cd825b0381 0x21c180435d8ec6 0x9e436185e90f1e)) (q (w 0x1c7c5b68353150e 0x11bc09d4301817e 0x71c16983c08277 0xe5657f86ec8713) (w 0x27a1d2c1c30785 0xbb2095c0470256 0xdac0a840db81b6 0xece1b687ca82a3))) (q (q (w 0x23320a5c3630295 0x127c32a43b58636 0x44600681108783 0x1d21a7c591069d) (w 0x6d403840758496 0x38e1b380e280e3 0xc02051c0a30461 0x10ec2e0423186ce)) (q (w 0x15041e043018872 0xf601e80a28783 0x1eaa051c559118d 0xf763d987b712e6) (w 0xd321f4c5950f41 0xc645bd434d829a 0xfbe18c89d687d7 0x1aea122c15f0489)))) (q (q (q (w 0xba424243f58c56 0x17e07f805e87f7 0x4a2204caaf10e1 0x2cc43ce412981e2) (w 0x3d408280148817 0x416082819881eb 0x1e6c3b1825b0461 0x15ac2ab84288463)) (q (w 0xd941b1874c881f 0x1d3c1b387888823 0xddc3b444158822 0x8d436144178e96) (w 0x102610784088837 0x1b1220ec31b1365 0x1d8a20fc00b0006 0x164438f879b00aa))) (q (q (w 0x283c05080558822 0x10fc3c744258702 0x1b0c36f80610516 0xbdc05f8b6d06a6) (w 0x1e6c3b182df150e 0x10442c8805506ba 0x2cfc2e3842c80ab 0x1114212829d0702)) (q (w 0xf0c56482d080c3 0x18437686690bca 0x34c02a81cd068e 0x217a030c381141e) (w 0x235a118c5910462 0x1840d4823109a2 0x1b92030c381141e 0x245a145c29d088a))))))))) (q (q (q (q (q (q (q (q (w 0x96a028c0511336 0x46a02ac0550b22 0x183414e8b3f088a 0x198c3328885112e) (w 0x73402882cf0786 0x1841c08a0f00aa 0x2cfc22288de80a3 0x1a842844055853a)) (q (w 0x1440d482311186 0x1461c08061141e 0x248c44b8a2d0461 0x14414f83c30cc6) (w 0x10cc2f740518702 0x61423c80a70032 0x179430e895f0282 0x37c45c86ed0dce))) (q (q (w 0x66188803f09b6 0xf0c33188971171 0x254c03b40198032 0x185c0c0815f007f) (w 0x64028406189b6 0x18606f80608033 0x198c00c829f0785 0x661c0805100c2)) (q (w 0x225c16140518596 0x6402883c30cc6 0x1462b585be8033 0x1ea030c5c70139) (w 0x8e14382850046 0x206a030c38100c1 0x2e7c2c084f1011a 0x1d9c4ad8b6d150e)))) (q (q (q (w 0x14203bc8630f3e 0x167c030405189b2 0x10a42f9802280f7 0x17cc2b08022814f) (w 0xa7454280510852 0x1b6c368863d112e 0x99446d881d0b56 0x71c0df838106a6)) (q (w 0x8e0308019076e 0xa745428051014d 0x1b44151863d112e 0x16ac2b0838f0db6) (w 0x8c1b287550dea 0x6ec0df834700f6 0x18400c83b7038e 0x104446d80768047))) (q (q (w 0x6dc0df81c90046 0x1b0a00cc3810032 0x1ebc00c40238b22 0xc6413582fc8033) (w 0x1463c1829101ae 0x86c18c80f305f9 0xddc0bc878300a2 0x237c37286b880a3)) (q (w 0x225c14e8b3f088a 0x1c9436d86d10cd2 0xe1c2d5881d1086 0x18446d87f1070a) (w 0x16743be40198032 0x8b42a189f880c3 0x43de4077864a 0x6646d801900f7))))) (q (q (q (q (w 0x29e3b284f110c1 0xb5206bc2070499 0x29c43de411b8d82 0x21bc2c6859510da) (w 0x226c00cc8db0032 0xeec0dd828a8283 0x19a444b8181877a 0x205a0c2c6db0da2)) (q (w 0x20e21584f10106 0x7e20d4c89d0b71 0xe9c186422d84fe 0x96e33088b08463) (w 0x1acc292426b8c9a 0xa1e2d287d484ff 0x50414ec0010f69 0x16ac00c8184853f))) (q (q (w 0x6ec1ca86e4830b 0xef41dd84cb09b2 0x205438e8913146a 0x215a151c0191076) (w 0xaec1d84287850e 0xd1e10789be85a3 0xd763e8859f10bd 0x1a32096c12d0919)) (q (w 0x5043dd438581be 0x1564582438f8f6a 0xec60a08bd0872b 0x16443ea85a310c9) (w 0x4dc17743b7941e 0x10c02a840d0dce 0xef413383890376 0xf9c0c486630ce6)))) (q (q (q (w 0x1f5441580438032 0x1c7441d88151786 0xedc29385dd141e 0x2f442c8859508fa) (w 0xec41ae85910b2a 0x60202ac5910b2a 0x1acc47486690dce 0x4ec2df41378032)) (q (w 0x198c33288970c1a 0xbf209dc019077a 0xc641bb85e5027a 0x1e0c02e879b0dda) (w 0x22c416582c50516 0x20ec38e80190776 0x1761888763102a 0x17433188970c25))) (q (q (w 0x27d409d81bb038e 0x14741f6851f03f6 0x1c7441d8815026e 0x20ac24b8487021a) (w 0x16545e1805513ea 0x1c7441d8815026e 0x16fa02eca0f0b22 0x72426883bd1132)) (q (w 0x43600c8bc310be 0x203441b87150309 0x165402e810d0282 0x9ec041405d8b22) (w 0xa4c14d824f0ade 0xddc040821b05fa 0xb2c3b288610f3a 0x6dc0df81c9057e)))))) (q (q (q (q (q (w 0x25433483bd0776 0x16ac5bf825d0db6 0x1c8c05b878504de 0x15417f805d10d6) (w 0x15600c85950b22 0x17602a82a30f71 0x1e843d585590085 0x437f87ad0f4e)) (q (w 0x177429585b30612 0xaec04f89090a4e 0x28840da804b0b86 0x1742e38b0d0932) (w 0x15414f805508fa 0x10c2d485988087 0x10e02a846d0b6a 0x4025c71b0f71))) (q (q (w 0x1bf202ec04300aa 0x14542e185c108ae 0x1d3c3da84f302b2 0x6dc0df81c90596) (w 0x19a430283bd0776 0x1eec2d586db0dae 0x154021805d0002 0x164414380438032)) (q (w 0xb2c028879a80ab 0x1bb433483bb1162 0x27cc3b180550c26 0x6409985911786) (w 0x1eca028c5b50086 0x15602880430b42 0x1dc3b58b0f1161 0x16943d080550f6e)))) (q (q (q (w 0x1443d987b90ab2 0x43200cc0430032 0x641c785b50b22 0x1c6c4a140198b6a) (w 0x400c804b8096 0x1ecc2ca88588033 0x1c4441a8809030a 0x642ce80190086)) (q (w 0x149c1f940198002 0x21b42c8807a8087 0x61443740518032 0x6440e88430e4a) (w 0x165403d405180a2 0x27a00cc01900a2 0x702028c1f50102 0x8443ef40558632))) (q (q (w 0x165c00087b880bb 0x22b203bc019109a 0x83c28f408390f2 0x4de2cb884c821b) (w 0x1ec209dc5970ef5 0x163c00c813d8002 0x2bda03bc0770b22 0x13941794141841e)) (q (w 0x2f0c4c8415989ea 0x61600c867e8303 0xc320c4c3170619 0x8ec18241b583e6) (w 0x6fe10387708377 0x70640082c30f19 0x35a088c2350221 0x1a3c4db40d78592))))) (q (q (q (q (w 0x7ce4748adc838f 0xf0a0fac0770e89 0x9e41ab4211838a 0x1b92127c3670d02) (w 0x13341dd83bd0372 0xb4c162811684bb 0x9be2a985b6822f 0x1492145c6af0571)) (q (w 0xa7e2b482890866 0xa8e000859d0f65 0xb6446f86e50749 0x247a169cb3f099a) (w 0x24f2177c2b90ace 0xe7420e42f389ae 0xc260908488860b 0x97e037854104bd))) (q (q (w 0xc4600085970f49 0x28f21abc5591001 0x1fdc1ab835d89a2 0xae2188c8010622) (w 0xc744d442b98d56 0x21e043810486af 0x4161a588bd0b71 0xc3a1c4cb1f10d1)) (q (w 0xc6c007811f01ca 0xe3e15c8a1081cb 0x9f21d2c0ef149d 0x26141a98175051a) (w 0x2a0435e89a91522 0xf4c1cd86bc82eb 0x71c40f427d87b2 0x6561178194838f)))) (q (q (q (w 0x27b2117c39106ad 0x127c486428d8ac2 0x846167821086af 0x52601581491221) (w 0xaa0d2c21d0349 0x1bc09383571222 0xec61fa857a86af 0xa021dbc20f038d)) (q (w 0xe7439340138026 0x4540008700877b 0x4560248705008e 0x107c00c858f0e1d) (w 0x24c04d8099022a 0x16743894093801a 0x24e4b680930e3e 0x12402383bd0629))) (q (q (w 0x11e049870b0e0a 0x1142024c1b71415 0x1adc1ea4093887a 0x11e2cf80468133) (w 0x151204dc52707f9 0x149c20141158a4e 0xef629b8388862b 0xe221f6c53b0711)) (q (w 0x8f41c443f38a82 0xfd62be8388847b 0xe221fec52d0711 0x9041c443ff87fe) (w 0x8de11b83888483 0xe2211dc23b0711 0x8fc1c442438486 0x100e4928388847f))))))) (q (q (q (q (q (q (w 0xe22206c8b70711 0x23841c4441192f2 0x10963358388883f 0xe22216cb4f0711) (w 0x10641c4443193fa 0x10ce3f683888833 0xe2221cc9590711 0x3841c4443b9732)) (q (w 0xf061e0838881c3 0xe22150c5270541 0x741c444138826 0x10f64eb8388803b) (w 0xe221f7c3ef0711 0xd3c1c443eb87d6 0x4b6293812c869f 0xe2212fc25f0711))) (q (q (w 0x149c07241bb8376 0x11e023871e81cb 0x11c2c880010d2d 0xe006800b0006) (w 0x2e26d80e70bbd 0x3600085950d2d 0x11aa023c003013d 0xc310409f8006)) (q (w 0x10fe00186228713 0x18b2222c0030c49 0xc32744478006 0x54e0018152889b) (w 0x194a228c0031231 0xc0b9445d8006 0x1096001842482e7 0x1a0222fc0030cf5)))) (q (q (q (w 0xc27d44638006 0x119e001868488cb 0x1a42235c0030d11 0xc0d5446f8006) (w 0x11de00186bc8357 0xaa092c0030249 0xc028402b8006 0x93e001824e80a3)) (q (w 0x5220bac00302e9 0xc1ab41498006 0xe001827c86af 0x3c13d80bf02f9) (w 0x6b405c804682fb 0x22b20d6c3d30556 0x8ec023427d918a 0xc8c11e825e8477))) (q (q (w 0x10f6191843c8557 0x56a23cca7b07ad 0xffc184447f8056 0x1206103881e8613) (w 0x218400085950f69 0x7c60f882128913 0x83c24485610fb9 0xae436842138f2e)) (q (w 0x123611b825e8917 0x119a249c3ff0909 0x1584506446786da 0x217c2448797092b) (w 0x84e10987b50b22 0x2b2a251c4db1479 0x165c14e44a98482 0xfaa25cc0191092))))) (q (q (q (q (w 0x1ed442987d1024e 0x42cd859d0b3e 0x12f603483b887d7 0x4140d4819b022d) (w 0x47c4a041179322 0x16441f5885e8337 0x6a614e84b90e82 0x6640c884c50cb5)) (q (w 0x20421f886287d7 0x84c1b883eb0973 0x2e9a1f5c4890702 0x62e1b884630316) (w 0x62c1e784b90525 0x86c0a881790c96 0x1fec1b882dd0652 0xfaa0c5c2130352))) (q (q (w 0x195c43f82ed01a6 0xf6419487b50692 0xb7413282b308c6 0x6a43fd821306e2) (w 0x62c14e42b38702 0x283c244418b8566 0xcdc159c85f053b 0x1fec1b8818b08d6)) (q (w 0x6520c5c2130352 0x564043419582d6 0x212407a8195002a 0x1fec1b882dd02a6) (w 0x21e2448213017e 0x5ac0c381a50029 0x2fc1b88463049e 0x192c0a840158426)))) (q (q (q (w 0xcdc1ec40f58426 0x3d43da808710be 0x62c3f480bf002a 0x1fec16e817906e2) (w 0x212200ac2130352 0x1d7c244858f14ce 0x217c2c887b5002a 0x51c4884015853a)) (q (w 0x11e2043c02b0472 0xb5c02340f580d2 0x1644159414785be 0x1ed400a845482a7) (w 0x12b400ac48902a6 0x56624e849282a7 0x16220c3c3ff0779 0x79400a418b859e))) (q (q (w 0x6962528014832b 0x520d4c4990029 0x129c00a41e58962 0x93e27980148427) (w 0x520f1c1e30029 0x13b400a41df83be 0xace2778014853b 0x5216bc4f10029)) (q (w 0x12bc00a42dd88d2 0xfae24b801485db 0x5222ac49b0029 0x7ac00a4463891e) (w 0x11a6270801483d7 0x52235c4e30029 0x74c00a41d983b2 0x7b60f6801483a7)))))) (q (q (q (q (q (w 0x520f4c1e90029 0x143c00a44798a32 0x123e28980148913 0x5224bc5150029) (w 0x140425a40158a2e 0xe18e80028933 0xc2218fc31f06ad 0xc8453c4309893e)) (q (w 0xd1e2ae83468643 0x1eb2043c335010d 0x1eb21abc0010b2a 0x2ec244449b8b22) (w 0xffc1d14489891e 0x11242ac85848747 0xd5e1ab883f089e 0x1212224c0010935))) (q (q (w 0x1b02227c3ff07d6 0x112441d83570152 0xb740f680148153 0x1cb400c878c86af) (w 0xd2454a825a8893 0x4c2a3805084b7 0xa6c4d28277031a 0x2fc10c8377052a)) (q (w 0x6408180f30d8a 0x99412d401381f2 0x16543a340518706 0x126e2cf873084b7) (w 0x9dc02344a58e8a 0x1d40fc80b903a6 0x28b42cd84c50482 0x11b433188970b76)))) (q (q (q (w 0xbe41864277817e 0x63414c81f7094f 0xf0c1c081b700ea 0x8641bb82770776) (w 0x40c07986c5017e 0x1d143958013057e 0x129400c80f908da 0x3e42ca87470b22)) (q (w 0xebc4d4418d8032 0x1bb4334835f0e62 0x6340a382f90c26 0x4c15f85950e8e) (w 0x1b1405f87330e92 0x3e400c810301e6 0x26dc036873a8027 0x26a45c784470222))) (q (q (w 0x257c24d8319046a 0x16443a285b90dce 0x3a2036c0190e92 0x68406382cd0582) (w 0x2a41c181051322 0x7e411383070b4a 0x9ac39883830de2 0x864398838300a2)) (q (w 0xd22028c72b0a9a 0x31e2dc86e1152a 0x9940638381094d 0x1d142cd824103f2) (w 0x34c03680510b22 0x1b1405f87330432 0x3e400c810301e6 0x6412d80130a9a))))) (q (q (q (q (w 0x1fd2009c0f90892 0x11d400e83e7089e 0x167c3e088850b36 0x1ffc1888a1101a6) (w 0x1a7417c85950b22 0x3cc08180f90026 0xf641cd845c8027 0x17d200ec46507a6)) (q (w 0x2a404840518152 0x24605485f680db 0x176a063c0a90731 0x2a421440e98152) (w 0x6860548ab2831b 0x2d7a0fbc0a911bd 0x2a4554426b8152 0xb360548a6484ef))) (q (q (w 0x2e8a17cc0a907c9 0x2a401e43078152 0x75e05481d6807b 0x822052c0a90149) (w 0x2a420742098152 0x976054825c8733 0x102169c0a905a5 0x2a408b40418152)) (q (w 0x262407786dc8153 0xc6c4ca81270226 0x1ef442d84551392 0x183a08bc0010b3a) (w 0x216c0f4831b024e 0x42ce81170f7a 0xe6e0f285b2822f 0x26621d7c4450b8d)))) (q (q (q (w 0x103e2ac83e58146 0xb3c45885591635 0x113e2c8884c8853 0x72232c59f0f99) (w 0x15ba00ec377062e 0x10c2e144758856 0x2394507844e8087 0x12962b9833e889f)) (q (w 0x171a1c3c3871629 0x54c2d944a7888e 0x77c0ae41538a86 0x4f6227813c895b) (w 0x1472257c1a90909 0x265442d44b18d56 0x166c2ce89c9047a 0x12d62c8886d065e))) (q (q (w 0x13e2256c0f90959 0x29f225cc7d90b22 0x165c0a8885101a6 0x9b417c882e82a3) (w 0x147421d816502c6 0x80442d834b0692 0xfbc1c0851f0b3a 0x158425c87250b36)) (q (w 0x1b9c47486e1152a 0x1fc40a8879f0586 0x546401809d0ece 0x16040ba803305f9) (w 0x24cc09780cf16f2 0x2614117830d0472 0xc641c8835b096a 0x165443781510972)))))))) (q (q (q (q (q (q (w 0x12e440184671006 0xcc00c8a188067 0x1d42019c4b50e92 0xaa067c7a10766) (w 0x165c39e412f85b6 0x5d61768a7682a3 0x61a100c213091d 0x76c0714187846e)) (q (w 0x2a1c22283a90756 0x52071c36701da 0x11a076c1e905ba 0x1212117c1e90c86) (w 0x21c07a42c388c6 0x38207ac32304b2 0x39c0e342db8b06 0x20ac426879b0ec6))) (q (q (w 0x25c16d42f98f72 0x265421e839d084a 0xf5a16dc23d0646 0x1a453d8323010e) (w 0xd6c12b846e86b7 0x4a6094884c84af 0x21b21adc4d70b7d 0x4bc043439180b2)) (q (w 0x4be2d082da810f 0x48c1858981008d 0x11dc1e38b348753 0x21c001832301ea) (w 0xc11c83a88007 0x3d62cd82da8007 0x3c607880ff0cf9 0x3fe47188a51055)))) (q (q (q (w 0x56c07a80590059 0xc8c001808704ae 0xe02c812f10b6 0x2302016c8fd05b5) (w 0xc4a016c02d073a 0xc8c12a806914f6 0x2a7c43640598006 0x23f2016c323005a)) (q (w 0x21e23b82db0642 0x24d211cc02d0246 0xb6c11c86c3022a 0x48c23b811f080e) (w 0xc8c0ae8035005a 0x29ec1c442398006 0x95212bc06904ab 0x8e612b823903ce))) (q (q (w 0x48c11c8149010d 0x4bc42b402d805a 0xd4440402d805a 0xac0ad81550942) (w 0x49c4888059120e 0xc8c203809b005a 0xe2015c00305b6 0x150c2c784b3062a)) (q (w 0xc16d806f063e 0xc01588768007 0x11fa001c2db0722 0xc09384a11222) (w 0xe12b83910646 0x39c5c4402b81ea 0xb63d9875d0f2a 0xa8201cc06516f9))))) (q (q (q (q (w 0x1e5202cc31513fe 0xb7c3d988570a16 0x1104130810b1452 0x16411e825f052e) (w 0x216c1dc806f0646 0x21e200841080b3 0x21644238af10735 0x1eca07ac58d0b1e)) (q (w 0x166c42b410b8002 0x21c412832301ea 0x2bc40f4405980b2 0x16342d6885902b6) (w 0x215c2c78846810f 0xc8c33e811f010e 0x3d60348857104a 0x115c2b985590725))) (q (q (w 0x163436685c510b2 0x69c04381e90616 0xc43d988470eba 0x1fc01d80fd01e2) (w 0xb7c07a844b043a 0xac3fc83230222 0x10144ff882510b6 0xc6034809510ae)) (q (w 0x16442c7802d108d 0x165c423402d82f2 0x21e08689f50f66 0x5743d980d3170d) (w 0x1b0408c81e5095a 0x21c35988e9118a 0x1574016875d03b6 0xc8c03480310f2a)))) (q (q (q (w 0x27fc412802b0ff2 0xee402c8857080a 0xc62cd802d90b6 0x2e3c22581110cf9) (w 0xc8c14b84bd0772 0xc6018823d10b6 0x3842b98b1105a9 0x1fe411e843d0702)) (q (w 0xac0188b690f2a 0x42a015c02d0b36 0x15644f2402d8b2a 0xc401688588063) (w 0x2702015c02b07c6 0xc611e802d8136 0x56a02cc9ad0055 0xc44ca408783d2))) (q (q (w 0x49c191815b00de 0x4b413140318056 0x53c02c844d006a 0x8f401881270226) (w 0xc60158323132a 0x49c4838a5107c1 0x2704018802b0646 0x92401540318056)) (q (w 0x26c11e8994806b 0xac018849f006a 0x5840fb402b8646 0x2bc438d403182ca) (w 0x1ef422387f2806b 0x26e2ce87b880b3 0x167401540f18056 0xd449787aa81eb)))))) (q (q (q (q (q (w 0x3c42c780f10f62 0x7a41dc87bc806b 0xd4109832302ba 0x1ef41918b7e81e3) (w 0x48c32181568217 0x3c4034810b008e 0x3c601a82130646 0x3ec01584190135)) (q (w 0x1ee2078c59b01e2 0x1b42078c0f10b1e 0x34c178410b8962 0x54c0ae87bb0f56) (w 0xc8c04d81e50b1a 0x1ec402c81e900d2 0xd6015803501e2 0x34c4d340598002))) (q (q (w 0x3c6253886c8137 0x43618d808f022d 0x20bc2ca8af110dd 0x166c2ce885b0866) (w 0x286418d808f021a 0x23c04e831b011e 0xc6c059408f8636 0x1a2c2688a088167)) (q (w 0x43643685ab0da2 0x127c088c59d10b5 0x2b443b34123905e 0x21b40868122825b) (w 0x21a086c86d022e 0xc2c15b8047008a 0x164408b886c810f 0x44620e8110822f)))) (q (q (q (w 0x216c08980f90259 0x19a408883810b3a 0x43408b85ab0db6 0x4362c8886d0636) (w 0x44618d84550225 0xee2086c10d1431 0x45e007823503fa 0xac091c47d0541)) (q (w 0xc8c25e8116825b 0xa8411e411790da 0xac097c47d052e 0x8f20a4c7830646) (w 0x87412c8039022a 0xee208ac32300ca 0x456436811505be 0x4540a7c1230555))) (q (q (w 0xac08b86c3043a 0xaa08ac7830292 0xdc0ae4117829e 0x25c021886c806f) (w 0x4d457889968087 0x1e6c3c180030ffe 0x12940704097822a 0xac23e859510d6)) (q (w 0xb5c04440e1847a 0x38401a820f05f2 0x20ac165846d012e 0x157403282590172) (w 0x45408b80090f36 0x10c11e823102ee 0xc8c00187ff10da 0x1600280950f06))))) (q (q (w 0x14426812907e1 0x96405780070012 0x1941918043047a 0x23fc08c40058f06) (w 0xd410983e3041e 0x4a42cb805f0076 0xc3ff8323109a 0x17e2ae8065000e)) (q (w 0xec01a80d3076d 0x17c23683df01c2 0x2bc2ae80050856 0x10c11e82590172) (w 0xc3ff82cb0646 0x45c41580650f36 0xe0788783022a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,53),(1,74960153063112446982422568),(4,14631403653),(5,4612172453919945162781),(6,139099093745796),(8,14631403667),(9,7084364962158684577836),(10,118761215754336),(12,5704785945),(13,12483231802),(14,869295345544568989),(15,169330495365125),(17,815240602794885240),(18,8560226109437932511365),(19,9150400305012298367096),(21,100616656592982),(22,7969961823725855907943),(23,900812295524974729),(24,2150123604822501389363800002658310),(25,17047134377),(26,824257699197952052),(27,65289263105105319632633989),(28,70124486732196270763614341),(30,2804112281281264459785),(31,855786745685557292),(32,30829600855720030204313616),(34,905319193217540233),(35,11678236816),(36,88518806741033),(37,8322482228),(39,9150400301163202388088),(40,1751925545827958790),(41,9335169524311380041848),(42,6936800029964013740180),(44,100617394921625),(45,6004246896784072951436411433779209),(46,14647012061240331747334),(48,117659019452456),(54,1823983139865886726),(56,495233748711197223085636001940),(58,66498742336049359281397801),(59,8053596185),(60,11068393247788337758237),(61,2080948),(65,27984830509),(67,4381498184017550647111335567106144),(71,100617461948569),(72,1765436344710070278),(73,114912388055181),(76,5030515483991691649145729809907864),(77,10000212021),(78,17047134328),(79,131403519107230),(81,28253855780),(82,29015916919841163728584713),(83,9298154421375527026716),(84,20771378172080639769551529881188368390),(89,7969817698090406297748),(91,66524816064553),(95,102815948365981),(97,9408704252291330678808),(99,1805968741356404742),(100,37782916796572980434305056),(102,7822230220408129495172),(103,7121271974842505527324),(106,119860458881048),(107,162730741145638),(108,102258474131485),(109,169330495365139),(113,9408681745840482754707),(114,6752323574879495544935),(116,1841997538375368710),(118,972888030699462752),(122,100616656593017),(127,977365239832690760),(130,563009331210444826),(132,23958298669),(133,25300926532),(134,1144014922814005313),(135,434221),(136,7932924209942987178080),(137,7969961814929762885780),(138,9150409314409770844200),(141,230904824340525),(145,16643842135),(146,534855083523274103454310801556),(148,9150314727822211350612),(149,968374536876777616),(150,1116993324244476007),(151,74960190042177784756985943),(152,963870386419851410),(155,136351589531732),(156,4612172460518357049369),(157,99517077291048),(158,1736788),(159,8389304393),(160,8389042221),(161,46734143561748),(162,169330495365149),(163,97318390276254),(165,8707705475438841536675),(166,9150314730021503279224),(168,99516003549208),(169,1121506820483260512),(172,136903627710566),(185,986391133604241540),(186,60755311598650549368684640),(189,6936804533563640979589),(190,981888085410554019),(191,12544168813476163264525),(192,623996737812874251678750531632),(194,136893560160281),(195,8560257634633377931366),(196,869299193969549478),(197,1657385141381111849),(198,1837526928123854914),(201,414377900331573318),(202,106113677893728),(205,9408681751889541537939),(206,1351805),(208,14500744172886779510820),(210,136903762026592),(212,136903762042976),(213,97318457319579),(214,58337681405931764204232855),(215,6715394058485618589750),(216,28253265956),(218,855785096552423587),(221,1148535564469084262),(223,864783491727204389),(224,1711506409752199232),(227,382846103521099796),(230,99517077585960),(233,88521357631584),(234,846777897162416149),(235,762591013431379944609935392774),(236,106113677910112),(239,88521223381088),(241,88521223315552),(242,136903761535072),(244,88520954880096),(245,106113677860960),(246,106113677795424),(247,99517077053480),(248,1338767792904866543444695304945668),(249,28253200425),(250,136349643374657),(251,262470491963644309505084358662),(255,195720317837347),(256,990909026748538976),(260,130868655236269402019307526),(262,1603350192525221893),(264,1441205211434917917),(265,119311307055200),(266,59243748473238045546578053),(272,9150400307211321622648),(274,117659959230488),(276,6789217065776431997081),(277,1531274456545730580),(278,6862972516324257071267),(279,95668317397088),(280,1148520721666203814),(281,10847144912193109418018),(283,92919941062758),(285,761200156850913382),(286,100616656707686),(287,96218475946086),(288,100616522457190),(289,100617059360870),(290,1414224301640892475),(291,11068816619138860818468),(295,139103053258848),(301,99516003876888),(302,7708107968794513469805570184945670),(307,175926222970927),(309,53171270007002193249724695823788670982),(311,208915598762076),(312,815242252061605928),(313,881503376929509999593130385449),(314,6973684503757633945628),(315,163424709428498568361369796612),(318,29058572333),(319,237501759914020),(323,136353804632184),(325,209465354068009),(326,563000536325267497),(328,9150400302811999830056),(331,828762947891437715),(334,121510330343520),(335,13135432902703831162916),(337,14362771577),(342,563009333223923780),(343,815246651652546713),(344,12483649703),(345,139103053652064),(346,100067638566964),(348,229256563367977),(350,68725181587492),(353,118211795796064),(358,15053020599040051159106),(360,8818408463377465000094),(361,7708107968794144530410048858595334),(363,121509793472608),(364,208915598516253),(366,114912455172192),(370,175928370536465),(372,136904835653801),(374,119310501748832),(375,68725651120169),(377,1711436584387452957),(384,139102248345788),(385,35737685008416),(386,9408807857626910466201),(387,980545228758551464768329465862),(388,968384431072108646),(392,1135012667334598720),(408,544988885588221977),(409,833265447134494760),(412,7969961814929762885653),(414,15906471981),(415,68726859595824),(418,169880251342868),(419,1603328201487458349),(422,41210530464962942217978345482055991416),(423,56523960567554251311480934),(427,972888033383817312),(429,1711436585126076445),(430,563016481123344469),(431,1441187618846335024),(450,1531292598487195673),(451,1441205211435065375),(454,292763115857412128),(455,68727597277225),(458,563000535318659104),(460,15053106174029839482925),(461,1121523862913359968),(465,118211795820646),(466,55617340025843423485517960),(471,17114292368),(472,1328622920084013102),(474,855784546662293651),(478,127556637737062),(480,7933005282983690838118),(494,534845411969048621400455708724),(498,68726725247012),(500,139100435169332),(501,119311441666144),(502,130855172620390),(503,855784546662424678),(505,128106594902118),(506,140203772993638),(507,11806744970122003750960),(509,1121524414817165481),(510,131407277252710),(511,118210990497894),(512,14362935495),(513,972895730502123622),(516,35738289086509),(517,9297974255401676275756),(518,911223006956026725537008877616),(519,8389361700),(521,9408668240538890272870),(522,851283137400242204),(523,6973684503756694421532),(525,74960153085638142573183096),(526,968378385771700377),(527,7969961824275611672678),(530,869295343665283174),(532,563010430923423785),(534,1121505171148709990),(535,774708206148550700),(536,1071984269093052518),(537,968384433085423718),(538,8389599268),(539,70125667485961969869062276),(540,118210990096486),(543,140200686117008),(544,8560230603689764896913),(545,563009333559468052),(546,140200551866512),(547,140200551833744),(548,864785696656367660),(551,14228562004),(552,70125667436400930001584260),(553,756693807639068712),(554,119311441272928),(558,106114751766686),(559,9408708773487171707040),(560,7464194160325719286939221154316294),(561,119311441764448),(562,116560447348820),(564,139103053766752),(565,121510732996704),(570,16913375451),(571,106114751733918),(572,990910679237263456),(576,1603328201487392809),(577,8560118005452542083217),(580,120960775757920),(581,207266330812457),(582,60755311598652749063069798),(583,120960775880800),(585,118761685852262),(586,8389599277),(587,120960239009888),(588,9150562459341049888865),(589,100065759666200),(593,563016481123246109),(596,9408708772937415811174),(599,136903627685984),(600,27985281092),(604,17047142581),(607,1878052727834763290),(614,208915598630941),(615,1585320401457291341),(622,119861130395734),(635,1139547059998621724),(639,1576312102422495262),(645,8120606765),(663,128106528039079),(682,195720250761257),(703,136353737048184),(753,1391662868097171476),(761,3350797),(770,3481969),(777,3113085),(782,3547421),(792,3449129),(794,3547433),(797,3481901),(798,3547437),(814,100067101843500),(815,119860458913820),(820,3547457),(822,208915598680141),(827,3514697),(831,16710795316),(837,229254349103177),(846,864780198695960640),(849,544988887400390688),(850,3514721),(853,3416421),(854,1711436585126076501),(865,1116981777828708472),(866,729666712316706840),(873,207266331238485),(874,7121289990347640987785),(891,415961757322706005379592093700),(893,85838345315541998721253396),(897,175938973736992),(899,7969822189595405746312),(907,109959485259848),(939,1657384041869320233),(967,136354073247864),(1005,105015105847459),(1033,1441187619047579689),(1056,138553096503420),(1082,175926222757905),(1086,25301065836),(1087,3449141),(1090,3416405),(1095,139102986403949),(1097,544971293200818208),(1098,94569275629715),(1099,3416445),(1104,3514709),(1107,20669964329),(1110,20669964333),(1112,175926223028265),(1116,208915598581789),(1119,17114341559),(1122,3547445),(1124,1441187617638162457),(1132,209461327560736),(1133,2089023),(1137,977391630326628438),(1138,12147720276),(1139,833265447134036008),(1140,3449189),(1142,977391630326628436),(1143,833258850064728116),(1148,1711436585125978141),(1153,4612172433578443177996),(1172,100066833408040),(1175,136902687924377),(1176,119860459110452),(1178,8560118009301034098824),(1182,208915598639149),(1183,1148521271623278762),(1184,1148520721666203798),(1194,1414166021082112026),(1197,855787295844180131),(1198,58337459977440638203617416),(1199,3449173),(1200,68725986992148),(1201,37782326356633139330547744),(1217,139104864895028),(1224,4612172442925231693872),(1225,562985691509088301),(1226,968375087236694169),(1242,1531274456545697812),(1244,23891124260),(1252,17047142521),(1253,968375087236694163),(1258,544988885588246557),(1260,7464194158209324258287834796113936),(1261,544988885588221981),(1265,68726725247044),(1268,13134928553979780874380),(1271,68726725148720),(1272,209463139803156),(1273,563009332753702937),(1277,1531292599292960788),(1285,66524815892512),(1287,1024121),(1289,3121273),(1291,1333094629981364232),(1292,17047134292),(1299,66497856896837421186056339),(1302,208915598680149),(1304,842268249215500451),(1308,1333140808999944228),(1310,68727597793372),(1313,8120606761),(1320,118761685459091),(1321,105565331071040),(1322,29058572324),(1323,7121289985950198530201),(1325,14362787961),(1327,8389599324),(1328,1387155418031357981),(1329,972895730300870809),(1334,1657464863356223536),(1335,13577952160615324262448),(1349,68727597703253),(1351,68727597604893),(1352,968378385838825619),(1354,3383611),(1358,119860459126838),(1360,195720317870121),(1363,1657464863356452912),(1366,13578244930325969379376),(1367,21542379556),(1368,1531277205727518740),(1370,136352395354232),(1372,92367299215400),(1374,8120541225),(1375,1441187618846269481),(1381,1148524020133961894),(1384,1441205211435089949),(1387,544988885588246553),(1389,100067638714420),(1390,23891124265),(1393,1333126515751460900),(1398,53332018634781),(1399,68725651447881),(1400,68725986992201),(1401,8389042217),(1403,1024036),(1404,23958888493),(1405,8388976681),(1410,4612172457769041264672),(1411,56628540186665),(1419,1441205211435032607),(1422,59379802611780),(1425,7121289990348245041297),(1428,202317521879085),(1436,8560176560494236450949),(1439,25502392427),(1451,1441205211434917905),(1452,23958298665),(1453,486435493899575337),(1457,208915598680155),(1461,175934678769712),(1467,68725181227033),(1471,1148519072331587753),(1480,229256563884124),(1483,23891189805),(1488,4381530368342878032642343640907921),(1503,810740296265924657),(1505,138555109081197),(1510,136351657033768),(1511,138550679928953)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2189203 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8c2002c22d0d85 0x21b4191819b0836 0x8f414b80048077 0xc5bf803b025a) (w 0x4543c1886d0646 0xc14880588007 0xc8c015812f0f06 0x1dc3ff40038f06)) (q (w 0x160018745156a 0xee23482b30f1d 0x1e6c2c880010f11 0x21fc33282108087) (w 0x10bc016824080b3 0x265422a80fd01de 0x1e52016c31b0222 0xb6021802d0b3a))) (q (q (w 0x16543ce84d10d15 0x1e4401685ab0da2 0xb63c484490086 0x10ca02fc59d0085) (w 0x10c02f87950b36 0xbb4076405f8892 0x21e17680868113 0x61a016c05f0059)) (q (w 0x165c3c9405f87e6 0x22fc0008789005a 0x6b41e8402d8f3e 0x10c016865c812b) (w 0x99c1c581d6805b 0x2314334820910ea 0x16e02d82508087 0x25e17681eb02b9)))) (q (q (q (w 0x1f5205cc463090d 0x72c04840e1800a 0x43a74091837a 0x3c61b9802c81db) (w 0x16a40258af10cfd 0x45e45f87bc822b 0x16943d94119856a 0x1e843d58159025b)) (q (w 0x1daa08bc119022e 0x12c3d5892f0852 0x19fc00c872f11b6 0x1e943de85c30ae6) (w 0x2c1208bc5a9022e 0x2ec01b4119838a 0xde21184370842 0x46205dc4470619))) (q (q (w 0x17cc0c6411989ae 0x115c23c407d80fa 0xacc2348930825f 0x52608a8116826b) (w 0x136c24781df0e9d 0x19fc0258aef098a 0x5260a481170b52 0x6143d2414f83ca)) (q (w 0x61645f87a082b3 0x1e820c3c8bf02b1 0x1ecc0c3c1870b4a 0x63608a87ab093a) (w 0x6140c681a90259 0xfe40c9412d82b2 0x542628457095e 0x171c21f81ed0912))))) (q (q (q (q (w 0x45c0ac858f0f62 0x4540c387b3025a 0x4543d54117822e 0x1cbc0a4814f0966) (w 0x1ee208ac7bd022e 0x197a08bc1150b3e 0x29a096c841049e 0x211a053c12d0566)) (q (w 0x1b0a096c73f0032 0x164408a41499462 0x56623580a6829f 0x61608a85ab0f71) (w 0x272c24180250d89 0x17c1f980bb0882 0x961ff8319047a 0x943958acb0185))) (q (q (w 0x1cbc3a4859d0e7e 0x46a05dc59b0002 0x184c12d40c383e6 0x46e000872f112e) (w 0x1afa0c3c55904b5 0xb3c0c385870236 0x9041f687350ae6 0xffc20f86c50952)) (q (w 0x167439f80250e56 0x166c000872f0e92 0x165454587468237 0x124439e80010e5e) (w 0x167439f811b07d6 0xb40fd82148237 0x2b7428f80d307c6 0x257c47489fb08e2)))) (q (q (q (w 0x13442ac85b70dce 0x16542cb87470e7a 0x108a0c3c0010e5e 0x172c03182dd07fa) (w 0xfac201830b0256 0x61a0c6c24307fe 0x63421c812b00c6 0x167439f80250e56)) (q (w 0x90c000872f0e92 0x962cd811b0176 0x544012813f0e75 0x1cbc12d80010e5e) (w 0x4241a340258002 0x2ee000872e80c7 0x2ea084c2dd096d 0x15743ab411b8b2a))) (q (q (w 0x4fe1648b288257 0x1ec20c3c3790059 0xcac22f418d889e 0x56c065815c8327) (w 0x56e149802c8197 0xb20d3c2790059 0x115424741ad869e 0x52e0a5802c8397)) (q (w 0xb200ec01d0059 0xddc01641d786d6 0x7f61b3802c83e7 0xb210ac3710059) (w 0x86c016422d85c2 0x86610c802c8437 0xb210ec21d0059 0xa0c1bf423186c6)))))) (q (q (q (q (q (w 0x8e614d802c846b 0xb211ec2950059 0x21401642498ada 0x22e045802c810b) (w 0xb2046c08d0059 0xa0c111424f8532 0x9461be802c8447 0xb212ac27b0059)) (q (w 0x1fc0164257851e 0x206040802c80ff 0xb212cc95d0059 0x256c016425b88ba) (w 0x9864f4802c84bf 0xb205fc0bf0059 0x6bc01642298452 0x886110802c835f))) (q (q (w 0xb213cc34d0059 0x14c016427b855e 0x15602a802c80a7 0x22520e0c2830381) (w 0x26401642838506 0x51e0a3802c8133 0xb20bec17d0059 0x38c016417b82f6)) (q (w 0xe601c802c81c7 0xb20a4c1490059 0x4c3a9402d8326 0x12c431740139172) (w 0xb3c1ca419387ce 0x52c057824e851f 0xa4e57887768523 0x1f043e680190e61)))) (q (q (q (w 0x1d1c00c884e852b 0xa6e01587ce8533 0xe62150c001029d 0x11a405342ab81d2) (w 0xabe2b38b90814f 0x2fc0a68a2704f1 0x9e60008114829b 0x265215ac2bb045d)) (q (w 0xc6c047841d010e 0xa845078762810f 0xb5618d83a4856f 0x3b2053c5b5014d) (w 0x1940ae40ed8b2a 0xadc3b242db81fa 0xc2422840ed81da 0xade1f9806f00be))) (q (q (w 0x7da016c1eb0059 0x8ca16ecb6316ae 0x2b8c2aa81ff0762 0x1b4431a86ab01ae) (w 0x8ce2ae82070db6 0x23e407642df8b56 0x1b4444b8559003a 0x7643785ab0916)) (q (w 0x643a4810d1391 0x43604e859710a2 0xcc3c3801d1431 0x654076401d813a) (w 0x165400e84b88067 0x1b540ab401d9006 0x7204bc2ed012e 0x81403c401d821a))))) (q (q (q (q (w 0x18f412340798592 0x43614e80ec813b 0xada00ec01d00f5 0x2fc076407b893e) (w 0x65610a80ec82af 0xb64169838b04b9 0x81633286e704ce 0x2e8207dc0fb01d9)) (q (w 0x3b2065c0690196 0x26e4138421583be 0x250400e424783f6 0x134c351877684bb) (w 0x1df422a849f038a 0x99e2cb877b0b3a 0x297c268811100c1 0x3b42ca80f90f0a))) (q (q (w 0x99e2cb877b04ce 0x16743be83051251 0x5940b082aa853b 0xd241a585bd04d2) (w 0x7320b0c6570dce 0x1cac3b8801d053a 0xdb43c280ed16ee 0x7320b2c77106de)) (q (w 0x99c19c429d8b3a 0x167c3b684730636 0x1b9c4af80190e56 0x73414e877d1172) (w 0xaae3c284db02ca 0x90407e80ef0019 0xc6c13389950226 0x1cac2cf859b0eda)))) (q (q (q (w 0x734155877d0032 0x44a006c165053a 0x264c3b6831b04ce 0x9d41bd80f90f0a) (w 0x1df400680ed082e 0x59400c872b053a 0x4ea006c13b039a 0x24a2077c72b0032)) (q (w 0x1e0c0778771062e 0x41c07640ef8b22 0x1e14149877a81fb 0x5960008ada820f) (w 0x1e82120c3110ffd 0xebc00e4117822e 0x51c10e815a84cf 0x8762e2801c82b7))) (q (q (w 0x2213ac5c70039 0x11e2004c46b05ae 0x5e40ac429388aa 0xa7608a87b882b3) (w 0xaae23482b309b9 0xb663b880190ef5 0x11a4155859d0f1d 0xd2c13480308557)) (q (w 0x7ac52b40318692 0xb861138a3884d3 0x49611784550249 0x1ec20fcc23703f1) (w 0x1b0a06ec0df01ba 0x77c071814d0012 0x10c07681fd017e 0x532004c71d102a))))))) (q (q (q (q (q (q (w 0x16e2021c1fd03be 0x16d45e180090dda 0x263ff801d03ea 0x16e405482090dd9) (w 0x50400440a98706 0x2f0c03b80a90036 0x16d438e88150ffe 0x2fe14c88008013)) (q (w 0x720a6ca0f0f75 0xfd400e41df91b6 0x82627280ec83eb 0x7da0acc15901d9) (w 0xa11bc26b0582 0x23a42b384b31542 0x2b4158826084d7 0x11c02282d50356))) (q (q (w 0x3441da82430366 0xbec08f80e5052e 0xc125831b0442 0x1ffc0e287028007) (w 0x7451686ed0cd2 0xbf407681d7015b 0xc6c13580030452 0x16944fd87d501a6)) (q (w 0x257c25988ed05da 0x7a40ae400391d2 0x2bc407f406b80d6 0xc6c42b81130222) (w 0x260c435812301cb 0x4462cb884d05ce 0x75c11681e707b1 0x44e088831b084a)))) (q (q (q (w 0x136c091c19901d9 0x2ac5e189e3098a 0xf9c24c81e905aa 0x47c0598413080e) (w 0x884072847d0222 0x213400e831b05fa 0xb9c4c1886b0b2e 0x28b400186e68157)) (q (w 0x394055882b05da 0x88408f819b0166 0x260c435831b05fa 0x742cb884d05ce) (w 0x2ae056884c8007 0x278a035c2ed00d5 0x1ac41583e71786 0x7cc07684db0156))) (q (q (w 0x44c00e84130006 0x21ac18d8597109a 0xe08882e71306 0x27c2035c3a70039) (w 0x22e4080884d01a6 0x3b4080884d09b6 0x260c435800301f2 0x8c412f400385ce)) (q (w 0x2ae1c083830036 0x5c423a8291008d 0x52411f817d06b2 0x1c007823104aa) (w 0x22c2007c2190b2a 0xb400e40ad8156 0x21ac2cb884d12c2 0x86417e80d30b2a))))) (q (q (q (q (w 0x2b42468782805b 0x26d4415802d0ffe 0xc3ea82fd01a6 0x1b9c4af86ed0cd2) (w 0x213426d8bc30b7a 0x3b42ca886b0b2e 0x7e2016c2190452 0x2b41a4878304ca)) (q (w 0xb40eb87ff0156 0x1b843768a950cd2 0x21345e184db0b7a 0x6c00187d50b2e) (w 0x3b42ca886b001e 0xbb2007c2190452 0x51c1df8707038a 0x1941f98039057e))) (q (q (w 0x20ac0f882bc805b 0x22c40b18783005a 0x2a5433489550692 0xb9c45c86e10dda) (w 0x3c027871d102a 0xc3ea8383002e 0x9341068276802f 0x18c447481b90386)) (q (w 0x3b426d8205051e 0x7ec11080c101c6 0x264400d823105fa 0x1f5438e8815059e) (w 0xb63ff801d0006 0x1a441583f304c5 0x6ec0a3804715de 0x57c0688121023a)))) (q (q (q (w 0xe0c00b81050d86 0x6b4076801b09b6 0xb43c1827b0436 0x742cb884d1786) (w 0x13c00187d50ffe 0xbf200bc5b5001e 0x13c00b81d7033a 0xc3ea85a3001e)) (q (w 0x21aa007c59510d6 0xb3c2ca80178302 0xc3ea801b0666 0xb6007832b0ffe) (w 0x93c01cc0af0889 0x19612a825f0296 0xd4c12780390479 0x2ae2d288568073))) (q (q (w 0x1fc36180d10242 0x7401c844506a2 0x1b0c0b98010815b 0x1e3a008c07f010a) (w 0x5bc0b886c30116 0x2b401f8011008e 0x69c032804f0faa 0x46001801d0072)) (q (w 0x131426d804301d9 0x2a9c00e403989a2 0x2dac01c8b910d7e 0xcac3ff8b910cc6) (w 0x12c01c82bf001e 0x4411c8bc305ce 0x3c17b802d0b2a 0x5e16780168023)))))) (q (q (q (q (q (w 0x4411881870036 0x1ffc19980030faa 0x1f52008c00f0656 0x1ffc1998003002e) (w 0x2ab2001c00f0656 0x1bb437486690c0a 0x1ffc19982cf0b7e 0x6c01c80110a9a)) (q (w 0xcac00e886b0006 0xe09b8595001e 0xb1c15c86630775 0x1ffc4c887d4801f) (w 0xadc11d8b388023 0x238c1e08707006e 0xfcc027806f065e 0x5e42b805f07fe))) (q (q (w 0x72016c4ab0925 0xe1c16e40378b86 0x16e42b28553157e 0x2cfc336807c8073) (w 0x69c49f403f899a 0x13e1b280ec8087 0x61202fc1fd01d9 0x19609e80010da6)) (q (w 0x7413a83a702c9 0x10e021801c80fb 0x1a94267859d09fd 0x31c34d84270db2) (w 0x1f43d18387157e 0x61436d866916ae 0x3aa03fc6ff027a 0x11c425f8029018a)))) (q (q (q (w 0x102014c8851562 0x7dc2a781ff08c2 0x1e9c537805b0052 0x179c06386070d56) (w 0x162a014c6ff00a2 0x141416685890a96 0xa42818a6c8083 0xd7c4ea83810082)) (q (w 0x1fc5df8a0b016e 0xe1c5ab8abf01d2 0x1bfc3d380190f7a 0x1b6c31a86690da2) (w 0x4f40c286d70c0a 0xa63b5807d0f46 0x1cbc014803502c9 0xa6000813d0032))) (q (q (w 0xc3a020c8bf0039 0x14618b8189012a 0x16e3368b63046d 0x6403ec5930279) (w 0x2162b9821c80ff 0x16a045c58f10d5 0x81202dcb3f162e 0x51443f85e307b6)) (q (w 0x1e9204ac4db01ce 0x2c404940ad8a16 0xe2c880028127 0xa72057c32f05b5) (w 0xe1c18340c18b36 0x31e1ce801c818b 0x72068c3970039 0xe7c00e40e3875a))))) (q (q (q (q (w 0x3a61d0801c81cb 0x3b200ec3ab0039 0x59c07640eb82d6 0x44e0b480ec8223) (w 0x3b208ec16d01d9 0x234076412189ea 0x3e607c80ec811b 0x3b2079c0f301d9)) (q (w 0xdd4076414786da 0x52e1b480ec8293 0x3b20b1c1dd01d9 0x784076416783b6) (w 0x5ae0c780ec82d3 0x3b2081c10301d9 0x20407640f781ee 0x5b60e880ec8103))) (q (q (w 0x3b20b7c1cf01d9 0xb5c076417188d6 0x5f60f180ec82e7 0x3b20c0c1d301d9) (w 0x7cc076418784a2 0x63e0cb80ec8313 0x8d2076c19101d9 0x15cc01b417982f2)) (q (w 0x18140cbc5850323 0x40c079869c8333 0x66e00087a48207 0xfec2d9419d8b22) (w 0x10042d0842c834f 0xba425741ab88fa 0x19c07b815c835b 0x15cc1c0821c80cf)))) (q (q (q (w 0x3ec086847a81ef 0x6ee04081228367 0x2040c741038206 0x42e08585aa831f) (w 0xf9c0ce87ff0ab2 0x55422a8130839f 0x394023413182ba 0x51c1ec415581d2)) (q (w 0x167c43541d18066 0x6341f38b1c83a7 0x165c3dd418d8002 0x77607c82fc83b7) (w 0x298a0f0c5970279 0xac3eb41e388aa 0xd520f3c59d0b3e 0x7600e805f0222))) (q (q (w 0x44636d86691191 0x88c02280e30369 0x1120dac06702ba 0xc6c14b82d50486) (w 0x7a60f68b22808b 0x7c61ec822d02a9 0xf3a028c0c700a1 0x23409141f382aa)) (q (w 0x5a41ea408d8242 0x10c00e825b008e 0x7ac04b4121828e 0xbe05a802e812f) (w 0x56a05ac15504e9 0x48a003c0070502 0x164c014409b8136 0x7ae086848e82b7)))))))) (q (q (q (q (q (q (q (w 0x17c02141a5834a 0x17e0b3816f008e 0x2e20b3c1e5091d 0xd5c05a40b9824e) (w 0x79410a81ea816b 0x67c15380a4824f 0xf0c06b82530b0e 0x3c331862f0d7e)) (q (w 0xb1c10385670572 0x16443ff8783014b 0x4cc000829d0006 0x47c10c869c82df) (w 0xc6c059817b05fa 0x73c3fa82ed14a6 0x6242cb813d01f2 0x2ce0b780010f4a))) (q (q (w 0x1b04176812f0255 0x103c05187f5098a 0x14920bdc215039e 0x84c0d983e315f2) (w 0x159c0df817b027a 0x42a059c7710166 0x2bcc3d5810b87ce 0x74023417b8ab2)) (q (w 0x1564085401d8086 0x10c2cf87c68087 0x2bdc0fd82fd0636 0x42e0bd80f90312) (w 0x1314360812f0b15 0x1564167840f0146 0x166c2ce83dc8147 0x101c579859f0f42)))) (q (q (q (w 0x5ee0b7810b05da 0xc6c0b881731539 0x67e07c818905fa 0x27ba00ec1890039) (w 0x7ec2cf819f025e 0x42c176817b0146 0x2cc10a82cf0ab2 0x10c3bb40a382de)) (q (w 0x1daa085c0a302de 0x114138412f8002 0x1db418d808f05fa 0x62407c859b0b3e) (w 0x28c0858215025e 0x2e40b2404582de 0x4f42cb80a38546 0xbf2022c16f008a))) (q (q (w 0x1db418d808f036a 0x1dac00680f90b3e 0x10c3bb82ed0282 0x5bc02280a5042a) (w 0x1dac0f081330166 0x2cc0228141014a 0x6743ff40458266 0x17040b3886a811f)) (q (w 0x1c5c5ad854d02b2 0x29610a8003053a 0x794059c159091d 0x854052818710d6) (w 0x29417680b2814b 0x49c2bf40a5842a 0x2ae402280a5027a 0x81c52a40a5808a))))) (q (q (q (q (w 0x1acc1a387168167 0x85424740b38166 0x12c05982ed02b2 0x9f42ae827e8167) (w 0x84c0d983e3040e 0x12c05280b3027a 0x2960228ab9008a 0x2004059c5950335)) (q (w 0x100422b82928217 0x11c41de840d098a 0xf9c2cd824d044e 0xbf418d8bce824f) (w 0x19dc302812703f6 0x1b6436b8635110a 0x20b42d586db0da2 0xb3c2d482150a92))) (q (q (w 0x2162093c18901f2 0x167c2ce87d7010e 0x115c2b9818a8267 0x49a0acc015006e) (w 0xa8a093c7bb0266 0x49c05385950396 0x114052810b042a 0x164c3dd41278002)) (q (w 0x49c09e41338b2e 0x49e02280010266 0x125c17680930135 0x61c2ca876b091e) (w 0x8540938785014e 0xb7a049c0a5008a 0x166c06185a903a6 0x24c05280451002)))) (q (q (q (w 0x2cc0c880c28137 0x1daa04dc0930136 0x26c3c285950a16 0x11602280a50126) (w 0x1644049caf30539 0x11b400c80bf0e8a 0x2960f0809b811e 0x294093c0010539)) (q (w 0x4ce2ca8126814b 0x72052c045014a 0x62403a81570206 0x8742cd81f4803b) (w 0x4c17e834301c6 0x740c0817d008e 0x2e44262843503f6 0x11b42d586d1112e))) (q (q (w 0x1e940c485590b52 0x29400087a503c2 0x760598801008a 0x11e2cf80250529) (w 0x1cba03ac46d0032 0x283c05240e38b2e 0x59e08d87468207 0x40c00088e50f75)) (q (w 0x7403a813d0b26 0x2b200ec045014a 0x7408188010b2a 0x3041194075814a) (w 0x40c280c30b3e 0x59c00c813d0b2e 0x11400e80a5071e 0x165c3b5401d80ea)))))) (q (q (q (q (q (w 0x1cac03ac00105b2 0x76022801d014b 0x1163d28a43011d 0xdc24782b504e9) (w 0x30e2cf808e8183 0x784081ca8f011d 0x20020b7c01d0336 0x5be0cd816f0b2a)) (q (w 0x49a0bdc20b14c1 0x297c049417d8546 0x3020c0c13d09b6 0x60400087bb026a) (w 0x4d600e817d08aa 0x93414f848113b1 0x18bc35f863d11d2 0x70c0dc86ed0dce))) (q (q (w 0x136c147893d055e 0xc2b382c7040e 0x4f40b7801d151e 0x5fc0e3417d826a) (w 0x18f4450828907ce 0x81c24086b30d62 0xec060417f8aba 0x60641582ed0183)) (q (w 0xc43582c702fe 0x164409e816f003a 0x21620bfc17d026a 0x6462ca818b8b3a) (w 0x8bc333860502b1 0x9d41c082bb0776 0xb3c0c88455006e 0x4d40b7817d02fe)))) (q (q (q (w 0x46c547809a826b 0x4f409a801902ce 0xa1204dc16f003a 0x18f4474801104e6) (w 0x18dc37686e70636 0x13403682d302ba 0x94c0db81b9054a 0x18bc43a83c301ae)) (q (w 0x81c00782b90cc6 0x40400188150e3a 0x2bcc2ac829d0b22 0x5bc00e8213059e) (w 0x28c04d40118136 0x26c2cb8011009b 0x1b607b85868023 0x26c00885930115))) (q (q (w 0x4604d8597009a 0x612026ca0f0125 0x1340b380010222 0x5bc04d80110b2e) (w 0x21c3be4011803a 0x10c3bb812f0b3a 0x18200ec59f0eda 0x4f42cf876d0172)) (q (w 0x441508783003a 0x1e142ca812e803b 0x440528011003a 0x3e447381748023) (w 0xa5200ec24b042a 0x1543fa801d0186 0x16ac36888970026 0x440e7819b0312))))) (q (q (q (q (w 0x4f4081813d011e 0x4e085819b0b2e 0x27a00ec5950f49 0x10c413180af03c6) (w 0xbb41f9807b07fe 0x225c0e0404380de 0x23c00985ab0da2 0x142c04740138166)) (q (w 0x15600487d4809b 0xe6a030c003024d 0x154435407b8676 0x21e0c481dc80ab) (w 0x182045c21b065e 0x24bc0d5406194b6 0xac125809b800a 0x184015859d0147))) (q (q (w 0x4f400c822480c3 0xc940a981aa814b 0x2942ce824b000a 0xa72030c061025a) (w 0xc3ea886b0012 0x1ee0d6807a8013 0x10a045c08b02c9 0x1f1c2cd8165065e)) (q (w 0x11f4015859f035e 0x632021c45514a2 0x1564021808b09b6 0x2423e802b027a) (w 0x18423e802b00f6 0xac03d800903ce 0x44009806108fa 0x5c40b980d48013)))) (q (q (q (w 0x25400d82670912 0x1bc439b87310152 0x59c2ac87450352 0x10e14e813d0032) (w 0x6a40218325034d 0x4f400c87450b22 0x22e00c849a8087 0x10c012813d0086)) (q (w 0x4f400c801100c2 0xa1a004c0090026 0x10e087829d0b22 0x92c021809b0055) (w 0x18624a80438022 0x79a04ac50b022d 0x10e008804300c2 0x2bc09287db0d85))) (q (q (w 0x115410a80f900c3 0x34c030409b804e 0x257c1df89b5036e 0x24f437686e70cd2) (w 0x9c22a809b09b6 0xcfa013c3810596 0x1ec1658027010a 0x9e22a856714a2)) (q (w 0x9c41585a3002d 0x21ac02a829d11de 0xac03d80130faa 0x24021801108fa) (w 0x12540f34027827a 0x9e0048011004e 0x10e00c814f0e89 0x43c02180250115))))))) (q (q (q (q (q (q (w 0x4f400c8009004e 0xb4413a40098026 0x130c08e8113006e 0x1704124858d0f1e) (w 0x602013c187014e 0xa742c680e70286 0x46c05180270006 0x115406040278032)) (q (w 0x10e15982aa806f 0x402ac59f07d1 0x24009813d004e 0x46c01380f50022) (w 0x24009813d0032 0x1414340278022 0x24008858d0496 0x6408d858d006e))) (q (q (w 0xde0048013027a 0x46c2cf859d0535 0xdc009813d0032 0x152030c0110012) (w 0x142c030847d0056 0x2408d8027006e 0x4c008813d0032 0x462c880e08013)) (q (w 0x1cc2009c0010f75 0x21f40c24025804a 0x242cb80278ab2 0x401340378002) (w 0xdc0ed40278b2e 0x242c980090002 0x164400187448013 0xde1f580b48007)))) (q (q (q (w 0x63202ac0d10241 0x8e2030c559098a 0x3cc17a817708ea 0x7440308123031e) (w 0x3a40aa825b0102 0x2402a81950066 0x1644435882b04ea 0x16440558037024e)) (q (w 0x1f52030c009024e 0x184093859100a2 0x692030c009032a 0x80203dc0090066) (w 0x21608680090066 0x2141a081f10131 0xcc0ca859700f6 0x2403080410012))) (q (q (w 0x1ee5ad882a80c3 0xa0c038802f0261 0xbf40e8809707a6 0x51c01980f90656) (w 0x64c1648252805f 0x159c103882b00ae 0xdc055403390d6 0x1e0c01787450066)) (q (w 0xbfc093844f0b22 0x1f52017c0610012 0x144019c0cf065a 0xbc09382e7028e) (w 0x165c093402f8012 0x2a017c02f006f 0x49a005c20b0ab2 0x2c14e40578b22))))) (q (q (q (q (w 0xbbc001400b8f06 0x27cc426406189b6 0x213400580611786 0xbc02b878310d6) (w 0x75c028400b806e 0x1e41368030805f 0x6c432b86390692 0x283c0054037840e)) (q (w 0x24020800b179e 0x18619a80ca8017 0x962038c10f0539 0x40416181790a5e) (w 0x26d4094884d126a 0x5ac2de86e712be 0x12240698bc3098a 0x3440728455024a))) (q (q (w 0x11dc1348069066a 0x554044882b01d2 0x1a6004800b00ae 0x6540e880630539) (w 0x20ac00480e908ee 0xab42b381d680f3 0x1e400084db053a 0x184109884d07ce)) (q (w 0x9a4044882b00d2 0x15c0028745066a 0x2c07484770496 0x186004815503da) (w 0x49a034c329024d 0x8ac018407983a2 0x1b8454a834904da 0x136c0b085bd12be)))) (q (q (q (w 0x75c09b856701be 0x1a40f48079024e 0x6c02b871d102a 0x55423b80610142) (w 0x241c080d101d2 0x27a018c2750016 0x15e1e983d103b2 0x7a4030c32902c9)) (q (w 0xc40638155032a 0x532034c0090016 0x11dc03081d10282 0x3a4063803100d2) (w 0x1ba2034c0090016 0x131422b85bf0332 0x53200ac489002a 0x1840f481d70002))) (q (q (w 0x55406380310016 0x3643d140798012 0x118c251844e810b 0x7a40bc8a5b002a) (w 0x344018800b00c2 0x240aa81ed018e 0x9d403480790ace 0x167c150886a8017)) (q (w 0x10400587d70016 0xec447400b8012 0x213414e808900f6 0x5542c6832b0f06) (w 0x2400583c50b26 0x16542c68340802b 0x59400ac00b002a 0xcf2018c0090656)))))) (q (q (q (q (q (w 0xd02030c4970602 0x542d480310b2a 0x2402082750016 0x12240848496802b) (w 0xc419b80428063 0xcd419b8155079a 0xea018c2750b26 0xc7419b832902ca)) (q (w 0x63c06681228087 0x20ac1a2814480d3 0x3740b2829d109a 0xfac058800700d2) (w 0xf340218489092e 0x344074815501ca 0x3c42c9803104ea 0x46c18e83370652))) (q (q (w 0x2c0048015066a 0xec2858930800f 0x1c19b84690566 0x2400a83290016) (w 0xc604a8286802b 0xf3400a80610b81 0x9d4004800b000e 0x1c1e28274800f)) (q (w 0x163400540078012 0x10e0538496802b 0x205438e80370539 0x59401bc0850f06) (w 0x5405080c70702 0xf6405e8043045a 0x3440aa81ed000e 0x872021c0090016)))) (q (q (q (w 0x1654021405780ae 0x1c005800900ae 0xdbc00a80368087 0x10c1b0814901e2) (w 0x55405083810016 0xdbc06381650012 0x9d400580090086 0x7a40aa8056802b)) (q (w 0x20ac1f5848e806f 0xc442680630076 0xdbc078829d0b1a 0xdc1b78165006e) (w 0x2c00380150082 0x2e00585930012 0xdc00583c904e9 0x1e0048007002a))) (q (q (w 0x19943738b5700b5 0x205438e88a710fe 0xa443587830faa 0x2600382790482) (w 0x243d280290539 0x6741204009800e 0xa9401e82888017 0x116406b82530c7a)) (q (w 0xa3431786ed037a 0x3c49e828f0232 0x81c2ae84d10572 0x15641ae8002801f) (w 0x2da007c2cf001e 0x4f4007886b03be 0x16445e6800b0b22 0x1a004c0070012))))) (q (q (q (q (w 0x1644435400b8016 0x1c000829d001e 0xa200ac00b027a 0xb8414b400f801e) (w 0xc6c0fd840b05aa 0xe0420e818a8063 0x19a4018808715a2 0xc6c2d586db0c6a)) (q (w 0x93411383f68063 0xc6c01882c7040e 0x19a431a800f017e 0x5401485ab0db6) (w 0x24005813d000e 0x19c0ab8452802b 0x45412e811f15da 0xc625983270b22))) (q (q (w 0x17437b82c50189 0xbac1c3801f0406 0x36c17286f90ee6 0x1dbc5cb8030803f) (w 0x19a446288e9003e 0x15642df86ed0dce 0x13442c88115020e 0x1200fc0070f0a)) (q (w 0x1cac00f80059516 0x4f400380150f0a 0x322004c0090016 0xa7200ac2c70ace) (w 0x540078af30006 0x240db813d000e 0xc0c14e400f8016 0x12443540158052)))) (q (q (q (w 0x2c00780150b22 0x2600481b7000e 0x1db40f780650f09 0x194003400f800e) (w 0x164400240158f0a 0x243c2800f002a 0x24a002c007027a 0x474498400982ca)) (q (w 0x105402f8355011a 0xfa007c0fb00d6 0x68c37d81830042 0x2d5c33682c103ee) (w 0x2b44266826f0786 0x1e8a00ac4d7038a 0x225c00a800f0072 0x1b6c36886690c3a))) (q (q (w 0x1e9c37f838f0b56 0x2ec00380930002 0x165c00580050012 0x165c0094009800a) (w 0x165c09780050012 0x1b44494005800a 0x16ac36b8605059e 0x1c03b85590392)) (q (w 0x2392004c0050016 0x3e00087bb0032 0x1d400480051002 0x16540224005800a) (w 0x2d640d04009800a 0xf0c2c382a90122 0x12ec33286c11162 0x82c2a680530362))))))))) (q (q (q (q (q (q (w 0x1c7440a82cf053a 0x1702009c46d0052 0x1634009818709ee 0x14003846d0052) (w 0x1640bd40138012 0x1c014829d0026 0x142ca846d0012 0x82c55782108027)) (q (w 0x14009807c802b 0x285c041862e8027 0x6f422c82a9007a 0xf0c095813f0512) (w 0x199436086391026 0x81c163855d0362 0x240098007053a 0x24002800702b6))) (q (q (w 0x1c00a829c803f 0xb1c003801f13aa 0x142ca80090026 0x4e09980048013) (w 0x1400ac5950051 0x4c0048771000e 0x65a002c0050b26 0xc093400988b6)) (q (w 0x7e104878e8027 0x22010ca8b0279 0x15642d586d70c0a 0xa6c01687c68013) (w 0x166c2ce859f0056 0x38a004c0210012 0x4c00480210002 0x21aa000c007000a)))) (q (q (q (w 0x79c000800304f2 0x60008747000a 0x400c80270279 0x4005800f0016) (w 0x4a004c0b30003 0x40048007002a 0x403f80010b26 0x163407040018012)) (q (w 0x2e03880008013 0x3ac376809d06b1 0xb9c02580230d5a 0x3b2007c2fd03f6) (w 0x240c0af81b700e6 0x21ac268810512c6 0x3c00d83830b22 0xbf40fd821f042e))) (q (q (w 0x4f4165855d000e 0x14125833301f2 0x3e000808f0016 0x1bc0ae85a501fd) (w 0x2bc44b1882b036e 0x6c2c8886b09a2 0xccc07c800f009e 0xb2c00380050496)) (q (w 0x4f4005808f0002 0x3c2c88744801f 0x2c047813d0032 0x2c008800b0b2e) (w 0x45a005c0050496 0xf043e3400f806a 0x840f3401187c6 0x14285800f0b2e))))) (q (q (q (q (w 0x3e003800b0002 0x4e0058311000d 0x11a00ac3310e5d 0x54165859715ae) (w 0x1c00780130a16 0xd4a005c00b0002 0x18ec0a5828504ca 0xe041c186470036)) (q (w 0x83c0058409115a 0x4165855d053a 0x92c0058009011e 0x16444c14005800a) (w 0x16005800505ce 0x14003815b0015 0x2004c00b0b2a 0x16540048005015a))) (q (q (w 0x7141c640058016 0x4003829d041e 0x400389db000a 0x2e2ca8009800a) (w 0x164443588d906b5 0x2c0048005038a 0x416580070aba 0x144ed80008013)) (q (w 0x72004c0070012 0x284c179400b809a 0x4003800b1002 0x6004808f000a) (w 0x1c2002c2e70095 0xb9c01940098b36 0xf640b481548017 0x4e0a3800f87a2)))) (q (q (q (w 0x11dc0aa816d07a5 0x51c194801305c6 0x38200ac1cd0027 0x2a00cc5910b46) (w 0x640a38051160e 0xbca005c0010012 0xb9c005804b0516 0x166c00380090032)) (q (w 0x402081648013 0x662ca800b824e 0x5600580150001 0x2bc441585a5002d) (w 0x1c005800908da 0x1644070886b026e 0x5e00581cd0032 0x1b9c4af8385026d))) (q (q (w 0x1644435874505e6 0x2c0038015002e 0x31c1f740158032 0x4009800a802f) (w 0x167c0088a5a8027 0x1192008caf113c6 0x79c26b80110b2e 0x5400c80070aba)) (q (w 0x4004800b002e 0x5c5e740118026 0x1f3c1d187cc803b 0x1f1a010c59d0b3e) (w 0x842cf87310272 0x1c008801d0946 0x4004800b002e 0x642ae80150026)))))) (q (q (q (q (w 0x46063841c8013 0x16742cf877d0eda 0x54000800b0012 0xbf454882468027) (w 0x1b9c06980c711d2 0x1df435684430eda 0x4ec006859d0b3e 0x1e142b3801301de)) (q (w 0x1c00c80150012 0x2a004c00b0002 0x2bec0044005800a 0x2af40044005800a) (w 0xbc5e74005800a 0x1654000859110d6 0x3a004c0050016 0x360ca80e904b6))) (q (q (w 0xf4c0b6825b07a1 0x7ca006c195001a 0xf92007c08104ae 0x7ec0078123098a) (w 0xcac07c808702c6 0x28f4001400f83ae 0x13440a840138ab2 0x42ac800f0026)) (q (w 0x1c00480050016 0x4e2cf8024801f 0x165c42380110f99 0x11cc0ea851e8023) (w 0x16dc373895f11d2 0x167c2ce8010802b 0x75c1958559002a 0x3c009800309ae)))) (q (q (q (w 0x2c00480070006 0x6ea001c001000a 0x3b2007c155079a 0x110c0698261048a) (w 0x1b843738a9511d2 0x7a008c5590d5a 0x213407e800f011a 0xf2c1e680810022)) (q (w 0x340eb838102aa 0x9d42c880550036 0x14004800b0002 0x2ddc09b4001800e) (w 0x4004800b0b22 0x1ab422740018006 0x16ac36888970ab2 0x4004800b0b2e))) (w 0xe 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H3 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2189 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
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
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h44 h50 h52 h56 h58 h59 h63 h64 h111 h117 h120 h122 h123 h125 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2189203 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4077,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u50 Z871 50),Z1813,Z3401⟩,⟨Z287,(R (R Z1075 u69 69) u117 117),(R (R Z2192 u41 41) u44 44),Z3670⟩,⟨Z482,(R u59 Z1359 59),Z2435,Z3904⟩,⟨(R Z675 u30 30),Z1553,(R (R Z2855 u117 117) u120 120),Z3994⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4103,(R u1 Z40 1),(R u1 Z40 1)⟩,Z907,Z1868,Z3471⟩,⟨Z334,(R u7 Z1139 7),Z2259,Z3759⟩,⟨Z523,Z1427,(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3935⟩,⟨(R u7 Z716 7),Z1589,(R u59 (R u57 Z3013 57) 59),Z4017⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4129,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z958,(R u101 Z1939 101),Z3563⟩,⟨Z387,Z1187,(R u101 Z2311 101),Z3828⟩,⟨(R (R Z572 u28 28) u44 44),Z1444,Z2683,Z3953⟩,⟨Z771,(R (R Z1631 u28 28) u64 64),(R (R Z3208 u125 125) u128 128),Z4035⟩⟩,⟨⟨⟨Z179,Z4151,Z179,Z179⟩,Z1021,(R u56 Z2031 56),Z3614⟩,⟨Z454,Z1222,Z2358,Z3873⟩,⟨Z602,Z1530,(R u56 Z2768 56),Z3975⟩,⟨Z798,(R u101 (R u65 Z1698 65) 101),Z3335,Z4054⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4087,(R u65 Z23 65),(R u65 Z23 65)⟩,Z878,Z1831,Z3427⟩,⟨Z291,(R Z1102 u30 30),(R (R Z2220 u105 105) u123 123),Z3696⟩,⟨Z490,Z1373,(R (R Z2458 u44 44) u64 64),Z3908⟩,⟨Z685,Z1558,(R (R u56 (R Z2884 u52 52) 56) u64 64),Z3999⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4109,(R u1 Z44 1),(R u1 Z44 1)⟩,Z919,(R u37 (R Z1888 u5 5) 37),Z3505⟩,⟨(R u7 Z341 7),(R u7 Z1149 7),Z2263,Z3775⟩,⟨Z535,Z1431,(R (R Z2617 u49 49) u52 52),Z3939⟩,⟨(R u7 Z725 7),Z1594,Z3052,Z4021⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4133,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z968,(R u37 (R u7 Z1962 7) 37),Z3569⟩,⟨(R (R Z410 u25 25) u41 41),(R u56 Z1195 56),Z2332,Z3853⟩,⟨Z579,(R (R (R Z1469 u25 25) u30 30) u61 61),(R (R Z2699 u114 114) u120 120),(R Z3959 u63 63)⟩,⟨Z777,Z1635,(R (R (R Z3262 u111 111) u123 123) u128 128),Z4039⟩⟩,⟨⟨⟨Z184,(R Z4161 u63 63),Z184,Z184⟩,Z1025,Z2055,Z3619⟩,⟨Z460,(R (R (R Z1309 u25 25) u28 28) u30 30),Z2366,Z3877⟩,⟨Z629,Z1536,(R u50 Z2772 50),Z3980⟩,⟨Z802,(R u50 Z1728 50),Z3353,Z4058⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4093,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u50 Z884 50),(R (R Z1844 u44 44) u52 52),Z3437⟩,⟨(R u7 (R Z317 u5 5) 7),Z1115,Z2251,Z3713⟩,⟨Z497,(R (R Z1391 u89 89) u123 123),(R Z2483 u111 111),Z3923⟩,⟨Z699,Z1580,(R u122 (R u121 Z2976 121) 122),Z4005⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4114,(R u65 Z65 65),(R u65 Z65 65)⟩,Z940,Z1905,Z3510⟩,⟨(R u71 Z364 71),(R u71 Z1167 71),Z2268,Z3782⟩,⟨Z545,Z1435,Z2639,Z3943⟩,⟨(R u71 Z742 71),Z1600,(R u122 Z3094 122),Z4025⟩⟩,⟨⟨⟨Z158,(R Z4139 u63 63),Z158,Z158⟩,(R (R Z995 u28 28) u52 52),(R u101 (R u71 Z1988 71) 101),Z3578⟩,⟨(R (R Z436 u89 89) u105 105),(R u56 Z1201 56),Z2341,Z3859⟩,⟨Z586,Z1487,(R u56 Z2755 56),Z3963⟩,⟨Z787,(R Z1654 u128 128),Z3319,Z4043⟩⟩,⟨⟨Z190,Z1038,(R (R (R Z2138 u41 41) u44 44) u58 58),Z3651⟩,⟨Z470,(R (R (R Z1313 u25 25) u30 30) u58 58),Z2370,Z3895⟩,⟨Z641,Z1540,(R (R (R Z2802 u114 114) u117 117) u120 120),Z3984⟩,⟨(R u1 Z817 1),Z1756,Z3375,(R Z4064 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4099,(R u1 Z36 1),(R u1 Z36 1)⟩,Z895,Z1853,Z3454⟩,⟨(R u71 Z327 71),Z1127,Z2255,Z3753⟩,⟨Z515,Z1422,(R Z2487 u128 128),Z3929⟩,⟨Z704,Z1584,(R u122 (R Z2998 u114 114) 122),Z4012⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4122,(R u65 Z71 65),(R u65 Z71 65)⟩,Z948,(R u101 Z1933 101),Z3530⟩,⟨(R u71 Z368 71),(R u71 Z1174 71),Z2275,Z3824⟩,⟨(R Z567 u28 28),Z1439,(R Z2645 u123 123),Z3947⟩,⟨Z761,(R (R Z1627 u28 28) u30 30),(R (R (R (R Z3180 u30 30) u58 58) u61 61) u64 64),Z4031⟩⟩,⟨⟨⟨Z162,Z4145,Z162,Z162⟩,Z1017,(R u56 Z2025 56),Z3594⟩,⟨Z446,Z1210,Z2346,Z3863⟩,⟨Z596,(R (R Z1498 u89 89) u125 125),(R u56 (R u50 Z2764 50) 56),Z3970⟩,⟨Z794,(R Z1658 u128 128),Z3327,(R Z4049 u63 63)⟩⟩,⟨⟨Z267,Z1051,(R (R Z2143 u44 44) u58 58),Z3658⟩,⟨Z478,(R u122 Z1330 122),Z2376,Z3899⟩,⟨Z652,Z1544,(R u56 Z2813 56),Z3988⟩,⟨(R (R Z859 u89 89) u113 113),Z1765,Z3385,Z4071⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4078 u63 63),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u50 Z873 50),Z1814,Z3405⟩,⟨Z288,Z1076,Z2205,Z3689⟩,⟨Z483,(R u59 Z1360 59),Z2444,Z3905⟩,⟨(R Z676 u30 30),Z1554,(R (R Z2856 u117 117) u120 120),Z3996⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4105,(R u1 Z41 1),(R u1 Z41 1)⟩,(R Z913 u114 114),Z1869,Z3475⟩,⟨(R u7 Z335 7),(R u7 Z1143 7),Z2260,Z3760⟩,⟨Z525,Z1428,(R (R u50 (R Z2566 u49 49) 50) u58 58),Z3936⟩,⟨(R u7 Z719 7),Z1590,(R u59 (R u57 Z3014 57) 59),Z4018⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4130 u63 63),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z961,(R u101 Z1940 101),Z3564⟩,⟨(R u1 Z389 1),(R u56 Z1189 56),(R (R (R Z2325 u105 105) u111 111) u125 125),Z3829⟩,⟨Z574,Z1445,Z2693,Z3955⟩,⟨Z772,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R (R Z3258 u111 111) u123 123) u125 125) u128 128),Z4036⟩⟩,⟨⟨⟨Z180,(R Z4152 u63 63),Z180,Z180⟩,Z1022,Z2033,Z3615⟩,⟨Z455,Z1225,Z2359,Z3874⟩,⟨Z605,Z1531,(R u56 Z2769 56),Z3977⟩,⟨Z799,Z1712,Z3337,Z4055⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4088,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u50 Z879 50),(R (R Z1839 u44 44) u52 52),Z3433⟩,⟨Z292,Z1109,(R (R Z2221 u111 111) u123 123),Z3708⟩,⟨Z491,Z1384,(R (R Z2460 u44 44) u64 64),Z3910⟩,⟨Z689,Z1559,(R (R u56 (R Z2885 u52 52) 56) u64 64),Z4000⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4111,(R u1 Z45 1),(R u1 Z45 1)⟩,Z922,(R u101 Z1891 101),Z3506⟩,⟨(R u71 Z361 71),(R u71 Z1161 71),Z2264,Z3776⟩,⟨Z538,Z1432,Z2626,Z3940⟩,⟨(R u71 Z733 71),Z1595,(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z4022⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4135,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z970,(R u37 (R u7 Z1971 7) 37),Z3570⟩,⟨(R u65 Z415 65),(R u56 Z1197 56),Z2335,Z3854⟩,⟨Z580,(R (R (R Z1470 u25 25) u30 30) u61 61),(R u37 Z2703 37),Z3960⟩,⟨Z778,Z1637,(R (R (R Z3263 u111 111) u123 123) u125 125),Z4040⟩⟩,⟨⟨⟨Z185,Z4165,Z185,Z185⟩,Z1028,(R Z2060 u120 120),Z3620⟩,⟨Z461,(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),Z2367,Z3878⟩,⟨Z631,Z1537,Z2773,Z3981⟩,⟨Z803,(R u50 Z1729 50),Z3359,Z4060⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4094,(R u65 Z33 65),(R u65 Z33 65)⟩,Z885,Z1845,Z3439⟩,⟨(R u71 Z319 71),Z1123,Z2252,Z3715⟩,⟨Z499,(R Z1392 u123 123),(R (R Z2484 u111 111) u128 128),Z3924⟩,⟨Z700,Z1581,(R u122 (R u121 Z2978 121) 122),Z4008⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4115,(R u65 Z66 65),(R u65 Z66 65)⟩,Z943,(R u37 Z1912 37),Z3512⟩,⟨(R u71 Z365 71),(R u71 Z1169 71),Z2269,Z3783⟩,⟨Z546,Z1436,(R (R Z2641 u113 113) u123 123),Z3944⟩,⟨(R u71 Z745 71),Z1604,(R (R Z3103 u123 123) u128 128),Z4026⟩⟩,⟨⟨⟨Z159,Z4140,Z159,Z159⟩,(R (R Z996 u28 28) u52 52),(R u101 (R u71 Z1997 71) 101),Z3579⟩,⟨Z440,(R u56 Z1202 56),Z2342,Z3860⟩,⟨Z588,(R (R Z1495 u89 89) u125 125),(R u50 Z2758 50),Z3965⟩,⟨Z788,(R Z1655 u128 128),Z3321,Z4045⟩⟩,⟨⟨Z247,Z1041,(R (R (R Z2140 u41 41) u44 44) u58 58),Z3653⟩,⟨Z472,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2371,Z3896⟩,⟨Z644,Z1541,Z2806,Z3985⟩,⟨(R u65 Z840 65),(R Z1759 u114 114),Z3380,Z4066⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4100,(R u1 Z37 1),(R u1 Z37 1)⟩,Z901,Z1854,Z3456⟩,⟨(R u71 Z328 71),Z1128,Z2256,Z3754⟩,⟨Z519,Z1423,(R u50 Z2560 50),Z3930⟩,⟨(R u7 Z707 7),Z1585,(R u59 (R u57 Z3001 57) 59),Z4014⟩⟩,⟨⟨⟨Z87,Z4126,Z87,Z87⟩,Z950,(R u101 Z1934 101),Z3531⟩,⟨(R u71 Z369 71),(R u71 Z1175 71),Z2276,Z3825⟩,⟨(R (R Z569 u28 28) u44 44),Z1440,(R (R Z2646 u113 113) u123 123),Z3948⟩,⟨Z764,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R (R Z3181 u30 30) u58 58) u61 61) u64 64),Z4032⟩⟩,⟨⟨⟨Z163,(R Z4146 u63 63),Z163,Z163⟩,Z1018,(R u56 Z2028 56),Z3596⟩,⟨Z450,Z1213,Z2348,Z3864⟩,⟨Z597,Z1527,(R u56 (R u50 Z2765 50) 56),Z3971⟩,⟨Z795,(R u37 (R u1 Z1666 1) 37),Z3328,Z4050⟩⟩,⟨⟨(R Z269 u5 5),Z1054,(R Z2165 u105 105),Z3661⟩,⟨Z479,(R u122 Z1332 122),Z2383,Z3900⟩,⟨Z653,Z1545,(R Z2832 u63 63),Z3990⟩,⟨Z864,Z1787,Z3386,Z4072⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4079,(R u65 Z21 65),(R u65 Z21 65)⟩,Z875,Z1817,Z3408⟩,⟨Z289,(R Z1098 u30 30),(R (R (R Z2217 u105 105) u111 111) u123 123),Z3690⟩,⟨Z484,(R u59 Z1361 59),Z2450,Z3906⟩,⟨(R Z678 u30 30),Z1555,(R (R u56 (R Z2880 u52 52) 56) u64 64),Z3997⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4106,(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z915 u114 114),Z1870,Z3495⟩,⟨(R u7 Z339 7),(R u7 Z1146 7),Z2261,Z3762⟩,⟨Z526,Z1429,(R (R (R u50 Z2567 50) u52 52) u58 58),(R Z3937 u63 63)⟩,⟨(R u7 Z722 7),Z1591,(R u59 (R u57 Z3015 57) 59),Z4019⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4131 u63 63),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z964,(R u101 Z1941 101),Z3566⟩,⟨(R u1 Z392 1),(R u56 Z1191 56),Z2329,Z3830⟩,⟨Z576,Z1446,(R (R Z2694 u114 114) u120 120),Z3957⟩,⟨Z774,Z1633,(R (R (R Z3259 u123 123) u125 125) u128 128),Z4037⟩⟩,⟨⟨⟨Z181,Z4159,Z181,Z181⟩,Z1023,Z2048,Z3616⟩,⟨Z456,(R Z1233 u120 120),Z2362,Z3875⟩,⟨Z609,Z1532,(R u50 Z2770 50),Z3978⟩,⟨Z800,(R u50 Z1724 50),Z3339,Z4056⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4089,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u50 Z880 50),(R (R Z1842 u44 44) u52 52),Z3434⟩,⟨Z293,Z1112,(R (R (R Z2222 u105 105) u111 111) u123 123),Z3710⟩,⟨Z493,(R (R Z1389 u89 89) u123 123),(R (R Z2461 u44 44) u64 64),Z3921⟩,⟨Z696,(R Z1577 u63 63),(R u122 (R u121 Z2973 121) 122),Z4002⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4112,(R u65 Z63 65),(R u65 Z63 65)⟩,Z926,(R u101 Z1898 101),Z3508⟩,⟨(R u71 Z362 71),(R u71 Z1163 71),Z2266,Z3778⟩,⟨Z540,Z1433,Z2627,Z3941⟩,⟨(R u71 Z736 71),Z1597,(R u122 Z3092 122),Z4023⟩⟩,⟨⟨⟨Z141,Z4137,Z141,Z141⟩,(R (R Z992 u28 28) u52 52),(R u37 (R u7 Z1973 7) 37),Z3572⟩,⟨(R u65 Z418 65),Z1199,Z2339,Z3857⟩,⟨Z581,(R (R (R Z1472 u25 25) u30 30) u61 61),Z2753,Z3961⟩,⟨Z780,Z1638,Z3317,Z4041⟩⟩,⟨⟨⟨Z186,(R Z4166 u63 63),Z186,Z186⟩,Z1032,Z2117,Z3644⟩,⟨Z467,(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),Z2368,Z3879⟩,⟨Z635,Z1538,Z2799,Z3982⟩,⟨Z804,(R u50 Z1732 50),Z3372,Z4062⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4097,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z891,Z1850,Z3451⟩,⟨(R u71 Z320 71),Z1124,Z2253,Z3716⟩,⟨Z500,(R (R Z1393 u89 89) u123 123),(R (R Z2485 u111 111) u128 128),Z3925⟩,⟨Z701,Z1582,(R u122 (R u121 Z2979 121) 122),Z4009⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4116,(R u65 Z69 65),(R u65 Z69 65)⟩,Z945,(R u37 Z1913 37),Z3515⟩,⟨(R u71 Z366 71),(R u71 Z1171 71),Z2270,Z3784⟩,⟨Z551,Z1437,(R (R Z2642 u113 113) u123 123),Z3945⟩,⟨(R u71 Z748 71),Z1606,Z3158,Z4027⟩⟩,⟨⟨⟨Z160,Z4142,Z160,Z160⟩,Z999,(R u101 (R u71 Z2000 71) 101),Z3589⟩,⟨Z443,Z1203,Z2343,Z3861⟩,⟨Z593,(R (R Z1496 u89 89) u125 125),(R u50 Z2760 50),Z3966⟩,⟨Z790,(R Z1656 u128 128),Z3322,Z4047⟩⟩,⟨⟨Z261,(R Z1049 u5 5),(R (R (R Z2141 u41 41) u44 44) u58 58),Z3654⟩,⟨Z473,Z1328,Z2373,Z3897⟩,⟨(R Z647 u69 69),Z1542,(R u56 Z2807 56),Z3986⟩,⟨(R u65 Z843 65),(R Z1762 u114 114),Z3382,Z4067⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4101 u63 63),(R u1 Z38 1),(R u1 Z38 1)⟩,Z902,Z1866,Z3458⟩,⟨(R u71 Z330 71),(R u7 Z1132 7),Z2257,Z3756⟩,⟨Z520,Z1425,(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3933⟩,⟨(R u7 Z710 7),Z1586,(R u59 (R u57 Z3002 57) 59),Z4015⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4127,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z952,(R u101 Z1935 101),Z3534⟩,⟨(R u71 Z370 71),Z1177,(R u37 Z2285 37),Z3826⟩,⟨(R (R Z570 u28 28) u44 44),Z1441,Z2681,Z3951⟩,⟨Z768,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z3183 u30 30) u58 58) u61 61),(R Z4033 u63 63)⟩⟩,⟨⟨⟨Z164,Z4148,Z164,Z164⟩,Z1019,Z2029,Z3610⟩,⟨Z452,Z1219,Z2349,Z3866⟩,⟨Z598,Z1528,(R u56 (R u50 Z2766 50) 56),Z3972⟩,⟨Z796,(R u37 (R u1 Z1672 1) 37),Z3331,Z4051⟩⟩,⟨⟨(R Z270 u5 5),(R (R Z1072 u69 69) u117 117),Z2170,Z3663⟩,⟨Z480,(R Z1335 u89 89),Z2389,Z3902⟩,⟨Z659,Z1546,Z2850,Z3991⟩,⟨Z866,Z1791,Z3388,Z4074⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4085,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u50 Z877 50),Z1818,Z3417⟩,⟨Z290,(R Z1100 u30 30),(R (R (R Z2219 u105 105) u111 111) u123 123),Z3691⟩,⟨Z485,(R (R Z1362 u25 25) u28 28),(R (R Z2456 u44 44) u64 64),Z3907⟩,⟨Z680,Z1556,(R (R u56 (R Z2881 u52 52) 56) u64 64),(R Z3998 u63 63)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4107,(R u1 Z43 1),(R u1 Z43 1)⟩,Z917,(R u37 Z1875 37),Z3501⟩,⟨(R u7 Z340 7),(R u7 Z1148 7),Z2262,Z3763⟩,⟨Z529,Z1430,Z2594,(R Z3938 u63 63)⟩,⟨(R u7 Z723 7),Z1592,(R (R u59 Z3024 59) u63 63),Z4020⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4132,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z966,Z1957,Z3568⟩,⟨(R u1 Z398 1),Z1193,Z2330,Z3832⟩,⟨Z577,Z1447,(R (R Z2696 u114 114) u120 120),Z3958⟩,⟨Z775,Z1634,(R (R (R (R Z3260 u111 111) u123 123) u125 125) u128 128),Z4038⟩⟩,⟨⟨⟨Z182,Z4160,Z182,Z182⟩,Z1024,Z2052,Z3617⟩,⟨Z459,Z1288,Z2365,Z3876⟩,⟨Z628,Z1534,(R u50 Z2771 50),(R Z3979 u63 63)⟩,⟨Z801,(R u50 Z1726 50),Z3351,Z4057⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4090,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u50 Z882 50),(R (R Z1843 u44 44) u52 52),Z3436⟩,⟨(R u7 Z304 7),Z1114,Z2250,Z3712⟩,⟨Z496,(R (R Z1390 u89 89) u123 123),(R (R Z2482 u111 111) u128 128),Z3922⟩,⟨Z697,(R Z1579 u63 63),(R u122 (R u121 Z2975 121) 122),Z4004⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4113 u63 63),(R u65 Z64 65),(R u65 Z64 65)⟩,Z938,(R (R u101 (R Z1904 u69 69) 101) u117 117),Z3509⟩,⟨(R u71 Z363 71),(R u71 Z1165 71),Z2267,Z3780⟩,⟨Z541,Z1434,Z2630,Z3942⟩,⟨(R u71 Z739 71),Z1598,(R u122 Z3093 122),Z4024⟩⟩,⟨⟨⟨Z156,Z4138,Z156,Z156⟩,(R (R Z994 u28 28) u52 52),(R u37 (R u7 Z1974 7) 37),Z3574⟩,⟨(R u65 Z424 65),(R u56 Z1200 56),Z2340,Z3858⟩,⟨Z583,(R (R Z1473 u25 25) u61 61),(R u56 (R u50 Z2754 50) 56),Z3962⟩,⟨Z785,Z1653,Z3318,Z4042⟩⟩,⟨⟨⟨Z187,(R Z4167 u63 63),Z187,Z187⟩,Z1034,Z2135,Z3645⟩,⟨Z469,(R (R (R Z1312 u25 25) u28 28) u58 58),Z2369,Z3881⟩,⟨Z637,Z1539,(R (R (R Z2800 u114 114) u117 117) u120 120),Z3983⟩,⟨Z811,Z1749,Z3373,Z4063⟩⟩⟩,⟨⟨⟨⟨Z35,Z4098,Z35,Z35⟩,Z892,Z1852,Z3452⟩,⟨(R u71 Z321 71),Z1126,Z2254,Z3735⟩,⟨Z503,Z1421,(R (R Z2486 u111 111) u128 128),Z3926⟩,⟨Z702,Z1583,(R u122 (R u121 Z2982 121) 122),Z4010⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4118,(R u65 Z70 65),(R u65 Z70 65)⟩,Z947,(R u101 Z1932 101),Z3524⟩,⟨(R u71 Z367 71),(R u71 Z1172 71),Z2273,Z3823⟩,⟨Z557,Z1438,(R (R Z2644 u113 113) u123 123),Z3946⟩,⟨Z758,Z1614,(R (R (R Z3179 u58 58) u61 61) u64 64),Z4029⟩⟩,⟨⟨⟨Z161,Z4144,Z161,Z161⟩,Z1002,Z2011,Z3593⟩,⟨Z444,Z1209,Z2345,Z3862⟩,⟨Z595,(R Z1497 u125 125),Z2762,Z3967⟩,⟨Z791,(R Z1657 u128 128),Z3325,Z4048⟩⟩,⟨⟨Z264,Z1050,(R (R Z2142 u41 41) u58 58),Z3656⟩,⟨Z477,(R u122 Z1329 122),Z2375,Z3898⟩,⟨(R Z651 u69 69),Z1543,(R u56 Z2810 56),Z3987⟩,⟨(R u65 Z849 65),(R Z1763 u114 114),Z3384,Z4070⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4102 u63 63),(R u1 Z39 1),(R u1 Z39 1)⟩,Z904,Z1867,Z3469⟩,⟨(R u71 (R Z333 u69 69) 71),(R u7 Z1137 7),Z2258,Z3757⟩,⟨Z522,Z1426,(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3934⟩,⟨(R u7 Z713 7),Z1588,(R u59 (R u57 Z3003 57) 59),(R Z4016 u63 63)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4128,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z956,(R u101 Z1937 101),Z3546⟩,⟨Z386,Z1182,(R (R Z2299 u41 41) u61 61),Z3827⟩,⟨(R (R Z571 u28 28) u44 44),Z1443,Z2682,Z3952⟩,⟨Z770,(R (R Z1630 u30 30) u64 64),(R (R (R Z3184 u30 30) u58 58) u64 64),Z4034⟩⟩,⟨⟨⟨Z178,Z4150,Z178,Z178⟩,Z1020,(R u56 Z2030 56),Z3613⟩,⟨Z453,Z1220,Z2356,Z3868⟩,⟨Z599,Z1529,(R u56 Z2767 56),Z3973⟩,⟨Z797,(R u101 (R u65 Z1692 65) 101),Z3333,Z4053⟩⟩,⟨⟨Z285,(R (R Z1073 u69 69) u117 117),(R u59 Z2189 59),Z3665⟩,⟨Z481,Z1341,(R Z2408 u63 63),Z3903⟩,⟨Z670,Z1551,(R (R Z2853 u117 117) u120 120),Z3992⟩,⟨(R u50 Z868 50),Z1799,Z3390,Z4076⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
