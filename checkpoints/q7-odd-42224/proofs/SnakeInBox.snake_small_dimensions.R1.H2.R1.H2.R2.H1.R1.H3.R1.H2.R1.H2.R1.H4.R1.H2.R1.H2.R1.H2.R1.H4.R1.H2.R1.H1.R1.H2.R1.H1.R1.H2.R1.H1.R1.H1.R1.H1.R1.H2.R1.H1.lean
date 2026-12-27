import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2287635 : Store4 := (node (node (node (node (node (lf 155653) (lf 4362592311) (lf 16980599019) (lf 155653)) (node (lf 10256777044239291965458) (lf 13758931085) (lf 3227927) (lf 10256777044239291965458)) (node (lf 12953329817) (lf 53332555817045) (lf 12953329817) (lf 12953329817)) (node (lf 16040583343) (lf 573478) (lf 16040583343) (lf 16040583343))) (node (node (lf 1677860873) (lf 106115691372703) (lf 1153060609204256988) (lf 1677860873)) (node (lf 119307817394327) (lf 14295916691) (lf 3244363) (lf 119307817394327)) (node (lf 1351717) (lf 139103322218701) (lf 1351717) (lf 1351717)) (node (lf 12953460881) (lf 13429788191944845393964) (lf 12953460881) (lf 12953460881))) (node (node (lf 2214731789) (lf 292766964886405152) (lf 9408965512754617893054) (lf 2214731789)) (node (lf 120957017735308) (lf 1761367) (lf 3211631) (lf 120957017735308)) (node (lf 1515685) (lf 123710025195735) (lf 1515685) (lf 1515685)) (node (lf 279253966913945622) (lf 15906513073) (lf 279253966913945622) (lf 279253966913945622))) (node (node (lf 3422740499) (lf 13691822212) (lf 3293443) (lf 3422740499)) (node (lf 14966579351) (lf 119311374647448) (lf 1572928) (lf 14966579351)) (node (lf 33538124849165) (lf 123710025212121) (lf 33538124849165) (lf 33538124849165)) (node (lf 12416639129) (lf 1728691) (lf 12416639129) (lf 12416639129)))) (node (node (node (lf 1204357) (lf 35738356211759) (lf 2072701) (lf 1204357)) (node (lf 118209782161559) (lf 15101206673) (lf 3326235) (lf 118209782161559)) (node (lf 15101075617) (lf 68725987057749) (lf 15101075617) (lf 15101075617)) (node (lf 1369129474381430828) (lf 8255299691) (lf 1369129474381430828) (lf 1369129474381430828))) (node (node (lf 1207006482650996740) (lf 140200551833775) (lf 69826438225983) (lf 1207006482650996740)) (node (lf 972878684850667656) (lf 51132995624981) (lf 3195219) (lf 972878684850667656)) (node (lf 11611185285) (lf 16980353229) (lf 11611185285) (lf 11611185285)) (node (lf 1466419) (lf 16980484301) (lf 1466419) (lf 1466419))) (node (node (lf 5435957257) (lf 1153027620231119024) (lf 17249067233) (lf 5435957257)) (node (lf 2214846487) (lf 51682885550102) (lf 3342703) (lf 2214846487)) (node (lf 3020251171) (lf 140202833862815) (lf 3020251171) (lf 3020251171)) (node (lf 105015642742935) (lf 679987) (lf 105015642742935) (lf 105015642742935))) (node (node (lf 46730922074131) (lf 5369282628) (lf 3178765) (lf 46730922074131)) (node (lf 53330676293663) (lf 6376104027) (lf 2064508) (lf 53330676293663)) (node (lf 792728653582860428) (lf 123709622460577) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8254906429) (lf 17114783927) (lf 8254906429) (lf 8254906429)))) (node (node (node (lf 2483200005) (lf 69823350956063) (lf 68727664771132) (lf 2483200005)) (node (lf 819742003801809042) (lf 6107603027) (lf 3227943) (lf 819742003801809042)) (node (lf 123708011454609) (lf 12839492374438441861196) (lf 123708011454609) (lf 123708011454609)) (node (lf 11879702701) (lf 1941613) (lf 11879702701) (lf 11879702701))) (node (node (lf 13758734477) (lf 1581121) (lf 69826371108926) (lf 13758734477)) (node (lf 6107127827) (lf 46734747664404) (lf 3195229) (lf 6107127827)) (node (lf 1324087980348203042) (lf 53332690034719) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 417827) (lf 1957999) (lf 417827) (lf 417827))) (node (node (lf 2951695242168969035784) (lf 1153027619828400288) (lf 17249050817) (lf 2951695242168969035784)) (node (lf 6375596055) (lf 1108004270019068054) (lf 1245208) (lf 6375596055)) (node (lf 128654538793122) (lf 1144037465621479582) (lf 128654538793122) (lf 128654538793122)) (node (lf 9076626847213796245654) (lf 2007267) (lf 9076626847213796245654) (lf 9076626847213796245654))) (node (node (lf 1237015) (lf 181426532859980) (lf 3244303) (lf 1237015)) (node (lf 53330676293649) (lf 6376087635) (lf 116561118134336) (lf 53330676293649)) (node (lf 3288719399) (lf 9445746397715736690848) (lf 3288719399) (lf 3288719399)) (node (lf 549473243426537498) (lf 8389615707) (lf 549473243426537498) (lf 549473243426537498)))) (node (node (node (lf 13221601413) (lf 8523341855) (lf 1153060609606975724) (lf 13221601413)) (node (lf 252219172996694036) (lf 6107586579) (lf 3326257) (lf 252219172996694036)) (node (lf 3422855203) (lf 139103053766869) (lf 3422855203) (lf 3422855203)) (node (lf 12953460909) (lf 8389501005) (lf 12953460909) (lf 12953460909))) (node (node (lf 1433745) (lf 292768064666533936) (lf 9445881521099734106302) (lf 1433745)) (node (lf 14698111123) (lf 1098999269854716114) (lf 3277151) (lf 14698111123)) (node (lf 1450151) (lf 69825364451415) (lf 1450151) (lf 1450151)) (node (lf 1499191) (lf 17114718443) (lf 1499191) (lf 1499191))) (node (node (lf 7674638256168252833928) (lf 5704818693) (lf 3227907) (lf 7674638256168252833928)) (node (lf 10671579287) (lf 119311441764505) (lf 138548666662936) (lf 10671579287)) (node (lf 59926403964965) (lf 53332622934096) (lf 59926403964965) (lf 59926403964965)) (node (lf 4362543159) (lf 2023635) (lf 4362543159) (lf 4362543159))) (node (node (lf 47830836387863) (lf 7315529805) (lf 3195157) (lf 47830836387863)) (node (lf 106113677910169) (lf 14832853203) (lf 139652204838996) (lf 106113677910169)) (node (lf 7449600047) (lf 557092) (lf 7449600047) (lf 7449600047)) (node (lf 8389140541) (lf 1040507) (lf 8389140541) (lf 8389140541))))) (node (node (node (node (lf 286725) (lf 4362592303) (lf 16980599003) (lf 286725)) (node (lf 100615582834835) (lf 6510223437) (lf 3277079) (lf 100615582834835)) (node (lf 15100813465) (lf 68725987057755) (lf 15100813465) (lf 15100813465)) (node (lf 1450033) (lf 1925227) (lf 1450033) (lf 1450033))) (node (node (lf 1188963496839159812) (lf 140200686117047) (lf 2089087) (lf 1188963496839159812)) (node (lf 119307280507017) (lf 14698602707) (lf 3260747) (lf 119307280507017)) (node (lf 3020202019) (lf 15101305037) (lf 3020202019) (lf 3020202019)) (node (lf 1581233) (lf 16980484331) (lf 1581233) (lf 1581233))) (node (node (lf 5435957261) (lf 106115691389089) (lf 17249067261) (lf 5435957261)) (node (lf 14765260954) (lf 51682885648454) (lf 3244399) (lf 14765260954)) (node (lf 1351817) (lf 140202833862875) (lf 1351817) (lf 1351817)) (node (lf 252231819058266134) (lf 1153052362329948336) (lf 252231819058266134) (lf 252231819058266134))) (node (node (lf 5570224147) (lf 712775) (lf 3326211) (lf 5570224147)) (node (lf 14966841503) (lf 123159866687640) (lf 1736788) (lf 14966841503)) (node (lf 59927477723173) (lf 123710025212113) (lf 59927477723173) (lf 59927477723173)) (node (lf 12953526425) (lf 16980549845) (lf 12953526425) (lf 12953526425)))) (node (node (node (lf 1335429) (lf 35738356211743) (lf 68726792364093) (lf 1335429)) (node (lf 100615985488019) (lf 123159329734800) (lf 3309861) (lf 100615985488019)) (node (lf 106113677861009) (lf 68725987057741) (lf 106113677861009) (lf 106113677861009)) (node (lf 1369121227842879504) (lf 7449960491) (lf 1369121227842879504) (lf 1369121227842879504))) (node (node (lf 1207006484530044932) (lf 140200551833759) (lf 69827176546398) (lf 1207006484530044932)) (node (lf 7969822190145161576584) (lf 46734814781461) (lf 3227987) (lf 7969822190145161576584)) (node (lf 1368103) (lf 1826911) (lf 1368103) (lf 1368103)) (node (lf 450611) (lf 16980484269) (lf 450611) (lf 450611))) (node (node (lf 3288604689) (lf 1153027620231119008) (lf 17249067201) (lf 3288604689)) (node (lf 4228128799) (lf 1108007568621101266) (lf 3252619) (lf 4228128799)) (node (lf 7181017131) (lf 140202699612375) (lf 7181017131) (lf 7181017131)) (node (lf 7010591510958326464662) (lf 8187953202) (lf 7010591510958326464662) (lf 7010591510958326464662))) (node (node (lf 46730922074117) (lf 4698177544) (lf 3195149) (lf 46730922074117)) (node (lf 35736342700049) (lf 6241869907) (lf 2080894) (lf 35736342700049)) (node (lf 1062946280693907620) (lf 9445746397716005191888) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 279256165601591322) (lf 16577650871) (lf 279256165601591322) (lf 279256165601591322)))) (node (node (node (lf 4630683653) (lf 4228309023) (lf 563017030879117372) (lf 4630683653)) (node (lf 1253401) (lf 5704933395) (lf 3309863) (lf 1253401)) (node (lf 8265006124671624741008) (lf 12839492372788973043788) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 12953460911) (lf 8389501035) (lf 12953460911) (lf 12953460911))) (node (node (lf 253969) (lf 35738356162593) (lf 140204310388927) (lf 253969)) (node (lf 1270064574955216914) (lf 50583239688212) (lf 3244381) (lf 1270064574955216914)) (node (lf 12282290339) (lf 69825498701911) (lf 12282290339) (lf 12282290339)) (node (lf 417811) (lf 8523735147) (lf 417811) (lf 417811))) (node (node (lf 10805715081) (lf 1613893) (lf 17248821441) (lf 10805715081)) (node (lf 6375858207) (lf 1108007568621101206) (lf 100065759117336) (lf 6375858207)) (node (lf 1417261) (lf 1144036915530088606) (lf 1417261) (lf 1417261)) (node (lf 9076653869361651826838) (lf 2007251) (lf 9076653869361651826838) (lf 9076653869361651826838))) (node (node (lf 30238247673875) (lf 1794253) (lf 3260687) (lf 30238247673875)) (node (lf 10805829785) (lf 8255168603) (lf 117660629778496) (lf 10805829785)) (node (lf 7449485359) (lf 9445746396616225063072) (lf 7449485359) (lf 7449485359)) (node (lf 549472143243821082) (lf 1024123) (lf 549472143243821082) (lf 549472143243821082)))) (node (node (node (lf 13221798021) (lf 69823216672815) (lf 1153060609606975708) (lf 13221798021)) (node (lf 252219172996694024) (lf 12470404365078758055954) (lf 3350935) (lf 252219172996694024)) (node (lf 3422871587) (lf 16980353243) (lf 3422871587) (lf 3422871587)) (node (lf 106114751766673) (lf 8389500973) (lf 106114751766673) (lf 106114751766673))) (node (node (lf 1433759) (lf 292768064666533920) (lf 9445881521099733975230) (lf 1433759)) (node (lf 119857371898002) (lf 1098997070630109380) (lf 3318163) (lf 119857371898002)) (node (lf 1515687) (lf 69825364418591) (lf 1515687) (lf 1515687)) (node (lf 34638307680295) (lf 17114718383) (lf 34638307680295) (lf 34638307680295))) (node (node (lf 1543675923) (lf 565253) (lf 3252619) (lf 1543675923)) (node (lf 12819095707) (lf 123709622509721) (lf 139648178307096) (lf 12819095707)) (node (lf 33538393350181) (lf 53332622934048) (lf 33538393350181) (lf 33538393350181)) (node (lf 3825655833) (lf 2023603) (lf 3825655833) (lf 3825655833))) (node (node (lf 47832447000599) (lf 6241755205) (lf 3227925) (lf 47832447000599)) (node (lf 123705863954585) (lf 14967070875) (lf 138553498501216) (lf 123705863954585)) (node (lf 12819243183) (lf 7449665575) (lf 12819243183) (lf 12819243183)) (node (lf 8389107757) (lf 1007723) (lf 8389107757) (lf 8389107757))))) (node (node (node (node (lf 286739) (lf 4362592287) (lf 17114816747) (lf 286739)) (node (lf 100615985504407) (lf 6510223377) (lf 3326231) (lf 100615985504407)) (node (lf 12953329809) (lf 68725718605909) (lf 12953329809) (lf 12953329809)) (node (lf 35737416622125) (lf 7449976939) (lf 35737416622125) (lf 35737416622125))) (node (node (lf 10268778629) (lf 140200686117039) (lf 69827243663455) (lf 10268778629)) (node (lf 828750302635278472) (lf 14430134419) (lf 3293515) (lf 828750302635278472)) (node (lf 3020201989) (lf 16980386013) (lf 3020201989) (lf 3020201989)) (node (lf 1450129) (lf 15906726061) (lf 1450129) (lf 1450129))) (node (node (lf 2214731785) (lf 141300197744817) (lf 141304359002337) (lf 2214731785)) (node (lf 14765260940) (lf 51682885648406) (lf 3285391) (lf 14765260940)) (node (lf 828759099600830600) (lf 123710025195679) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 279253966913847318) (lf 1007699) (lf 279253966913847318) (lf 279253966913847318))) (node (node (lf 10403111059) (lf 5436399685) (lf 3350935) (lf 10403111059)) (node (lf 1318945) (lf 123159866671256) (lf 1753174) (lf 1318945)) (node (lf 3984766962290204688420) (lf 123709890961617) (lf 3984766962290204688420) (lf 3984766962290204688420)) (node (lf 4228358195) (lf 16913440980) (lf 4228358195) (lf 4228358195)))) (node (node (node (lf 10872832132) (lf 69823350956087) (lf 68727664902236) (lf 10872832132)) (node (lf 118209782145171) (lf 1728595) (lf 3326245) (lf 118209782145171)) (node (lf 123705863905425) (lf 68725718556749) (lf 123705863905425) (lf 123705863905425)) (node (lf 11879702701) (lf 549499634927362090) (lf 11879702701) (lf 11879702701))) (node (node (lf 11611021453) (lf 864796144030826654) (lf 69827176546366) (lf 11611021453)) (node (lf 972878685320454280) (lf 50583239802948) (lf 3277139) (lf 972878685320454280)) (node (lf 3691307043) (lf 53332690034775) (lf 3691307043) (lf 3691307043)) (node (lf 3691405347) (lf 15906480301) (lf 3691405347) (lf 3691405347))) (node (node (lf 5436088337) (lf 1153027620231053472) (lf 141304358772929) (lf 5436088337)) (node (lf 6375612447) (lf 999917878962176150) (lf 3187075) (lf 6375612447)) (node (lf 129204361732267) (lf 140202699579551) (lf 129204361732267) (lf 129204361732267)) (node (lf 9076653869361651925158) (lf 2023669) (lf 9076653869361651925158) (lf 9076653869361651925158))) (node (node (lf 1243006692703223812) (lf 5369266184) (lf 3162383) (lf 1243006692703223812)) (node (lf 53328528744465) (lf 8255152219) (lf 117659958689846) (lf 53328528744465)) (node (lf 1062946280693907596) (lf 9445746397716005191840) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 549473243426603050) (lf 8523849851) (lf 549473243426603050) (lf 549473243426603050)))) (node (node (node (lf 4630814725) (lf 8523341879) (lf 68726725247036) (lf 4630814725)) (node (lf 18143619768341) (lf 6107619411) (lf 3326247) (lf 18143619768341)) (node (lf 1335331) (lf 139103322218715) (lf 1335331) (lf 1335331)) (node (lf 1450159) (lf 7315742765) (lf 1450159) (lf 1450159))) (node (node (lf 385055) (lf 35737953509409) (lf 140203773386943) (lf 385055)) (node (lf 10671579283) (lf 9003002018649834406084) (lf 3277149) (lf 10671579283)) (node (lf 12282355879) (lf 53332690001951) (lf 12282355879) (lf 12282355879)) (node (lf 12282388643) (lf 8523735087) (lf 12282388643) (lf 12282388643))) (node (node (lf 11879587985) (lf 630853) (lf 3187075) (lf 11879587985)) (node (lf 12819112095) (lf 1108007568553951382) (lf 116558433779736) (lf 12819112095)) (node (lf 26941055131685) (lf 1843297) (lf 26941055131685) (lf 26941055131685)) (node (lf 9076653868811560468630) (lf 2007219) (lf 9076653868811560468630) (lf 9076653868811560468630))) (node (node (lf 47830433718291) (lf 15705260236) (lf 3293455) (lf 47830433718291)) (node (lf 12953329823) (lf 6376087579) (lf 138551351017536) (lf 12953329823)) (node (lf 4228243495) (lf 884804) (lf 4228243495) (lf 4228243495)) (node (lf 549473242755448858) (lf 8523833451) (lf 549473242755448858) (lf 549473242755448858)))) (node (node (node (lf 13745036271621) (lf 69823216672799) (lf 1153060609606910172) (lf 13745036271621)) (node (lf 252219172996677640) (lf 14430150867) (lf 3162443) (lf 252219172996677640)) (node (lf 11476967587) (lf 139103322218709) (lf 11476967587) (lf 11476967587)) (node (lf 12953460909) (lf 7315497005) (lf 12953460909) (lf 12953460909))) (node (node (lf 11678236816) (lf 292768064666468384) (lf 9445881521099197104318) (lf 11678236816)) (node (lf 14832328845) (lf 1098999269653364932) (lf 3342687) (lf 14832328845)) (node (lf 1368201) (lf 12913153249393756520478) (lf 1368201) (lf 1368201)) (node (lf 34638307581975) (lf 1958125) (lf 34638307581975) (lf 34638307581975))) (node (node (lf 5570207763) (lf 5704884293) (lf 3260675) (lf 5570207763)) (node (lf 14966579355) (lf 123709622493337) (lf 1409068) (lf 14966579355)) (node (lf 59926672416805) (lf 53332622835744) (lf 59926672416805) (lf 59926672416805)) (node (lf 4362543129) (lf 2056403) (lf 4362543129) (lf 4362543129))) (node (node (lf 47832447049751) (lf 7315628109) (lf 3277077) (lf 47832447049751)) (node (lf 123708011454623) (lf 9224371956933029675162) (lf 123708011454623) (lf 123708011454623)) (node (lf 12819226795) (lf 901190) (lf 12819226795) (lf 12819226795)) (node (lf 68723839311917) (lf 1007707) (lf 68723839311917) (lf 68723839311917))))) (node (node (node (node (lf 141839281831940) (lf 8523358271) (lf 17114816731) (lf 141839281831940)) (node (lf 118208171548823) (lf 15101206733) (lf 3195163) (lf 118208171548823)) (node (lf 15100813457) (lf 53332555767885) (lf 15100813457) (lf 15100813457)) (node (lf 35737416605713) (lf 7315742763) (lf 35737416605713) (lf 35737416605713))) (node (node (lf 10268844169) (lf 140200686117023) (lf 69827243663423) (lf 10268844169)) (node (lf 972878685320454294) (lf 1744981) (lf 3342667) (lf 972878685320454294)) (node (lf 1315075282931302404) (lf 16980353237) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 12953460881) (lf 139104127639725) (lf 12953460881) (lf 12953460881))) (node (node (lf 3288473609) (lf 869299194036617376) (lf 141304359002305) (lf 3288473609)) (node (lf 2214846491) (lf 47834259308566) (lf 3309935) (lf 2214846491)) (node (lf 1400875) (lf 140202833862871) (lf 1400875) (lf 1400875)) (node (lf 279253416822489110) (lf 1007667) (lf 279253416822489110) (lf 279253416822489110))) (node (node (lf 945853788618670227) (lf 4765294601) (lf 3211529) (lf 945853788618670227)) (node (lf 35736342749209) (lf 1794139) (lf 1835104) (lf 35736342749209)) (node (lf 3984766962290204688396) (lf 123709890961569) (lf 3984766962290204688396) (lf 3984766962290204688396)) (node (lf 4228358187) (lf 17114783959) (lf 4228358187) (lf 4228358187)))) (node (node (node (lf 2483134469) (lf 69823350956079) (lf 68727664902204) (lf 2483134469)) (node (lf 118209782210711) (lf 5839167571) (lf 3211559) (lf 118209782210711)) (node (lf 123708011454617) (lf 12839366271999406669900) (lf 123708011454617) (lf 123708011454617)) (node (lf 106114751783085) (lf 9224444023324234498218) (lf 106114751783085) (lf 106114751783085))) (node (node (lf 11610988677) (lf 1144019871287591070) (lf 69827176415294) (lf 11610988677)) (node (lf 1269787) (lf 50583239802900) (lf 3178845) (lf 1269787)) (node (lf 3691372583) (lf 69825498701915) (lf 3691372583) (lf 3691372583)) (node (lf 3691405331) (lf 139104127393965) (lf 3691405331) (lf 3691405331))) (node (node (lf 5436219409) (lf 9445602264933327044768) (lf 17249050849) (lf 5436219409)) (node (lf 6375596059) (lf 9076798002144061571222) (lf 3219847) (lf 6375596059)) (node (lf 129204227498147) (lf 1008928926708973726) (lf 129204227498147) (lf 129204227498147)) (node (lf 9076653869361651925142) (lf 2056437) (lf 9076653869361651925142) (lf 9076653869361651925142))) (node (node (lf 1243039678052057092) (lf 876635) (lf 3211535) (lf 1243039678052057092)) (node (lf 53330676293657) (lf 6241869851) (lf 138550679928886) (lf 53330676293657)) (node (lf 1062946280693858444) (lf 9445746397716005126304) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 549473243426603034) (lf 8389615723) (lf 549473243426603034) (lf 549473243426603034)))) (node (node (node (lf 11074117765) (lf 8523341871) (lf 9445872513900345131228) (lf 11074117765)) (node (lf 144128933447761928) (lf 5839151123) (lf 3178801) (lf 144128933447761928)) (node (lf 2617548835) (lf 15101305051) (lf 2617548835) (lf 2617548835)) (node (lf 12953460911) (lf 68726792478765) (lf 12953460911) (lf 12953460911))) (node (node (lf 148437157003280) (lf 2398355985748246003744) (lf 9445881521099734106334) (lf 148437157003280)) (node (lf 14698143899) (lf 990910679573217476) (lf 3211615) (lf 14698143899)) (node (lf 1368229) (lf 69825498701855) (lf 1368229) (lf 1368229)) (node (lf 12282388627) (lf 1648386740300103726) (lf 12282388627) (lf 12282388627))) (node (node (lf 14027071633) (lf 696389) (lf 3195139) (lf 14027071633)) (node (lf 14966595743) (lf 123709622509781) (lf 117657945423896) (lf 14966595743)) (node (lf 33538124898341) (lf 53332690051105) (lf 33538124898341) (lf 33538124898341)) (node (lf 1515577) (lf 2056439) (lf 1515577) (lf 1515577))) (node (node (lf 30238650343447) (lf 6241787981) (lf 3326223) (lf 30238650343447)) (node (lf 15100813471) (lf 14967087323) (lf 117661971955796) (lf 15100813471)) (node (lf 7449468967) (lf 884772) (lf 7449468967) (lf 7449468967)) (node (lf 4362575917) (lf 8523833435) (lf 4362575917) (lf 4362575917)))) (node (node (node (lf 1677795333) (lf 106115691372719) (lf 1139548161054703836) (lf 1677795333)) (node (lf 88520954929289) (lf 14698586323) (lf 3195211) (lf 88520954929289)) (node (lf 12013838499) (lf 15101305045) (lf 12013838499) (lf 12013838499)) (node (lf 11879686289) (lf 68726792233005) (lf 11879686289) (lf 11879686289))) (node (node (lf 1187857) (lf 292768064398032928) (lf 9445881518900173848766) (lf 1187857)) (node (lf 14832377997) (lf 1098999269854716100) (lf 3309933) (lf 14832377997)) (node (lf 1450149) (lf 12913288357382577635358) (lf 1450149) (lf 1450149)) (node (lf 279253966913945638) (lf 16040960209) (lf 279253966913945638) (lf 279253966913945638))) (node (node (lf 1812127763) (lf 5704818693) (lf 3285391) (lf 1812127763)) (node (lf 12819095703) (lf 123159866687700) (lf 1490998) (lf 12819095703)) (node (lf 59927477755949) (lf 53332488618016) (lf 59927477755949) (lf 59927477755949)) (node (lf 12953526455) (lf 2056371) (lf 12953526455) (lf 12953526455))) (node (node (lf 10256777031044749778962) (lf 14832738501) (lf 3211543) (lf 10256777031044749778962)) (node (lf 10805780625) (lf 1810525) (lf 10805780625) (lf 10805780625)) (node (lf 12819226791) (lf 901158) (lf 12819226791) (lf 12819226791)) (node (lf 1564735) (lf 17114833147) (lf 1564735) (lf 1564735))))))
set_option maxRecDepth 524288 in
private def p2287635 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x6ac2e845d3847e03bc26845d1842a06fa1d7c069075d173e1ef85b08b9b11442dd45cb874610722e4c42f02f210aa263c037098d171e128824b034e14b22d4c4190b520c6c1d182748103026c04e805b010117161cc830b082915361f685ad0a9a10441cc83030a21170e1d683a504e9170618485688b2b0fc42ca45b1889616c2024c3e7009102ee1f580ba83a70fac0e945b787d616da2dfc451096116f612b83788b770ca420e45b983b6137a117c0db045d16de152808d05a916d614280f106bd15762d6855c8b67095412d850885770ccc29883c5058509fe15d82b904fe0982107c20f076a10b2293c1fd0a4d16c611283bb087116be10d846f066e10ba2aac343080e10ea0e9c1b70aa9072e0e981ca829f0e940a745ad87de0e4c207447781120fac16c84768b570bfc20e417182e605c41bf45a986520ea420f45a781ea00f2024c347089210da022c049008a0d721cbc3ef072e103a2d2c0ef0481168e13182c88b430f24163443f80f610fa2cfc30307e210422aec411081e09f418184a0841308e4120845b041203c4288432d866a0cb428842a3841e084428840e384a60dd2047c2cd05a20a8c1f080e3011d11b62368469005106a60d4855c856b0a7415a431986320ae22cec26306f9166e1d884368b3301c419582cc88b7082c0d2c0e9047506560d2819480eb01e403a845a8b2f06b40d784568afb08342174387877215f20f6c1ed03de0e1c0598489094d165618284108b270854262459186121042064c0c901a20d6a063c205018e08ea2c7c1b10795084e14983ca818f031c0f74077835601dc109458d8772101421b453b835612fa28bc215085912fe10a81f484e309c425f445f85220ab2187c45f061d12be111853a874f03ac23042138426070210ec3a709b9086e10e821b08dd0c462578310897305cc21644af855e09ec158431181b212d418840cd819a11b423984af09720cf41478517055e09ec188458b81ce081411d40cd85220ba415740cb81960334217421987f20cdc10c4589840e10ba10cc219085d14f619582c48337094412582210335133e095807103a91336107821108c1132e1fc82070a6113161fc853089770c0418384a685070a1414184ac89630eac20e44ad865e0cdc28844ab875209d21d7c293055d0e9e1d783a704e90bd617a80b289530cac29e449b87da159411d823908220334174833d0096054425e42bf88060afa24cc49b0931125624d8494891b126c246448989361222242c49b090909c625d8270806f12ec01b40078976001a22ec4c508b90a6e265829a8923132c24844818996120223dc4cb08f511c62678470893f133c24f4457899e115a252c4cf096111e6267847888d7133c235446d899a11b214dc4ab053511d6256829a88e312a414d4271894a09c201bc475006d11b6236803688c311c401b400788c2001a22ec45d000d07360f081cc857f0a7c15f453f835614fa2c3c2230896093a239c473006d115e22b8006829f053c0b545218612103202ac0550a4116161f6840c8b0702340e74191833e064401e408f87d6023c0e7458187760f0a2bfc1df048d15f6016811c8af70cec19c851085570aac15642d386560d62166c2cd07b20b4a239c4c508e515e614782ac8aef037c03342ab85560de20e6c1cf039a021429542f985f20bdc165421f8442087c01e4575814a07240a24573845208ac01e443f851e098c1634059804e016221ec43f07ae10f22b8c1e304a115be1e684368adb0f14156456b851e0b1a0d0c1a104a115a61f684108acf0a5419682c28acb0fb4217456380e20b1a28fc3d7079a0ea420b43db83be0f6a151c2d105a60a8c1a844a7894e09c215fc31905f905fe0e881cf02fe147a15bc2b707a60afa2b0c3c5055d157e03b807308b5157609581d08ab7095c1ba455980f607022abc2630701066e0cd818f007911be23780368aab02340e844a1894209c205dc08905a1019603280ba89ff095c28b42b384ae0aca251c3ff09d5108620083cf09fe10841d4852e813f027c0a2445f896a0366138845f094502ee06c80ba82db03ec0b64553811207422a8c3ed0a61127608581a10939035e06b80550079153e1068238832b065401e451b834e146a24ec1e3049d115622a849d04e115361f6840e8a97011c022823e8a930e141ba40dd81ba0bec1a84547851e0b122a2c26b009209a22a1c3f903d915061e3842e8a7f08540e0441d883a0f3c210453d851a0b3a24fc49f04e114ee1f481ce8a73111429bc34707ce10ea29ac1d9048114ce19383e3053a0ae2298c333085d14be200840304e914b61128227007914ae09a803c8a530ffc20b452787da14961cd840e8a3b0fcc20841b5826606d40e843db826a147410f81d387b6074a291c133036a072a290c17b0a3f035401e451d843e072a28dc193007914661d584188a2f0a3c1584487899e121a28ac2a100cd144e10a842e8a2300dc138846f099e127a287c327083511de14e82d088cb0a74165416d821a00f20a8c03708ca11da08ec16f02da04740a8450d81de08ea285c28906dd116e003803708ae133c2374459800e116c22c4509800e09c422c84cb0941118e003846508c5141e1f981f9081d14160258503806e062c23684cd092d140608380f7007913fe18d84fd865209d203ec07d066a082c16283c90381) (ReplayFast.packedGroup 6 0x10ec21c83490a1d00a6186804a801f059c0b2800f0051012e1cf8414806706a413f81dd040e08ec0738239009600cc1aa83f9085a10bc0b980cd016a0464034806b08b2121c0d882f503dd06a613f81dd040e08ec073823900960fb421681730a4e140a0a4c1b10292150a066c1a9019a10ba182c12106ed09fe01980a904d5000600084e2815307dc227827f09b9022e182845e8003022c1038001089e0c9425884dd0bfe02a411c83c58ab605742de408b840e13a4135808a8003108c118800100661352096c1bf038204bc096855e869b01ec1a6437b87f20dec29f43a780320ada1a6c5a10ab10b0e214837e852b0ba414a82c28037006c006427f8756177a13ec02504fd07b613e81ec83eb02bc0fa425f830a097a0e6c3e90399097e0fe825e81bb07f406e41a987da06a218cc3e305710c461f4834c80cf06dc03342a987fe17c2140c3e70bf900661408018853f165c0e0408b87da10b4045803306aa0a7c11c817309350a7e2b48305061a0fb40458565085a08e411d833b02e6097c28241a987ea0fdc1e2831082ff0c3418c416d87d6154a08cc0e7023102d607383a6811707740544067811602d403340a98152076426f40a982da0fac272828f040e075c131817f0152083c21683b304ae156c156827d055105b626881d700660a7c0d484e5011218240b681d0853f13440eb803305b613940d4c28f04c602a42b58071035102a614f80a883530e040d483ca82db04d40b680a6855315142bd429f884a0df212cc28f0bc900ce01984e6823303ac2374033884608c400085bd09a2118c10380ef08ba0a7c034806b04b2001c15481190065118e0ee84d0853f0a7c22ec0ef0a1a056c11f429f81de08fc04e854b07f210bc19b829e88630e4c206431987321032188c3110ac10ac6103823a83eb051c0fa425984da0fe412c429f87f212e4281427982ea0dfa12fc3970bb1096612c842c84130fdc197842e8317116c2eb82088003000427540dd83b2116c1cb85d904110006273800109c1023e1f1829f06310006047800109d2137c0ec826b0c09000600080dd0a66182a06ec00105b2182a000c4e300020374270400189c60004270407f87660e32019c3f90795000621881d90002024c13c84e50066054c12f82ff0c0206ac272820d038201c422e84bb090a062c03f861b00b6095c158418b806a0cdc0c5445d87ea15f425483ca84bf076422e81af04bd1176106804f04da1172019c1d9006511760df845d0381097e1e481ad055e0ab412f847c84db0cdc2db4259847e0d7c0b98616831712ec24c85dd047e184c0c5404f81e208fc027835e8003138c27082df058210c4049825706f2095c10681d907f2174410c857d085a045c0bb854900020a0c25d826d0a960542019c2c10126096426e825706f2048c09280330526016c1584259812608340e281c1078e10b40bb8541066e0cbc0d684dd04b2000412b83750a920c1c0b1815d0411117622e82af078a186c216848302ee11ca22ec05b00fe11fc241847908e601b40bb80130b8100ce231845d08ae120c03f8035006603242d783f5097510c604784de86f71664217427986660764106857d078e0f140df82c306f610c2138c27904e118161f6820d0ad218142be461b851e0a4c03f4619810e0b3230bc04f0a0518560788187047d09661e381ad035e0ddc2168379070a16ca000c5b5000211bc0e08597079209621d0c47f00fd09c613883a08bbb03a42ee45c18ada10b200cc01904c111f622e847d00d900062da80c908de11842e08481000201fa309c04b0c25170622b85970526070402d82ae811f13ac04784e681bb13a40fc85c0811f185404784f303c2181a047c0dd011d185606e860b011f07840474607866605fe13180a98bc6181a047c3eb0112023a029c3eb011202a4053805302fd184e027835c8c130fac1f08609059d02ee1f080ba81bb0374275461189820eda306c1350289037606e84e6839f115c247813081bb18340e7832b066613cc1f5808901b9073e30681cf00e202242d184f28c0f0b0c1e28607085d073e30681e1039e13c416c84f304c61314303c1ff039604ac1c041cf854e0b7c0f083eb036a181c0ff81cb039e04d40db860f801a17e601285f88c1b1834044860a8c1b042c199832b09ca0fac06ec2d507c20372305c4cb09c903fe01380fe8bf30294079c0f30bf103fe07f80a48a5714ac0e546098656042a303c3f9085d042e1fc858881bb02241f581e103a2042c06e8133014a0094006460586ae08ea300c3cd07ae1802301c1f907e61642210c3e30841084610881a48c030eac20f45ff83ee1372155c25705560aca12cc259055916de074835a84d707e4274410b814203fc0bf40dd854a023403380dd0b6d008e1358545004503e608580f9007917f6203834b086d17ee16c85328bf303fc01e4317862e09d20e6c573039917de0ff83b10beb0cac21e413d804a02a2055c13d015517ce1ff8445086d17c6221841a84d309ec13445ef80e2026a2f6c3a309550d362b9843b08720d34287c3bb00791086210850e8bd703bc04d45e9897a0cfa2f3c1d9040208e2245c1db0ab1001e003848b024d179613182c28bc701c416445e1810607422efc325083904ee0ea813b039d177607881508bb70fac23245d9830e14422ebc49f030a17560c3846e8ba3)) (q (ReplayFast.packedGroup 6 0x63430640178142005c04480aa802f005c0f081010159005e00b82a705be081200bc09f026e04fc0f081390106047c00b80ab03d2022427c84f70c0e043c12780ad043e097c02c411f813e04dc0f0800d023e05b427b81e90325020e0f081b70106074c25784f7032713e43038204827311dc0f081e90272139430384ea82870e0420a837c8273043c16e80ac818f131416e40ab83c20f6c07c80a48143050c04fc0a1018e064c04f40a1827204d405081e1010a146c07c81c9048d02860508139026a03e40f080aa82730784122809f028a009c10f8246814304e405081e1048e087c0138574827304e4122434f85ee0d3a07dc10d01f600f21c3c029054e000425140d587ce0b6c1c3843700ae03541b4435587c60d5221fc3cd030310dc21d80d58ae6060406a4431830e0614230442585c20da20c9c19301f10136026835a80870c4c1ad40418082010c1ae404d809a0d62127c311021e093a20bc3330c2508160ef81a3040a0c4412442058622081212fc31104bd0966131825704b215ac2ab837d0a8a03440bb854900e910461ce8395082110560bb80748823048c284440f893e18421ecc08301fe019c01e42f587c60bd420b43d7832a0f0a083c10700790f1618a839f864209d2096c03f02590d3613181db00f60d341be84290b45081610f8111018d069610281a4832306441e140fd81fa044401e438f83ba14321a4c28906d9097e144834904bd0e1e1f3832508750dee2b7841886e70a1c1b243718222087a1b3c2890a59015e1b4805706cd0dbe1f383250b190c6617a8367077e0c641ec843686ab0bd420d409f83c6027a063c1df018d08de225823685bf0d5416f42e586aa0b92089c35502250b8e1aa82e285170d54145435186aa0d421a7c355069d0db61b884e686d70dbc273436986da139a1b3c36b09cd0d961b984e6821b043427341118222139a07bc0f709cd03ee07d84e681fb03f427343418682139a18ac31509cd0d8e1b384e6821f043c27342d785ae139a16dc2db09cd0d861b284e686930da427342898512139a1a3c36309cd0d161a484e686870d1427343298686139a192c34709cd0a1e14384e686430c8427343238892139a18fc31f09cd040e08184e6820f041c273431d864a139a18bc36109cd0c4622984e685bb0b7427342f5863a139a177c44f09cd0b1622684e68213042427340a98b5a02a2034c28500d10ae6214835a813f03e409a809f07b50a060db85e0813706ac04d427f82f20eda13dc5b10079097e10f824e83d3088c0f4424583c6091428d80850395090603d853e81970cdc065835a812b17d404a42378776089421e419983320932116c3d7079a114428c4221805200020f6c3e907fe088c223843a814303e405083da83d3077c0d1844b0b0e0fa424e80f90b9e07320f2c29d05b20ae20eac2070a1906c6221852883530fc4181840c833f0fe4289417d83260922063c2510496088428d405f87e607e410081ab03b207040f780c7081e104402f82ef03d9037e0ed826301bd05ce10a837a82cb0fe428b413b887205f41c7409b87e60f2a010c02101da026a073c3b706fd037e03d834d06fa17dc16440b587de10c2054c4150616128204ac3e908720f7c2f181d480d707ec035407984f60dd203ac4c7076d01ae1f9852480d30084028404b87be1102019c1b70b0500a601984eb009600a403480ef0152139a034c029009602a42ff8069079a110c25882ff06520c6c273827506b60cac2c640698066012c25182a9088616a2025c26b005101262218518805304ec0ee816509ce06a40d8806b01ce00a4224828f01be08a402483cf079a02d401982a70126012c01f80690a7a02540b9807480d31404224858d033e01a418b4075851e01e403a815108de163c26483fb07fa127c1db825d06fe045c1bc41b189fe06a602484e481cf0124272843f09bd037e1e783cd087610e419583b1079a0f5416284cf06fd012607381b100520f3c1e683470892012421d81a90776037c01e84e90a020c9428541b180520a9c20483e483530f4c1e682d480970fa42b9804a82e705c411b402983ba00a422180e7005206c41f483250a5205cc1d18275068606a42f941b1805202d426f81ab064a14a40b983a304ea0d0c0d48281091613920d4c3bb077e14041b740d581aa08b2014c4e9016a08e40b8802881cf05942734029816a08ec11c80e701d600a4281419f85c20db20b2c0b50a1900a6014859504bd02d605a813b806613aa08cc443096102d60ee80b5051e04640f481e5079502d610084df03fe046405a8033094613942ff83e708860c441d5819f087200e41c341198066046405a820102ca139c077844309be0fa425181ff08760cac2a3835b00e20bfc09d841a82cb046405a820109be0fa401984a3051e07fc2228555087610e419582c500e2059409dc3d50275059622283b902ca09d20b9c3a9065214a208cc11909c905961d483210a51046605a81ff0066128c29c84e701de0f9c221843b065609041ad82ff09620f1426e40b5816a13a2066c32309f502d601984eb016a180c27340b5823207fc0b28407080a09d41ef83e90892033405a84e50656151c038813a82cb04641f481ff089214dc21d84e50656096208cc20109bd03362248347016b0a1c191843d06de0eec28040698a020c8c285404b8892) (ReplayFast.packedGroup 6 0x138c1f182f507220eac2f6837706ea1374194801504a6048c18c804b05ba1394268855701be00d2054c2ef07fe108c118802909a20964272832501a9025612c84e480fb076403ac00109bd01b626b802909ed018e13a8321019901862e4804d08dd01660cd84dc80a307fc0d581c0808b067426e404382f610e201bc1e30b8e03e4112817c806b098c1be83b10256137c01b8095007e15ca013c2d708c9008e13280aa801f008c021800f030a02d401380ef006a096c03684d10066137c09781c5037e01842cb83a0804f01b411f400f8086008c12a8257001e0df41bf826504ce009c247804106be016403a831300da12d406c839506ee048c098807d01ee05840318051008a11ba03ec0410a6a116c2ea407587360ddc06e81230261009e011800f06fa099c132837f0086096c12a8257004e01d4248849500fa0f2c08d845700c202a4253805901d203c4230405980b20d7a054c395071a0ddc0ab8155072e032403685ea80fb01f424f839502960e3203ac02304ae0954021800f06fa0994013837f04b601d41e5807d093e11c41ca838d000a0ddc0ab815502620e5c06480ef0a69009e2528027093e0fbc1fa831306be0d6407485dd0bd101f617882eb06b101d608d85970261009e17982ed06b1003e021800f04de01b401380e901e201d419783f70b11009e0118027047e03dc11d406d83b20774079406383ee08f2013c06304de01b4248807d00ea10a4213820d06b60d74175826507960e0408d802680fb0cc4022835b06ba0bb417582650796046c1c0406d898613341db40638b6a0a1402cc2e906b9003e0fb800e808b034c105835d04ca009a020c0e901e211ba007c02304aa01f412b80a9072a008c12b825500fa02a41c583b30086096c1bb8123008211ac25283130b6a003c02280e900b20d6a022c5b508ae0ecc0a88461097a124419f835b06b208d41198265004e165c14f806300d9010624784b701620cfc2378041030e03c4142804500a102c607480b1004e09941ae805981a6033c02c40b183b2116a054c49f01b202c426084b5030e0edc189826d0a2101f61cd852703fa06a42d6840e8087008c12a82630aae0df42b3817700860e6c06e81fd06ee02a40918491004d010e011825704aa098c1be85670aae05dc07f839506ee048c12d804301ee01f419a80d1094a115c18982970b6a01b40d7803681a305dc247846f026216d407881d9062608fc25981bb01a2116203ec2630bca0b2414b8457039e076403e81bd0c2a11ba07fc49f01b2129c26084b50bba0edc18982b9057503de0af815b06ed010e2ab826306fa05dc2b3802304b6095412b80f7030e03fc08b8377072a0364253832d096a177402140ff84c60df40bb8567006e076403e818b08de115c2cb80d1852e01b201bc26306fa05dc01381cf09260a5c01b82c701a2179207bc55704c60df40bb85670046096c12a825701620e541c5837702ce048c07b81cf052e01b403082c681ef076403e853501e211b2058c49f01b2129c26084b50bba0edc189823d0b6a0a8a011c37906ea0494091815d02c60e6c1ca839d016203bc011849f08ae0a6407380c904c6159a073c3010559032607380f709a603240ec854e81ef138c07b85e709dd03de2fd85e709d9008e07780f101d2119c237802304c602d411c81d901e7137c073c03309a1032626c84d509b6110c21040c7855a0a4c1488508816b05e413c40b186ea0e541bc816302ba048c11e85350162123c26080b4817705d409840b5840e080c09880e681630de41ba8163024a048c1ce839502b2127c22b83fd036602c40f940ab87020df40bb84ad076e01d42608331093d029e16b8172814b03dc08340a18b72134204fc32306dd01b61c483ca80b700a402780c908c211ec240861b055a0abc009805b00d902161778354810702d42068399094d01ee1f783f10941019e0d7821280cb112c11b80fd06d5012e16b82b4804f0df41c0817702610096031807b0535006e1a1836a80130ca418a836a80030024000810d004e006c01984e3051e078413185630149000601280930036000427583e9001207342b983df087210ec1a2850e804b024c00d800109d60024191401b8036002401282dd03c2040c18f80a7056e006413080c104e6019200dc00905ba078408180ac801300cc00d803308460024042807103c206542ab826302560df416483b106560cd4025803f004e050c0a283850609012e1f4857300960732004c1e10012148c0e5813500ce020a004c009026a04cc04f806783c203fc2fc803d001a0a84033409f801204d4041c0330582078407982df014d01660f583c703e1002601980090452006a004c009002e078402c800d036e0a041f4809f045e145202cc1e1036a0fa4019801b899613aa005c2fd04e900260f08025001217fc09480590bf100260f0803301060fa411581d107aa0f7c1f0813d05820b7c005802500120b040528055028a006c15e82ff069e1474274826306fa110c2cd408383c204f40ff8033013e031c275403389ca00cc0f08082813f138c029c22109d500ce272808907d607840da800d09ca02240f085f909ca014c16c8033013e024c114800109d5014e0f084e500a602ec272403389ca02240f081cb026a0fac01981b50c1d020e0e981350105027e00b84e08107078415283d880b3))) (q (q (ReplayFast.packedGroup 6 0x36c14483c3000a0b8409880b6806704241264027801213a42708033054e141c1c9802709ca098c08c826b0a3900ce004811f09c2138c01484d109c200cc02a82db006e016c03680af017200f2036c10d069100ce271803304b201b2019c4e3010a0964019408589d2017c26f405b80c20b6c01b805b01f60f7404282cf01aa09d404380f280c3018405280fa8033040c00c40bd808a15fa00cc31f05ba0062037c04507a60f5406980b50162033c05f80bd005a00bc01e824d0aee003202cc05906e20332002c0ff06c9000e001800500dd0336124824b019a03f206ec111034102de0ff812b016e0a2426f836b06ca06ac01b82dd09ca122c26840c5818a13a41318551009210bc1d983b500f21514129825709c60b7408340c58a62002203cc33b067215ec0a8839900f2020a05cc2db01be1862032c39b07e604ca01dc0b905c500e61d380c4806313a402b80310722028c2f680dd040e0192018c0090c1600241f18035064e0794268803101ba0752018c32707c600d420f852f040e00c419383e304621344077823f030604d401c803b0226031200cc019020d04d620f84010191006600c80c481ff04c41b683c305ee03fc048413383f6104a098c31f0262095c271413187220dd207dc03700b603ea013c03700b6009a095c0d7018600f208dc1a3023504a62d582aa8237078c0808250818300b40604107863e0ada070c2d101c2041a087c031016103e605780f8820f108c1a840ff88460d4a07dc43709d503e621c84ea81cf10f427540df868a13aa06dc2c509d5035e11384ea8187089427540b9869613aa05bc22309d502be1dd84ea814b0ee42754091886a13aa047c44b09d5022622184ea810b101c2754061880a13aa02dc3e709d5014e065806080a30c34028404b8522039a024c3ed0859003e04284e309d20e1c024804b0656003c029404b80920214274803509c600a4268800109be08040d581bf0382046c10080df05fe04bc02d404989c600d406e81a5005213440248301060e000426f85e7035608040c58431038203fc240861a8093037401484d1000200d426f85e7035608040c2804a801f110c0078048810b180c2714055864613aa01bc32509d5006e0d18311001500261778037062a100c004841b07a60f34084841d0036015407c82890782030c12682fb016e02e410f842501220b5200dc009021e078c0048037062a0bbc20e82510a360f0400d406587f20b9c0a4842f06560afc05781ef03e206cc1ba814b0b650026177803708060d5400484eb00c7138402bc22109c5015601b84030109010e0928410806f00dc177831d0b9500de25582ef0812018c20e400b821e15c2004c00900160ca42f6400b806e002c177806506ce029201bc12907890026005800905de00da004c00b07fe041c1778057008603f402a805705de002c02180fd001204a41cf405782520f1400582890a5a0ffc17781b1014a0f341a2827a80ab01941b2832505c1010e0cb858080170ffc177800b00aa041c0448321050e147c1b9805701ae010c19283b101f6108c04784f104b213ca047c59d00d90226094808904e9010e1dd80430785015e02a800b07fe0bbc02b408980aa002c1ff82ef06520c5402bc36900ae10fc0d8405587520e44005812904ea023c00ac55b09c5002e00583290bda002c18b8014801704a41ff82ef00aa0a1c1448361014a022421b83bf077606c401e83d301b6002a052c3ff087610f41e683bf0a5101561778129081202941ff805505de10ec21e83cd06c60ef429440a586d60024031405582520bbc02a83c50839015602a803905de04a41d48275014a002202ac3ff05de01541aa84e280ab0ffc1778129078a0dac0c0805508660f0c1c8855a82530ffc17783b907460dec1d183b905de0d141eb834507460ffc1778347051206c401e83d1079a04ea06bc2ef07520c841e183730a3e010c06b411f80d613a208ec1ab067a12dc243849f01660e2c25f411b833e13aa08cc295061e09dc134410788860bd2079c28701e503fe1fd83ca81f30d941b5834105c101ee2ae85c500f503de02e8474817709fc05d837e81e7064426e40f1845a1372074c19909b9012602484dc81bf046426e40dd82a617fa06ac5c309b9034e0a784dc81a316fc26e402d805a1372067c14d09b903360c784dc805f00bc26e40c9823a1372018c03109b902d60b584dc816305bc26e40ab874a1372054c3ad09b9028e1d584dc813f05a426e40958522186c24284a681130f34154407d85fe0ada028c25d0ada05fa025c05b03810056177841c801f0f341e7843708760ec4007801509a2012c0ff83d3079a0f942ce84e505aa009c038805109c209ac1c740518446014426f404b83ba16e411184e0802b0f3c1e684370762003c1e983cd07ca167427282d90595003e1f1800f079e0f8c27183cd087610dc1d883d30a5a069c0f684df08460964272837f0b7a005416582d5025604840eb85b9028a028c268401585aa01c4028400f89c2138c00a84430096139403e800f0962137203ec01504ae0f9c22183ff081200a4268803505fe0ab4148800f0ab601f4044834b09f902261e4828d07ce10ec16a81ff00e202240e084de80fb0e0c2c6827105a5012e271842304b100562118015062a0c8413a809f012900d60ee807d09a1005617783ff0152) (ReplayFast.packedGroup 5 0x6e014801b014100a6102800300520fb4084800f09be0114188825103c61344028825701160d3403b853f033e0594039811c8033085c1da804880130064004402d80ea139410680c4801300b4014800909be017c2704009805a00a4004802f00060b5c2ed832b0aca000c10384e0805f134400183ed09ca00bc27081f901d6083c08585ad00f100be270803504d60ac2016c01b09a200b410285b8805b081426f8003005a0904272402d814e000a014c00909d100362718007801e00a4022800b0612000c1f6800704ae0aac172852102420e441c98399016202d406582b3055a012c2bc814700ba0044041849f09121234272812700a6045419580b3005e0b3429d800d011a137a003c02900160c2400183ed001e024c00b8257055614841c9839909be032c15982ad0096019c00883c9012a127c0038053022e0b0c0e3402980c6000a005c00b09c5009e17c80e10595002e001805709c213a400780a301a2114409481210b9a14bc005831b00de00ca011c21b0ac900560768068801f01ac001803109c213a4228842109c6003c2de81250246095c2ad8391072a16ac063400f873a009a002c0250941000e00280290086003c001801503ae011404781df09be0fcc0d5807700b600ec1c8840b07260e640118379024202c4016812b00aa093405785a68047096c01b824d01ca0d7c1ad8285004500ee0498045002a077c26f81ab07e6023c290840d09c60bfc1bb812100c203d40828243007a02bc1ba805501ce094c05480ab04ea00ec15b4061808a023c07481ff025600b406081f5013d016e2c8859f00f616b42e2849f079600940e1812f004211ba02ac3c3051605040874043801e000c00a84d103c6000a00ac08f008a0052014c02909d100de0ff812d025500ce10e85bb04e900a6001800f008a128c228800b0146034407880290066032401680bf025603a2019c045002a0504037401584920944082812a801f047c0028003001e134400a84510842138c1c885ab075e16f412b804b008500562288421002900a62518451018603e2007c003011e046a001c0050006138404484a300160f8c007402784ba0dd2001c4e909c2009c014800501de077402f826b0b4a08ec2d6859f00f6162c0b8847b0922171424f85110982011c05d80030139009e27484e109a2017c03a400b8832106c18d85ec800b00242748005004e068c06d8032800b00dc013812b0222036c002828906d60bfc0324005806e009c095811101ae146c06180db005a0014144806106d604c406440058a36002c0888289000a0dac18f82e0806f009c09580db01ba009c0f18037012204ac08880d70a36)) (q (ReplayFast.packedGroup 4 0x102c25085a5042215342408047082e0202008c00500060044009c40900621382008c0110006001400583ed000e138c006801309a200b416c858501c601f2009c011001a001400580030b0a137c106801707660122008c003000a002c1cc839307da0024006803509be08342b28209041e12b424f80410476102c027400d800a1382005c003006213d2002c0050812003c00d800a800b13a40028003001a002410c8019004200442c2839900261444076804d002b0a0c1af40138012003c001832f04120d6c0ff80e501790046001800d0012003c01080190432077c11883030616144422a803f01da11a424b821f031202f407a852b00e2004401580148023007404b801300220de2010c00307da0e4c2d683b300fe079c024401f80e20082002c4e909be000c004800d03b6001c00f80170b0a0e6410a853f01360824002401f80060ecc0b2401780120c2c181800303b6164c1f6800701b2128424f8023004a0f2c0d681af08b2096c00f801706f1009601280f70131008e004800301da0d5c011401780220272006c4d1002e003200dc32701a10036268800d0006002426f85930202002400181e309ca0b6414e80ad04fa00e41e68026801b00340044007854e001c004c01b0012138a00dc0030012015c270800f0052075c00d831100b1) (q (ReplayFast.packedGroup 2 0xa8a003c0030012001c271832b066610a4272837d053a0fac16a82670bdd003e00184d100160fb400384e30012003c29885d30aca13941958337053a0fac16a801f0a0500560068011037201d4002800b001a0e4c00183ed001200440dc84d101de083c00b801506b5005e0ee8009000603bc1cc83930606) (ReplayFast.packedGroup 1 0x1400180130022003400080050016000c008800d09a2002407781dd002a1614181830b06ea0fb4107800f000e10ac1ae83b3050a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2287635 : (runProg 5 (evenMask 217) (s2287635,get4 s2287635 0) p2287635).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  intro h14 h26 h29 h44 h56 h58 h59 h60 h64 h74 h84 h90 h93 h94 h116
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) 60) u64 64)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3903 u26 26) u90 90)
  have u67 := (R (R Z3904 u26 26) u90 90)
  have u78 := (R (R (R Z3962 u14 14) u26 26) u90 90)
  have u33 := (R (R Z4020 u26 26) u90 90)
  have u97 := (R (R Z4021 u26 26) u90 90)
  have u39 := (R (R Z4023 u26 26) u90 90)
  have u103 := (R (R Z4024 u26 26) u90 90)
  have u120 := (R (R (R Z4030 u26 26) u56 56) u90 90)
  have u115 := (R u120 (R u116 (R u84 Z2680 84) 116) 120)
  have u114 := (R u120 (R u116 (R u84 Z2686 84) 116) 120)
  have u100 := (R u120 (R u116 (R u84 Z2692 84) 116) 120)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u150 := (R Z3528 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have u36 := (R (R (R Z4022 u26 26) u90 90) u100 100)
  have u50 := (R (R (R Z4028 u26 26) u90 90) u114 114)
  have u51 := (R (R (R Z4029 u26 26) u90 90) u115 115)
  have u99 := (R (R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103) u115 115)
  have u49 := (R u57 (R u51 (R u50 Z2490 50) 51) 57)
  have good : Claims4 f s2287635 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R u29 Z1554 29),(R u121 Z3136 121),(R u1 Z5 1)⟩,⟨(R Z519 u3 3),(R u101 Z1938 101),Z3425,(R Z519 u3 3)⟩,⟨(R u78 Z796 78),Z2330,(R u78 Z796 78),(R u78 Z796 78)⟩,⟨(R u71 Z1175 71),(R (R (R (R u51 (R Z2618 u49 49) 51) u52 52) u59 59) u179 179),(R u71 Z1175 71),(R u71 Z1175 71)⟩⟩,⟨⟨(R u36 Z159 36),Z1585,(R Z3210 u94 94),(R u36 Z159 36)⟩,⟨Z579,(R u121 Z2100 121),Z3665,Z579⟩,⟨Z864,Z2369,Z864,Z864⟩,⟨(R u84 Z1225 84),(R Z2777 u56 56),(R u84 Z1225 84),(R u84 Z1225 84)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z1632 u64 64) u160 160),Z3263,(R u7 Z336 7)⟩,⟨(R u78 (R Z700 u74 74) 78),Z2170,Z3820,(R u78 (R Z700 u74 74) 78)⟩,⟨(R u116 (R u84 Z1011 84) 116),Z2409,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R (R Z1364 u59 59) u155 155),(R u120 Z2901 120),(R (R Z1364 u59 59) u155 155),(R (R Z1364 u59 59) u155 155)⟩⟩,⟨⟨(R u1 Z401 1),(R (R (R Z1761 u97 97) u100 100) u114 114),Z3325,(R u1 Z401 1)⟩,⟨(R u71 Z749 71),(R (R Z2273 u100 100) u124 124),(R (R Z4019 u26 26) u90 90),(R u71 Z749 71)⟩,⟨Z1093,Z2462,Z1093,Z1093⟩,⟨(R u84 Z1428 84),(R u121 Z2944 121),(R u84 Z1428 84),(R u84 Z1428 84)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1558,Z3158,(R u65 Z21 65)⟩,⟨Z529,(R u120 Z2057 120),Z3449,Z529⟩,⟨(R u78 Z800 78),Z2341,(R u78 Z800 78),(R u78 Z800 78)⟩,⟨(R (R Z1204 u20 20) u56 56),(R u37 Z2714 37),(R (R Z1204 u20 20) u56 56),(R (R Z1204 u20 20) u56 56)⟩⟩,⟨⟨(R (R Z269 u5 5) u14 14),Z1597,Z3231,(R (R Z269 u5 5) u14 14)⟩,⟨(R Z596 u74 74),Z2124,Z3699,(R Z596 u74 74)⟩,⟨(R u84 Z902 84),(R u78 Z2375 78),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1235,(R u120 Z2793 120),Z1235,Z1235⟩⟩,⟨⟨(R u7 Z341 7),(R Z1654 u94 94),(R u120 Z3298 120),(R u7 Z341 7)⟩,⟨(R u7 Z710 7),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3825,(R u7 Z710 7)⟩,⟨(R u29 Z1028 29),Z2418,(R u29 Z1028 29),(R u29 Z1028 29)⟩,⟨Z1384,(R u57 Z2928 57),Z1384,Z1384⟩⟩,⟨⟨Z444,(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),Z3372,Z444⟩,⟨Z768,(R u37 Z2278 37),(R (R Z4032 u26 26) u90 90),Z768⟩,⟨(R Z1123 u94 94),Z2479,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u29 Z1451 29),(R u121 Z3038 121),(R u29 Z1451 29),(R u29 Z1451 29)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1563,(R (R (R Z3181 u58 58) u64 64) u190 190),(R u1 Z43 1)⟩,⟨(R Z540 u67 67),(R u57 Z2070 57),Z3501,(R Z540 u67 67)⟩,⟨Z804,(R Z2353 u14 14),Z804,Z804⟩,⟨(R u120 Z1212 120),Z2753,(R u120 Z1212 120),(R u120 Z1212 120)⟩⟩,⟨⟨(R u78 Z293 78),Z1606,(R (R (R Z3236 u59 59) u64 64) u191 191),(R u78 Z293 78)⟩,⟨(R u29 Z618 29),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3743,(R u29 Z618 29)⟩,⟨(R (R Z938 u3 3) u20 20),Z2386,(R (R Z938 u3 3) u20 20),(R (R Z938 u3 3) u20 20)⟩,⟨(R u57 (R u29 Z1253 29) 57),Z2806,(R u57 (R u29 Z1253 29) 57),(R u57 (R u29 Z1253 29) 57)⟩⟩,⟨⟨(R Z360 u136 136),(R Z1658 u94 94),(R u120 Z3305 120),(R Z360 u136 136)⟩,⟨(R u7 Z723 7),(R Z2220 u99 99),(R (R Z3942 u26 26) u90 90),(R u7 Z723 7)⟩,⟨(R (R Z1075 u69 69) u93 93),(R Z2432 u103 103),(R (R Z1075 u69 69) u93 93),(R (R Z1075 u69 69) u93 93)⟩,⟨Z1391,(R u121 Z2932 121),Z1391,Z1391⟩⟩,⟨⟨Z493,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3385,Z493⟩,⟨Z778,(R u37 Z2287 37),Z4070,Z778⟩,⟨(R u7 Z1135 7),Z2486,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R u29 Z1471 29) u157 157),(R u57 Z3111 57),(R (R u29 Z1471 29) u157 157),(R (R u29 Z1471 29) u157 157)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u29 Z1569 29),(R Z3206 u94 94),(R u65 Z68 65)⟩,⟨(R (R Z569 u44 44) u140 140),(R u57 Z2083 57),Z3551,(R (R Z569 u44 44) u140 140)⟩,⟨(R u1 Z819 1),Z2361,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u84 Z1219 84),(R u50 Z2770 50),(R u84 Z1219 84),(R u84 Z1219 84)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z1628 u64 64) u160 160),Z3259,(R u71 Z321 71)⟩,⟨(R u78 Z632 78),(R Z2166 u74 74),Z3754,(R u78 Z632 78)⟩,⟨(R u116 (R u84 Z1003 84) 116),Z2394,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1341,(R u120 Z2834 120),Z1341,Z1341⟩⟩,⟨⟨Z386,(R u36 Z1727 36),Z3321,Z386⟩,⟨(R u71 Z742 71),Z2253,Z3958,(R u71 Z742 71)⟩,⟨Z1083,(R (R (R Z2456 u44 44) u64 64) u176 176),Z1083,Z1083⟩,⟨(R u60 Z1401 60),(R u121 Z2937 121),(R u60 Z1401 60),(R u60 Z1401 60)⟩⟩,⟨⟨Z500,(R u37 Z1908 37),Z3413,Z500⟩,⟨Z790,(R u101 Z2307 101),Z4139,Z790⟩,⟨(R u7 Z1149 7),(R (R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58) u178 178),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u29 Z1504 29),(R u57 (R u29 Z3118 29) 57),(R u29 Z1504 29),(R u29 Z1504 29)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R u29 Z1555 29),(R u121 Z3137 121),(R u1 Z6 1)⟩,⟨Z522,(R u36 Z2022 36),Z3427,Z522⟩,⟨(R u78 Z797 78),Z2332,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1182,Z2700,Z1182,Z1182⟩⟩,⟨⟨(R (R Z162 u3 3) u20 20),Z1586,Z3211,(R (R Z162 u3 3) u20 20)⟩,⟨Z581,(R u121 Z2102 121),Z3666,Z581⟩,⟨(R u50 Z871 50),(R u78 Z2370 78),(R u50 Z871 50),(R u50 Z871 50)⟩,⟨(R u120 (R u84 Z1226 84) 120),(R u120 Z2781 120),(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩⟩,⟨⟨(R u7 Z338 7),Z1638,(R u120 Z3292 120),(R u7 Z338 7)⟩,⟨(R (R u78 (R Z701 u74 74) 78) u94 94),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3821,(R (R u78 (R Z701 u74 74) 78) u94 94)⟩,⟨(R u116 (R u84 Z1012 84) 116),Z2411,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R (R Z1365 u59 59) u155 155),(R u120 Z2909 120),(R (R Z1365 u59 59) u155 155),(R (R Z1365 u59 59) u155 155)⟩⟩,⟨⟨(R u1 Z402 1),(R u51 (R u36 Z1773 36) 51),Z3327,(R u1 Z402 1)⟩,⟨(R u71 Z751 71),(R (R Z2274 u100 100) u124 124),(R (R Z4025 u26 26) u90 90),(R u71 Z751 71)⟩,⟨Z1094,Z2463,Z1094,Z1094⟩,⟨(R u84 Z1437 84),(R u121 Z2978 121),(R u84 Z1437 84),(R u84 Z1437 84)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1559,Z3178,(R u65 Z22 65)⟩,⟨Z531,(R (R Z2059 u100 100) u103 103),Z3495,Z531⟩,⟨Z801,Z2343,Z801,Z801⟩,⟨(R (R Z1205 u20 20) u56 56),(R u37 Z2716 37),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩⟩,⟨⟨(R (R Z272 u5 5) u14 14),Z1598,(R (R (R Z3232 u59 59) u64 64) u191 191),(R (R Z272 u5 5) u14 14)⟩,⟨Z597,Z2126,Z3701,Z597⟩,⟨Z917,Z2382,Z917,Z917⟩,⟨(R u57 (R u29 Z1248 29) 57),(R u120 Z2794 120),(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩⟩,⟨⟨(R u7 Z342 7),(R Z1655 u94 94),(R u120 Z3299 120),(R u7 Z342 7)⟩,⟨(R u7 Z713 7),(R Z2217 u99 99),Z3854,(R u7 Z713 7)⟩,⟨(R u29 Z1032 29),Z2420,(R u29 Z1032 29),(R u29 Z1032 29)⟩,⟨Z1388,(R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u185 185),Z1388,Z1388⟩⟩,⟨⟨Z455,(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),Z3373,Z455⟩,⟨Z775,(R u37 Z2281 37),(R (R Z4033 u26 26) u90 90),Z775⟩,⟨(R Z1124 u94 94),Z2482,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R (R u29 Z1468 29) u157 157),(R u121 Z3041 121),(R (R u29 Z1468 29) u157 157),(R (R u29 Z1468 29) u157 157)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u29 Z1565 29),(R (R Z3183 u58 58) u190 190),(R u1 Z44 1)⟩,⟨Z546,(R u57 Z2074 57),Z3505,Z546⟩,⟨Z809,(R Z2354 u14 14),Z809,Z809⟩,⟨(R u84 Z1213 84),(R u50 Z2758 50),(R u84 Z1213 84),(R u84 Z1213 84)⟩⟩,⟨⟨(R u7 Z304 7),Z1614,Z3255,(R u7 Z304 7)⟩,⟨(R (R Z621 u5 5) u14 14),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3745,(R (R Z621 u5 5) u14 14)⟩,⟨(R u84 Z945 84),Z2388,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u57 (R u29 Z1254 29) 57),(R u51 Z2817 51),(R u57 (R u29 Z1254 29) 57),(R u57 (R u29 Z1254 29) 57)⟩⟩,⟨⟨(R u71 Z365 71),Z1712,(R u120 Z3310 120),(R u71 Z365 71)⟩,⟨(R u7 Z725 7),(R Z2221 u99 99),Z3943,(R u7 Z725 7)⟩,⟨Z1076,(R Z2434 u103 103),Z1076,Z1076⟩,⟨Z1392,(R u121 Z2933 121),Z1392,Z1392⟩⟩,⟨⟨Z496,(R u101 Z1891 101),Z3386,Z496⟩,⟨(R u78 Z785 78),(R u37 Z2290 37),Z4071,(R u78 Z785 78)⟩,⟨(R u7 Z1139 7),Z2487,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R u29 Z1472 29) u157 157),(R u57 (R u29 Z3112 29) 57),(R (R u29 Z1472 29) u157 157),(R (R u29 Z1472 29) u157 157)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1571,(R Z3207 u94 94),(R u65 Z71 65)⟩,⟨(R (R Z571 u44 44) u140 140),(R Z2086 u33 33),Z3613,(R (R Z571 u44 44) u140 140)⟩,⟨(R u1 Z825 1),(R u78 Z2365 78),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1222,(R u50 Z2771 50),Z1222,Z1222⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z1629 u64 64) u160 160),Z3260,(R u71 Z330 71)⟩,⟨(R (R Z651 u69 69) u93 93),(R Z2167 u74 74),Z3756,(R (R Z651 u69 69) u93 93)⟩,⟨(R u116 (R u84 Z1005 84) 116),Z2401,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1352,(R u120 Z2841 120),Z1352,Z1352⟩⟩,⟨⟨(R u1 Z389 1),(R u50 (R u36 Z1728 36) 50),Z3322,(R u1 Z389 1)⟩,⟨(R u71 Z745 71),Z2256,Z3959,(R u71 Z745 71)⟩,⟨Z1087,(R (R (R Z2458 u44 44) u64 64) u176 176),Z1087,Z1087⟩,⟨(R u60 Z1404 60),(R u121 Z2938 121),(R u60 Z1404 60),(R u60 Z1404 60)⟩⟩,⟨⟨Z503,(R u37 Z1910 37),Z3415,Z503⟩,⟨Z791,(R u101 Z2317 101),Z4151,Z791⟩,⟨(R u71 Z1163 71),(R u51 Z2613 51),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u29 Z1509 29),(R u57 (R u29 Z3123 29) 57),(R u29 Z1509 29),(R u29 Z1509 29)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u29 Z1556 29),(R u121 Z3142 121),(R u1 Z15 1)⟩,⟨Z525,(R u36 Z2029 36),Z3430,Z525⟩,⟨(R u78 Z798 78),Z2335,(R u78 Z798 78),(R u78 Z798 78)⟩,⟨Z1184,(R u37 Z2703 37),Z1184,Z1184⟩⟩,⟨⟨(R u84 Z181 84),Z1588,Z3225,(R u84 Z181 84)⟩,⟨(R Z593 u74 74),(R u121 Z2106 121),Z3668,(R Z593 u74 74)⟩,⟨(R u50 Z883 50),(R u78 Z2371 78),(R u50 Z883 50),(R u50 Z883 50)⟩,⟨(R u120 (R u84 Z1227 84) 120),(R u120 Z2783 120),(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩⟩,⟨⟨(R u7 Z339 7),Z1641,Z3293,(R u7 Z339 7)⟩,⟨(R (R u78 (R Z704 u74 74) 78) u94 94),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3823,(R (R u78 (R Z704 u74 74) 78) u94 94)⟩,⟨(R u84 Z1017 84),Z2412,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R (R Z1366 u59 59) u155 155),(R u57 Z2924 57),(R (R Z1366 u59 59) u155 155),(R (R Z1366 u59 59) u155 155)⟩⟩,⟨⟨(R u65 Z424 65),(R u36 Z1819 36),Z3328,(R u65 Z424 65)⟩,⟨Z758,(R (R Z2275 u100 100) u124 124),(R (R Z4026 u26 26) u90 90),Z758⟩,⟨(R Z1098 u150 150),Z2472,(R Z1098 u150 150),(R Z1098 u150 150)⟩,⟨(R u29 Z1448 29),(R (R (R Z2998 u90 90) u114 114) u124 124),(R u29 Z1448 29),(R u29 Z1448 29)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z1560,(R (R (R Z3179 u58 58) u64 64) u190 190),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨Z535,Z2064,Z3496,Z535⟩,⟨Z802,Z2346,Z802,Z802⟩,⟨(R u84 Z1209 84),(R (R Z2722 u49 49) u181 181),(R u84 Z1209 84),(R u84 Z1209 84)⟩⟩,⟨⟨(R u78 Z287 78),(R Z1600 u93 93),(R (R (R Z3233 u59 59) u64 64) u191 191),(R u78 Z287 78)⟩,⟨(R Z598 u74 74),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3703,(R Z598 u74 74)⟩,⟨(R u51 Z932 51),Z2383,(R u51 Z932 51),(R u51 Z932 51)⟩,⟨(R u57 Z1250 57),(R u120 Z2795 120),(R u57 Z1250 57),(R u57 Z1250 57)⟩⟩,⟨⟨(R u7 Z343 7),(R Z1656 u94 94),Z3300,(R u7 Z343 7)⟩,⟨(R u7 Z714 7),(R Z2218 u99 99),Z3866,(R u7 Z714 7)⟩,⟨Z1053,Z2427,Z1053,Z1053⟩,⟨Z1389,(R u121 Z2930 121),Z1389,Z1389⟩⟩,⟨⟨(R (R Z461 u14 14) u26 26),(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),Z3382,(R (R Z461 u14 14) u26 26)⟩,⟨Z776,(R u37 Z2284 37),Z4042,Z776⟩,⟨(R Z1126 u94 94),Z2484,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R (R u29 Z1469 29) u157 157),(R u57 Z3106 57),(R (R u29 Z1469 29) u157 157),(R (R u29 Z1469 29) u157 157)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u29 Z1566 29),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u1 Z45 1)⟩,⟨Z547,(R u57 Z2076 57),Z3506,Z547⟩,⟨Z811,Z2358,Z811,Z811⟩,⟨(R u120 (R u84 Z1215 84) 120),(R u50 Z2760 50),(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩⟩,⟨⟨(R u7 Z314 7),Z1623,Z3257,(R u7 Z314 7)⟩,⟨(R u78 Z626 78),Z2164,Z3746,(R u78 Z626 78)⟩,⟨(R u84 Z948 84),Z2389,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u121 Z1276 121),(R u51 Z2824 51),(R u121 Z1276 121),(R u121 Z1276 121)⟩⟩,⟨⟨(R u71 Z368 71),(R u50 (R u36 Z1724 36) 50),Z3318,(R u71 Z368 71)⟩,⟨(R u71 Z739 71),(R Z2222 u99 99),Z3951,(R u71 Z739 71)⟩,⟨Z1077,Z2435,Z1077,Z1077⟩,⟨Z1393,(R u121 Z2934 121),Z1393,Z1393⟩⟩,⟨⟨Z497,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3388,Z497⟩,⟨(R u78 Z787 78),(R u37 Z2291 37),Z4077,(R u78 Z787 78)⟩,⟨(R u7 Z1146 7),(R (R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58) u178 178),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R u29 Z1473 29) u157 157),(R u57 Z3116 57),(R (R u29 Z1473 29) u157 157),(R (R u29 Z1473 29) u157 157)⟩⟩⟩,⟨⟨⟨Z152,Z1572,(R Z3208 u94 94),Z152⟩,⟨(R (R Z572 u44 44) u140 140),(R u121 Z2093 121),Z3661,(R (R Z572 u44 44) u140 140)⟩,⟨(R u65 Z843 65),Z2367,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u120 Z1223 120),(R u50 Z2772 50),(R u120 Z1223 120),(R u120 Z1223 120)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R Z1630 u64 64) u160 160),Z3261,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨(R u78 Z687 78),(R Z2168 u74 74),Z3757,(R u78 Z687 78)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R Z2404 u39 39),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1358,(R u120 (R u116 Z2886 116) 120),Z1358,Z1358⟩⟩,⟨⟨(R u1 Z396 1),(R u50 Z1729 50),Z3323,(R u1 Z396 1)⟩,⟨(R u71 Z746 71),Z2262,(R (R Z3999 u26 26) u90 90),(R u71 Z746 71)⟩,⟨Z1089,(R (R (R Z2460 u44 44) u64 64) u176 176),Z1089,Z1089⟩,⟨(R u60 Z1413 60),(R u121 Z2940 121),(R u60 Z1413 60),(R u60 Z1413 60)⟩⟩,⟨⟨Z512,(R u37 Z1913 37),Z3417,Z512⟩,⟨Z794,Z2325,Z794,Z794⟩,⟨(R u71 Z1169 71),(R (R (R (R u51 (R Z2615 u49 49) 51) u52 52) u59 59) u179 179),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1515,(R u57 (R u29 Z3124 29) 57),Z1515,Z1515⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R u29 Z1557 29),(R u121 Z3143 121),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,⟨Z526,(R u120 Z2051 120),Z3443,Z526⟩,⟨(R u78 Z799 78),Z2340,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1196,(R u37 Z2710 37),Z1196,Z1196⟩⟩,⟨⟨(R u84 Z184 84),Z1589,Z3226,(R u84 Z184 84)⟩,⟨(R Z595 u74 74),Z2117,Z3670,(R Z595 u74 74)⟩,⟨(R (R Z885 u20 20) u26 26),(R u78 Z2374 78),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨(R u120 Z1228 120),Z2788,(R u120 Z1228 120),(R u120 Z1228 120)⟩⟩,⟨⟨(R u7 Z340 7),(R Z1653 u94 94),Z3294,(R u7 Z340 7)⟩,⟨(R u7 Z707 7),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3824,(R u7 Z707 7)⟩,⟨Z1023,Z2414,Z1023,Z1023⟩,⟨(R (R Z1367 u59 59) u155 155),(R u57 Z2925 57),(R (R Z1367 u59 59) u155 155),(R (R Z1367 u59 59) u155 155)⟩⟩,⟨⟨(R Z436 u74 74),(R u36 Z1822 36),Z3352,(R Z436 u74 74)⟩,⟨Z764,Z2276,(R (R Z4027 u26 26) u90 90),Z764⟩,⟨(R Z1100 u150 150),Z2474,(R Z1100 u150 150),(R Z1100 u150 150)⟩,⟨(R u29 Z1449 29),(R u121 Z3037 121),(R u29 Z1449 29),(R u29 Z1449 29)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z1562,(R (R (R Z3180 u58 58) u64 64) u190 190),(R u1 Z41 1)⟩,⟨Z538,(R u57 Z2067 57),Z3500,Z538⟩,⟨Z803,(R Z2351 u14 14),Z803,Z803⟩,⟨Z1210,Z2748,Z1210,Z1210⟩⟩,⟨⟨(R u78 Z290 78),(R Z1603 u93 93),(R (R (R Z3234 u59 59) u64 64) u191 191),(R u78 Z290 78)⟩,⟨Z599,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3742,Z599⟩,⟨(R u51 Z935 51),Z2385,(R u51 Z935 51),(R u51 Z935 51)⟩,⟨(R u57 Z1251 57),Z2799,(R u57 Z1251 57),(R u57 Z1251 57)⟩⟩,⟨⟨(R u7 Z344 7),Z1657,(R u120 Z3304 120),(R u7 Z344 7)⟩,⟨(R u7 Z720 7),Z2219,Z3868,(R u7 Z720 7)⟩,⟨Z1056,(R Z2430 u103 103),Z1056,Z1056⟩,⟨Z1390,(R u121 Z2931 121),Z1390,Z1390⟩⟩,⟨⟨(R (R Z465 u14 14) u26 26),(R u37 Z1885 37),Z3384,(R (R Z465 u14 14) u26 26)⟩,⟨Z777,(R u37 Z2285 37),Z4048,Z777⟩,⟨(R Z1128 u94 94),Z2485,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R (R u29 Z1470 29) u157 157),(R u57 Z3110 57),(R (R u29 Z1470 29) u157 157),(R (R u29 Z1470 29) u157 157)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u29 Z1568 29),Z3205,(R u65 Z67 65)⟩,⟨(R (R Z568 u44 44) u140 140),(R u57 Z2080 57),Z3545,(R (R Z568 u44 44) u140 140)⟩,⟨(R u1 Z814 1),(R u78 Z2359 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u120 Z1217 120),Z2762,(R u120 Z1217 120),(R u120 Z1217 120)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R Z1627 u160 160),Z3258,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨(R u78 Z629 78),(R Z2165 u74 74),Z3752,(R u78 Z629 78)⟩,⟨(R u116 (R u84 Z1000 84) 116),Z2392,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R u121 Z1277 121),(R (R Z2830 u39 39) u56 56),(R u121 Z1277 121),(R u121 Z1277 121)⟩⟩,⟨⟨(R u71 Z369 71),(R u50 (R u36 Z1726 36) 50),Z3319,(R u71 Z369 71)⟩,⟨(R u71 Z740 71),Z2250,Z3952,(R u71 Z740 71)⟩,⟨Z1081,Z2439,Z1081,Z1081⟩,⟨Z1394,(R u121 Z2935 121),Z1394,Z1394⟩⟩,⟨⟨Z499,(R u37 Z1907 37),Z3390,Z499⟩,⟨(R u78 Z788 78),(R u101 Z2304 101),Z4132,(R u78 Z788 78)⟩,⟨(R u7 Z1148 7),(R (R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58) u178 178),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u29 Z1502 29),(R u57 Z3117 57),(R u29 Z1502 29),(R u29 Z1502 29)⟩⟩⟩,⟨⟨⟨(R u36 Z156 36),Z1584,(R Z3209 u94 94),(R u36 Z156 36)⟩,⟨Z577,(R u121 Z2096 121),Z3663,Z577⟩,⟨(R u65 Z845 65),(R u78 Z2368 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u120 Z1224 120),Z2773,(R u120 Z1224 120),(R u120 Z1224 120)⟩⟩,⟨⟨Z334,(R (R Z1631 u64 64) u160 160),Z3262,Z334⟩,⟨(R u78 Z693 78),(R Z2169 u74 74),Z3816,(R u78 Z693 78)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R Z2408 u39 39),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R (R Z1363 u59 59) u155 155),(R u120 Z2888 120),(R (R Z1363 u59 59) u155 155),(R (R Z1363 u59 59) u155 155)⟩⟩,⟨⟨(R u1 Z398 1),(R u50 Z1732 50),Z3324,(R u1 Z398 1)⟩,⟨(R u71 Z748 71),(R (R Z2270 u100 100) u124 124),(R (R Z4017 u26 26) u90 90),(R u71 Z748 71)⟩,⟨Z1091,(R (R (R Z2461 u44 44) u64 64) u176 176),Z1091,Z1091⟩,⟨(R u84 Z1425 84),(R u121 Z2941 121),(R u84 Z1425 84),(R u84 Z1425 84)⟩⟩,⟨⟨(R Z515 u3 3),(R u101 Z1936 101),Z3424,(R Z515 u3 3)⟩,⟨(R u78 Z795 78),Z2329,(R u78 Z795 78),(R u78 Z795 78)⟩,⟨(R u71 Z1172 71),(R (R (R (R u51 (R Z2616 u49 49) 51) u52 52) u59 59) u179 179),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1553,(R u121 Z3132 121),Z1553,Z1553⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2287635 ok2287635)
