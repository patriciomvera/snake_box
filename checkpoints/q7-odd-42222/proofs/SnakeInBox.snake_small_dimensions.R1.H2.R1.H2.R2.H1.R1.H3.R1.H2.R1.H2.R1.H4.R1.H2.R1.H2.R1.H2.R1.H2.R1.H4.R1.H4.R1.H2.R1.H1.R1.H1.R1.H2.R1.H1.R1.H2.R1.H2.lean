import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2369179 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 13087752250) (lf 155653) (lf 155653)) (lf 125906229436579) (lf 745551) (lf 1153054011731607728)) (node (node (lf 385041) (lf 16913186940) (lf 385041) (lf 385041)) (lf 130304007577771) (lf 972894631594852500) (lf 3293463)) (node (lf 7822230220957683957892) (lf 101167217803412) (lf 9298167940976408625308) (lf 3309929)) (node (lf 10805829787) (lf 12819325103) (lf 925737) (lf 15436283928))) (node (node (node (lf 2483134469) (lf 125357211287616) (lf 2483134469) (lf 2483134469)) (lf 11342766243) (lf 7315628109) (lf 17248936159)) (node (lf 1140957193) (lf 11879702695) (lf 123709622509721) (lf 3326251)) (node (lf 1261025489527685140) (lf 12416524441) (lf 123710025212121) (lf 3416479)) (node (lf 53330676293661) (lf 1153027620231119024) (lf 68727060930661) (lf 15436316700))) (node (node (node (lf 1237127) (lf 16107724912) (lf 1237127) (lf 1237127)) (lf 6789194545579406164104) (lf 1695943) (lf 141304224686305)) (node (lf 14161191059) (lf 62126769446929) (lf 14698569883) (lf 3326271)) (node (lf 87421711769747) (lf 35738222026797) (lf 15772475619) (lf 12886007872)) (node (lf 123708011454621) (lf 112713432342661) (lf 139104396091565) (lf 15436415016))) (node (node (node (lf 110511187435657) (lf 15302516836) (lf 110511187435657) (lf 110511187435657)) (lf 129205167022243) (lf 14698586323) (lf 3178761)) (node (lf 86321931657363) (lf 132503030800529) (lf 121510733455517) (lf 3342667)) (node (lf 121506572230805) (lf 68723570810909) (lf 1062975421309026468) (lf 1884295)) (node (lf 15235113123) (lf 1646665) (lf 132507192058031) (lf 131952938975276)))) (node (node (node (node (lf 1204357) (lf 14362820666) (lf 1204357) (lf 1204357)) (lf 99517145063557) (lf 1679555) (lf 2072701)) (node (node (lf 385055) (lf 138553498501216) (lf 385055) (lf 385055)) (lf 97318390243469) (lf 119311441649815) (lf 3490073)) (node (lf 87421443301523) (lf 12819161239) (lf 15101321431) (lf 3162479)) (node (lf 10671579287) (lf 1581121) (lf 1630363545496281130) (lf 94568469331996))) (node (node (node (lf 13221568645) (lf 1597519) (lf 13221568645) (lf 13221568645)) (lf 15503515811) (lf 15906513101) (lf 17181819102)) (node (lf 14026940557) (lf 12819226795) (lf 119311307448473) (lf 3309873)) (node (lf 101715631349911) (lf 864792845361676440) (lf 123710025179297) (lf 3383707)) (node (lf 53330676293649) (lf 565315) (lf 68726792233005) (lf 98967321215016))) (node (node (node (lf 22541666164741) (lf 14362935368) (lf 22541666164741) (lf 22541666164741)) (lf 828759099802173576) (lf 101553901283135817486237712) (lf 3195139)) (node (lf 1220629) (lf 132503030849709) (lf 68725987057755) (lf 3440961)) (node (lf 120407060603027) (lf 33539064504349) (lf 1876069) (lf 13422878792)) (node (lf 123708011454609) (lf 125908377247941) (lf 130307497500845) (lf 102266124582956))) (node (node (node (lf 7379382255801213173892) (lf 16107823216) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1053944579064422562) (lf 14698569875) (lf 3326221)) (node (lf 117110136283283) (lf 8855301943827497320592) (lf 123709890928797) (lf 3424597)) (node (lf 720662262378037388) (lf 35738356244511) (lf 131407143297191) (lf 92369177608216)) (node (lf 29139809902627) (lf 114912455614661) (lf 16040943791) (lf 13087703092)))) (node (node (node (node (lf 1335431) (lf 131953878499386) (lf 1335431) (lf 1335431)) (lf 125906229502117) (lf 1794243) (lf 1711436585126035516)) (node (node (lf 1187975) (lf 16108011632) (lf 1187975) (lf 1187975)) (lf 8707655931444491223180) (lf 999917878962176150) (lf 3440925)) (node (lf 10671546515) (lf 12349390998) (lf 14967070879) (lf 3408241)) (node (lf 14966579351) (lf 1441187619047702560) (lf 16040943843) (lf 13087506460))) (node (node (node (lf 13221666949) (lf 1753283) (lf 13221666949) (lf 13221666949)) (lf 2751782921) (lf 15906611405) (lf 140753462083774)) (node (lf 11879587985) (lf 16040583343) (lf 6241869851) (lf 3424565)) (node (lf 7969714099905612644488) (lf 1414164371881811994) (lf 8302034753247350751392) (lf 11274616839)) (node (lf 106113677910169) (lf 1859779) (lf 132507057873069) (lf 13087604776))) (node (node (node (lf 79791760605864921497911300) (lf 131954818023496) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 58827831877675) (lf 123709085556881) (lf 3293443)) (node (lf 46732801122323) (lf 106114751766697) (lf 53332555767837) (lf 3178821)) (node (lf 981886983952621714) (lf 35738221977645) (lf 1603340847750348836) (lf 14228185172)) (node (lf 8265006124671490523280) (lf 8412670172896167502018) (lf 9298240007368015970476) (lf 109962706092076))) (node (node (node (lf 86321394720901) (lf 125358553464916) (lf 86321394720901) (lf 86321394720901)) (lf 59926672416805) (lf 186923151433748) (lf 3260687)) (node (lf 117108257235077) (lf 169328817643540) (lf 139103053717709) (lf 3162463)) (node (lf 990879889489035404) (lf 12953575599) (lf 130857387475110) (lf 105563317338136)) (node (lf 29139809902597) (lf 972891882211819716) (lf 7584194609) (lf 116560312827956)))) (node (node (node (node (lf 873787397950718084) (lf 13893107776) (lf 873787397950718084) (lf 873787397950718084)) (lf 8412490009117514285188) (lf 5436448837) (lf 17181941996)) (node (lf 1433735) (lf 3288719403) (lf 123709622509781) (lf 3424547)) (node (lf 1253401) (lf 12416622761) (lf 1585320401457348688) (lf 3187075)) (node (lf 53328528793625) (lf 106115288670369) (lf 1941613) (lf 116558702215196))) (node (node (node (lf 73735) (lf 15302418532) (lf 73735) (lf 73735)) (lf 101716705222823) (lf 663631) (lf 17249050817)) (node (lf 1812127763) (lf 35737416605713) (lf 14832853203) (lf 3359035)) (node (lf 7969822190145161560200) (lf 12752216234) (lf 9445746396616225063072) (lf 12080021511)) (node (lf 106113677893785) (lf 55531042021381) (lf 139104396091621) (lf 116559507521576))) (node (node (node (lf 92919001325701) (lf 1753167) (lf 92919001325701) (lf 92919001325701)) (lf 102815948431523) (lf 132505178546321) (lf 3416479)) (node (lf 46730922074117) (lf 132504104607917) (lf 123709890978005) (lf 3162443)) (node (lf 85837127663781805736280076) (lf 68723839311917) (lf 129757741859012) (lf 15033491552)) (node (lf 11208532131) (lf 127008023060679) (lf 132507192090855) (lf 14362705964))) (node (node (node (lf 95118293049477) (lf 15034138720) (lf 95118293049477) (lf 95118293049477)) (lf 90673421238057828838834188) (lf 121510330785941) (lf 3162391)) (node (lf 117110136348821) (lf 12349513892) (lf 9298167940976811344076) (lf 3440993)) (node (lf 4228112411) (lf 12953575583) (lf 827465) (lf 116558433779736)) (node (lf 99517145063587) (lf 972891882211819656) (lf 1153054011731837136) (lf 15436513332))))) (node (node (node (node (node (lf 286739) (lf 109963645616186) (lf 286739) (lf 286739)) (lf 99517413531813) (lf 876623) (lf 1153054011597390000)) (node (node (lf 647185) (lf 125359358771296) (lf 647185) (lf 647185)) (lf 95119232770189) (lf 990909030104334484) (lf 3375385)) (node (lf 1237015) (lf 12819308711) (lf 1826911) (lf 3359083)) (node (lf 10805829783) (lf 12819325087) (lf 598057) (lf 131951596797976))) (node (node (node (lf 4630814725) (lf 15436611648) (lf 4630814725) (lf 4630814725)) (lf 127004935774371) (lf 7315496973) (lf 17248936127)) (node (lf 3288473609) (lf 12819243183) (lf 119311441666201) (lf 3391789)) (node (lf 1261021641035644936) (lf 106115288703145) (lf 123710025212113) (lf 3441021)) (node (lf 35736342700049) (lf 1153027620231119008) (lf 68727060930605) (lf 131951865233436))) (node (node (node (lf 1368199) (lf 16913031292) (lf 1368199) (lf 1368199)) (lf 828759099802173604) (lf 1827023) (lf 1157563658807279808)) (node (lf 10403111059) (lf 91882494582086001678942224) (lf 999920078253867162) (lf 3350935)) (node (lf 102815008792731) (lf 35738222026781) (lf 15504007331) (lf 548871)) (node (lf 106113677861009) (lf 125908377215173) (lf 132507057627309) (lf 131952670539816))) (node (node (node (lf 110512261177481) (lf 1884239) (lf 110512261177481) (lf 110512261177481)) (lf 837765199746654370) (lf 14295916691) (lf 3326217)) (node (lf 99516071190675) (lf 132504104607889) (lf 139103053766813) (lf 3178833)) (node (lf 121506572230797) (lf 68723570745373) (lf 129757741613220) (lf 16107044871)) (node (lf 1017906985415508131) (lf 5436416069) (lf 16175194287) (lf 138550008840236)))) (node (node (node (node (lf 1335429) (lf 123157785346106) (lf 1335429) (lf 1335429)) (lf 125906229469349) (lf 1794253) (lf 208915598770268)) (node (node (lf 647199) (lf 15436906596) (lf 647199) (lf 647199)) (lf 130303739076749) (lf 118211661586583) (lf 3522841)) (node (lf 10268893331) (lf 104465954029718) (lf 123710025162911) (lf 3211631)) (node (lf 12819095707) (lf 35738356162593) (lf 16040960235) (lf 98966515908636))) (node (node (node (lf 11074117765) (lf 14227767363) (lf 11074117765) (lf 11074117765)) (lf 15503581351) (lf 14832738501) (lf 17181819070)) (node (lf 10805715081) (lf 16040452267) (lf 123709622395033) (lf 3326257)) (node (lf 119307817394327) (lf 1531963) (lf 141302345474209) (lf 10201653272)) (node (lf 88521357631641) (lf 1614019) (lf 110016382146554406048989228) (lf 102265856147496))) (node (node (node (lf 22541666230281) (lf 123158724870216) (lf 22541666230281) (lf 22541666230281)) (lf 828759099802157192) (lf 132505178579145) (lf 3227907)) (node (lf 15944596496403) (lf 106114751783081) (lf 68725718605909) (lf 3506497)) (node (lf 120409073885339) (lf 68723570860085) (lf 7315693637) (lf 1105999)) (node (lf 7084274890716363292816) (lf 117111747289221) (lf 139104127393965) (lf 105564659515436))) (node (node (node (lf 7379454317793297612932) (lf 16913129596) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 1417261) (lf 8043744303020015894674) (lf 3162383)) (node (lf 86321931657349) (lf 8855301943827363070096) (lf 139103322218701) (lf 3490133)) (node (lf 990879889489084564) (lf 1432179320012783646) (lf 130857387704518) (lf 94568200896536)) (node (lf 55528894275619) (lf 119310502125765) (lf 16040911023) (lf 109963242962996)))) (node (node (node (node (lf 1335443) (lf 138550948364346) (lf 1335443) (lf 1335443)) (lf 125905692565637) (lf 1925315) (lf 1711436585126035516)) (node (node (lf 1302673) (lf 16913318012) (lf 1302673) (lf 1302673)) (lf 1062946280693907596) (lf 972895731106496662) (lf 3490077)) (node (lf 14429642899) (lf 104465954029718) (lf 14967038111) (lf 3482023)) (node (lf 14966841503) (lf 11806208975238779502624) (lf 16040943787) (lf 109961632350236))) (node (node (node (lf 13221798021) (lf 15033172035) (lf 13221798021) (lf 13221798021)) (lf 3288670245) (lf 14832738445) (lf 15973728446)) (node (lf 14027071633) (lf 1450033) (lf 6376087579) (lf 3473717)) (node (lf 7969822190145161576596) (lf 1414163272302936090) (lf 9445746397716005191840) (lf 11275395112)) (node (lf 123705863954585) (lf 1613893) (lf 139104127639781) (lf 109962437656616))) (node (node (node (lf 84122371432581) (lf 138551887888456) (lf 84122371432581) (lf 84122371432581)) (lf 58827831861283) (lf 132505178579089) (lf 3318163)) (node (lf 29139004497941) (lf 97318390276241) (lf 68725987057693) (lf 3195205)) (node (lf 1286173) (lf 35738221977629) (lf 130307497681061) (lf 1753095)) (node (lf 1335331) (lf 7822338331541218279556) (lf 9298226494919463764140) (lf 11543371820))) (node (node (node (lf 95117487743109) (lf 15436775508) (lf 95117487743109) (lf 95117487743109)) (lf 90671650296583557193433100) (lf 186922681532436) (lf 3293455)) (node (lf 117110136316053) (lf 169328347742228) (lf 121510330736797) (lf 3277151)) (node (lf 1302559) (lf 12953575583) (lf 1071983720075411622) (lf 13087473688)) (node (lf 55528894308389) (lf 7969930299079227113608) (lf 7583965233) (lf 14362771508)))) (node (node (node (node (lf 1409359877) (lf 116561118134336) (lf 1409359877) (lf 1409359877)) (lf 8412526037914533249156) (lf 6241755205) (lf 17181941980)) (node (lf 1433759) (lf 4228259887) (lf 119311441764553) (lf 3506467)) (node (lf 13745439023113) (lf 12416622745) (lf 1585320401457348640) (lf 3219847)) (node (lf 53330676293663) (lf 141300197695665) (lf 68727060930667) (lf 14362574876))) (node (node (node (lf 188423) (lf 1884227) (lf 188423) (lf 188423)) (lf 97318121824393) (lf 778319) (lf 17248952545)) (node (lf 1234000593027235859) (lf 62126769446957) (lf 14832853147) (lf 3211583)) (node (lf 1269787) (lf 12752216218) (lf 15504023779) (lf 12080701492)) (node (lf 123705863938201) (lf 97926681079912863791333380) (lf 132507057823949) (lf 14362673192))) (node (node (node (lf 110511187370117) (lf 1753295) (lf 110511187370117) (lf 110511187370117)) (lf 129204227498147) (lf 132506252353681) (lf 3449251)) (node (lf 46732801155093) (lf 132503030833297) (lf 139103322218715) (lf 3195211)) (node (lf 88521223397525) (lf 68723839311901) (lf 129757741858980) (lf 15301640199)) (node (lf 11476967587) (lf 7896134315035445444742) (lf 16175194347) (lf 123156845821996))) (node (node (node (lf 112711552966797) (lf 15302574180) (lf 112711552966797) (lf 112711552966797)) (lf 90673421238059478307602444) (lf 121510599237829) (lf 3211543)) (node (lf 117110136283269) (lf 12349513876) (lf 8265136760400524181660) (lf 3490145)) (node (lf 4228112407) (lf 12819325103) (lf 827433) (lf 14362542104)) (node (lf 125905424130211) (lf 972891882211803272) (lf 1153054011731837104) (lf 131953475846196))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 13893058618) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 95119098552453) (lf 12175328519692063703106) (lf 1859795)) (node (node (lf 253959) (lf 15436873824) (lf 253959) (lf 253959)) (lf 130303739125925) (lf 990910679573102740) (lf 3408153)) (node (lf 17044108140563) (lf 12819308695) (lf 1576312102422429726) (lf 3244397)) (node (lf 12819112095) (lf 1564847) (lf 1621357445216010280) (lf 138548666662936))) (node (node (node (lf 10000343173) (lf 131954281152576) (lf 10000343173) (lf 10000343173)) (lf 11745435815) (lf 14027432133) (lf 17248805055)) (node (lf 5436219409) (lf 16040468655) (lf 123709622493385) (lf 3522861)) (node (lf 1261025489527685128) (lf 101716973658265) (lf 141302345490653) (lf 3506557)) (node (lf 53328528744465) (lf 1153027620231053472) (lf 68726792429645) (lf 138548935098396))) (node (node (node (lf 1630343) (lf 13422420040) (lf 1630343) (lf 1630343)) (lf 792726454291169416) (lf 1958095) (lf 3162371)) (node (lf 14161240211) (lf 97318524526761) (lf 1810525) (lf 3375425)) (node (lf 120407194837147) (lf 68723839311931) (lf 15772442787) (lf 1597447)) (node (lf 123705863905425) (lf 117111478853765) (lf 139104127590605) (lf 138549740404776))) (node (node (node (lf 110512261243017) (lf 1884367) (lf 110512261243017) (lf 110512261243017)) (lf 1053937981860438178) (lf 14698602707) (lf 3178765)) (node (lf 117108257235091) (lf 7084346957107568115856) (lf 123709890928845) (lf 3211601)) (node (lf 121506840682645) (lf 1564735) (lf 131407143526599) (lf 16107233392)) (node (lf 1351717) (lf 4899512329) (lf 16040943847) (lf 102266661453876)))) (node (node (node (node (lf 1597573) (lf 125356808634426) (lf 1597573) (lf 1597573)) (lf 125905424130181) (lf 1925325) (lf 208915598770236)) (node (node (lf 647215) (lf 131956697071716) (lf 647215) (lf 647215)) (lf 792728653582860428) (lf 122609976533143) (lf 3195163)) (node (lf 10671562903) (lf 12752191654) (lf 15101321375) (lf 3285391)) (node (lf 14966579355) (lf 11806208975238779502624) (lf 15906726115) (lf 102265050841116))) (node (node (node (lf 13221601413) (lf 14228676692) (lf 13221601413) (lf 13221601413)) (lf 8486285992611741450374) (lf 15906480325) (lf 17181687998)) (node (lf 11879456905) (lf 12819226791) (lf 1008925627905540248) (lf 3375413)) (node (lf 119309428072601) (lf 33539064422427) (lf 141302345441441) (lf 10469212167)) (node (lf 106113677910173) (lf 1630403) (lf 132507057873125) (lf 105564391079976))) (node (node (node (lf 40133852274697) (lf 125357748158536) (lf 40133852274697) (lf 40133852274697)) (lf 1400875) (lf 114912724066449) (lf 3252619)) (node (lf 29138736029715) (lf 132503030849705) (lf 53332555767885) (lf 3522881)) (node (lf 837756402579759250) (lf 68723570860077) (lf 7315693605) (lf 1695879)) (node (lf 8265006124671624773784) (lf 125907840311429) (lf 9298240007368016167084) (lf 11543273516))) (node (node (node (lf 1155085) (lf 14363033684) (lf 1155085) (lf 1155085)) (lf 26941055131661) (lf 1744981) (lf 3211535)) (node (lf 99516339658901) (lf 1482805) (lf 123709890863261) (lf 3539285)) (node (lf 990879889489084556) (lf 12953575611) (lf 130857387704486) (lf 98966247473176)) (node (lf 29140078370853) (lf 110514274869385) (lf 8855513644349823500462) (lf 12080242740)))) (node (node (node (node (lf 1597587) (lf 13087801408) (lf 1597587) (lf 1597587)) (lf 125906229436549) (lf 1925339) (lf 141304224653533)) (node (node (lf 1433745) (lf 138554572243056) (lf 1433745) (lf 1433745)) (lf 1062946280693858444) (lf 999917878962077846) (lf 3522845)) (node (lf 14429708439) (lf 12752044182) (lf 8265145767599913156766) (lf 3252619)) (node (lf 1318945) (lf 1441187619047604256) (lf 15772442795) (lf 10469629980))) (node (node (node (lf 7231862348606289805445) (lf 15033983072) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 2751766537) (lf 15906480269) (lf 17249050865)) (node (lf 14027202705) (lf 35737416622121) (lf 1558297154291458074) (lf 3506485)) (node (lf 7969822186296669536392) (lf 105015911211163) (lf 9445746397716005126304) (lf 11543085063)) (node (lf 123708011454623) (lf 55531042054213) (lf 130307900350637) (lf 11274936360))) (node (node (node (lf 92918464454789) (lf 14227767375) (lf 92918464454789) (lf 92918464454789)) (lf 10994736874783114616866) (lf 132506252353737) (lf 3326211)) (node (lf 46731190542357) (lf 132503030833321) (lf 68725718556749) (lf 3227973)) (node (lf 85835946946058649289785356) (lf 68723839311925) (lf 125909316706469) (lf 1753223)) (node (lf 2885984291) (lf 8412634141899923931268) (lf 9298240007367613317292) (lf 13892943916))) (node (node (node (lf 95118293082253) (lf 131955623329876) (lf 95118293082253) (lf 95118293082253)) (lf 90673421238059478307651620) (lf 1531274456545656852) (lf 3326223)) (node (lf 99516339626117) (lf 1387141674136010772) (lf 139103053717661) (lf 3318163)) (node (lf 2214846487) (lf 1581247) (lf 925797) (lf 109961363914776)) (node (lf 55528894341157) (lf 936859236700815496) (lf 13577312605488510795824) (lf 123157382692916)))) (node (node (node (node (lf 2483101701) (lf 14362869824) (lf 2483101701) (lf 2483101701)) (lf 8412526040113556504708) (lf 7315497029) (lf 16980476124)) (node (lf 927837191354318982) (lf 4228243499) (lf 119311441764505) (lf 3309863)) (node (lf 18143619768329) (lf 12953526441) (lf 1585320401457250336) (lf 3375485)) (node (lf 35736342732825) (lf 141300197630113) (lf 68726792478821) (lf 123155772080156))) (node (node (node (lf 319495) (lf 1884355) (lf 319495) (lf 319495)) (lf 101716168335497) (lf 909391) (lf 17248952513)) (node (lf 10134659219) (lf 35737416572945) (lf 14967070931) (lf 3277119)) (node (lf 50031738724379) (lf 12550750362) (lf 15772459235) (lf 12483354682)) (node (lf 106113677893777) (lf 117111747322053) (lf 132507057823917) (lf 123156577386536))) (node (node (node (lf 110512261111941) (lf 15033172047) (lf 110512261111941) (lf 110512261111941)) (lf 129205167038635) (lf 8265082710607389065360) (lf 3514795)) (node (lf 46732801187861) (lf 106114751733905) (lf 123709890977949) (lf 3244363)) (node (lf 121506840682651) (lf 33538661785629) (lf 1062975421309026468) (lf 15301927012)) (node (lf 15235063971) (lf 8486430125394151096454) (lf 132507192090799) (lf 125355869110316))) (node (node (node (lf 918828891648401540) (lf 1884374) (lf 918828891648401540) (lf 918828891648401540)) (lf 97318390292645) (lf 990910679573217476) (lf 3227927)) (node (lf 6641530511650192507012) (lf 101167217803412) (lf 9298167940976811344028) (lf 3514795)) (node (lf 6375596055) (lf 12819325087) (lf 6778593321) (lf 123155503644696)) (node (lf 99517413499043) (lf 647245) (lf 1085498367919390896) (lf 138550545711156))))) (node (node (node (node (node (lf 1106053) (lf 116560715481146) (lf 1106053) (lf 1106053)) (lf 125905692598437) (lf 1695949) (lf 1851602)) (node (node (lf 385031) (lf 131956428636256) (lf 385031) (lf 385031)) (lf 130303739125901) (lf 119311441748167) (lf 3424537)) (node (lf 1252017190627065862) (lf 12416508055) (lf 15101321435) (lf 3309933)) (node (lf 14966595743) (lf 1564831) (lf 7315742763) (lf 92369446043676))) (node (node (node (lf 11074084997) (lf 138551351017536) (lf 11074084997) (lf 11074084997)) (lf 15503532199) (lf 14832771277) (lf 16040845503)) (node (lf 10805715085) (lf 11745452199) (lf 123709622493337) (lf 3178801)) (node (lf 1261025489527668744) (lf 106115288604825) (lf 123710025212065) (lf 3539325)) (node (lf 53330676293657) (lf 9445602264933327044768) (lf 68726792429613) (lf 94569274638376))) (node (node (node (lf 1122313) (lf 116561655005256) (lf 1122313) (lf 1122313)) (lf 828755251310133384) (lf 1712209) (lf 3187075)) (node (lf 945840594210685075) (lf 106114751783085) (lf 53332555817045) (lf 3408193)) (node (lf 102814874558611) (lf 33539064504365) (lf 8634112179769926238370) (lf 1597575)) (node (lf 123708011454617) (lf 125907571875973) (lf 139104127590573) (lf 98967589650476))) (node (node (node (lf 6198790635083801870468) (lf 16107044943) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1053944579064430763) (lf 14430134419) (lf 3195149)) (node (lf 99516339626131) (lf 8855301943827497320616) (lf 139103322218709) (lf 3391829)) (node (lf 121506840682637) (lf 35738356244527) (lf 131407143526567) (lf 16912539772)) (node (lf 24741763391523) (lf 5436416009) (lf 131407411994799) (lf 105565196386356)))) (node (node (node (node (lf 1204359) (lf 15436562490) (lf 1204359) (lf 1204359)) (lf 99517413499013) (lf 1794255) (lf 208915598639164)) (node (node (lf 9961593105864873607174) (lf 138553766936676) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1062946280693907620) (lf 999917878962176198) (lf 3391773)) (node (lf 14429659287) (lf 12752191638) (lf 14967070935) (lf 3309935)) (node (lf 12819095703) (lf 1441187619047702576) (lf 15906726059) (lf 105563585773596))) (node (node (node (lf 11074183301) (lf 1753155) (lf 11074183301) (lf 11074183301)) (lf 1384489) (lf 13758931085) (lf 140753462083774)) (node (lf 14026940553) (lf 16040452263) (lf 1008925627771322520) (lf 3391797)) (node (lf 6789122479188201341064) (lf 1414164371881812010) (lf 9445746397716005191888) (lf 10470088732)) (node (lf 123705863954589) (lf 1728707) (lf 139104396091627) (lf 11274838056))) (node (node (node (lf 40134926082057) (lf 15436677192) (lf 40134926082057) (lf 40134926082057)) (lf 32438613270563) (lf 132506252353741) (lf 3260675)) (node (lf 46730922074131) (lf 132504104607919) (lf 68725987057749) (lf 3547567)) (node (lf 981871590655615122) (lf 68723570860061) (lf 6778560549) (lf 14227767303)) (node (lf 8265006124671624741008) (lf 125908377182341) (lf 8855504637150434525356) (lf 13087637548))) (node (node (node (lf 9887797112474236461060) (lf 123159530176596) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 59926403964965) (lf 186923151433796) (lf 3244303)) (node (lf 99516071190661) (lf 169328817643556) (lf 139103322218653) (lf 3490139)) (node (lf 990878240020267148) (lf 12953575611) (lf 127008761233574) (lf 102264782405656)) (node (lf 55528357437477) (lf 119311039013063) (lf 1974385) (lf 13893009460)))) (node (node (node (node (lf 1597603) (lf 109964048269376) (lf 1597603) (lf 1597603)) (lf 6641602578041397330052) (lf 1053962173398220994) (lf 140754468831452)) (node (lf 1302663) (lf 1433647) (lf 999917328870719638) (lf 3359011)) (node (lf 7895918115861830975622) (lf 12953526453) (lf 1843297) (lf 3449251)) (node (lf 35736342749209) (lf 1441187618913386528) (lf 1071986469458690218) (lf 13892812828))) (node (node (node (lf 1105927) (lf 15301640259) (lf 1105927) (lf 1105927)) (lf 3288670217) (lf 8707854109071898083468) (lf 17249050849)) (node (lf 7674638256168252833928) (lf 35737416605737) (lf 14967087323) (lf 3522869)) (node (lf 7969822190145161576584) (lf 104466155389082) (lf 9445746397715736690848) (lf 11543830572)) (node (lf 88521223381137) (lf 46734143692805) (lf 139104127639725) (lf 13892911144))) (node (node (node (lf 110510650499205) (lf 14228774996) (lf 110510650499205) (lf 110510650499205)) (lf 102816082665643) (lf 123709085524113) (lf 3350935)) (node (lf 29138736029701) (lf 106114751766673) (lf 68725718556701) (lf 3342661)) (node (lf 85837127663781805736280084) (lf 35738221912093) (lf 130307497435301) (lf 15033171975)) (node (lf 1306066984232058915) (lf 8412670170696942895236) (lf 1648379043718479918) (lf 116559775957036))) (node (node (node (lf 112710479126669) (lf 138552693194836) (lf 112710479126669) (lf 112710479126669)) (lf 90673421238059478307651596) (lf 121510599237843) (lf 3391763)) (node (lf 117108525670533) (lf 1387141674136010772) (lf 139103053652125) (lf 3408225)) (node (lf 2080595991) (lf 12953575599) (lf 7584129065) (lf 13892780056)) (node (lf 95119098552483) (lf 972888033719779464) (lf 141303419363537) (lf 125356405981236)))) (node (node (node (node (lf 4630585349) (lf 123158187999296) (lf 4630585349) (lf 4630585349)) (lf 1324083581899038726) (lf 5167947789) (lf 140754468831452)) (node (lf 1187857) (lf 11879702699) (lf 123709622509769) (lf 3326247)) (node (lf 10330320810210796666888) (lf 12953526425) (lf 1585320401323032608) (lf 3391869)) (node (lf 53328528777241) (lf 869299194036617376) (lf 68726792478765) (lf 125354795368476))) (node (node (node (lf 1122439) (lf 16107044931) (lf 1122439) (lf 1122439)) (lf 97318121808009) (lf 1712335) (lf 17248821441)) (node (lf 10403094675) (lf 62126769446953) (lf 14967070875) (lf 3309887)) (node (lf 10404368998033204142098) (lf 35738222026805) (lf 15369789603) (lf 12885426183)) (node (lf 123705863938193) (lf 125907840344261) (lf 139104396091597) (lf 125355600674856))) (node (node (node (lf 92919001391241) (lf 15301640271) (lf 92919001391241) (lf 92919001391241)) (lf 102816082649251) (lf 14430150867) (lf 3547567)) (node (lf 46732801122309) (lf 132504104607913) (lf 139103053766869) (lf 3293515)) (node (lf 86322065875085) (lf 68723570810925) (lf 125909249589412) (lf 1884167)) (node (lf 11476983971) (lf 8486466157489704943750) (lf 16175194343) (lf 15436447788))) (node (node (node (lf 253969) (lf 16107880560) (lf 253969) (lf 253969)) (lf 97318390292621) (lf 990910679573217428) (lf 3277079)) (node (lf 7822230218758660702340) (lf 12148048020) (lf 9298154428528259072156) (lf 3457381)) (node (lf 6375858207) (lf 1564859) (lf 925769) (lf 125354526933016)) (node (lf 125905692565667) (lf 745549) (lf 9445818464107209818288) (lf 105565599039546))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x224244bc2bb071d 0x11f244cc88b0aea 0x104c00c489b8786 0x227611382488827) (w 0x27244fc1c10749 0x1a9a450c1bf035e 0x1aba353c66b0e32 0xb8430048a38e42)) (q (w 0x196c35848a588b6 0x22a620a84fe914f 0x101432587150db9 0x1c8437348ab800a) (w 0x105a457c6c7115b 0x1b32458c4df09e2 0x1c4c37f46cd8cbe 0x193432546b38d66))) (q (q (w 0x1c6c336464b800a 0x1936002808f0c92 0x151a37fc7170d91 0x4c10c471383ba) (w 0x2bc30148b38012 0x14d245ac2e10496 0x82c45a48b788b6 0x22e6390871e916b)) (q (w 0x22f630788bb8d8e 0x22ec1c848bf8722 0x22fe0d388be9183 0xa5414981db04d1) (w 0x231632e86ea9187 0xbba463c8a70e45 0x22bc23848c983e6 0x16f4108855a915f)))) (q (q (q (w 0x6d40e4809c9197 0x233e0f682ee919b 0x195e04786570ce9 0xbfa33ac0750529) (w 0x50c19d48d181f2 0x19ac38c866091a7 0x272330c08f00a2 0x135c30748d5838a)) (q (w 0x236646286b491af 0x1ba4177854f08dd 0x183c391865b0d62 0x1abc39086848a9f) (w 0x236e22f848e8d5f 0x105a46ec65f0d6d 0x15b246fc4ed09ba 0x68428d48e18a76))) (q (q (w 0x3a417d48e389a2 0x239e22f849291cb 0x1c7e38f87210ded 0x1bf437d48e98a36) (w 0x23ae28d86cb0df7 0x186a476c8bb072d 0x16dc45848ef89ea 0x11fa458c6190c36)) (q (w 0x63c08b48f189d2 0x1b6a479c30d0622 0x23c202866d0e36 0x23de0c6814e91eb) (w 0x180233cc7190cf1 0x1cf400c48f985be 0x118c06348019002 0x23f6072801891f7))))) (q (q (q (q (w 0x27247fc4550a71 0x62480c75110ae 0x39409a482d905a 0x228c36340e58952) (w 0x241610382449207 0xbea483c5c70c31 0x1c84351490981c6 0x19ec38d868c8d47)) (q (w 0x14fc47e84808cf7 0x194c340468d8c0a 0x1a06230847e8ca7 0xcea47ec5c10c31) (w 0x7e417c490b86de 0x1a5632f8694921b 0x243e16582250491 0xa8c488c1850139))) (q (q (w 0x245637e87249227 0x245e00c82210615 0x246611283710625 0x18aa48dc375073d) (w 0x884188491d86ea 0x24861e1855e923f 0x124a2b4c5690c65 0x177c315492387b2)) (q (w 0x249e1138246924b 0x24a63c083d90ef5 0x24ae216842b0c2d 0x24b616a85c10c05) (w 0xbe2347c7210d1d 0xf643dd492f83fa 0x171c2ad49318f82 0xbfa49ac2111267)))) (q (q (q (w 0x14ec2ac493783fa 0x24ee48183969273 0x92a49ec2a90139 0xd543f1493f840e) (w 0xd543c2494186a2 0x251646c84729287 0x92a4a3c2250139 0x2724a4c24903b2)) (q (w 0x1f224a5c37706f2 0x22c24a6c351067e 0x1e743d287890c6e 0x115425585389163) (w 0x2546302847e929f 0x24f24a9c37f061d 0x61619d833d030a 0xcf249ec1bb0261))) (q (q (w 0x7dc120495584b2 0x25660a1809c92af 0x18dc4adc5090c59 0xe041c1809c92bb) (w 0x196437384728707 0xbf24afc3970d8e 0xd643ed49618416 0xd0440949639112)) (q (w 0x197632e869292cb 0xce2349c50d0c59 0x1b6c202496786f6 0x25a629f855a8db7) (w 0x15624b5c6390c31 0x95c4ac496d8786 0x259e12b896692b3 0x25be0a1837d0675)))))) (q (q (q (q (q (w 0x24f24b8c967013a 0x1c5c374493d8956 0x207a4bac72312e7 0x18024bbc1b90376) (w 0xbc24bcc5e3059a 0x24c0e8497b81b6 0x1c5c39141cd839a 0xcec25f863283a3)) (q (w 0x25fe19f82ee92fb 0x10124c0c10f1245 0x272323c6470db2 0x27236cc0b1054a) (w 0xb3c04e498388b2 0x177c48e42cf85c6 0x177c113856c930b 0x1e7c3d0853b130f))) (q (q (w 0x26262c185790f0e 0x89c3cf857b0f0d 0xf642b585710a76 0x262e3d0879b0bbe) (w 0x1e4a4c6c0f10901 0x15ba4c4c9891316 0x14ec3cd83d9044e 0x1e7c3c387a10f26)) (q (w 0x262e2ba85810afe 0x26264c589890f45 0x11f24c5c2cd0139 0x6541c8498f88c2) (w 0x17642a0856a9323 0x26562d785f89327 0xb3c1bc850d0c61 0xf6a1bcc5df0c02)))) (q (q (q (w 0x177c2b586290a12 0x8341e7855e932f 0x266e29d89209333 0x624cec4610905) (w 0x272109c21303fe 0x26860c3899f8162 0x1af24d1c20d048d 0x23c1b586710e1a)) (q (w 0xb7419383a6934b 0x163c20b41c38386 0x137c4ce49a78862 0x69c476860c933b) (w 0x14ec1ec856e9353 0x26b608783109357 0xf4a46ac1b311a9 0x156c2af842d0052))) (q (q (w 0x26be4cc820d048e 0x233a4d8c3650629 0x1c8c3084347868e 0x1a1a32dc6b10cb6) (w 0x4841c686ff8dfe 0xc44186810306ca 0x26ce1e3855e871b 0x5424dac6fd0d11)) (q (w 0x1ec14a49b78312 0x26ee1a0838e9373 0x26b24dec2210619 0x36c23949bf844e) (w 0x270e0a8816a9383 0x49a4e2c1e505e5 0x43c18749c7809e 0x26de06189b69393))))) (q (q (q (q (w 0x124a4e5c1a70241 0x6741c849cd821e 0x1b7636e8404939f 0xc424e7c343139d) (w 0x1b9c23849d18226 0x84417f46598cb2 0x275618c82f893a7 0x134423849d78416)) (q (w 0x276e18b82f893b3 0xc324eac20313a9 0x172c4dc49dd844e 0x1b8c38c866a93bf) (w 0x278e22489e1811e 0xbea4f2c365061d 0x19b404749e781f2 0x197e32f868a8cdb))) (q (q (w 0x1a22343c7170d0d 0x1a9c047468b922a 0x23ce11088f28d4f 0x184448ac97508e1) (w 0x27ae1a582f093d3 0xfda4f6c4cf08e1 0x271412149ef80ca 0x48434486fd0d6a)) (q (w 0x1a2611289190206 0x183a48cc0db024d 0x25d430749f18696 0xc3c156891092eb) (w 0x129424249118622 0x137c26149f389d2 0x117c24d847e93eb 0x27e619f82f093ef)))) (q (q (q (w 0x1abe09386af05e1 0x27ee09286ff072d 0x1aba4fec58b0c01 0x1b8420249ff81b6) (w 0x280606986ae8dc3 0x12b2501c4d30c1d 0x2816241848508be 0xbc4503c8d908e1)) (q (w 0x282e16883a09413 0x15aa506c5430c0d 0xe1c3154a0f8bbe 0x1b5638a86d49423) (w 0x191638c86450009 0x284e03a81b702e1 0x17c09783090491 0xe1404e82e1036e))) (q (q (w 0x18c1244a15870e 0x9640f14a1785c2 0x7dc12c828c9433 0x28762c982649437) (w 0x287e08185030921 0x74635881d10c1d 0x36c5034a2185e2 0x36c511c2f1098a)) (q (w 0x14ec5074a2586be 0x28a61138310944f 0x268a515c2271355 0x89c18949a380ba) (w 0x2740d883a2945b 0xdd40e1830d044a 0x102c27e41b1864e 0x178c2fd44fd8a02))))))) (q (q (q (q (q (q (w 0x7444674501813a 0x7441774a2f86be 0x28ce20a84f89463 0x11ba2e8c4310ba2) (w 0x1c8c51ac7170dd2 0x28e62d18613146f 0x28ee204841109f1 0x28f62d385a31119)) (q (w 0x28fe262835f1461 0x89c4268065048d 0xc9c44688990afe 0x7d40f28a2f0f7e) (w 0xa941578242864f 0x28e43e189dd0bda 0x105420784b70c66 0x158c1d9842b09f2))) (q (q (w 0x794193831f06ea 0x1314517835f147e 0x1824236826b0ba2 0x158c1d9846e854b) (w 0x1ba40f281f50efe 0x1dd2193c7230e2e 0x28c251cc7811456 0x1e0c2d18613064e)) (q (w 0x1314512835f054a 0x1824236826b0ba2 0xc9e1d98938854b 0x1c5c374846f1046) (w 0xd7c2d186130e46 0x29062ba8820947f 0x17441528825147e 0x1824236826b098a)))) (q (q (q (w 0x17461c3830c854b 0x208451fc1f51461 0xd7c51f4a4386be 0x1d7443081b0948b) (w 0x13145178a450f7e 0x28fc3bf41b18c7a 0x28941af8a430362 0x18ba0d8c2a5098a)) (q (w 0x178c2dd84f9096e 0xb7c04e850106ee 0x6e43b4872b0eee 0x18f427e81bd035a) (w 0xdd418e83a686ef 0x140631e876905be 0x18be222843f0c01 0xdd451fc31f0745))) (q (q (w 0x18f41bb85011487 0x182423684c5145e 0x1406086830e86ef 0xb3404e8a45870e) (w 0x208a166c32105c2 0x62523c32113ba 0x3ac070805f1292 0xe141c38a15013a)) (q (w 0xc843a08819148e 0x1eb43a08819059a 0xa940d883770ee2 0x182427e8a2f1476) (w 0x6c651284c508da 0x4da152c40d1151 0x143404e8041007e 0x208a166c5370886))))) (q (q (q (q (w 0xdde190881d137e 0x1dc2454c10f026d 0x14da4a4c63f06ee 0xe1c04e49bf88ae) (w 0x14841664a15870a 0xe9c165862d0a46 0xddc0e383750386 0x23341d141c38642)) (q (w 0xdd418e830d044a 0x70c3b8872b0eee 0x70e0d88a251292 0xd1a166c5090ef5) (w 0xb3431641d183a2 0x1dc431f8375059b 0x290a1a3c1b1144a 0x1ffa3bbc63f038e))) (q (q (w 0x142440e41d183a2 0x6c41a387770c5a 0x25241bf81d09293 0x1ddc3d6835f098a) (w 0x7460e181b1068e 0x1c9c36786b7119d 0x20942d188cf8c26 0x1ddc3d681d10c76)) (q (w 0x6c41af84c5068e 0x160c3a441b18386 0x1f020e8c7330387 0xeb41f843478b06) (w 0xd1c42747498756 0x1ec446f8786868f 0xeb422089968eef 0x14ec2b68a0f0086)))) (q (q (q (w 0x15c24a4c5df0c7e 0xbba4cbc043008a 0x109c1f84a258cb6 0x12dc2474a438856) (w 0x290c27c8a478972 0x213a524c4a307b2 0x71c27e4a4b8afe 0x162c20b41b98372)) (q (w 0x71e30086030862 0x251a526c10b025d 0x251e187830d021a 0x1576103853b0ab9) (w 0x123a527c1630679 0xb1c1d24a5187b2 0x17fa529c94b013a 0x180252ac5db0b62))) (q (q (w 0x1d427f4a578bbe 0x71a52cc0b70866 0x170c2ff41c78e92 0x101c20784f88e93) (w 0x297625d833a94b7 0x5a452fc9590525 0x13f452e84f90866 0x10c427c4a6194b6)) (q (w 0x298652e8a6114c7 0x6b404e8257066d 0x13f452d8a6102ba 0x29962cc829494c3) (w 0x13fa338c70d0ce1 0x1252203c407081e 0x3744f5440f87b2 0x1c9c36786b71312)))))) (q (q (q (q (q (w 0x10fc29b4a6793e2 0x16043dd4a698886 0x29b631f869294d7 0xd84537c0dd1441) (w 0xa540a3821294e3 0x177c2fd4a7382d2 0x5945304a758c7a 0x293c1494165837a)) (q (w 0x294a527c8df04ba 0x294e1b7863f14da 0x1e3252ac45b14a9 0x2962536c3610696) (w 0x642138a59804e 0x5740a384f9052a 0xb6c03a8259134e 0x25c419c833b14ba))) (q (q (w 0x29de52d8a3b06fe 0xecc53cc5bd0ac5 0x153c237882114f7 0x1ba41a58a3103ca) (w 0x153e4f887230e2e 0x11b42628a770ffe 0x1ba641287410c12 0xd2518ca590529)) (q (w 0x109c518827d015a 0x51c27c80190856 0x269c0ae816102c6 0xcec4b88a5d04b2) (w 0x296c51d837f0672 0x29de12c801894b3 0x1824236874114b1 0x1dc4524881694fb)))) (q (q (q (w 0x36c2bf881d1046 0xd2c23686091442 0x1ba453e87ff098a 0x281e50382f28dd3) (w 0x29845398a310435 0x26e40ed84271476 0x13e421984310526 0x3245034a3182ca)) (q (w 0x5941cf831d1462 0x131417689b903ca 0xdb452e84f90862 0x25c20b2c60908da) (w 0x11b452d816505ae 0x36c5034a318c12 0x26e439581e51477 0x1d9418582d9063e))) (q (q (w 0x10c451880410086 0x18241b68a5d09f2 0x2882518c4c508da 0x29861a58a4981b6) (w 0x18f4539c8110f06 0x29f61d2839f063e 0x29cc31e85e30c55 0x6e40de81ad013a)) (q (w 0x11b452d84c514fa 0x1ba451883750c12 0x29fe2ef857094fb 0x10c02287650ec2) (w 0x29cc18f85009503 0xb1c16b809d1296 0x28c45408a7d05b2 0x18242368a5b098a))))) (q (q (q (q (w 0x16043b442d98dd2 0x1c8437389ec9463 0xd2c2c087aa8dcf 0x29ce51880db1442) (w 0x29ca53ec5810f79 0xc32540c31d063e 0x6b404e8a73044a 0x2a041cf81b9037a)) (q (w 0x296c262816506ea 0xb64374860908da 0x1041b6831482cb 0xdd41894a838086) (w 0x1040218a831502 0xb6437484c502ca 0x18242368a5882cb 0x2a042808a7294b3))) (q (q (w 0x131404e894b14b2 0xb44304846d14b6 0x1cca280c2d7058e 0x59416885010b02) (w 0x28520b2c6e905b2 0xa3a168c63b14aa 0xcbc177824d03ca 0x1ca436786b90d6e)) (q (w 0xd2c4f8871d0e4e 0x20542628a4f0ffe 0x79451242d99032 0x1ffc03a834b051a) (w 0x16644d3837f142a 0x1d0426e84c505b2 0x5941b28819102a 0x140631d862a85b3)))) (q (q (q (w 0x1eb2374c25d0671 0x208c40e88171456 0x15d4410857f0b02 0x18cc2f28822934f) (w 0x205446f881d0a12 0x59416c8a2b9032 0x293e1bb87ac85b3 0x29563a088191429)) (q (w 0xb6c4d3c9a71049 0x28ac16c8a5594aa 0x1ba446f42d982ca 0xdd431f889e91bf) (w 0x104021830a913f 0xe8a52cc09d1457 0x7041ba8a5b8c7e 0xe6c349809c94e7))) (q (q (w 0xb1c16b837514e6 0x237c39e4693913e 0x1a4e1ba86930e8e 0x1a4c222863f0c55) (w 0xc7c52d469386ea 0x36c16641c18382 0x1c9c36786b713d6 0x13140e0863f13e2)) (q (w 0x59416c83750d26 0x1e3c2628a7082cb 0x245430741c182ca 0xd8406e8a22859b) (w 0x1a4e18f891a85b3 0x1ade304846d0372 0x1cf602080430629 0x233444fc63f0749)))))))) (q (q (q (q (q (q (q (w 0x10cc14982570e7a 0x13f452e84ff0862 0xdd4304846d080e 0x299c537878c8867) (w 0x131421984ff94da 0x233625b862c8867 0xc3a46fc6850241 0x1cf4529491b863e)) (q (w 0x101c21982d706ea 0x288e304846d09fa 0x2962529c115061d 0x101c51181b50732) (w 0x13f416382d706ea 0x13fc219860908da 0x59626281650382 0x434097823b0615))) (q (q (w 0xc7c16e82cb013a 0x18240dc8a3e8383 0x1f220dcc37508da 0x574510834b1216) (w 0x6e43b580db074a 0x158a11dc4c506ea 0x182427c842b0862 0x7cc3ee81e508da)) (q (w 0xb1e262876b1476 0xb3c185c5810fc1 0xd2c3e4890b0286 0x36c3ea87371442) (w 0x8ec26281b90ed6 0xe8c0d68a588733 0x1e9c18e82dd0596 0xdd43ea823b0732)))) (q (q (q (w 0x6b4344809c8477 0xc741cf8195037a 0x1e9c31f82c68733 0xd2c3e48a5d0732) (w 0x1adc3b580db1442 0x13141ba87d50e6e 0x43448b43998476 0x70404e80e101d6)) (q (w 0xc2a086c2dd0596 0xe6c08687a70c7a 0xdd41cc823b073a 0x4363e787370faa) (w 0xb7416588d30139 0x1f5439b82c70f4e 0x28841a587c914ba 0xdd4086876b01b6))) (q (q (w 0x8ec31f8399098a 0x5940dc87ca821b 0xb643c441b98362 0x6c40b287cb021a) (w 0x1dac31f81b88383 0x1f2c08684fd0382 0x11b430481b102ca 0x5b419a828c821b)) (q (w 0x6c64d5881682cb 0x78a0dcc4570a61 0x11a406341c184b6 0x105c0a180e10212) (w 0x96412e809d0032 0xa3c4dc807904ae 0x42614a8075052a 0x8ee0b689590519))))) (q (q (q (q (w 0x29da12dc2870671 0x284c14980e101d6 0x297c0b6428780ea 0xb1c1418338858f) (w 0xce2084c109050e 0x3ac00c828784b2 0xb2404e42c781c2 0x9fc19c42c985b6)) (q (w 0xb660a3833a84ff 0xa5412c80790032 0x10a405b428f851e 0x163c07f8417004a) (w 0x5b4146814b028e 0x14ba11dc23b02e2 0xc2e2848455093e 0x96c163c2c702e1))) (q (q (w 0x2054086837f0212 0x29c2084c7411032 0xe6e3c7839989ae 0x6dc4b841098212) (w 0x4241cd87411032 0x133c2a789a68213 0x189c3a48416873b 0xb4431d88b70a0e)) (q (w 0x434168ca1508b6 0x207c3a08819102a 0x101e08487ff073a 0x101c4128581149d) (w 0x10ce2b48314880f 0x43c2508509092a 0x101c234c81d1046 0x4243ff839d103e)))) (q (q (q (w 0x1e3c26b8a66880f 0x101c27fc39d12ee 0x3fa084c1090ffe 0x5c40b6802f028e) (w 0x27403a8165080f 0x1eb20b2c37b06fa 0x16041488821040e 0x1d412685990a96)) (q (w 0xcbc30689c1104a 0x1c8c37582d1142a 0x1ca438b86fd0d72 0x207c35686b10d6a) (w 0x1ffc1a5839d13d6 0x43423682ed02ca 0x36c3a08819102a 0x5961b281090ee2))) (q (q (w 0xa461b084d71441 0x96c11d42d181b6 0x52c19b423b851e 0x101c03d8283082e) (w 0xc3a11dc6e90476 0x24e441043378226 0x27042cc83b30a96 0x208c39186eb0c1a)) (q (w 0x1ac435a87170dfa 0x8ec3ff834b13d6 0xbb4168878f02ca 0x206440a810d08da) (w 0x4243b880db0e82 0x207c0df8a1482cb 0x20641bf87ff073a 0xb443c781650e82)))))) (q (q (q (q (q (w 0x25c21bec1090ee2 0x6421680350156 0x52c0a3815b082e 0x96c14682590676) (w 0x205451d81e5051e 0x1ba40b287411032 0x1dc4168878f06fa 0x6fc4b8425b8212)) (q (w 0x206412d84cf103e 0xb443c781650e82 0x18ca12dc1090ee2 0x207441185090bd6) (w 0x1ffc1ce881f1142 0xb443c7837d04b6 0x4243b887411032 0x59652a810982ca))) (q (q (w 0xb1a12dc53f03c5 0x43440a816504fe 0xc32147c7410212 0x27416282a10652) (w 0x10dc1408338858f 0x3fc01882c7016a 0x5c423682ed051e 0x52c20b8143028e)) (q (w 0x1d04084827f02da 0x5943748819021a 0x18ec4a7427f902a 0x5b405f81708503) (w 0x20842b182890426 0x11cc2cc83b30a96 0x1bf439186eb0c1a 0xbc435886b50e2e)))) (q (q (q (w 0x207c234877101b6 0x1d0440a810d073a 0x1ffc1a581650212 0xc520b2c39b04fe) (w 0xdec150830d0252 0x13fc0d587ff013a 0x59405887411032 0x2c448941298212)) (q (w 0xc5411c83288427 0x2c416381831222 0x206417681290426 0xe6c0b281090e82) (w 0x4a62678a068213 0x22320b2c7290d71 0xa262bd827f8b02 0x902147c6930211))) (q (q (w 0x9a414642c780aa 0xdf6324800485a3 0x25c21cdc3d91011 0x3fc0b8839d80ea) (w 0xdb411d8015001a 0x424086846d05da 0x133c540423b851e 0x11a64058811080f)) (q (w 0x101e3be84070f05 0x1ef427fc581110d 0x101c06d8a09099e 0x18f418e84690696) (w 0x4241ba83a5073e 0xb421d2c23b051e 0x544005802f082a 0x5b40b880bf01fe))))) (q (q (q (q (w 0xdc41b9894b00ea 0x3fc44f83a481ff 0x11b4086828f0476 0x18ca07fc10905da) (w 0x3fc222844306ea 0x19c404740ff8212 0x8ee1ec89ee8213 0x2622147c3d90ad5)) (q (w 0x216a07fc39901fe 0x18f41d342d1892e 0x115c04e437186ea 0xe961558a1c86e7) (w 0xf72035c03f00d5 0xeb41ed43a7875a 0xf761d683de87b7 0x151a1efc4430a29))) (q (q (w 0xec438944078762 0xf5e1d583d688d3 0xf421eac3ab07a9 0xebc23543d18756) (w 0x145622285ec88d7 0x45a116c0430459 0x10fc22e41178082 0x1a601f8068887f)) (q (w 0xf4a033c03f00cd 0x110c4d043d38756 0x151e22286d888bb 0x41a2a7c37f0c65) (w 0xe402841078076 0x141621d850480a3 0x11221ddc3a90775 0xf410f44498872)))) (q (q (q (w 0x87e21e85d6807b 0x27d22b4c31d121d 0x1edc3bb45d788c2 0x192601c86608bdb) (w 0x22c2330c3b10d19 0x18fc1bc46718f22 0x1a2600689ae86f3 0x251a0e3c62f038d)) (q (w 0x1954002462f8642 0x193e32780048cab 0x23a002c6510009 0x19ac04746518cde) (w 0x23e339808e8cd7 0x75a05dc6770175 0x1a5c0eb466f8d32 0x75e34d81d68ce7))) (q (q (w 0x12d2202c6df0809 0x1c0c2c444b58dde 0x19ce39486728b13 0x12d22c4c7290b11) (w 0x1c8405d44b58dfa 0x19be38b866e8177 0x1bc233bc6cf0d49 0x1c64384468d8e32)) (q (w 0x19ae38c866a8d27 0x1b4a333c71b0ccd 0x1c6c1be46978e36 0x1a6638d86da86fb) (w 0x193a33ec7150cf9 0x1bd4002464f8e1a 0x23e37a808e800b 0x198a202c6f50809))))))) (q (q (q (q (q (q (w 0x1b0c33446638d86 0x1a6e361869e8cd3 0x1aaa34fc6c30d41 0x1b0c36046a18d86) (w 0x195636186548d4b 0x621d8c3b10031 0x102400c43ab8756 0xebe1d780188813)) (q (w 0x621d6c3ad0031 0x1d1400c44118822 0x1ac641480188d57 0x6235bc7cf0031) (w 0x20e400c46b98f62 0x1b0e3c880188d83 0x62367c83d0031 0x1fa400c46d39062))) (q (q (w 0x1b6e40a80188db3 0x6236fc7730031 0x20d400c46eb9086 0x6642080188ddf) (w 0x105a00ac015082d 0x5c20b400d801a 0x105e3a38416802f 0xf6a1d3c441074d)) (q (w 0x11041ee43db8882 0xeb602283ac87bb 0x1ac2355c0370d55 0x1d3420b46b18e96) (w 0x1ade39b86b6882f 0x1b0235cc7330d71 0x1cbc36146c18eba 0x1b3e3b086ce8d87)))) (q (q (q (w 0x20b2369c7550da5 0x1cec36c46f18ea2 0x1b6e3a086da8db3 0x1baa36fc72b0dbd) (w 0x1d6437746eb8ece 0x663b280188ddf 0x86a338c7970ce1 0x16c42de8017001a)) (q (w 0x120a10dc293051a 0x5437846f58756 0x96412e800d0dfb 0x16843e1470390ae) (w 0x15405b47098f7e 0x1c4e1bf83388e1b 0x1c56218842d0905 0x5238bc53d0c0d))) (q (q (w 0x15042cb47198dd2 0x18ec29c471b8bca 0x1d4146472188b6 0x1ca62bd87bc851b) (w 0x17942b5472f9106 0xd0c1ab87c88e8b 0x156c21683d28e8f 0xd043c647498abe)) (q (w 0x1bf23a3c7470f12 0x5436146fd802e 0x54400474d802e 0xadc4dd4751802e) (w 0x1dde302848e8ee7 0x1e4600a80170d6d 0x5c40b680e702a1 0x119c00b83ae8f63))))) (q (q (q (q (w 0x1254248804508ca 0x1fa607382fa8f9f 0x124c31086050ad5 0x3436d4621892a) (w 0x1b6240ac017002a 0x20a600b8015001a 0x1e42416c0150d81 0x1f842df8791801a)) (q (w 0x69409348318faa 0x170430f48358096 0x1d4600687509073 0x147a41ec1dd0c0d) (w 0x7bc3ec48418df6 0xab411641ef90f6 0x216e06a89d89087 0x1bec28d489f915a))) (q (q (w 0x69c0ce879c9163 0x243e05e811691a7 0x63e1868311031e 0xe423f7c7ef1051) (w 0xcfc49d48299206 0xe4091491393f2 0x343a649178076 0x251e481838e8e9b)) (q (w 0x1bf240ac8191029 0x240c17746fd801a 0x253e2d9861c9033 0x8624acc49f091d) (w 0xefc2ac49778056 0x131e2638470877f 0x3400b80150d71 0x269e10783009343)))) (q (q (q (w 0x27e24d0c7b71341 0x5f409049af81b6 0x171c30e49b9832e 0x18e431a88249377) (w 0x244a4f7c58113b3 0xcfc0d389ff046e 0xad41b3838e93eb 0x1240838122940f)) (q (w 0x1b4433f83bb0002 0x648b866b0212 0x245e42e864110cd 0x28760cb83690721) (w 0x27d450389170002 0x231436384730836 0x15ec2c18581136a 0x27e450486b51146))) (q (q (w 0x16043fd4917867e 0x49a511c63513eb 0x1ad402581a3136a 0x27bc51189f9122e) (w 0x245c06d8a22922f 0x27e61d48472922f 0x106e238841b08e5 0x288e21c843b0a39)) (q (w 0x28fe15a83670729 0x29561d783b10c0d 0x112452dc5050a39 0x19ac08486e30de6) (w 0x1bec28e4a3f947e 0x1b9436585050892 0x1b4434b83950d1a 0x8dc00083bb06ce)))))) (q (q (q (q (q (w 0x69c4e381270af6 0x1be42c18a3e8003 0x44da86870d96 0x18d43b14001834e) (w 0x1b2c37c8a3e8d1b 0xedc09389b50d0e 0x160434680010092 0x11cc26389ef034e)) (q (w 0x160443340018836 0x1b541dd468d8c6a 0x1bec12981d6947f 0x8d4118851d0c8a) (w 0x272c09389b9020a 0x2ea082c199010a 0x1474322832d02fa 0x1b2c37c82530722))) (q (q (w 0x1a144da86870b12 0x87c22481050d06 0x166434986470dca 0xeec30e86d10d2e) (w 0x22404285830af6 0x2260cc83690b02 0x1f84082c5c71119 0x1dcc0ebc61d0c6a)) (q (w 0xee409389b50d96 0xda42c080890092 0x44f781990d1a 0x27e426384730836) (w 0xd040eb40018d1a 0x49c11b8089872e 0x15ec2c089d9034e 0x437686cd0cbe)))) (q (q (q (w 0x18dc31a88868003 0x40ebc5810333 0x276415e80888003 0x26d4365857b0b02) (w 0x40eb81a5106a 0xa2c0b8879e8003 0x18d43f040898422 0xbfc044c61d0112)) (q (w 0x222129c341034b 0x1b42cc81e504f6 0x26240b8861d05fe 0x2261cb86c70d46) (w 0x94c04482b70349 0x3240d385810af6 0xc5c17d408981aa 0x94e0f282fe834b))) (q (q (w 0x492044c08913dd 0x220a01cc03b0072 0x75a196c7db0422 0x648b80010112) (w 0x18d4044c5810f05 0x160440840018002 0x68c09341d78c6a 0x3d440043b98096)) (q (w 0x40eb44c781ce 0x75e44f86c68003 0x19163f085b90fb9 0x412346c4550a69) (w 0x3441641058b82 0x223443085bf002e 0x3400a80188d27 0x171434bc869002e))))) (q (q (q (q (w 0x172c34b46e58b72 0x113c29a482d8b82 0x1a4e3728692906b 0x186a44fc5b90c2d) (w 0x215c37e40018002 0x160431a88748dfb 0x1baa000c0010c36 0x21ac00b800d002a)) (q (w 0x245e1ba830e90d7 0x6924dcc3750619 0xf6444049ef8192 0x22542c18853141e) (w 0x223c449853b0b02 0x285431849f98af6 0x1ba52fc509116e 0x93c13a82730846))) (q (q (w 0xc5c1d1442383ce 0x44fc4a6786ea 0x29b623286068003 0x18742e289a10f76) (w 0x1efc3e0853b129e 0x18d43e287c30aea 0x127c2994a6f8f8a 0x29ce1ba895a94e3)) (q (w 0x43e28a6f0c35 0x1cd43e688f48003 0x14ec2ad47cd8fa6 0xea61d4846e94df) (w 0x146621c843b0a31 0x1e7407380f50ddd 0x223431d888294ef 0xbfc4b48a769503)))) (q (q (q (w 0x68c1cb432d865a 0x20fc47a4a83857a 0x10143834a858ec6 0x18fc44347078b56) (w 0xd141a587e6950f 0x2a2e2f286329513 0xbe2546c1150139 0x8a42b64a8f8422)) (q (w 0x14245384a918a86 0x2a4e2ef8a5e94e3 0x2a5607380f50d61 0x224254bc5db0c51) (w 0x2a66428887f1356 0x235a54dc45514ad 0x1b5c1dd4a9d869e 0x3d407386f0953f))) (q (q (w 0x108e211837c9543 0x5d60ba817d0a35 0x5f640689ab1005 0x29ba16bc2d70ce9) (w 0x2a962de8aa38422 0x208441188250f96 0x2242553c345069a 0xecc53c855f0a76)) (q (w 0x8444e980c908e6 0x11bc20c84489553 0x2aae0d384cf0a3e 0x1cbc556c63b14bd) (w 0x177c33586e31556 0x21ec5418a07143a 0x21843ae875b1116 0x2aa4410885f111a))))))))) (q (q (q (q (q (q (q (q (w 0x1c9436689730df6 0x160455387270e46 0x2242554c57b0b06 0x2a02551c88d1546) (w 0xcb6135863b065a 0x1154557c5df0bf1 0x2134445872f1563 0x1e8407386ce9567)) (q (w 0x14ec29f8031156b 0x8444e988cb14f2 0x1664551832d1566 0x2a74307860d099e) (w 0x160c2c08aa71552 0x115c546432d8af6 0x127c1ec8531092a 0x2a6443f822b0a12))) (q (q (w 0x190c44688511122 0x2a36304876510d2 0x2214554c3d9144d 0x18ec559c8791096) (w 0x133c55cca81156f 0x2af615b89a89577 0x15ec41087dd0e5e 0x2aac01c89e0957f)) (q (w 0x27865418a1d034e 0x2072555c3d9141d 0x278440b88231552 0x2afc55b85191583) (w 0x1b342c085830c76 0x1bec4b987270cbe 0xa7430687230e4a 0x5ac09d83330662)))) (q (q (q (w 0x27a406480d51312 0x183438e81651576 0x15ec2c18581154e 0x2ae655c8a8c9577) (w 0x2784127873f0ca9 0x1c142c3829d0b56 0x1b5c36a83330662 0x10740b583bb0276)) (q (w 0x262406480cf01b2 0x146442d89ed08de 0x197c4b986fb0752 0x1c8c39281650d9a) (w 0x133c307871d0e4e 0x2a3455d8ab90753 0x15ec2c18581154e 0x162220ec001065a))) (q (q (w 0x2a143878251043e 0x2a0c5038a1d011e 0x183438e87270d9a 0x181a047c8670ec6) (w 0xeac073816b018a 0x29bc2ac82150402 0x13543d1808f0b32 0x14ec3b284d70996)) (q (w 0x364211408f9122 0x6743328471019e 0x28741cb866b0cda 0x19dc4b98a83140e) (w 0x183c39387230d9a 0x1f8444682b7011e 0x1d8c41f8867104a 0x2a4c43d408f954e))))) (q (q (q (q (w 0x21843ae888b0e5e 0x1f7c54987d88847 0x16ae39b87d50fb6 0x21f4382c5090d19) (w 0x24941a388850e1f 0x1cde2d5877306ca 0x205c40f87051039 0x183439386cd0e6e)) (q (w 0x15ec2c18581154e 0x116c15082e48e0b 0x177c2b685f90bf6 0x1c3c1a342e58a76) (w 0x16642118ab305ca 0x160404784cf0e0a 0x2afa382c57b0b06 0x145c1d485191582))) (q (q (w 0x1b342c085830af6 0x1c9437d87270cbe 0x4ec1988333053a 0x32406a898902d6) (w 0x594391897308e2 0x208a1d4c60f0e3a 0xacc15b88171536 0xb944ad887c8a33)) (q (w 0x79428c827b0b32 0x108c2d58ab305fe 0x1c9c33b808f0752 0xcc41b2817100da) (w 0x3544c4816b0276 0x1c8c4b984710192 0x2a9c307871d02ca 0x1c142bd85830b02)))) (q (q (q (w 0x1b6000832d083a 0x14ec047c929141d 0x1dfc3ba87810f06 0x16042c1857b00da) (w 0x133c51b860a80db 0x157c2cc83b3150e 0x224429d82111546 0x27bc4f6427b911a)) (q (w 0x133c307872312e6 0x9ec3f0834d150e 0x15ec2c0863d14ce 0x1b6000806d14ce) (w 0x211c50783d910d9 0x21c443a88730a76 0x160c2bd806d04f7 0x2a04211406d8b02))) (q (q (w 0x5400683ac865b 0x297c424868d0a0e 0x2a442dd85ad0882 0x177c1728a0f132e) (w 0x29c443e42e58a76 0x2acc17283a9868e 0x135c48a8a9c85cb 0x23c3ba441d81aa)) (q (w 0x1dfc3c0853b0b06 0x23e2c087830af6 0x18341d985990ab1 0x229c46287231382) (w 0x14ec4f584238d6a 0x223444880db0696 0x297c42445198ff6 0x265c2fc844108aa)))))) (q (q (q (q (q (w 0xea429d85df141e 0x2adc55982e50b7a 0x133c53042e5865a 0x14ec55587f28753) (w 0xea43fb87eb0ff2 0x1c164a483468b57 0x160c28c85ab05c9 0xde2172c57b0b02)) (q (w 0x29c4221887d0eaa 0x1c1431e84550d1a 0x16ac19682e51566 0x16042c1857b0a32) (w 0x4036827b011e 0x1b62c085830af6 0x204429d839b141d 0x1b44068803101e))) (q (q (w 0x1b62bd85830b02 0x23e1a282bf1351 0x22fa13dc8ed0c1d 0x119c49142e5899e) (w 0x3d455a432d8226 0x1fa435b43798f42 0x6744e3439b8f12 0x14fc465451981aa)) (q (w 0x1a361088a788b57 0xbba047c5a1011d 0x1c3e3068705918e 0x1be239bc5a103e6) (w 0x17a4315473f8d0e 0x1dce47686128bd3 0x236a430c6050901 0x21842af48bf8a12)))) (q (q (q (w 0xc6c18848c78786 0x14e4286837291db 0x11541fd43738a66 0x48450f851a9253) (w 0xbca4a4c9b50df6 0xb844c549c7928a 0x27860ef82649317 0x27ae16c82870dd5)) (q (w 0x7600e801f138d 0x22b417980231381 0x7409386851146 0xa9c4f0401d81ae) (w 0xe44481897a8047 0x278645d860c938f 0x4024ffc1a713fd 0x40609b8135036e))) (q (q (w 0x281e1aa83450fc9 0x155e24185570c39 0x186250ec53b0add 0xc644794a1f8b72) (w 0x240e48182f0946f 0x11f252fc5410c0d 0xed44e04a6188be 0x299e1148314876b)) (q (w 0x2732542c359071d 0x189418749cd8c0a 0x226a312c10f092a 0x196437b4a8788be) (w 0x23a6474860e8cb3 0x7941d9894505ed 0xbde29d8a6f0ab2 0x18c24a2c183061d))))) (q (q (q (q (w 0x131423f4a8d855e 0xc4254dc0c91527 0x132436e4a9d8206 0x2a9e307860d0842) (w 0xdf606780d906f9 0x146a478c0f911e1 0x2ad60d38aab899e 0x157a310c3d90c41)) (q (w 0x2a6c3074ab783ca 0x69c1cb4a9b85e2 0x2aee2cf860c9573 0xbc255fc2d50bf5) (w 0x46e08d811d1052 0x284208ec1450985 0x18ec31441458bbe 0x25142a348298a12))) (q (q (w 0x25161ba83a30742 0x260a3a8c4f70ea1 0x2724c1ca57028a 0x15d40be4a11835a) (w 0x138c3a8417d8afe 0x89c3d54751900a 0x1eaa0bec58102fa 0x15b440182270b06)) (q (w 0x89c2b84805851e 0x15ec40187ab07b2 0x201429d880d0af2 0x20240be88110bbe) (w 0x15042b64803901e 0x150414748058bb2 0x6f450845d98bb2 0x2b062ef88289423)))) (q (q (q (w 0x2b0e27b85bf0c39 0x2b160f981f50585 0x26b2563c6351249 0x40c4d84ac98642) (w 0xd4c17849b18722 0x89c190830c9597 0x2940bf8650959b 0x194614d851f0a36)) (q (w 0x249a567c3d9117d 0x34c51049278642 0x239a568c4d306c2 0x1832473c10f093a) (w 0x129447f459d8b3a 0x5400680fc91ff 0x2b5610082f895a7 0x2b5e15482ad03c5))) (q (q (w 0x267a56cc3d90ae1 0x1e5c3a6499f8302 0x1e5e45182ee8e9b 0x8340fd83ad0add) (w 0xd4c4134adb8a76 0x134c4744add86c2 0x90c056824695bf 0x271e19f89c695c3)) (q (w 0xc42571c4cf0c1d 0x141c3164ae58452 0x2ba60c4811695cf 0xcbc0ea82990c99) (w 0x146a0eac1a90716 0x10c12442998cb2 0x3a41d5438b807e 0xfda326c47f08fa))))))) (q (q (q (q (q (q (w 0x28441cf465987b2 0x208c15d87de95d7 0x206c15d87d695db 0x1b04073879e95df) (w 0x35426b89e895e3 0x684268829893d3 0x2740c4890a8533 0xc341128aeb05ba)) (q (w 0x2ba216ec36d061e 0x181424140c38186 0x181a574c99901ee 0xe141864aeb8b22) (w 0x2b841744af3844a 0x1c7c30942e98486 0x10c188471f8a3e 0x10ac1ea4af58082))) (q (q (w 0x3257bc48108fe 0x14f457cc4f309c2 0x2ba64cc83cf15d2 0x1c7a57dc8b90c1d) (w 0xeba38fc4d30342 0xbf457ec1f90412 0x13742614aff88c6 0x2c0e23586069603)) (q (w 0x2bc2582c37f0c55 0x2a9a583c79f01ea 0x51c0b74b098b3a 0x119c08984969617) (w 0x23ce00988f2961b 0x2c3e2a182230ad9 0x11fc01880bd0761 0xdec1864b1188fa)))) (q (q (q (w 0x1a41234b13844a 0x1a42b44b1595c2 0x1141ed4069812a 0x1a4013824287b7) (w 0x1a62b482250596 0xc32112c205058d 0x89c50e42c786da 0x10dc0ae814e8597)) (q (w 0x9f4142833b016e 0x1cc0048033004e 0x14bc0df82a480e7 0x14541d384570a6e) (w 0x133c1aa8a48854b 0x1364272801686db 0x292637f81208ad3 0xcf258bc0af00cd))) (q (q (w 0x82417e4b1984ba 0x195258ec0ef1637 0x1141d343b7876e 0xf7602283dc874f) (w 0x1d123c8c7d50f21 0x41432247458a82 0x1b962d986e48c8b 0x2a823eac5b71059)) (q (w 0x16e449c482d81f2 0x20c63ea88309543 0x8921dfc53b077d 0xd3c501422585a6) (w 0x1a618e8068869f 0x2602479c01111e5 0x268c34449818946 0x244657a89108d13))))) (q (q (q (q (w 0x1c7a4d1c013146d 0xc7416e471f86b6 0x28de3028b1085bb 0x19421b9ca6906e5) (w 0x11415246519446 0xb9c04a82ea854b 0x173420685d485cf 0x1104222857085d7)) (q (w 0x175600889a28b9b 0x185a152c0950549 0x21842ac49a389be 0x29a6302855890c3) (w 0x21aa588c14b0985 0x2bda58fc5c30b62 0x286257cc47f15f2 0x1baa50cc54303ee))) (q (q (w 0x14ca590c1fd041e 0x192a591c5090942 0x1e5a0f4c1f103d2 0x114c03941f186aa) (w 0x19d412c87030de2 0x25c416c83390296 0xda4403873d0676 0x13243cc88f502e6)) (q (w 0x183c2cc85a509a6 0x229c391859d0c1a 0xadc43a87d71192 0x2a0c15982b5057e) (w 0x1d3c0f886c71572 0xd94415885710aa 0x41a0b9c1f306aa 0x186215ac1090cfe)))) (q (q (q (w 0x163c19c45a58b5e 0x1e5e0a5833a8cff 0xcf242bc0790529 0x8f40f148c984c2) (w 0x234211ec53f03f6 0x10a42fd4b258422 0x13bc30d4b278c02 0x2cae06d84709653)) (q (w 0x28ca4aac14b12a9 0x10c430d4a33881a 0x3dc2404b2d8c32 0x15f44284b2f878a) (w 0x15dc4484b31911a 0x23422bbc7c11116 0x170c10d4b3383fa 0x16dc00b421b8526))) (q (q (w 0x255427a861d0b96 0x2b5c0c5809c966b 0x1ec00b8545067a 0x25540fb8a1b051a) (w 0xe72146c2590022 0xa3410d439d8022 0xe7400889550592 0x96419c833d0316)) (q (w 0xa3627485308437 0x28621cec37f050d 0x117c30349558446 0x286e05680669433) (w 0xc5239bc3550e6d 0x15ec4384ad78186 0xdb44434b378f72 0x2ce643a87fb0f06)))))) (q (q (q (q (q (w 0x21f240cc819072d 0x15ec3d44b3b821e 0xa243e14b3d8fee 0x13dc2718016967f) (w 0x2d0e30284969683 0x21925a2c5cd10c9 0x22e43064b47844e 0x2d2e11683149693)) (q (w 0x1814319830905a1 0x11144328a0f0b9a 0xb4643484410886 0x215a220c0f90349) (w 0xc6c17d4443840a 0x17365a38b44888b 0xbf242bc10b0621 0x65400048658636))) (q (q (w 0x2a9c06681e890d3 0x2a9e077830083d3 0x80410a8463075d 0x2d1e0768444968b) (w 0xcca168c58105a1 0x17343db425584aa 0x82c17c42d185a2 0x6a416083968b9b)) (q (w 0xb061a888968353 0x1d323dbc3b3156d 0x1d3627a84df09e2 0x1e9427984e110d5) (w 0x171c3ec489790ee 0x16f444a45c790f6 0x103a55bc6450fc6 0x2802183c9ab060e)))) (q (q (q (w 0x6fc0b84a01833a 0x4fc33d8106969b 0x15f4427413f8172 0x15f443d467b9116) (w 0x23644bd457d9092 0x13742328b1091b3 0x226e24d889a9623 0x2c5249dc93b12f5)) (q (w 0x1a2629d8adb0d12 0x2c5623e803108fd 0xa45a7c0250909 0x272a014c205048a) (w 0x3452a4b5181b6 0x2d4e16886e90e32 0x54006841714a9 0x1e3a5aac2d114ba))) (q (q (w 0x2b7656e87a506aa 0x12121e6c3cd0ac5 0xfea07bc0f70796 0x15e02b83c1089a) (w 0x2504413835f0f95 0x5c425d81508797 0xf0432c444d82d2 0x17241e643c180ba)) (q (w 0x224c1aa8822879b 0x228616888a08cb3 0x25c204ec2d10139 0xb440c2497185a2) (w 0x235616888d4830b 0x2442167c2d1059d 0xb44164491185a2 0x29661688a588593))))) (q (q (q (q (w 0x252a317c2d10c5d 0xb441c1494b85a2 0x28561688a148707 0x5a109c2d10425) (w 0xb443e7401785a2 0x1c6616887188f9f 0x3200ac2d10029 0xb44556400d85a2)) (q (w 0x262e168898a955b 0x260a508c2d11421 0xb44574498385a2 0xb7616882dc95d3) (w 0x267a569c2d115a5 0xb442b4499f85a2 0x86e168821a8ad3 0x2be259ac2d11669))) (q (q (w 0xb445a04af985a2 0x2d0622f889a85a3 0x51c52a4b5789d2 0x21dc15f893a96b3) (w 0x7a4178493b912a 0x166c36388a31172 0x20ac4d48ab91032 0xdb415f88550e9e)) (q (w 0xbb40d3893b1672 0xdb43dc41e98232 0x29520f4c1e90f8a 0x14f400a8417001a) (w 0x11ec2b1855903ba 0x228c45c8a9a88f7 0x17bc28b81e88ab3 0x18a41528a1483d3)))) (q (q (q (w 0xa96022850912b6 0x166e0bd829b0c91 0x741c881a9072e 0x36c0d389ff1396) (w 0x229c36486b5136a 0x177c2b641a992f6 0x20ae15d8ab88e9f 0x25c242ac0c30675)) (q (w 0x324090493b85a6 0x15662ac81030d0a 0x272e27185b71341 0x7cc1c881f10d8d) (w 0x5ce3dc887102e6 0x211c42281a910a1 0x21bc1da88828353 0x2d52422c86f11b2))) (q (q (w 0x7b451d48d986fe 0x36c2678a089537 0x24725adc8271036 0x69c0b94945928a) (w 0x2720b9c35506da 0x18ac28985e38bc6 0x124a5aeca150c5a 0x21fa249c041008a)) (q (w 0xf0c5508b5f8b02 0x2d8e2bd887a96c3 0x2b4a5b0c87d16c2 0x120427884f50e8a) (w 0x126c22f83c31136 0xc242b84b6587b2 0xa2456385df16cf 0x248c46d850f16ca)))))))) (q (q (q (q (q (q (q (w 0x117c08c82ed07b2 0x2b2a5b4cb610936 0x3244a487a10d6a 0x226c24084c509ea) (w 0x69c24d845f0786 0x2b2e2bd888a9293 0x2da441188851292 0x112c2fc4b6196c2)) (q (w 0x268431a85df0b7e 0x1efc2ba87450f86 0x126c247850f16ca 0x24c43e087bb08be) (w 0x2d8608c82ed16c2 0x21225b2c635113d 0x16044284b698b06 0x28645b44b6b8b06))) (q (q (w 0x15ec4264b6d8a76 0x15ec4104b6f8b06 0x2d845b68b6e96e3 0x2dcc5b0834696e7) (w 0x2dd629d860696e7 0x2dde3dd845f0f82 0x1efa5bcc33f0f55 0x1ecc5bb8b7b8af2)) (q (w 0x1c3a5b0cb6116e6 0x266c4b681e50b32 0x324510470f8a76 0x2df62408b73898a) (w 0x16d422f88d91135 0x220440981ff0b92 0x266c1aa833f1282 0x2ada0ffc53b12da)))) (q (q (q (w 0x1c3c40c82bf056e 0x266c4b681e503fe 0x226a0ffc5490a76 0x117c24d82bf96fa) (w 0x7fc449865910fa 0x8cc17741ff8786 0x1b3446e8ab90467 0x2db240cc60f0e4e)) (q (w 0x213a46cc1a703fe 0x7fc46c8b6d8b06 0x2cbc58b41ff834e 0x126c1ec83f707e2) (w 0x286246cc45f0786 0x208c40e8b7d8a76 0x2df443c41ff83fe 0x2d840ff8b7f910a))) (q (q (w 0x2e062bd888e83ff 0x156423f4b8386aa 0x2d8c22f849b1246 0x69c5c08819098a) (w 0x206650782888ab3 0x15665658b830ab1 0xd54507c58310a5 0x1cbc2ac8b6e9707)) (q (w 0x7fc5b881ff16c2 0xcb459786b883ff 0x156622f849b1522 0x1564597c5790f65) (w 0x1efc2ba87c30bbe 0x1f043dd878716ee 0x7fc3e287bd15a2 0x5ec32b41ff96c2))))) (q (q (q (q (w 0x46e08d83970536 0x152430e85810c89 0x138c3a286fc8ab3 0x21b43cc83d909ee) (w 0x16043228a6e8caf 0x131432b8a3b03ca 0x2d4a2acc5490ab2 0xdfc27b84e315ea)) (q (w 0x1f7c40789bb073a 0x160c3e846458f42 0x1c0c38946579376 0x1f5c40384f709c6) (w 0x8d448c4b618f32 0x28ec59586ed0cbe 0x156432b84c516c2 0xd4c1a8833f0c8a))) (q (q (w 0x2aa443a4559834e 0x8dc1cb464590da 0x36c4ff89030caf 0x160c4234a3b834e) (w 0x28ec43986451657 0x15662ac858116c3 0x20341bf8ac70511 0x2cda5c2c33f0af6)) (q (w 0x15645658b851476 0x7fc08c82ed0652 0x28ee2c088948ab3 0x2e0c44083d9144e) (w 0x2d825c1c3550cb2 0x15640ff8b8303d2 0x7a40b98b8083d3 0x26820b9c1ff0ab2)))) (q (q (q (w 0xdfc27b84e30dd2 0x1e1c3d387ab1376 0x7a61a98351067e 0x270408d83e5153d) (w 0x26d446280a316a2 0x240c35a84cd072e 0x7a44bd8a0913fe 0x36c39887b50a92)) (q (w 0xdb43e281a7003a 0x2b1c2ba87c28237 0x15e432441e986fe 0xda44ff829b0146) (w 0x1eac19f89c71226 0x1f1408d87bf03d2 0x1f0406d836d003a 0x69c0b987b50f72))) (q (q (w 0x287c412411b83fe 0x5ce5b8858113b2 0x1b6c0a583cd1029 0xdfc16c833b0dd2) (w 0x1ffc3e58821073a 0xd2c1af81e503e6 0x209c5ad812915ba 0x206c3d680db02e6)) (q (w 0x2d5208dc1ff0236 0xe741bf84f70dd2 0x1604559888682e7 0x15ec44181e98b06) (w 0x46e08d81f38f7a 0x266c52b80271435 0x9405e80fc83ff 0x14245ab84810922)))))) (q (q (q (q (q (w 0xfc40ff83dd08be 0x7fe1e1845507f6 0xf364498b7d1101 0x133631b863b1129) (w 0x21b443f84a503fd 0x127c2738a868ab3 0x191632288728c93 0x19140ff86491129)) (q (w 0x7fe2668559093e 0xf6c43e8a2710fd 0x286e273861a8c93 0x286c43985df10e9) (w 0x15b2543c5090c52 0x124454fc6310612 0x117c24c853b0bbe 0x2a1c43b8893112a))) (q (q (w 0x13340ff86490a12 0x14bc4cb845c83ff 0x177c47f838514ae 0x12942738ac708aa) (w 0x2a1c436887d10fe 0x2ace2528ace91ff 0x23fc43b88931102 0x2a1c2be48ff899a)) (q (w 0x22045608894950f 0x7fc47f8a871126 0x46c08c82ed099a 0x2acc44841ff8b02) (w 0x2d8a47fc87f10ea 0x23fc31d82ed0ab2 0x237411983968ab3 0x65430787270d9a)))) (q (q (q (w 0x127c2978537098a 0x18ec22a85590a12 0x2142119c35511fe 0x14ec54f45598b06) (w 0x236c24883a70bbe 0x142431d845f0932 0x23fc560887291ff 0x8cc2ac8b6916de)) (q (w 0x46c08c858103fe 0x5400686d283ff 0x18a455785070b7e 0x177c22a8a91132a) (w 0x1334440887d10fe 0x2a64184840e8467 0x256c50f83e11122 0x22522acc49f0a12))) (q (q (w 0x13342ac88931552 0x28241a987a08ab3 0x177c29784c509de 0x36c314828908aa) (w 0x46c24f850903fe 0x177c5b3892491ff 0x224c44a83d9081e 0x142424f855911fe)) (q (w 0x46c2c084cd0466 0x1566324857c8467 0x287c2becac11125 0x23fe2ac84cd16d6) (w 0x2cc431485df0cf5 0x8cc2ac850911fe 0x8ce08d8581099a 0x29a4284849f14a1))))) (q (q (q (q (w 0x18ec540887f1122 0x2ac443f467b8a2e 0x195c35748ff90fa 0x19ec53888fe94a3) (w 0x7442ef8aac8cf7 0x19ec2ac8b6b068e 0xecc2cc8a51032a 0x231439189c10c1a)) (q (w 0x25ec26286b5114e 0xd54510857b1206 0x7fc06d85810466 0x18dc50d41ff8236) (w 0x15662c188168467 0x208c24c88db07b2 0x209233dc81d0a12 0x18a42ef88ff8b02))) (q (q (w 0x207428488230c6e 0x23fe31d88fe9437 0x14bc31684571429 0x127c24a804111fe) (w 0x2074284882307b2 0x206c50d8827021a 0x46c0ff85590cf6 0x7fe2bf87b2821b)) (q (w 0x142424c88db1262 0x19ee086811b0f76 0x1f0433d8ac10f85 0x19ee08d810d0f76) (w 0x28244e384c510d1 0xd941bf87ab067e 0x4643e2863712b6 0x36c08d87bb0f5a)))) (q (q (q (w 0x46e086867b0f72 0x21a63dd893112b1 0x152c2cc89390f7d 0x1c8c4e0860d0766) (w 0x25ec35a88a7118a 0x19ec3dc811b06aa 0x43608687ad0f82 0x3da08dc2850e25)) (q (w 0x11640e340f789e6 0x18f44c2428585c6 0x19ee27a89ba85c7 0xf34477c63911dd) (w 0x117c26f889a91ff 0x2a844b6887f0dca 0x21824acc3c30a76 0x176c4d184f115a6))) (q (q (w 0x24742dc889f0936 0x16044ac889110fa 0x18e408c82ed0786 0x26162f2891c90c3) (w 0x13c44e3c5c50c2d 0x22442dc896a9437 0x1604324845f16ea 0xf340868861021a)) (q (w 0xa221e6c10d11fe 0x1b3a430c10d05c6 0x23fe00a8017001a 0xf34510c8611595) (w 0x202408d87d8879b 0x266c1a5835f12da 0x46e29d88d90e1e 0x14ec08d8a190c91))))))) (q (q (q (q (q (q (w 0xa145ae411b8232 0x117c24d889b0926 0xdd431e862d0a1e 0x5400b83aa850b) (w 0xf24528c41711b3 0xa141a343c9879e 0x160408d887d1122 0x1e8208dc3cd021a)) (q (w 0x2dfc568879b16fa 0x21fa08dc3cd0236 0x46c430428585c6 0x1e8208dc11b1596) (w 0xfd21a3c88515a2 0xefc214855f004e 0x119c1d786fd078e 0x10c1ec853b08ca))) (q (q (w 0x160443a43cd9356 0x43408d887305c6 0xd1e1a388928237 0x5c10b83ab0abd) (w 0x138c20b8015001a 0x25ac30d8b2d0b66 0x28ea10bc639120e 0xbb429d821705c6)) (q (w 0x131454d4217821a 0x18e4483861b0fbe 0x46c08682171126 0x85c5658861042f) (w 0x224410d86ce842f 0xb641e38a6f0fbe 0x1604401856306de 0x25cc391860b0b32)))) (q (q (q (w 0x27b41d481e503da 0x36c1768129099e 0x85e086811b042e 0x85c44282e309fd) (w 0xb8c5b54217821a 0x43410b8583109e 0x8d417942179442 0x1bb446e865f1232)) (q (w 0x36c4c4819f10b6 0x224210dc2170236 0x5c37742f38b02 0x2cb41b7c015001a) (w 0x247431685e50a1e 0x21e444483750c72 0x86e086821b110a 0x1e721d4cad11311))) (q (q (w 0x85c10d83a90522 0x1b4a08dc11b01b6 0x85e0068015002e 0x5c210dc4eb138d) (w 0x1604142429180ee 0x18fc4ad887d050b 0x4341ba810d0236 0x541d688da8237)) (q (w 0x139424c8569001a 0x143c59689a08753 0x26143dd83750c5a 0x4343e087c50c72) (w 0x46c5bb45698236 0x1cf416b809c8ddb 0x242c0a189670b32 0x1c8c3d587a70c16))))) (q (q (q (q (w 0x28244b9834b06be 0x4a426789ed03ca 0x1e1c086837501b6 0x46c3de856915a2) (w 0x15d417187c285af 0xb5c3dc86ed0f7e 0xb5e08d810d0f82 0xdd416b863f12b5)) (q (w 0x436086811b0f76 0x91208dc4670c0d 0x1a1402e88a3138a 0x40c0898b5114aa) (w 0x48202ec0db021a 0x229c4da86c91362 0x95216bc2f10d6a 0x47c083813f0006))) (q (q (w 0xb0c03f80a306d6 0x1b8434f86a10d4a 0x10842d384c90cfa 0x280c584859d0536) (w 0x2ae41c8860d0c1e 0x5944da86c90e46 0xbc435686b5114e 0xd540d3810d045e)) (q (w 0x1c8c549860e8007 0xcca12ac49b08be 0x269447a813f0b0e 0x5ec14d84210992) (w 0xe44306860f1406 0x1b2439181211572 0x229c0268165136a 0xbc435786ad0d6a)))) (q (q (q (w 0xcea026c355034e 0xcfc404837f15ae 0x1f641598904827f 0x20ac55c804710f6) (w 0x89c48186af0aea 0x15a60d3810d10fa 0x26742d985c5042d 0x167629d83c312da)) (q (w 0x167433ec57510f5 0x15a643e85690192 0x4fc2b4857f1091 0x21f4440887f044e) (w 0x15a6086811910f2 0xdfc3c8801716a5 0x147422383f1077a 0x48440186870df2))) (q (q (w 0x1d1408185030a1e 0x124c1ec8923091e 0x181a2cec45f0936 0xdfc59a86e9080e) (w 0x1e843ef880f1292 0xd441a9845f1126 0x1d3444b469f867e 0x32423f86a188da)) (q (w 0x1a7c1ec859d0e8a 0xd441a9845f0936 0x21322cec1a7067e 0x214234fc57f0aea) (w 0xc52356c88d0af2 0x1a7c35646af86fe 0x1bb622f8b750d5b 0x101a2cec5690b3a)))))) (q (q (q (q (q (w 0xdfc30389bb0dd2 0x1f7c40784f5166a 0xdba37cc8930f42 0xcec37485cb0296) (w 0x202c27a837f0c3a 0x167444486710fb6 0xd4c1a8833f0df2 0x28122cec56908be)) (q (w 0x32406983c90d42 0x15b42f282d714da 0x89c08c853b1356 0x34c3504671821a) (w 0x1d142a18a3705ae 0xf6424989230ade 0x434113845f0936 0x19c60d386710d5a))) (q (q (w 0x28dc3a6c4f106dd 0x15bc3a2850f0a86 0xf642498923091e 0x212a424c45f0936) (w 0x89c42488618afe 0x4343388889110e 0x292c4a488988ce3 0x19c444988851122)) (q (w 0x4fa2b4c5690b3a 0x186a09fc87d044e 0x12342a7459d8c6a 0x1a842ce88130d5e) (w 0x89c2ef88050ae2 0xcfc09f845f0df2 0x260a338c35306a2 0x5141c283db1316)))) (q (q (q (w 0x89c31a8ac70ae2 0x1a862ef89971102 0x1704006821d0489 0x18042fd8b27015e) (w 0x2d7431482e10a1e 0x15e4429421d8c6a 0x15b429d821d111e 0x89c548880515b2)) (q (w 0x1a842ef899705da 0x1acc2a846f9821a 0xecc2cc81f505de 0x24b41fd86030fbe) (w 0x2d74170806308b2 0x126c4a484931116 0x154622f8635021a 0xbc41f388410d69))) (q (q (w 0x13d43d080d31402 0x222a1f3c1a7098a 0xf9c44f86b38af2 0x21f431a8551109e) (w 0x19c437c8893110a 0xf9e08681190ad2 0x29022a8c57f102d 0x208c40e845f16ea)) (q (w 0x2a4410e456987ce 0x177c4028997043b 0x89c5ba8569104a 0x208c40e882708be) (w 0xf9e08682ed07ce 0x15a638783db1439 0xfae23f83eb0905 0x19c627084f3042d))))) (q (q (q (w 0x15b41ed860507d6 0x177c06488050ae2 0x21ec2ba887f0006 0x89c568879b0ad2) (w 0x43442c882f10f2 0x321f5c3e706aa 0x143c2a18a550782 0x124c247856f0e8a)) (q (w 0x117c24d832d07b2 0x43437683c1844e 0x108438346f987d6 0x183c258826f0b0e) (w 0xcc419782ef0c1a 0x1b1c0b288a31172 0x20341b283910d8a 0x2be424486af062a))) (w 0xd5442f88370f3e 0x26f88be 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,66498742336053757865033852),(1,20771459314108126765971286507915517972),(2,14942159955973048942596),(6,128657491853445),(10,128657491853459),(11,128657491853475),(12,1080952980809744496),(14,382835107532316677),(17,128654404575399),(20,544758907138932214984833548421),(28,153933775577095),(30,161631296618535),(38,20771155021011576186143378911132811270),(40,9740205152083120300036),(43,972890232943943813),(46,2397603725111429610640284270986173543698833433),(51,756688309946753156),(52,900826040091615384),(53,900812294652502148),(54,66498742336053757865033769),(57,296760788041313190439944448717391366594693),(68,131951596216344),(71,309519165702428369790238531609),(78,95668115996806),(93,1878015339741216787),(97,117658147291287),(114,64382716314343088936083592),(123,972894631258988677),(127,435807185773713844138603446325),(128,35893456212645044486814573693890527364),(130,1139541009463378020),(131,152834129715218),(132,14794640053176776130566),(134,11274723353),(139,963857191877664914),(141,15168364691),(142,8191345281055679832221),(148,4612122914324044087316),(159,7895967655451959992373),(162,140753663484063),(178,3383611),(185,1139532214310379677),(186,1585320401322631191),(190,1040449723905744954),(194,842261651340263558),(199,963871486468358293),(204,141304223629408),(210,12953493652),(212,39881140239588785163145766921679732761),(216,69823915659910077955506240),(220,68010268698602296885641361),(224,8670987623278172209315),(225,13422878761),(227,633898146049189266215732322480),(230,1008911880453062808),(232,13423149191),(234,234971556453909827041467599720072984241217294135508996),(235,1445708812404367385),(244,125909114552361),(247,1026938374327705637),(248,1878069768452743204),(249,15033761888),(255,109962437992488),(265,105015240040582),(267,128657491935436),(269,1153060608197533901),(270,344405803145155657046968215192072640315526),(271,201218144985134),(274,6789181034780523896965),(278,1035923583082487970),(281,16980386005),(285,69823436044569111323549849),(286,8449442045159869276297),(297,12147916837),(298,126945144118864989932986428),(301,1031417784297619619),(311,1434586455746910984963085167884292651411127608458137042972),(317,4612100385331260817440),(319,131956696973353),(320,8892344074403931488409),(322,127007955886121),(323,104466155413667),(324,16107995177),(326,68010268680586249578479773),(327,1071983720075550921),(328,8117490718327281189009),(332,3579091735398232334356),(338,5192920852858663152769380208246983),(346,23575750718060684598444038),(351,38053532912196205563828889160620933173),(352,11806425149670294986797),(355,106115422945446),(356,1085464828586475654),(357,127008962560169),(358,563000536660934676),(359,1085473624947933318),(360,1139539363417579677),(363,50172819860981809840070676),(364,104466155282579),(366,869297543762387078),(369,16175128769),(370,37782510914149167978217497),(371,1080969475564863656),(372,594269254085509574181585731748),(373,1135039063399366828),(377,16108011561),(379,71335146784396223059501076),(387,69823915691448472776024249),(389,9445818456959310553289),(403,129757876101189),(406,1040450275608436883),(411,118210252177555),(419,9298194964219680956441),(423,1711436584387567645),(438,4612122914324849532953),(439,1053965472738410592),(440,1085473625417842848),(441,633893310309008304103740407942),(443,105564458917952),(444,1035927430970384412),(446,118780098020886115820675078),(449,105015910989958),(453,101166882300039),(454,455612107276880920223938715668),(460,68725181423645),(461,55617266198335830102474780),(462,12550774947),(466,131403183644834),(467,15436677319),(468,70730462482209603961151701),(469,887298196832829572),(470,109412279795844),(471,950348591616016516),(472,1022406185653944452),(474,12544240880419003080729),(475,1012660644502643295159494787078),(476,10330469437794794242065),(477,11953940561512800755716),(479,1062976521022054601),(480,1040449725718405289),(484,1053968221517553861),(485,1135012670756855861),(486,4746655844771576952659008524927060),(488,1026937276964864197),(489,954875284611965060),(490,1026932878649892996),(491,1026937276696404100),(493,14362935495),(494,15436792007),(495,1008928926708973726),(499,8265100717303947239449),(501,571996005891909942062975721497),(514,14942340130748496445506),(515,1053968771944571042),(516,923326993851793540),(519,8523395679932774949014),(520,986377388634980484),(521,1058434982672908420),(523,128657491853447),(525,186922681606164),(526,562996686625153049),(529,765116163620029265411320487961),(537,1040453573069488278),(543,1008921229187940496),(544,117110941851805),(545,8707655931444424056965),(546,12147957908),(548,12396716465226405969936),(550,56220954281838906400981132),(558,1004400035360940166),(564,1053968771944571045),(565,981902380739747986),(573,71335072961464259262980300),(585,118761685926023),(602,1932095923363209242),(611,6863004036023486423098),(614,141302344679536),(638,1135030266232471708),(639,131956428505129),(640,132507124900030),(642,192420910940190),(650,1080995317913796782),(652,84627943648315082530856985),(675,1076457628526428294),(679,15973728443),(680,109964048605248),(683,76473007690320084378886292),(684,109964048203817),(686,8707903660212067082409),(692,571997517049184446059819532341),(699,131956832239784),(702,1135039612349767804),(708,1860047126492176426),(717,1582206231492877007833734664232964),(718,16980517084),(722,140754468872427),(725,1085493416425791651),(739,1139541012214743084),(742,125906430894249),(744,12349391007),(746,963869837402333336),(747,1139532766214004890),(748,1085496718316462281),(753,1085498912440189062),(756,140753260495023),(758,8634089657919538003996),(784,9482666904162317967510),(786,9482599349617010606233),(791,855776848201777286),(802,1031440876390187092),(803,14352044320389790793794),(804,125908444315760),(805,14647012050793696116740),(806,544758907139085341769740632196),(807,14794586003383372529668),(808,980554900165229981190756499462),(809,3318039),(810,15089733908562725355524),(811,11806208974137992675337),(812,1135033562819960885),(813,1391681011582730300),(814,3514653),(815,3547417),(816,567045152502920110435027959940),(817,3350793),(819,3219725),(820,3350797),(821,14351918195407746891782),(822,14462598659850004201478),(823,1896038535417593891),(824,1053963823202607261),(825,1860009738398629923),(826,8707655931444088512657),(827,3547437),(828,3186967),(829,1139536614101721245),(830,15302574193),(831,130307900031163),(832,990912329042010260),(835,3449113),(836,571997516532545009258778001554),(837,3121433),(838,1085493417432490157),(839,3416349),(841,9335119983066211024996),(842,3547421),(843,1080992568060772464),(844,14499618272979467206722),(845,3350823),(847,15302459505),(848,1085494518151979132),(849,3416365),(850,3350847),(851,11252865191024542220294),(853,89070240825351),(854,16107995336),(855,12550717590),(856,89070240825423),(857,15436906569),(859,774708206148550700),(860,756693807639068712),(864,1026909785281298532),(865,729668911339962396),(870,3547457),(871,126454710026372),(873,117658617004164),(874,3252549),(876,810737003167514676),(877,864780198695960640),(878,14610298737421724516418),(879,729666712316706840),(880,15053020595190753755202),(882,1139541013222342768),(883,1878069770600488980),(884,129205368479917),(885,1134996176338190460),(886,1080990918592078024),(887,1008895386771816544),(888,954852191243370580),(890,544758000333823975430472908932),(892,594281042588165994086406725657),(893,3514721),(894,1053962173800874068),(895,2629913),(897,65894279507321682803384404),(898,209460992057380),(900,8855464068462991482920),(902,62870636635070970534658181),(903,69823915650907823751528501),(905,1532074),(906,1067470223769706644),(907,15772459218),(908,8043699254927503499411),(909,129758144553130),(911,4612172460518827106333),(912,8892344074404938121361),(916,123156577427552),(919,125359359328352),(923,4612194980714980483113),(926,1556615),(927,2892057),(930,15772475590),(931,837764099160416317),(932,8449626715836416032900),(934,76473192175779618567659616),(935,132506655146150),(936,9335106465118356217914),(953,37782916774043986845630496),(955,1022439175701061830),(968,1053962173263740972),(971,120409275457693),(984,544759510605740353169678114956),(987,125909248548901),(998,425883413369146834369548369936),(999,70730351774720264464679044),(1002,1139541012483776624),(1012,101167217746067),(1015,1053962173263806516),(1024,837758600931737658),(1025,1523770),(1026,132506923622566),(1034,1053962173263904832),(1036,1040456873416376361),(1044,132507124900055),(1045,96718234970215894344900633),(1046,815240603533221972),(1048,9335119983066211024940),(1050,77380144799411771899748512),(1052,1153060609002799277),(1054,14094213283),(1057,1035932928931324066),(1058,564568365581883697541063024665),(1066,963874786412527767),(1067,101166211080339),(1069,1531277205324406809),(1072,123158725009504),(1074,99516809420948),(1076,8302034747748785651752),(1077,1135035763589218428),(1100,16108011748),(1101,8449599695888792043721),(1102,1040432680804884616),(1103,1153060609002873052),(1104,1013405584475791494),(1105,3416373),(1106,9445818464106471301265),(1107,3449141),(1108,7969961814928219381896),(1109,2150158270771006118228631549427716),(1110,3416405),(1111,176477790969876),(1112,1932097572764876832),(1113,1026915284316102803),(1114,633898146602641110428921700497),(1115,77380144799411771899379857),(1116,3416445),(1117,3121473),(1118,176480005619772),(1119,1013428677844312262),(1120,1715907196317302816),(1121,71335257271255916770336908),(1122,3514709),(1123,8449581680389965250708),(1124,129205166956698),(1125,1085493419445756077),(1126,140752321208510),(1127,37782916774041237596774441),(1128,117110136406173),(1129,1008892082800304153),(1130,1013405584475758726),(1131,1711436583582269469),(1132,8634058123378244501636),(1133,999917878962200774),(1134,3547445),(1135,1873515038850072596),(1136,130857387729062),(1137,12986944728738130567197),(1138,117110337872019),(1139,118211795796121),(1140,4612122919274463854624),(1141,1445708813008863264),(1142,99516943638678),(1143,139102516682909),(1144,8302007727800892956829),(1145,963871486669775000),(1146,2150158270771006118235229424582662),(1147,1004422574141300882),(1148,9445818464105330647209),(1149,959351393092796563),(1150,140754468872365),(1151,128658297274572),(1152,954858789118541908),(1153,176475643224084),(1156,101167217713299),(1158,101167217844387),(1159,963857191877664917),(1160,101165875511440),(1161,2398342471100536193044),(1162,209463139803156),(1163,12953518230),(1165,106115624018070),(1167,101166412488854),(1168,1031448573777617060),(1170,140753663484094),(1171,1040424433662238856),(1172,8892344072204908527752),(1173,140754468577477),(1175,101167217877155),(1176,110514274631720),(1177,1139536614974136484),(1178,1139536614974202029),(1179,99517413482644),(1180,129757876101316),(1181,6899879515820515369094),(1182,68009493651589786521206920),(1183,8449437544859045273736),(1184,1135001668459929653),(1185,9297843596031196307480),(1186,140750441873542),(1187,1391648023146627120),(1189,106115691053190),(1190,837764093053476917),(1191,139103993372892),(1192,1022438076189417620),(1193,12550865046),(1194,1040434329870999715),(1195,55617081735402543207702664),(1196,9335092958719332917360),(1197,140752589611198),(1198,139103322169534),(1199,25692182716771858810929172),(1200,1031425481885687956),(1201,9298167914030587977789),(1202,9297996750854388424749),(1203,12550791341),(1204,129757741351075),(1206,1062975421309165769),(1207,12550660253),(1208,842268248611356806),(1209,3449173),(1210,187475121897532),(1211,8412490009117514285197),(1212,1153054009718071465),(1213,1387155418501259289),(1214,130856582103227),(1215,1387144423317872676),(1216,1040449725517078681),(1218,140753260830913),(1219,132506655146153),(1220,1277980),(1221,1085464828318040198),(1222,7969952822025031721093),(1223,990912329042010308),(1224,1441240395807178812),(1225,132506923622598),(1226,9445872508952140144848),(1227,15973802119),(1228,1031448573777354885),(1229,1040457422299799716),(1230,1139531116543770772),(1231,797232802361991302),(1232,1053962173263708200),(1233,1153060608667246805),(1234,23576378033472625478598662),(1235,828761848849531013),(1236,37782916796561984982482969),(1237,1040457422434017446),(1238,118209849376921),(1239,11363577191111498047513),(1241,1031448572972007557),(1242,3514649),(1243,119859250946199),(1244,12953518246),(1245,139103590645933),(1246,104465954054307),(1247,77379554490087314501664913),(1248,1531270607113986073),(1249,544759510605645776477924524178),(1252,118210252177561),(1253,626469296887594295900194971688),(1254,1022435877098930329),(1255,11806208975238712238105),(1256,118209849376915),(1257,125906229502100),(1258,12148121769),(1259,15369412777),(1260,141304223629376),(1261,12953493668),(1262,127006345199785),(1263,9334975835989278490781),(1264,176480005750844),(1265,2271830445472209030955562512285702),(1266,12349259839),(1267,117110337872029),(1268,4612172453920414867481),(1269,76169337240737896247361660),(1270,1531292599292960788),(1271,12953493525),(1272,1711436584052023349),(1273,8301994210404001357972),(1274,131953475354665),(1275,990910129817329812),(1276,16912449577),(1277,19647258394216945212899336),(1278,9445818463557386895536),(1279,29319587364914252795289608),(1281,1711436584387575837),(1282,67707963425188350933532820),(1283,837768495126552637),(1284,414377898989232148),(1285,9445602264933327020201),(1286,15503868067),(1287,138551887888425),(1288,869290396399935622),(1289,8117346601489669456017),(1290,12818972806),(1291,8892235968219517862033),(1292,15168364757),(1293,1153060608197435597),(1294,127008962560166),(1295,140754468872421),(1297,193520556695584),(1298,4612172457768705761316),(1299,132506655170758),(1300,127005942423702),(1301,12752191623),(1302,1040435979876638870),(1303,563000534513328169),(1304,92369178206232),(1305,1135036313747824852),(1306,231453372358724),(1307,68614657803417266240544902),(1308,8449577152597792981016),(1310,1080989263283986477),(1311,14647165196274395291652),(1312,125357211394112),(1313,995414278663643334),(1314,12349333657),(1315,995415928669397190),(1316,1445673074249875476),(1317,15436677233),(1318,6789122479188067115144),(1319,105563384447016),(1320,1053962173263945860),(1321,118210252177567),(1322,89070240841860),(1323,1153054011261845680),(1324,855785095948386448),(1325,106398385283837611307434014),(1326,121510733267131),(1327,15772475602),(1328,990910679707459780),(1329,9298226489421435977940),(1330,792728653180010605),(1331,127006345027734),(1332,129757741736132),(1333,14362673265),(1334,15168397527),(1335,129757876101284),(1336,9445746396616157896864),(1337,140752589611201),(1338,1085497268072095920),(1339,8264956585624875040796),(1340,1085493417432424612),(1341,1085493415888846917),(1342,123156577525856),(1343,132506654916774),(1344,1157550456076796000),(1345,11806208974137992618001),(1346,11806479192865823391789),(1348,864790092890742843),(1349,129208120230078),(1350,1153043563149648039),(1351,125906430894253),(1352,15973802147),(1354,815240603533221967),(1355,140753663516894),(1358,12349390871),(1360,1139543212379906244),(1361,8855500104410057277540),(1362,1085494519158710445),(1363,828761848245592197),(1364,1085494519158989001),(1365,12987070831177568526368),(1367,1153054011597578448),(1368,9445818463007362785481),(1370,106390084249006641368277017),(1371,8744788083430233243692),(1372,11806353092076122800153),(1373,1711436585058664493),(1374,309517654397435780976299286553),(1375,9445818464107209531561),(1376,132506655138007),(1377,139104395829405),(1378,752701397534941437366261555216),(1379,139104396042430),(1380,118208842743961),(1381,15436906537),(1382,127006345076889),(1384,563003283292266521),(1385,70730204146705234585125013),(1386,125906430894243),(1388,1071983719337238694),(1389,8523427179288354660498),(1390,1135012669683114037),(1391,4612122919272316141597),(1392,828755251310133393),(1393,1711436584387780668),(1394,127005942374550),(1395,140752589643966),(1396,1031441423998886021),(1397,16040943826),(1398,1035933478955130929),(1399,7822284272946888998961),(1400,68915450169053607925415964),(1401,12349464745),(1402,1507463),(1403,68916741670855888258367620),(1404,579424855127228824541048578196),(1405,229256563753020),(1406,7785341243557791547526),(1407,64383085249239957564981382),(1408,8302034752697191866522),(1409,1017933376916193426),(1410,17181819067),(1411,8412530538214551486492),(1413,8117409651884117090444),(1414,122060220711059),(1415,130857387237539),(1416,8302034752697527656605),(1417,102816686661801),(1418,990910679573217413),(1419,941344691298836612),(1420,129205167038618),(1421,828761848581095557),(1422,828761848581136517),(1423,9298244510966569345148),(1424,9297974259800998035580),(1425,9445746396616157560985),(1426,1031441424804323485),(1427,1153054011731583152),(1428,140754468741277),(1429,116561655005225),(1430,17181941965),(1431,109962437894184),(1433,959366238043398301),(1435,125358554021972),(1436,594278926525111169942412984385),(1437,15436292247),(1438,125356406538292),(1439,131956697530480),(1440,1031445275377049801),(1441,1022439175633813654),(1442,8449568168490229342342),(1443,12147990681),(1444,229256563884092),(1445,8486358053504381370518),(1446,8302025711408915816588),(1447,8117540287062857556101),(1448,84628386424216047893815318),(1450,8634071634176657285282),(1451,8449622213886928822429),(1452,6899811953029072076932),(1453,623985859952257842552139849753),(1454,1153054010187579526),(1455,16107880489),(1457,15302574121),(1458,139104396026076),(1460,14362935337),(1461,16107765801),(1462,15436677161),(1463,15302459433),(1465,995377439654248501),(1466,15504023762),(1468,6862945435895573422120),(1469,125355600453672),(1470,127008962699477)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2369179,get4 s2369179 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2369179 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22e40f8854d0c19 0xc541b283910d8e 0x15e43c98af90912 0x2b440d3845f06aa) (w 0x2b4416b80c904de 0x220a0f8c355034e 0x14ec0f8884b0af2 0xf042b688050ae2)) (q (w 0x17bc1f583e7044e 0x7c637c85df021a 0x117c24d83c3057d 0x222c15fca4b04df) (w 0xb5e43e83550aea 0x132403f80a514b5 0xe4414d8651158a 0x1c9c39286cd0df6))) (q (q (w 0x18344d486a90de6 0x1534002864f0c96 0x95445382ef03d6 0xc06480d7019a) (w 0x1d7c1aa826f1116 0xb5c43e88631076 0x1c5c1e44003834e 0x143c47484c50906)) (q (w 0x1622f8b0d0a06 0x336367853f0c0d 0x15e44458ae9000a 0xe9c427804d0192) (w 0x21f40d3845f0006 0x221441d8863068e 0x4341aa81f10ebe 0x2082001c3e70c12)))) (q (q (q (w 0xf0440b8b750af2 0x16411881d08be 0xc32001c10d0006 0x1361138375063a) (w 0x7ae00180d7821a 0x26d40908103061d 0x67c1ae82f10d6a 0x282c3d087df01a6)) (q (w 0xc741ba863911de 0x10c16340d3821a 0xafa0f8c31d05ba 0xd1c0f8880f0696) (w 0x34c449887d021a 0x9560f58003110a 0xdc41c580691421 0x9bc12a889105be))) (q (q (w 0xd1c0f8880f0696 0x21f408c80d31126 0x22140868003063a 0xb7c1d0406983d6) (w 0x222c2ba88910c7a 0x7ac1ba831d00d2 0x19d2001c10d0006 0x81438182d30b96)) (q (w 0x1cf4378814b12e2 0x1c4c4aa82d90676 0xcfc3cc87d7100e 0x1a640d835306a2) (w 0x2092069c13f1039 0x113202ec05d1482 0x9941fa87130062 0x17416980b1016a))))) (q (q (q (q (w 0xec404e805500e2 0x150c18a8113022a 0x2b643a2856f0bd6 0x43411389ab07b2) (w 0x1abc2458606827f 0x89c29d8a1d1006 0x7ae19f86ad021a 0x34c0f585511049)) (q (w 0x1e3a0f5c119021a 0x253412ac7ff0692 0x17416982650e26 0x1d144d5813f013a) (w 0x4542a18ad90bd6 0x89c1ec856f062a 0x1a40f5873d021a 0x46408680d30006))) (q (q (w 0xcfc4034069958e 0xb4c02e413f9036 0x2cb430c84970b9e 0x188c31386050a86) (w 0x2b643a2856f0bbe 0x43411383d91356 0x201410e426f942a 0x8762ef8635143e)) (q (w 0x34c176826f03d6 0x4fc08682270232 0x4fe001806906fe 0x4436d833f1001) (w 0xdfc09f800f000e 0xd5443b406980d2 0x154122413f9036 0x25c44f582d3040a)))) (q (q (q (w 0xdb419f89411026 0xb4c03a8a6483d7 0x1f2c39189710c16 0xd7c0f289730ffe) (w 0x4a426789ed1512 0x43417681eb104e 0xc09f80db15ba 0x1d9c1b686da8253)) (q (w 0x7ae00780070022 0xdb4137c33f1025 0x209c54487fe857f 0x7ac094837f057e) (w 0xbb40348227027e 0x32034c003021a 0x52c10282d313be 0xcec367812992e2))) (q (q (w 0xdfc37482d90e7a 0x1e843ef880f073a 0x19641a98351067e 0x1a608680691046) (w 0x6a20f5c17f1349 0x15d42bf88711356 0x206c0d4c87510da 0x2b1c0348003045e)) (q (w 0x166a15fc10d044e 0x288c1c883e50146 0x27fc5a88397003a 0x26d4086822f034e) (w 0x270445386c90df6 0x764bd86b5118a 0x15d42bf81b11041 0xafc00e881d104a)))))) (q (q (q (q (q (w 0x2b1c034810d044e 0x24410e81a88363 0xbb440d886d1202 0x89c0348003045e) (w 0x6c41c28387021a 0x2d402e8496843b 0x177c31386050a86 0x2b64031856f07ea)) (q (w 0x43411383d91356 0x27041d9801d103a 0x1a44bd86b5118a 0x1760d88a15043a) (w 0x2084550857f1049 0xafe4e083b3076a 0x15bc31380411685 0x205c1ec8ad900ba))) (q (q (w 0x1ad440e88c5057e 0x6c410e897b003a 0x176086822700d2 0x21c42ef857510e9) (w 0x6a20d8c9ab15b2 0x21c429d856d0bbe 0x21b40d888470af2 0x89c02e8b5b003a)) (q (w 0x1a4001810d045e 0x21cc00e882280bb 0x76001806900ba 0x1ba439e81290ddd) (w 0xdfc16c89550676 0x1e7444487db1016 0xd4c1aa8351067e 0x26ac425405d903e)))) (q (q (q (w 0x221c2ba857f1106 0x212c29d884480d3 0x1a42ef8ad90ada 0x221443c822700ba) (w 0x76001810d003a 0x1c367405d81ae 0x18e44a24069801e 0xd2c0f8880e8253)) (q (w 0x1a40948893068e 0x6a61ba831d137a 0x282426781291125 0xc744de80690352) (w 0x21cc44280db06ea 0x434001801d00ba 0xd4c19f878c8007 0xdfc594801d84aa))) (q (q (w 0x46431b80d312b6 0x91202ec003021a 0xa405783ad03ee 0x27445082d3051a) (w 0x255a014c4e90bd6 0x89414683ad015e 0x285418288a105a6 0x4540148633070a)) (q (w 0x117c11384910226 0x124c284849911b6 0x21aa014c49908be 0xb4c0a580b708a2) (w 0x25c419d807900aa 0x209c19f881313d6 0x1ffa034c3cb15ba 0x2a241aa80ff1276))))) (q (q (q (q (w 0x17942f588a100d2 0x4fc28482ed0c66 0xa656e83cb0052 0x1ffa034c26f104d) (w 0xbb40348a8906aa 0xdfc39e802880d3 0x46402e80d300d2 0x256a014c003021a)) (q (w 0x18dc407805d86fe 0xc4118659067e 0x15ca014c02910fa 0x19f2069c5e50a82) (w 0x21fc2f282170436 0x2b1c4ad862b15ce 0xa07fc0030c6e 0x171c17b413f8466))) (q (q (w 0x240c2ba82c110f6 0x1a84436887f01b6 0x1824014810d103a 0x15ba07fc0ff06ca) (w 0x6a624f83d90eee 0x6c643a857f108d 0x131400186370c35 0x6a40d880db1412)) (q (w 0x3fc28486290bbe 0xa40018637027e 0x27207fc10d044e 0x11540a288a512f2) (w 0x265c2ba887f0c76 0x21fa09fc56910f6 0x21ec09f85df0aea 0x29fc43f413f8ad2)))) (q (q (q (w 0x4fc1ed81b18aea 0x4fe440856910f6 0x150451b84d90751 0x117c249856d1522) (w 0xc08682270932 0x7c42ef86ec83e3 0x12641e0845f0922 0x89c001813f0a12)) (q (w 0x4fe07f8029021a 0x177c3ec85a310fd 0x152c43d88e10aba 0x270430683b30b32) (w 0x1ad445388c50e46 0x434440886d12f6 0x238441486ac83e3 0xc0f885090352))) (q (q (w 0x214c2bf889483ef 0x168c2ae87d08437 0x270430683b30b32 0x1ad445388c50e46) (w 0x15fc086884712f6 0x21d4211897a843b 0x86c356853b043a 0x14240d481f70bbe)) (q (w 0x434113800303e2 0x3fe01480ff027e 0x180a09fc6370c51 0x16642b18929047e) (w 0x131423a86110766 0x6a624f84550a5e 0x131428a85b30c2d 0xe1406d8a09143e))))))) (q (q (q (q (q (q (w 0x8cc09f895b10e6 0x21f428480290c6e 0x26620f8c0ff0006 0x136407e8ad30a7a) (w 0x2d5c44d848109ca 0x12441d381130786 0x3f624c845f11b6 0x22441d3863b0351)) (q (w 0x1f7c36785a3161a 0x158c106820703f6 0x270430683b30b32 0x1ad445388c50e46) (w 0x3f443980db12f6 0x46417681f11126 0x21f42848029021a 0x226407ec0ff0006))) (q (q (w 0x13640e341a981fe 0x18ec22a898b0a5e 0x12441d381150352 0x126422f88db0926) (w 0xc43e8509021a 0xd944c8410d81fe 0x45631b895b14e2 0x454449854b0c19)) (q (w 0x1c8c1da89c1109e 0x229c26288c50d92 0x36c4bd8a090d6a 0x3f4445810d10e6) (w 0xa407f887d1046 0x35e06b80298006 0x18fc06b8a7310f9 0x1dc2001c0030052)))) (q (q (q (w 0xc8451440299286 0xbbc3db846e81af 0x1c9c39188dd12e6 0x214c06dc4cf0c1e) (w 0x18ca07ec84b108e 0x18404e40ff87be 0x4560cd81d4821b 0x18ba0cdc3a70c49)) (q (w 0x294a0d4caf5142a 0x15ba0e3c09d142a 0xc0c31941d58452 0xf6c1f48aae83e3) (w 0x7de51385b91542 0x17e40fdc0b50bf5 0x177c2dc8b5d041b 0x87646a89be8437))) (q (q (w 0x2d7422a81c50a6d 0xe9c248845f054a 0x43c2508509092a 0x14c45b9893c844b) (w 0x8ce0dd845700c2 0x227211fc3210351 0x272c3d342459316 0x5c36042558f0e)) (q (w 0x32137c00d002a 0x81c499428d8bca 0x24ac05a843e840f 0x2a8414785f90bf6) (w 0x143c31440b58a76 0x9a61348292854b 0x27c215fc42b09f1 0x2632160c34b0e0a))))) (q (q (q (q (w 0xc8451642c7879e 0xb762c1877485af 0x16043c185df051e 0xbc629d80030ef6) (w 0xbc417bc57b0efd 0x19ec3ec42f18006 0xd4c1a888810f36 0x1c3c440431d86aa)) (q (w 0xc742c0864912b2 0x16e405a431d90da 0x1d1411483cc816b 0x2cac1ec89811356) (w 0xc76178831d16fa 0xc7440e8b7d1035 0x297427b8216863b 0x20244dd837f0dd2))) (q (q (w 0xcfc440879b0fb2 0x20741aa835306a2 0xcc631a81f6865f 0x21fa1a3c58110fe) (w 0x7941d9858114f2 0x23744b982ef08de 0x28bc39387230fb2 0xd1c44084cf15c6)) (q (w 0x2042197c879065e 0x18d43d187e102e6 0x160455b86190c3a 0xd441a983550a92) (w 0x6dc0984173867e 0x25c407580530263 0xf2c3b3837f13d6 0x5cc1a3c06915ba)))) (q (q (q (w 0xc74197810f06aa 0xf1c534417385e2 0x10c11486e5075e 0x260419689ab08ca) (w 0x86e31a821a8693 0xd2e1178b6b03a2 0x321a4c5810692 0x144c1d7809d00ae)) (q (w 0x1194021822b0452 0xcb44d5840f0e8a 0x15e08783d91302 0x3f629d858301f9) (w 0x5cc02b834908da 0x5ce18e832f05e2 0xcbc0b980570ab1 0x2d8c0b9c2f1063a))) (q (q (w 0xd2602186ae863b 0x2dbc1ec89cd1031 0x5ce18e817305e2 0xd1a098c0eb0261) (w 0x7dc5af431d86aa 0x7de0b98b630c6e 0x2c8c275800d0f9d 0x1254232804511aa)) (q (w 0x43c28486370922 0x142431485e50bd6 0x5cc178863703ee 0xd1e230860683ef) (w 0x2d8c1aa870f16d1 0xdcc31d8b5e86bb 0xdb64cb856d0456 0xdb21b8c5df16bd)))))) (q (q (q (q (q (w 0x13141b88b690a76 0xbbc45387230c1e 0x38449e436d86aa 0xf1c1f683ad0216) (w 0x1d142da8a910ac6 0xa045af43718bca 0x13b410b42818376 0x2da41b8828109ba)) (q (w 0xdb40f281ed0fb2 0x21b41cc879b0376 0x7b64408b6306ba 0x18ca140c10f0639) (w 0x2daa18ec5eb070a 0x1424087840f1582 0x5cc17881f703da 0x43c207855883db))) (q (q (w 0x5cc0f6881d0a12 0x12a45b4417385e2 0xc3bd832f10da 0x2da20f6cb6302e6) (w 0xc3bd81ed0956 0x2b1c04441ed82e6 0xc014876f06fe 0x128c1a54029867e)) (q (w 0x7b40b980290113 0x5cc01484a316de 0x1cc01a41f783da 0x3450984270856) (w 0x52c029807901d6 0xcec4f589710286 0x1d9c1bf87130dd2 0x7dc03483cb15ba)))) (q (q (q (w 0x1e0a014c3550052 0x7de14780538bbe 0xc29d85810696 0x7b40b9808903da) (w 0xbde00182f68113 0xbdc197c4a316dd 0x2240f6817305ef 0x14ec50c81ec8113)) (q (w 0x12bc2c081f68697 0x7b40b980030696 0x128c07e41f78a76 0x2240fb81ed093a) (w 0x5cc17b81730052 0x128c2ac402983da 0x7b40b980030ee2 0x127c16e40298052))) (q (q (w 0x5cc0f680290942 0x28ac09440298006 0x157a044c375063e 0x43c48d40fd8062) (w 0x5cc142802882e7 0xa6178802906ea 0x14c4d5857f0ee9 0x177c56c405391c2)) (q (w 0x15e42ba87750f06 0x1dec02981738efe 0xc0148769044e 0xa456687ba83db) (w 0x2b6c08580d683ef 0xc8429d820705d2 0x251c4bf4285844e 0x249c12481e50566))))) (q (q (q (q (w 0xcfc113832100ca 0xe14142867c85bb 0x1eec350887f03ee 0xa160f686090052) (w 0xa6202bc4a300ad 0x274098878701ba 0x1cf418a805b0456 0x1ee435c85030a26)) (q (w 0x128c473832d081e 0x299c16b80291262 0x15d43df405b821e 0x74410d87c28263) (w 0xa402b87b30afe 0x4c601481310437 0x24c425189cd051d 0x1f0c2ef85790f66))) (q (q (w 0xa410d87bf0262 0x43c06b828503da 0x7b404481ed050a 0xc0fb877a8113) (w 0x28740d8887a81af 0xdfc40482dd07b6 0x1dec40e80d706ca 0xa43dd82270006)) (q (w 0x1eec19082271372 0x35e01480030ef6 0x14ec5be80db0f71 0x1ecc5bd802906aa) (w 0xa4001876900b6 0xe3c08a839080b7 0x59436680df01a2 0x1c743938a090582)))) (q (q (q (w 0x3461aa8ae3099e 0x260406dcb2f0f7d 0x3443dc845f16fa 0x16c1b2837f0f56) (w 0x1ebc3da80030ed2 0x246a02dc0290e62 0x16c3d680df86ea 0x1da43e287bd021e)) (q (w 0x35c04480290006 0x5cc001805280b7 0x16c11380d70006 0x16c11380d71592) (w 0x2b042bf87c280a7 0x1424250840f0f66 0xc3b487bb021e 0x7b2014c0530052))) (q (q (w 0xa411380d71592 0xf0c33086068053 0x239c1638493074e 0x1e0443e849d08be) (w 0x1f02029c0290006 0x287a02dc0290b02 0x79453d40898c6a 0x23744b982ef08de)) (q (w 0x28bc39387230fbe 0x224c14084cf15c6 0xc3c0887d0112 0x21cc02d88910f82) (w 0x14e014882300a6 0x21f402984a316d9 0xa43e080030f02 0x14e01487c11596)))))))) (q (q (q (q (q (q (q (w 0x4d4078891f0d9d 0x239c1d3806501ca 0x16e190810f093a 0x244c159893f15d9) (w 0x4d409b80c9032a 0x203c525882300ca 0x14c087832112a6 0xa443e80030f02)) (q (w 0x35c2518a4a81af 0xa443e80030f02 0x1940cd8b5c81af 0x43c09a803f00be) (w 0x279406840e58642 0x35c44880891126 0x203c431883b0ebe 0x208c087832112a6))) (q (q (w 0x1e04029805b10e6 0x226014887d0006 0xa404485751115 0x19408081a881a3) (w 0x1e8442780e101d6 0x32450484d10af2 0x203c19f82ed01ca 0x208c087832112a6)) (q (w 0x1e04029805b10e6 0x224445887d0006 0x14e01480d11122 0x14c2518579109d) (w 0xc3c080891116 0x43c06f802910fa 0xa443e80030f02 0xac410e8a1480a7)))) (q (q (q (w 0x11431b813f12b6 0x142408784a1092a 0x162c0ec855a80b7 0x1cdc28a822d1116) (w 0x18cc18a87c1055e 0x1e841198a150c5e 0x181441186590732 0x224c248845f10e6)) (q (w 0x16c112863b1122 0x142424a8045074e 0x1e0443e84a1021e 0xa402988850006) (w 0xe9c02d82250c7e 0x14242508495008a 0x1e040878053110a 0xe001802910fa))) (q (q (w 0xa607480fb14a9 0x2442029c54303a9 0xc5202dc12d036e 0x272044c22b06f6) (w 0x22604480d192de 0x16e41e9803314dd 0x2de43d440d79542 0x281c03487fc81bf)) (q (w 0x1f941a087c680d3 0xd543e240e1929a 0xd643e340e58f52 0x35a075c9410ffa) (w 0x4ac02d40d78856 0x38c0778a5480b7 0x40615b839681e3 0x4560d0835b15bd))))) (q (q (q (q (w 0x8b2095c20f0ddd 0x4b618a8339054e 0x4c6226818b02d1 0x1f9209bc3530f11) (w 0x77c19c413f803a 0xfc0864173862a 0x4360b9812c807f 0x23b20c5c2c90529)) (q (w 0x6dc097419b9086 0xebc37a412f80be 0x6c6359884e8353 0x6de0fc82090da5) (w 0x7560fc82090de1 0x77e0fc82090db5 0x7960fc82090ddd 0x4020f6c1d914a9))) (q (q (w 0x2ac48841f786ae 0x43c099c1350266 0x4fe1a1813e8437 0x4d210ec4c108d5) (w 0x1ae2112c0e30216 0xafa119c2150402 0x5c40b480350976 0xadc542428180f2)) (q (w 0xb601683d4850b 0xbea14ac53b1269 0x137c3a640f181e2 0x80410a86ce8533) (w 0xafe10782fe855f 0x1f2160c20f0d9d 0x2c6400a407d8126 0x16bc37e42c7828e)))) (q (q (q (w 0xb7607789a685af 0xb0649782c105f1 0x1f22174c4df0791 0xe42177c7e3068a) (w 0xbfa178c1a106b6 0xd5c1c8412b8256 0xc942e642f78342 0xd2e052851e863f)) (q (w 0xbf21aac9090ddd 0x794180435d81c6 0x266c5a2848086db 0x85418043718786) (w 0x172c30e437381de 0x156a1c5c4f706f7 0x1a9c16143998a7a 0x227c06b8aa08587))) (q (q (w 0x126024812681af 0x18721d4c4530bf9 0x16fc30f43b58b8a 0xa7c2fe43c189ee) (w 0xf2e18c82fa878f 0x1ae21e6c5950045 0x1e9c1ce80e701ea 0x3d400c43e78f0e)) (q (w 0x262c12043eb81ce 0x7e400c440f8ba2 0x29dc17d44218412 0xe52211c319121a) (w 0x13dc1da442b9492 0x11d607a86ea876b 0x122623381130921 0xec2024c0d90091)))))) (q (q (q (q (q (w 0x274c46580f501ce 0xe745784493873a 0xec15a44978fba 0xad618c87c48077) (w 0x25a223ac4750f49 0x68c33644a98402 0x83c0fe86b8895f 0x82435b44b18f4e)) (q (w 0x12c6258820303f2 0x17b2119c20b0465 0x132c30744bb8dd2 0x15061ad88d68993) (w 0xec22a6c1f90dd5 0x2424258455183ba 0x156e27586168ab3 0x31e0888141018d))) (q (q (w 0x34088c4ed02e1 0x157645d85408283 0xde22b1c68b0241 0x15a6108830115aa) (w 0xb1e26e84ed058d 0x5ac0c2c0750309 0x15be0a382c71616 0xbfc1078019001e)) (q (w 0xb1c0b5458787d6 0xe742c3459b828e 0x1e9407384748b0f 0x3542b1854088eb) (w 0x3d43694563833a 0x12be0cb84ae8b8f 0x4b22e5c58d080d 0x161c3f0412d90aa)))) (q (q (q (w 0x67406a81208b0f 0x5f60be880e8b9b 0x81a30fc05f0481 0x81e3fb87f90a76) (w 0x2c7a016c42f0059 0x139c14c442f8b82 0x1a61c480688533 0x280a312c63b1561)) (q (w 0xc9458e462f86b6 0x4fe0a9813e8c73 0x8ea112c31b0449 0x10c412a423b8946) (w 0x1b6117806c84ab 0x1ca207caf5081d 0xe2409f40738126 0x1ce2058072827f))) (q (q (w 0x156618d855905f1 0x81e3e38575040d 0x1d2200ec01d0f15 0x295207ec2ff01fa) (w 0x872324c00d002e 0x127c1d340c5818a 0x193e10182fe843b 0x275418c80230625)) (q (w 0x194618c830e8627 0x28ac01780bf0825 0xc4c17c82fb121a 0x2fe19c833b0632) (w 0x28ac089802f14a9 0x194417c82fb121a 0xc6451443138632 0x198618c89dc8cb3))))) (q (q (q (q (w 0x5de0bb80b90075 0x2bda2a6c2090a99 0x2af202cc06500b2 0x62336c3590b4e) (w 0x1b3a33dc0fb01d2 0x193233ec0fb01d2 0x170c301468b962a 0x1a8626788e88c07)) (q (w 0x1a9e07d80e90ddd 0x1b82354c4cb0599 0x1952359c5a90b3e 0xc3f84655819e) (w 0x18142a1868a8d6b 0x4344b781168d8b 0x94463410d88c6 0xfc40578067004e))) (q (q (w 0x2942012c3c307ee 0x11f658a847d077a 0x157c463853f0051 0x2722376c3c30416) (w 0x198443946f58636 0x3c00386de8df3 0x1fe41ec87f28e07 0x1a663a186988e0b)) (q (w 0xbbe177835912c9 0x11d41a284c70f19 0x131e17785ab13a6 0x1c03c820f0315) (w 0x16ae16482928317 0x39c58581850b35 0x1ec4d04185801e 0x1e9c3cb86e902e2)))) (q (q (q (w 0xc64180407b8f0e 0x1c1e33087de8b37 0x3241b2870f8c9e 0x1e9c39989708e6f) (w 0x194c35f47438f0e 0x27ec1b58653820e 0x1cdc3a1804b057a 0xaf6067832b013e)) (q (w 0x19843ad857b0e61 0x269439a875f13a6 0x3241958365057a 0x1afe31d895a857b) (w 0x1cde3ed87e10fb2 0x1d0c3de81bf00f5 0x256c441474d8f0e 0x1cdc4e9887b1502))) (q (q (w 0x1d342c0857b0edf 0x32426284cf0eef 0x1ef425d874c8f1f 0x197c09282370f4e) (w 0x1e3c30788e90e4e 0x1dda25dc0c90e1e 0x22e4571860f098a 0x1c3c25d83970d8e)) (q (w 0xd9415e817b02fe 0x1c3c3a142bd8192 0x2754398409f813e 0x27e04f81090e6a) (w 0x27c1f389d50e0d 0xcac1b2836b0d7a 0xee437f8a82813f 0x15ec249875a8773))))))) (q (q (q (q (q (q (w 0xdc39a872d0ec6 0x27c2c083b9134a 0x2c1a04fc2bd0656 0x1dbc1ce83eb0d1a) (w 0x17c41d9854b0e6e 0xe5c4c4860d08e6 0x22b445c86e70d92 0x5ec09086850d0e)) (q (w 0x27e15e8365013e 0xaf628283ff0891 0xffe354841b11e9 0x1dda224c4cb0969) (w 0x12a41bc44938e1e 0xecc2a584971272 0x124c06480f512be 0x18343078599098a))) (q (q (w 0x1b1c45c898915c6 0xd9404f829b072e 0x49c0518108813f 0x1af457d86850072) (w 0x28e26b80d506d6 0x158c0bd84d704f6 0xde62ae839684f7 0xcac04f827b0536)) (q (w 0x269434c86ba813f 0x94c13c427b86d6 0x1bc129c339049a 0x124e323866504f3) (w 0x20cc41786bf107d 0x12d64eb8a3c892f 0x12d428089d71105 0x14043e144b58b4e)))) (q (q (q (w 0xe9430684b50f7a 0x125c36e864b03a6 0x36455d826b0672 0x135426784c9019e) (w 0x19cc1db858481b3 0x11cc01e85a704e2 0x1a14456860d0176 0x1c0406c81210d06)) (q (w 0x1014370824d0d3a 0x2aec26484970672 0x5e40bd84d5099e 0xd9426a827b010a) (w 0x183c55d84c90656 0x1c2c3338278810b 0x9342498589043e 0x1a6c01e40bb8672))) (q (q (w 0x9c435988ab0cde 0xce412680bb0b3e 0x11bc20f8252807b 0x125c01e84d50b52) (w 0x2ad400d80c9019e 0x5fc22481250242 0xe44d2817902f6 0x197c33b89730df6)) (q (w 0x1c7439387230e4a 0xaec15c82b7010a 0x6e04f832b06ca 0xdac0bd80d90241) (w 0xd9424b86b30d4a 0x168c01c84c90656 0x33c32989fa807b 0x1fc1dc804b06d6))))) (q (q (q (q (w 0x93433788aa8097 0x8c40678339092e 0x5ec4fd8121046a 0xf4024804b134a) (w 0x2b8c01c85a30b52 0x183430784c91576 0x1b1c36488b90d0e 0xcac1b2801b072e)) (q (w 0xf9451f401b813e 0x49c23986dd003e 0x2aec26480d9092e 0x257c0f38654807b) (w 0x1b5403783bb04e6 0x1a8c35986dd0cd2 0x169c2d48abb0992 0x160c36388b90c1a))) (q (q (w 0xe5c36486870092 0x16a42d3803d092e 0x18343078ae30b46 0x1b2445688b90d0e) (w 0xa6c14e83970d8e 0xd9400d80870102 0x7ac555401b813e 0x1c9432f86fb0072)) (q (w 0x5ec051403d8e4e 0x6c195829b0ac6 0x8a00dc01b06f2 0x8403740238b26) (w 0x181a010c27704ea 0xce423583a503c2 0x1263cb82d90c56 0x12e26a841f08dd)))) (q (q (q (w 0x14c424f87490d59 0x5c04e84ed08a2 0x2c00881db03c2 0x18ec1558593074a) (w 0x11b4284895b0c66 0x50c3cb833904d6 0x7a4397406f8676 0x221433081f28103)) (q (w 0x21e1b2806f010b 0x3d4038852502e1 0x1b4c04e854f0c56 0x26940b98297074a) (w 0x1d4c43c80c30e7a 0x46416c8143010e 0xce419d826b0656 0x6740ca898906ca))) (q (q (w 0x6c0d381a3032e 0x3d410a82fe810f 0x1d407a8140813f 0x25c43cb82d90d56) (w 0x1cb43ab828704ba 0xde19c80370e6a 0x14c405b849f00d5 0x114403b82e700d7)) (q (w 0x1e44005831909da 0x8c2c983a5061a 0x142439e8633013a 0x1f6c39b87d90bde) (w 0x15243b740a38286 0x1ea05dcb3f07d6 0x2ec2c085ed07ce 0x153c31d85150cc2)))))) (q (q (q (q (q (w 0x44203dc50912b6 0x2ee369821701ea 0x2ea067c0f514a9 0x1cf44b8807500f6) (w 0xb64143833904ba 0x2b433a407b8f2e 0x5c41078a630502 0x1d403d8a770dde)) (q (w 0x28c143873d12e2 0xcec304879705b2 0x4644c4807b8672 0x6740d3846d0712) (w 0x25f447b40ad832a 0xa5c05640bb8a9e 0x65c1958037134a 0x6740d380870346))) (q (q (w 0x6e1b2801b032a 0xaac1d280111141 0x258c3ec85090c66 0x1424155854e806f) (w 0xe2401b87d90146 0xde3cb83390676 0x95c39e88a100f5 0x11b41c48119006e)) (q (w 0xce41ac835b0c12 0xa1c53b812a80f7 0xd6c16c807b0fb6 0x6c1ad898906b2) (w 0x15ec3d3407b86ca 0xc3404f83190fba 0xce412f82a70d6e 0x2cc2fe408785b2)))) (q (q (q (w 0x28cc0b88643133e 0x18ac07a80710cfe 0xe241d286b704ca 0xce428b860908da) (w 0x1cf4043809d05b2 0x1f7a038c33b0286 0x21e303848b00a6 0x1c40f081730186)) (q (w 0xce403d83590232 0x1c61b2801b0676 0x33a051c5c30315 0x166c35c40ad8e7a) (w 0xb64360857b0962 0x1c2206cc9d3050e 0x22e4144860b0632 0x18b42818ab50dee))) (q (q (w 0x3418080a30c86 0x2b44e980d9041e 0x133c28b86090712 0xcec0a182d90f2e) (w 0x28e19c825d050e 0x6c1ac836500e2 0x6c1ad898900f6 0x1c607a82be8037)) (q (w 0x228404e84ed0521 0x1ee12f8261002e 0x1c42056c4bf11ed 0xaec2d185f51692) (w 0x50435840d986b2 0x22841438075152a 0x50c1558593013a 0x1e5c16c833b0672))))) (q (q (q (q (w 0x1c942a041118e96 0x35426b81570cba 0x1e5409d819d06b6 0x3643e681110676) (w 0x256c319863b10ce 0x20c21e84390a12 0x10041fe808d0116 0x1f3206cc8590806)) (q (w 0x18bc1ac87950146 0x288c37b88b915c6 0xd9406c885d034e 0xff4046808b0106) (w 0x6e00d84030802 0x944127837d07fd 0x9dc02580208107 0x68c25786670106))) (q (q (w 0x1c8c4b987270cee 0xe5c0ce83450c1a 0x168c30687270d9a 0x178a010c3450576) (w 0x18ec316862b0a1a 0x20e0be88088097 0xd2c55c408b9022 0x269457d86c70dee)) (q (w 0x2b8a046c4cf034e 0x28e55c86c71172 0x23403f803d15c5 0xf60d380a30536) (w 0x21f2046c01b1005 0x18ec4ad862b0bbe 0x127c1838a8e81b3 0xadc5b587e10223)))) (q (q (q (w 0x22443308b3f0f86 0x1c1c2b488988257 0x1e9a0a0c6610632 0x1f043d987bf0222) (w 0x15fc2ba82bb0282 0x142420e812b0b02 0x1984535411181b2 0x444095c87d10fe)) (q (w 0x2284036411181b2 0x2244330831d0f86 0x12a407380ce82f3 0x5043d3870913a6) (w 0x16640bc85810b46 0x183c3068989098a 0x4ac45c841d0a12 0x46408883970d8e))) (q (q (w 0x3641a2873d08da 0x137427686968223 0x18cc44881790bca 0x5ee23687a302f3) (w 0x20ec431875f0041 0xeba0a0c6610282 0x1e9c03887e900a6 0x127c1ec8869060e)) (q (w 0x1f043df87b30042 0x5043da87af0e62 0x1cf44c485810afe 0x464284817b0aea) (w 0x4440ce80d90e7a 0x21fc0a08a6a8043 0x364088819d0042 0xf8c05289e28043))))))))) (q (q (q (q (q (q (q (q (w 0xe4237851f0832 0x197c4b986fb0876 0x1c9c391872511d2 0x2b8c0d384cf0146) (w 0x28e2f78345010a 0x140c04281a70d41 0x8405186430c5a 0x2341a2836706d2)) (q (w 0x6c30483650712 0xe5c11b81248037 0x8639386cd0cbe 0xd9431d895b0fe5) (w 0x127c183408d8036 0x1fac38282ca8147 0x15fc3fc87a90fee 0x1fec06cc5810aea))) (q (q (w 0xc00d808d0223 0x170c0398674811b 0xb6c36c807388a6 0xe740a581470fde) (w 0xcec3c586e912e2 0xf41ad80eb0e26 0x1cec30483650fca 0x2343fa87390fda)) (q (w 0x177c319403d8036 0xd1447485030ff2 0x133c0d38365007a 0xf600d808d0fea) (w 0x46401e80d91671 0x6e00d808d08da 0xf622982db0c05 0x181a00dc0030035)))) (q (q (q (w 0x136c10b408d8ace 0x18642ce85af024b 0x256c440887f165a 0x176c1b74141899a) (w 0x18b43158b2d0a1e 0x2d5416884fa8297 0x85a0bdc50f0bb6 0x2cb430c8a5d0b5e)) (q (w 0x220440486350b3a 0x186c596817a82fb 0x5ee31a862d0c56 0x214c4498aa9111d) (w 0x92a0c5c5830af6 0x1bac4c5854d00aa 0x26f45298a590226 0x1f1415a8b130ca2))) (q (q (w 0xd9439e801b0316 0x5ee1b2846d02f6 0x1ff40cbcac70ff1 0x5ee1b2801b02f6) (w 0x5ec4098ac7101d 0x5ee00d836502fa 0x49a0bec3b5167d 0x1a3c34386c70cae)) (q (w 0x13440ab41a38d22 0x6404f8b3e83a7 0x1e5c32441e784c2 0xce416c817d03ce) (w 0x3540d181d283cf 0x221c0d381e70f46 0x1f0c39e833b0276 0x1fec43f88110626))))) (q (q (q (q (w 0x6c0a0817b112a 0x163c092414186ca 0x2cb430c861b0672 0x1f12092c8810c6e) (w 0xaac28a86610b02 0x5ee2f783390b26 0x1f140f3c6611125 0x5ec31941e98b02)) (q (w 0x4944ad85090c6e 0x216a0bdc01b06ca 0x74e0e9869112e6 0x164c15586610a29) (w 0x190c2c0862b0f8a 0xd9419c85ef0712 0x1d144d041eb8036 0x1ecc3df83d9076a))) (q (q (w 0x1e5c2bf85750f82 0x74a10fc5810f0e 0x4ec53e821f01aa 0x7ac1b283130676) (w 0x4ec0d38a7c8277 0x4ee0bd83650626 0xcec06180bf14d5 0x5041b281190276)) (q (w 0x5ee0e7844c8277 0x3640a0813b0105 0x62c3e240838282 0x22041b2889503ce) (w 0x1ff41b281e90036 0x216c042413b8036 0x6640a588868283 0x54324414b92ba)))) (q (q (q (w 0x18ac46685db0317 0x74e31a8ac30b3a 0x224429e85e5051d 0x7a63e18b3f16d6) (w 0x29520f5c17d0316 0x7742e7821f80e2 0x56c0a482ff0aa6 0x29b4000861d0986)) (q (w 0x1054271850f08ca 0x5f60e9817d03d6 0x257459688cd09f5 0x173439f851a8463) (w 0x1bcc09e81770a0a 0xee40d1810902ae 0x219c3d187c301aa 0x52c11886350ec6))) (q (q (w 0x4f6262831308da 0x1bdc45681411311 0x73409e80008283 0x11b41c4811902fa) (w 0x1cf44ae832b0036 0xd941b383690626 0x4f40d3814a827b 0x29b40c5413d86ca)) (q (w 0x1efc1da85b30a76 0x18740a5c5750f82 0x1d143e041578b02 0x1efa0bbc5811262) (w 0x1e9c2ba87c1052a 0x62c0bb87b282fb 0x55c27b84e30afe 0xc9c4af41578b02)))))) (q (q (q (q (q (w 0x17cc3e087bf0c2a 0x140c28f85750c5a 0x447180d509a2 0x55c0e681410f0e) (w 0x4642c0831314fa 0x257400d846d0712 0x212000c3650e7a 0xcac09e8001034e)) (q (w 0x1fea000c36512ba 0x406c8365032e 0x156a000c13b0106 0x2b9c10b80838b7e) (w 0x50447140858c6a 0x74c3cd808510f2 0x18b431585030bb6 0x2ca2042c73d0c6a))) (q (q (w 0x214095413d8c6e 0xd9409d80010fe6 0x21603889ea8003 0xe2c095c4170315) (w 0xaac30381e104ca 0xce43cb80c50b26 0x162c09541578676 0x23340bbcb2d0c32)) (q (w 0x181a0c5c62b0c36 0x131c44741a3897a 0xf3430342318af6 0x21406180c5062a) (w 0x2022042c3390676 0x2ca4092879b0686 0x4aa092c63712ba 0x1f0c0f48289076a)))) (q (q (q (w 0x1e5c39e81d3046b 0x9361b2824b8626 0x52c3df823314dd 0x52e2c085750f82) (w 0xc4c16c873d049a 0x3fa126c13b06ca 0x25bc12680ff82ae 0x4ec092846d0f2e)) (q (w 0x22c1b2801b0002 0xd9409d873d03a6 0x15ec0828aa28117 0x1f0c0abc7e1020b) (w 0x936189873d03a6 0x9340bec58102f9 0x27540be424d8626 0x93443f87d9049f))) (q (q (w 0xd041b2873d03a6 0x22e000813b0116 0x1e8c3e1835702ad 0x55e189818b0c6a) (w 0x5f64c4835702f9 0x4ec189808b02ae 0xc52126c3650002 0x30c062812d011a)) (q (w 0xcec4ea82870c66 0x238c40487d90a06 0x21e43cd834306ae 0x11b408c8141049a) (w 0x6c000813b024a 0x37a000c08b06ca 0xd041958581040e 0x4ec0cb81108037))))) (q (q (q (q (w 0x3fa000c00106ca 0x22e19d81430f2e 0x24e2000c0030001 0x20d2046c92b0b8a) (w 0x18a42ed812b09da 0x168c4f0838e81bf 0x119458040ff8576 0x13b403b87b0824b)) (q (w 0x12412c821e8277 0x85a0a0c71305b2 0x12c2ed81bf0276 0x142428681410c56) (w 0x18b4573873d08da 0x17543f485c68283 0x1802103c3190796 0x1c9c366838f0566))) (q (q (w 0x1eec03684c50c1e 0x2854450845b040e 0xe1428486270eaa 0x137406f421f86fe) (w 0x37e50a88a1116e 0xc64399424d870a 0x94e126825195ea 0x11424a849f0385)) (q (w 0x37a0e1c24d0082 0x87c12981c30eaa 0x11b408c8141070a 0x29ac43f40df8002) (w 0x24341f54141840e 0x70e3e183190796 0x33a09dc40b0275 0xbe417f830303c6)))) (q (q (q (w 0x164430384670962 0x3d401a42078b26 0x2a405784b107a2 0x14d40a4853b0762) (w 0x4945368a0d14e2 0x4ac28a846509ba 0x2854450813b040e 0x18a41bf8385070e)) (q (w 0x70c07f82510a12 0x13740f4812a8153 0x2854450806d0276 0x8bc1bf8385070e) (w 0x2a42c08765015f 0x46406f814112b6 0xbe2054c00108da 0x84429d80fd0146))) (q (q (w 0x1e9c2ba87bf0f82 0x28e00080ff08da 0xc643f484b105f1 0x40e180ff0146) (w 0xaac450806e8147 0x28c2c087130b0e 0x5e428486330e7a 0x28c2c0846d0232)) (q (w 0x1d94057873d0a12 0x50428480a30b02 0x11b408c80a90c76 0x108c3de406f9312) (w 0x2a600082e48147 0x1bc21180810145 0xb6452a406f8152 0x1fa42a682f88103))))))) (q (q (q (q (q (q (w 0x27e4051c2b50f8a 0x1832037c06f0f4a 0x16ec2fc40af9182 0x1b4c073856e81bf) (w 0x3f63aa839d00e2 0x3fe0a382c70309 0x1fe2092c5db0255 0x18ec185413b8006)) (q (w 0xc56087f282f3 0xc08841858276 0x1fd20c2c06f030a 0x61405481e98006) (w 0xc3fe40a980de 0x2622037c06f0152 0x2a603786371652 0x18a436585031161))) (q (q (w 0x9540d3858b1056 0x61626287bd1342 0x1b9434985af1119 0x1d9411781ea840f) (w 0x2cb409585af0386 0x5dc31483df0c32 0x186c271818b070e 0xc6457e82f883d7)) (q (w 0x7ac2c08251030a 0x18a430383df08ce 0x4ac1c381770b1a 0x1864596818b09c6) (w 0x29b20bbc06f0c36 0xa2411a88910a76 0x18d40e1822f10fe 0x1fa448680ce830b)))) (q (q (q (w 0x46a067c3190796 0x1efc3e0814b0a76 0x9440a08575019e 0x5dc31a81850b02) (w 0x2624054806f0232 0x1e2c09e806e8153 0x89c40240cf8152 0x2d41528b3d0fde)) (q (w 0xf043f987f90bbe 0x33c3c5806f0ff6 0x33e05480d90152 0x2a406786350221) (w 0x6e2037c00300de 0x15741c840a9893e 0x4462d7871a819f 0x130c1d38b0d0299))) (q (q (w 0x1194560850902f2 0x4067411b89b6 0x1bc2be80cf833a 0x12e50a804a827b) (w 0x33c44a813d1101 0xe1c08d413d80de 0x2a5c095895d06fe 0x21f408dc0830a12)) (q (w 0x5060378153027a 0x18a428385a5042d 0x20c08d81410bbe 0x20e09e806f02a6) (w 0x534586856514d9 0x1a5c26d84650986 0xdfc44885e5165a 0x14244ae8629070e))))) (q (q (q (q (w 0x20c43f806f02a6 0x2e40aa4083827a 0x14403f80a1020e 0x1b4436b86790cc6) (w 0x7c2bf85750776 0x11cc20d85cd024e 0x1b2434788ad0d0e 0x20c2c083910d8e)) (q (w 0x1bc06a819d0002 0x1460eb8390803f 0x33c0ce80011112 0x674000839080ff) (w 0x2860eb88848107 0x284041c08300dd 0x14444340a180de 0x1cba028c19d0002))) (q (q (w 0x212c22c85f90b72 0x1fd432c87bd0a32 0xdfc50a880b135e 0x40c0508ac70bbe) (w 0x228c34387590b9a 0x20c36386c903ae 0x1bc00f807f00a2 0x89c18c8a9c80a3)) (q (w 0x29f43fa88850b9a 0xe4436481d70d0e 0x400f80510006 0x68a00fc06f033a) (w 0x1464de862d0b96 0x12f447985cb0c0d 0x10cc1fa40838a1e 0x214c24f86208143)))) (q (q (q (w 0x2e631b88931102 0x1fd40cc865914f9 0xf9405c807f110a 0x11cc2e681270206) (w 0x1b240eb88ad0d0e 0x33c00183910d8e 0x3540ce8001003e 0x23ac1c8401f80de)) (q (w 0x12e390804a80df 0x56c02a82050069 0x110c214842d0e1a 0x50c03c809d05a6) (w 0x1b6412b825d0fde 0xb6419c87970676 0x23f201ac39d0e76 0x144c31940558c6a))) (q (q (w 0x1fe1bf808a80f3 0x1f5441885af0fc1 0x2e61ac86b68117 0x3c00380110ece) (w 0x22041ac87d8819f 0x11b41bf8048820f 0x10da024c05d01fa 0x287402ec2eb07ae)) (q (w 0x1dc5068531090e 0x4ac28a800b08a2 0x164c1d288a1013a 0x18cc15580230286) (w 0x142458883390676 0x78c11c80b68047 0x243402e853f047a 0x39c19a8a5503f2)))))) (q (q (q (q (q (w 0x1dc0b8816d01ea 0x157c175405d88a2 0x7e413085450b2e 0x3d407383d314aa) (w 0x8240fc8b5880ef 0x4ac03b82ff02d6 0x188c1c188a100ba 0x2c4431d80230702)) (q (w 0xaac31940238a12 0x34202ec3810672 0x8c02e88a10152 0x12423681070a12) (w 0x2952011c01f019e 0x3d407381611192 0x181c23381068093 0x104c0a3833d0b2a))) (q (q (w 0x12417f820903f2 0x8c27684dd0256 0x8e00f89d5019e 0x1aa03bc0b908e9) (w 0xb9c095809d08a2 0x18ec130814302be 0x2c444ad83390676 0xdfc284805d1142)) (q (w 0x39c52a83890232 0x17600f80cf01ea 0xce43cb81e11605 0x295402e837f00d7) (w 0x33c23680f501ce 0x1424042405d803e 0x1ec1d283590c66 0x1c4c4b780370f2e)))) (q (q (q (w 0xde067851706fe 0x13b426e80490255 0x11b408c803700ba 0xd2201bc01f019e) (w 0x1c407f8a550082 0x8e0118037073a 0xde0b780a702d5 0x10ac1ac82b70145)) (q (w 0x7840b98103010e 0x4236833900d6 0x39c07a80770192 0x69c1bf801f02a6) (w 0x17f2024c01f12c6 0x2cc05882650cfe 0x1761d281cf012a 0x298c1328427078d))) (q (q (w 0x1740b88a3309f2 0xe94015862b0c86 0xb643cb81db14aa 0xbfc1bf871312de) (w 0x11b41c481190092 0x202024c01f019e 0x1c41ce837f0e7a 0xd2011c0230092)) (q (w 0x8c00f80eb06fe 0x1b6403987ee8093 0x296416c87970592 0xdfc389896f0dd2) (w 0xca42c087fb12ce 0x1cec1ce804901ca 0xe2408c802301d6 0x190c3154023803e))))) (q (q (q (q (w 0x8e00180228093 0x200a01dc1750075 0x17600f8023068a 0x8842ea8ae1038d) (w 0xc64579830108ea 0x1ae3b381190406 0x1f142c082311129 0x1a4177815300d6)) (q (w 0x8e011805d003e 0x256c31585df0259 0x1761bf82870c76 0x1a600f835b1311) (w 0x1ae3fe837f03cd 0x1c6421783a90139 0x153c05d897d031a 0x224c1bf87670bbe))) (q (q (w 0x22240eb83950566 0x1f142c0889500ba 0xdfc4b3833b00d6 0x1e940ce83570fc6) (w 0x2b74000811900d2 0x600f83890046 0x1761ad83450f19 0x17440983430f49)) (q (w 0x600f80230002 0x8e3fd83510fc1 0x1761ab83510f15 0x17602e81370f8d) (w 0x1a63fd83530f45 0xc4c0a5837f0495 0x62c31b82d900fe 0x55c43f406b86fe)))) (q (q (q (w 0x1cf4035818b0c6a 0x11b400f800106fe 0x1e1c4ea878880e7 0xc4c06180be80ef) (w 0x5f4039407f8676 0x1fc39e846d00d6 0x46400f800106fe 0xd440cb802280d7)) (q (w 0x1ba4324407384d6 0x74c30e802309ee 0x22c1bf879705b2 0x1ac000873d00e6) (w 0x8e00f837f0f2e 0x1f1a039c35101b1 0x8c03980818006 0x1ea2039c01f00d6))) (q (q (w 0x16040398003006a 0x8e035837f0046 0x2b404e803d0e31 0x18d431684bf031a) (w 0xd64b3837f0676 0xd4034800301b1 0xdfc39e802300ba 0x8e0358001003e)) (q (w 0xd640883410fc1 0x16bc04583410ea1 0x18d42ce861909c6 0x1761a08802807b) (w 0xf40e181050069 0xd6000801f0046 0xf63e489d50f55 0xf2c48680f50735)))))))) (q (q (q (q (q (q (w 0x93c0a987a70632 0x8c01a858100ba 0x200a01ac001003e 0xb242fd405d8046) (w 0x176c54b862b0326 0x20e427b84e30fde 0x1cec3fd86350b82 0xd4070805d067e)) (q (w 0x17600f80010046 0x6a034c0030fc9 0x47200dc069067e 0x1d404e40698a22) (w 0x6c02e406b9186 0x8c00f80350002 0x20442c0803c8037 0xd600f874704d6))) (q (q (w 0xd0c3d1858100ed 0x7c3a3826b006a 0x6c3a3800100aa 0x72000c01f0046) (w 0x8c00d8001027e 0x22fa000c01f0712 0x169c438401b8932 0x22ec309401d90ee)) (q (w 0x11ea00fc5a31056 0x286c2dc8b651346 0xd61138a7e8047 0x4aa01ec5b50731) (w 0x69c1c8405d88c2 0x2c3432c821c80e7 0xbe203bc1130912 0xc64284807703aa)))) (q (q (q (w 0x7203bc00110da 0x1be2042c599116a 0x1b34039808786ca 0x21d2039c0010e4e) (w 0x1cc30685a3010a 0x2bcc0e3807710de 0x1f5c1ac831904a2 0x435a800110ee)) (q (w 0x2a1203bc00110da 0x183439386cd010e 0x168c1c48aef06b2 0x435a87d710ea) (w 0xdfc37c40858c76 0xbf4254882c810f 0x1e642cc801d0416 0x21c403834f0c1a))) (q (q (w 0x21dc1ac831900e6 0x21bc00187f10002 0x1f5c43b8077010a 0x1264478401d8002) (w 0x1bb41d3407388be 0xf6a03bc4990036 0xd450a89d1142e 0xc32042c661044e)) (q (w 0x7641864087862e 0x118c23081508117 0xbf418d84ac8147 0xf542aa8606814f) (w 0x3e41e540a98816 0x181c2c88632815b 0x2de47d8015060a 0x24401b81490755))))) (q (q (q (q (w 0x1a60958069039e 0x297c2418033077a 0xc6c07c84410ce2 0x2e652f88d113ce) (w 0x297c05c84ad15f1 0x2e64f3831b01f2 0x2ee04b80c70755 0x26c1c381831695)) (q (w 0x2e605c887c817f 0x21f406985e503e1 0xebc1ef80f7001a 0x118423180910126) (w 0x279c25683db0172 0x18cc07b828c819f 0xe1c0c380bf075e 0x3462308463012e))) (q (q (w 0x12b406880cf039d 0x33e05c80ad0882 0x3661818a8b0459 0x13cc0068a5f0361) (w 0x33c502845f09c2 0x1c00580331142 0x33e1c2831b01f2 0x117c1ed80d310f9)) (q (w 0x138427980170c0e 0x440ee88a1140a 0xc6c05680f90432 0x3860678303070a) (w 0x2440ae88fb14a9 0x3e422081cf140a 0x33c18283870636 0x2282070c0e11666)))) (q (q (q (w 0xe1405680e103a2 0x84c134821881c3 0x5bc0a8800f0026 0x102c20684f3085a) (w 0x33c070802d07aa 0xe141bf80ad01f2 0x126c05c40cf870e 0x38607c89f30902)) (q (w 0x45a072cb631261 0x1c41d640eb8306 0x8541d640f79666 0x39207ec99b0402) (w 0x3f402d80eb0cb2 0x2ac05040ff87ba 0x76417f40a18166 0x2b407c80a1045a))) (q (q (w 0x120a050c095062a 0x2841ef8461096e 0x3e44f98441039e 0x130a050c05b01d6) (w 0x190a082c46109c2 0x41e27a84f3024a 0x2fc1fa800b00cd 0x19e04985df0bee)) (q (w 0x5bc0ec828b12ed 0x19c32188d10c3a 0x18b4083848501fe 0x61c18a81050c66) (w 0x11040c181ab0302 0x19e05680f913e6 0x2b631981070c59 0x1204242846107be)))))) (q (q (q (w 0x27cc22080670142 0x2cc1fd406781f2 0x59c222817b0156 0x3e44f98441090a) (w 0x234441e80b88143 0x28c01b40bf88ee 0x73c05f8483006f 0xdfc22080a100b6)) (q (w 0x16e07c89f3070e 0x16c009846301c1 0x8640b185aa80b7 0x1fa446883cb016e) (w 0x4c007800901f2 0x118c30385950b1a 0x28627984e1002a 0x2cc06785fd0091))) (q (w 0x1654389844d0162 0xac303858d0b22 0x13a427a8441001a 0x279c46884f309c2) (w 0x126c004809301f2 0xcc07c845f0902 0x4991a2 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,5704785945),(1,53),(2,117110874644544),(6,128657491853445),(10,128657491853459),(11,128657491853475),(12,1080952980809744496),(13,123709488275654),(14,76170148829920939859050521),(15,309519165554831899202492407833),(16,115152582665261530910760982),(17,9445872508951536017621),(18,69218973125754597615665304),(20,959366237305086086),(22,125357748953229),(26,132506654916777),(27,544758000370825555467245355153),(28,153933775577095),(29,871539107502585583910273564688),(30,129207985610916),(31,905319193217540233),(36,564567458998726431547979866245),(37,8892344074404938121350),(38,15503728809),(40,633896937455456082557662593193),(41,15503769763),(42,16980517037),(43,1040457422434017433),(44,564565947767651419570452988041),(45,4624919292352111367824807384326301),(46,128657156366540),(51,37887338842948496325216318492773687442),(52,21376959428910069871935310123191573315738737475716),(53,4787228078621724427735860002398342),(54,8117522257818525302825),(55,29319919527907518889558048),(56,99517413433477),(57,1013428127954018461),(59,569521637376451088173168402566),(60,130856313667743),(61,4564081959202345858818721358971014),(62,918828892655034500),(63,855786745685680280),(64,12081004588),(65,586853100268617812217062301848),(66,72846303856305310169981062),(67,106115624247462),(68,8523238021505861419142),(69,104465954021539),(70,1153060608331784397),(71,309519165702428369790238531609),(78,95668115996806),(79,125906229371013),(80,4888625282241504114435377415299219),(81,959382731590189211),(83,67707852749227507297058964),(84,8080619770170915987588),(86,554664241137281757483267244189),(87,4612172442925433061408),(90,633901773564607953291932598487),(92,4624944051455571315236627639705757),(93,63475874276603634581143684),(97,117658147291287),(98,117661972979867),(99,945843343459516563),(102,1035953822470652036),(103,4624916812542654898890144044294301),(104,534854480056461450674051473565),(105,129208120033446),(107,77380587593332083373277384),(108,71032583089989790905720994),(109,125357748715560),(111,9445818464106740056269),(114,1026938376275157160),(117,963858841145106578),(120,828761848111374470),(123,7859209291243529150610),(126,69823915650907828718575762),(128,11806208974138261184544),(132,14794640053176776130566),(134,4665484111559783616530378418004120),(136,1139543212648358058),(138,563003286044024861),(148,139101174431878),(149,15705260236),(151,55616823408919120069165201),(152,57733070796056225020788876),(153,972878684850667668),(157,1884340),(162,140753663484063),(178,3383611),(189,37222278565182998539026503336790720652),(199,963871486468358293),(205,69520282099321236998004886),(210,12953493652),(212,66498779121444518171295876),(216,15436906696),(219,963869837402349714),(224,8670987623278172209315),(230,1008911880453062808),(232,13423149191),(239,7084364968756828586048),(242,8264956589474239889504),(244,15033860192),(246,752191857279156356),(247,1026938374327705637),(249,15033761888),(251,11806208965891655467037),(253,9445818464107209826449),(255,109962437992488),(259,1139541012483276900),(262,1153054011731837073),(265,105015240040582),(267,128657491935436),(269,972895729361297556),(274,972877035583201416),(281,1031423831544315944),(285,8523364146487770816665),(287,11342651536),(290,72846303856298712361926790),(296,12147810344),(301,1031417784297619619),(311,1053967671761666148),(319,131956696973353),(322,11806479192865823367209),(324,16107995177),(327,1071983720075550921),(332,1139539363417989216),(338,140753462059223),(343,1035953820524650642),(350,866659581401112380290655043600),(352,1035929081513091218),(353,2271823009066154195719340926566406),(356,1085464828586475654),(357,127008962560169),(358,563000536660934676),(359,1085473624947933318),(363,76473450488741795987030100),(364,104466155282579),(366,828761848849571973),(369,16175128769),(372,9335106469518751998149),(373,1135039063399366828),(375,1135009372222005309),(376,11806479210458210877469),(377,16108011561),(379,11806353092076256993309),(399,125906229469337),(406,1040450275608436883),(407,1026940026481745961),(408,1139543212379906262),(411,118210252177555),(419,15168397525),(426,67706635115478962163187808),(430,828761848245592211),(438,67706635115482810118455392),(440,571997517122971441599870042246),(441,1031425481885556869),(443,105564458917952),(445,139102986543277),(454,455612107276880920223938715668),(469,887298196832829572),(470,109412279795844),(471,950348591616016516),(474,139103590523037),(479,1062976521022054601),(484,1053968221517553861),(485,12148088980),(490,1026932878649892996),(493,14362935495),(494,15436792007),(495,1008928926708973726),(501,8855252395984117997680),(515,1053968771944571042),(516,923326993851793540),(519,8892159398779314012296),(520,986377388634980484),(521,1058434982672908420),(528,8855252399832945541232),(543,1008921229187940496),(544,117110941851805),(546,12147957908),(550,56220954281838906400981132),(558,1004400035360940166),(564,1053968771944571045),(565,981902380739747986),(574,70730277996751719241498825),(600,815242252061605928),(638,1135030266232471708),(639,131956428505129),(642,192420910940190),(675,1076457628526428294),(680,1022407834921386116),(683,76473007690320084378886292),(684,99516070330408),(699,131956832239784),(717,99517145055380),(718,16980517084),(744,12349391007),(746,963869837402333336),(747,1139532766214004890),(748,1085496718316462281),(756,140753260495023),(783,55617081717386495296479377),(786,1085497268072358089),(791,1711436584387616797),(796,99517144965253),(802,1031440876390187092),(806,544758907139085341769740632196),(807,99517413531796),(812,127005741097110),(813,1391681011582730300),(815,3547417),(816,127006345175209),(821,14351918195407746891782),(822,37782658542144952042070041),(829,8855396521617889861744),(830,1035945024431603861),(832,990912329042010260),(836,571997516532545009258778001554),(837,66498890031626628634001542),(842,3547421),(847,15302459505),(851,8265100711259184210016),(854,16107995336),(855,12550717590),(858,14228553812),(859,774708206148550700),(860,756693807639068712),(864,1026909785281298532),(865,729668911339962396),(866,69823841895464978548695174),(870,3547457),(871,126454710026372),(873,117658617004164),(876,810737003167514676),(877,864780198695960640),(879,729666712316706840),(885,1134996176338190460),(887,1008895386771816544),(888,954852191243370580),(890,118210252152985),(893,3514721),(894,1053962173800874068),(895,2629913),(897,89070643503128),(898,110514274730036),(905,1532074),(906,1067470223769706644),(907,15772459218),(911,4612172460518827106333),(916,123156577427552),(919,125359359328352),(926,1556615),(930,15772475590),(931,837764099160416317),(932,8449626715836416032900),(935,132506655146150),(953,37782916774043986845630496),(968,1053962173263740972),(971,120409275457693),(1015,1053962173263806516),(1024,837758600931737658),(1034,1053962173263904832),(1054,14094213283),(1066,963874786412527767),(1067,101166211080339),(1069,1531277205324406809),(1072,123158725009504),(1074,99516809420948),(1100,16108011748),(1103,1153060609002873052),(1108,7969961814928219381896),(1110,3416405),(1111,176477790969876),(1113,1026915284316102803),(1116,3416445),(1118,176480005619772),(1127,37782916774041237596774441),(1128,117110136406173),(1129,1008892082800304153),(1132,8634058123378244501636),(1135,1873515038850072596),(1136,130857387729062),(1138,117110337872019),(1139,118211795796121),(1142,99516943638678),(1144,8302007727800892956829),(1145,963871486669775000),(1148,9445818464105330647209),(1149,959351393092796563),(1151,128658297274572),(1152,954858789118541908),(1156,101167217713299),(1158,101167217844387),(1159,963857191877664917),(1162,209463139803156),(1163,12953518230),(1168,1031448573777617060),(1170,140753663484094),(1171,1040424433662238856),(1176,110514274631720),(1179,99517413482644),(1186,140750441873542),(1189,106115691053190),(1191,139103993372892),(1192,1022438076189417620),(1194,1040434329870999715),(1200,1031425481885687956),(1206,1062975421309165769),(1207,12550660253),(1210,187475121897532),(1218,140753260830913),(1219,132506655146153),(1220,1277980),(1221,1085464828318040198),(1223,990912329042010308),(1225,132506923622598),(1226,9445872508952140144848),(1227,15973802119),(1229,1040457422299799716),(1230,1139531116543770772),(1232,1053962173263708200),(1233,1153060608667246805),(1234,23576378033472625478598662),(1237,1040457422434017446),(1238,118209849376921),(1241,1031448572972007557),(1243,119859250946199),(1246,104465954054307),(1249,544759510605645776477924524178),(1255,11806208975238712238105),(1256,118209849376915),(1258,12148121769),(1260,141304223629376),(1261,12953493668),(1267,117110337872029),(1268,4612172453920414867481),(1271,12953493525),(1273,8301994210404001357972),(1274,131953475354665),(1275,990910129817329812),(1278,9445818463557386895536),(1282,67707963425188350933532820),(1286,15503868067),(1287,138551887888425),(1290,12818972806),(1292,15168364757),(1294,127008962560166),(1298,4612172457768705761316),(1299,132506655170758),(1304,92369178206232),(1306,231453372358724),(1308,8449577152597792981016),(1310,1080989263283986477),(1313,995414278663643334),(1314,12349333657),(1315,995415928669397190),(1318,6789122479188067115144),(1319,105563384447016),(1321,118210252177567),(1322,89070240841860),(1323,1153054011261845680),(1327,15772475602),(1328,990910679707459780),(1331,127006345027734),(1335,129757876101284),(1338,1085497268072095920),(1346,11806479192865823391789),(1350,1153043563149648039),(1351,125906430894253),(1352,15973802147),(1355,140753663516894),(1360,1139543212379906244),(1362,1085494519158710445),(1363,828761848245592197),(1372,11806353092076122800153),(1375,9445818464107209531561),(1381,15436906537),(1384,563003283292266521),(1386,125906430894243),(1394,127005942374550),(1397,16040943826),(1398,1035933478955130929),(1401,12349464745),(1402,1507463),(1403,68916741670855888258367620),(1405,229256563753020),(1406,7785341243557791547526),(1407,64383085249239957564981382),(1410,17181819067),(1415,130857387237539),(1419,941344691298836612),(1421,828761848581095557),(1422,828761848581136517),(1424,9297974259800998035580),(1426,1031441424804323485),(1427,1153054011731583152),(1429,116561655005225),(1430,17181941965),(1433,959366238043398301),(1435,125358554021972),(1437,15436292247),(1438,125356406538292),(1439,131956697530480),(1440,1031445275377049801),(1443,12147990681),(1446,8302025711408915816588),(1447,8117540287062857556101),(1454,1153054010187579526),(1461,16107765801),(1462,15436677161),(1463,15302459433),(1466,15504023762)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2369179 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12450a807902f5 0x181c2c885950e26 0x1114274844108be 0xac003800901f2) (w 0x13cc270800d11a2 0x4c40c686328093 0x16540b4871302a2 0x3e430380b90b22)) (q (w 0xc5203cc4e109d2 0x5a44db818d01b2 0x26c1c3896f01a2 0x138427480ac8127) (w 0x33c07283f2815b 0xdfc50a844d0166 0x11dc04983df015a 0x9c015804900f2))) (q (q (w 0x240038033001a 0x13cc27084e90882 0x279c07c83cb11a2 0x190c2c88628804f) (w 0x110423180a10c0e 0x138409584e909ea 0x9c369407989e6 0x24e2b6887c804f)) (q (w 0x77404985e510f9 0x4ac4688079004e 0xf7c056830309e6 0x279c22084e109d2) (w 0x1c5c23186d2804f 0x4ac013809f0402 0x9e27088d109e6 0x23ec18a802b03d9)))) (q (q (q (w 0x61c0c6819102d2 0x9c04b8387015a 0x9e46880f90882 0x297c38b80490d9d) (w 0x117c41e84e10256 0x12627988d1004e 0x165414982c90aed 0x181c10c81630b1a)) (q (w 0x44c52f871711f6 0x2400780c7002a 0x9c22f883d0092 0x138407c88d10796) (w 0xc6458d400989e6 0x1eec336877a804f 0x21e443d88810fb2 0x12618d8319103a))) (q (q (w 0x209c3e5834d0ffd 0x73c4e1407985de 0x10c04880970d5e 0x2ccc0388a550082) (w 0x3e423184610092 0x1c618d80090882 0x3c2c88a150c65 0x24e1ef81510256)) (q (w 0x265c04785df0031 0x1bbc36f86c11002 0x2c8425884110db6 0x24c20a814908d2) (w 0xa0c389826b0c0e 0x2ec0b5817100ea 0x110459988d10172 0x12400480f90906))))) (q (q (q (q (w 0x11fc25683c5077a 0x1c400480f90906 0x1542024c4410636 0x181c16c873d0066) (w 0x3e4241837f11a2 0x2c403540718012 0x33c0e7873d012a 0x110407c81710432)) (q (w 0xbfc18d83190012 0xf5405d840d0e2a 0x120c23f849b005a 0x117c038800901f2) (w 0xcc17f406b8092 0x2407c848300d6 0x542035c04908be 0x102c0b781710302))) (q (q (w 0x1ac009800b07aa 0x11fc24d802d00e2 0x3e4024845f0906 0x1894445400b8012) (w 0x1262cc8a3d0b4e 0x4040ca804b0511 0x12430687270d9a 0x118c36980110f76)) (q (w 0x27cc1e284a511e2 0x1cc18c800901f2 0x1245b787ba8093 0x207444080730632) (w 0x110403c800b00e6 0x12600580730fb2 0x1cf40a880cf02d5 0x118c2308a55012e)))) (q (q (q (w 0xc52025c00901f2 0x14a4007809d151a 0x5440df80cf0a5a 0x2ec0b781710186) (w 0x120c47880a9005a 0xc6c00480f90096 0x34c367402d80e6 0x295409580f70086)) (q (w 0x1294478846308c2 0x83c01689f3077a 0x3e40248b3311a2 0xac5a6402d8016) (w 0x1ec06181a90112 0x1e5c038873d021a 0xce419d82d912de 0x1cc016837f11a2))) (q (q (w 0xc6400480f90016 0x8041d7400b8636 0x1c404f873d005b 0x1261bf88d105b2) (w 0x12e231809f14a9 0x130c0898507014d 0xf24054814911f6 0x1c5c1e183cf0756)) (q (w 0x3e4025848308fe 0x289c00c404b8012 0x22e430685a30d9e 0x1adc1b282850d8e) (w 0x1d9c128873d0e82 0x12c0078007008a 0x2c592804900f2 0xaac133404b8882)))))) (q (q (q (q (q (w 0xf6c0f180d30ae6 0x21f429f899b0452 0x14fc100860708be 0x2c59280490096) (w 0x253c02e85568017 0x12646880f9076a 0xcc145806902e1 0x11844ce85cf107a)) (q (w 0x167422080f90816 0x186c31b861d11a2 0x19a025c0090092 0x28140b8805b80b6) (w 0x10b421a845f08c6 0x187418d80f90e2a 0x24024861b0c6e 0x12e025812a80bb))) (q (q (w 0x5c4051802b00f9 0x16c502402b82d6 0x117c024861b0c6e 0x163c389802b08c6) (w 0x12c2db858d0c0e 0x234402e861d0636 0x285202dc0f90012 0x76418a8387006e)) (q (w 0x16c01982190022 0x117c231802b01d6 0x16342c786070e26 0x12402e804b0b6e) (w 0x2407c88d10c3a 0x26005831b0632 0xbea005c2150059 0x1832004c0f90012)))) (q (q (q (w 0x22e4317402b8b4e 0x32c093402d8d8e 0x29411b80210076 0x1bec330851f0f4e) (w 0x1f7c39387250cbe 0x2ae426981a70c5e 0x1f1c3e9835b005a 0x2ae414d836515a2)) (q (w 0x562010c35b005a 0x1414259833304da 0xe408489a50de6 0x5fc0b2865f0d2a) (w 0x45438e87270876 0x69c01082b90c5e 0xb455c829b09a6 0x1b8c15e402186b6))) (q (q (w 0x42433585830de6 0x147c05285f30586 0x5fc32f86fb0072 0x45439387250876) (w 0xa6c26981a70c5e 0x9ac1ad802d1572 0x15ec3d640218042 0xc3f340339042)) (q (w 0xe618c8960806f 0x180201dc37f00fd 0x25d442d404988b2 0x177c582404b89ae) (w 0x176154859680b7 0x19e302854508f9 0x1fca034c0030e75 0xef446c406b8006))))) (q (q (q (q (w 0x2bac3154071878a 0x1d623c8afe80e7 0x1e615d88af0725 0xf644108a271049) (w 0x160c40b857b0b02 0x184203dc823103a 0x128c1ee407d9172 0x83c0fe86ce80ff)) (q (w 0x88430f823e8113 0x2243ef408f8642 0x2261ab82f91212 0x24e31c81f90d9d) (w 0x1b3c3e08ad51595 0xbec484802f0126 0x43c0831b05f2 0xc3a04fc823012b))) (q (q (w 0xc6c009810b0336 0x15ec157888a8143 0x1e04110838c8147 0x1d8406480f30052) (w 0x2bb41e580a58632 0x18d43ef889106ae 0x243d081a113aa 0x29e411809f10e6)) (q (w 0x7e410488e50d9d 0xb417840a98632 0x1e04010c021005b 0x224c05482fd01e6) (w 0x1e844118319014e 0x29e04f88730012 0x224c056c63505e5 0xbe418d87810042)))) (q (q (q (w 0x1f0205bc0090f42 0x1b3a056c0a7015a 0x85410087810142 0x2b44498acb0042) (w 0x1e8405387c1016e 0x208c04f88730012 0x3cc1668872813f 0x28415782fd0192)) (q (w 0xd6c18d822f1596 0x22f41c940a789a6 0x26f404783650566 0x23c55386ce811f) (w 0xd6c26980a70f82 0x208c449831b0342 0xfd2047c31b06ba 0x28d41d981b100fe))) (q (q (w 0x184c38f8723088e 0x1b3c43985a7044a 0x824054888b0fbe 0x23c105820303f2) (w 0x29c3e0823f00be 0x224c411835b09a6 0x8fc59d812e80ff 0xbf2047c0ed0636)) (q (w 0x23c3e080a10146 0xc6c03f87a101da 0x8400487a080ff 0x1fc3c0800110e6) (w 0x224203fc8231126 0x137c47f85810b5e 0x1f0430c861b165a 0x1ba047c00110e6))))))) (q (q (q (q (q (q (w 0x2a5c039850306ca 0x1314278807511fe 0x1be3b086171346 0x175c20380130299) (w 0x1440418607070e 0x16bc2dc88ff08c2 0xc640d3806f0b7e 0x21cc00489d50e8e)) (q (w 0x1e04047803b0002 0x29401c889880a3 0x1d1c02888910576 0x23c4ea803b0fbe) (w 0x40d388730012 0x3cc222403b8f02 0x324030813480a3 0x11c40878b5d0946))) (q (q (w 0x1b1c427887d115a 0xb043ef81f70b06 0x1f0405085811122 0xc6c5a387a10ec2) (w 0x103c03c889080c3 0x26f411080c906ca 0x68404986cf05fa 0x1e84268831b0112)) (q (w 0x8fc02f8639168e 0x3c2037c9d50fbe 0x1344030806f0026 0x1e840d0805110e6) (w 0x1fc01d831b168e 0x4e4118761013e 0x11fc24084d90791 0x1862528b6c8077)))) (q (q (q (w 0x21f201dc7170075 0x3a4066406f88be 0x184037803b01f6 0xee3e08013110a) (w 0x1dc18f88f30cf9 0x1d8401d83190072 0xbe2009c013110a 0x2b2c3e083190152)) (q (w 0x25443940138026 0x2932009c8230026 0xd64015403b81c6 0xbe41ba808a8057) (w 0x1be0098061862e 0xbc3678375066d 0x276c0378013062e 0x21f400981a50026))) (q (q (w 0x9f414f82648027 0x1ce07d830080df 0x11fa03ac6350c2d 0x4ea03bc45f093a) (w 0x128c45440138026 0x1fe2d388ce80f3 0x24377802d0d85 0x1b6c00089010036)) (q (w 0x2bd43818365062e 0x10400788ed062a 0x1140218011000e 0x1a404c80970122) (w 0x2bd200dc7550ece 0x4a016c069062e 0x177c009408385c6 0x1cac47680688113))))) (q (q (q (q (w 0x239c3aa408f8002 0x8c3b24091808a 0x2442c081d1004a 0x114117857b0eba) (w 0x94403440238036 0x1bc2011c023004b 0x10c0208023011e 0x44003800f0db6)) (q (w 0x18d42c08764800f 0xb4012801b000e 0x3e2d685f8800f 0x4a008c53b0025) (w 0x15c4009401b8ad6 0x962b980128047 0x4a016c2270025 0x179c00940418a86))) (q (q (w 0x1162f280128087 0x4a034c5eb0025 0xf64009408f8bc2 0x24e11480128123) (w 0x4a04ac2230025 0x26ac00940978456 0x27e4cd80128133 0x4a050ca0d0025)) (q (w 0x1d1400940a394ae 0x29e5488012814b 0x4a054ca750025 0xefc00940ad94de) (w 0x2e61968012816f 0x4a05dca270025 0x249c00940bf828a 0x31e55080128187)))) (q (q (q (w 0x4a065c5d90025 0x249400940cd94ce 0x3461478012819f 0x4a069caa50025) (w 0x255400940d9943a 0x396344801281c3 0x4a075c23b0025 0xcc4009405380a6)) (q (w 0x3de5ba801281e3 0x4a07fc9850025 0x914009404d809a 0x2d605a80128203) (w 0x4a082c8e10025 0x2b94009405780ae 0x35e06b8012820f 0x4a084c3710025))) (q (q (w 0x1984009410d8596 0x45632c80128227 0x4a08bcb0f0025 0x1b14009411b9326) (w 0x2360468012823b 0x4a01ac0350025 0x1d3c00941118222 0x49e52f8012824b)) (q (w 0x4a096c9870025 0x3f40094085810a 0x4e02d801281fb 0x3741b0865b05e9) (w 0x1c52a405b89ae 0x4be24d848e81bb 0x272098c0030ff5 0x1c22e409d800e)))))) (q (q (q (q (q (w 0x4de00382ce826b 0xb2209dc0070a8d 0x1c4a5413d800e 0x5060038a14827f) (w 0x10220a1c0070425 0x1c1d74145800e 0x5260038412828f 0xeaa0a5c0070821)) (q (w 0x1c4c5414d800e 0x556003864c82a3 0xa20abc00715f9 0x1c4a24029800e) (w 0x406003810082b3 0x2bfa094c0070251 0x1c084415b800e 0x576003868a8213))) (q (q (w 0x21208ec0070239 0x1c0384085800e 0x1e003800a80e3 0x272005c26b05d5) (w 0xe8c15081830162 0x1de07980768163 0x2d604480b501e1 0x3c6315820d0281)) (q (w 0x1fd419181291111 0x794039415f8006 0xd52039c8e50dde 0x58600187f501de) (w 0x221c01380850ddd 0x1df4000886f0d4e 0xc3fa815f103e 0xc6400187f5121a)))) (q (q (q (w 0x2b2013c0030fea 0x1fd410588890b66 0x2d0443040858006 0x222443c80850532) (w 0x207c3be800110de 0x220a042c02702be 0x9e01380850aea 0x2434484816106d9)) (q (w 0x21600187f5064a 0x9a0afc10f10f1 0x2243144027810a 0x1e7446981f6810b) (w 0x58e013872882c3 0xdca0b2c49d0435 0x18d405a41678636 0x220c01387bd09fe))) (q (q (w 0x4a2013c88902c6 0x3a408440b5862e 0xd9437a40e981fa 0x40403283da8253) (w 0xd520b1c321006a 0xc6c049872f02ce 0x59e01680030fea 0xc6c0b3815f0621)) (q (w 0x243a0afc0030fea 0x45401c85d10132 0x212c4418319005a 0x16042bf85750f7a) (w 0x221c0af80030fea 0x15ec02687bc82cf 0xdd4246863082d3 0x18f40448317122e))))) (q (q (q (q (w 0xc3fa80bb10f2 0x5a60b4888302ce 0x10602080950249 0x212c441801112d9) (w 0x18342c185990b4e 0x1f6c1ac86c71172 0x5a440f800110de 0x9e013815f0efa)) (q (w 0x1f6c013800902c1 0x443780030fea 0x57c3be8169103e 0x10418c8072804f) (w 0x443780270f7a 0x1df40b38169103e 0x275400187f502be 0xb1404e402783d2))) (q (q (w 0x135c57d404185a6 0x9e01381f280e7 0x265204ac5c5016d 0x129401340b78bb6) (w 0x58631f802682bf 0x9a0b3c637004d 0x139c01341698c82 0x5b6253802682d7)) (q (w 0x9a0b7c521004d 0x6fc013417189de 0x5d60dd802682e7 0x9a0bbc4e9004d) (w 0x13ac01341798c76 0x5f6276802682f7 0x9a0bfc4e5004d 0x14240134181889e)))) (q (q (q (w 0x61628380268307 0x9a0c5c50d004d 0x148c013418d8a16 0x6662938026832f) (w 0x9a0cdc455004d 0x12ac01341a388ae 0x6a624f8026834f 0x9a0d5c4a1004d)) (q (w 0x136401341b18932 0x6ee29580268373 0x9a0dfc4db004d 0x6d401341c389ba) (w 0x6ce0d98026836b 0x9a0d7c1af004d 0x71401341c78392 0x72629c8026838b))) (q (q (w 0x9a0e7c52f004d 0x14d401341d18a66 0x9e29b802683a7 0xf7a0eac51709f9) (w 0x145c0e641d78a2e 0x77628b843e839b 0x13e20f0c5170c85 0x145c27d41e58a2e)) (q (w 0x37e22580de83cf 0x186a00fc359003d 0x60c314416b82d6 0x56618b815883d3) (w 0x2ce0e880b3039d 0x2c5a097c091025d 0xfc4105821501e6 0xf0c04f810907ee)))))))) (q (q (q (q (q (q (q (w 0x73a04fc15f01d2 0x1c2074c18102fe 0x47404880cb148e 0x68c1fc41098936) (w 0x128c0c6809d007e 0xc60188038823b 0xe60d181c7004d 0x6363b580010f95)) (q (w 0x4120d1c4c10c0d 0x27441ed4105805a 0x722086c10d005a 0x117c09741c78302) (w 0x3e2ed800e825f 0x4720f5c097010d 0x2640488495012e 0x1bf208ec1a7021e))) (q (q (w 0x18020f6c5ad0b76 0x60c31641f182a2 0x170c2d886fc83e7 0x8362df82d6840b) (w 0x21b209ec13d0bfd 0x8161028089054a 0x21c2109c02d1359 0x87643a82198aea)) (q (w 0x24c3784205840a 0x88e2c087b8843f 0x8142de887513aa 0x21c410180ac840b) (w 0x8962c085750f72 0x89e11780d3166d 0x1ee41028089157d 0x89443a4227844e)))) (q (q (q (w 0x123a102c205044e 0xb5412142258306 0x89e1018319005a 0x3c2056c2110159) (w 0xd3430640f18112 0x8ae15185e88453 0x21430c84b70419 0x83643b821d0b3a)) (q (w 0x291408a810f02c5 0x2c9c07f85d2822b 0x2a604486090152 0xb7c07fc57b0f71) (w 0x87443882050152 0x10b42e940a9841a 0x3c443680eb0196 0x15e400e88470ef2))) (q (q (w 0x21c4304857b166e 0x81410680a91036 0x8bc00e40a9843a 0x3ae0c28084803b) (w 0x3c41ed82a503d9 0x58e05480bb0112 0x2a40b185ef0c89 0xf84018874882c7)) (q (w 0xc610580110abe 0xb412383ed01b1 0xc6410580110abe 0x88c0548031108e) (w 0x272018c16310ea 0xc435a40a982e6 0xfe421283f681b3 0xb42e8810082c7))))) (q (q (q (q (w 0x5ce05e81a48203 0x7220f6c19b0bf1 0x8160af81c98336 0x51a0a0c1410c59) (w 0x6cc04e420b88c6 0x117c11241b3838a 0x12dc0eb41c58362 0x215c0db806a841b)) (q (w 0x17c190802d0186 0xc84109405f847e 0xc6c522405f80be 0x4ce18d81328187) (w 0x86a083c10f020d 0x920d5c31b0356 0x62426141b787b6 0x84e26f898e8313))) (q (q (w 0x83210ec0ef0d6d 0x574040420d8326 0x49c3c8415d8142 0x5760ae84f109be) (w 0x764484821d0889 0xbe418d87d9135a 0x6363e3818d0636 0x1f620ecc0ef0889)) (q (w 0x1f1c18d80f302ca 0x1f5c00487c6843b 0x2442474223831a 0x1f640af845f0306) (w 0x1dac11187890042 0x1f8c0c687d7043a 0x126c0ae421d8f96 0x1f5c10e87d908be)))) (q (q (q (w 0x15e43ee415d831a 0x8763ec845f01ee 0xbf407988f30051 0x117c231831902ae) (w 0x63410e87d682af 0x28a0aec15d0fa2 0x6c4530418d82f2 0x576001815c843b)) (q (w 0x6d409b422393b6 0x2c605883a0826f 0xe82111c2230101 0x4de31e83a3026e) (w 0x1ada03cc03f00f1 0x245c0d2802f017a 0xdd404580030f8e 0x202017c22302ba))) (q (q (w 0xbe0ae802f062e 0x11fa012c5930049 0x1202040c45f0362 0x4fa045c3c501f6) (w 0x6a40c181f30072 0x24c012825a8073 0xf0c1e7814907b6 0x118400385610792)) (q (w 0x96302845f08c6 0x2a205ec1fb03b9 0x169c11440a9835e 0x4fe151862a81f7) (w 0x396086802d01c9 0x27a2013c1b3004d 0x52c0f2410d86c6 0x44364145828a)))))) (q (q (q (q (q (w 0x43bf415d8ef6 0x3400a83ac835f 0x2b401741dd802e 0x2dbc048887a815b) (w 0xba406b41e58af6 0x4b2063c0c7113e 0x1fec3d480d78022 0x15e42bf85830fee)) (q (w 0x290c5a78162825b 0x2e43f780710db2 0x126c28780a500a6 0x4b43f5812f0e0a) (w 0x17c59e405380d6 0x43f5876d00ae 0x1ac02987f1025a 0x9e0cd802680a7))) (q (q (w 0xd43bf857b0ed1 0x4143b440a58176 0x1dd42bc85830efe 0x1dec04480a50122) (w 0x15fc51c877e814b 0x2943c185751462 0x8544d940a58ef6 0x2ee108802e8173)) (q (w 0x4160bc81830c61 0x18f4058c0b1061d 0x4b61ba8317010e 0x1fc2097c0b30281) (w 0x53424041418062 0x58e2108300829b 0x6648689090031 0x620e0c5450381)))) (q (q (q (w 0x58a00cc325163a 0xc6448688e50cf6 0x643c1800110ea 0x13441280030ff6) (w 0xe60b080388033 0xfac3d1836300e5 0x209418b8ad505f6 0x15ec44641638002)) (q (w 0x58e00c87c302c6 0x21fa0fdc3eb0349 0x7ec3d1819f0072 0x48c090804f10a2) (w 0x18408181630d0a 0xc5c00c87c3122e 0x20944f78001104a 0x2a3c14440398002))) (q (q (w 0x1f0c18b8039005e 0x21d400088250032 0x405a88248073 0xe601c889510ea) (w 0x1f0c5b5805710fd 0xa2401c87830032 0xba01cc0190f86 0x83c017404f8406)) (q (w 0x1860fe802e80af 0xba090c5b1005d 0x9ac13341238b92 0x7ee135826282c7) (w 0x174a0fec26b0b9d 0x16dc017420384d6 0x84649b802e841f 0xba0f7c26b03dd))))) (q (q (q (q (w 0x27540174223951e 0xf601e802e844b 0xba02ac055005d 0x70401742298c9e) (w 0x8b613588b28383 0xba069c0d3005d 0x10401740e181c2 0x8c616e802e8083)) (q (w 0xba00ec26b0039 0xdec0174227844e 0xbe09e802e846b 0x208209ec22d06b9) (w 0x15c10541af835e 0x21c2108c21105fe 0x643e141af835e 0x8de0c289a0845b))) (q (q (w 0x8e63c2800110ed 0xea02dc5a700b5 0x384014403b8636 0x175401440e18452) (w 0x15d4044822c8453 0x8d60bd82348477 0x26220bbc1771311 0x7d402d417582ea)) (q (w 0x7d62df823680b7 0x2120c6c19b0319 0x2dc0b480f103ea 0x15e43d9819b02d2) (w 0x1eea05bc575045a 0x1f145428365020a 0xacc07d87270d9a 0x4c11d818d0f56)))) (q (q (q (w 0x1ecc05b87c502f2 0x4e2ba8579045a 0x1eea05bcb471311 0x244c440f18252) (w 0x1da400080210f72 0x2418b87ac8013 0x3e44c440098f8a 0x1ee03d87ac81f3)) (q (w 0x17fc0e3813f0269 0x3ee0b485bf02f6 0x1d2082c15d1039 0x7ea094c5af032e) (w 0xbc0928093160a 0x16bc09485ff0456 0x16540c581690bb6 0x5a42ed86290222))) (q (q (w 0x6fc0bd8814805f 0x4960b480848223 0x4a6092816f00e9 0x61409485bf042d) (w 0x49601781250306 0x5a40c281bf025d 0x5a40974129824a 0xbc095412f824a)) (q (w 0x43dc402f8252 0x22407d41298f5a 0xbc0bd8181025e 0xc3d4402f824a) (w 0x1762ee805c81f7 0x1802092c1ab1039 0x8e4413412f8336 0x4fe2708988826b))))))) (q (q (q (q (q (q (w 0x2482098c0390261 0x4da0b4c53f0402 0x8a09bc31706ea 0x17e2011c08f055a) (w 0x89c59b408f817a 0x4c205ec0030fe2 0x2f643880bd0aea 0x1de400e863501b1)) (q (w 0x86409880bd00be 0x1ee200ec87101fe 0x2f600e8b2b01ae 0x211c05e857f0261) (w 0x119c10f8098817b 0x1fc405c860710da 0xc00e8011017a 0x2f60018052803b))) (q (q (w 0x2c618b80b1010d 0x262206bc0010149 0x27c0db40a98152 0x7440d409f8022) (w 0x1be0ed806e81b3 0x55207fc019167d 0x4405c41318416 0x12617080488173)) (q (w 0x9a080c3190201 0x15ec0094027834e 0x1fe1af807e8027 0x2622072c05f01c9) (w 0x3b44c4415589e6 0x39e073898881db 0x26220b7c4f51311 0x3d44c4417b837a)))) (q (q (q (w 0x6060d6898881eb 0x26220c6c1c31311 0x5c44c4417d82fa 0x53e0a9814e82e3) (w 0x7320d5c15303a9 0x54c0e541ad82a6 0x54e0a981e6836f 0x6140a889fd00e1)) (q (w 0x66c10281cf030e 0x12e1b1804a830f 0xcea021c0430c51 0x1a02062c607018a) (w 0x6e434041bd827e 0x6c40c184908387 0x176c04741c788be 0xbc06385b9011a))) (q (q (w 0x23e0c88188811b 0x31e1f483ef0425 0x4920c4c1dd0035 0x5e4075412581da) (w 0x5e407581888323 0x65c0c981f08313 0x23e20cbc6290c56 0x5320e5c19b0c7a)) (q (w 0x3400b8015028e 0x360dc816d01e6 0x1b1c09b82851039 0x7bc512807d0fe6) (w 0x18a4315818306ca 0x162c0bc8599098a 0x5601784310406 0x2dbc04481970f65))))) (q (q (q (q (w 0x21ea03ec1790af2 0x22403e817903d2 0x16b40c8812a80fb 0x4aa03ec43100fa) (w 0x1fca0a3c4310b5a 0x72c3dd807f026e 0xbc440807d098a 0x85c090814710f6)) (q (w 0x6740bb407f8862 0xd943bd815d0722 0x26c0c58631004e 0x543dd402782f2) (w 0x1c9c366802703e2 0x1fc40e83590c26 0x51c44082170242 0x10c42cc84c5005e))) (q (q (w 0x3ac03e819b02f2 0x2240bc81e902f2 0x76000801c802b 0x9e17d890d0051) (w 0xe3c01782bb0459 0xf6a03ec35705ee 0x2a03fc01b03d2 0x19c098400b802a)) (q (w 0x19e22f849b0116 0x22e07680f9035d 0x22342c082250f7d 0x1b0202ac88f00aa) (w 0xc6c11880611212 0x21ea030c389035e 0xc0407186c1020e 0x6bc18d823100c2)))) (q (q (q (w 0x59443d40618712 0x18404dc0f30636 0x21ec0f281c481d7 0x1efc03080550042) (w 0x213202ac0eb0efe 0x21ea075c7bf0b06 0x3ae03080eb0936 0x2bdc03881e50235)) (q (w 0x1efc07581bd0902 0x22c17f80570422 0x15603080550712 0x15402bc27f0f7d) (w 0x154070806080ab 0x1062e8804081c3 0xd9408f86ff139d 0x11c18889bd0206))) (q (q (w 0x8840ce80410482 0x32407980290efe 0x38440683190b36 0x10602a804f00c2) (w 0x13c020808b05fd 0xfa020c38900aa 0xc6c42b803b012e 0xe2404584448077)) (q (w 0x8240fc86c0807f 0xb44e8887a808f 0x22c2cd80470632 0x18d414440478712) (w 0x6bc447816f0c36 0x11c3df8389007e 0x2dbc4fb887a80ab 0xe2401f81af0116)))))) (q (q (q (q (q (w 0x21ea030c0470f7e 0x9bc4468b6f0196 0x5dc09f8155003e 0x1efc02a8061098a) (w 0xfc3bf81af008e 0x21200fc0410712 0xa24281803f8c6a 0x1bec010888f0a36)) (q (w 0x11e0d081f70d96 0x104023809b0efd 0x1efa023c01f098a 0xf2a02ac04700be) (w 0x55c30385450052 0x223c26f84f104de 0x1efc02a877f0042 0x49a023c01f008e))) (q (q (w 0x5fc137887b08be 0x21ea023c0470372 0xa202ac04700ee 0x1ab2030c45f0142) (w 0x204010888f007e 0x1dfc023806113ee 0x1d201fc01f00aa 0x19c34f888d040e)) (q (w 0x143c010888f0c0e 0x7c22f803f0306 0x21ec02a877f008e 0x3bc197821a803f) (w 0x1efc09e80930d82 0x10443d805f135a 0xe2400f81af0636 0x7c1ba8820803f)))) (q (q (q (w 0xfe00f88210162 0x18f41ba811300ad 0x7e01f801f1042 0x7e00f80030fed) (w 0x6ca01fc10f038d 0x4943f3404180d2 0x15ec00f40478006 0x12c202bc0db00ab)) (q (w 0xc6c06183010076 0x15c0ba80fb01da 0xfc035403b80aa 0xae45c802a80af) (w 0x7c02380130075 0x59c0b8861a8077 0x1860b3816a808f 0x1eea033c575003d))) (q (q (w 0x1ea40bb80f90102 0x1543b480030252 0x69c0e4403b8076 0x207402281e880eb) (w 0x176c0f440778222 0x74405981b68117 0x22c09581b9011e 0x71c22f81b101d2)) (q (w 0x65403a408b8306 0x166400a82b30ee6 0x66c04481ed0c02 0x360bf800c80eb) (w 0x4ac038817f0909 0x2682038c15f0386 0x1eca047c1bf041e 0x15d4116857900ea))))) (q (q (q (q (w 0x1d626b835b003e 0x25e0bc85750459 0x1eea03ac01f00ea 0xec03a80d9007e) (w 0x186a01fc0550f5a 0x59c30c8235011e 0xfe02a803f0f8a 0x15d4116808b0f75)) (q (w 0xfc3b48129003e 0x7c04b80550076 0x4c3d6403b80aa 0x4e00f803b00aa) (w 0x135c06a89150c15 0xddc009403b8b42 0x2240978816807f 0xda03ac1790af2))) (q (q (w 0x23e0098037844a 0x2c40a85db0bf1 0x73c047818d02fa 0x15e440b819b0352) (w 0x209400f881d0306 0xe1c529400b80ce 0x5e42ba8018812f 0x11c009801f0016)) (q (w 0x25c0a880748017 0xc6401d8825103a 0xee3b8805b0fce 0x36401d8077104d) (w 0x7c047803f0016 0x50c120405b8026 0x27440e981df0156 0x162c0fe802d0852)))) (q (q (q (w 0x1f9c18c805b0c2e 0xac41c3809d0006 0x20740c181e90c5a 0x36401d8827005e) (w 0xfc0478013003e 0x14009402f8016 0x1406c402f805e 0x59c41385a7021a)) (q (w 0xfc3b8800b005e 0x16009801f011e 0x292005c0d701b1 0x1406c800100be) (w 0x540c340018026 0x664021401582be 0x4e400681b30376 0x3cc0ad805908fe))) (q (q (w 0x40b68013064a 0x36052800100ae 0x14a013c319004d 0x140018013044a) (w 0xee05e8004805f 0x2a1401fc3650225 0x7c15d802b0d8e 0x5402e862a8057)) (q (w 0x12144a880a90bb6 0x5dc0af820500e2 0xd200ac17901f2 0xac00c801507b6) (w 0xbc01d80f90102 0x4002801302ee 0x13c114859a802b 0x640bc808b0232))))))))) (q (q (q (q (q (q (w 0xae08c80bd0aea 0x169c05e803f015d 0x541ad819d0056 0x3400f80010026) (w 0x9c3fe4005800a 0x40098003000a 0x4ea000c00100c2 0x161d183a1036a)) (q (w 0x3600f857501fd 0x5841ba81f300d5 0x4e00083170002 0xdd40b080050c55) (w 0x1f9a000c0130002 0x1e2002c003017a 0x1eec00686f50046 0x30c2bc87b31262))) (q (q (w 0x1543b480bd0636 0x2ba009c033003e 0x15642d3835901e2 0x1eb43e28769017a) (w 0x7c009819500aa 0xbec01080f88027 0x4a400187a90012 0x46402a87ad0f8a)) (q (w 0x342009c0010026 0x83431440158112 0x212015c089019e 0x2cb42d789a1096e) (w 0x8b431a86190c36 0x154009801f0aea 0x2f2017c0370027 0xbe0178013044a)))) (q (q (q (w 0x205c03185d10139 0x2bcc2bc8101005a 0x7c00187e70632 0xce00980670032) (w 0x126c06881090901 0x2dc05e403588be 0xde009822f149e 0x4c05e80270015)) (q (w 0x922005c033006e 0x542013c065005a 0xc9431a8027017e 0x8c06381d6804f) (w 0x64c04e803503e2 0x45c31480490052 0x36431a8089019e 0x8e00c802701ae))) (q (q (w 0x2f403281010031 0x843bd40278026 0x45c01480351102 0x9c06b80d90112) (w 0x2c00980190046 0x7c2ba8001017a 0x4c19281148047 0x111c28e4027817a)) (q (w 0x54436580a30df6 0xd94281819300fa 0x8bc04480cf0c52 0x400581a1005e) (w 0xbe00980190c6a 0x15e442980210ee9 0x7c00c8027005e 0x8c000800b0026))))) (q (q (q (q (w 0x6019801f0aea 0x2e07380f50291 0xc000804d0f51 0x32009c01f0af6) (w 0x60098001025a 0x2202006c513029d 0x7ac04e4013866e 0x660c0817b06ea)) (q (w 0x181c1ed846301f9 0x44044801b1432 0x2864035401b8002 0x8ca00fc0010022) (w 0x2010c00111ca 0x171400040238ac2 0xbe0918000804f 0x2019c2010001))) (q (q (w 0x16cc0004035842a 0xee44f8000806f 0x201fc94f0001 0xf24000404395aa) (w 0x13e11980008093 0x201ec03d0001 0x1c000405381be 0x15604c8000800f)) (q (w 0x202bc0d30001 0x25400040118022 0x16e056800080b3 0x2007c00f0001) (w 0x94000405d823a 0x18607b8000804b 0x2031c0b90001 0x88c000406581ca)))) (q (q (q (w 0x1c605d800080cf 0x203ac1690001 0x2340004077813e 0x1e610580608003) (w 0xc64004407d80c6 0x2401082f88013 0x8603a807c8013 0x124095802f0045)) (q (w 0x845b580088047 0xbfc01a80788013 0x441a340218052 0x8e0e080228053) (w 0x332032c31900c9 0x1a40b1837f10aa 0x1240bf821d00ee 0xcc0f18029002e))) (q (q (w 0x1da00bc0930022 0x2400b80451432 0xcc04980230036 0x14401080110052) (w 0x2dac0ff4009803e 0x200bcb6b045a 0x9403040018c6a 0x9c01b812a8037)) (q (w 0xfc013812a803f 0x4450c40218c3a 0xa400f801a8047 0x26011806b0012) (w 0x276400a802b0075 0x5600480110072 0x54a00dc46500c1 0x5e403f401f8972)))))) (q (q (q (q (q (w 0x622011c0110112 0x8c0cd8053001e 0x3e008808902f2 0x6140e880410c51) (w 0x16a011c167037e 0x1ea2012c5990b46 0xc026808313ea 0x9e09487688007)) (q (w 0x63a001c0030009 0x1941e5831900aa 0xce40364005805a 0x584037804f028a) (w 0xe7c01a80e70016 0x276c0d281590086 0x2418b801906ea 0x36406b807a8017))) (q (q (w 0xc002800b0012 0x1ae2005c003016e 0xe42c0801982e6 0xc3c00280630106) (w 0xdd40438093062e 0xd44ed40298012 0x18f45b540198032 0x237a015c2ed0282)) (q (w 0x29406a819f00e6 0xd8c00480290056 0x24c00c810300ce 0xc5c1ba830f010e) (w 0x4340524019800a 0xe401885a30053 0x19c00c800f02c2 0x29200cc009062e)))) (q (q (q (w 0x6400480d90096 0x68c006862c8057 0xcec0f080c50182 0xac02b807105fe) (w 0x6b4036837f00c2 0x6401380110356 0x2400180050016 0x4ac00d8104801b)) (q (w 0x1c401e805b005e 0x36401280290012 0x3400780390012 0xc00580090032) (w 0x18c00986ea8017 0xdd418b830d0126 0x2c09a87c5141e 0x2e0018009000a))) (q (q (w 0x36484804f05f1 0x372007c31b1211 0xe2008c089014e 0x76400780110b02) (w 0x2c004831b001a 0x17c002400b8006 0x742c08014800b 0x14006c0a5004e)) (q (w 0x240058003016a 0xc00580b7008e 0x2405a800c801f 0x24240a5400d800a) (w 0x3418d80210086 0x1640308009003e 0x3c001800b00c6 0x6a41848494801b))))) (q (q (w 0x15404881f30306 0x3e0048167020a 0x2194099810b000d 0x38c011846a800f) (w 0x3c0d3805d000e 0x18405a8009001a 0x5a003c0030016 0xc00380050002)) (w 0x16 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h28 h44 h52 h59 h60 h64 h89 h91 h94 h122 h125 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u59 (R u57 Z2914 57) 59)
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u63 := (R u60 (R u59 (R u57 Z3000 57) 59) 60)
  have u51 := (R u60 (R u59 (R u57 Z3001 57) 59) 60)
  have u43 := (R u60 (R u59 (R u57 Z3002 57) 59) 60)
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2369179 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4052,(R u1 Z5 1),(R u1 Z5 1)⟩,Z899,(R u37 Z1879 37),(R Z2910 u116 116)⟩,⟨⟨(R u7 Z305 7),(R Z4145 u43 43),(R u7 Z305 7),(R u7 Z305 7)⟩,Z1106,(R Z2167 u122 122),Z3428⟩,⟨Z491,(R (R Z1340 u94 94) u122 122),Z2381,Z3799⟩,⟨(R u71 Z733 71),(R u127 Z1594 127),(R u60 (R u52 Z2665 52) 60),(R Z3955 u51 51)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4073,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u91 Z945 91),(R u37 Z1913 37),(R u127 Z3245 127)⟩,⟨(R u7 Z335 7),(R u71 Z1161 71),Z2256,Z3525⟩,⟨(R (R Z569 u28 28) u44 44),(R u91 Z1428 91),Z2462,Z3875⟩,⟨Z774,(R Z1654 u94 94),Z2764,(R Z3975 u51 51)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4096,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1017,(R u101 (R u71 Z1997 71) 101),Z3304⟩,⟨(R u65 Z422 65),Z1202,(R u101 Z2320 101),Z3612⟩,⟨Z626,Z1502,(R u121 Z2525 121),Z3910⟩,⟨Z800,Z1751,Z2794,(R Z3994 u51 51)⟩⟩,⟨⟨⟨Z185,Z4121,Z185,Z185⟩,Z1067,(R u121 Z2096 121),Z3351⟩,⟨Z467,Z1227,Z2362,Z3670⟩,⟨Z685,Z1519,(R Z2592 u122 122),(R Z3930 u51 51)⟩,⟨(R u65 Z856 65),Z1818,Z2839,Z4013⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4057 u43 43),(R u65 Z21 65),(R u65 Z21 65)⟩,Z904,(R u101 Z1890 101),Z3158⟩,⟨⟨(R u7 Z314 7),Z4151,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1114,Z2205,Z3437⟩,⟨Z520,(R u91 Z1384 91),(R u127 Z2414 127),Z3818⟩,⟨(R u71 Z742 71),Z1606,(R (R Z2722 u49 49) u61 61),Z3961⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4083,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u91 Z958 91),(R u101 Z1934 101),(R u127 (R (R Z3258 u123 123) u125 125) 127)⟩,⟨(R u71 Z364 71),(R u71 Z1169 71),Z2264,Z3550⟩,⟨Z578,(R Z1446 u124 124),Z2468,Z3881⟩,⟨Z778,(R u37 (R u1 Z1666 1) 37),Z2773,Z3981⟩⟩,⟨⟨⟨Z155,(R Z4106 u43 43),Z155,Z155⟩,(R Z1021 u116 116),Z2034,Z3319⟩,⟨Z440,Z1212,Z2332,Z3616⟩,⟨Z632,Z1506,Z2541,Z3916⟩,⟨Z804,Z1755,Z2798,Z4001⟩⟩,⟨⟨⟨Z189,Z4125,Z189,Z189⟩,(R Z1075 u69 69),(R u121 Z2109 121),Z3380⟩,⟨Z476,Z1232,Z2368,Z3710⟩,⟨(R Z699 u94 94),Z1556,Z2639,Z3940⟩,⟨Z866,Z1845,(R u127 Z2847 127),Z4021⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4061,(R u65 Z26 65),(R u65 Z26 65)⟩,Z908,(R u101 Z1898 101),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨(R u71 Z319 71),(R Z4158 u51 51),(R u71 Z319 71),(R u71 Z319 71)⟩,Z1125,(R Z2219 u123 123),Z3454⟩,⟨(R u91 Z531 91),(R (R u91 (R Z1391 u89 89) 91) u123 123),(R u127 Z2424 127),Z3827⟩,⟨(R u71 Z749 71),(R (R Z1629 u28 28) u64 64),(R u101 Z2738 101),Z3967⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4088 u43 43),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u52 Z980 52),(R u101 Z1939 101),(R u127 (R Z3262 u123 123) 127)⟩,⟨(R u71 Z368 71),(R u71 Z1175 71),(R u37 Z2285 37),Z3566⟩,⟨Z594,(R (R Z1470 u25 25) u61 61),Z2483,Z3899⟩,⟨Z790,(R u101 (R u65 Z1704 65) 101),Z2783,Z3986⟩⟩,⟨⟨⟨Z164,Z4110,Z164,Z164⟩,Z1032,Z2052,Z3325⟩,⟨Z450,Z1219,Z2342,Z3632⟩,⟨(R Z651 u69 69),Z1511,(R (R Z2566 u49 49) u58 58),Z3922⟩,⟨Z810,Z1759,Z2803,Z4005⟩⟩,⟨⟨⟨Z284,Z4134,Z284,Z284⟩,Z1089,(R (R (R Z2140 u41 41) u44 44) u58 58),Z3386⟩,⟨Z481,(R (R (R Z1311 u25 25) u28 28) u58 58),Z2372,Z3750⟩,⟨(R Z704 u94 94),(R u91 Z1584 91),(R (R Z2645 u116 116) u123 123),Z3945⟩,⟨Z878,(R Z1865 u116 116),(R u52 Z2872 52),Z4025⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4069,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z913,(R u37 Z1906 37),(R (R (R Z3206 u94 94) u122 122) u125 125)⟩,⟨(R u71 Z328 71),(R u7 Z1132 7),Z2250,Z3481⟩,⟨Z546,(R u91 Z1422 91),(R (R Z2456 u44 44) u64 64),Z3866⟩,⟨Z765,Z1649,Z2753,Z3971⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4092,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1001,(R u37 (R u7 Z1962 7) 37),(R u127 Z3294 127)⟩,⟨(R u1 Z398 1),Z1196,(R u101 Z2307 101),Z3589⟩,⟨Z598,(R (R (R Z1495 u89 89) u94 94) u125 125),Z2487,Z3903⟩,⟨Z796,Z1732,Z2790,Z3990⟩⟩,⟨⟨⟨Z181,(R Z4116 u43 43),Z181,Z181⟩,Z1054,Z2056,Z3331⟩,⟨Z455,Z1223,Z2356,Z3661⟩,⟨Z676,Z1515,(R (R Z2588 u116 116) u122 122),Z3926⟩,⟨(R u65 Z840 65),Z1799,Z2833,(R Z4009 u43 43)⟩⟩,⟨⟨⟨Z290,(R Z4140 u43 43),Z290,Z290⟩,Z1101,Z2150,Z3422⟩,⟨Z485,(R (R (R Z1336 u89 89) u94 94) u122 122),Z2376,Z3760⟩,⟨(R u7 Z719 7),(R u127 Z1589 127),(R u60 (R u52 Z2661 52) 60),Z3951⟩,⟨Z892,(R Z1869 u116 116),(R Z2906 u116 116),(R Z4029 u51 51)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4053,(R u1 Z15 1),(R u1 Z15 1)⟩,Z901,(R u37 Z1880 37),(R Z2911 u116 116)⟩,⟨⟨(R u7 Z306 7),Z4147,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1108,(R Z2168 u122 122),Z3432⟩,⟨Z493,(R u91 Z1372 91),Z2382,Z3801⟩,⟨(R u71 Z736 71),(R u127 Z1595 127),(R u60 (R u52 Z2667 52) 60),Z3956⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4074 u51 51),(R u1 Z45 1),(R u1 Z45 1)⟩,Z947,(R u37 Z1915 37),(R u127 Z3246 127)⟩,⟨(R u7 Z340 7),(R u71 Z1163 71),Z2258,Z3528⟩,⟨(R (R Z570 u28 28) u44 44),Z1431,Z2463,Z3876⟩,⟨Z775,(R Z1655 u94 94),Z2768,Z3976⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4100,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1018 u116 116),(R u101 (R u71 Z1999 71) 101),(R Z3316 u124 124)⟩,⟨(R u65 Z424 65),Z1205,(R Z2325 u125 125),Z3613⟩,⟨Z628,Z1503,(R u121 Z2529 121),Z3911⟩,⟨Z801,Z1752,Z2795,Z3995⟩⟩,⟨⟨⟨Z186,(R Z4122 u51 51),Z186,Z186⟩,(R Z1070 u69 69),(R u121 Z2100 121),Z3359⟩,⟨Z469,Z1228,Z2365,Z3689⟩,⟨Z687,Z1520,(R (R Z2593 u116 116) u122 122),Z3931⟩,⟨(R Z859 u89 89),(R u52 Z1830 52),(R u127 Z2841 127),Z4015⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4058,(R u65 Z22 65),(R u65 Z22 65)⟩,Z905,(R u101 Z1891 101),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R u7 Z315 7),(R Z4153 u51 51),(R u7 Z315 7),(R u7 Z315 7)⟩,Z1121,Z2211,Z3439⟩,⟨(R u91 Z522 91),(R u91 (R Z1388 u89 89) 91),Z2415,Z3820⟩,⟨(R u71 Z745 71),Z1614,(R u101 Z2729 101),Z3962⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4085,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u91 Z961 91),(R u101 Z1936 101),(R u127 (R (R Z3259 u123 123) u125 125) 127)⟩,⟨(R u71 Z365 71),(R u71 Z1171 71),Z2267,Z3551⟩,⟨Z579,Z1447,Z2477,Z3896⟩,⟨Z785,(R u101 (R u65 Z1692 65) 101),Z2776,Z3983⟩⟩,⟨⟨⟨Z158,Z4107,Z158,Z158⟩,(R Z1022 u116 116),Z2049,Z3321⟩,⟨Z441,Z1213,Z2335,Z3618⟩,⟨Z635,Z1507,(R u52 Z2553 52),Z3919⟩,⟨Z805,Z1756,Z2799,Z4002⟩⟩,⟨⟨⟨Z191,Z4129,Z191,Z191⟩,Z1076,Z2112,Z3382⟩,⟨Z477,Z1234,Z2369,Z3713⟩,⟨(R Z701 u94 94),(R (R Z1579 u27 27) u63 63),(R (R Z2641 u116 116) u123 123),Z3941⟩,⟨Z873,Z1846,(R u127 Z2850 127),Z4022⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4063,(R u65 Z31 65),(R u65 Z31 65)⟩,Z909,(R u101 Z1899 101),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u71 Z320 71),(R Z4160 u51 51),(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1126 u94 94),(R Z2220 u123 123),Z3456⟩,⟨(R u91 Z535 91),(R (R u91 Z1392 91) u123 123),(R u127 Z2427 127),Z3830⟩,⟨(R u71 Z751 71),(R Z1630 u64 64),(R u101 Z2742 101),Z3968⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4089,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u52 Z983 52),(R u101 Z1940 101),(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩,⟨(R u71 Z369 71),Z1182,(R u37 Z2291 37),Z3568⟩,⟨Z595,(R (R Z1472 u25 25) u61 61),Z2484,Z3900⟩,⟨Z791,Z1712,Z2784,Z3987⟩⟩,⟨⟨⟨Z178,Z4112,Z178,Z178⟩,Z1041,Z2053,Z3326⟩,⟨Z452,Z1220,Z2345,Z3633⟩,⟨Z652,Z1512,Z2574,(R Z3923 u43 43)⟩,⟨Z811,Z1760,Z2804,Z4006⟩⟩,⟨⟨⟨Z285,(R Z4135 u51 51),Z285,Z285⟩,Z1097,(R (R (R Z2141 u41 41) u44 44) u58 58),Z3388⟩,⟨Z482,(R (R (R Z1312 u25 25) u28 28) u58 58),Z2373,Z3754⟩,⟨Z705,(R u91 Z1585 91),(R Z2646 u123 123),Z3947⟩,⟨Z879,Z1866,(R u52 Z2878 52),(R Z4026 u43 43)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4070,(R u1 Z37 1),(R u1 Z37 1)⟩,Z914,(R u37 Z1910 37),(R (R (R Z3207 u94 94) u122 122) u125 125)⟩,⟨(R u71 Z330 71),(R u7 Z1137 7),Z2251,Z3485⟩,⟨Z548,(R u91 Z1423 91),(R (R Z2458 u44 44) u64 64),Z3868⟩,⟨Z768,Z1650,Z2755,(R Z3972 u43 43)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4093 u51 51),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1002,(R u37 (R u7 Z1973 7) 37),(R u127 Z3298 127)⟩,⟨(R (R Z410 u25 25) u41 41),Z1197,(R u101 Z2311 101),Z3608⟩,⟨Z599,(R (R (R Z1496 u89 89) u94 94) u125 125),(R u121 Z2516 121),Z3904⟩,⟨Z797,Z1735,Z2791,(R Z3991 u43 43)⟩⟩,⟨⟨⟨Z182,(R Z4117 u43 43),Z182,Z182⟩,Z1056,Z2057,Z3333⟩,⟨Z456,Z1224,Z2358,Z3663⟩,⟨Z679,Z1516,(R (R Z2589 u116 116) u122 122),Z3927⟩,⟨(R u65 Z843 65),Z1813,(R u127 Z2834 127),Z4010⟩⟩,⟨⟨⟨Z293,(R Z4141 u43 43),Z293,Z293⟩,Z1102,Z2154,Z3424⟩,⟨Z486,(R (R (R Z1337 u89 89) u94 94) u122 122),Z2377,Z3762⟩,⟨(R u7 Z722 7),(R u91 Z1590 91),(R u60 (R u52 Z2662 52) 60),(R Z3952 u43 43)⟩,⟨Z894,(R Z1870 u116 116),(R Z2907 u116 116),Z4030⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4055,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z902,(R u37 (R Z1888 u5 5) 37),(R u121 Z2942 121)⟩,⟨⟨(R u7 Z311 7),(R Z4148 u51 51),(R u7 Z311 7),(R u7 Z311 7)⟩,Z1109,(R Z2169 u122 122),Z3433⟩,⟨Z494,(R u91 Z1373 91),(R (R Z2408 u43 43) u63 63),Z3813⟩,⟨(R u71 Z739 71),(R u127 (R u91 Z1597 91) 127),(R u52 (R Z2670 u51 51) 52),Z3958⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4075,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u91 Z948 91),(R u101 Z1932 101),(R u127 Z3247 127)⟩,⟨(R u7 Z344 7),(R u71 Z1165 71),Z2260,Z3534⟩,⟨(R (R Z571 u28 28) u44 44),Z1434,Z2464,Z3878⟩,⟨Z776,(R Z1656 u94 94),Z2770,Z3978⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4103,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1019 u116 116),(R u101 (R u71 Z2000 71) 101),Z3317⟩,⟨(R u65 Z431 65),Z1209,Z2329,Z3614⟩,⟨Z629,Z1504,(R u121 Z2532 121),Z3912⟩,⟨Z802,Z1753,Z2796,Z3997⟩⟩,⟨⟨⟨Z187,(R Z4123 u51 51),Z187,Z187⟩,(R Z1072 u69 69),(R u121 Z2102 121),Z3372⟩,⟨Z470,Z1229,Z2366,Z3690⟩,⟨Z691,Z1553,Z2632,Z3932⟩,⟨Z864,(R u52 Z1834 52),(R u127 Z2843 127),Z4018⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4059,(R u65 Z23 65),(R u65 Z23 65)⟩,Z906,(R u101 Z1892 101),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u7 Z316 7),Z4154,(R u7 Z316 7),(R u7 Z316 7)⟩,(R Z1123 u94 94),Z2214,Z3443⟩,⟨(R u91 Z525 91),(R (R u91 (R Z1389 u89 89) 91) u123 123),(R u127 Z2418 127),Z3823⟩,⟨(R u71 Z746 71),(R Z1627 u28 28),(R u101 Z2732 101),Z3964⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4086,(R u65 Z68 65),(R u65 Z68 65)⟩,Z966,(R u101 Z1937 101),(R u127 (R (R Z3260 u123 123) u125 125) 127)⟩,⟨(R u71 Z366 71),(R u71 Z1172 71),(R Z2274 u124 124),Z3563⟩,⟨Z591,Z1455,Z2480,Z3897⟩,⟨Z787,(R u101 (R u65 Z1698 65) 101),Z2780,Z3984⟩⟩,⟨⟨⟨Z159,Z4108,Z159,Z159⟩,Z1023,Z2050,Z3322⟩,⟨Z443,Z1215,Z2340,Z3619⟩,⟨(R Z646 u69 69),Z1509,(R u52 Z2554 52),Z3920⟩,⟨Z807,Z1757,Z2801,Z4003⟩⟩,⟨⟨⟨Z247,(R Z4132 u43 43),Z247,Z247⟩,Z1079,Z2117,Z3384⟩,⟨Z478,Z1288,Z2370,Z3715⟩,⟨(R Z702 u94 94),(R u91 Z1580 91),(R (R Z2642 u116 116) u123 123),Z3942⟩,⟨Z875,Z1848,Z2855,Z4023⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4066,(R u65 Z32 65),(R u65 Z32 65)⟩,Z910,(R u101 Z1901 101),Z3198⟩,⟨⟨(R u71 Z321 71),Z4163,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1128 u94 94),(R Z2221 u123 123),Z3458⟩,⟨(R u91 Z538 91),(R (R u91 (R Z1393 u89 89) 91) u123 123),Z2430,Z3854⟩,⟨Z758,(R (R Z1631 u28 28) u64 64),(R u101 Z2745 101),Z3969⟩⟩,⟨⟨⟨Z87,Z4090,Z87,Z87⟩,(R u52 Z986 52),(R u101 Z1941 101),(R u127 Z3292 127)⟩,⟨(R u71 Z370 71),Z1187,(R (R Z2299 u41 41) u61 61),Z3569⟩,⟨Z596,Z1487,Z2485,Z3901⟩,⟨Z794,Z1726,Z2786,Z3988⟩⟩,⟨⟨⟨Z179,Z4114,Z179,Z179⟩,(R Z1046 u5 5),Z2054,Z3327⟩,⟨Z453,Z1221,Z2346,Z3635⟩,⟨Z673,Z1513,Z2577,(R Z3924 u43 43)⟩,⟨(R u1 Z817 1),Z1761,Z2805,Z4007⟩⟩,⟨⟨⟨Z287,Z4136,Z287,Z287⟩,Z1098,(R (R Z2142 u41 41) u58 58),Z3390⟩,⟨Z483,(R (R Z1313 u25 25) u58 58),Z2374,Z3756⟩,⟨(R u7 Z710 7),(R u127 (R u91 Z1586 91) 127),(R u60 (R u52 Z2658 52) 60),Z3948⟩,⟨Z882,(R Z1867 u116 116),(R Z2883 u64 64),Z4027⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4071 u43 43),(R u1 Z38 1),(R u1 Z38 1)⟩,Z915,(R u37 Z1911 37),(R (R (R Z3209 u94 94) u122 122) u125 125)⟩,⟨(R u71 (R Z333 u69 69) 71),(R u7 Z1143 7),Z2253,Z3505⟩,⟨Z551,(R u91 Z1425 91),(R (R Z2460 u44 44) u64 64),Z3873⟩,⟨Z770,Z1652,Z2758,Z3973⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4094 u51 51),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1004,(R u37 (R u7 Z1974 7) 37),(R u127 Z3299 127)⟩,⟨(R u65 Z415 65),Z1199,(R u101 Z2313 101),Z3610⟩,⟨Z609,(R (R (R Z1498 u89 89) u94 94) u125 125),(R u121 Z2519 121),Z3908⟩,⟨Z798,Z1749,Z2792,Z3992⟩⟩,⟨⟨⟨Z183,Z4118,Z183,Z183⟩,Z1058,Z2059,Z3337⟩,⟨Z459,Z1225,Z2359,Z3665⟩,⟨Z682,Z1517,(R Z2590 u116 116),Z3928⟩,⟨(R u65 Z847 65),Z1814,Z2836,Z4011⟩⟩,⟨⟨⟨(R Z296 u69 69),(R (R Z4142 u43 43) u51 51),(R Z296 u69 69),(R Z296 u69 69)⟩,Z1103,(R Z2164 u122 122),Z3425⟩,⟨Z487,(R (R Z1338 u89 89) u122 122),Z2378,Z3763⟩,⟨(R u7 Z723 7),(R u91 Z1591 91),(R u52 Z2663 52),Z3953⟩,⟨Z895,(R u37 Z1873 37),(R Z2908 u116 116),Z4032⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4056,(R u65 Z19 65),(R u65 Z19 65)⟩,Z903,(R u101 Z1889 101),(R (R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u7 Z312 7),Z4149,(R u7 Z312 7),(R u7 Z312 7)⟩,Z1112,Z2198,Z3434⟩,⟨(R (R Z519 u27 27) u43 43),(R u91 Z1375 91),(R u127 Z2411 127),Z3816⟩,⟨(R u71 Z740 71),(R u127 (R u91 Z1598 91) 127),(R u37 Z2710 37),Z3960⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4077,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u91 Z952 91),(R u101 Z1933 101),(R u127 Z3257 127)⟩,⟨(R u71 Z362 71),(R u71 Z1167 71),Z2262,Z3545⟩,⟨(R (R Z572 u28 28) u44 44),Z1437,Z2465,Z3879⟩,⟨Z777,Z1657,Z2771,Z3980⟩⟩,⟨⟨⟨Z141,Z4105,Z141,Z141⟩,(R Z1020 u116 116),Z2011,Z3318⟩,⟨(R Z436 u89 89),Z1210,Z2330,Z3615⟩,⟨Z631,Z1505,Z2537,Z3914⟩,⟨Z803,Z1754,Z2797,Z3999⟩⟩,⟨⟨⟨Z188,Z4124,Z188,Z188⟩,(R Z1073 u69 69),(R u121 Z2106 121),Z3373⟩,⟨Z472,Z1230,Z2367,Z3708⟩,⟨Z693,Z1555,Z2633,Z3936⟩,⟨Z865,(R u52 Z1837 52),Z2845,Z4019⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4060 u51 51),(R u65 Z25 65),(R u65 Z25 65)⟩,Z907,(R u101 Z1895 101),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4156,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z1124 u94 94),(R Z2217 u123 123),Z3452⟩,⟨(R u91 Z529 91),(R (R u91 (R Z1390 u89 89) 91) u123 123),(R u127 Z2420 127),Z3824⟩,⟨(R u71 Z748 71),(R (R Z1628 u28 28) u64 64),(R u101 Z2736 101),Z3965⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4087 u43 43),(R u65 Z69 65),(R u65 Z69 65)⟩,Z970,(R u101 Z1938 101),(R u127 (R Z3261 u125 125) 127)⟩,⟨(R u71 Z367 71),(R u71 Z1174 71),(R Z2275 u124 124),Z3564⟩,⟨Z593,(R (R Z1469 u25 25) u61 61),Z2482,Z3898⟩,⟨Z788,(R u101 (R u65 Z1703 65) 101),Z2781,Z3985⟩⟩,⟨⟨⟨Z161,(R Z4109 u51 51),Z161,Z161⟩,Z1028,Z2051,Z3323⟩,⟨Z444,Z1217,Z2341,Z3620⟩,⟨(R Z647 u69 69),Z1510,(R u52 Z2557 52),Z3921⟩,⟨Z809,Z1758,Z2802,Z4004⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4133,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1083,(R (R (R Z2138 u41 41) u44 44) u58 58),Z3385⟩,⟨Z480,(R (R (R Z1310 u25 25) u28 28) u58 58),Z2371,Z3739⟩,⟨(R Z703 u94 94),(R u127 Z1583 127),(R (R Z2644 u116 116) u123 123),Z3944⟩,⟨Z877,Z1849,Z2859,Z4024⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4067,(R u65 Z33 65),(R u65 Z33 65)⟩,Z911,(R u101 (R Z1904 u69 69) 101),(R (R Z3205 u122 122) u125 125)⟩,⟨(R u71 Z327 71),Z1129,(R Z2222 u123 123),Z3477⟩,⟨Z541,(R u91 Z1421 91),Z2435,Z3861⟩,⟨Z764,(R (R Z1632 u28 28) u64 64),(R Z2748 u125 125),Z3970⟩⟩,⟨⟨⟨Z88,Z4091,Z88,Z88⟩,(R u52 Z989 52),Z1957,(R u127 Z3293 127)⟩,⟨Z386,Z1193,(R u101 Z2304 101),Z3570⟩,⟨Z597,(R (R Z1494 u89 89) u94 94),Z2486,Z3902⟩,⟨Z795,Z1727,Z2788,Z3989⟩⟩,⟨⟨⟨Z180,Z4115,Z180,Z180⟩,Z1051,Z2055,Z3328⟩,⟨Z454,Z1222,Z2348,Z3641⟩,⟨Z675,Z1514,Z2586,Z3925⟩,⟨(R (R Z833 u25 25) u49 49),Z1762,(R (R Z2831 u51 51) u63 63),Z4008⟩⟩,⟨⟨⟨Z288,Z4138,Z288,Z288⟩,Z1100,Z2144,Z3403⟩,⟨Z484,(R (R Z1314 u28 28) u58 58),Z2375,Z3759⟩,⟨(R u7 Z716 7),(R u127 Z1588 127),(R u52 Z2660 52),Z3950⟩,⟨Z891,(R Z1868 u116 116),Z2893,Z4028⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4072,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R Z942 u27 27) u51 51),(R u37 Z1912 37),(R (R Z3210 u94 94) u122 122)⟩,⟨Z334,(R u71 Z1158 71),Z2254,Z3506⟩,⟨(R Z567 u28 28),(R u91 Z1426 91),(R (R Z2461 u44 44) u64 64),Z3874⟩,⟨Z771,(R Z1653 u94 94),Z2762,Z3974⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4095,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1008,(R u101 (R u71 Z1988 71) 101),(R u127 Z3300 127)⟩,⟨(R u65 Z418 65),Z1200,(R u101 Z2317 101),Z3611⟩,⟨(R Z621 u5 5),Z1501,(R u121 Z2523 121),Z3909⟩,⟨Z799,Z1750,Z2793,Z3993⟩⟩,⟨⟨⟨Z184,Z4120,Z184,Z184⟩,Z1060,(R u121 Z2093 121),Z3339⟩,⟨Z460,Z1226,Z2361,Z3668⟩,⟨Z683,Z1518,(R (R Z2591 u116 116) u122 122),(R Z3929 u51 51)⟩,⟨(R u65 Z849 65),Z1817,(R u127 Z2837 127),(R Z4012 u51 51)⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z4143 u43 43),(R u7 Z304 7),(R u7 Z304 7)⟩,Z1105,(R Z2166 u122 122),Z3427⟩,⟨Z490,(R (R (R Z1339 u89 89) u94 94) u122 122),Z2380,Z3780⟩,⟨(R u7 Z725 7),(R u127 (R u91 Z1592 91) 127),(R u60 (R u52 Z2664 52) 60),Z3954⟩,⟨Z897,(R u37 Z1875 37),Z2909,Z4050⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
