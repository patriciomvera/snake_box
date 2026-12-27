import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s2480437 : Store4 := (node (node (node (node (node (lf 286725) (lf 15771984035) (lf 414379549934633028) (lf 8255283293)) (node (lf 3288473609) (lf 34638307680295) (lf 121510330736797) (lf 3326247)) (node (lf 155037179559963) (lf 35738356162593) (lf 1044961022799544484) (lf 126454038577176)) (node (lf 1335331) (lf 7969930299079227113608) (lf 17114718383) (lf 139651399532616))) (node (node (lf 4630585349) (lf 7449600047) (lf 53332287348821) (lf 140204578824415)) (node (lf 5570207763) (lf 9076626847213796245654) (lf 123710025195679) (lf 3260747)) (node (lf 120957017759884) (lf 1153027619828400288) (lf 8781695141208057757862) (lf 105565196386356)) (node (lf 6778298373) (lf 1925315) (lf 1153052362329948336) (lf 126458065109076))) (node (node (lf 40133852209157) (lf 1450159) (lf 5973286937) (lf 3227907)) (node (lf 10182981059645083369476) (lf 137451705614490) (lf 123709890896033) (lf 3309935)) (node (lf 14966841503) (lf 117111747322053) (lf 1908965) (lf 116560447045686)) (node (lf 12282290339) (lf 14832738445) (lf 2056419) (lf 12282290339))) (node (node (lf 112160656171140) (lf 1499315) (lf 14967070931) (lf 3293455)) (node (lf 18143619768329) (lf 12953575599) (lf 15504023779) (lf 15033491552)) (node (lf 106113677910169) (lf 44535120453701) (lf 893035) (lf 13423370312)) (node (lf 15637733513) (lf 15101206733) (lf 7986798647) (lf 15637733513)))) (node (node (node (lf 1204357) (lf 26391097933836) (lf 990910679573217476) (lf 8188166236)) (node (lf 5436219409) (lf 531458844581576742) (lf 1826911) (lf 3244351)) (node (lf 120407060603027) (lf 4362469408) (lf 61029942616135) (lf 12886179904)) (node (lf 3615787041520735256611) (lf 8560262142083443753096) (lf 17248936173) (lf 1695830))) (node (node (lf 4630814725) (lf 16040468655) (lf 6510288983) (lf 9445881521099733975230)) (node (lf 10403111059) (lf 12416639157) (lf 1843297) (lf 3342673)) (node (lf 6375612447) (lf 1859779) (lf 1908841) (lf 13893009460)) (node (lf 125906229436579) (lf 5436448837) (lf 974899) (lf 15435874390))) (node (node (lf 10268778629) (lf 1450129) (lf 123709622395033) (lf 3326211)) (node (lf 47832447000599) (lf 1564735) (lf 8302034753247350751392) (lf 3219847)) (node (lf 53328528793625) (lf 125907571875973) (lf 7449976939) (lf 126456051843126)) (node (lf 15503646887) (lf 778319) (lf 1859763) (lf 15503646887))) (node (node (lf 1216014783430770704) (lf 1466515) (lf 6510321755) (lf 3227925)) (node (lf 396334361072549896) (lf 106115691372703) (lf 15504007331) (lf 10470227992)) (node (lf 106113677893785) (lf 3837319128084159971396) (lf 15906726117) (lf 1597526)) (node (lf 15637880997) (lf 15101206673) (lf 16577781943) (lf 15637880997)))) (node (node (node (lf 1335431) (lf 59376849420300) (lf 120960776315076) (lf 69827243532351)) (node (lf 14026940553) (lf 105015642841239) (lf 53332690001951) (lf 3227973)) (node (lf 14698143899) (lf 141300197744801) (lf 61029808136231) (lf 1695900)) (node (lf 15235113123) (lf 876623) (lf 17248936145) (lf 15302516836))) (node (node (lf 13221601413) (lf 12819226791) (lf 5973401625) (lf 17249067233)) (node (lf 46730922074131) (lf 12416639129) (lf 436900847076180000) (lf 3211615)) (node (lf 10805829787) (lf 46734143692805) (lf 7047258185) (lf 125356405981236)) (node (lf 125906229436549) (lf 7315497029) (lf 811091) (lf 139653010145376))) (node (node (lf 13490069641) (lf 3557187619) (lf 123159866572952) (lf 3227913)) (node (lf 87421443301523) (lf 69823350956079) (lf 9445746396616225063072) (lf 12214919222)) (node (lf 53330676293657) (lf 8412634141899923931268) (lf 8255299691) (lf 12885549120)) (node (lf 11879637157) (lf 1827023) (lf 1040503) (lf 11879637157))) (node (node (lf 1302663) (lf 29140413874196) (lf 6241820749) (lf 3227927)) (node (lf 119307280507017) (lf 12819292335) (lf 486445941139456068) (lf 13087473688)) (node (lf 123708011454621) (lf 3837319128084159954952) (lf 69826438324327) (lf 17047249022)) (node (lf 1044936279761125512) (lf 5704933395) (lf 1007707) (lf 1044936279761125512)))) (node (node (node (lf 873787397950718084) (lf 7449485359) (lf 4353854988144777773078) (lf 572024230804963390)) (node (lf 7674638256168252833928) (lf 135801968320663) (lf 105784551419033653416149022) (lf 3342663)) (node (lf 87971467575436) (lf 1153027620231119024) (lf 4353927054535982366758) (lf 15302099044)) (node (lf 6778298403) (lf 1794253) (lf 15638077617) (lf 17047347326))) (node (node (lf 1237127) (lf 1450033) (lf 48933972287513) (lf 141304291655872)) (node (lf 46732801155093) (lf 12953526425) (lf 123710025212113) (lf 3309923)) (node (lf 10671579287) (lf 11953868503918762827780) (lf 15638257865) (lf 13087719478)) (node (lf 1324087980348203042) (lf 14832738501) (lf 2056439) (lf 1324087980348203042))) (node (node (lf 86321394720901) (lf 12282405043) (lf 8255152219) (lf 3162383)) (node (lf 711652314142883974) (lf 11732417495893667069982) (lf 6778806307) (lf 1105999)) (node (lf 10625756967207516225552) (lf 1468229558850879559) (lf 15772442795) (lf 123158187999296)) (node (lf 12416589991) (lf 53331750395921) (lf 8523800679) (lf 12416589991))) (node (node (lf 927837191354318982) (lf 101167217918116) (lf 121510733455517) (lf 3178785)) (node (lf 972878685320454294) (lf 17114325151) (lf 130307497681093) (lf 116558433779736)) (node (lf 123708011454609) (lf 128107668906183) (lf 16040943847) (lf 13422477384)) (node (lf 1342130966160039970) (lf 14295916691) (lf 17114816731) (lf 1342130966160039970))))) (node (node (node (node (lf 286739) (lf 128654538793122) (lf 414379549934632980) (lf 8188166236)) (node (lf 5435957257) (lf 34638307680279) (lf 1008927827197329612) (lf 3309867)) (node (lf 87421711769747) (lf 4362584112) (lf 1062975421309026468) (lf 139648178307096)) (node (lf 2617548835) (lf 8560226109437932765320) (lf 140203773485287) (lf 14227767375))) (node (node (lf 2483134469) (lf 11879702699) (lf 48934106603593) (lf 140203773386943)) (node (lf 3422740499) (lf 9076653869361651826838) (lf 140202833862815) (lf 3293515)) (node (lf 1302559) (lf 1614019) (lf 9076843046387410583718) (lf 13087703092)) (node (lf 55528894275589) (lf 1925339) (lf 1153052362061512880) (lf 139652204838996))) (node (node (lf 40133852274697) (lf 12953460911) (lf 123709622493385) (lf 3252619)) (node (lf 1237015) (lf 137451705548954) (lf 141302345474209) (lf 3342703)) (node (lf 8191210140627843104918) (lf 125907840344261) (lf 15638241481) (lf 12214517814)) (node (lf 15503515811) (lf 1695823) (lf 2056403) (lf 15503515811))) (node (node (lf 647185) (lf 12282388643) (lf 14967070875) (lf 3326223)) (node (lf 18143619751945) (lf 12953575583) (lf 15772459235) (lf 15301927012)) (node (lf 123705863954585) (lf 40136939708425) (lf 7315693645) (lf 1597519)) (node (lf 12416589989) (lf 15101206729) (lf 7986667575) (lf 12416589989)))) (node (node (node (lf 1335429) (lf 59376849469476) (lf 120960776315090) (lf 884828)) (node (lf 10805715085) (lf 531458844581576726) (lf 53332690034775) (lf 3277119)) (node (lf 14698127515) (lf 106115691389105) (lf 57731273252903) (lf 1597596)) (node (lf 11208532131) (lf 647245) (lf 16040960209) (lf 15033172047))) (node (node (lf 11074084997) (lf 11745452199) (lf 53332287348761) (lf 9445881521099197104318)) (node (lf 14161207443) (lf 101717107974297) (lf 53332690051153) (lf 3244381)) (node (lf 4228112407) (lf 1613893) (lf 7047274597) (lf 116560312827956)) (node (lf 12148056197) (lf 6241787981) (lf 1007715) (lf 17046683734))) (node (node (lf 110511187370117) (lf 12953460881) (lf 123159866671304) (lf 3350935)) (node (lf 47832447049751) (lf 35738356211759) (lf 9445746397716005191840) (lf 10201653272)) (node (lf 53330676293663) (lf 125908377247941) (lf 7315742819) (lf 139650191573046)) (node (lf 127005875298467) (lf 909391) (lf 1728691) (lf 127005875298467))) (node (node (lf 1187975) (lf 1482805) (lf 6241869909) (lf 3277077)) (node (lf 396334361072533512) (lf 140200686117047) (lf 15772442787) (lf 98966247473176)) (node (lf 123705863938201) (lf 3246987285079943315464) (lf 15906676941) (lf 15033983072)) (node (lf 828759099600830600) (lf 1728595) (lf 2056315) (lf 828759099600830600)))) (node (node (node (lf 1335443) (lf 1433647) (lf 52232641470535) (lf 69826438225983)) (node (lf 11879587985) (lf 100617327796375) (lf 69825498701855) (lf 3342661)) (node (lf 14698111123) (lf 141300197695649) (lf 4353927054535982596166) (lf 14228357204)) (node (lf 8338730055520019054755) (lf 876635) (lf 16040730801) (lf 15435874383))) (node (node (lf 13221798021) (lf 16040452263) (lf 6510288981) (lf 17249067201)) (node (lf 46732801122323) (lf 12953526453) (lf 436900846807679008) (lf 3277151)) (node (lf 10805829783) (lf 55530236715013) (lf 15638257893) (lf 126455917625396)) (node (lf 1368103) (lf 7315628109) (lf 811059) (lf 126459138850916))) (node (node (lf 13490135177) (lf 3557187603) (lf 1794139) (lf 3326217)) (node (lf 100615582834835) (lf 69823350956063) (lf 1859683) (lf 12886007872)) (node (lf 53330676293649) (lf 8412670172895966150788) (lf 16040960235) (lf 13893107776)) (node (lf 12416508069) (lf 1958095) (lf 974951) (lf 12416508069))) (node (node (lf 1433735) (lf 3557064724) (lf 12839366271999406669900) (lf 3277079)) (node (lf 119307817394313) (lf 12819292319) (lf 486445941139456036) (lf 109961363914776)) (node (lf 106113677861009) (lf 114912455614661) (lf 69826438291503) (lf 13422420040)) (node (lf 1044936280432230536) (lf 6107619411) (lf 8523833451) (lf 1044936280432230536)))) (node (node (node (lf 1089541) (lf 4228243499) (lf 4353827965996922093590) (lf 572024230268092478)) (node (lf 1204243) (lf 7010591510958326464662) (lf 105785658228184424664121374) (lf 3162443)) (node (lf 990879889489084556) (lf 1153027620231119008) (lf 4353927053985891008550) (lf 15436316774)) (node (lf 55528894275619) (lf 1925325) (lf 1153052362330144976) (lf 14227783764))) (node (node (lf 1368199) (lf 4362477615) (lf 5973385241) (lf 3162371)) (node (lf 46732801122309) (lf 864792845495992472) (lf 141302345490653) (lf 3211631)) (node (lf 12819095707) (lf 11953940561512800755716) (lf 1908967) (lf 109963377180726)) (node (lf 1324114368627269666) (lf 15906480325) (lf 2023651) (lf 1324114368627269666))) (node (node (lf 112710479126669) (lf 1482931) (lf 6376087635) (lf 3211535)) (node (lf 819742003734659206) (lf 11732696719620923834398) (lf 7181492323) (lf 1695879)) (node (lf 88521357631641) (lf 927851487757353094) (lf 9224444023324234498218) (lf 125357211287616)) (node (lf 11879637129) (lf 53331750363153) (lf 8523800663) (lf 11879637129))) (node (node (lf 1187857) (lf 12148162724) (lf 123709890928845) (lf 3211559)) (node (lf 972878684850667656) (lf 140200551833775) (lf 130307497435301) (lf 10201251864)) (node (lf 8264866511433774596240) (lf 119311039013061) (lf 17114718443) (lf 123158724870216)) (node (lf 11745452195) (lf 14698569875) (lf 2089211) (lf 11745452195))))) (node (node (node (node (lf 141839281831940) (lf 7315267627) (lf 396363501956268052) (lf 999532)) (node (lf 3288604689) (lf 34638307581975) (lf 1008927827197329564) (lf 3326251)) (node (lf 10671595675) (lf 4362584096) (lf 1062977070777794724) (lf 12080873524)) (node (lf 3422871587) (lf 8560262138234951729288) (lf 140203773452463) (lf 14228774996))) (node (node (lf 2483200005) (lf 11879702695) (lf 5973401685) (lf 9445881521099734106334)) (node (lf 5570224147) (lf 9076653868811560468630) (lf 1008928926708908190) (lf 3342667)) (node (lf 2214846487) (lf 1630403) (lf 9076870068535266164902) (lf 109963242962996)) (node (lf 12148056227) (lf 1053962173398220994) (lf 1153051262549885104) (lf 15033172054))) (node (node (lf 1188963496839159812) (lf 12953460881) (lf 123709622493337) (lf 3260675)) (node (lf 30238247673875) (lf 137450900242586) (lf 123709622460577) (lf 3252619)) (node (lf 1318945) (lf 125908377215173) (lf 1908937) (lf 123157516910646)) (node (lf 12282355879) (lf 663631) (lf 2056371) (lf 12282355879))) (node (node (lf 647199) (lf 12282388627) (lf 9224371956933029675162) (lf 3178773)) (node (lf 396334361072549908) (lf 17114341567) (lf 15369789603) (lf 15436144742)) (node (lf 123708011454623) (lf 57729796874309) (lf 893029) (lf 1695939)) (node (lf 11879620745) (lf 123709085524113) (lf 17114783975) (lf 11879620745)))) (node (node (node (lf 1597573) (lf 59376849469452) (lf 118761551708356) (lf 2089087)) (node (lf 14026940557) (lf 531454995955236886) (lf 69825498701915) (lf 3350935)) (node (lf 10671579283) (lf 141300197744825) (lf 61029808365639) (lf 13423050824)) (node (lf 11476967587) (lf 745549) (lf 17248936169) (lf 15034081376))) (node (node (lf 13221568645) (lf 12819226795) (lf 5973401673) (lf 9445881518900173848766)) (node (lf 945853788618670227) (lf 12953526455) (lf 53332690051105) (lf 3277149)) (node (lf 6375596055) (lf 55530505183301) (lf 57731273498697) (lf 12080300084)) (node (lf 15369412773) (lf 7315529805) (lf 1007699) (lf 125359358771296))) (node (node (lf 13490004101) (lf 1466419) (lf 123159866671256) (lf 3178761)) (node (lf 10256632915856673923090) (lf 35738356211743) (lf 9445746397716005126304) (lf 1278087)) (node (lf 35736342700049) (lf 125908377182341) (lf 7315742763) (lf 13087801408)) (node (lf 127005875364007) (lf 1712335) (lf 1126035161941164210) (lf 127005875364007))) (node (node (lf 1302673) (lf 3557179428) (lf 6510321749) (lf 3326229)) (node (lf 88520954929289) (lf 140200686117039) (lf 1876069) (lf 100065759117336)) (node (lf 106113677893777) (lf 3837319124235667931144) (lf 130307833233612) (lf 15302418532)) (node (lf 1044936280432230564) (lf 5839167571) (lf 1040507) (lf 1044936280432230564)))) (node (node (node (lf 1597587) (lf 3288719399) (lf 47834326425623) (lf 572024230805094494)) (node (lf 14027071633) (lf 105015642742935) (lf 69825364451415) (lf 3227975)) (node (lf 981871590655615122) (lf 141300197630113) (lf 4353927054535982596134) (lf 1278038)) (node (lf 1351717) (lf 1486246157188972620) (lf 17248919785) (lf 15436734566))) (node (node (lf 882795696314450053) (lf 16040583343) (lf 53332287332377) (lf 141304358772929)) (node (lf 29138736029701) (lf 106115288703129) (lf 436899747296051232) (lf 3318163)) (node (lf 12819112095) (lf 55531042086981) (lf 128108608659657) (lf 139650057355316)) (node (lf 56628540137507) (lf 14832771277) (lf 679987) (lf 139653278580836))) (node (node (lf 7379382255801213173892) (lf 3691405347) (lf 6376104027) (lf 3178765)) (node (lf 100615985504407) (lf 69823216672815) (lf 6913040483) (lf 1597575)) (node (lf 10625612834976808763408) (lf 1630279) (lf 15906726059) (lf 116561118134336)) (node (lf 11208532105) (lf 1712209) (lf 974935) (lf 11208532105))) (node (node (lf 1433759) (lf 101167217918116) (lf 123709890978005) (lf 3326231)) (node (lf 828750302635278472) (lf 17114325175) (lf 468429893160960036) (lf 10201194520)) (node (lf 123705863905425) (lf 119310502125765) (lf 13503516619794991923246) (lf 13893173320)) (node (lf 1044936280432214152) (lf 5839151123) (lf 8523833435) (lf 1044936280432214152)))) (node (node (node (lf 1409359877) (lf 4228243495) (lf 4353854988144777674774) (lf 572022031244836926)) (node (lf 1543675923) (lf 9076653869361651925158) (lf 105785658223678075989245982) (lf 3195211)) (node (lf 120957017759898) (lf 1153027620231053472) (lf 9076870068535266394310) (lf 17046929534)) (node (lf 3557072901) (lf 1925327) (lf 1153052362330144944) (lf 123159530176596))) (node (node (lf 1630343) (lf 4362477585) (lf 6510288969) (lf 3187075)) (node (lf 10182836929063844724740) (lf 104465551409306) (lf 123710025212065) (lf 3244399)) (node (lf 14966579355) (lf 11953940565910847266820) (lf 15638257865) (lf 12214460470)) (node (lf 1324114369164197927) (lf 13758931085) (lf 2023635) (lf 1324114369164197927))) (node (node (lf 112710479093893) (lf 12148170915) (lf 8255168603) (lf 3244303)) (node (lf 1253401) (lf 11732696719070564040734) (lf 6913024035) (lf 14228185172)) (node (lf 106113677910173) (lf 1035941177349128326) (lf 1941613) (lf 126456722931776)) (node (lf 12416508041) (lf 12396576851988690042896) (lf 8523800631) (lf 12416508041))) (node (node (lf 2214731789) (lf 12349513892) (lf 123709890928797) (lf 3227943)) (node (lf 7969822190145161576584) (lf 140200551833759) (lf 1062977070778040516) (lf 123155503644696)) (node (lf 8265006124671624773776) (lf 128107668906181) (lf 17114718439) (lf 125357748158536)) (node (lf 129204361715875) (lf 981901281160872082) (lf 2056427) (lf 129204361715875))))) (node (node (node (node (lf 1106053) (lf 7315267621) (lf 119311307530437) (lf 999516)) (node (lf 5436088337) (lf 279253416822489110) (lf 1008927826794610844) (lf 3211583)) (node (lf 10537361555) (lf 35738289045536) (lf 1892455) (lf 12215091254)) (node (lf 6644097059) (lf 8560262142083443769480) (lf 9372022478413690945710) (lf 704591))) (node (node (lf 4630683653) (lf 12819243183) (lf 48934106603545) (lf 9445881521099734106302)) (node (lf 3025491222364862709779) (lf 106115288719541) (lf 1144036915530023070) (lf 3178833)) (node (lf 4228128799) (lf 1728707) (lf 9076870067985174806694) (lf 12080242740)) (node (lf 15369281699) (lf 1679437) (lf 1007735) (lf 15301640278))) (node (node (lf 1188989885118226436) (lf 1581233) (lf 119311307448473) (lf 3285391)) (node (lf 47830836387863) (lf 1126004372394033306) (lf 9445746397716005191888) (lf 3187075)) (node (lf 35736342749209) (lf 117111478853765) (lf 1925227) (lf 125356540198966)) (node (lf 15503581351) (lf 647239) (lf 1859795) (lf 15503581351))) (node (node (lf 647215) (lf 1466531) (lf 1810525) (lf 3195157)) (node (lf 396330512580509704) (lf 106115691372719) (lf 15772475619) (lf 17046757502)) (node (lf 88521223381137) (lf 57729259970569) (lf 893005) (lf 14228676692)) (node (lf 15637815461) (lf 14027399313) (lf 17114783927) (lf 15637815461)))) (node (node (node (lf 1204359) (lf 59376446767116) (lf 120960574963908) (lf 69827243663423)) (node (lf 11879456905) (lf 531458844581478422) (lf 69825498701911) (lf 3178821)) (node (lf 120407194820755) (lf 141300197744817) (lf 56631493189671) (lf 1278031)) (node (lf 11476983971) (lf 745551) (lf 16040927409) (lf 15301640271))) (node (node (lf 11074117765) (lf 16040452267) (lf 48934106505241) (lf 9408965512754617893054)) (node (lf 29138736029715) (lf 106115288719513) (lf 436900847076180048) (lf 3342685)) (node (lf 6375858207) (lf 55531042054213) (lf 7047274569) (lf 123157382692916)) (node (lf 15369281669) (lf 6241755205) (lf 1007667) (lf 126458870415456))) (node (node (lf 10268844169) (lf 3691421747) (lf 119311240331416) (lf 3211529)) (node (lf 10256777044239291965458) (lf 69823350956087) (lf 9445746397715736690848) (lf 12080701492)) (node (lf 53328528744465) (lf 7822338331541218279556) (lf 7449960547) (lf 109964048269376)) (node (lf 8486322024707295297670) (lf 1695943) (lf 2023543) (lf 8486322024707295297670))) (node (node (lf 1433745) (lf 3557179412) (lf 6510321741) (lf 3211543)) (node (lf 119307817394327) (lf 140200686117023) (lf 59930162274341) (lf 105563317338136)) (node (lf 123705863938193) (lf 3837319128084159971336) (lf 1957999) (lf 15436636262)) (node (lf 1044931881714614408) (lf 6107603027) (lf 1007723) (lf 1044931881714614408)))) (node (node (node (lf 1597603) (lf 4228259887) (lf 4353854988144777773126) (lf 572024230805094462)) (node (lf 14027202705) (lf 135802505322647) (lf 69825364418591) (lf 3293511)) (node (lf 121506840682651) (lf 869299194036617376) (lf 4353900032388126785574) (lf 15033663584)) (node (lf 3557072931) (lf 1695949) (lf 17248886961) (lf 17046683727))) (node (node (lf 1122439) (lf 8781505959783715651750) (lf 5973385289) (lf 17248821441)) (node (lf 46730922074117) (lf 12416622745) (lf 123710025212121) (lf 3342687)) (node (lf 14966595743) (lf 55531042021381) (lf 15638257893) (lf 105565330604086)) (node (lf 56628540203047) (lf 15906513101) (lf 549504032302579762) (lf 139653412798566))) (node (node (lf 1207006482650996740) (lf 3691405331) (lf 6241869907) (lf 3326221)) (node (lf 100615985488019) (lf 69823216672799) (lf 7181475939) (lf 13422878792)) (node (lf 10625756950164884619280) (lf 56630687899719) (lf 16040943787) (lf 12885606464)) (node (lf 15637733541) (lf 53331750395977) (lf 974903) (lf 15637733541))) (node (node (lf 1695903) (lf 12349513906) (lf 123709890977949) (lf 3195163)) (node (lf 972865490711134344) (lf 17114325167) (lf 486445941139210276) (lf 13892780056)) (node (lf 123708011454617) (lf 110514274869385) (lf 13503584176538449985582) (lf 116561655005256)) (node (lf 1400875) (lf 14698586323) (lf 17114816747) (lf 1400875)))) (node (node (node (lf 2483101701) (lf 7449468967) (lf 1777753) (lf 141304358887615)) (node (lf 3422724115) (lf 9076653869361651925142) (lf 140202833862875) (lf 3244363)) (node (lf 120956816408716) (lf 9445602264933327044768) (lf 9076870068535266394278) (lf 100067638165556)) (node (lf 6778429477) (lf 1794243) (lf 1071986469257216176) (lf 125358553464916))) (node (node (lf 1122313) (lf 12953460911) (lf 6510288921) (lf 3195139)) (node (lf 10182981044251920580612) (lf 137451705614506) (lf 123709890961617) (lf 3285391)) (node (lf 12819095703) (lf 11953940565911115702276) (lf 15638241481) (lf 13893025846)) (node (lf 11745419427) (lf 15906611405) (lf 2023603) (lf 11745419427))) (node (node (lf 112159850864772) (lf 12148170899) (lf 14967087323) (lf 3260687)) (node (lf 18143619768341) (lf 12953575607) (lf 13060772241828668530722) (lf 1106006)) (node (lf 123705863954589) (lf 1646665) (lf 7315742821) (lf 139650862661696)) (node (lf 15637880999) (lf 14027432137) (lf 7986798679) (lf 15637880999))) (node (node (lf 2214731785) (lf 1499191) (lf 123709890863261) (lf 3309863)) (node (lf 972878685320454280) (lf 1581121) (lf 1062977070778040484) (lf 125354526933016)) (node (lf 8265006124671624741008) (lf 8560262142083443769540) (lf 16040911023) (lf 126457259802696)) (node (lf 15772016811) (lf 1744981) (lf 2056411) (lf 15772016811))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1e723dcc3450811 0x1bea3ddc79b0852 0x1dea3dec429087e 0x1de23dfc7a5085a) (w 0x1efe3df8429087a 0x1f0620c85b50515 0x1f0e0658491059a 0x178c064842b0835)) (q (w 0xe861d080188f8b 0x7ca3e3c18d0406 0x623e4c53b0392 0x1e23e5c1a50356) (w 0xe923e6c16f02be 0x103a3e7c5f70bf2 0xbe403c47d188ce 0x1f5615c83208fa7))) (q (q (w 0x1926002864b0c91 0x1f5e1f482490b45 0x7cc0fa818b039d 0x1f6e2ae86048fb3) (w 0xe5432086c50d3d 0x93c13747dd800a 0x1432186408fbf 0x18fc364865a8c83)) (q (w 0x1692321c00500d2 0x150412481f50122 0xfee1fd85cc8fc3 0xc123f1c3e90999) (w 0xbd431447e582a2 0x13c0f947e78bce 0x13c3ec47e98492 0xae4177824700f2)))) (q (q (q (w 0x1fae0ca826c8fb3 0x1fb60b2817900f1 0x198a3f7c19f04d9 0x9f2325c0690c96) (w 0x15943024663856e 0x1574233860a8fe3 0x1fd62a0877c8fe7 0x178428a85b30519)) (q (w 0x1964363864c8fef 0xc7a3fcc069008e 0x1f623fdc24702c2 0x6b413c47d985d6) (w 0x9b40ca81f48ffb 0x200612d82748fff 0x1de2401c3f90815 0x99400c48058862))) (q (q (w 0x202624784b0900f 0x202e27085370a3d 0xc0a406c25f04ed 0x11f4205480f859e) (w 0x171c20385009023 0x2056195840c9027 0xe5432d86c90d39 0x4f408a481780d2)) (q (w 0x206629f8730822b 0x1f2a40dc2470b39 0x2b23e5c7610dae 0xf8c268481d87f2) (w 0x1b743c28078903f 0x208e2e384089043 0xe1a412c34509fa 0x1d9c00c482787c6))))) (q (q (q (q (w 0xadc15c87208ecf 0x19de36486769053 0x102a415c5c70819 0x97413a482d87ee) (w 0x20c60d28274905f 0xe1a419c23f00f1 0x7ca41ac3cd079e 0xa6a41bc23f038a)) (q (w 0x4d403c483985ce 0xa6a113c2271077 0xa8a41ec1c104c6 0x20e4173883f8b7e) (w 0xb8c03c4839838a 0x210e12782709083 0x6419183250709 0x135429584f4908b))) (q (q (w 0x21261a28500908f 0xa7c425c5b90581 0x213e0e08018909b 0xb1a428c5ed0fe1) (w 0x7240f848538bf6 0x215e27084fc90ab 0x1e242cc1a703e1 0x71403c485b845a)) (q (w 0x7cc0c581f490bb 0xbb417780788317 0x21862a2818a90bf 0x7e2431c5c70815) (w 0x82610482110a9a 0xa6a108c5650c15 0xa7a2a6c1c505e2 0x4d442d486585ea)))) (q (q (q (w 0x4c409ac2c1058a 0x219e247861890b7 0x2132420c2e11081 0x2136130810505e6) (w 0x201a434c16b01ed 0x74139480784c6 0x21b6123831690d7 0xc823e9c2f70fa5)) (q (w 0x179c14f486f848e 0x21ce0d6827a90e3 0x13fa43ac69d0729 0x41c40e487789ca) (w 0x21ee1a284fc90f3 0x181a43ec23103e5 0x8a40f9487f8b5e 0x5ac3ac42298466))) (q (q (w 0x9042d1488182d2 0x16bc30c48838b02 0x169c30d48858b52 0x16d4202461b8c3a) (w 0x2e421c861d84de 0xdb404183688873 0x22261f68418910f 0x222e2a4854f09e1)) (q (w 0x18ba446c5ed0c09 0xd6a447c2c108c6 0x13ca448c35d0a7a 0x1a6c1ca489389aa) (w 0x92c419463d8c7a 0x20ce2e086268d37 0x72428f48958a3a 0xd1c1c248978afa)))))) (q (q (q (q (q (w 0x138c27e404b8096 0x90403c48998ad2 0x22760a283049137 0x227e31b817709a1) (w 0x1472450c0d500f1 0x189a451c57909ce 0xd6c28e48a585ca 0x1402453c57d0bca)) (q (w 0x1402454c1af069a 0x22ae27083450a6a 0x1992456c34b0811 0x1405f863b0d8e) (w 0x22be0d781f08ccb 0x22c632f86bf0d15 0xc7a459c06905ba 0x22d60b982450572))) (q (q (w 0x22de13082df0581 0x181245cc0b904e5 0xd3a45dc4f30b56 0x13fc28083bb005a) (w 0xd3e45481af03e2 0x182630485ab09e5 0x1a8245ec3490a01 0x1ab4323c3950c8e)) (q (w 0x22fe0e0829c8d43 0x7aa460c5450b49 0x91c2d248c381da 0x231e05c8404918b) (w 0xa72464c53709fd 0x12b407248cb8592 0x233e26a84f0919b 0x1d2a34fc69f0729)))) (q (q (q (w 0xacc13a48d18bae 0x14fc27e48d3835a 0xfb420148d58686 0x23660e4829c91af) (w 0x1a435386c70cb1 0x67c42348db87ba 0x237626a8512908f 0x145a32dc65b00d1)) (q (w 0x178c14548df86ae 0x16d420148e18192 0x233e19788ce91c7 0x100a472c24f04d9) (w 0x11b420148e78b5a 0x136c26e87dc91d3 0x23ae2dc829c89bb 0x23b613c85cb0819))) (q (q (w 0x20ea477c5fd116d 0x8c6150829f0462 0x20ee14f81dd0549 0x182a478c24f0519) (w 0x96c13d48f38aba 0x1a96352839491eb 0x104247bc2b304f9 0xab441c48f988a2)) (q (w 0x17942be851c9073 0x1946362865091f7 0x7ca47ec0c30835 0x1b1434848ff80a6) (w 0x1b1c31d80048d23 0x24062f686188c77 0x240e1f9848b082d 0x7ca482c87f04dd))))) (q (q (q (q (w 0x472483c24900a2 0x155c1014909820e 0x138427185869217 0x1cdc2fd87e6921b) (w 0x238c13747e78ebe 0x119c471c43b0172 0x2446123831e921f 0x181a489c4e111f5)) (q (w 0x16a413749158bda 0x22be02688ae922f 0x121624383990909 0xffc24281691221) (w 0x91419044878572 0xbb417780791233 0x1e3437082b9090e 0xffc24281690c66))) (q (q (w 0x121e48787590dfa 0x147a48dc87f04d9 0x120a48ec1c70b0a 0xfb420d491f8746) (w 0x248e2d684009243 0x67c48d49258c0e 0xc7a494c75b124f 0x5a415c824705ca)) (q (w 0x24ae31983ff090a 0x24a449589270dfd 0xc72493c467121e 0xf342d1492985ca) (w 0x23cc282492b87a6 0x246c49281950656 0x121c21989270a82 0x138c27f448788ce)))) (q (q (q (w 0x249e2a088f38ad2 0x23943f781950eb6 0x11fc23b83a5049e 0x1c2424387530e9a) (w 0x11dc374492d8e6e 0x18ac497c57b074a 0x1bc436587cf10be 0x13041f084b90faa)) (q (w 0x91c31883cd07d2 0x18b42dc862a8983 0x9b40cf86fe8c57 0xefc497462d8a82) (w 0x93c31685a50b46 0x18c437886f70dda 0x262260c4c1048e 0x5dc3ea462d809e))) (q (q (w 0x18c449682470982 0x1e2260c487121e 0x213a496c2fb05fa 0x24b414f829d01a6) (w 0x179c0278049100e 0x35414f48078562 0x18a42c085c500f2 0x213e2f3892d0c56)) (q (w 0xbc07a829503d5 0x15ec1d2847700c2 0xf043e786290c4a 0x12dc42782490c5a) (w 0xac42f380ff097e 0x1d343a986d3100e 0x12f40ba884e896f 0x1b4c3a982b1096e))))))) (q (q (q (q (q (q (w 0x5dc1758910896f 0xc7a25bc2b1096e 0x12fe25e84a30d36 0xa740e287ed0635) (w 0xab425f86290b8a 0x1bbc36586f705d6 0x13042f38631096e 0x18aa243c487121e)) (q (w 0xc941bf44b78946 0x1a6c2d044bf8646 0x130631a84b90946 0xec19283cf114d) (w 0x14cc270851f11f6 0x1e23e7c57d0bca 0x10623f6c2e905ce 0x5dc24248078186))) (q (q (w 0x154c1d2448582d2 0x213e2d185a5077e 0xae402982470ffd 0x159438187b50a7e) (w 0x21fc303860b0bda 0xb7c18d48a788ce 0x1412497c2af1223 0x9b42ae81950a82)) (q (w 0xcac19787b50c16 0x24c621b824f124a 0xa7c14e80d510b9 0x91c16f831690bb) (w 0x1d2c15783ff090a 0x119c38187811262 0x119c48a4485914e 0x24c62b785a2914f)))) (q (q (q (w 0x121623389150909 0x121c24289150ebd 0x1002242c467121e 0xc72243c3ed084a) (w 0x15f42d1490f828a 0xc8c1a949338a72 0x24d6420831c86a7 0xc8225fc4bf109d)) (q (w 0x93c144484f8c6e 0x17542eb8742926f 0x10cc21287a49273 0x24f608281189277) (w 0x24fe219843b0df9 0xaf2468c5d111a1 0x225215ec2c30b8a 0xa1420d42c38afa))) (q (q (w 0x197e35f865e912b 0x22c616d88b100d1 0x25061e883cd099d 0x19e632c86c70cf1) (w 0x1a20aac06902aa 0x242c31346798cf2 0xaf416085bf04ce 0x90c319869b020a)) (q (w 0x205a4a1c5fb05ca 0x1f7a4a2c497092a 0x250c49449478172 0x92c1f485a09253) (w 0xed41df85a09293 0x252e2bd8626876b 0x25362e385c30ab5 0xa6a4a7c05301fd))))) (q (q (q (q (w 0x254613080390076 0x179c152495380f2 0x255601c803b0dce 0x255e212843b0df5) (w 0x15d434e86c90d75 0x17f415f469d872a 0x13342c9862a92b3 0x17b430145938946)) (q (w 0x25762d984f292b7 0x89a4afc0b904dd 0xcbc27b42278126 0x2586236860289ef) (w 0x25824b1c56f0a29 0x18fc00249658aba 0x259e2dd85028c7f 0x25a62f385fb0c5d))) (q (q (w 0x106232fc65f00d1 0x181a4b5c3ed0192 0x18cc18f496d91ce 0xf9403c496f85d6) (w 0x8be117890a92e3 0xd6a2c3c3d30b0d 0xc941ae435b864a 0x12961e884a486bb)) (q (w 0xd42253c3d1094d 0xc9c1fe43518646 0x1eee49d87ba87fb 0x36a0e7c03b039d) (w 0xe406c40db8072 0x15601b805481b3 0x2432485c2f512d1 0xf2424d490d87a6)))) (q (q (q (w 0x12661e484988937 0x15d224ec3c90939 0xf141ee45758796 0x15de1e5857687bb) (w 0x153241bc2ad106d 0xc94448454d84c2 0x224e29588929123 0x2472025c4470095)) (q (w 0x1514483491d8bca 0x1fee15c87fa920f 0x216a49dc42712d5 0x17fc447407780ee) (w 0x223e21288d690b7 0x1f0a34ec3cb0d39 0x341a747c38bc6 0x12fe49584be869f))) (q (q (w 0x130242ec2b110b9 0x191400244c187a2 0x191632e8068800b 0x1a232cc65900d1) (w 0x1a8c1ca40698cc2 0x137e35c84de872b 0x199a32cc6c70cb1 0x1b2431f465d8d92)) (q (w 0x198636488748c7f 0x19a2333c6c50d29 0x1b1433846698d8a 0x19f6362867c8ce3) (w 0x1a5a002c6bf0009 0x1ad403446958d6a 0xe5635a839480d3 0x195a329c68d0ca5)))))) (q (q (q (q (q (w 0x1a3433646578d1a 0x19d634686748cdb 0x1a12340c68d0d01 0xca400c46858d1a) (w 0xc8e19180188653 0x62193c3270031 0xe7c00c4325864a 0x1a363b18018873f)) (q (w 0x6234bc7650031 0x1dc400c46a38ec2 0x1ae63b680188d6b 0x6235fc70b0031) (w 0x1da400c46c58ede 0x1b2639180188d8f 0x62385c74d0031 0x1bc400c47238e72))) (q (q (w 0x663b580188de3 0xe9200ac0150749 0x5c1d2400d801a 0xe9636a83a4802f) (w 0x1a5a1acc3c706b1 0xf3c1ad46978db6 0xd761e7835c86b7 0x1a32192c03d0649)) (q (w 0x1b6c1d2468d8db2 0x1b561e78890874b 0x1ad2351c6d70d45 0x1b8c35c46b58dce) (w 0x1afe36686be8d73 0x1b1a362c6e50d89 0x1b743b346c78dbe 0x1b2636786c88d9b)))) (q (q (q (w 0x1c8a36dc6d30e15 0x1b2c37846dd8da2 0x6637080188de3 0x1da385c5e31275) (w 0x18cc494407780e2 0x1ce617687d88e47 0x99c3a6c323081d 0x5436647618b96)) (q (w 0x1d96089839e8ec7 0x148629085bb0a49 0x103a292c24f0515 0x36c07a47678b96) (w 0x1dae2e1840c8ed3 0x210403c81050579 0x34408680ac8edb 0x20723b7c26907f2))) (q (q (w 0x16fc425477184d2 0xbd42fd82be8fb3 0x1d94160484b84c2 0x94c32048758bfe) (w 0xbd4429489184a2 0x138c2e6485384c2 0x10b422086fa9253 0x24ec40286f29277)) (q (w 0x1c0c2208780900b 0x1ec421487aa8883 0x11962ff84649277 0x1ef43d284310df9) (w 0x1bc421886c692d3 0x1dd421e878c92d7 0x1534027807892e7 0x25d6069876f01ea))))) (q (q (q (q (w 0x1ada4bbc68d0c85 0x115424c80850c96 0xc1418186070252 0x3e224cc5ed1202) (w 0xa3406180f703ba 0x18c42d241dd8366 0x170c20546b787d2 0x4e405480da92f3)) (q (w 0xb24244862881b7 0x1d8a4bdc8e10e16 0x5435f4763802e 0x3436d497d802e) (w 0x1b224bfc017002a 0x260600b8015001a 0x205a1f8c3f10805 0xd62246c48d0926))) (q (q (w 0x219a249c6450cce 0xcbc27a48678bb6 0x261605d87dc9307 0x1b724c3c25904e9) (w 0x1cfc00b800d002a 0x262e0a887169313 0x1a9a4c0c7291301 0x19124c6c3dd0c7a)) (q (w 0x25f24c7c2d105a6 0x1d4c4bf497d801a 0x1d8e006876292ff 0x26461a1853509f9) (w 0x18524c9c3d50965 0x5624cac3cb0792 0x4a430c41598cf2 0x123c0674997824e)))) (q (q (q (w 0xf141e484b2819f 0xc9c19485cc9333 0x96415382769337 0x267e09580e4933b) (w 0x196a4d0c8910d3d 0x1c7a4d1c2d705aa 0x54418449a58bae 0x26a61f184cc934f)) (q (w 0x13324d5c5d51111 0x1e143b149ad87c2 0xa9c175829e8ec7 0xa724d7c5e704b2) (w 0x179c12c82a705d6 0x26ce0a383049363 0x1a6a4dac14d0c89 0x1b722c9c31d0b26))) (q (q (w 0xf2425749b784be 0xbac43849b9878a 0x1a86350847290e3 0x26ee3d686310f69) (w 0x10024dec14d0611 0x152444643ef87de 0x13a40e5851e937f 0x270e29c89c18bd2)) (q (w 0x19024e2c46d1229 0x189226cc69f09b2 0x145a4e3c57b0bee 0x15c428949c98b62) (w 0x273610c869c9397 0x16da4e7c4551201 0x11b430349d184ae 0xdce1b9859a93a7)))))))) (q (q (q (q (q (q (q (w 0x23a420c80df0961 0x11b41f685db091e 0x235e21388d691d3 0x10024eac46b0c0d) (w 0x18524ebc4f10b62 0x18624ecc5db091e 0x252a4edc2cf0bba 0x17f431882f50bce)) (q (w 0xd14415850093bb 0x95412b863e93bf 0x98c132832293c3 0x2796100819293c7) (w 0x279e1f983f50fb9 0xa7414f81cd1141 0x185a0e6c2af0fda 0xee44bc48a18b5e))) (q (q (w 0x128c4b8476b8ed6 0x20424b8c4cb09a2 0xa2a4f4c4450b96 0x226a4f5c24f059e) (w 0x63c101489b8492 0x9a408382c093db 0x68e0d1827093df 0x3fa138c22b13d9)) (q (w 0x52c18249ed828a 0xc8a4f9c2cd13e3 0x97428189f5869a 0x27de13d85c904be) (w 0x23da4fcc4470819 0x172c20549fb835a 0x27fe270852293fb 0x23b412f825d13e9)))) (q (q (q (w 0x5b448c48ed84f2 0x27d61ab85129233 0x1062500c3550839 0x32421588e10b6a) (w 0x28162d885129407 0x105a503c5f5102d 0x17cc5034a0987da 0x18c44198526940f)) (q (w 0x9ea419c5e50afa 0x12444594a0b832a 0x15442db4a0d891e 0x28462d58602941f) (w 0x1462509c09d0199 0xcc0f84a158366 0xb4c40b402d805a 0xd142084a1785a2))) (q (q (w 0x286e0d9851a9433 0x9ba4aec95d04d9 0x191431f8891015e 0x2d44484a1d8cb6) (w 0x2886139826d143f 0x106a511c4670815 0x16ac2784a2586ae 0x28a60a98308944f)) (q (w 0x27cc1658153102d 0x1a7a515c3030612 0x18141d98a2d88d2 0x17c43034a2f8c0e) (w 0x1032519c4691463 0x28c45154a358b7a 0xb3c2ee89369463 0x28e61d48816946f))))) (q (q (q (q (w 0x32451dc3571241 0x16d420d4a3d8bc2 0x10d423684b0947f 0x106c2da828c886b) (w 0x1784064842f06ae 0x290651186068bc3 0x1072521c6b10935 0x11bc40b4a4586ae)) (q (w 0x17c42b38816948f 0x2926303860b0bde 0x292e2f785610c09 0x2924234846f0d4a) (w 0x292616582cd0c96 0x105a526c18304d9 0x1fc2594a4f86ae 0x5043134a518106))) (q (q (w 0x294e2be85e50c4a 0x2956234846f1455 0x182c2f785671461 0x28c65258a550c0e) (w 0x244a513ca270c09 0x8419f49138a66 0x1f560b487d494ab 0x147a52bc15d00f1)) (q (w 0x7b252cc57909ce 0x295a52dc2470566 0x66c3204a5782da 0x9b42d984f48337) (w 0x86410a851494bb 0x224097864494bf 0x298610b84b50962 0x3fc07d81331135)))) (q (q (q (w 0x298e15881c903e6 0x299607f813301f5 0xce242ac2b110a9 0x732533c63b0d1e) (w 0x16bc30241cd8bd2 0x67c2b2826d14d3 0x1e406a82a294d7 0xae4122823f0fda)) (q (w 0x135e26b84d88547 0x136620285b109e1 0x15944aec19f12b9 0x17bc2af860494db) (w 0x207e221881e94df 0xa6a417c1a9105d 0x1c444be429b907e 0x69c19285228e23))) (q (q (w 0x7c241fc4e1035e 0xc92047c1ed011e 0x72c150497d84c6 0x17e43144a7184c6) (w 0x1040754a73893e 0x111c2084041816a 0x147c1bc852694eb 0x36609c80d886f3)) (q (w 0x1d5a53bc05103e9 0x97c36d4427884e 0x29ee244880694f3 0xbb453ec5810c4d) (w 0x8b6116820294ff 0xd4a540ca57062d 0x9744184a838776 0x6940d586b4950b)))))) (q (q (q (q (q (w 0x2a261dd85a4950f 0x134545c1af03e9 0xb442b98616951b 0x23bc1014a8f8bb2) (w 0x91403c876d0272 0xa740e281c11502 0x4e613082df053e 0xe0a054c0a901b1)) (q (w 0x106a06cc04d0692 0x171c207476d9392 0x22fa548c8a911df 0xac0f948bf84c6) (w 0xbec14e4a9383da 0xec1504a95838a 0xee41a84a978072 0x321dcc40d0816))) (q (q (w 0x2a44271848108f2 0xc9a548c8a9069a 0x9e254cc1a50356 0x2a6e1fc8a990b96) (w 0xc8418c82ed14ad 0x17ec17a8626953b 0x2a862f68614953f 0x4fe150813f0539)) (q (w 0x123c43385ad082d 0x2a965378a2e9547 0x237e29684d511bd 0x12d2553c3db0965) (w 0x147a554c3db02a6 0x295a555c4e90386 0xc6418d8aad847e 0x714178829c955f)))) (q (q (q (w 0x1540f84ab184c2 0x15441b4ab3811e 0xf41ad405580de 0x15401581ec86b7) (w 0x15641b81c5047e 0x27fa11fc32b06d1 0x24643f649ff8a6e 0x150c4574919955e)) (q (w 0xb7c130829c915f 0x7242f489fe955f 0x2ade2dd84fe956b 0xb12502ca050835) (w 0x241d18875045a 0x44e08982690026 0xb84162818d0405 0x135429684f2845b))) (q (q (w 0x2ae623688e290eb 0x204255dc025017d 0x5435a48118b7a 0x181255ec799002e) (w 0x6ac13c4abf8b5a 0x135429689829583 0x1e640068abc9307 0xd7601e835c957b)) (q (w 0x204236ac03d0da9 0x1b403b4811888a 0x26ae21289aa80ef 0x2642561c56b11a9) (w 0x99c4f2499189c2 0x232627088c893cb 0x29fa54ac5e71529 0x150c5464a7f8c66))))) (q (q (q (q (w 0x3662a180d8951b 0x44a467c52d119d 0x9a43b041138bfe 0x27562f889d48ec3) (w 0x28f2161c5e50585 0xab402a4a3d8846 0x20fe29b883e80ab 0x8c21a7c8af069d)) (q (w 0x1c3c40b4231952e 0x24661568918915f 0x281209cc2ad0271 0xf242464a058bbe) (w 0x25d61588974891b 0x25c2562c5db0c29 0xf244a249419282 0x25c62f18a02928b))) (q (q (w 0x28323e0c5e30f81 0x176c5514a038792 0x164e31b8592941b 0x298a474c42111d1) (w 0x26645304a638a76 0xf3c1e9852094c3 0xec01e8520879f 0x279627589e49547)) (q (w 0x25d2089c00f0225 0x111c4154975801e 0x171c27e4ac7868a 0x2b2e08584649593) (w 0x55a4f5c5dd13d5 0x287c55241578cf2 0x182a33cc27304da 0x48250fc56308de)))) (q (q (q (w 0x2b3e0b68acd80b2 0x18aa4acc55512b1 0x42c1604ad1894a 0x12143a04ad38bfe) (w 0x120423c898895ab 0x262256acad515af 0x2b5256cc47708fe 0x80436e4ad585fe)) (q (w 0xaf256dc9ef057e 0x2b5456ec84103fe 0x1cfc52b811702da 0x229c3a54ad58da2) (w 0x2b54368873f0e46 0x252e2fb894a95ab 0x2b7e2f688670e85 0x2b8616487450e96))) (q (q (w 0x9f408c802f00bd 0x2b82571c30b0276 0x6c44fb4ae188fa 0x1d1c12d85fd15b6) (w 0x2b844ad855d0aca 0x2b5438f84670da2 0x217a4fbc74b15ae 0x2b86190831b0496)) (q (w 0x1b4439f872313ed 0x5b408b8adc93ef 0x1b4439f89f714ae 0x7fc15f49f795ae) (w 0x1b0256bc5fd05c2 0x15943014ae580d2 0x119c47a81b10e8e 0x1852573cad50e3e))))))) (q (q (q (q (q (q (w 0x26da574c6190442 0x23a43a149b784ba 0x26dc13b82b50dda 0x1d0456a871f15ce) (w 0x26de3a285ed13ee 0x18cc54e8aad15c1 0x1b4439f8942953b 0x117c1da8482955b)) (q (w 0xc7452b85810c56 0x1d2c55682e50c66 0x27dc368873f136e 0x1b4439f8722876b) (w 0x21024dbc3b502e2 0x157430b856f1292 0x1d2c46885ed12b6 0x1cfc18e82c9136e))) (q (q (w 0x5c431b84670da2 0x17c49e4949876a 0x1b4434d824b15ce 0x5c423f89490e7e) (w 0x24f63a585ed076a 0x2b8c49e857b096d 0x2b644a4869b0496 0xed431b847f02e2)) (q (w 0x1b4439f8ad50e3e 0x18cc2bd862a876b 0x24f6082811c896f 0x274c3a04949876a) (w 0x7fc15f8767136f 0x48401888410bfa 0x1cfc3688079076a 0x1d2c2f686370e8a)))) (q (q (q (w 0x42c4c441ff8c66 0x24d41da811d03fe 0x1cfc02f89490d36 0x7fe1da81210da2) (w 0x1d142e1840f136d 0x99c0fd8637057e 0x1e436e85ed063a 0x414083874b0d36)) (q (w 0x1b4439f87231082 0x48402e83bd023a 0x9ca02ec1ff076a 0x10dc26c41ff833e) (w 0x223226cc531065e 0xb2448049358aba 0x1f8c18e84891293 0x1d2a4dbc24b0c6e))) (q (q (w 0xb2456f49f78e46 0x26242fe8ada955b 0x1d845568ad58216 0x2b3c36889d30e82) (w 0x16c3a285ed076a 0x1741da811d0242 0x2ab446889b6955b 0x27dc306805d076a)) (q (w 0x2b5202ec6d10e7e 0x22343a548d18ec2 0x17f44ac85bf14fe 0x15fc3a449598aba) (w 0x26de294852b0b46 0x29b44fbc2b30e3d 0x9da4dbc313136e 0x21443a54aad84b6))))) (q (q (q (q (w 0xedc3a389b7153a 0x1a6c4ac89890ad6 0x1b4439f8a5702ba 0x2b224acc05d0216) (w 0x23e620788f90a7e 0x23e41a5834d11a1 0x274c3a08a6b0e8e 0x23462f687450da2)) (q (w 0x1d2c4688aad0e3d 0x5c40b483b5153a 0x256402e86d10e7e 0x2a762c08ad0936f) (w 0x1d2c0b488d113ed 0x1cfc52b810b153a 0xc4c0ae81710da2 0xed44ac805d136e))) (q (q (w 0x168c1db859c91a3 0x25662fd8a7e876f 0x1d0408f80310ecd 0x27bc36e85ed13a6) (w 0x26de368873f026a 0x14a453685410e8d 0x17fc4c483b713ee 0x1d141da8313136e)) (q (w 0x8bc0b68add02e2 0x57434d82bd03f6 0x23443ec89590e96 0x1b4439f805d14ae) (w 0xd2c018805e9313 0x22343a3855d11f2 0x274c08f874114d6 0x26242f68aad0e3e)))) (q (q (q (w 0x23443ec89590e96 0x1b440b68a57076a 0x5c43a281690e7e 0x171453f43b580ba) (w 0x5b442083b491a3 0x176368873f00ba 0x9f21dac2e10579 0x262650884f3032a)) (q (w 0x247a4dbc0b107e1 0x22c02f491f8736 0x284608e811f13ef 0x238254ec5a70c09) (w 0x17b44334acf849e 0xfb4064841a95a3 0x2b66242875495ab 0xa1e14785a9050d))) (q (q (w 0x1e2147c46d0c15 0x1e622d4c13f1562 0x24aa56dc633111a 0x1e32495c541048e) (w 0xf4c31586311462 0xc0a56ec3c307a2 0x1e6456e8adf8592 0x27cc5234add901e)) (q (w 0x1e642f886310f1a 0x223430586051496 0x8e411d823d0b46 0xf0c1e683d315ba) (w 0x67c4494a478a82 0xf3e29d83ce95bb 0x224a571c2b304ed 0xaa413a4ae7832a)))))) (q (q (q (q (q (w 0x261e154898684eb 0xaa4575c25904ed 0x15040d68a5a95db 0x157456d892a94b7) (w 0x242c523873e9257 0xf441e9888d0f32 0x15b449587530aba 0x205a1cbc39d072e)) (q (w 0x14c41a439d847a 0x24ae04e828c906b 0xf4c2f6890b0f31 0xfac2074a4787a2) (w 0x2bbe0ca88f495b7 0x1e22578c5d50f11 0x105428b4af38862 0x2bd62b28892882b))) (q (q (w 0x23dc54281ab0d2d 0x29b439482b3101a 0x14a42a087910ea6 0x96c15582768d2f) (w 0x21442a087908e53 0xf441e9890a91ef 0x205c52f8a2a95ef 0x181c55485630be2)) (q (w 0x29bc26a83c30c16 0xd5c24e4aa993e6 0x54c04485130966 0x1ac435d864b0aee) (w 0x28ac352866114be 0x27cc554846908de 0x1cfc26a83c314de 0x1dd44b985d315ee)))) (q (q (q (w 0x14ec2a287910f2a 0x1e6425485290a82 0x25ce0a9864a893b 0x127634b88f70939) (w 0x1684315823915bd 0xf341e883d30c62 0x1fc43c848f7872e 0x205a3c8ca470a82)) (q (w 0xecc22a8997010a 0x245418285490432 0x203c30c8617111a 0x23dc3cc85ed059e) (w 0x2bc43c8873f0786 0x127634b849d0f1a 0x2d4075801f04e5 0x1e4611e8a288d2f))) (q (q (w 0x16ac28a47f1931e 0x91c485863891ef 0xa82514c3d107a6 0xf0c5184a4781a6) (w 0x1d4a518c78d0472 0x1cfc5188aa9848e 0x12742cd859f1452 0x28a61e983cd072e)) (q (w 0x28c612c82ab04f1 0x20d43ba842d0f11 0x5142644835883e 0xf4448a830908ce) (w 0x1d4c11c83d1879a 0x7241e744c98f32 0xd5c297836e879f 0x1fc04383cf0f2a))))) (q (q (q (q (w 0x292c168873f102e 0x11ac4cb8303101e 0xf0c48a830908e2 0xe5c2cf82390bda) (w 0x1dd43c283d3079a 0x132422284490f12 0x18c43a98799106a 0x167c514863715e2)) (q (w 0xf341cb849d0b36 0xd5c2ba43cf87a6 0x1e243ba8615082e 0x110c1c9845708aa) (w 0x1b0c254878508e6 0x205c325846b0d5e 0x223452582d10ace 0xc240a681470606))) (q (q (w 0x17b457983d1122a 0x2bc431887530f32 0x167c11c83c30c6e 0xf341cb849d0b36) (w 0xe4e1e786f707a6 0x1bdc5548239134d 0x12742cf83930f1a 0xf3c1e983cd072e)) (q (w 0xe5e061841c8727 0xc9a1e1c4550c0d 0x6a40d883cd87f2 0xabc0b48316879f) (w 0xf4e054829a87a3 0x2002116c22d0581 0x60c321449d861a 0x190e1b185128993)))) (q (q (q (w 0x1abe05780b50c91 0x218a37bc1ab04f9 0x984150473f88be 0x12c41d584b28ea7) (w 0x1e161aa836c8eeb 0x246048809703e5 0x1e23c4c3930f99 0xe4c39c40798726)) (q (w 0x1e361c988408e73 0x1a6a09ac3930269 0xe4c118469b8726 0x1e561c989528463) (w 0x1c8a3ccc39310b9 0xe4c4a147238726 0x20061c9885e8f9b 0x24b23e9c3930fa5))) (q (q (w 0xe4c11348358726 0x1fb61c987ec844f 0x25d200bc393002d 0xe4c00a48418726) (w 0x361c9800c802b 0x226a2c9c3930b25 0xe4c0e6485d8726 0x217e1c98a56839b)) (q (w 0x246244dc39314c5 0xe4c54849198726 0x4e61c98138925b 0x2a02151c3930545) (w 0xe4c57049438726 0xe4e1c985a892a7 0x16a638a85df0e35 0xb024bac57d0a3d))))))))) (q (q (q (q (q (q (q (q (w 0xb2414d4a298152 0x85c50e4a578366 0x2a06164830494c7 0x245a548c12b01d1) (w 0x1e244a04aa98172 0x2b7e2c080789283 0x1eaa570c45f0815 0x1732578c5d10baa)) (q (w 0x5c3514af384c2 0x2bce2fd8af295ef 0x2a9257cc53911f5 0x21920cdc6790336) (w 0x34362467984c2 0xc8a432c015002e 0xe94552c015002e 0x12ba57dc34d0696))) (q (q (w 0x5c00c4afd87ba 0x1b1a57fc015001a 0x2c060068015002e 0x14024bec26512f9) (w 0x71403c4b0395f6 0x7244be89fe960b 0xbd413082a4960f 0x2c2e1d783689613)) (q (w 0x13844548b070b99 0xdd42074b078a6e 0x12045804b0d8816 0xd6c2e38b0d08f2) (w 0x15f452c85210a3e 0x24e40e487150a76 0x2c062ea8af10b9e 0x29b2587c03f06d9)))) (q (q (q (w 0x2c043d44b118a62 0x25d2580c5d50ba6 0x25f2589c53709c2 0x17240e485231526) (w 0x17602e8706962b 0x2c5e2e985d50f51 0xab409c803b155d 0x18cc12383188273)) (q (w 0x1d0258cc2eb055a 0x2c6e2eb8b011552 0x2bc0cd8b130f3d 0x2aa43c18917016a) (w 0x2bc42d385cf0392 0x1e820cdcb1b1602 0x174c580819b1552 0x1e20cdc5d50f4a))) (q (q (w 0xf8c52987d71106 0x2a8c28f85c10c62 0x245e2be853d0b9e 0x14ec554c57d0a41) (w 0x66c48b835b1603 0x147a0cdcaf10392 0x24e236ac5270daa 0x27320cdcb170336)) (q (w 0x12407d49178a92 0x2c5411380f4939b 0xac40e4829b0542 0x12243154b138092) (w 0x2bea58dc2c90ade 0x70442c4b1d9252 0x2a5c41a879890b3 0x2c860e58522963f))))) (q (q (q (q (w 0x17242c2c5850da9 0x7241588b1f00f2 0x2c9642e87c89647 0x1e2593c5a713a5) (w 0x543784b2982ce 0x5cc0b080789657 0x2cbe2fd89ee965b 0x24ca151c1c90545)) (q (w 0x72414d4b3187ce 0x25f41504b338562 0xac40e48b1313fe 0x3400b8b2a92fb) (w 0x2c8c0278b249627 0x173c599895101aa 0x175437d82b115e2 0x66e57882f50336))) (q (q (w 0x2bc61b688870089 0x3ea0cdc19b1271 0x66c58b4b2380a6 0xac01983828337) (w 0x2c5e2748b208057 0x2c8613c81ab0771 0x21e613080d310f1 0x2cae574869d0c29)) (q (w 0x2cce09f80f11649 0x2caa538c5e914e1 0x11a42378b358a92 0xf1c2494b37911a) (w 0x2ce62478a088927 0x284c06680a304dd 0x27c616989f08147 0x261234ac6950cfd)))) (q (q (q (w 0x29a4c2c25104a6 0x2a5c59940a78202 0x7242f482610ea6 0x93446541018562) (w 0x65411c826d0606 0x14c29e885503e6 0x2cce15881c90bd2 0x15bc14e85c90da9)) (q (w 0x17a443386150592 0x1d4a59dc48f0392 0x17a459d85ad100e 0x201e3ab848f0392) (w 0x26aa59ec9c50e25 0x8d436a4b3f891e 0xa940c782be9683 0x15cc0a9865e831f))) (q (q (w 0x2d0e4f8861b060a 0x2d0a5a2c23d0611 0x28c33986710fe2 0x1c323f8c41913e2) (w 0x2d1e38d8b4386ae 0x2d264ec850d0b6d 0x5525a5c2210a31 0x12c42578997010e)) (q (w 0x12b41824b4d95d2 0x1c1438787f0969f 0x2c1414d47f1891e 0x59c07a4b0592a2) (w 0x2d4e558807896a3 0x2ca25aacb3f0f51 0x2d5e07a8b2982b6 0x2d425acc2b10a9a)))))) (q (q (q (q (q (w 0xc9c3a64b51809e 0x1b1c1ab8a0c8e9b 0x1e4179883d0d46 0x153401b8049009e) (w 0x227407a4a0d8562 0x1c52506c2b1141a 0x1fc630c85ad0fe2 0x19c41ee80cd1489)) (q (w 0x1c54325898f0d52 0x1dd43f882d305a2 0x1e44cc807b0966 0x26c420876f028a) (w 0x1dbe13f80dd001e 0x10723f8c48f0e29 0x2c125a3c715168e 0x21361588b51109a))) (q (q (w 0x2244c74b5b9292 0x5144cc84b30612 0x20f435f804901ea 0x19c41588a0d0592) (w 0x1c143b789f10146 0xac42a6827f01ba 0x19c65ad8b470e36 0x12b418282c91099)) (q (w 0x112c33887f1122a 0x166a3b7c101083e 0x205c2a281531326 0x22342b785710aba) (w 0x11a45508a8f13e2 0x123c2f6891508de 0x111c3cd87a10f06 0x54c55347f1883e)))) (q (q (q (w 0x11bc2348571102e 0x24545508a8f13e2 0x264e3c387790bda 0x9b413786691575) (w 0xf1c30a8571145e 0x10742da85ad07ea 0x2a82334c9930832 0x19a42f68915166e)) (q (w 0x1c94522872c8cd3 0x1232334c6690e66 0xc24547823d1496 0x181448a83b3095a) (w 0x19a424787a90bda 0x18e43f8876f0186 0x2714080841f01ba 0x213417980788edf))) (q (q (w 0x1fc61588b510a9a 0x2d5a426c15b00f1 0x1b4c3f849938092 0x295c28b4a0d8ede) (w 0x105c2d685b10c32 0x1dbc506870894af 0x2a9e4d58756941b 0x1d542238a450e9d)) (q (w 0x28340618757154e 0x1dbc080875d083e 0x28342478756941b 0x1b1a3b7c7290ede) (w 0x1b32506c1a50356 0x291613e81a50356 0x2a9e0d281ab0db5 0x6e255dc6e10fe1))))) (q (q (q (q (w 0x20f259bc63f0cf6 0x285414d4b5785e6 0x1c5a50ac2c90c26 0x2d444264b5b9576) (w 0x21743f581ea909b 0x16d42d885170366 0x1dec29783570836 0x1e94397841f0dc2)) (q (w 0x1eb426a8a5e96bb 0x8e40428a8d02ae 0x297e3c583050606 0x2cda5afc85d1519) (w 0x16dc28a825104a6 0x18445af87ad09aa 0x6c52f82d10c26 0x8ec0ab46118dc2))) (q (q (w 0x297e1828303010a 0x7aa5b0c18d057d 0x16e45b08b6390ba 0x70452f82c9117e) (w 0x9fc06e86110032 0x1d64370878b0562 0x2d7c00c461184c2 0x14a429587ad10b2)) (q (w 0x125c15886110dc2 0x111c3ce83ed1356 0x35407887a516ba 0x1cbc5ad80c301a6) (w 0x1dbc08087af0562 0x6940d580188edf 0x1dbe394876e96b7 0x1e625acc6e716b1)))) (q (q (q (w 0xa54149802b07ce 0xac442e81f303ea 0x1b9c2a280d500a6 0xc0c11c88608057) (w 0xac35a88bf0592 0x14c5ac80d30562 0x21740f9402b8ebe 0xac14c86e70a8a)) (q (w 0x14c1588b5901aa 0xd741ff844b0e3a 0x106a015c76f0202 0x1fc2430c3f5013a) (w 0x2d8a5aec71d0dce 0x145c0d987eb0dce 0x3c420d85b50b62 0x14bc15880c301aa))) (q (q (w 0x1e8c223878106ae 0xac5ae841f0f6e 0xae3b781010f56 0x1cd2080c6bb0aed) (w 0xae3b7802b0e52 0x1c5235dc34714e9 0x224259476f8852 0x205c0a9830916c3)) (q (w 0x2a3c55089f10ae2 0x10a448a846f08d2 0xdfa5b2c5ed091e 0x1e825b3c3450a7e) (w 0x292c5954b69938a 0x4ac20c4b6b8bda 0x17b42368b4c96db 0x2dc61f3838696df))))))) (q (q (q (q (q (q (w 0x295a5b9c3eb082d 0x295e2978357072e 0x1d4a5bac0d301f5 0x2d7a5bbc0390076) (w 0x150c42c884514ca 0x2d7e158805316ea 0x34c07e80950461 0xe141a4884513c6)) (q (w 0xac42a18859070e 0xfac205409580a6 0x21160c5884496f3 0x1dda5b8c54516e1) (w 0x26ac20e8b7b86ae 0x2dfe01b80fa96fb 0xe161a285430709 0xac407d4b8180a6))) (q (q (w 0x21125c2c0531707 0x21162a2885d0096 0x2e1401c80d301aa 0x14c4224b8580a6) (w 0xc1413088ca908b 0x2d062748b409197 0x17a429b883f10a9 0x16b459d4b878392)) (q (w 0x2c1259dc48f0832 0x3f40b3815b1292 0x10a452b874f00a6 0x201a4a4c2b1091e) (w 0x1e6a403c7570852 0x27143bb4b89938a 0x10741e38b649717 0x2e2c0298b830186)))) (q (q (q (w 0x123c1588b6914ae 0x278c2064b8d9712 0x2d4402482310b96 0x8c615880fb01f2) (w 0xac407f816716a5 0x2d4a5c7c23101aa 0x8c406a8b8f009e 0xac40158b77171a)) (q (w 0xac401580fa8463 0x2d5452b8b8a96a7 0x2d565c4848f0cd2 0x2da44d5878316c9) (w 0x2e245a980c3091e 0x1e40ad80f896a7 0x14c5aa80c30a9a 0x3745a98037009e))) (q (q (w 0x1f625a9c2b10056 0x3ec07f8297022e 0x45e2de840b0562 0xa6419181a713c9) (w 0xee457d87f101a6 0x45c01b804900a6 0x2d4c205840d08f2 0x45e01582310b7a)) (q (w 0x45c3dd8b850f7d 0x45e1ae82b10056 0x12cc3ba807b11b5 0xf1c07f814502fa) (w 0x3545a3841d06be 0xb4c1588b830186 0x1c54247890105a2 0x19c4061866882fb))))) (q (q (q (q (w 0x1c54247817d00a6 0x1dbc59e89c501ba 0x1b3208bc02b022e 0xa844e68265138a) (w 0x7242f482b114e2 0x5f40618b3a82fb 0x5f615887bb1712 0x218c550856f0da9)) (q (w 0x24544658467095a 0x5f415881c90bd2 0x2dba08bc02b022e 0x1d520bec429091e) (w 0x3543a7817d108a 0x10a44a48a5701a6 0x3741ae8757091e 0x1b4c3a882b10056))) (q (q (w 0x45c40387090eba 0x30c59141178562 0xac452b88890ef6 0xac45ba861082fb) (w 0x14ac0298b8301aa 0x8c45af87ac8463 0x285444e80fc8463 0x184c4f68304852f)) (q (w 0x14bc14b80c3140a 0x197a14bca5706ae 0x28543398305010e 0xfc06180a306de) (w 0x14bc1ab82971242 0x28e24b827f01ba 0x125c05182310ef5 0xac3d283ed02fa)))) (q (q (q (w 0x2a3c370878b0562 0x28e2f687af0eb2 0x14bc1ab8b0f052d 0x5f4422877a82fb) (w 0x104406980d50656 0xac455d87a506ba 0x245423387af0dc2 0xac051879d0e2e)) (q (w 0x299442240a38eb2 0x1efc0bec05316ea 0x1eec37082b106ba 0x45c397802b0146) (w 0xa8413280188147 0x22fa118c5e914e2 0x35400c80791682 0x124027823101a6))) (q (q (w 0x7242f486e10562 0x8c4370889a8463 0x1ca401581170146 0x2a64191840c8147) (w 0x9e45608039034a 0xf341dc411781f6 0xdc13c81a5035a 0x45a118c0530092)) (q (w 0x964158823116ea 0x7cc11c8308852f 0xd5c0e287810a8a 0x5140b3841b00f2) (w 0x2d6407f8a650186 0x1edc21982b10dce 0x1ec438e87ab07da 0xa66051802b0ebe)))))) (q (q (q (q (q (w 0x19cc42682130cbd 0xf6c2018a1301f2 0xdbc24880c30956 0x14bc1ab84171242) (w 0xa6401f80530f02 0x3743db87ab07da 0x1b9c3cb802b04fe 0x1ec4219871d0562)) (q (w 0x1b9c44d42998146 0xf3614c802b0146 0x1ed4197846d090d 0x14c3c0835b13fe) (w 0x17a40e487ab079a 0xa6605187b10532 0x1e8a1e6c9830f69 0x199214cc0a30532))) (q (q (w 0x1992255c25104a6 0x9b428b80250306 0x16d42d883f504de 0xd5c5ae80c30836) (w 0x1e02308c0dd0a5e 0x24ec1ae861102fa 0xffc37387b70f56 0x5f614b87350562)) (q (w 0x27fc308ca6b0f69 0x17a40e48b3306b6 0xa6414b873502fa 0xae051875f0056) (w 0x28e1dc80330819 0x14520bec1b10db9 0x2d8214cc5b70c1e 0x19ac05e4669810a)))) (q (q (q (w 0xc41a84671800a 0x1fc657d840e8ce7 0x25ca0bec1a902f9 0x9a41fd48078296) (w 0xfc605983f087f7 0xb3c48a8b4f13b5 0x21443d948458bda 0x1b0c1ec864a909b)) (q (w 0x9b21ecc5750d3a 0x1b72444c891032e 0x1e4432d489d834e 0x6ac36e47918c7e) (w 0xadc55646dd834a 0x227246dc71f1197 0xfc3c2489d835e 0x19923c2c1f10a46))) (q (q (w 0x186a49dc197033a 0x1ff24a4c3cb0792 0x6b433147fd856e 0x203437b86da8cc7) (w 0x20345224973950a 0x12d24edc2b7139b 0x14ac46e49ed8112 0x1d04422875491bb)) (q (w 0x23924ffc02b138a 0x6b45904a13833e 0x45c1fc8a1584f2 0x2cd444641178462) (w 0x2d94237846913b2 0x1d0c2f68915091e 0x211601588450e7a 0x107420b82851391))))) (q (q (q (q (w 0x222a4e4c52f06ae 0x27245b54a458a62 0x2b4423784691393 0x1d5c3a7848f169a) (w 0x1d4406e841f088e 0x27243a74a718bda 0x27262148ad1091e 0x27241a287ef0eb5)) (q (w 0x119c23784690822 0x1d5c2478429169a 0x93c3a880dd14e2 0x1cdc4ff87210bda) (w 0x25ca4e4c02b108a 0x21164e48845056e 0x854042812502ad 0x9e24b9c303060a))) (q (q (w 0x25cc51b49c984be 0xb3c3c580dd0a4a 0xac42287450eb2 0x20345ad827c92e7) (w 0x28de39782b713ff 0x1322422c84512e6 0xc1449b8085042a 0x65c3c844c98606)) (q (w 0x2cc26482cb0f23 0x10324b9c8e50176 0xf3e1a288ab079e 0x10364068a8704f9) (w 0x159c515480d856e 0x2742644a71840e 0x29c2264c0250a4a 0x181c30585ef0be2)))) (q (q (q (w 0x28aa538c79711ca 0x2aee4f98a4b073a 0x170c2ff85fd0fe1 0x13241658aba8fe3) (w 0x11bc23489f311ca 0x1ec43cb826f14e2 0x1d7c015874b049e 0x8ec55d402b908a)) (q (w 0x203439a4a719456 0x3a2015c8450056 0x204334866f019e 0x94c05a898f0c7e) (w 0x9b41398a2104a2 0x11a067c2cf02a2 0x1a7a327c63f0c9e 0x231c01488911496))) (q (q (w 0x16d4235847104e6 0x24fc337c26f11c6 0x271437e878b0172 0x81c06748458056) (w 0xc244f887e5111a 0x1e743c18151087e 0x33e01588450df2 0x2414137846b1341)) (q (w 0x294407448459496 0xe76525839c91c7 0x2bf249fc21d0a29 0x1236325848d0d52) (w 0x1d643778ab90ea9 0x1bb2067c02b019e 0x96c15f46a995da 0x2bf609f8b629343)))))))) (q (q (q (q (q (q (q (w 0x180a587c5630c05 0x153c34e455f8abe 0x21de0d488769643 0x1d12591c14d0cb5) (w 0x33c39782cf15da 0x271430682ff07fe 0x8ec0a3839c819f 0x11c42358303060a)) (q (w 0xac37e878b122a 0x33c4e2860d05fe 0x23662f488d8819f 0x14bc1ab86130a31) (w 0x184c502451994ae 0x2cce52b852f06ae 0x2cd61f68423149d 0xd74413c545104d))) (q (q (w 0x2cf62ae88929677 0x3fa5a0c04f01fd 0x29dc03c4b4d82d6 0x2b253bc54510ba) (w 0x7b206bc0d70206 0x151442e8a77038a 0x2d4e09284c8969f 0x47c08e83bd13ed)) (q (w 0x26d60a389b493ef 0x2b125aac12902ad 0x2b163c383cb0792 0x2bde00a800d15ed) (w 0x2b2a591c1471645 0x11c45874b5988ee 0x2d360298b4c961f 0xc0c24b82190739)))) (q (q (q (w 0x11c42f689010c2e 0x126224bc91508d6 0x12a424b83030432 0x125e2f68617019e) (w 0x239224cc4491699 0x27ac18287df16a6 0x2d4e4f0828a969b 0x2cc5adc25304dd)) (q (w 0x19ce1de86728167 0x19e258bc5e9162d 0x179c58446798bce 0x24de0cd89369613) (w 0x2bca292c19b0a49 0x177c46f4af38bce 0x2d760288b7091bf 0x35a59ac5df1669))) (q (q (w 0x18cc4a940d784ca 0x23c60cd88f092a7 0xa8a58ac5bf1629 0xac458f42a38bd2) (w 0x8c615b8230963f 0x264a59cc5db1671 0x2a5c1c94993800e 0x14de29b897c8727)) (q (w 0x2df24bec5e9160d 0x98c0c74b078bbe 0x45e15b8116831f 0xf6254bca9715f9) (w 0x26e424643d98796 0x2bf62f38b1e891b 0xe4a58fc4211671 0x17a429b439384c2))))) (q (q (q (q (w 0x13de29884f68a6f 0x1e421cec23b0739 0x2145aa4791833a 0x1b5259cc3050606) (w 0x2d560e485e90b82 0x4944cb85af0515 0x3400b899a96bf 0x177445088e09337)) (q (w 0x228615488d88bbb 0x10dc3bc80531675 0x1df25b0c41f084a 0x9e25b1c52f0a56) (w 0x1241dc4b658362 0xfdc57d43b980a6 0x1b225b4c40b0822 0x2bec2044b6b84c6))) (q (q (w 0x2dbe2e185fd0bfe 0x30c3098a1b0535 0xb241ab8921166a 0x2dc60cb87dc9437) (w 0xac402988d91675 0xcc1914b758892 0x2df61a6841096ef 0x9ea5c1c54313bd)) (q (w 0xfcc20b4b858b92 0xfcc20c4b8988aa 0x32451f88e09717 0x2e362ff85cc947f) (w 0x24a25c7c56b09f9 0x158435249298bfa 0xecc3504b918ace 0x223448a8a4b1727)))) (q (q (q (w 0x10e41988844972b 0x6b413a43318172 0x11a45c8427584c2 0x2116240840e8873) (w 0x24541d98455122d 0x15ac2824917911a 0x15562aa82c4972f 0x20225ccc48f12e1)) (q (w 0x1ca437f442b8856 0x2ccc3d948098e8e 0x33415888d90f4e 0x1bfc1648b910cea) (w 0x22343a382610f1e 0x10dc059891508d6 0x1e7c40487310ba2 0xb4c16788510efa))) (q (q (w 0x2cce1308b749013 0x202442886ff0e8e 0x1be2404c2cf0592 0x183417f802b019e) (w 0x202640480cf8ba2 0x2dd600780070de1 0x125a5cdc8510dfd 0x86459c44978ba2)) (q (w 0x233c1038982973b 0x2e862a285a2973f 0x2b2a5d1caad0dd5 0x11ac1f74acb88ce) (w 0x185c5ce830287df 0x17b42e889491202 0x20244a4c0cf0952 0x126615b84989013)))))) (q (q (q (q (q (w 0x19021a1c343172d 0x6741044b979112 0x1a1403e8b970002 0xc245c888170d3e) (w 0xe74059888d1496 0x82648a846b08e2 0xb3c37682750dd6 0x1bd416982d11012)) (q (w 0x2e760ce82728d0b 0x125a5d2cb970176 0x82224bc6f50d0a 0xafa104c2d105a6) (w 0x61c0dc46858402 0x2e4450d85190d02 0x174439687250e66 0x2454235888d15d6))) (q (q (w 0x23645b082d1059e 0x2b1413082b11666 0x82446d82c90bda 0xb3c24b80cf158a) (w 0x1552067c9490bda 0x69413d41878bfa 0x14660df81928413 0x2d122aac0510131)) (q (w 0x265246dc98f136a 0xe7418449498bda 0x11c423585d11292 0x53440b4995922a) (w 0x11ac2388a4b132a 0xb4c2e88949122a 0x152440b499585a2 0x185c23584710432)))) (q (q (q (w 0x25242f68915111a 0xc140a38303010a 0x191a235c5d1132a 0x182c49285ef0762) (w 0x1f724cac9d50c0e 0x6264ea887f0312 0x182a50dc4890e15 0x29bc40b84710ac6)) (q (w 0x85c1844ac593aa 0x2cce238839c95d7 0x249430583b10739 0x10ec16689d51666) (w 0x7dc505820e9667 0x195402b825b057e 0x1d0a107c6010c7a 0x18f631886270bce))) (q (q (w 0x18f43a282750f59 0x9d43da463d8aca 0x159431e874b0cab 0x604117820f0c0a) (w 0x96c15f869f0c82 0x275405880b71496 0x10ec072847108da 0x83e2b286548303)) (q (w 0x17ac2fd86050e96 0x4bc4d581808c7b 0x18f416488b30256 0x15dc1b386428303) (w 0x1b04348833b037a 0x1a7c00e81890cfe 0x3a407289b7072a 0x81445989250256))))) (q (q (q (q (w 0x16ac2b38565040e 0x604303860b0b4e 0x2ccc21d89d51496 0x2bac184846b047a) (w 0x6262b3860a8303 0x1c2c24d86610d61 0x9c20dec46b059a 0x8c02b42058aae)) (q (w 0x1732011c20d0416 0xafc1fe822f0322 0x17ec56989ef0c4e 0x646238818880af) (w 0xb2c4ea8a4b102e 0x82e0c0814d028e 0x80c00c891f1599 0x16425d812086cf))) (q (q (w 0x1e4485862707fb 0x63c109822f0d8e 0x2a44aa85e71166 0x27bc08287430f4a) (w 0xb2415f82c101ba 0x514235871504b6 0x6040a8814d028e 0x83c01144bb8416)) (q (w 0x644107c6a50cae 0x12ec3a589d51496 0xb2423582bf03ee 0x604180814d04b6) (w 0x259c02b41f78416 0x1014318817d0656 0x15742b280df0e8e 0x195c24d80231356)))) (q (q (q (w 0xffc33086a50d62 0x292c4ea83ed04b6 0xe82011c43b0322 0x80c485862707fa) (w 0x179c0c78079045e 0xafc0a2802312aa 0x4144f780dd0152 0xd9a011c25b0582)) (q (w 0x1d1403c85e7031e 0x27bc08280230dc2 0x2a415f814507fe 0x8e06e825b0582) (w 0x179c0c789dd0405 0x11ac011898b0e0e 0xafc0a8814d028e 0x37412d82c10152))) (q (q (w 0x8c107874a8047 0x292c4ea814d08d6 0x22cc109821b0322 0x27545258191037a) (w 0x51c164846b03ee 0x6041808151029a 0x275452586608047 0xe9c31e82cb0cb6)) (q (w 0x17ec2fe85ff157a 0x5340a3846b0046 0x118c08a40238302 0x5f62ea8a08822b) (w 0xf1c1e4843b0f0e 0x63e0a889988303 0x1552011c1810045 0x26f440b41bd90ba))))))) (q (q (q (q (q (q (w 0x28e20fbca4b073a 0x181c49280890bde 0x10ec25a89a713aa 0x18ba044c15108da) (w 0x128c56f420b8afa 0x83e31886290c4e 0x11ac16e89950d15 0x10d2109c46d0876)) (q (w 0x269c10b8213025e 0x28243c3421382a2 0x16043c4421b878e 0xf8423f862b099a) (w 0xe863c3881686cf 0xff638f8ab90e89 0x15ec4ca8acb1301 0x18ac35983670b7a))) (q (q (w 0x122424d87050c52 0x18c439680c91356 0x275436787270bf6 0xb2423582cd128e) (w 0x1016254843b0046 0x1c7c39e80b90cdd 0x101621d8023080a 0x251c39380890e5d)) (q (w 0x10141fe82cb059a 0x27543ee40898046 0x2754393839c87fb 0x1c1402d81bc880b) (w 0x1c942028309028a 0x26040958357074e 0x15ec0be89ab0e66 0xfa439684890afa)))) (q (q (q (w 0x29cc314862700da 0x179c1648631041e 0x10ec01186cf0112 0x77c42e83b680b7) (w 0x26ac06182a5053e 0x1cb424484a30c42 0x1b3c2f3863106ce 0x17e42fb89810b8a)) (q (w 0x224164805b0e0a 0x49c4cf405b8046 0x77e1e4821a837b 0xb7419d80670661) (w 0x18fc31d86870d1e 0x1874302802909de 0x94c23888b9037a 0x9bc48285af04a2))) (q (q (w 0x22413f846b0876 0x84a02dc05b0172 0x1cbc393808904fe 0x19ba044c02300b6) (w 0x1e2c05c82138876 0x16e02d80891572 0x22609e84630949 0x11ac05c87970425)) (q (w 0x11ac02d80230e6a 0xe9400a899a8047 0x84e04087f880b7 0x6444ea818103ed) (w 0xc1418181470476 0x18c43a240238046 0x16c23f89ac8303 0x132a0fbc6250af6))))) (q (q (q (q (w 0x1f8a10dc9a9089e 0x166a0fbc1f708ee 0xa72129c56b0a7e 0x1acc24d42dd85ea) (w 0xcee2448b348663 0xe0a1b3c2070c09 0x178c51f43a780a2 0x162c3c484cc880b)) (q (w 0x5bc3f144358b02 0x179c41a820e88d7 0x13be1f388c08977 0x155603c87d314f9) (w 0x22e08f808b0239 0x155e23f84770749 0x25022c5c49f16b1 0x67450e45a79106))) (q (q (w 0x15ac35b462191ca 0x15ec41087630492 0x65c310463b8b02 0x67c43a462191ca) (w 0x65c472463d8aca 0x9bc0578b968c87 0x16bc237869f0cab 0x17c452586050c16)) (q (w 0x29a413780b50c0a 0x1a7c23486068caf 0x19be1368a210b5e 0x1a2e2b38561040e) (w 0x28ba32ac8910ca9 0x1e7a347c69f0be2 0x16f420746b18aca 0x195c34589a68dc3)))) (q (q (q (w 0x1a2e0d381ec8caf 0x2e3a3c4c1c91601 0x11f42d347d395f6 0x169e2a283e30886) (w 0x4723f1c5c50c5d 0x22a41cf48758216 0x1f92448c5c904ca 0x544184823d1492)) (q (w 0xd5c2978a049173 0xd6c0d988330f42 0x1b0c1af828d0aee 0x196c325821313c2) (w 0x8ec16482cd003a 0xc1407280e9047a 0x3243c1860d0612 0x175c011879b0862))) (q (q (w 0x208424481f68427 0xb2417b82f90f82 0x7de3cd85fb00ae 0x13c42f883af0d41) (w 0x14ac26a860b0c0a 0x1e84439879f0d62 0x1e743c181f70bca 0x5143898a4b04b6)) (q (w 0x3242188a4b0426 0x8c3ce87410f36 0x8c3c187411172 0x2774101885283ef) (w 0xafa054c6790152 0x189c14e8205840a 0x9642f385fb05ea 0xb2c4da82128d63)))))) (q (q (q (q (q (w 0x2d432a8acf1496 0x1e74127879b04de 0x1d040fb88b90e56 0x1ac20fbc0230f06) (w 0x1692109c1f70552 0x128c31d46b18ad6 0xbd4314862714e6 0x1e7c2a085e70bf6)) (q (w 0x1e7231dc02314d6 0x84c395863b0cae 0x7de011878303ee 0x1e0c45c86310f39) (w 0x11a45b842138046 0x12c433780b5015e 0x54409781bd0eea 0x8ec3f28a4b1166))) (q (q (w 0x10fc0a88309047a 0x2c1c5ae87948c77 0xb244598a030246 0xa7c3d0835d0186) (w 0x8ec3f282c91142 0x1e6c2268309047a 0x1cac12c82a9152a 0x1e740a8843f0c76)) (q (w 0x84c3a085e70c62 0x8c06e878303ee 0x224c37241f78c1a 0x1ae43a685210aca) (w 0x7a40e9822f064a 0x6ac13b82bf165e 0x11f40ca81ad034a 0x74e12d85fb11ea)))) (q (q (q (w 0x10c432f83310831 0x7a638a870f0192 0x18142d685f11272 0xfcc1e184188427) (w 0x22bc06484310be2 0x84c2b383318e2a 0x292c49c84a90c1a 0x2d1418282cb059a)) (q (w 0x74c383421383a6 0x7a20e9ca810426 0xcc41c68567157e 0x8ec18141e99496) (w 0x7a60f482138596 0x16b42f8849b0831 0xfcc22a84188663 0xcc430386051722))) (q (q (w 0xcc632f864b0d66 0x41c3468a0d0192 0x23d40d281ab023a 0x84c23e84a90c1a) (w 0x7a423e881f100a 0x7a6254860d01ba 0x23d423e89090db9 0x51c0a681e90e0e)) (q (w 0x7dc49c81d3028a 0xc14166862083a7 0x1cb4184823d0476 0xf2420e41e98f0e) (w 0xb34198c331078e 0xc2411e823b060a 0x18340f480c90862 0x18820f4c9390952))))) (q (q (q (q (w 0xe363c3872d0426 0x32421882130661 0x7a40a3814d071a 0x7a649c84a90c1a) (w 0x106401f85b50ffd 0x22cc095812f01d2 0xc1411c823d0476 0x28821c6c4310612)) (q (w 0x2d2a1e1c655033a 0x26d411d8303043a 0x1d2429783570786 0x1c1c2d3873b0f9e) (w 0x29ac3a38541071a 0x1b4439e871f0e86 0xaec49c860d03d2 0x7dc0e982ff01ba))) (q (q (w 0x7a605085b683a7 0xcc21c6c14d1689 0x22e2198c7a50192 0x26ca24dc1511332) (w 0x126c1984621859a 0x25a43108213071a 0x1834198c5d701ba 0x2cbc36e449b83a6)) (q (w 0x1f94164870711ea 0x1d1431d871f0cab 0x74c306849b0e7a 0xf2c572857683a7) (w 0x183431883308937 0x19543a2433183a6 0x18ec0c046558c62 0x1cf430686550e3e)))) (q (q (q (w 0x2a420c0c1d30662 0x14bc28b4331824e 0xaa32ac5d506ae 0x7d232bc175165a) (w 0x6c4192465f8a82 0x18a2337c8ab0352 0x103a359c62f0b1a 0x14ac35c46c388be)) (q (w 0xaa456046dd8d8a 0x6a4193479584b2 0x71c2c247cf8362 0x1ffe01c8b7e8b0b) (w 0x181c1d685ef102d 0x4bc4cc84b50c16 0xeb60a8843f0962 0x304050809f0b6d))) (q (q (w 0x207e07280e9003a 0x20ce2f3853b112d 0x124a429ca4b145d 0x21ce20c84170196) (w 0x14ec44bc5e512e9 0x127c23584ba915f 0x20d2235c5f908ee 0x23062f3829d120e)) (q (w 0xfe4207810713ed 0x182c237869e9213 0x179c16e490b9496 0x247e1e987d885bb) (w 0x1be249cc2cf1699 0x12b41844497892e 0x1744525839d1656 0x11a423785ed13e2)))))))))) (q (q (q (q (w 0x1bf437a8941922a 0x123c20e49558a0e 0x262e23e86e892eb 0x267e5cd86cb079d) (w 0x240430b89170605 0x201248bc5ed0ba2 0x267e24b841f133e 0x29ac37f8a191009)) (q (w 0x125c4cf86eb083e 0x255624b89551316 0x168a4c5c5fd0b99 0x17bc2af499f87ce) (w 0x26a6247870a8abf 0x10145028b1b0839 0x15f454f49ad8192 0x22a40d383249367))) (q (q (w 0x26f65c185431702 0x27be1a383411549 0x1e324aac9550e01 0x27de190831902e6) (w 0x280e29d8b1511b1 0xc601883bd06a5 0x9cc0c889d51309 0x1a7a1a9c26d1496)) (q (w 0x646525819113aa 0x2cc05d8985972e 0xd4e3a883529413 0x2cc1a9819d1309) (w 0x14f40f843538ea2 0x10940be4a0b80a6 0xff605983fc9473 0x21ea534c0af16b5)))) (q (w 0xd5c4d64a738a7e 0x8224d6c5d30a5e 0x81c184420984ba 0x29f63c983c3136a) (w 0xb443c98a2111b5 0x245c168888d14fa 0x1443 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,220454363217924),(6,128657491853445),(10,128657491853459),(11,128657491853475),(12,1008895386771816544),(17,5704785945),(21,1144037463540572278),(22,1044943427794681989),(24,125358554259597),(32,3246955748884884955141),(37,8560248627436069265541),(42,8560190076241860485272),(43,77380661402815928370348189),(45,9224480051020600803506),(46,12953501750),(52,1824000733125787664),(59,137450900168863),(60,95668115996806),(68,15034212507),(69,120956816408721),(71,1044936279761125521),(72,1044950024864448657),(74,609135718301478805002182140038),(81,8412688192243150422181),(83,698225386013387028763422916627),(84,77077322864028727614128280),(89,5704687635),(103,954832945695694872),(107,945856537733341331),(108,1031438677367636101),(109,12215083159),(128,1765480330611736622),(137,1794195),(138,122606016749714),(139,7969952816526467154073),(154,9224173766109469737094),(156,135252883726493),(159,9076626847213796245663),(170,23576414872910430543740944),(171,29017097570010325697363984),(172,29017097651082266016989200),(190,423386749323616326),(192,140199946887193),(195,130307899932826),(196,753741),(197,1044936280432205960),(199,436897547668693017),(200,26575806542),(205,974901),(209,454892702778163205),(222,396351403905458196),(230,69822587350213885338714246),(231,1035927981531652258),(233,1153061704553734169),(238,65288156192370655362474034),(239,64877092315215),(244,4501537032620585689107),(251,140201960153113),(255,6778429460),(258,1126031311234285735),(260,1482915),(261,9408965512754148131006),(263,77078245480478680806457478),(264,827484),(265,4362526767),(269,77379554490089514263117976),(275,105015240040582),(276,1076487866639835272),(278,9224425985282399314074),(279,16040419490),(280,7969952806080905158793),(287,7268485587786690797638),(297,9445804948358646309065),(312,15704875175),(314,15369429173),(323,34088551759894),(327,7248552021),(331,972894629782790297),(332,2576158204948905274243567503949862),(333,855785096552431766),(337,8523265057399088816262),(350,12752076954),(353,9445881511203122495678),(366,1148519072331612326),(401,887298196832829572),(402,109412279795844),(403,950348591616016516),(404,1022406185653944452),(408,396351403905458184),(413,1004359347591618633),(417,1044961021390299300),(423,8560320698773063123077),(424,1026932878649892996),(425,105558821044277),(428,179227241021511),(429,1638599),(430,1884359),(435,8187682853),(441,77380034168492421826535621),(444,74357719596934553291792550),(450,8449581680389965529224),(454,4362280977),(457,1107986675685179536),(458,1824016129241759820),(459,5571448186699267104838),(462,3320765255824458522654),(463,986377388634980484),(464,32039855021072293331976208),(466,128657491853447),(467,8560226109437932765329),(470,240188176235921611682650202128),(474,106114617524378),(475,1153052362061488304),(476,8412688192243150037129),(481,26642653209),(486,76775201828336747751743524),(487,69823915664425224804671622),(488,7121298996998213705881),(489,7010591510957521068184),(492,274854729019146898384798203934),(494,1513254010118275088),(503,50033685340228),(504,414379549934395411),(509,1126035161941237907),(510,32039670517602759687290884),(514,3247018808627530489881),(518,139650326241406),(522,292185285143130405016711774231),(531,864740062427349017),(533,4685909894469454659609),(538,5192928280196925664567703113015430),(540,1837528577861197902),(544,1144024266716463193),(562,999920078253867162),(565,77380661308244184016330886),(578,121501739647029),(579,50583374045252),(582,21103644608691702721597055422102224912),(585,3763460089245669244944),(587,954846692409614360),(588,1013420429224943769),(589,4649079464410648657936),(590,1157531219925573796),(594,123160269373598),(595,139652943790238),(597,3099291723202612600836),(603,1148547112495489214),(605,9408965501206054174854),(607,633895425966095133300089233584),(608,631421359829687645951894233222),(612,2393517471524357842078643035291669),(619,30529029805962833669799940),(620,486444290798067732),(622,31133492715770148257153028),(623,14905446649199623692322),(631,1153051260469248145),(635,486444290798067748),(652,8338730058269066559651),(656,1071984270166769830),(658,34088551882774),(667,8523427186984063516806),(678,101167352111254),(682,77380661420849016429740166),(683,1053966022695166087),(687,7181475932),(698,1648378493627318318),(699,1648386740300103726),(706,1148553160413692079),(707,1144045712696983726),(709,1148541614736162973),(713,77077323026163812831330438),(723,77380661308240886689407110),(724,15436316791),(750,4685968438514153873433),(752,3800421132487614578713),(772,486445941139406884),(776,139653278580789),(781,69826371108926),(782,396363501016621076),(784,35737819144217),(789,1153061708313116862),(790,7674638256168789745804),(797,38084742337527627343372313),(798,56631627423797),(799,216056316706820),(800,218255339962372),(801,3691421731),(802,1783468336479453200),(803,1806001730732277836),(804,224852409729028),(805,1842015131635269648),(807,2656484278898184495108),(808,3252489),(809,3350793),(810,463924643527991334),(811,76773209737630265895862390),(812,1751943139087859728),(813,1765453937969971216),(814,3219733),(815,1031425481550102664),(816,1769972933713313868),(817,15369412761),(818,3099206139966084235268),(819,3252551),(820,436900846807425041),(822,3350805),(823,69823915650907828718575762),(824,1918614519248672931844),(825,125357748953229),(826,3350807),(827,3219739),(828,140200082071702),(830,3252519),(832,3350823),(834,1126029112211030179),(837,8560320675682782068899),(838,89070240825423),(839,1783483733065187404),(840,3252549),(842,2679079),(843,396345906414428165),(845,106114751643782),(846,4095654622005155168302),(847,1783483732595425356),(848,32040076413534074370113612),(849,900808995714924616),(850,1837526928123871308),(852,99516003303448),(855,1842001386934575125),(856,9445777926760882086064),(857,9408965512754282348734),(858,1144003375592931454),(859,9408902454662380519569),(860,1026909785281298532),(861,990909029500002437),(863,89070912028804),(865,1004423127722770628),(866,1035916984536039526),(867,89070240825430),(868,810737003167514676),(870,954852191243370580),(874,1108016365720846502),(877,864780198695960640),(878,8486529183691675041897),(880,135804451725508),(888,729666712316706840),(891,12349513861),(901,423386199433338905),(904,128657491853468),(913,1148524018590261382),(916,12282405017),(924,77077581325616841105809542),(927,1022439725658210517),(934,8117526748223073468548),(937,1107986675685179542),(944,990909028023451780),(945,1053962173800874068),(946,986377389238960260),(947,120960574849203),(948,55617303037778584379998344),(949,138003206545613),(950,292185285143085369019565654038),(951,10469777497),(952,117108324352147),(954,436900846807654432),(962,334876401347877433566280443886610508488772),(964,140203236311223),(966,106115691053190),(968,240183944073161704253079928850),(970,12282404997),(972,74355948493304302486552710),(988,8449599696438547857609),(989,15034122329),(990,10201342041),(991,15034024025),(992,3468384250457521315862),(993,3579064714899979952159),(994,3579060208551909056537),(995,6420237143906712600708),(996,1040432681274704008),(997,900819442350571592),(998,1148524019731112070),(999,8449559144797226287238),(1000,117112082825309),(1001,70730720768154582065520845),(1002,1153027619291373721),(1003,1153052362061652113),(1004,16577446042),(1005,1941626),(1006,32039854985043495507607556),(1007,3691421716),(1008,9445795941157780619409),(1009,9408947493956987895987),(1010,53330676531225),(1011,9445732870418139185206),(1012,1044936279761035409),(1013,11073396786),(1014,869299743725060230),(1015,6778429490),(1016,138004079018197),(1017,1941725),(1018,128106527227976),(1019,4058752127205888016406),(1020,23576710020813959689478148),(1021,1153027620230914201),(1022,125906229543065),(1023,118759605084295),(1024,1148524020670529670),(1025,120960776315027),(1026,13423018073),(1027,15089873544343584096289),(1028,1026937271796375576),(1029,1108016365720871078),(1030,139650124685438),(1031,69823350890544),(1032,1112512817314111641),(1033,8560320693827207323812),(1034,118761551708229),(1035,32039854985043496313012240),(1036,1049449226176331828),(1037,1153052362330144961),(1038,959364587500781715),(1039,45860840600734714319908656366332616726),(1040,954858789118541908),(1041,1022438076189417668),(1042,71335183677958597983772873),(1043,1013428676904665224),(1044,101715093749812),(1045,124809067012292),(1046,120960977666261),(1047,125906430894243),(1048,101167217918115),(1049,140203236540599),(1050,1148522920622030982),(1051,1044941228704391304),(1052,106115154436246),(1053,9076653868811560337545),(1054,855785096552407190),(1055,9076838541684244783250),(1056,959367336682528915),(1057,30240126828564),(1058,959382183109755037),(1059,56631627382837),(1060,8560320698775009566884),(1061,17114259626),(1062,126459139055718),(1063,1013416031379914912),(1064,1040485),(1065,217711490375758),(1066,8560329682331475583112),(1067,1062977070912282820),(1068,8560320675683251806344),(1069,9408947493956786569394),(1070,11879563398),(1071,869290396399935622),(1072,4353827965996116385811),(1073,124809335472341),(1074,1053968771273293926),(1075,572024229395619902),(1076,8302007697010741919880),(1077,29139474128901),(1078,106115624272032),(1079,140750441873568),(1080,9408708773487305965718),(1081,19608181976366408559500213862661472272),(1082,120960977207453),(1083,1062977070777671843),(1084,959367336481202323),(1085,8707908163813708046537),(1086,8560149538896942063752),(1087,753715),(1088,725165861937872960),(1089,1153061707910348975),(1090,69825297104947),(1091,3837319124235667931153),(1092,218256615170052),(1093,499958389490360388),(1094,1040492),(1095,50583374045204),(1096,574473397312222656696186847366),(1097,59380540940324),(1098,292180448849484069200078495783),(1099,1148545463832297638),(1100,129208187396292),(1101,8523368640188907585670),(1102,1031424381300129846),(1103,8302025743848535761049),(1104,1040435979809628338),(1105,1108014716520554694),(1106,9445881521099734106305),(1107,1810559),(1108,1044961022799683717),(1109,1040457422299799716),(1110,8449599696438547857613),(1111,140203236540582),(1112,38084041298201331548536848),(1113,38084041293692784118841360),(1114,1153027620230865041),(1115,137451906982042),(1116,436892049170948121),(1117,59380608049188),(1118,8560320698774203957381),(1119,1107989974287311011),(1120,77076437420313189824118918),(1121,55617081703874596701413527),(1122,1153051262549885121),(1123,3247009808025748152345),(1124,129757876101284),(1125,1482905),(1126,29319956425911907836411924),(1127,486445391383535689),(1128,1148553157863170223),(1129,125907034874034),(1130,1062975421309100233),(1131,414379000178352148),(1132,1040435979876753586),(1133,119688341966159519813058585),(1134,531485236082286662),(1135,463926292795432998),(1136,391847256133091353),(1137,29319919509874975954878481),(1138,3691421732),(1139,553993337607725076),(1140,572010484829167641),(1141,9261121310098747441318),(1142,69218973125745250625945734),(1143,124809335447748),(1144,30240126844950),(1145,129208187396260),(1146,1482916),(1147,4538430527368699109414),(1148,71335072974976157388144792),(1149,1148545463832297670),(1150,5571448183400665071686),(1151,8560194574893215695001),(1152,69826907979838),(1153,4353868500592994476102),(1154,6174449684),(1155,110513267982481),(1156,990909026547163268),(1157,1783484832576913486),(1158,1144045712361414830),(1159,1153027620231053345),(1160,1153027619828457632),(1161,140203236565190),(1162,1040476),(1163,69825834000446),(1164,1153027619761135750),(1165,6174449700),(1166,1148545463832297647),(1167,9113547357509070930072),(1168,4353827965997123420182),(1169,553993337607725124),(1170,50583441154116),(1171,15772459172),(1172,1108014716319056050),(1173,4353679326865300561939),(1174,1044961021926809733),(1175,1153027619761160345),(1176,1153049061915754607),(1177,9445881510651823202480),(1178,1941631),(1179,34088551882790),(1180,4686004462363571839029),(1181,3099291715506031206418),(1182,120957017776285),(1183,35667370430758769427734575),(1184,572013234279268417),(1185,58337681387912967446831238),(1186,38387305910397901178519568),(1187,46732935602201),(1188,8523792463),(1189,1153061708850094270),(1190,1071986469458567338),(1191,972888032779960473),(1192,104465954168967),(1193,1148524020200898694),(1194,5608382211641445982232),(1195,10201276501),(1196,140204242903215),(1197,8523710556),(1198,59380608049205),(1199,46732801359897),(1200,67077457846357),(1201,8818075149170713051174),(1202,130300315967573),(1203,1112518865702125732),(1204,15033630809),(1205,729666712316706905),(1206,50583441154068),(1207,9408708773487305949344),(1208,3579091736497542848537),(1209,2393564519291070125449690640269333),(1210,38387748641263419956707350),(1211,3286111874179291240596150509764612),(1212,138003475005653),(1213,5192928283521803088329183917916185),(1214,9224412494277075681463),(1215,1053962173263904832),(1216,1053962173263806516),(1217,463926292661215268),(1218,382848852836892676),(1219,12282405028),(1220,6789217030038277103708),(1221,1108014716117729458),(1222,32039854998555396720361488),(1223,14610393306415957008400),(1224,1062976521022054601),(1225,6789185531782209126533),(1226,1805994034016723022),(1227,572024230804463647),(1228,53332220174368),(1229,619044377214654560520776073350),(1230,12953510069),(1231,9445804950007443751057),(1232,137451705639082),(1233,14462819353826146312208),(1234,100067638698036),(1235,53330676416537),(1236,4685909891720541560857),(1237,51682885672982),(1238,633902372935540777143270563865),(1239,1148524020133961878),(1240,1148524020133961894),(1241,1153061708850061495),(1242,14610172622886114959385),(1243,414379549934166035),(1244,53332488683599),(1245,1157550457016320096),(1246,69219342074153467959779474),(1247,8523735147),(1248,1071984270166646947),(1249,1071983718397567139),(1250,8523620437),(1251,1153061708850094302),(1252,101167217803411),(1253,38387748686308213397405766),(1254,116560582058068),(1255,572022030103961662),(1256,4501537032622733451283),(1257,8188076117),(1258,745557),(1259,32644834507276465109377092),(1260,572024230268117079),(1261,116560380502100),(1262,140203504967863),(1263,8560320693277451428004),(1264,216057726263300),(1265,887309743919513732),(1266,129203757678755),(1267,32039744327098153717481476),(1268,1013427026160492697),(1269,571992890495377430),(1270,3579082729847171317777),(1271,8634058128326315778182),(1272,69825498456095),(1273,53330676473887),(1274,35667370430758769427931209),(1275,9445602261634255102086),(1276,959382182841319577),(1277,15369511093),(1278,120960776315059),(1279,123157651824736),(1280,7342335617775384059926),(1281,1040435979876753584),(1282,33249297426088779860983830),(1283,38387933023129164310626320),(1284,46734479106069),(1285,8523301086745125486745),(1286,99516876472406),(1287,4353931559784541732914),(1288,990904078744895620),(1289,6778445877),(1290,65289853518031260963217586),(1291,314468809833471633321965903888),(1292,1031445275444158665),(1293,1004350551364132889),(1294,193134666092882810383789850628),(1295,6778789965),(1296,8486074287138525323289),(1297,118761551708253),(1298,35667112104275346289401878),(1299,59380608049220),(1300,1126004372393885847),(1301,262472608100391528860559532080),(1302,14610298741271021862988),(1303,1783492529762345038),(1304,100617461989529),(1305,794715),(1306,135804183290052),(1307,123155570753588),(1308,51682885673030),(1309,35667112104275346490728470),(1310,3800421139085892444185),(1311,35666558697440188184322073),(1312,118761551708282),(1313,14462814860124271362078),(1314,499958389288804420),(1315,74355727132375418844422291),(1316,3579019666808944123920),(1317,107),(1318,29140413898787),(1319,35667112131297494145056841),(1320,436900846807162889),(1321,1153061709118496927),(1322,11953940565911115702281),(1323,3732416491514034475475223639154761),(1324,1108014716520554662),(1325,125907034874022),(1326,468429891147571236),(1327,3542126178661457707032),(1328,119687235224578136406892576),(1329,1582183945549855294934464673742852),(1330,972878685253345416),(1331,25390246441303525124358148),(1332,3556974611),(1333,827445),(1334,6980149301),(1335,876645),(1336,32040113293504825300361271),(1337,1062975421309165769),(1338,990909029500354713),(1339,7416419875631194685574),(1340,7084364974254185283648),(1341,8227927965295285297234),(1343,1148555360443310255),(1345,1067478470241067140),(1346,12349513891),(1347,1144013822228578430),(1348,9445777915215808602288),(1349,8560320675682781823109),(1350,1031434827935907973),(1351,572024229798092847),(1353,1044936280432230533),(1354,1148519072331612335),(1355,74355727132375418844512392),(1356,950359038251647110),(1357,959382731456159878),(1358,974956),(1359,1153061708850118839),(1360,69826908110942),(1361,130857454854279),(1363,864790645331607616),(1364,1148545463832068262),(1365,1108016365787996323),(1366,1507509),(1367,1107991623554752678),(1368,135252279746735),(1369,70125077064031577861980292),(1370,127008962560183),(1371,1112518865903722660),(1373,29319771890910581945196590),(1374,1144042962843959422),(1377,125909249663177),(1378,3726625151741696655376),(1379,1031449123533430937),(1380,1062977070777917636),(1383,391847256133115929),(1384,69825498636350),(1386,35666558697448435058401305),(1387,129205569732783),(1388,995412078766850101),(1389,120960574849107),(1390,59380540940341),(1391,1148549307223376006),(1392,1004423127924121810),(1393,12953493682),(1395,90716957892709),(1396,572024230804963375),(1398,1499317),(1399,1482789),(1400,653663776060946523738429652996),(1401,140202900865207),(1402,6913040420),(1403,1053962173263970376),(1404,1148544913740734662),(1405,1053968221517553861),(1406,1148518522240049296),(1407,1053965472738410592),(1409,70730720768154582065520804),(1410,7010591510956984156304),(1412,140200014823574),(1413,31435502800738821360656454),(1414,990909030104375495),(1415,67076987985997),(1416,6778593333),(1417,1053962173263577112),(1419,1044962120432017571),(1420,17114341559),(1422,619044377030187124733630783666),(1423,572010484829167686),(1424,4095636605957378244654),(1425,14462598670296438546457),(1426,8523224525001167274118),(1427,7986749525),(1428,783714856385847430),(1429,314473646569893875051563532364),(1430,869290396399902854),(1432,9445881510651353235601),(1434,463922444504834121),(1435,1992455546986249207812),(1436,29017724903441614231683096),(1437,1035951623850500232),(1438,130299040931876),(1439,572010484829167638),(1440,972878685320454289),(1441,900805694293991495),(1443,69520614028097080731041814),(1444,2576168112700459921436119235354674),(1447,7416419880578997010566),(1448,828748653367836817),(1449,14499672300780288917508),(1450,138004683088055),(1451,828762947690160278),(1454,118760746303633),(1455,4686004453566807547935),(1457,125357748199527),(1458,1031425481885761669),(1459,8449581680390435315910),(1460,1053968221651796181),(1461,6752319077326712242228),(1462,35666780062882019517390879),(1463,1130529415317094613),(1465,7785057475544413298758),(1466,89070643503128),(1467,887299847174111366),(1468,120960776314963),(1469,7822320263809011974215),(1470,1031445275444158597),(1472,8449581680389965529241),(1473,1031443076219478180),(1474,15235195044),(1475,8523427186984063484040),(1476,4353850486194484994118),(1477,4353854989794112364566),(1478,1108009767845642418),(1480,224307687669838),(1481,32947139726638968994431054),(1482,572009935274672206),(1483,218256615030788),(1484,4685909891718998056985),(1486,3556933637),(1487,463926292661215281),(1488,1153052360450842800),(1489,101165270728728),(1490,218258762801170)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2480437,get4 s2480437 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2480437 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10e630384390c09 0x29f62ff85fd10c9 0xffc540c023019d 0x15042e087d29523) (w 0x29f62ff85fd14fa 0x2bf2552c9f30991 0xac4069826516a2 0x2afe06787a09573)) (q (w 0x289a560c84d0f6d 0x88c1014a278aca 0x2b2e39187b68447 0x1c6a121c2430631) (w 0xb943db4acd82e2 0x5c44274ad38bda 0x119c2ae895a909f 0xf8c2218b6695cb))) (q (q (w 0x2c061598aac95d7 0xf542cc890f0965 0x16742d0862b0912 0x166618e885f0b02) (w 0x16862f884690c05 0x1e4c46588b90e01 0x2c043ae8aed0e92 0x45c1188b3a921f)) (q (w 0x6045604231888a 0x2bb438088f5035a 0x8c2560cb010eba 0x2b0448787af04b6) (w 0x1dfc2b284f68463 0x6543fe84990f66 0x1c6c48787af04b6 0x9ec11887a11582)))) (q (q (q (w 0x25cc137423184b6 0x27cc127819b0f26 0x1faa24cc2310e66 0x8c439987fd849e) (w 0x8c44728732921f 0x1574229890a92e7 0x140427f867d15f6 0x1b1414684e50376)) (q (w 0x9bc3c8809b013a 0x65c2a088f3125a 0x93c0cd879312e6 0x1eca3c8c2310e66) (w 0x84c48787911426 0x1e84118873313e6 0x1ea224cc71b0932 0x7c53147918852))) (q (q (w 0xc14184812b0102 0x9cc0a880e501d6 0x1b12075c26f04a2 0xac42a088bf125a) (w 0xbd42f38a6b0f66 0x243e118873310f2 0x941d8819707f9 0x239c492860b04da)) (q (w 0x274c23685af0bde 0x1e4c38d890f0f42 0x12643a482310e66 0x1e4c31d43fd8f22) (w 0xff438082310e66 0x25021fec4990f6e 0x277a1fec3fd0f26 0x1f342cc4499888e))))) (q (q (q (q (w 0x2b4c2ae86330b33 0x2454303860b0f6e 0x18ee1fe875d0dca 0xff43ae86e50b31) (w 0x1c6c1fe875d05ca 0x1e4605a8b9c8b33 0x17b43e6c3c310a5 0x1664473c7b710a7)) (q (w 0x10fc11887330f26 0x18cc47345998e02 0x8c439987930b32 0x16661fe875d0e02) (w 0x16642ae83c31215 0x1e4c21f863b08d2 0x1c0438d82310e66 0x11a44df869c8b33))) (q (q (w 0x276448a822108de 0x1ea456585ed10ce 0xff43ae81690dca 0x1a2a1fec71b0b32) (w 0x12454545998382 0x1a2e16f83d08c77 0x22d459688d115f9 0x91c319896f0bce)) (q (w 0xae44fb48e7855a 0xc84125878c921f 0x1e3412149418636 0x90e4a0816d10be) (w 0x9ca4a0c4471705 0x187605d861d0052 0x2e024b7c10b1421 0x3bc41c4973888e)))) (q (q (q (w 0x98415f40ef965a 0x1fc1b749bf85be 0x91c427871a93ef 0x1cca427c3fd0f5e) (w 0x2a2508c23114d6 0xbd42f38a95117e 0x28843db818104c2 0x1ebc427875d0e02)) (q (w 0x2a6118873307fa 0x1ccc4a382ad0e91 0x8c3ae80a90462 0x1b942c947498e02) (w 0x25722c9c3fd0f5e 0x15a42d187b30a52 0x128c260869b0aba 0x21942bd84b70972))) (q (q (w 0x1ccc372847b08ea 0x18dc3a487a10462 0x164a25bc3fd0f5e 0xff43d784b7159a) (w 0x8d42c344b785ca 0x15d41e186bc846b 0x66c57486150a92 0x17b411887330e02)) (q (w 0x2e5225cc4b70f6e 0x181425c84c1892a 0x12dc3db87930bda 0x12de3d483fd0e92) (w 0x1dfa25cc2470639 0x22ec31885a70a62 0x21440cf85650f6e 0x1e841fe87af0dca)))))) (q (q (q (q (q (w 0x161e11887330e92 0x1adc4ee856b10c9 0x18c425d846b0492 0x29f42a08a210f6e) (w 0x1ebc37285870f66 0x1d243d0870107fa 0x12dc3ae80a90576 0x2a638d82310e66)) (q (w 0x11145be88030d89 0x11ae05483fd0f5e 0x4c13381150581 0xaf41348114896f) (w 0x18a425b822f057e 0x167208ac5fb0c4e 0x18c442e86b715be 0x16f421a8624896f))) (q (q (w 0x21942c58477093e 0x17ec37285690ad6 0x10d61fe87af0c62 0x34416381af0f8d) (w 0x83c0a185bf156e 0x1b417c84a3020a 0x150421a84b700ea 0x1b942fd8a110f66)) (q (w 0x1ebc054871b02d6 0x130430a40d187fa 0x15a4100894d0ade 0x200c3d483f71336) (w 0x1b94235834b0816 0xffc2f6819b0f26 0x25e420889e91022 0x1edc55f847d088a)))) (q (q (q (w 0x8c439980dd01a2 0x1c6c1fe87af0152 0x34606887b7109a 0x2612107ca0904dd) (w 0x18743c982c78166 0xff43d784450f42 0x8c4399841f0152 0xc7c56986068463)) (q (w 0x5dc23382b9048e 0xff43d786370152 0xc7a17cc0d10eba 0x1b9415c82470f1a) (w 0xbe4118889f07d2 0x3443ae81770c6e 0x2a605483fd0f5e 0x19dc05780c5014d))) (q (q (w 0xb6c34486870c82 0x3c35a8b090da2 0xe401d8011000e 0xa9c42986ce814f) (w 0xec58486e70db2 0x269a062c6d10072 0x15c4234898d0cd2 0x2a8421584b30eea)) (q (w 0x54424784290db2 0x4400780070db6 0x173c228835f018a 0x1b9c4a885e90152) (w 0x6401c803b1612 0x1b7c0088007001e 0x10aa062c0dd0da2 0xa9c36d81511446))))) (q (q (q (q (w 0x16f40088007001e 0x1cc03888210dbe 0x1f3436740d180d6 0x3142f688e901a2) (w 0x3c00c89510db2 0x2c243738011000e 0x1b4436f80390076 0x1b2c157802a818b)) (q (w 0xe401d8b09018a 0x31636889510b9e 0x1afc40880cf0d99 0x3c36582af0db6) (w 0x2c243738011000e 0x33e4a880390076 0x2e2435084db1395 0x34636c852f06ae))) (q (q (w 0x34436b8443104d 0xdc44689150766 0x8c41084a9007a 0x1b6c035807300e2) (w 0x10c4008800f000e 0x1c00786be81a3 0x34437342318022 0x173c01c803b1612)) (q (w 0x1b7c06785e90152 0x33c1568950819f 0x2e4a062c0c50da2 0x185c44684950ae2) (w 0x1b6454889150c32 0x12a42f686df0b9e 0x2b4400c40cf8152 0xb2416f86db019e)))) (q (q (q (w 0x3c2f486df018a 0x2c243738011000e 0x31636880390076 0x1b6448a8b931119) (w 0x186424a88670046 0x1b6c2e886170ae2 0x44007800705be 0x98415282c90bda)) (q (w 0xe401d8b090dce 0x1b7c1648b75122e 0x98415282df0db6 0x1b9c008800f000e) (w 0xac401c803b1612 0x31401c803b0ea6 0x5ac35f40c58da2 0xfdc1d240cf81ee))) (q (q (w 0xa9615b87fe81a3 0x1c01c800f019d 0x25ac20f80370022 0xa9e0088007001e) (w 0xa9c00c84290dbd 0xa9e0088007001e 0x2b8217cc09d0831 0x1c425283fd87ee)) (q (w 0x17ec2de86b2886b 0x119c4f68a4888d7 0xb240f7846b0816 0x1b6c18483050472) (w 0x6401d86d902d2 0x10d40088007001e 0xdc01c80f7028a 0x1b3c127826d032a))))))) (q (q (q (q (q (q (w 0x3c35f80c5054e 0x3da21ac011000e 0x10d401586bf02d2 0x3142eb80370072) (w 0xa940088007001e 0x11ae44786de886b 0x1b3424ac46d0031 0x440078007086a)) (q (w 0x144c5078a70896f 0x1b8c48980a909ba 0x1b5c197836506c2 0x122c19583a90702) (w 0x1b6c01583ed090e 0xf5435f81690dbe 0x11ac25884b50176 0x1b640a284b707e2))) (q (q (w 0x642eb803d006e 0x1b3415286cf049e 0x440078007086a 0xe407b82a7018a) (w 0x32446640bb806e 0x2de420c42a58e16 0xa940728821095a 0x1cc038806b0192)) (q (w 0xa9623380c50bae 0x18a21b2c46d0d99 0x106424786b50c66 0x11b4410840b07d6) (w 0x1ac0088007001e 0xe06233807300e2 0x44003800f0032 0x1c425282c90dbe)))) (q (q (q (w 0x1b7c064806b02fe 0x2ec5ba82a700e2 0x5fe06285d70022 0x15ec09083bd0749) (w 0x104416786b50c5e 0xe0435f88210db6 0xb24039806b08da 0x32403884a502fe)) (q (w 0x175c15384670dbe 0x6406280bb16ea 0x5fe0088007001e 0x119c0bf882d06c9) (w 0x44003800f0032 0x3c4bc836482ff 0xe062338011000e 0x44003800f0929))) (q (q (w 0x74002866b0182 0x95412b84ad01d2 0x3244708971159e 0x3c00c86df018a) (w 0xd92060c011000e 0x3040bf85bd0816 0x119c36f82a50702 0x2dd4003800f0032)) (q (w 0x30615380110176 0x1c2c24786330d69 0x3140088007001e 0x2e420bfc0230da6) (w 0x16bc12a86030c92 0x2b8a152c0c50db2 0x5fc152897b0b7e 0x1b4c24580b1016e))))) (q (q (q (q (w 0x235c05c86cf0046 0x314385848f0d6a 0x640088007001e 0x2dd40608007001e) (w 0x2a205bc0110176 0x14cc371417f86ae 0x2a8c1b08a45054b 0x144437283d90926)) (q (w 0x16b41f989d90ade 0x10ac2578419029e 0x874247897505ae 0x2b3c064824f051a) (w 0xd9606285d7054e 0x18bc293873f0949 0x1794038803d0076 0x1c405b88210afa))) (q (q (w 0x2b3c164806b00e6 0x1b3c1b286b5018a 0x2dd406086d31602 0x1c00780190176) (w 0x2d40d143818022 0x29c1c286e30347 0xd5c248848b0dae 0xf401b87c50832)) (q (w 0xa340da8acf043a 0x29e06280c9049e 0x394074801d0c81 0x22c416d814f0d12) (w 0x52425843858db2 0x29c1fa8385025e 0xd941c080a9036a 0x93c567828d043a)))) (q (q (q (w 0x643698b010d9e 0x175c1538007001e 0x2dd406280c90182 0x2dc41080110176) (w 0x29e035807300e2 0x2de06282cb0759 0x2d4c18382150cb5 0x122c04180b7050e)) (q (w 0x3a425884b5003a 0x29c0a887c301ca 0x3c00c86d90192 0x4405d8b75000e) (w 0x30406285d7054e 0x54445840a78dbe 0x17fc3b583a4816f 0x1ac247870b1042))) (q (q (w 0x17f4062807300e2 0x17ec35a40c18dbe 0x2ec5ba80a70182 0x44003800f0032) (w 0xd0442286be814f 0x1c00785f9074a 0xa3205dc5c30022 0x16d405480c18a22)) (q (w 0x25d42b7841906f2 0x2ec37389d9091e 0x17042dc85eb0bfa 0x2ee06280c90076) (w 0x15bc372853d1545 0x16b414689d90a22 0x123c4ba84190b6a 0x1b0a0a4c0c50192)))))) (q (q (q (q (q (w 0x18bc55184a506fa 0xc1e2be85e500e2 0xd9616480a70dca 0xde6449802909e1) (w 0x193a1bec14f11c5 0xe060de8331003a 0x1b3c37189fb0da5 0x210c1d2c4f502a2)) (q (w 0x7400f802101ca 0xe9200fc0c5054e 0x3a405a8025004e 0xe044bb801f01ce) (w 0xd9428581b506fa 0x52435a835f083a 0x3c00c80a70176 0x16c41f58011000e))) (q (q (w 0x324146821d07ea 0x175c15385b511c2 0x87405b4021818a 0x7402340b78db2) (w 0x193405b80e501d2 0x87415386d90cb2 0xc1e18380a686cb 0x222c27883b313cd)) (q (w 0x103c19583450dc6 0x16c41f586d9140a 0xd14207438188ce 0x6d41c086dd074b) (w 0x12d423383070152 0x394074801d0106 0x12442098365029e 0x238414682c90042)))) (q (q (q (w 0xd7c06483eb0b6a 0x29c05d81490d6a 0x44003800f0032 0x8606285d7054e) (w 0x1b3c52d81810db5 0x1b74285828d049e 0xec0088007001e 0x141c06285d704fe)) (q (w 0x259c2ca8848860f 0x18bc31581ad0b76 0x1fdc127856f0d9e 0x1ad406285d7051a) (w 0xb240088007001e 0xf7c0684365868a 0x119c47c840f0ad2 0xe0c0a78083096a))) (q (q (w 0x143c00f85430ff2 0x1b641a28365043a 0x2ec1af803d006e 0xc1c20c84910912) (w 0x52435a80210f8a 0x1134003800f0032 0xa9c06480a708a2 0x445ba80c50bae)) (q (w 0x18a42c8862e81a3 0xf401b83830dc2 0xcac30084f086cb 0x12d4233854506ca) (w 0x1fe42db814f0106 0x31436c821d0502 0x20e26a82c906be 0x2c8c140c66b103d))))) (q (q (q (q (w 0x27841108005070a 0x16bc127825504ae 0x7c041828d0fee 0xc1c06886e309aa) (w 0x52435a83ff0db2 0x124424487c50176 0x114422680210832 0xa9c5ba80c9014e)) (q (w 0x3c00c80c50bae 0x82a041c011000e 0xb2404186e50bca 0x122405d81490d6a) (w 0x114422680210832 0xa9c5ba80c9014e 0x3c00c80c50bae 0x2aa2041c011000e))) (q (q (w 0xec0db86e50a7a 0x6ea05dc0c5007a 0xa02068c3590d2a 0x7c4bb8005029e) (w 0x95c05d80d1060e 0xa1c2d785b304aa 0xd7c04188e1159e 0x1f140a486b507fe)) (q (w 0x113401084190922 0x2dd406480a708a2 0x6406285d7054e 0x160088007001e) (w 0x2b3c00fcb010d9d 0x93c00f4083818a 0x2dc146401f818a 0x3242eb8083003e)))) (q (q (q (w 0x1b4c0a78491018a 0x106400280e902a2 0x52422680c90042 0x645ba80a708a2) (w 0x3c06285d7054e 0x80a002c011000e 0x1436f401f8ab2 0x5fa010c8cb000b)) (q (w 0x204294836f0a76 0x8e452481ef07b6 0x31401d80370db2 0xa341ab81ba8107) (w 0x2fc001809d10c2 0x196c322865d0cfa 0xb2c041830902a6 0x9b42648195004a))) (q (q (w 0xffc06e86d904de 0x1f0c12784470dae 0x29c00286df0db6 0x31401086cf0bae) (w 0x1c0078019054e 0xae43b440038022 0x1c401b86bf02d2 0x44003800f04fe)) (q (w 0xe00180c5000a 0xe436782b501e9 0x9b2010c169006e 0x1b64127826f154a) (w 0x4400780070db6 0x19c2041c0c50bae 0x95c2018401004e 0x29e06285b504aa)))))))) (q (q (q (q (q (q (q (w 0x27405e89950cd5 0x11b44b680dd0db2 0xa9c2368924813b 0x3c00c80030d9a) (w 0x25b205bc011000e 0xa2c05b809d004e 0x1406e8083014e 0xa9c00186cd08da)) (q (w 0x44003800f0032 0x27b2041c0c50bae 0xec451588170602 0x274c4ea860b0bde) (w 0x20c16582cd016e 0xa9c06286d90db6 0x6400186cd08da 0x20e0088007001e))) (q (q (w 0x1b6404ec61d058d 0x1435f80830042 0x3c00380030d9a 0x1482001c2a70022) (w 0xe0a002c6e50af2 0x20e01e803707c6 0x20c36b8a3d0009 0x16062803d0076)) (q (w 0x28f419782a50dc9 0x151436b403b818a 0x121c19580050076 0x845ba84670aae) (w 0x44003800f0d7e 0xa002c00304d6 0x1c2c24483ff0436 0x18dc062801116ea)))) (q (q (q (w 0x9ac010800502e2 0x1c00780110d7e 0xadc07a40058006 0xdc01c86bf02d6) (w 0x1b6c01186cb0006 0x440078007000a 0x2c0436940058dbe 0x1b9c42886e28043)) (q (w 0x9fc13d8181035a 0x86010825b018a 0x843658445019d 0xe400780051042) (w 0x1ac01b8011000e 0x16001807300e2 0x8601b803910d1 0x8201dc1250609))) (q (q (w 0x1fc415f4021888a 0xef437182030ece 0xb2402f87ef0736 0x845ba86df159e) (w 0x1cc035847d0242 0x31412786bf02e2 0x4400180050d9e 0xf63698007001e)) (q (w 0x251c36582b901e9 0x1afc0b8803d0d9a 0x440038039001e 0x143678003006e) (w 0x208201bc6d3018a 0x60416386cb0042 0x1cc038806b0db2 0x9435a80c504fe))))) (q (q (q (q (w 0x8c4137826d1272 0x14367824f006e 0x44003800f0006 0xe06285d70db2) (w 0x1612385410b49 0x2a2003c5330151 0x141c1ae400f8f92 0x8627080a88023)) (q (w 0x2a201bc4e70151 0x147405440398afa 0x1ae29180a8807b 0x2a2038c51f0151) (w 0x149c05440738a42 0x29e28381ce8107 0x2a205bc5390151 0x17a405440bb8a6a))) (q (q (w 0x31629d80a8817b 0x2a2067c5070e71 0x72405440d18bca 0x5fe27480a88293) (w 0x2a20e4c5790151 0x15fc05441cf8b06 0x72e0e580a88417 0x2a20e1c1c30151)) (q (w 0x22ac05441c7838e 0x8c647d80a88437 0x2a212ac9330151 0x27040544281923a) (w 0xa9e4e180a8854b 0x2a2183c9910151 0x244c05441cd839a 0xd9652980a886bb)))) (q (q (q (w 0x2a21c0c8550151 0x296405443839192 0xea644d80a8870b 0x2a21f8c8570151) (w 0x20fc05442c38586 0x104e36a80a88807 0x2a2215c5370151 0x2be40544435962e)) (q (w 0x11ae4be80a8889b 0x2a2245c5070b51 0x2cc40544495964a 0x12ee40580a8896f) (w 0x2a2151c2a30151 0x1e1405444db970e 0xf3e1e780a889bb 0x2a2270cab50151))) (q (q (w 0x228405444e791b2 0x142e5aa80a889d3 0x2a2287caab0151 0x141c5a3451d9146) (w 0x14863c480a88a3f 0x2a2291c8970151 0x20cc0544527915e 0x14d633780a88a67)) (q (w 0x2a229bca030151 0x161405445399416 0x2a64d980a88a77 0x18aa11ac5070469) (w 0x1aa283c58105da 0x1ae06280bd0292 0xe9e2a283e7074d 0x8c36688a70e99)))))) (q (q (q (q (q (w 0x2bcc0c0453d8006 0x1ad40018329064e 0x17439b453d8a7a 0x15660e180728aaf) (w 0x33a03cc00300f1 0xc3c640cf8006 0x4d600181348af3 0x1e622bec0030d35)) (q (w 0xc391457f8006 0x161600188008b07 0x89a2c3c0031069 0xc3f642278006) (w 0xc9e00183268b17 0xca21cfc003073d 0xc19143298006 0x164600187608647))) (q (q (w 0x23b22c9c0030ec9 0xc42e45958006 0x73600181cc8b4f 0x217a2d4c00313c5) (w 0xc1d445c38006 0x173e00189188753 0x250a2f2c0031531 0xc4a945e98006)) (q (w 0x10ae001842a8c03 0x2cb224ac0030929 0xc15146498006 0x193e001874c8547) (w 0x2a6a04ac0030129 0xc1e746698006 0x19ae0018b4e879f 0x2242337c00314ed)))) (q (q (q (w 0xc2aa46718006 0x19de0018b768aab 0x2ca2343c0031181 0xc4f746958006) (w 0x1ace00187ce8d37 0x239a32bc0030cad 0xc48746b78006 0x90e00182428d87)) (q (w 0x1022001c00301dd 0x124c1f5835f08a2 0xb5c20e841906fa 0x12a45cc80c905aa) (w 0x91431640ef891e 0x99c0fd85188d8b 0x4cc04980788a33 0x1322049c31b044a))) (q (q (w 0x35403c403b8076 0x139a264c9930267 0x4142be44e78562 0xa6a365c3170582) (w 0xc3c2be86cf81aa 0xbac35b430f8572 0x1b462c5831e8d6f 0x1b4e29b804f0b15)) (q (w 0x24bc18c82e70c91 0x1b562bc82c085cf 0x3f236bc5e7153d 0x111c4de40fd8c92) (w 0x1cbc15989fe8db3 0x1b7606280728db7 0x15bc0d986df8a22 0x28fc2ee828706aa))))) (q (q (q (q (w 0x3242eec5d7059e 0x189601c86248dc3 0xaae155825916c9 0x15f2359c6b304f5) (w 0xb9e17386e382c2 0x1b9606880390c4d 0xd144ef8813081d 0x15ac24088f88dcf)) (q (w 0x25ba380caff15f6 0x24b4380839908f2 0x1e72385c54111e6 0x1bf438b870b0172) (w 0x1c6e3f787ac8e17 0xca2391c2b911fd 0x93c38d432989ca 0x1e7410d835a8e37))) (q (q (w 0x23940ca819d058e 0xe0a399c78b06ba 0x239430281950aba 0x1c6c39987b10bda) (w 0x1ce600889728e67 0x1efc38d873312d2 0x93c107473f8f76 0x218433247498f16)) (q (w 0x23940ce819704de 0x444b9877b06ae 0x93c0cd80dd0f4a 0x1c2a3a4c7490f3a) (w 0x1d24127826f0ffa 0x1c2e38d87330e7e 0x1c6e3858b190e89 0xfdc23c84510815)))) (q (q (q (w 0xfe40d386768e67 0x138c49488f309fa 0x1cca39fc5410ad2 0x1c041fb8479074a) (w 0x7dc13087170e7e 0x1d142f3871b0eb2 0x20da380c6fd0e16 0x91c19885e9007e)) (q (w 0x236c3ac82d9055a 0x1c5c4808ae90592 0x292c2b3869f08aa 0x1ec42f68915111a) (w 0x15041e186890e02 0x1c2c3a2819b0f16 0x162c29b403f8dfa 0x5241568247120e))) (q (q (w 0xfc53587ac85b3 0x14de2e18582807f 0xb7201fc969007d 0x16ac28b81b304c2) (w 0x28922f4c19b0c0a 0x19e43d287bf0186 0xac40cd826d0b6a 0x194c5c847018ef6)) (q (w 0xcac57d8af108a6 0xd5c2f4855d0a0a 0x1e743d287bf11e6 0x1c040ca819d058e) (w 0xac406e878b0a82 0x1dec297863d0f5a 0xb1e01f870b0e8a 0x1d142f38095007d))))))) (q (q (q (q (q (q (w 0x114e00882c70e16 0x107c223809d0f39 0x159456e409d8f16 0x141422987ac8a0b) (w 0x276163803f013a 0x52415085c90a65 0x1d142f3803f0562 0xd6a150c09d0e16)) (q (w 0xac4290849500a6 0x27415080d5058f 0x27601f870b0e8a 0xa862be868b0e2d) (w 0xa843a2445381aa 0x62150c19b0056 0x20f42a082470c76 0xa841748453055e))) (q (q (w 0x663a2819b0056 0x12240a181030e2d 0x7343d287bf14ae 0x66c036816105d2) (w 0x9943bd8453055e 0xac00c82a10e8a 0x3d200cc7b10336 0x6402987171102)) (q (w 0xac22982af05fe 0x1d1401f809d0336 0x21443d640198e16 0x6604e87b10032) (w 0x1612015c25b022d 0xfe300831902e6 0x6451b409d848e 0x45e0b98b408207)))) (q (q (q (w 0x1b9a0a1c5431179 0x70c29341618a7e 0x14fc42441c382fe 0xa8600c86da839b) (w 0x18cc4ac85370229 0x149e05e8aae88a7 0x6043d688510f61 0x1cbc47a8aed035a)) (q (w 0x1bf415087590032 0xaa414e40198206 0xa860108a728207 0x19e229bc265148d) (w 0xec14545e981a6 0x93c0cd88e504de 0x1a2e15885e88077 0x22e04581350239))) (q (q (w 0x4d62778b3d096d 0x20e2007c6d3001d 0x12de32481c51186 0xe7201fc633007d) (w 0x2454234846f13e2 0x2d44448a1c8da7 0xc2411e899901d6 0x266446d8151087e)) (q (w 0xc243f2821713e2 0x1a3a36dc151087e 0x10fc4cc846f0786 0xf0c53046e782a2) (w 0x54418487e50dce 0x11bc51646e7887e 0x144a37ec99914c2 0x293a380c3c70796))))) (q (q (q (q (w 0x44575470b885a 0xe1a38dc7830e2f 0x112402983e30022 0x91c391472f8a82) (w 0xac4472873c8e47 0x14c0f781f3032a 0x1e0c21981de8e67 0x1cf20f1c1e30932)) (q (w 0x6bc472868d1572 0x78c0f88195034e 0x66c02987330e1e 0x10fc0c741e38a82) (w 0x5142c1870e831f 0x641e483c50966 0x10fc0c787510f2e 0x1e5c00c81e30dea))) (q (q (w 0x1e0c21d81de83c7 0x78c39786f50e2e 0x6cc3b989490336 0x66c380851b0a5e) (w 0x1c020efc3cb078e 0x66c0ef878f0a56 0xf1c214841683bf 0x1c2c3c341e38792)) (q (w 0xf240cd84998ee6 0x1bd228dc1df0b62 0x146c2d9895f0e5e 0x1c6c0ef84d50f1e) (w 0x77c26a878f0a36 0x134c3f581cc8a37 0x77c26a878f0b66 0x10cc23684ae8e2f)))) (q (q (q (w 0xf241e287170f06 0x16c424c851b0032 0x77e1e4819b03be 0x105c24cc5b10e01) (w 0x1c5e4a487968a37 0x12ba38dc19b1291 0x105c1f583c50fa2 0x1cce0cd872f8f0e)) (q (w 0x1d1621e846d1371 0x1d143c183c70e65 0x1e1a399c43d0792 0xf1c0cd85b5082e) (w 0xd6c1ae47458792 0x1e5c0ef835f0e93 0xf1c1e283688e9b 0x1cce399832b087a))) (q (q (w 0x1ccc298874d0f1d 0xb0a399c19b1292 0xd9403c42c386b6 0x8c403985c1038e) (w 0xe431887d706b6 0x77c062871b0f2e 0x1c6e399801906be 0x1a32361c2470d85)) (q (w 0x1cce00b8015001a 0x16fc0b680890da9 0x170c28385fb14fe 0x2262c181710c66) (w 0x62221c4430031 0x18d400c417182e2 0x111622280188b07 0x6231ac6370031)))))) (q (q (q (q (q (w 0x5ac00c416f82de 0x11f623e801882d7 0x62318c6310031 0x11ec00c447f88fe) (w 0xf861f0801888f7 0x6224fc49f0031 0x128c00c44a18942 0x12f625e80188947)) (q (w 0x621f1c3e30031 0xfa400c43e587ca 0x1316262801887d3 0x62224c4490031) (w 0x11d400c417782ee 0x130e261801888eb 0x6223bc4770031 0x58c00c416582ca))) (q (q (w 0x57e0af801882c7 0x620bcc1790031 0x134400c417582ea 0x131e263801889a3) (w 0x62265c4cb0031 0x133c00c44cd899a 0x129625484a48033 0x120a228c4a908a1)) (q (w 0x12a40bd44838952 0x112e254844a82f7 0x195a254c4a90c71 0x18cc28344cf80de) (w 0x94e1ef82528a0f 0x1b121efc2ad1221 0xae408b417382e6 0x18de2a28722822f)))) (q (q (q (w 0x293a2edc5db12e9 0xabc17346398bbe 0x114e172845285cf 0x12da007c2b9001d) (w 0xe643e944b78572 0x1b162ef870a8caf 0x147a391c12716bd 0x10bc4d6448b8916)) (q (w 0x147e2f18872885f 0x4523a6c5d914ad 0x119c257405780ae 0x1bd23a9c3c9078a) (w 0x1d662238443031e 0x177c1e484990c71 0x14bc3c3842d0933 0x1d861f185a48ebb))) (q (q (w 0x177c1e483c70a35 0x126629784988a37 0x1c5a1e7c443079d 0x126624c85d506ba) (w 0x1cf228dc5310a35 0x252406487970a42 0x1e3c28dc51b083a 0x1dcc1ad85d50932)) (q (w 0x111422187870dea 0x1d961e483c7083e 0x105c1b483eb1029 0x10b41e483c7078a) (w 0x1da63b285310ecf 0x1dae1f0847b098d 0x19403187690741 0xe441c7838b00ce))))) (q (q (q (q (w 0xe823b4c7730f1e 0x18c3b4877b8baa 0xe3c1c5806700ca 0x175438b47698722) (w 0x72411387870c56 0x6423a8733097e 0x1da405b83e3098e 0x1c02113c7650ed6)) (q (w 0x89c29584d50ba6 0x17444a442278f1e 0x226423a87328ed3 0xf8c1a2853f098e) (w 0x89e11387650ed6 0xfdc263c4750815 0x271c3ae80d08eff 0x1da43cb877f0e66))) (q (q (w 0x89c3b987650ed6 0x1c9c0d68594844f 0x74c3cb45958e36 0x1d4437a85d71292) (w 0xaa415982b70e7a 0x1e1a0e9c71b0e4e 0xd7c20f835b0932 0x12640e985948933)) (q (w 0x194031877a83a7 0xe441c7838b00ce 0x117c23084088933 0x11ec4118ac288c3) (w 0x14fc44c84610e66 0x1dca2cac443068a 0x74e113859503a6 0x3243cb89af0e79)))) (q (q (q (w 0xf1c20e89490186 0x1c022cac4310792 0x169c12a470189aa 0x25243cb84a30e02) (w 0x12640e9878f07c6 0x1d9c3b94255844e 0x9563c3849904aa 0xd6c37a851b0ee5)) (q (w 0x95420f84450886 0x1e3c1e483c70f0e 0x1ca12ac49903a6 0x1cca28dc5a303b6) (w 0x82c0e480790942 0xdfc1c383410a36 0xf8c221822716ba 0x1ccc23d84d08a37))) (q (q (w 0xddc03c8461026e 0xdde221822700a2 0xddc1c483fd0d35 0xf8c22182270416) (w 0x1a6c1c443fd8a36 0x169c12084a106ee 0x110c11383fd0b46 0x1c5a1bbc51b07c6)) (q (w 0x7242d185a70946 0x14ac3b983e306ee 0x1e3c12a85290a62 0x74e113849903a6) (w 0x74c3b486310f2d 0x97c12e868c83a7 0x1dcc2978748844f 0x25243cb8369068a))))))))) (q (q (q (q (q (q (q (q (w 0xcac1a28773087a 0x9560e983c7078a 0x74c1e483c70e5d 0xe2621483a086ef) (w 0xe2c033806500c6 0xe860e98391071e 0x95612a83fd86ee 0x29d2230c9b903a5)) (q (w 0x14ac38044a188ce 0x1d44044870e8a37 0x25243cb81d3031e 0x1bd425084608113) (w 0x78a044c3a10112 0xdd43c3840b07d6 0x1e5c3b98467089a 0x146c5508369095e))) (q (q (w 0xf241e583c7078a 0xcac12a878f03a6 0x72428741e387fa 0xfe41fb83270d36) (w 0x1d420e4c3470b7a 0x119c571840b0eb2 0xd1c11381c91372 0x14a4298852b0ee6)) (q (w 0x9543c781d303c6 0x77437a41e387fa 0x1cf414687870192 0x14cc3a283750366) (w 0x1e5c0a282310a46 0xf241e58aa11332 0x1c6c3b980b703a6 0xff40f1872703be)))) (q (q (q (w 0xe2c1c781d30712 0xe44031806700ca 0x111c3a9880280c7 0xe5c40e406583a6) (w 0x1a3434d870f0212 0xf1c0ef817f006e 0x10a403185c90792 0x2241a381d30f0e)) (q (w 0x63c2ca875080cf 0x5fc34680650dea 0xd1c03387270a36 0x74c3c384290112) (w 0x18e03182550f1e 0x10f4298823f06ed 0x9543c780630ee6 0x12640e983c7078a))) (q (q (w 0x1960d689c880c7 0xf241e38a390f0d 0xdfa031c0630f06 0xf8c00c406787c6) (w 0x4262c080788113 0xacc0478a85014d 0x6b42c282ed05d6 0x74e173892e831f)) (q (w 0x13420eec1490975 0x18c3fc41df87c2 0x89e03188b283c7 0x1a7a118c0630c89) (w 0x18c32c423f80c6 0x1a6031806884ab 0x192a173c0630cb5 0x18c352437580c6))))) (q (q (q (q (w 0xe26031866086ef 0xe521c5c0630c8d 0x18c350438f80c6 0xe5603188168723) (w 0x263a1cbc0631345 0x18c0ac43a180c6 0xf1603188b082b3 0x28aa1e3c06313cd)) (q (w 0x18c50e43c980c6 0xff60318a2e8797 0x5520abc06302ad 0x18c403415580c6) (w 0x118603184d6889b 0x297a24cc063140d 0x18c55d44a180c6 0x135e0318a708977))) (q (q (w 0x2ce21cec0630739 0x18c4da451b80c6 0x16560318b228a47 0x2e52322c063142d) (w 0x18c562464780c6 0x196603187dc8c97 0x22e232dc0631721 0x18c0c8466180c6)) (q (w 0x1a36031890a8323 0x214a075c06301d5 0x18c21c469f80c6 0x83e031820e8873) (w 0xea260c0630981 0x18c369403b80c6 0x18e031868e8d43 0x8fa0acc07f02b1)))) (q (q (q (w 0x1892347c3390d22 0x11f438e462581a2 0x11ec23a8abc8d4b 0xfdc23a87b88da7) (w 0x1c064798b028deb 0x22a387c6a50f45 0x1e7a045c5ff0216 0x1af42ba471790a2)) (q (w 0x196426f81e88e37 0x2f40ee41e9871e 0x188c2d385a283bb 0x187c2cf44df8946) (w 0x1440f7461f8b4a 0x1c9e2a287608c47 0x13161f484c50da1 0xe1a368c3e90031))) (q (q (w 0x5e403c472f87c6 0x1744480473382ca 0xbf425186288e7b 0xc6c0b2857c8e8b) (w 0x1d4615981658632 0x1d4e2c5817907bd 0x16142be81790641 0x2a14111458585de)) (q (w 0x1dc09885fd057a 0x96c18c831b0afa 0xccc27a40778566 0x123c3a642238342) (w 0x81416e431b885a 0x1e8c2f582f50dae 0x1e7c2b288510c0a 0x1e8a102c2a904b2)))))) (q (q (q (q (q (w 0x276c37c88510302 0x2732102c2050f3e 0x81610287550566 0x12fe2a28247097d) (w 0x1c4a27ac5451105 0x34422942438486 0x574171831c8daf 0x90e15982428eb3)) (q (w 0xfc23aec1f70df1 0xe41ae800706e6 0xfc624f862486e7 0x6b42a08b8509fd) (w 0x2432102c205126a 0x8ce27f859d0466 0x1504123818f063d 0x1e8c13f8180831f))) (q (q (w 0x90e1218755040a 0x90e12189db0df1 0x179c12c82f500ad 0x8143d182430e82) (w 0x90e0b7807880af 0x19a3b0c52f13e9 0x34c26d40678a8a 0x67c52e442b8856)) (q (w 0x1d9643f820e89b7 0x2cc30e8b970321 0x2ce0598ba48c3b 0x9ca032c2b700c9) (w 0x1e2013c029004e 0x1d9e0698b5101ae 0xaac0f88241014d 0xadc00580490c76)))) (q (q (q (w 0xe2408042ab835a 0x1da610f849a8203 0xe1606281490709 0x9640a4813f0929) (w 0x87c445849a8ed7 0x237c2898887025a 0x13541978b351242 0xacc206449b86ae)) (q (w 0x1c0c011875f081b 0x19843524773901a 0x1e8c3a5880d0e06 0x2a1a3bdc75f0ee6) (w 0x1c7447a81ab1212 0x10343bd87730f46 0x131631a84c4881b 0xd42206caed0819))) (q (q (w 0x24205840f0886 0x152c2a487608ee7 0xf4a2a5c5ef0c0a 0xf4616f88b707a2) (w 0x13421d4c0530751 0xf4e1f1816b0892 0x149e15681490a4d 0x39a3bdc6351035)) (q (w 0x1d4a0acc0e502b2 0x18d418c47538c6a 0x1d4e15682470ea6 0xc7a3c1c2cf0075) (w 0x1a723c2c63502ee 0x1c6a3c3c371075e 0x17cc20b83590cce 0x10a4433861b0b5a))))) (q (q (q (q (w 0x21c257471b891e 0x1c6c52887868f13 0x15bc1aa80730a52 0x14441ec84af0366) (w 0xa2410f85ad082e 0x17cc3e080cb110a 0x10a443385f50c36 0x6ea38dc48f0bae)) (q (w 0xebc1b880450002 0x147c24c864d0cfe 0x12bc38d825500d2 0x144403983d90a52) (w 0x105c0d9821f06aa 0x17d42f9856f0512 0x186c44280cb0b5a 0x10a42eb87c110ce))) (q (q (w 0x3fa000cb99091e 0x1cc2022c053088e 0x1cac375872512e6 0x16ac28689d886e3) (w 0xa6620a82988933 0x123c2d88499082d 0xa6614c828c882b 0xa0e2da82830831)) (q (w 0x6cc1428a0100e5 0x12bc0438154882f 0x1e2425844998962 0x50e0d781428a1b) (w 0x147e15b82b30ddd 0x175c53a80ef0dd5 0x2762077c3450852 0x324141841d0182)))) (q (q (q (w 0x10a42eb801106e2 0x3062f68001091e 0x2ec0778ae510f5 0xd7c1ff80c10042) (w 0x20a443640c189da 0x5f4286849281df 0xa0c58f8b490852 0x10a42eb83ed08da)) (q (w 0x416a82d7091e 0x158c24643718bda 0x12362af895b0a1a 0x12cc2ed80c902a9) (w 0x1a642b883dd06b2 0x9541ba83950d4e 0x16440454255891e 0x1bac35d8a750d36))) (q (q (w 0x2dc20b828d0192 0x15bc14185470ae2 0xa14288841c8117 0xa0c20a852b0532) (w 0x175c214848f0002 0xb54045869c850b 0x11a42378705050a 0x175c4ec848d08ce)) (q (w 0xb5416b848f0852 0x30439885ed0002 0x22e1af83710e56 0xf5c0648b8b0729) (w 0x1434257854902aa 0x10a42eb895b0962 0xb5416b82cf091e 0x31420b40c18002))))))) (q (q (q (q (q (q (w 0xe540648571051a 0xb5416b82cf02aa 0x1baa146c56f0506 0x514146814f01de) (w 0x123c16787210592 0x4060846f08d2 0x175c21485ed13b2 0x3ba146c08b0e4a)) (q (w 0x207a077c72102d2 0x153c07786eb0192 0xf6c1cb83950cba 0xb24247828d0966) (w 0x11bc2348705059e 0xb5c16a80c108da 0x10a42f689d90002 0x22e04587250bae))) (q (q (w 0x3be24785d71541 0x106406083eb1445 0x114406489a9040a 0x12a455682b70dde) (w 0x123c214860d0bae 0x4077835f059e 0x1b1459085b681df 0x11a4237840b07d6)) (q (w 0x183c16a80c108ce 0x10a424780010506 0xacc07742058bae 0xd8425740ef955a) (w 0x5f6214817d090e 0x105428485110531 0xa0c16a82d70926 0xdf420e8283891e)))) (q (q (q (w 0x147c146c48f0192 0x3bc21485d71542 0x123c00082cf0116 0x288a045c08b155a) (w 0xd7c06083eb08a2 0x4064828d0832 0x175c214848f1542 0x240c3ba825481df)) (q (w 0xb3c247828302aa 0x18120aac2d505ae 0x1e212ac3d90a92 0x51408e8105038e) (w 0x15bc03982550966 0xd545b98b0c84ab 0xb5c05b82548507 0xa0c23485ed05aa))) (q (q (w 0x143423386e900f6 0x1bcc0008aa102aa 0x175c214848f01de 0x1bfc1f583a484ab) (w 0x95420a82850b6e 0x1bcc0aa850d08ce 0x123c55085ed049e 0x10a407780010bae)) (q (w 0x114410240ef8116 0x123c55080ef06be 0x5f41b840ef8bae 0x1b7a0aac48f08da) (w 0x23c420e81b306aa 0x3bc0aa86f90192 0x10a42478aa10ade 0x1b12077c08b0bae))))) (q (q (q (q (w 0x9bc52581e9078e 0x284c472819d032e 0x93c060846f08d2 0x175c2478aa10bda) (w 0xae443640c18116 0x1d54389816902ab 0xb3c16480c106e2 0xbe2060c0ef0002)) (q (w 0xddc33680bf0142 0x9bc44680250a92 0x1264237846904da 0x37406083ff1542) (w 0xb54045824f01de 0x123c00082cf05ae 0x166a050c5d70852 0x93c10740bf87c6))) (q (q (w 0x44608882bc82fb 0x18d4123823303d9 0x65450987190a82 0x22342ae824f04da) (w 0x1c220f4c2b90c1a 0x7a605081e90f06 0x15cc391808502ad 0x245c40783050c2e)) (q (w 0x17b4042c5d7059e 0x18d44378708840b 0x81438482b502ee 0x7a438280dd0142) (w 0x816224894e83d3 0x10c42ee8b010e11 0x8ce0f486e90192 0xa41b1807f03c5)))) (q (q (q (w 0x248442180e701ca 0x175c1f688c70172 0x223203fc4310192 0x39e1ab83390762) (w 0x28143b0852b0679 0x107420d86130b62 0x277c38c40e781ce 0x281422185290a56)) (q (w 0x10741b586130e1a 0x2e0c3f7871883c7 0x78c5a182558886 0x1c4c12780e3010e) (w 0x6ec07383cb032a 0x1a4c057863f0cf6 0x56405a81830d5e 0xb5c16a807f13d6))) (q (q (w 0x8cc382852511e2 0x7a437480c90862 0x1c32071c5d70142 0x38c074804304aa) (w 0x65403f8713049e 0x27ac0ac80b50796 0xb5c16a80a10862 0x1c1447881830a4a)) (q (w 0x7a437480c90466 0x38e31a84b880ff 0x1c14127807f04d9 0x21d4253407f8466) (w 0xc742bc83e9099a 0x18d423e81710eb2 0x39c49e857c81cf 0x129a073c47d02e2)))))) (q (q (q (q (q (w 0xe641f084cd0282 0x110c1f184d08283 0x60e1f4857882b3 0x133426583e3089d) (w 0x8f411d82308377 0x7a61f2807883c7 0x642119c46d0ec9 0xfe419340b38166)) (q (w 0x25cc008842a84ab 0x58c03c428380a6 0xa8c007428582ea 0xa3622f84a4801f) (w 0xe00182df02a9 0xa66027858b062d 0xac418784b703d6 0x45c09980f88547))) (q (q (w 0xa8c0e286490562 0x174c3b640038006 0x45e21683570a5e 0xc1ef86e3096d) (w 0xa8e2a087308007 0x18603083c10281 0x754027858b0535 0x3d20a0c0030562)) (q (w 0xad615888390c92 0x1df207ec83901f9 0xaf635b878110a2 0xaf216ac0d30569) (w 0xaf216bc003034e 0xb5416b86a3035e 0x111407f42bd8006 0x21443d342d782ee)))) (q (q (q (w 0x6bc158831b05f3 0x2812187c00f0006 0x15da193c76d0ed2 0x18f43da4339843e) (w 0xc0d786b7061e 0xc6c39a430f801e 0x1adc16b830f0e5a 0xaf400182b10356)) (q (w 0xac418d430f801e 0x1b442c5433d801e 0xd8e0bb87850c6a 0xb5e158833d05ad) (w 0xb5c36381a705f1 0xc3c16a82bd0006 0x1ed431e873485af 0xc0d381a50d6e))) (q (q (w 0x1adc35a42f9801e 0xb5418782d705f2 0x1840b942d5857a 0x18d42c585cf07d2) (w 0x1e8c18d81770f0a 0x3c158879b0d6e 0x18b2030c00303ce 0x1e1407f858b098a)) (q (w 0x1e8c3cd831b02ee 0xb54030802f0d6e 0x79c00782b1057a 0xac407e402f8006) (w 0xbe2a2802e80c3 0xc5a07ec2e90d9d 0x3542be81f3052a 0x20dc32482b1056a))))) (q (q (q (q (w 0x74418b402f805e 0xac40e286490006 0x112c3a9417385be 0x5cc01783ff0c6e) (w 0x162c1f484d083a3 0x1e1431a84a708be 0x15f40bb86b706c6 0x7440b982b101fa)) (q (w 0x1c3418d83cc83cf 0xc4411b42b58e2a 0x74c2c680ff0c92 0xac407e857d03e6) (w 0xc0c681d102e6 0x18dc35b82b481fb 0x5cc0078003032a 0x3fc0b4802f03ce))) (q (q (w 0x1afa007c1d10562 0x3fc0b4800f035e 0x18406982b10006 0xa62007c0fd03a2) (w 0x794158814101da 0xa6a001c003001e 0x16642d380d505e6 0x2b2007c2b10382)) (q (w 0x76c09f813b0b7a 0x34c13282b10b4e 0x1865408776805f 0x7b4076c1c500f1) (w 0x13c158802f0276 0x16ec0878700805f 0x2074017883b160a 0x34c132804f0562)))) (q (q (q (w 0x1e04001874f00c2 0x3c351826515fa 0x1e2017c04f0092 0x18440e813b05e2) (w 0x1e0401781d50536 0x1a8c13280d315fa 0x1d3c1588049009e 0x133a017c00f0006)) (q (w 0x7cc0e280790d16 0x207407a81310b4e 0x14a401785d30562 0x14ac3be80d304ca) (w 0x17a43c040fd8a5e 0xc3a780fd00c2 0x1c32030c52f0562 0x169c12080d51326))) (q (q (w 0x18407ec6a30c76 0x14bc295877d001e 0x3f2030c2b10a52 0x1e0207ec2b1001e) (w 0xec433c8a671522 0x224c0138251013e 0x67c0ff84db04da 0x1df415880d5013f)) (q (w 0xc3a7806101fa 0x3c40518808821f 0x2ac42a687810b7a 0x2a4c351826315fa) (w 0x1e40e281ed03e6 0x37407e810f0b4e 0x28e001874f0562 0x1a8c0d785050ef9)))))))) (q (q (q (q (q (q (w 0x13c12481f50316 0x7c2051c2b10146 0x1a8a078c1c1034a 0x3c615880f10f2a) (w 0x3c402488310d45 0xac4051872504b2 0x3c63e58a308147 0x28c3fa806114d9)) (q (w 0x2bf2051c0f10e4a 0x2ae438640f184c6 0x1d3c1ff8a810f02 0x179c26740fd8006) (w 0xc14164829f160a 0x207407a81450262 0x1d3c15880fd0eee 0x28c06982650006))) (q (q (w 0x1fd401740fd8ba6 0x184158809f0efa 0x1d3c05180fd01a6 0x3cc420402f8006) (w 0x1c940328809052e 0x13c57e8781005e 0xc3a780dd01fa 0x1e2017c0a304ca)) (q (w 0x3d2030c10d0a9a 0x34c158868b099e 0x187204fc5d3009e 0x16f414f40f3886e) (w 0x18403c80ad05e6 0x34c15880618a9a 0x18204fc265013e 0x3c4363406184ca)))) (q (q (q (w 0x1e6a056c049009e 0x2d5c36340f19502 0x21e45a8899300f2 0x3f638a82b10a9a) (w 0x1cb42238b110ef1 0x37427688090e52 0x43600187570f56 0x43e3948a6d0e59)) (q (w 0x14c429583a90ef1 0x24b2086c10d021e 0x1504047410f8a82 0x69c272851900f2) (w 0x35408786c70382 0x1e9c078887901fa 0xac43d58715021a 0x362078c0030eae))) (q (q (w 0x197a04bca8d012e 0x6bc02482b10492 0x894149899281b3 0x1724158863b069e) (w 0x43615884c881fb 0x2bf438a854101f9 0x1b1a06cc0d901e2 0xd6c27080d9013e)) (q (w 0x69c0568a9681b3 0x36400982630382 0x4e07885e70562 0xa7c33784fb0c3d) (w 0x2a54069806d0492 0x16a41bd86c715fa 0xac42a188590692 0x14c2158011012a))))) (q (q (q (q (w 0x1b1a04ac0f10bce 0x2bf42e482650286 0x21640088095074e 0x4c02985430856) (w 0x432009c0f10562 0x1c540fa81f1044a 0x441d3826d032a 0x98c299872d0d8e)) (q (w 0x1724126825904ca 0x25602980f10562 0x1a1c1d380110291 0x3c4158809515fa) (w 0x1cb412687ee812b 0x36600987a704b2 0x3c457e806d058d 0x9b44c184aa81fb))) (q (q (w 0x1e9c3bc80dd03fe 0x2834396810f8026 0x6c2d381f5032a 0x4c6027806d0562) (w 0x13c15882490315 0x1b1a0a0c0f115fa 0x5ce07882b10bd2 0x5040b980090261)) (q (w 0x36407e80f115fa 0x1640864095812a 0x27c3638715006a 0x7140e081e103ae) (w 0x1660cf810e806b 0x151400d87950e5a 0x25400987a7018a 0x3c413182dc81b3)))) (q (q (q (w 0x36436340fd8562 0x31401a853701fa 0xac407885e7012a 0x25634580f0806b) (w 0x25433b82b10cd5 0x3c457e806d006a 0x4c02c87a681b3 0x4c13e872c8027)) (q (w 0x19dc0a482b101b2 0xd404a83230036 0xa4c4c987148027 0x71404a83230026) (w 0x189a009c0350562 0x163c2cb85870b8a 0x7ac2f38249152e 0x14dc056867703e2))) (q (q (w 0x3c42f382b10026 0x70416e4013806a 0x3c4158801304c6 0x6e5a887048027) (w 0xbc415882f300f2 0x3d4029844a806b 0xfe406b405981f2 0x6c4c980790d92)) (q (w 0x16204ac2b10e0a 0x1c1404a86950562 0xd441e829b038a 0x179c55840358562) (w 0xac406e88090e6a 0x179c59f873480b3 0x28ec27040958e56 0x2b62ea835b0e4a)))))) (q (q (q (q (q (w 0x6bc04b80ed03e1 0x10ac42c80110d92 0xac405680530a86 0x35406980c30026) (w 0x35402c8078812f 0x1cac0098421012e 0x14b424d4059806a 0xa4434382c70146)) (q (w 0x175406a80d30562 0x4c21080970e62 0x19ba051c735006a 0x1c94019c3a70066) (w 0xb1c008852b0936 0x1cc42ea80d50562 0x108404b88090e6a 0x37401a872b0026))) (q (q (w 0x22fc364805900de 0x30c04a80d30562 0x28a02cc0350026 0x25c4048059052a) (w 0x1cac210803501ba 0x1f8c57e40598026 0x2b9a04ac5e70b0e 0x13c19381eb0a92)) (q (w 0x1224248809500f6 0x6cc502841d0ade 0xb1c2d388df06ae 0x35406182b10e4a) (w 0x14a43068731006a 0x151400984290baa 0x1b240e0809080f7 0xac4223804b070e)))) (q (q (q (w 0x9240f9404b809e 0x12c39288df0366 0xd406982b10022 0x13c398801300b2) (w 0xd406a82c70097 0xa3404a409180f6 0x1240168229081e 0x71445f85cb0d92)) (q (w 0x24403c858715fa 0x34c15885e700f6 0xb602c803501aa 0x71415885a703e5) (w 0x1b2418d843480b3 0x14c024835b0e4a 0x16600982b100b2 0x139c18d85450e49))) (q (q (w 0x16413082f100f7 0xd406a80d30562 0x166009802d0e6a 0x186413082c900f5) (w 0x30c15884190b5a 0x123c21485d5006a 0xb6009802d0e6a 0x13c016804b0929)) (q (w 0x354158805900f2 0x18ec364402d806a 0x12e15885a7001e 0x34c06a802d0a82) (w 0xac400d402d806a 0x14c224872e8037 0x3c03086c8806b 0x6c27682b10546))))) (q (q (q (w 0x354151804a8037 0x6e276801b01a6 0x12c06a816301e9 0x13b401682b10546) (w 0x2600d80490012 0x15fa00dc3891485 0x7aa025c5cb0b7a 0x5d403c81c50b4e)) (q (w 0xb42228a6501fe 0x28d455840598562 0x34c00580590cee 0x3fc0ba807901f6) (w 0xac4016844514ca 0x2bf442887348017 0x5d400586c904c6 0xac407d80ff01a6))) (q (q (w 0xb422280090e62 0x2a5429b8b6a8017 0x1660e282b10bce 0x1cd400488510e61) (w 0x166005804900b2 0x1e406a816301f1 0xac4005804f00b2 0x18c2005c02d088a)) (w 0x2c4048735005a 0x2cc00901ba 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,572010484828979255),(1,12953510041),(2,1153051262348558529),(3,15638241382),(4,8449433043457098129460),(5,7859137233098392477748),(6,128657491853445),(7,1044961019913592985),(8,1630311),(9,12282175574),(10,128657491853459),(11,128657491853475),(12,9445732883617782431840),(13,38085074460002242498494494),(15,124806248095906),(16,15369789542),(17,5704785945),(19,4630945797),(21,972894630923640985),(22,6752319063029772197940),(23,900820541056540744),(24,125358554259597),(25,60755828175046304563601541),(26,1044945627757355104),(27,15772442726),(28,17114718310),(29,35738289102901),(30,9076870068534930620518),(31,1148524020201029785),(32,3246955748884884955141),(34,959377233897848985),(37,950363987261989008),(42,8560190076241860485272),(43,140751716917332),(44,9482450711584833019956),(45,9224480051020600803506),(46,12953501750),(49,217710416633932),(50,125906229338259),(51,972888033719779424),(52,222654191878160),(53,124258102992998),(56,9076870068534930358374),(57,1071984267951915110),(59,140750441922741),(60,11678236816),(63,85770430505015),(65,9076870065234516426854),(66,4686022486657685970968),(68,9445732883617312669792),(69,572010484828921908),(71,1044936279761125521),(73,77378373754333815217905815),(78,1153061705292906649),(79,100615582802023),(80,69825498636343),(83,819750800901554279),(84,1153061708849668198),(89,696373),(91,15638012006),(93,128108474212454),(94,16577388646),(95,9445804952208547586144),(96,954832946501181495),(98,1908838),(103,9408884418821112406119),(104,17114783846),(109,12215083159),(113,106115624075360),(115,1144031416293761120),(117,3579064702804546494484),(119,684616968858951735),(121,5704851509),(128,4649079464413601824814),(129,9076653868811761893542),(132,140203772854416),(136,120409275318431),(137,1794195),(138,1153061708849725596),(139,463918595274227734),(153,824254399589310608),(154,77380661200134150908846116),(156,135252883726493),(159,9076626847213796245663),(161,125909249630341),(164,12282290278),(170,106115624075417),(171,3541982045879048273936),(172,9445723874768790487136),(175,88521357631584),(176,1031445275242733732),(178,1153027620231118944),(181,88521223381088),(183,88521223315552),(184,106113677893728),(186,88520954880096),(187,106113677860960),(188,106113677795424),(189,5940563246247708852321),(190,5704704053),(191,15235047526),(192,140199946887193),(193,114911918678112),(195,130307899932826),(196,753741),(197,1044936280432205960),(199,633902377584593215012514037863),(200,3244117),(205,974901),(209,454892702778204165),(221,77379443800613471214829664),(222,396351403905458196),(225,17114095718),(227,11745419366),(228,8560248632933829091430),(229,100616522457190),(230,1031448573777617060),(231,140203773485158),(238,130857253134438),(239,9445723876418326364256),(241,217707664777246),(244,941362834717261920),(251,140201960153113),(258,905324690909896800),(260,1482915),(261,16040452198),(263,5704687666),(264,827484),(265,4362526767),(269,1031441426146426982),(273,468429893161000965),(275,4648863263041232551952),(278,9224425985282399314074),(279,16040419490),(280,217706389553168),(281,6510256181),(282,1144045712696664167),(287,217710416576588),(289,783714856452989024),(297,1153052361860161737),(298,117112149655684),(312,15704875175),(314,15369429173),(320,1148545463496335462),(321,1031441426146582681),(322,95668317397088),(323,34088551759894),(327,7248552021),(333,855785096552431766),(336,1062975420436652134),(338,1071984266945257574),(339,1071967224515027046),(341,8560320674031970852967),(353,9445881511201042055270),(355,1148518520897871974),(364,110513872101478),(371,215507366297616),(387,1062975419899781222),(401,108312768168068),(402,109412279795844),(403,171521921191283753743001431220664599232528),(404,125909316288644),(408,396351403905458184),(412,1648386740300103719),(413,1004359347591618633),(417,1044961021390299300),(424,1026932878649892996),(425,105558821044277),(428,179227241021511),(429,1638599),(430,140203102093414),(434,1153061709117907046),(435,8187682853),(441,9445881513402011557990),(442,224853215133712),(443,224307486343244),(444,3984965150914137309189),(448,8560113499103262998630),(449,129757741351014),(450,135255702298726),(452,216061149134924),(453,220459195646028),(454,4362280977),(455,222658218901580),(456,3911142140323983687756),(457,1107986675685179536),(458,3911115109377417396240),(462,405365752267677726),(463,120407396073604),(464,1783495275789672464),(467,110514207752337),(470,240188176235921611682650202128),(474,106114617524378),(475,1153052362061488304),(476,8412688192243150037129),(481,26642653209),(482,4648867771588662247440),(484,32040113293503725050454064),(485,16019964363487499526471684),(487,8449568162992670687328),(488,75564984997889723868692637),(489,9445723868168767873120),(495,140750441865376),(496,14027432032),(497,14027399264),(500,14026940512),(503,50033685340228),(504,9445881521097921052768),(509,1126035161941237907),(510,217711490449505),(513,9076829499850306502758),(514,3247018808627530489881),(518,17047134334),(521,1108016365384810598),(531,864740062427349017),(533,1031424930250555494),(535,77380660758732454326886425),(540,27381416033),(544,1144024266716463193),(545,119311307448416),(546,119311307055200),(548,119310501748832),(550,1842025578270933025),(552,119310434631777),(553,17114775745),(560,3726688208735562776580),(562,999920078253867162),(565,9224403478281526370406),(570,121510733455456),(571,121510732996704),(573,121510330736736),(574,121510330343520),(575,121509793472608),(577,995415378645057633),(578,121501739647029),(581,7379400247656848228374),(587,954846692409614360),(589,2555875795345253617333719280558153),(590,1157531219925573796),(591,140202699612256),(592,432381302516465688),(593,140202699120736),(594,122610177523809),(605,3579073716051920740398),(606,122610378874976),(607,77379406898120326785867969),(608,572009935610241108),(609,141302076547168),(611,986407079945846880),(613,9445732885817342558304),(614,9445732885816805687392),(616,9445723876418527690848),(619,3911146642273403936823),(620,486444290798067732),(622,334876401246361393144481874364579447382084),(623,77380661339771582109180000),(624,125907370434662),(627,855784546460967014),(628,855784546662498406),(631,1153051260469248145),(634,1153061706299678895),(635,486444290798067748),(642,6913040437),(643,140202632290479),(645,138004682694758),(647,1108016365787439206),(652,124256559333539),(653,3542202739855123136536),(654,1108014716520284262),(656,140201021595750),(657,1783461189653897241),(658,34088551882774),(659,12953509990),(665,140202900643942),(666,69218862391245859177250918),(667,9076626847212990832787),(668,7416419871233148133478),(669,1148553160077729894),(670,729663412841750553),(677,531483586814730313),(678,101167352111254),(682,9445881521099733450896),(683,12214337590),(684,1071984267951890534),(687,7181475932),(698,1648378493627318318),(699,1648386740300103726),(700,12953575568),(702,12953460894),(703,9076653868811560362128),(705,141304358510688),(706,9445881489759961284704),(707,140200551833744),(713,120407396147332),(714,1765446791144415257),(716,8560320675683251912867),(720,7248552027),(723,1450142),(737,106114550341789),(752,3800421132487614578713),(754,116010624786578),(768,140200686059680),(772,486445941139406884),(776,139653278580789),(784,35737819144217),(785,8560194570494498078865),(786,1153061709118423142),(789,1153061708313116862),(792,17249067104),(794,17248559200),(795,110513871962265),(796,3800452665933491224649),(797,8560320675682781962373),(798,56631627423797),(800,218255339962372),(801,3691421731),(802,38387305887873854989656080),(803,69825431552084),(805,454910294695854096),(807,990909026882699396),(808,3252489),(809,3350793),(810,463924643527991334),(811,8634121187518869840077),(812,3911115109376611991556),(813,27381309530),(816,53330676473881),(817,15369412761),(818,3099206139966084235268),(819,3252551),(820,117112149835957),(823,905324691849511070),(824,70126147132839679772483746),(825,125357748953229),(826,3350807),(827,108312969625746),(830,3252519),(832,3350823),(834,1126029112211030179),(835,9408744802284324929702),(837,140200014717075),(838,217710550851674),(839,32039855012065095822385156),(840,3252549),(843,396345906414428165),(845,1053962173867958469),(847,69825498357785),(848,69825498456113),(850,1144035815682195552),(852,99516003303448),(855,1842001386934575125),(856,9445777926760882086064),(857,1031440325292736658),(858,1144003375592931454),(860,1026909785281298532),(861,990909029500002437),(863,89070912028804),(865,17181450393),(866,463922444504809545),(868,810737003167514676),(869,75564985024911871522898077),(870,954852191243370580),(873,9371999953267587006560),(874,1126006021661343888),(875,17114341478),(876,8449626716386238865554),(877,572010483352510489),(878,130855172620390),(880,4685869359322553049113),(881,106114751668377),(882,1153061709118160998),(883,477434891177730073),(888,729666712316706840),(890,8449595192838920413280),(891,12349513861),(894,119687567288489461315674144),(896,8560320698775345209508),(901,4353895523839958990921),(903,1144035809843478612),(904,128657491853468),(907,125358553686100),(915,1153051260469248096),(921,106114550341728),(924,1031441426146336871),(926,8523595838),(927,1108014716319080626),(930,77380661420849018107584608),(932,140203102109798),(934,455617247499204227614418591817),(936,1153027620231094368),(937,12953509984),(942,1148534463413256257),(944,4353927053985891147849),(945,1053962173800874068),(947,63475394755841556644831379),(949,9076626847213997326438),(950,292185285143085369019565654038),(951,10469777497),(952,117108324352147),(953,68916889244808478203207776),(957,1071986469257093216),(959,120411020501088),(961,69823350890549),(968,3556974597),(970,12282404997),(988,8449599696438547857609),(990,10201342041),(992,3468384250457521315862),(1002,1153027619291373721),(1004,16577446042),(1005,1941626),(1007,3691421716),(1008,9445795941157780619409),(1010,53330676531225),(1011,9445732870418139185206),(1012,1044936279761035409),(1013,11073396786),(1016,138004079018197),(1017,1941725),(1018,128106527227976),(1021,1153027620230914201),(1022,11073413173),(1025,120960776315027),(1026,13423018073),(1028,1026937271796375576),(1031,69823350890544),(1036,1049449226176331828),(1042,71335183677958597983772873),(1044,101715093749812),(1045,124809067012292),(1046,120960977666261),(1047,125906430894243),(1059,56631627382837),(1061,17114259626),(1064,1040485),(1069,9408947493956786569394),(1072,4353827965996116385811),(1073,124809335472341),(1077,29139474128901),(1078,106115624272032),(1079,140750441873568),(1080,9408708773487305965718),(1083,1062977070777671843),(1086,8560149538896942063752),(1087,753715),(1094,1040492),(1097,59380540940324),(1098,292180448849484069200078495783),(1100,129208187396292),(1102,1031424381300129846),(1106,9445881521099734106305),(1108,1044961022799683717),(1110,8449599696438547857613),(1114,1153027620230865041),(1115,137451906982042),(1117,59380608049188),(1122,1153051262549885121),(1125,1482905),(1127,486445391383535689),(1128,1148553157863170223),(1129,125907034874034),(1130,1062975421309100233),(1134,531485236082286662),(1135,463926292795432998),(1136,391847256133091353),(1138,3691421732),(1141,9261121310098747441318),(1143,124809335447748),(1144,30240126844950),(1146,1482916),(1147,4538430527368699109414),(1150,5571448183400665071686),(1152,69826907979838),(1154,6174449684),(1162,1040476),(1163,69825834000446),(1165,6174449700),(1167,9113547357509070930072),(1168,4353827965997123420182),(1169,553993337607725124),(1170,50583441154116),(1171,15772459172),(1173,4353679326865300561939),(1174,1044961021926809733),(1176,1153049061915754607),(1178,1941631),(1179,34088551882790),(1181,3099291715506031206418),(1183,35667370430758769427734575),(1184,1031441426146427033),(1186,38387305910397901178519568),(1187,46732935602201),(1189,1153061708850094270),(1194,5608382211641445982232),(1195,10201276501),(1200,67077457846357),(1201,8818075149170713051174),(1202,130300315967573),(1215,1053962173263904832),(1216,1053962173263806516),(1219,12282405028),(1220,6789217030038277103708),(1221,1108014716117729458),(1227,572024230804463647),(1230,12953510069),(1231,9445804950007443751057),(1232,137451705639082),(1234,100067638698036),(1237,51682885672982),(1240,1148524020133961894),(1243,414379549934166035),(1245,1157550457016320096),(1247,137451906982058),(1250,8523620437),(1255,572022030103961662),(1256,4501537032622733451283),(1258,745557),(1259,32644834507276465109377092),(1264,216057726263300),(1266,129203757678755),(1270,3579082729847171317777),(1273,53330676473887),(1275,31435318297265438485389329),(1276,959382182841319577),(1277,15369511093),(1278,120960776315059),(1282,33249297426088779860983830),(1289,6778445877),(1290,65289853518031260963217586),(1292,1031445275444158665),(1293,1004350551364132889),(1295,6778789965),(1299,6980149316),(1300,1126004372393885847),(1305,794715),(1308,51682885673030),(1312,118761551708282),(1317,107),(1318,29140413898787),(1322,11953940565911115702281),(1325,125907034874022),(1332,3556974611),(1333,827445),(1334,6980149301),(1335,876645),(1337,1062975421309165769),(1340,7084364974254185283648),(1341,8227927965295285297234),(1344,116556756066369),(1345,1067478470241067140),(1346,12349513891),(1348,9445777915215808602288),(1351,572024229798092847),(1352,8523522113),(1354,1148519072331612335),(1358,974956),(1360,69826908110942),(1363,864790645331607616),(1366,1507509),(1367,1107991623554752678),(1368,135252279746735),(1369,70125077064031577861980292),(1374,1144042962843959422),(1377,125909249663177),(1379,1031449123533430937),(1380,1062977070777917636),(1383,391847256133115929),(1386,35666558697448435058401305),(1387,129205569732783),(1388,995412078766850101),(1389,120960574849107),(1393,12953493682),(1398,1499317),(1399,1482789),(1400,653663776060946523738429652996),(1401,140202900865207),(1402,6913040420),(1403,1053962173263970376),(1405,1053968221517553861),(1406,1148518522240049296),(1408,1581237),(1412,140200014823574),(1413,31435502800738821360656454),(1414,990909030104375495),(1415,67076987985997),(1416,6778593333),(1417,1053962173263577112),(1422,619044377030187124733630783666),(1427,7986749525),(1429,314473646569893875051563532364),(1434,463922444504834121),(1435,1992455546986249207812),(1441,900805694293991495),(1457,125357748199527),(1459,8449581680390435315910),(1460,1053968221651796181),(1462,35666780062882019517390879),(1463,1130529415317094613),(1469,7822320263809011974215),(1470,1031445275444158597),(1476,4353850486194484994118),(1478,1108009767845642418),(1483,218256615030788),(1487,463926292661215281),(1488,1153052360450842800),(1489,101165270728728)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2480437 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x189c31484a30211 0xb457e85870b8a 0x2c40487350bce 0x16602c800901ba) (w 0x108c1ab88fd01e9 0x26401883a70e4a 0x169c1f480110bbe 0x1cac1f682b1058e)) (q (w 0x2c40487350026 0x13c036800901ba 0x26016805902ea 0x172414d853b0265) (w 0x2f41588afd0b0e 0xd6c041400b8292 0xc62a28034805b 0x168c2d285530469))) (q (q (w 0x18d4399831e806b 0xde01b898a80b3 0x2d9a030c6310dc9 0x110c1e7807b8022) (w 0x13940e6408387c6 0xaa42f282788123 0x23a04ac3f904b2 0x52429b83930806)) (q (w 0x23e15880bd000e 0x29a459b82511499 0x2b2439f8afa812f 0x2662a085bd07ee) (w 0x144c28b821f0371 0x88410c83028147 0x1862fd8060815b 0xc7206ac0ad0aed)))) (q (q (q (w 0x18d439340d78afa 0x170c11583d081b3 0xc62076c9bf062a 0x18d40b240938126) (w 0x24e319809281e3 0x3ee31a81770641 0x22d43fd81090b39 0x33e31980cf048e)) (q (w 0x240424481830999 0x95c49540fd8592 0x17bc2f8823e8213 0x18c406282c2821b) (w 0x3d40618524821f 0x4c6011880881eb 0xa2a01dc3010075 0x110c37a4141859a))) (q (q (w 0x59631883d282c7 0x132c26884a303d1 0x4f425241738e66 0x3c20bac463027b) (w 0x99c34241c18af2 0x114420841cd8bfa 0x74e0d988f083a3 0x1c7c045c08b0e59)) (q (w 0xb7c13086ca83ab 0x1d02076c2ad01da 0x1bea060c79b0182 0x69c04840ef81de) (w 0x2f4153802c8123 0x90a016c17f0396 0x674136417f82be 0x18145cb85af03af))))) (q (q (q (q (w 0x88449f41db8d1a 0x14c42b284f083c3 0x4b438541e589aa 0x19fc1fa80690836) (w 0x144c10f80a3166e 0x4020f3c5d306ae 0x159442885a11496 0x52c0a982e68203)) (q (w 0x7ae22a84b283d3 0x7c635e83a10aed 0x4060f2832d0201 0x7d622e8459095d) (w 0x6160c289e10371 0x7fe22d8457095d 0x7d60fa85ef0711 0x16dc0ff8a4b0711))) (q (q (w 0x7d428a8333030a 0xcb4080851306c2 0x174c29884d503ca 0x7ac25a4185887a) (w 0x52c0a9823083d7 0x1a04525837703d6 0xd8419681850cfa 0x79426a81010a26)) (q (w 0x52e2e98531087a 0x22ec25d81990371 0x19ec0f481eb0aca 0x144c28a83610296) (w 0x14c42e9843d0202 0x4060f2832d09aa 0x8ec26a81e10605 0x4062e985310202)))) (q (q (q (w 0x88a0a5c0090dd5 0x4c37d41858a62 0x284c015872c8373 0x1bec3cd8743088a) (w 0x964081402b8372 0x6cc31e81810e5a 0x1354313856f0a2a 0x179c0c041038c62)) (q (w 0x174c29885fb0206 0x1eaa081c2c90202 0xc14015810310a2 0xc22015c10106be) (w 0x79a015c02b173e 0xc2411e8af50332 0x61446f842d0a62 0xe52015c4d50056))) (q (q (w 0x18e420e83f3018e 0x21c07440c786ae 0x272021c04306de 0x8c375409d8572) (w 0x22920c2c72b0207 0x11c423041b98bf6 0x10c439640b18162 0x626237818883cb)) (q (w 0x28cc0f3c2130976 0x158451984d683d7 0x620fac28f0ace 0x11541ce4019850a) (w 0x245418289970ace 0x17b4446873d101e 0x6120ffc5d7059e 0xe720c2c4490886)))))) (q (q (q (q (q (w 0x8661828309059a 0x4a409289ab08e5 0x1c140b28734843f 0x1bac10f839d101e) (w 0xe2c35682190b2a 0x292c39681eb0712 0x59623387210426 0x159439888191049)) (q (w 0x116439586050aba 0x5fa10fc46713aa 0xf8c31884d109ea 0x1cd439081eb030a) (w 0x59423887050c8e 0x7ac0c28467043e 0x4401841658e42 0x18c42ca83730dd6))) (q (q (w 0x17c439883890432 0x1cd42ae85650ace 0x59448a860b0c0e 0x1c8452581eb0426) (w 0x16b444a865482cb 0xd5c21685d70b56 0x86404389f6830b 0x18145c48567072a)) (q (w 0x14bc1ab81850c0e 0x1cd42fd86310dca 0x84c16482cf059a 0x1c9421685d71496) (w 0x1c8439681eb02ca 0x4a409287c0810f 0x6043708734830b 0x21c18281850942)))) (q (q (q (w 0x7ac0b28725085a 0x21e13f87210e5a 0xc7a0b2c49116d9 0x23da0bbc1770b06) (w 0xae40bb421f8ba6 0x62e0c580a682ef 0x88637d80230f35 0xc92111c0230dfd)) (q (w 0x89600b800d002a 0xda2114c24b0b3d 0x442115c36f14aa 0xf8c00c411185c6) (w 0x8d62e988dc8033 0x19a11bc4550721 0x107c40280110f7a 0x90e1a2880480cf))) (q (q (w 0x94658984790dd1 0x255424b824300cd 0x167a033c8510dfe 0x1ee2121c24907d2) (w 0x19d432d42578886 0x2e2416980a5019a 0xd5c39e8639083a 0x1bec1ad84e10982)) (q (w 0xffc04c82570de6 0x17443038467092e 0x157442886ff0bda 0x98413f8067111a) (w 0x19c04286ec80cf 0xb4448b40678bda 0xc22042c5ed151e 0x17b43508439089a))))) (q (q (q (q (w 0x152455040a5810a 0xc240a984ad0c8a 0x33623785d10606 0x2c3a033c0a500cd) (w 0x8d20a9c3351246 0x16143a8426586ae 0x4d40ca86228517 0x19c37741358a8a)) (q (w 0x216c09e862e851b 0xa2e2c1828a827b 0x1d3a148c0570e55 0xa4e242870907a6) (w 0xa5637480c90e29 0x1cda0f2c1e50dd5 0x7f40c942978026 0x6a0c9c4eb037e))) (q (q (w 0x76a0dfc51b025e 0x65c05786af0cb6 0x93c1368a3304de 0x3b42dc813883fb) (w 0x1574564825681db 0xd1448a888d08ce 0x159c5cb810c8273 0xeec1df8408821b)) (q (w 0x88e111875a84af 0x54006853d0de1 0x56111879e801b 0x1cdc3a080230dd9) (w 0x3600b800c8447 0x1eaa01ac035063d 0xcc54142998bda 0xce03684ef074e)))) (q (q (q (w 0x7ca036c3e71261 0x8c3bb418b8316 0x62426b41f38de6 0xa8e33b84fc8537) (w 0x502153c0130e85 0x5e443740cb8196 0x93c2ab41418af2 0x10c43d5417985fe)) (q (w 0x442b58306856b 0x2d9c0b18899157a 0x110c1f1853f068a 0x110c3528410857b) (w 0xb1e05e83848587 0xb0c0e486a50815 0xcac42341c98886 0x110c1f1801106fe))) (q (q (w 0x15140e482bd0f6a 0x1f7c3a9874a8393 0xb3e58887808587 0x45c23542d18392) (w 0x26423e87f10f56 0x1d2c04b82610e3a 0xf2a08bc6210256 0x11aa16ac2270c86)) (q (w 0xfdc2d582990caa 0x1b4c00686050fe2 0x25c2ae856b0ad2 0xb5431081170e96) (w 0x8f411d83050082 0x1e0415a80dd0612 0x10616887b50392 0x1504156805500b1))))))) (q (q (q (q (q (q (w 0x39c38e4055848e 0x106020875f01cf 0xb0a08bc3e10d61 0x1e8c011875f0172) (w 0x4341fe40418082 0x7260ed8a4b172e 0x76e5258b970df9 0x29a434b8a330391)) (q (w 0x1cd2020c2b50082 0x1060208299881a 0xad617f84850e1d 0xa62161c0230e1d) (w 0xa66161875f056a 0x1d2c02ac2df00a9 0x103439a80b90fbe 0x8c3af80dd06be))) (q (q (w 0xb641568034856b 0x1cd44a3874b048e 0x1e0420683e30a7e 0x18d40208145056a) (w 0x1e8a01ac0230ebe 0x2aca073c03501ce 0x1f7c0ca80df03a6 0x24b439a82bb11ca)) (q (w 0x39c38e840d0a82 0x1e8c15e804104fe 0xc9a073c0dd006a 0xd5c2a5836d01c2) (w 0x1eac1ad84e10a5e 0x66c0a3814d0f02 0x374220840d0e6a 0x23bc28040e18656)))) (q (q (q (w 0x1e8c15e829901c2 0x1d2c2a08041006a 0x38420741d381ce 0x24b40e981a704aa) (w 0x1e8c15e82990a82 0x1c74073874b006a 0x1543af40e18082 0xaf4073874b01c2)) (q (w 0xd606e80350f46 0x1562068a6b0e69 0xf7a01ac0350f6a 0x1cd40fe874b01da) (w 0x5443af8145081a 0xd602080350e3a 0x2cc38282b30515 0x2cc15987048083))) (q (q (w 0x21dc03a80a681c3 0x150452d87e102f6 0x1c64319818f035a 0x2622073c55d0aca) (w 0x39c4fd87190a56 0x11b4059870504fe 0x374070871d0082 0x26c417580928083)) (q (w 0x384383825910e2 0x1c7405987050082 0x1804371803e8083 0x10437480e10e3a) (w 0x1062b28718807f 0x9dc0d8825f0d7d 0x159438c882f04fa 0x3c2049c0b30e0a))))) (q (q (q (q (w 0x24c01f85ed12c2 0x654337870c807f 0x224c46782e105c6 0x96c4698719007e) (w 0xacc04980b30e0a 0x6a01fc0b30e0a 0x21dc35f4093825a 0x1c1403285410556)) (q (w 0x1ba42b287190166 0xfc384855d0046 0x11c42f7801a81c3 0x182c30289d5025a) (w 0x1c345a18b351242 0x2a0421280e10ba6 0xc401f870907fe 0x8c37487150022))) (q (q (w 0xa3a00dc03f0e12 0x1d1200dc01b01c2 0x1fc38a403f8bce 0x39e06880e18e3a) (w 0xd6a076c1f50e0d 0x6c293412d86be 0x168c1f481c0828b 0xb2402c417b8c6a)) (q (w 0x17b42b7820b0c2e 0x6c062817b0ba2 0x251c382417b848e 0x514383817b0566) (w 0x1c144fd8040828b 0x17b40a289610d3e 0xae44e280fa828b 0x3ee12381450dd2)))) (q (q (q (w 0x6c07d86d70e39 0x5243f4800a81f7 0xadc00d80ed018a 0x3ec38480230dd2) (w 0x15541f484de8017 0x17ec31283650dca 0x1c74068800b0c62 0x1c2400d80c51522)) (q (w 0x2cc382400b81f6 0x160c08a400b8016 0x39c383401b85ca 0x604428871c81cf) (w 0x1ba413d81ad0e32 0x2ab412d82a9056e 0x15d430a40ed8e12 0x191403484550d82))) (q (q (w 0x1744042891505a6 0x1e0c38e40698bda 0x115430a40fb8386 0x29432389150bda) (w 0x70c38e819b0016 0x3ec38382a50ade 0x31438480ed0e0a 0x2f605e80e681f7)) (q (w 0x1c1c183f90545 0x157401087f10b9a 0x21fc302871908ce 0x2f4005871314d6) (w 0x1c1413685af049a 0x654089870081cf 0x1c4c00388a90d7e 0x67c38c80210016)))))) (q (q (q (q (q (w 0x3b438280fb01ce 0x159c0f0839481cf 0x181c30585ab0be2 0xf0c25040ed9496) (w 0x10b424540fb83c6 0x1ba400987390e1a 0x3ec0a381250252 0x1c4c01d83010e0e)) (q (w 0xee384800b01ce 0x1c7431885e70229 0xb3416981258e0e 0x20b400b41298592) (w 0x1afc27281cd0cae 0x1ba42228b7d1006 0x78c07683c308ce 0xb24094823d0a82))) (q (q (w 0x39c2e983050612 0x5e00587090e26 0x55c076c3c30461 0x69c41687008253) (w 0x2df440186bf09ca 0x5162a0800b0e26 0x1c441368195124d 0x119c23d847510fe)) (q (w 0x1c4c3748445028a 0x84c09241458016 0xf0c0a685230742 0xec18182c9028a) (w 0x1ea00bc709002e 0x14bc386844307c6 0x2c38980e7002e 0x3ac05a81da802f)))) (q (q (q (w 0x54421f83050612 0x1ce4374803b94d2 0x1c4c073852f0e1a 0x1ee00b87090016) (w 0x8bc2c484e514e5 0x212c1608115027a 0x9842f382f50bf6 0x7ac05287070e3a)) (q (w 0x5c384800b0e26 0x15bc0618a0481d7 0xb04138813d1612 0x9842f382f51096) (w 0x1c540f58b430e0e 0x29438e85fb01ce 0x1ec384870d087a 0x1c1a03dc01701d6))) (q (q (w 0x63433b88e5013e 0x156c4938899032a 0x17dc27185690af6 0x1b9c374807b0a82) (w 0x39c52580a50e3a 0x1c3200bc0170e12 0x1c54041807b8e16 0x3ae2e9800b0e26)) (q (w 0x2454323845508ae 0x1c1400580e7022b 0xeac5854125802e 0x106a09ecb890722) (w 0x159c07580938126 0x181c30585ad0be2 0x2d0c297842d027a 0x1c4c38a80830e1a))))) (q (q (q (q (w 0x20e52585d30016 0x5c38280e7024a 0x5c13a870481d7 0x1c2433080ea824b) (w 0x1ba2075c1250e0e 0x5c38280eb0cc6 0x3ae1d78390802f 0x1814020c0170081)) (q (w 0x292c347412588b2 0x13c40d08145875e 0x1c24005810109e6 0x1c6407384d50a56) (w 0xfd44e84157802e 0x19f432080a30aa2 0x1c543558b430ec2 0x5141c8847306be))) (q (q (w 0x13c41bc8199075e 0x14ac2e9800b09e6 0x5c38c80e709aa 0x844092804102ae) (w 0xc00bc0170e32 0x28e4ce80168083 0x39e53487910391 0x10437480a30e0a)) (q (w 0x6544a040419466 0x1c4c0fe88e50dd2 0x27ec38240a38016 0x5c02087070146) (w 0x1ba42a080ce8083 0x1c74319835d085e 0x1203fc01700fe 0x14bc5a1822b07aa)))) (q (q (q (w 0x2c38e863306ba 0xd6c38684ed002e 0xfac2288a40800b 0x2cac3a68639055e) (w 0x1c1c00285ed091e 0x159c11f869100fe 0x2c38980170aba 0xd6c3868a4b1466)) (q (w 0xce43b040058082 0xe3c360835d0caa 0x182c38e85ab08de 0xd6c002888d0c0a) (w 0x292c51980410e1a 0x1c1a002c76f0e2a 0x175c3828041933a 0x5a03fc0170336))) (q (q (w 0x2f403f80050036 0x1c2b7877a8037 0x191c2ae84550c2a 0x2c00b8915111a) (w 0x1c742f6807f000a 0x14fc09c401b8036 0x2c08a80828147 0x20e03f801b000a)) (q (w 0x5c53486c30dd1 0x33e0a080f0817b 0x29cc03d40f18c6a 0x1c4c22985bb0e2a) (w 0x1c5203dc0170016 0x1c74051870d0d8a 0xe4422a845700f6 0x15842ae801b0e26)))))))) (q (q (q (q (q (q (q (w 0x2c03f80050ace 0x21fc0eb810c80f7 0x1c1405e807b0c0e 0x1400b86350106) (w 0x10bc386407b80fe 0x1c540b086650e0e 0x6540ce81970bce 0x2f4137826d08a6)) (q (w 0x1c142d784670e3a 0x20c302860b111a 0x5c00587130c6a 0x1ec00d807f000a) (w 0x6e1238016800b 0xab402c88d11529 0x5c00d85e705d6 0x2d0c22180888037))) (q (q (w 0x15bc01c82350e2a 0x1c4c283862b0e66 0x18cc00287190016 0x12fc0b94059802e) (w 0x18cc22183e309ea 0x1ec5a1810e80f7 0x1c5414a8431083a 0x1ba402c8489093e)) (q (w 0x175c005871302ee 0x5c123801b0e0e 0xb02005c01705ca 0x6e431585bf02ea) (w 0x5c31985fb05ca 0xb9403b401b8016 0x190202cc0170c66 0x53c34480e5015e)))) (q (q (q (w 0x1e409183c505b6 0xa5447081a3026a 0x6d412386370dd2 0x183417f824f036e) (w 0x2c21480170c66 0x6cc11a8b430b02 0x1c542ea84d50a2a 0x6c01c852b0ade)) (q (w 0x16438280050e32 0x179c1568aae8017 0x6cc00b800b0e0e 0x1c542ea84d50a2a) (w 0x6c01c852b0ade 0x10407080050e32 0x1c6400b8a6b0e0a 0xd43814005800a))) (q (q (w 0x5e0b880048017 0x6e20680f30e69 0x4ca020c3570279 0xa1407f80f9009e) (w 0x1de0b5800480b3 0x1ee3a582b1040a 0x102c03fc47d0009 0x16455885bd0107)) (q (w 0x1e8a044c2b1088a 0x1ec3c080890036 0x184200dc00b0e96 0x1c0c20687350506) (w 0x1ad203dc74b006a 0x1d2c2a0800f125a 0x1543da84e1013e 0xd4381807b06b6))))) (q (q (q (q (w 0x1e8a01ac0050e96 0x1cd400d80350466 0x4240e4401b881a 0xae412381ed0366) (w 0x150413780251466 0x93c0cd826d032a 0x1ed420687350036 0xd40f3875e806b)) (q (w 0x6a01ac01b1466 0x114167407b83d6 0x1ec3af82b902d2 0xd400282330f46) (w 0x3d201ac40d0e6a 0xfe44fc404f809e 0x2da203dc3450db2 0x226222847d124e))) (q (q (w 0x1ed404480b30f45 0x9b40ca803500aa 0x103439a801b049e 0x102a005c00b000a) (w 0xfc4005401b84aa 0x19142b3888c806b 0x2261ab876c80ab 0x1c7a04fc19b1349)) (q (w 0x7ac3a040a3810e 0x2f61078754815f 0x1d52070cad90e41 0x1d3a072c7210166) (w 0x5fc00240f383e6 0x1d6c098879e81eb 0x4361ad855881f3 0x12087c15f0009)))) (q (q (q (w 0x3d40dd411582de 0xfa40b784d08247 0x4c623d88ac824b 0x12099c0dd1009) (w 0x11e4002413582d2 0xfdc1308b8c8273 0x159c2b080688283 0x1a7c37f4069922e)) (q (w 0x55e23b8004829f 0xe0a0afc3e70451 0x1b430b416b8fb6 0x1b616485790616) (w 0x3da090c1210009 0x1114263416f81b6 0x2cc398417187ee 0x5de19082b302e7))) (q (q (w 0x2720bdc5c511d5 0x1e9a04ec00b0c66 0x1f5416486350002 0x1d1c15c824710da) (w 0x1404e81690006 0x195c2e381308003 0x14fc5b38899044a 0x58c221834507c6)) (q (w 0x4ac11e80ec813b 0x4ae1828309042e 0x16cc302820704d9 0x4c60cd8515043e) (w 0x16b41f9865b0c09 0x1de402384190ca6 0x7c404b81310a5e 0x2c1ae83c31496)))))) (q (q (q (q (q (w 0x3b431082d3025e 0x85c09580e90102 0xd6c05a8309060a 0x66c06e809d100a) (w 0x106457d8ada8103 0x252c3148489093e 0x2c39d86310bce 0xf0c09483a10596)) (q (w 0x2740cd87790fe2 0x51c0a6800508fa 0x26204bc2c901be 0x1d0c579855d04c2) (w 0x87c04484d30c0a 0x2b4165821d03c2 0x37404e88050252 0x14bc0a3814d0336))) (q (q (w 0x25c1e183a10016 0x27440280df029a 0x3ec181409781ba 0x223204bc147012e) (w 0x25c1ae800b00d2 0x2040a6809d06b6 0x206318800a80d3 0x191a04bc4ad046d)) (q (w 0x2662f68607019a 0x44056c0310eed 0x115c009808f0d8a 0xecc04b80991466) (w 0x19c2b083090c0e 0x1d9a047c5ed0c0a 0x90c2a680050096 0x1542b780d31466)))) (q (q (q (w 0x1cf430a86cd0592 0x15044a285990c76 0x158411e80130562 0x181c1d9855d010a) (w 0x8e42e885ed0c0a 0x1d0202ac067011e 0x1d0202ac05503fe 0x23e39581ff04ea)) (q (w 0x25e18281470251 0x25c04cc3c30741 0x3361c68054816b 0x26402a8097011d) (w 0x1b6c0668055011e 0x1c5c0428055011e 0x23e0e186cc80ab 0x10b400880ad0df1))) (q (q (w 0xa4204bc4310852 0x15400586310a0a 0xa40a240998f3e 0x289c45d82111466) (w 0x14ac04c81010aca 0xac43ae40298f3e 0x14842e4835b0d0e 0x2c01485330292)) (q (w 0x284c3cf402980aa 0x18c204cc0290e82 0x2c04c8291015e 0x2a014c02900aa) (w 0x2b602a80998bf6 0x2a01cc0390015 0x33601480550e92 0x9a401b80ab01ed))))) (q (q (q (q (w 0x1be4142844900a6 0x77414081f7015e 0x3440e7850f0d9a 0x50c05d80550016) (w 0xde06680290042 0xfec0108143011d 0x2b406880370ec6 0xa406680211586)) (q (w 0xa4201bc0550016 0x23e02a800b0c62 0x25c430803116f5 0x65c332879b0022) (w 0x174c3ef88e5004a 0x23c01b81f70df2 0x1d8a01bc0550016 0x18a42d3849f022e))) (q (q (w 0x1504318894b007e 0xdc3a085e705ea 0xa402a800b0bf6 0x1540fb800a806f) (w 0x3c31d86cc811f 0x3e2a0868b0562 0x3c047c08f0df1 0x3e01480550016)) (q (w 0x3c1248afd011d 0x2bc13080550016 0x8540f4400f806e 0x52c38f40298512) (w 0xe2401480230466 0x17bc1d883050606 0x28cc14789250b5e 0xa623684330c0e)))) (q (q (q (w 0xde00780230295 0xf2422689ed06e9 0xdc38f89f30596 0x24941d883770052) (w 0x181c2f78a33051e 0x8cc007843308da 0xa60078b27001e 0x2a2201bc39b0cad)) (q (w 0x179c2aa405587c2 0x17ec01fc03f024a 0x84c00589bb0e8e 0xc240a685230742) (w 0xf0c011800f08fa 0x2d2047c303000a 0x23e047823b047a 0x26ec2fd803f0301))) (q (q (w 0x3c23e808f0016 0x181a01fc0050046 0x1d841ab85ab027a 0x2b3c3a3408f96c6) (w 0x34403080a90592 0x1df431880d5011e 0x8c00787a70886 0x107c1e186bd1496)) (q (w 0xfe306819b007e 0xc1430a823d03e1 0x191c29184550612 0x2c04285ed122a) (w 0x8c1e18a4b007e 0xfe535803b0336 0x3c21f809d0265 0x2862030c03f0046))))))) (q (q (q (q (q (q (w 0x3c03f803f0886 0x1fd427f40858046 0x127c005408f89da 0x6cc4b181ca812f) (w 0x95410089e50ab6 0xd2c1a68af70a52 0x1044205882d09fe 0x1fc01f8b6f10c6)) (q (w 0x6542d98023001e 0x2143ef873b04e6 0x9bc2d786050aba 0x101c28140a98336) (w 0x29ec23240ab8b8e 0x2c7419185930ee2 0x23c1a685bb09ca 0x93403f87f1081e))) (q (q (w 0x2ac04287790b6a 0x16bc302855d0152 0x184139819504de 0x8c007803f0336) (w 0x8c007803f00d2 0x16bc1b3827280c3 0x3c01f806904de 0x2d411340858046)) (q (w 0xc0c0a6814703c2 0x5ac29780850612 0x1f7c2d785b3032a 0x184034826f04e6) (w 0x66c011800f007e 0xd6c270403b8076 0x186563807a807f 0x1a62df82b704f1)))) (q (q (q (w 0x3a03dc00f0ea9 0x96427440859502 0x2a629f8342811f 0x19c2055c24701b1) (w 0xaa43b540ad84c6 0x2d61fc8772815f 0x6205dc5cb0d65 0xac402c40198892)) (q (w 0x32e2f180ca80b3 0x54a066c6691429 0x49c0c240d388e2 0x2262ef808881ab) (w 0x126a06cc42d0e99 0x92401940df8bbe 0x3a62f3800a8067 0x2a076c5f70015))) (q (q (w 0x34400540fb8bf2 0x406319800a81a3 0x2a092c2f50015 0x160400541278af6) (w 0x4ae175800a8253 0x2a098c2e50015 0xbec005414385fa 0x51e176800a828b)) (q (w 0x2a0a5c2ef0015 0x160c005414d85ee 0x58e251800a82a7 0x2a0b4c62b0015) (w 0x18a4005416b8c4e 0x41e08380048017 0x12082c1050009 0x1204002410b8216))))) (q (q (q (q (w 0x59e0b3800482ff 0x120b6c16d0009 0x56c002415d82ba 0x60623f800482b7) (w 0x1208ec11d0009 0x46c002411f823e 0x1608c80048237 0x46604080390b35)) (q (w 0xe20c2c12900f1 0x5aa0c6c56f04ca 0x169c5d0418f8252 0x6d619d87568347) (w 0x169c2a28055074d 0x1d5a02ac0790022 0x6e6213835515aa 0x5aa0e0c07f0821))) (q (q (w 0x111404141c3824a 0x48633981208397 0x1b7205fc0b7017d 0x2dc4cf41cf8072) (w 0x75e06288c483a7 0x4dc0edc16d00f1 0x1d41018110826f 0x4c40b541118746)) (q (w 0x26401c810101a2 0x78e112803c83c3 0x3442e080fb01da 0x79e006897e81db) (w 0x3b401a80d103c5 0x51c03c41e38102 0xacc06741478296 0x3a40e140cf8c6a)))) (q (q (q (w 0x24e04986c48297 0x70e074814502d5 0x3e0338023001d 0x702033c1070239) (w 0x5b418b41218242 0x247c55841e9848a 0x4040b541f1838a 0xec39641f58072)) (q (w 0x98405141f78eae 0x1b220ffc03b05fe 0x7fa100c26904ce 0x3b40fa41ff84b6) (w 0x7d60688039028e 0x47207ec5d101f9 0x5c18e857d020a 0x5aa07ec01701fa))) (q (q (w 0x32c04084a10592 0x32e01d824f03d6 0x93c3a3812509cd 0x47601d86ff049a) (w 0x1241c0829b0e8d 0x28cc0e4809b0d72 0x80e525803b0dfe 0xe404c80cb0f4d)) (q (w 0x70c02c40cb81a2 0x20406587470a16 0x3142878203088a 0x9bc1368025032a) (w 0xe4059879f023a 0x9601d86ff01a2 0x97412f86f70d71 0x32e0ff86ff056e)))))) (q (q (q (q (q (w 0x9da08ec1450539 0x1ae20e1c2b70196 0x47a101c1ab034a 0x103c05a8107077a) (w 0xbfc00a866100fe 0x9540e186ff0e8e 0x540d581a50406 0x32c13d82ff0386)) (q (w 0x2d60628118802b 0xa7a00acaed0029 0x1e2065c0e9024a 0x1208cc6d5020a) (w 0x5d40b44005820e 0x41400b80d6823f 0x41600b831c81af 0x5600a8b010eb5))) (q (q (w 0x48603f84450241 0x1e7c0b9c01502e5 0xb24027814682eb 0x40415c8247063e) (w 0x13e00a8731026a 0xd4408d804902dd 0x26ec0ac81df0ce6 0x1dc222807f0382)) (q (w 0x7ac3a3404982ea 0x1d1c027875b0092 0x5c09880e28093 0x1bfc01d875b009f) (w 0x1bfc0fe80150e62 0x1d1c00a87310092 0x1cc43c1875a8093 0x1243a38001002a)))) (q (q (q (w 0x91c31a81768003 0xec3ad80170f3e 0x5439880010dfe 0xb244e78390828f) (w 0x223407183b30ac2 0x5c0a383ff122a 0x437f803b0eb6 0x12400a87310336)) (q (w 0x40fe86fe8093 0x1243a380150e62 0x1260ac81208003 0x5cc3cf807f1376) (w 0x1d6c01d86ff00ee 0x22da0a3c0150e62 0x54c095809901ae 0x1e206bc001028e))) (q (q (w 0x3a40b3815b1562 0x401d86ff0562 0x51e00a87310eb6 0xa7406181b30111) (w 0x3a413081250196 0x1143be8b630113 0xac42148025028e 0x1d6c01d86ff0026)) (q (w 0x35c00080150e62 0x462012c1730f3e 0x30e1308ab103d2 0x9409582ad0132) (w 0x362012c00101d2 0xd6c3be806b0982 0xac4222804510c6 0x1fc37f80770026))))) (q (q (q (q (w 0x1d6c07c803b07fe 0x9400080150e62 0x92022c0010ea6 0x53a06bc045014a) (w 0x11406b875b0006 0x400a8731004a 0x560b180188003 0x7d200cc1630999)) (q (w 0x40405b81d3076e 0x2640a6818e804b 0x35e0408158808b 0x12207cc0990295) (w 0x12603f80770102 0x7da095c32f144d 0x3e41648737159e 0x34401c809902d6))) (q (q (w 0x9ac04086ef1126 0x5603a8014828f 0x104203ac14300f1 0x1dfc006869b08f6) (w 0xadc10241438886 0x5240e7414b80ee 0x17542eb8296829f 0x4760e2811c82b7)) (q (w 0x118426e81b30211 0x11c403480c509a6 0x13641f788cf09e2 0x684390882913ae) (w 0x10dc27b8195033e 0x15940ad8531065e 0xa4c39040698002 0x1a43a781098296)))) (q (q (q (w 0x1b72034c73700f6 0x14c406f818d0292 0x1094000874f06b6 0xd7c084807a81bf) (w 0x204034801301be 0xedc4bf401380f6 0x34406280390a3a 0x4c03b812080d3)) (q (w 0x23404084d08213 0xd0406d811b00be 0x1dc0e086bb01ee 0x17e029844500fe) (w 0xf8c01c80150345 0x4c02f810880ef 0x12f4261800a80bf 0x12c1dc89fd01fe))) (q (q (w 0x7140a2817b0afe 0x3a4158805900de 0x4e009844500be 0x275c27881a10161) (w 0x15941f784f709b2 0x12e19785310876 0x1fcc4bf81270b35 0x68a02cc1570302)) (q (w 0x6ec0878115030a 0x15141f18a1b00b2 0x1ec025874f0eae 0x400986ef0e6e) (w 0x6642f8865880bf 0x18242af8603066e 0x34c2b289b713ae 0x20402f406f8876))))))))) (q (q (q (q (q (q (q (w 0x169c1ab806880bf 0x12240b18097083a 0xd5c0d986dc80d3 0x5a41648405050e) (w 0x1d3c1ad818d00d2 0x1d5c06484310bae 0x1e40c9801a80d3 0xfe42f283470d36)) (q (w 0x10444fe810f022a 0x110c0ac882d0816 0x4509872100d2 0x1fc00987370dde) (w 0x6ea02fc08100be 0x15b2034c10f02c6 0x49c094803900aa 0x1a42d381a30e4e))) (q (q (w 0x37c2a283e300b2 0x1ec02f80130eae 0x166074811c80ab 0x2641548a290195) (w 0x152046c261024a 0x67c0a340558102 0xeec05a40b18aca 0x110c1a8889307c2)) (q (w 0x261c205840f032a 0x2c43908795012a 0x15403f805f0026 0xe2009c0010aca) (w 0x5401881a30022 0x2cc051401587c6 0x156298812a8063 0x65451c8af506b1)))) (q (q (q (w 0x64413e81bf0cce 0x34c10989d514de 0x8c3bc873b084a 0xc415b801500aa) (w 0xbc0a740158102 0xa14102802f86b6 0x2cc004825900b2 0x400a82b100aa)) (q (w 0x20403b40158026 0x5600a807a8063 0x2bd4106819903f1 0xe74325835900fa) (w 0x6fc06a86831472 0x275410c838f0cce 0x34c109819114de 0x8c02a85650dda))) (q (q (w 0xe409f81a280bf 0x1e203bc0e90292 0x2624019846700d2 0xf8c03b852b0022) (w 0x96415480590102 0x1bac110895700be 0x2cc02a81f30aca 0x54000807b0046)) (q (w 0xedc02d40118026 0x34401c80c50a3a 0x1240084015806a 0xd650980008067) (w 0x1bcc2988aef1175 0x49c0d140498aca 0xf8c0ac8143021e 0x20403f804900b7))))) (q (q (q (q (w 0x4c13f80350146 0xd601980010022 0x2fc2e382570ad9 0x20437980710886) (w 0x14c401c8149058e 0x3a453685050a52 0x4401980350dda 0xaa45d140498002)) (q (w 0xd437680490dd6 0x3ac51340338066 0x18142f882111496 0x76455640358aca) (w 0xd429581cf002a 0xd6c30285eb0102 0x21c2b281ff07fe 0x44009803b0002))) (q (q (w 0x64c07a80d6802b 0xfe42f283470c9e 0x110c0a180830822 0x7fc06e807f002a) (w 0x44009803b010e 0x3e439d40158066 0xd429585310072 0x1fc02d40358102)) (q (w 0x4c00080350102 0xcc06e801107fe 0x2644d04011802a 0x5609880108027) (w 0x4412381530209 0x29e413d4011802a 0x1a3c27840158412 0x5fc09c800c8067)))) (q (q (q (w 0x171c0968725161a 0xb1c0a4807100e6 0xec06e80c50072 0x36074802300f6) (w 0xb04162814d003d 0x7e04c81070b9a 0x42004c0090145 0x20aa011c7210466)) (q (w 0x14e420984470cee 0x524016874f0a6e 0x22ec29585310072 0x284c39b80e90562) (w 0x1c840cf802300f6 0x8e46580010aca 0x1e4009813b0589 0x14741d381c704e2))) (q (q (w 0xcac06881b9039e 0x1bc2a284010a56 0x258402585ad0e9e 0x11b421f85650bae) (w 0x1cda009c25b0132 0x29ac3908013011a 0x7a009c07b0dde 0x2a9c44983f901a2)) (q (w 0x96c104827b032a 0x29ac39080130aca 0x4e00880010046 0x1cea00fca6b0011) (w 0x232c00f4023805e 0x12ea00fc0010026 0x284c043402d8426 0x1bac58886f2805f)))))) (q (q (q (q (q (w 0x1c94015800c806b 0xd401d81510146 0x29ac375402b805e 0xec38f400d801a) (w 0x11bc01940358dda 0x182c0d085f10bde 0x13542958af50c0a 0xac1af8035001a)) (q (w 0x159401483ff005e 0x287c53784d6801b 0x1540f9402b9466 0xcac0e8402f80f6) (w 0x14c41088a2708ce 0x11440664033805e 0x1bcc39d81ff0552 0x1d2017c02f0066))) (q (q (w 0x14ac057808f00a2 0x964154898900b2 0x1ec111846d01d2 0x89c2d681648067) (w 0x8f404787430c0a 0x1f9418482c90476 0x1ef43548a9d02a2 0x11bc3478a268093)) (q (w 0x182c0d085f10bde 0x14ac2b28af50c0a 0xd7c01983ff0092 0x1594006802b005e) (w 0x440008013003e 0x4e43e818a801b 0x2a00fc25d0645 0x4c4022831d026e)))) (q (q (q (w 0x8ba005c1010132 0xafc08f811903f6 0xc742df87d902da 0x40409880990016) (w 0xab4061400b848e 0xae098809901d2 0x36006800b0021 0x76a008c17904d9)) (q (w 0xb7c0f8886d02ba 0x2144000402f855a 0x3bc3764001801a 0x260048720801b) (w 0x2019c17f04a1 0x2c04396404589da 0x1fc07e40498142 0x1740f080490c6a))) (q (q (w 0x92c0e9835a8093 0xe408081f5007a 0x84003803701a2 0x18d407e404b8002) (w 0x540ff827a80a3 0x8400388a9035a 0x5602480a30002 0x78a02ac0390079)) (q (w 0x1c01b80390a3a 0xd6c00080d10042 0xd6c1fc853480b3 0xdc076803d0b9a) (w 0x34401080070072 0x1c28e40378002 0x16f41a5898106b6 0x72c0e0877f1432))))) (q (q (q (q (w 0x22c000844500fe 0xd6c02a405b8e3e 0x28c02d804a80ab 0xda02dc0150dd6) (w 0x9e201bc28d04b6 0x6b40328501003e 0x8400388a9056e 0x29439b40078002)) (q (w 0x1240038036803f 0x149c003c05b002a 0x2741ad806a802b 0x43908021014a) (w 0x401c81dc806f 0x1c00a80370093 0xde0d68000802b 0x202dc5430001))) (q (q (w 0x1504000405d868a 0x196271800080bf 0x2034c4e50001 0xd34000406b89fe) (w 0x1c627c800080df 0xcfa039c56b0001 0x6a40004045808a 0x1de0d8800080eb)) (q (w 0x203cc1af0001 0x1404000407d834e 0x22e2b480008107 0x2046c8a90001) (w 0x2bec000408f9592 0x26644e8000812b 0x2056c0ad0001 0xe0c00040af84a6)))) (q (q (q (w 0x2d610d80008163 0x2010c0210001 0x235400040bf89c2 0x32e44c80008187) (w 0x2066c7390001 0x58400040d38856 0x35e380800081ab 0x206dc2a10001)) (q (w 0x2ec00040918122 0x37e08b80008177 0x2030c0610001 0xfc00040eb924e) (w 0x27604e8000807f 0x2054c0a90001 0x2bb400a40018652 0x15740584007800e))) (q (q (w 0x6540084015911a 0x52008c007002a 0xec39b80b18ffa 0x3b60038011051a) (w 0x4405087830ead 0x46008801f000e 0x540e583f90131 0x3b400380110162)) (q (w 0x1bc401c810c8023 0x724062808d0136 0x23940fe819d1466 0x1c0088021016a) (w 0x39a00ac0070ffa 0x54376801f9466 0x2d402c4015800e 0x1cda00ac0150022))))))) (q (q (q (q (q (q (w 0x543fe80350096 0x1e003826b0022 0xd6a00ac06f03a1 0x1c05f893501b6) (w 0x12c02480068097 0x1c030803e800f 0x1841ad40118022 0x314010803d000e)) (q (w 0x1e00880d10072 0x36006801f03a9 0x46059801f0df1 0x1caa01ec9c50181) (w 0x1c01e404b8022 0x92c0fa403d83c2 0xe40808025015e 0x248c4b04025816e))) (q (q (w 0xcac2ae843308da 0x2f201cc08300d6 0xa439b8721049e 0xe2014c03d000e) (w 0xdc003807b0042 0xa6014803d018a 0x3c4071863500d9 0x27c00b80c50bda)) (q (w 0x214072403d8052 0xf601e800700b3 0x5f41114025804a 0xc4051800700f6) (w 0x96014803d004a 0x18d4071818303ad 0xa400b888d0aba 0x1c82014c00700b2)))) (q (q (q (w 0x8402a40318206 0x314012802901a2 0x9601b88f48043 0x39429380218042) (w 0x82003c007001e 0x34a003c0070092 0x84003803f00a6 0x1c5768020800f)) (q (w 0x103c03c8254800f 0x86048805d01aa 0x103a006c00d0015 0x15742338029811e) (w 0x16c02e888d122a 0x2ea006c00d0056 0x2c04006402b87f2 0xb0201ec04b001b))) (q (q (w 0x17fc085822d093a 0x1b3201fc25b0746 0x2ab403b831300ce 0x12612d805704f6) (w 0xc340e680a90ec5 0x15602b8075150a 0x1dc18980050d99 0x9ec55684830782)) (q (w 0x15c01f825b0092 0xf402b803f00aa 0x9c41624005801a 0x99c08c82450c46) (w 0xe8c02d80690a32 0xed2006c10b0bfe 0x1340f780a704e2 0x34088839f0afa))))) (q (q (q (q (w 0x42c08983a300b6 0x1e41cf400d800e 0x36089800d00fa 0x16c4c080650071) (w 0xffc008800d0152 0xb14117815e807b 0x17f456b81870232 0x17ac4b280c2807f)) (q (w 0xfc4c0822d0b82 0x443648201020e 0x1f4006805b07fe 0xbc002803d00f2) (w 0x2b8c2e480388023 0x14008805b006e 0x5541238012800b 0x1c02d82b900a6))) (q (q (w 0x160028003026a 0x22c039800d1301 0x143a980050156 0x1d8c4468096801b) (w 0x1fcc0458073099a 0x2ac1f186350aba 0x340598017013a 0x1600280cf000a)) (q (w 0x3617f81fd0aad 0x1ac04d80150001 0x9bc2ae866508ce 0x6540ce8197122a) (w 0x34002826d111a 0x60ea805f02f2 0x24dc0d987fd03d9 0xbfc2ab81550592)))) (q (q (q (w 0x91c02f81350572 0x600081d5000b 0x439580050095 0x4001802e8003) (w 0xe00a801a8003 0x600589c50001 0x448a846700a1 0x65808001009e)) (q (w 0x10c0db812f0789 0x3242f08405083a 0x1c9401d874e800b 0x7c390400b8002) (w 0xa34052800d8002 0x1040fb40118002 0x14bc1ff89151496 0x27409985d90016))) (q (q (w 0xa340088001000e 0xd4c018400b8002 0x4005807b001e 0x94006400b804a) (w 0x12006c0010dde 0x1c1ab852f0ba6 0x169c07a8018800b 0xf542d2800f8482)) (q (w 0x204014832b06d2 0x1d3c3ab83570a5e 0x4003807f013a 0x1734038840e8023) (w 0x79c07d83f7015a 0x17c00880730116 0x3a4377809d0266 0x1cdc000807f0016)))))) (q (q (q (q (q (w 0x4cc3a78757000a 0x2c377800d013a 0x20400740058002 0x4a404b8122801f) (w 0x37c2d1808b03ce 0x2041f1800f0b4a 0x1f9a007c0010016 0x3c07981b50fbe)) (q (w 0x1bbc39080e10172 0x4005808100f6 0x1402f8025000e 0x31c0fb4005801a) (w 0x1bf400e8651008e 0xcc40de812f08de 0x8f411383ad1496 0x21c51983090476))) (q (q (w 0xec21f81510fca 0x400285d30016 0xcc010400d800e 0x3aa007c05d0196) (w 0x119c019887f0fd6 0x35c07481408023 0x7ac034807d006a 0x3c00884510006)) (q (w 0x34375800b00be 0x159c0494003800a 0x181c30585ad0be2 0x14bc3968357027a) (w 0x79404e8a4b0e4a 0xc1ff85d30016 0x218449d400b800e 0x4f443f890504da)))) (q (q (q (w 0x14bc37d83571496 0xec04e88050de6 0xffc2e980050016 0xc2001c0070006) (w 0x4001807b0166 0x1606e8003804a 0x123c39b82b101b1 0x3343a787570142)) (q (w 0x29400080070006 0x67443081c88017 0x222006c8e50fbe 0xd5c00687370562) (w 0x1d3c297815b0eae 0x1c0008003019a 0x400587211466 0xc0f58022801b))) (q (q (w 0xc01682a6801f 0x2bc40ce886a8023 0x112002c00506da 0x1a443288005004e) (w 0x624008835700c6 0xffc004800f0a5e 0x1c5258a3300c2 0x3400580010006)) (q (w 0x10a40668778800b 0x140038003087a 0x40048002800b 0x160128004800f) (w 0x3ac06b80951055 0xc0028171088a 0x119c48d400980be 0x1e400382550816))))) (q (w 0x1114004819500fa 0x72a004c003000a 0xc00480050056 0xc000807a8007) (w 0x1280070166 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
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
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  intro h3 h14 h22 h28 h30 h33 h56 h58 h60 h62 h64 h74 h84 h93 h94 h107 h120 h122 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u86 := (R u22 Z1076 22)
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u126 := (R u62 Z3158 62)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2480437 := ⟨⟨⟨⟨⟨(R u1 Z6 1),(R u93 Z1067 93),(R (R Z2138 u58 58) u170 170),(R u62 Z3166 62)⟩,⟨(R u7 Z340 7),Z1352,Z2373,Z3506⟩,⟨(R (R (R Z623 u5 5) u14 14) u29 29),Z1614,(R Z2591 u122 122),Z3955⟩,⟨Z811,Z1866,(R u120 Z2841 120),Z4113⟩⟩,⟨⟨(R u1 Z39 1),(R u7 Z1149 7),Z2224,Z3251⟩,⟨(R u1 Z396 1),Z1391,Z2412,Z3666⟩,⟨(R (R Z704 u74 74) u94 94),(R Z1658 u94 94),Z2643,Z4019⟩,⟨(R u22 Z883 22),(R u101 Z1899 101),(R u120 Z2909 120),Z4135⟩⟩,⟨⟨Z156,(R u120 (R u84 Z1215 84) 120),(R u60 Z2243 60),Z3321⟩,⟨(R Z465 u14 14),(R (R u93 Z1496 93) u94 94),Z2476,Z3824⟩,⟨(R u71 Z751 71),Z1749,(R u120 (R u84 Z2686 84) 120),Z4041⟩,⟨(R u84 Z945 84),(R u101 Z1940 101),(R u121 Z2939 121),(R u84 Z945 84)⟩⟩,⟨⟨(R (R Z298 u69 69) u86 86),(R u121 (R u93 Z1274 93) 121),(R u101 Z2313 101),Z3388⟩,⟨Z551,(R u93 Z1581 93),(R u121 Z2516 121),Z3926⟩,⟨Z790,Z1819,(R u62 (R u22 Z2762 22) 62),Z4080⟩,⟨(R u84 Z1006 84),(R u120 Z2051 120),(R u57 Z3014 57),(R u84 Z1006 84)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R (R (R u22 Z1097 22) u30 30) u150 150),(R Z2164 u122 122),(R (R u62 (R (R Z3183 u30 30) u58 58) 62) u190 190)⟩,⟨(R u7 Z344 7),(R (R Z1363 u28 28) u155 155),Z2382,Z3609⟩,⟨Z632,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2600,(R Z3965 u14 14)⟩,⟨(R Z833 u145 145),Z1870,(R u120 Z2887 120),(R Z4117 u107 107)⟩⟩,⟨⟨(R u1 Z45 1),(R u71 Z1165 71),(R u60 Z2229 60),Z3260⟩,⟨(R u65 Z424 65),(R u84 Z1422 84),Z2435,Z3696⟩,⟨(R u7 Z714 7),(R u101 (R u65 Z1704 65) 101),Z2647,Z4024⟩,⟨Z899,(R u37 Z1906 37),(R u57 Z2922 57),(R Z4142 u107 107)⟩⟩,⟨⟨(R u84 Z181 84),(R u120 (R u84 Z1227 84) 120),Z2267,Z3327⟩,⟨Z503,Z1553,Z2483,Z3868⟩,⟨Z765,Z1754,(R u37 Z2703 37),Z4045⟩,⟨(R u84 Z952 84),(R u37 (R u7 Z1973 7) 37),(R u121 Z2943 121),(R u84 Z952 84)⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R u121 (R u93 Z1280 93) 121),(R u62 Z2332 62),Z3415⟩,⟨(R (R Z571 u28 28) u140 140),Z1585,(R u121 Z2529 121),(R Z3939 u14 14)⟩,⟨Z796,(R Z1839 u164 164),(R u120 Z2780 120),(R Z4088 u107 107)⟩,⟨(R u84 Z1011 84),(R u120 Z2057 120),(R u121 Z3040 121),(R u84 Z1011 84)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R u22 Z1102 22) u30 30) u150 150),(R (R Z2169 u74 74) u122 122),Z3227⟩,⟨(R u71 Z367 71),Z1379,Z2389,Z3635⟩,⟨(R u93 Z641 93),Z1642,Z2613,(R Z3970 u14 14)⟩,⟨(R u65 Z856 65),(R u37 Z1880 37),(R u120 Z2893 120),Z4121⟩⟩,⟨⟨(R u65 Z68 65),(R u71 Z1172 71),(R u60 Z2233 60),(R u120 Z3298 120)⟩,⟨Z444,(R u84 Z1428 84),(R (R Z2458 u64 64) u176 176),Z3752⟩,⟨(R u71 Z733 71),Z1727,(R u60 Z2661 60),Z4028⟩,⟨Z910,(R u37 Z1911 37),(R u57 Z2926 57),Z4152⟩⟩,⟨⟨(R u84 Z186 84),(R u57 Z1244 57),(R (R Z2274 u107 107) u124 124),Z3353⟩,⟨Z520,Z1562,Z2487,Z3906⟩,⟨Z777,Z1761,(R u37 Z2714 37),Z4068⟩,⟨(R u84 Z997 84),(R u101 (R u71 Z1999 71) 101),(R u60 (R u57 Z3000 57) 60),(R u84 Z997 84)⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u62 Z2346 62),Z3425⟩,⟨Z581,(R u93 Z1590 93),(R (R Z2562 u58 58) u178 178),Z3947⟩,⟨Z800,(R Z1844 u164 164),Z2817,Z4102⟩,⟨(R u84 Z1020 84),(R u57 Z2074 57),(R u62 (R u57 Z3111 57) 62),(R u84 Z1020 84)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u7 Z1139 7),(R Z2193 u171 171),(R (R Z3234 u64 64) u191 191)⟩,⟨Z386,Z1387,Z2404,Z3651⟩,⟨(R (R Z699 u74 74) u94 94),(R Z1654 u94 94),(R Z2619 u179 179),(R Z3974 u14 14)⟩,⟨(R u22 Z871 22),(R u101 Z1891 101),(R u120 Z2904 120),Z4131⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1182,Z2238,(R (R Z3313 u124 124) u126 126)⟩,⟨Z456,(R u84 Z1437 84),Z2463,Z3773⟩,⟨(R u71 Z742 71),(R Z1734 u33 33),(R u120 Z2679 120),Z4037⟩,⟨(R (R Z938 u3 3) u20 20),(R u101 Z1936 101),(R u121 Z2935 121),(R (R Z938 u3 3) u20 20)⟩⟩,⟨⟨Z284,(R u121 Z1265 121),(R u37 Z2284 37),Z3382⟩,⟨(R Z541 u107 107),(R Z1574 u29 29),(R u57 Z2497 57),Z3919⟩,⟨(R Z782 u14 14),(R (R Z1788 u3 3) u33 33),(R u101 Z2745 101),Z4072⟩,⟨(R u84 Z1001 84),Z2026,(R u57 Z3010 57),(R u84 Z1001 84)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R (R Z1338 u74 74) u122 122),Z2362,Z3469⟩,⟨(R Z595 u74 74),(R u93 Z1595 93),Z2573,Z3951⟩,⟨Z804,Z1852,(R u120 Z2833 120),(R Z4106 u107 107)⟩,⟨(R (R Z1049 u5 5) u29 29),(R u121 Z2100 121),(R u121 Z3143 121),(R (R Z1049 u5 5) u29 29)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z1072 u69 69) u86 86),(R (R Z2140 u58 58) u170 170),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩,⟨(R u7 Z341 7),Z1353,(R Z2376 u126 126),Z3524⟩,⟨Z626,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z2592 u122 122),Z3959⟩,⟨(R u1 Z814 1),Z1867,Z2843,Z4114⟩⟩,⟨⟨(R u1 Z41 1),(R u71 Z1158 71),Z2225,Z3257⟩,⟨(R u1 Z401 1),Z1392,Z2418,Z3668⟩,⟨Z705,(R u101 (R u65 Z1692 65) 101),Z2644,Z4021⟩,⟨Z884,(R u101 Z1901 101),(R u120 Z2910 120),Z4139⟩⟩,⟨⟨Z159,(R u120 Z1217 120),Z2260,Z3322⟩,⟨Z493,(R (R u93 Z1497 93) u94 94),Z2477,Z3825⟩,⟨Z754,Z1750,(R u84 Z2689 84),(R Z4042 u107 107)⟩,⟨(R u84 Z947 84),Z1958,(R u121 Z2940 121),(R u84 Z947 84)⟩⟩,⟨⟨(R u7 Z306 7),(R u121 Z1276 121),(R u101 Z2317 101),Z3390⟩,⟨Z557,(R u93 Z1582 93),(R u121 Z2519 121),Z3928⟩,⟨Z791,Z1822,(R u62 Z2770 62),Z4083⟩,⟨(R u84 Z1007 84),(R u120 Z2054 120),(R u57 Z3015 57),(R u84 Z1007 84)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R (R u22 Z1098 22) u30 30) u150 150),(R (R Z2166 u74 74) u122 122),(R (R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64) u190 190)⟩,⟨(R u71 Z362 71),(R (R Z1364 u28 28) u155 155),Z2383,Z3610⟩,⟨(R u93 Z635 93),Z1637,Z2604,(R Z3967 u14 14)⟩,⟨(R u65 Z840 65),(R u37 Z1873 37),(R u120 Z2888 120),Z4118⟩⟩,⟨⟨(R u65 Z64 65),(R u71 Z1167 71),Z2230,Z3261⟩,⟨(R u65 Z428 65),Z1423,Z2437,Z3745⟩,⟨(R u7 Z722 7),Z1712,(R u60 Z2649 60),Z4025⟩,⟨(R u84 Z904 84),(R u37 Z1907 37),(R u57 Z2923 57),(R Z4146 u107 107)⟩⟩,⟨⟨Z182,(R u120 Z1228 120),(R (R Z2270 u107 107) u124 124),Z3328⟩,⟨Z512,Z1558,Z2484,Z3896⟩,⟨Z768,Z1755,(R u37 Z2706 37),Z4049⟩,⟨Z958,(R u37 (R u7 Z1974 7) 37),(R u121 Z2944 121),Z958⟩⟩,⟨⟨(R u71 Z319 71),Z1288,(R u62 Z2335 62),Z3417⟩,⟨(R (R Z572 u28 28) u140 140),Z1586,(R u121 Z2532 121),Z3942⟩,⟨Z797,(R Z1840 u164 164),(R u120 Z2791 120),Z4090⟩,⟨(R u84 Z1017 84),Z2064,Z3105,(R u84 Z1017 84)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1129,Z2181,Z3231⟩,⟨(R u71 Z368 71),Z1381,Z2392,Z3641⟩,⟨(R u93 Z644 93),Z1651,(R Z2615 u179 179),(R Z3971 u14 14)⟩,⟨Z859,(R u37 Z1885 37),(R u120 Z2895 120),Z4122⟩⟩,⟨⟨(R u65 Z71 65),(R u71 Z1174 71),(R u60 Z2235 60),(R u120 Z3299 120)⟩,⟨Z450,(R u84 Z1431 84),(R (R Z2460 u64 64) u176 176),Z3754⟩,⟨(R u71 Z736 71),Z1728,(R u120 Z2674 120),Z4029⟩,⟨Z917,(R u37 Z1913 37),(R u57 Z2927 57),Z4153⟩⟩,⟨⟨(R u84 Z187 84),(R u57 Z1245 57),Z2276,Z3359⟩,⟨Z522,Z1563,Z2488,Z3910⟩,⟨Z778,Z1763,(R u101 Z2729 101),Z4069⟩,⟨(R u84 Z998 84),(R u101 (R u71 Z2000 71) 101),(R u60 (R u57 Z3001 57) 60),(R u84 Z998 84)⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z2351 u14 14),Z3427⟩,⟨Z590,(R u93 Z1591 93),(R (R Z2563 u58 58) u178 178),Z3948⟩,⟨Z801,Z1845,Z2824,Z4103⟩,⟨(R u84 Z1021 84),(R u57 Z2076 57),(R u57 Z3116 57),(R u84 Z1021 84)⟩⟩⟩,⟨⟨⟨Z35,(R u7 Z1143 7),(R Z2194 u171 171),(R (R Z3235 u64 64) u191 191)⟩,⟨Z387,Z1388,Z2406,Z3661⟩,⟨(R Z700 u74 74),(R Z1655 u94 94),(R Z2620 u179 179),(R Z3975 u14 14)⟩,⟨Z873,(R u101 Z1892 101),(R u120 Z2906 120),(R Z4132 u107 107)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u22 Z1184 22),(R u60 Z2239 60),Z3317⟩,⟨Z460,(R Z1443 u124 124),Z2464,Z3820⟩,⟨(R u71 Z745 71),(R Z1735 u33 33),(R u120 (R u84 Z2680 84) 120),Z4038⟩,⟨(R (R Z940 u3 3) u20 20),(R u101 Z1937 101),(R u121 Z2936 121),(R (R Z940 u3 3) u20 20)⟩⟩,⟨⟨Z288,(R u121 (R u93 Z1268 93) 121),(R u37 Z2287 37),Z3384⟩,⟨(R Z545 u107 107),(R Z1577 u29 29),(R u57 Z2499 57),Z3920⟩,⟨Z785,(R Z1813 u107 107),Z2748,Z4073⟩,⟨(R u84 Z1002 84),Z2029,(R u57 Z3011 57),(R u84 Z1002 84)⟩⟩,⟨⟨Z334,(R (R (R Z1339 u74 74) u94 94) u122 122),Z2366,Z3500⟩,⟨(R Z596 u74 74),Z1597,Z2586,(R Z3952 u107 107)⟩,⟨Z806,Z1855,(R u120 Z2834 120),Z4107⟩,⟨(R u93 Z1060 93),(R u121 Z2109 121),(R u121 (R u93 Z3144 93) 121),(R u93 Z1060 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R u22 Z1080 22),(R (R Z2141 u58 58) u170 170),(R (R (R u62 (R (R Z3180 u30 30) u58 58) 62) u64 64) u190 190)⟩,⟨(R u7 Z342 7),Z1358,(R Z2378 u126 126),Z3525⟩,⟨(R u93 Z628 93),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z2593 u122 122),(R Z3962 u14 14)⟩,⟨(R u1 Z825 1),Z1868,Z2850,Z4115⟩⟩,⟨⟨(R u1 Z43 1),(R u71 Z1161 71),(R u60 Z2226 60),Z3258⟩,⟨(R u1 Z402 1),Z1393,(R Z2430 u107 107),Z3670⟩,⟨(R u7 Z710 7),(R u101 (R u65 Z1698 65) 101),Z2645,Z4022⟩,⟨(R u84 Z892 84),(R u101 (R Z1904 u69 69) 101),(R u120 Z2911 120),(R Z4140 u107 107)⟩⟩,⟨⟨(R (R Z162 u3 3) u20 20),(R u84 Z1225 84),Z2262,Z3323⟩,⟨Z496,(R (R u93 Z1498 93) u94 94),Z2479,Z3854⟩,⟨Z758,Z1752,(R u120 (R u84 Z2692 84) 120),Z4043⟩,⟨(R u84 Z948 84),(R u37 (R u7 Z1962 7) 37),(R u121 Z2941 121),(R u84 Z948 84)⟩⟩,⟨⟨(R u7 Z315 7),(R u121 Z1277 121),Z2325,Z3412⟩,⟨(R (R Z569 u28 28) u140 140),(R u93 Z1583 93),(R u121 Z2523 121),Z3930⟩,⟨Z794,Z1830,(R u62 (R u22 Z2771 22) 62),Z4084⟩,⟨(R u84 Z1008 84),Z2055,(R u121 Z3036 121),(R u84 Z1008 84)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R (R u22 Z1100 22) u30 30) u150 150),(R (R Z2167 u74 74) u122 122),Z3211⟩,⟨(R u71 Z364 71),(R (R Z1365 u28 28) u155 155),Z2385,Z3613⟩,⟨(R u93 Z637 93),Z1639,Z2606,(R Z3968 u14 14)⟩,⟨(R u65 Z843 65),(R u37 Z1875 37),(R u120 Z2890 120),Z4119⟩⟩,⟨⟨(R u65 Z65 65),(R u71 Z1169 71),(R u60 Z2231 60),Z3262⟩,⟨(R Z436 u74 74),(R u84 Z1425 84),Z2439,Z3746⟩,⟨(R u7 Z723 7),Z1724,Z2650,(R Z4026 u107 107)⟩,⟨(R u84 Z905 84),(R u37 Z1908 37),(R u57 Z2924 57),Z4147⟩⟩,⟨⟨(R u84 Z183 84),Z1235,(R (R Z2272 u107 107) u124 124),Z3351⟩,⟨(R Z514 u3 3),Z1559,Z2485,(R Z3898 u14 14)⟩,⟨Z775,Z1758,(R u37 Z2710 37),Z4066⟩,⟨Z961,(R u101 (R u71 Z1988 71) 101),(R (R u121 Z2945 121) u122 122),Z961⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R u62 Z2341 62),Z3420⟩,⟨Z577,Z1588,Z2541,Z3943⟩,⟨Z798,(R Z1842 u164 164),(R (R Z2804 u86 86) u126 126),Z4092⟩,⟨(R u84 Z1018 84),(R u57 Z2067 57),(R u62 (R u57 Z3106 57) 62),(R u84 Z1018 84)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u7 Z1135 7),Z2185,(R (R Z3232 u64 64) u191 191)⟩,⟨(R u71 Z369 71),Z1384,Z2394,Z3645⟩,⟨(R Z647 u69 69),Z1652,(R Z2616 u179 179),(R (R Z3972 u14 14) u107 107)⟩,⟨Z864,(R u37 (R (R Z1888 u5 5) u33 33) 37),(R u120 Z2896 120),Z4123⟩⟩,⟨⟨(R Z87 u74 74),(R u71 Z1175 71),Z2236,Z3300⟩,⟨Z454,Z1432,(R (R Z2461 u64 64) u176 176),Z3756⟩,⟨(R u71 Z739 71),Z1729,Z2676,Z4033⟩,⟨Z932,(R u101 Z1933 101),(R u57 Z2928 57),Z4157⟩⟩,⟨⟨Z189,(R u57 Z1250 57),(R u37 Z2278 37),Z3372⟩,⟨Z525,Z1571,(R u57 Z2490 57),Z3914⟩,⟨(R Z779 u14 14),Z1765,(R u101 Z2736 101),Z4070⟩,⟨(R u84 Z999 84),Z2011,(R u60 (R u57 Z3002 57) 60),(R u84 Z999 84)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z1336 u94 94) u122 122),Z2356,Z3430⟩,⟨(R Z593 u74 74),(R u93 Z1592 93),(R (R Z2565 u58 58) u178 178),Z3949⟩,⟨Z802,Z1846,(R Z2829 u56 56),Z4104⟩,⟨(R u84 Z1022 84),(R u57 Z2080 57),(R u57 Z3117 57),(R u84 Z1022 84)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u7 Z1146 7),(R Z2195 u171 171),(R (R Z3236 u64 64) u191 191)⟩,⟨(R u1 Z389 1),Z1389,Z2408,Z3663⟩,⟨(R (R Z701 u74 74) u94 94),(R Z1656 u94 94),Z2641,(R Z3979 u14 14)⟩,⟨(R u22 Z881 22),(R u101 Z1896 101),(R u120 Z2907 120),Z4133⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u22 Z1196 22),(R u60 Z2240 60),Z3318⟩,⟨(R Z461 u14 14),(R (R u93 Z1494 93) u94 94),Z2465,Z3821⟩,⟨(R u71 Z746 71),(R Z1736 u33 33),(R u84 Z2683 84),Z4039⟩,⟨(R (R Z942 u3 3) u20 20),(R u101 Z1938 101),(R u121 Z2937 121),(R (R Z942 u3 3) u20 20)⟩⟩,⟨⟨Z291,(R u121 Z1270 121),(R u37 Z2290 37),Z3385⟩,⟨Z546,(R Z1579 u29 29),(R u57 Z2503 57),Z3922⟩,⟨Z787,(R Z1817 u107 107),Z2753,Z4074⟩,⟨(R u84 Z1004 84),(R Z2034 u56 56),(R u57 Z3012 57),(R u84 Z1004 84)⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z1340 u74 74) u94 94) u122 122),Z2368,Z3501⟩,⟨Z597,Z1598,(R Z2588 u122 122),Z3953⟩,⟨Z808,Z1858,(R u120 Z2837 120),Z4108⟩,⟨Z1062,(R Z2112 u107 107),(R u121 (R u93 Z3149 93) 121),Z1062⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u22 Z1089 22),Z2145,(R (R (R u62 (R (R Z3181 u30 30) u58 58) 62) u64 64) u190 190)⟩,⟨(R u7 Z343 7),(R (R Z1362 u28 28) u155 155),(R Z2381 u126 126),Z3608⟩,⟨(R u93 Z631 93),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2594,(R Z3963 u14 14)⟩,⟨(R u1 Z827 1),Z1869,Z2858,(R Z4116 u107 107)⟩⟩,⟨⟨(R u1 Z44 1),(R u71 Z1163 71),Z2227,Z3259⟩,⟨(R Z410 u137 137),Z1421,(R Z2434 u107 107),Z3689⟩,⟨(R u7 Z713 7),(R u101 (R u65 Z1703 65) 101),Z2646,Z4023⟩,⟨(R u84 Z894 84),Z1905,(R u57 Z2919 57),(R Z4141 u107 107)⟩⟩,⟨⟨(R (R Z164 u3 3) u20 20),(R u120 (R u84 Z1226 84) 120),Z2264,Z3324⟩,⟨Z500,(R u93 Z1499 93),Z2482,Z3866⟩,⟨Z764,Z1753,Z2700,Z4044⟩,⟨(R u84 Z950 84),(R u37 (R u7 Z1971 7) 37),(R u121 Z2942 121),(R u84 Z950 84)⟩⟩,⟨⟨(R u7 Z316 7),(R u121 (R u93 Z1279 93) 121),Z2329,Z3413⟩,⟨(R (R Z570 u28 28) u140 140),Z1584,(R u121 Z2525 121),Z3938⟩,⟨Z795,Z1834,(R u62 (R u22 Z2773 22) 62),Z4086⟩,⟨(R u84 Z1009 84),(R u120 Z2056 120),(R u121 Z3038 121),(R u84 Z1009 84)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R u22 Z1101 22) u30 30) u150 150),(R (R Z2168 u74 74) u122 122),Z3226⟩,⟨(R u71 Z366 71),(R (R Z1366 u28 28) u155 155),Z2388,Z3632⟩,⟨Z638,Z1641,Z2610,(R Z3969 u14 14)⟩,⟨(R u65 Z849 65),(R u37 Z1879 37),(R u120 Z2892 120),Z4120⟩⟩,⟨⟨(R u65 Z67 65),(R u71 Z1171 71),Z2232,Z3263⟩,⟨Z443,Z1426,(R (R Z2456 u64 64) u176 176),Z3749⟩,⟨(R u7 Z725 7),Z1726,(R u60 Z2655 60),Z4027⟩,⟨(R u84 Z906 84),(R u37 Z1910 37),(R u57 Z2925 57),Z4148⟩⟩,⟨⟨(R u84 Z184 84),(R u57 Z1239 57),(R (R Z2273 u107 107) u124 124),Z3352⟩,⟨(R Z519 u3 3),Z1560,Z2486,Z3904⟩,⟨Z776,Z1760,(R u37 Z2712 37),Z4067⟩,⟨Z969,(R u101 (R u71 Z1997 71) 101),Z2999,Z969⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R u62 Z2343 62),Z3424⟩,⟨Z579,Z1589,Z2560,Z3945⟩,⟨Z799,(R Z1843 u164 164),Z2806,Z4094⟩,⟨(R u84 Z1019 84),(R u57 Z2070 57),(R u62 (R u57 Z3110 57) 62),(R u84 Z1019 84)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u7 Z1137 7),(R Z2191 u171 171),(R (R Z3233 u64 64) u191 191)⟩,⟨(R u71 Z370 71),Z1386,Z2401,Z3649⟩,⟨Z682,(R Z1653 u94 94),(R Z2618 u179 179),(R Z3973 u14 14)⟩,⟨(R u22 Z869 22),(R u101 Z1889 101),(R u120 Z2903 120),Z4130⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1177,(R u60 Z2237 60),(R u120 Z3310 120)⟩,⟨Z455,(R u84 Z1434 84),Z2462,Z3757⟩,⟨(R u71 Z740 71),Z1732,(R u84 Z2677 84),Z4035⟩,⟨Z935,(R u101 Z1934 101),(R (R (R u57 Z2929 57) u58 58) u185 185),Z4161⟩⟩,⟨⟨(R (R Z269 u5 5) u14 14),(R u57 Z1251 57),(R u37 Z2281 37),Z3380⟩,⟨Z531,Z1572,(R u57 Z2493 57),Z3916⟩,⟨(R Z780 u14 14),Z1773,(R u101 Z2742 101),(R Z4071 u107 107)⟩,⟨(R u84 Z1000 84),Z2022,(R u60 (R u57 Z3003 57) 60),(R u84 Z1000 84)⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z1337 u74 74) u94 94) u122 122),Z2359,Z3443⟩,⟨(R Z594 u74 74),(R u93 Z1594 93),(R (R Z2567 u58 58) u178 178),Z3950⟩,⟨Z803,Z1848,(R Z2830 u56 56),Z4105⟩,⟨Z1023,(R u121 Z2096 121),(R u121 Z3142 121),Z1023⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u7 Z1148 7),Z2223,Z3246⟩,⟨(R u1 Z395 1),Z1390,Z2411,Z3665⟩,⟨(R (R Z703 u74 74) u94 94),Z1657,Z2642,Z4017⟩,⟨(R u22 Z882 22),(R u101 Z1898 101),(R u120 Z2908 120),Z4134⟩⟩,⟨⟨Z141,(R u84 Z1213 84),(R u60 Z2242 60),Z3319⟩,⟨(R Z462 u14 14),(R (R u93 Z1495 93) u94 94),Z2472,Z3823⟩,⟨(R u71 Z748 71),(R Z1737 u33 33),(R u120 Z2685 120),Z4040⟩,⟨(R u84 Z944 84),(R u101 Z1939 101),(R u121 Z2938 121),(R u84 Z944 84)⟩⟩,⟨⟨(R (R Z296 u69 69) u86 86),(R u121 Z1271 121),(R u101 Z2304 101),Z3386⟩,⟨Z547,(R u93 Z1580 93),(R Z2511 u33 33),(R Z3924 u107 107)⟩,⟨Z788,Z1818,(R u62 Z2758 62),Z4078⟩,⟨(R u84 Z1005 84),(R u120 Z2049 120),(R u57 Z3013 57),(R u84 Z1005 84)⟩⟩,⟨⟨(R u7 Z339 7),Z1341,Z2370,Z3505⟩,⟨(R Z598 u74 74),Z1606,(R Z2589 u122 122),Z3954⟩,⟨Z809,Z1865,(R u120 Z2839 120),Z4109⟩,⟨(R u93 Z1064 93),Z2117,(R u121 (R u93 Z3150 93) 121),(R u93 Z1064 93)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
