import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s2485735 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 17046683655) (lf 286725) (lf 286725)) (lf 1035923583015338118) (lf 1531270608053633044) (lf 2023651)) (node (node (lf 385041) (lf 138550948364346) (lf 385041) (lf 385041)) (lf 12953460911) (lf 14698586269) (lf 3514795)) (node (node (lf 47830836387863) (lf 131955757547606) (lf 47830836387863) (lf 47830836387863)) (lf 175926222913568) (lf 57731139264581) (lf 3350935)) (node (lf 18144022470681) (lf 1679555) (lf 139104396091627) (lf 3359083))) (node (node (node (lf 2483101701) (lf 16644243480) (lf 2483101701) (lf 2483101701)) (lf 102815948431523) (lf 12617996332616565440534) (lf 16712130777)) (node (node (lf 10805715085) (lf 13423370312) (lf 10805715085) (lf 10805715085)) (lf 20669825044) (lf 53332690034775) (lf 3178773)) (node (node (lf 1261025489527685128) (lf 16644964464) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 55531042054213) (lf 1062975421309026468) (lf 3457353)) (node (lf 87046201075363972919820304) (lf 1679557) (lf 8855504637150434525356) (lf 3424627))) (node (node (node (lf 188423) (lf 131951865233436) (lf 188423) (lf 188423)) (lf 8707709976289488486564) (lf 123709622509721) (lf 17114816699)) (node (node (lf 12013723795) (lf 16913031292) (lf 12013723795) (lf 12013723795)) (lf 1126003273486450858) (lf 140202699612319) (lf 3522845)) (node (lf 102815008776339) (lf 7822338331541218279556) (lf 62129454243913) (lf 3473749)) (node (lf 2885984291) (lf 62128917192777) (lf 140203773485287) (lf 3383707))) (node (node (node (lf 13490135177) (lf 131952938975276) (lf 13490135177) (lf 13490135177)) (lf 16040452267) (lf 9150593986187708924056) (lf 140204511772894)) (node (node (lf 5704425477) (lf 2031823) (lf 5704425477) (lf 5704425477)) (lf 1135011022429847708) (lf 1013431976446263456) (lf 3375413)) (node (lf 12684861581) (lf 57729259986953) (lf 62129722712109) (lf 3490145)) (node (lf 10773348923200854310916) (lf 6107603027) (lf 13577312605488510795824) (lf 1105999)))) (node (node (node (node (lf 1106053) (lf 102264782405656) (lf 1106053) (lf 1106053)) (lf 1450149) (lf 14295916693) (lf 2056403)) (node (node (lf 1433759) (lf 109964048269376) (lf 1433759) (lf 1433759)) (lf 11879686289) (lf 15101239453) (lf 3227913)) (node (node (lf 84023517438318590189256710) (lf 125359358771296) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1597507) (lf 59930430971973) (lf 3473729)) (node (lf 53330676293663) (lf 1925315) (lf 139104127639725) (lf 3285391))) (node (node (node (lf 2483200005) (lf 102265050841116) (lf 2483200005) (lf 2483200005)) (lf 129205167055019) (lf 9076798002144061571270) (lf 8389615723)) (node (node (lf 14027071633) (lf 14362001475) (lf 14027071633) (lf 14027071633)) (lf 20669825044) (lf 69825498701855) (lf 3375385)) (node (node (lf 14563877001) (lf 17047683198) (lf 14563877001) (lf 14563877001)) (lf 55531042021381) (lf 61029808136231) (lf 3260747)) (node (lf 123708011454623) (lf 1679501) (lf 62129856929895) (lf 3449251))) (node (node (node (lf 1237127) (lf 102266124582956) (lf 1237127) (lf 1237127)) (lf 8707709976289488437388) (lf 123709622493385) (lf 208915598884972)) (node (node (lf 1677893651) (lf 117661166649416) (lf 1677893651) (lf 1677893651)) (lf 1126002723126591642) (lf 1843297) (lf 3178789)) (node (lf 10477894764999764770828) (lf 56630687899719) (lf 7449960547) (lf 3408215)) (node (lf 10699552938607316860963) (lf 101553901283135817486237712) (lf 8855513644349823500462) (lf 10469212167))) (node (node (node (lf 24740957888517) (lf 105565599039546) (lf 24740957888517) (lf 24740957888517)) (lf 35737416622125) (lf 6376087579) (lf 3162371)) (node (node (lf 117108525670547) (lf 17047347326) (lf 117108525670547) (lf 117108525670547)) (lf 4362559519) (lf 6778806307) (lf 3506485)) (node (lf 6375612447) (lf 12101532526851584983048) (lf 68727060930661) (lf 3375461)) (node (lf 11611185285) (lf 102157552558725185994768402) (lf 132507192107185) (lf 14362001415)))) (node (node (node (node (lf 1204359) (lf 109961363914776) (lf 1204359) (lf 1204359)) (lf 1400875) (lf 119311307415701) (lf 1728691)) (node (node (lf 2214731789) (lf 117660629778496) (lf 2214731789) (lf 2214731789)) (lf 132503030833297) (lf 16980287693) (lf 3244301)) (node (node (lf 118208171532435) (lf 138553498501216) (lf 118208171532435) (lf 118208171532435)) (lf 811075) (lf 13134568226422340206660) (lf 3178821)) (node (lf 35736342732817) (lf 7315529805) (lf 139104396091597) (lf 3408241))) (node (node (node (lf 11074117765) (lf 109961632350236) (lf 11074117765) (lf 11074117765)) (lf 1053944579064422562) (lf 9076798002144061472918) (lf 8523833435)) (node (node (lf 1543675923) (lf 15301640259) (lf 1543675923) (lf 1543675923)) (lf 1581209) (lf 105785658228184424664121374) (lf 3490073)) (node (lf 50031738724379) (lf 125907840344261) (lf 13208364209366475784230) (lf 3244369)) (node (lf 106113677893777) (lf 909391) (lf 69826572574767) (lf 3375485))) (node (node (node (lf 40133852209157) (lf 109962706092076) (lf 40133852209157) (lf 40133852209157)) (lf 7449485359) (lf 119311307448473) (lf 25502392428)) (node (node (lf 5704425491) (lf 138551887888456) (lf 5704425491) (lf 5704425491)) (lf 103916399599773) (lf 193520556818464) (lf 3227943)) (node (lf 1279039888305586188) (lf 127008023060679) (lf 16040960235) (lf 3211615)) (node (lf 11476983971) (lf 132506252353737) (lf 62129856946257) (lf 12482723847))) (node (node (node (lf 95117487743109) (lf 12482895930) (lf 95117487743109) (lf 95117487743109)) (lf 62126769446957) (lf 1794259) (lf 3260675)) (node (node (lf 117108525670533) (lf 126458065109076) (lf 117108525670533) (lf 117108525670533)) (lf 483375) (lf 15504023779) (lf 3424567)) (node (lf 778271) (lf 972891882211819716) (lf 68727060930605) (lf 3506533)) (node (lf 1026915284114751620) (lf 14698602707) (lf 1085498367919390896) (lf 15301927012)))) (node (node (node (node (lf 1597603) (lf 123155503644696) (lf 1597603) (lf 1597603)) (lf 10994520702001000833058) (lf 1540282755446358086) (lf 16712130775)) (node (node (lf 5435957257) (lf 131954281152576) (lf 5435957257) (lf 5435957257)) (lf 132504104607889) (lf 1135030266031145164) (lf 3260687)) (node (node (lf 1253401) (lf 139653278580836) (lf 1253401) (lf 1253401)) (lf 1859779) (lf 13134568226422339960868) (lf 3227975)) (node (lf 53328528744465) (lf 12249124497688531337228) (lf 139104127590573) (lf 3506545))) (node (node (node (lf 13221798021) (lf 117658213859356) (lf 13221798021) (lf 13221798021)) (lf 11068532859376786292772) (lf 136903762043093) (lf 16980599003)) (node (node (lf 10134659219) (lf 16107724912) (lf 10134659219) (lf 10134659219)) (lf 1531963) (lf 140202833862871) (lf 3244315)) (node (lf 102815008792731) (lf 125907571875973) (lf 1108012517094375590) (lf 3342675)) (node (lf 123708011454609) (lf 1958095) (lf 140203907735787) (lf 3473789))) (node (node (node (lf 10268778629) (lf 117659287601196) (lf 10268778629) (lf 10268778629)) (lf 385063) (lf 136904298930329) (lf 8523735135)) (node (node (lf 46730922074117) (lf 14362001487) (lf 46730922074117) (lf 46730922074117)) (lf 139101174472877) (lf 15101321433) (lf 3309867)) (node (lf 103914386186389) (lf 1646665) (lf 9224444023324234498218) (lf 3375457)) (node (lf 6778298403) (lf 8265082710607389065360) (lf 62129722499121) (lf 1597447))) (node (node (node (lf 95118293049477) (lf 123157785346106) (lf 95118293049477) (lf 95118293049477)) (lf 11216124826914795126800) (lf 15101288661) (lf 3350935)) (node (node (lf 954848893111279748) (lf 139652204838996) (lf 954848893111279748) (lf 954848893111279748)) (lf 1040415) (lf 15504007331) (lf 3359035)) (node (lf 14966579355) (lf 972891882211803272) (lf 59930162339885) (lf 3424615)) (node (lf 10847144907794593103878) (lf 1744981) (lf 1007699) (lf 2031623))))) (node (node (node (node (node (lf 286727) (lf 17046757502) (lf 286727) (lf 286727)) (lf 1368229) (lf 186922681532436) (lf 2023635)) (node (node (lf 9961593105864873607174) (lf 139650460008506) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 16174686383) (lf 16980336797) (lf 3547567)) (node (node (lf 5838675991) (lf 16644751446) (lf 5838675991) (lf 5838675991)) (lf 12953559201) (lf 59930162520133) (lf 3375425)) (node (lf 35736342749213) (lf 1794253) (lf 132507057873069) (lf 3441003))) (node (node (node (lf 4630585349) (lf 138548666662936) (lf 4630585349) (lf 4630585349)) (lf 129204227498147) (lf 122610110882003) (lf 16712122584)) (node (node (lf 14026940557) (lf 1597519) (lf 14026940557) (lf 14026940557)) (lf 2523172) (lf 69825498701915) (lf 3227925)) (node (node (lf 1261025489527668744) (lf 138554572243056) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 46734143692805) (lf 129757741613220) (lf 3490121)) (node (lf 88521357631641) (lf 15906480325) (lf 9298240007368015970476) (lf 3473779))) (node (node (node (lf 319495) (lf 16644276252) (lf 319495) (lf 319495)) (lf 8707655931444491223180) (lf 136903762043081) (lf 16846250171)) (node (node (lf 7748434236364146507923) (lf 17046683715) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1126003273486450842) (lf 140202699579551) (lf 3178785)) (node (lf 120409073868947) (lf 8412634141899923931268) (lf 62129454227529) (lf 3490133)) (node (lf 6644080675) (lf 53331750363153) (lf 131407411994799) (lf 3441023))) (node (node (node (lf 7379382255801213173892) (lf 16644407340) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 16040452263) (lf 1794139) (lf 140204511707358)) (node (node (lf 83418980732527781374738436) (lf 16912449615) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 1135012671898615964) (lf 1859683) (lf 3391797)) (node (lf 6936696433977169445004) (lf 57729796874309) (lf 68726792478821) (lf 3514795)) (node (lf 11611185315) (lf 5704933395) (lf 13577312605488242360368) (lf 1695879)))) (node (node (node (node (lf 1204357) (lf 105563317338136) (lf 1204357) (lf 1204357)) (lf 1351817) (lf 117112149942421) (lf 2056371)) (node (node (lf 927837191354318982) (lf 12885549120) (lf 927837191354318982) (lf 927837191354318982)) (lf 16174686381) (lf 16980385997) (lf 3326217)) (node (node (lf 87421443301523) (lf 126458870415456) (lf 87421443301523) (lf 87421443301523)) (lf 565315) (lf 59930430971941) (lf 3506497)) (node (lf 18143888220177) (lf 1925339) (lf 139104396091621) (lf 3309935))) (node (node (node (lf 4630814725) (lf 105563585773596) (lf 4630814725) (lf 4630814725)) (lf 129205167022243) (lf 8191327264458147414166) (lf 8389615707)) (node (node (lf 14027202705) (lf 14362894422) (lf 14027202705) (lf 14027202705)) (lf 20669825044) (lf 52232909938719) (lf 3408153)) (node (node (lf 7969714099905612644488) (lf 139654889193596) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 97926090784102505085681668) (lf 13208364209916567371846) (lf 3293515)) (node (lf 88521223381137) (lf 663631) (lf 69826572574827) (lf 3187075))) (node (node (node (lf 1368199) (lf 105564659515436) (lf 1368199) (lf 1368199)) (lf 1433647) (lf 136904298930389) (lf 208915598884972)) (node (node (lf 46730922074131) (lf 123158724870216) (lf 46730922074131) (lf 46730922074131)) (lf 106115557187757) (lf 53332689952801) (lf 3195173)) (node (lf 1279039888305635348) (lf 98530627489893313900199942) (lf 8255299691) (lf 3424599)) (node (lf 11476967587) (lf 132505178579145) (lf 9372026984762365821102) (lf 10470088732))) (node (node (node (lf 42334217805837) (lf 12482797626) (lf 42334217805837) (lf 42334217805837)) (lf 62125695688749) (lf 6107586587) (lf 3195139)) (node (node (lf 86321931657349) (lf 117661971955796) (lf 86321931657349) (lf 86321931657349)) (lf 532527) (lf 7181492323) (lf 3522869)) (node (lf 253979) (lf 12101532530700077023240) (lf 62129722662989) (lf 3391845)) (node (lf 15369347237) (lf 14430150867) (lf 132507124990160) (lf 14362402902)))) (node (node (node (node (lf 1335431) (lf 10201194520) (lf 1335431) (lf 1335431)) (lf 25841543503907) (lf 14295802005) (lf 1126035161941164210)) (node (node (lf 3288473613) (lf 123158187999296) (lf 3288473613) (lf 3288473613)) (lf 12953460881) (lf 14295867549) (lf 3162383)) (node (node (lf 711652314142883974) (lf 139653010145376) (lf 711652314142883974) (lf 711652314142883974)) (lf 1614019) (lf 13134568226422340206628) (lf 3195205)) (node (lf 53328528777233) (lf 7315497029) (lf 139104396091565) (lf 3441009))) (node (node (node (lf 13221601413) (lf 10469629980) (lf 13221601413) (lf 13221601413)) (lf 1417261) (lf 9076798001593970114710) (lf 114248139091603012690067514)) (node (node (lf 1812111379) (lf 15302418532) (lf 1812111379) (lf 1812111379)) (lf 2040001) (lf 105785658223678075989245982) (lf 3522841)) (node (lf 10404368998033204142098) (lf 112713432342661) (lf 1108016365720846534) (lf 3342673)) (node (lf 123708011454621) (lf 1712335) (lf 110621361578709332567638062) (lf 3391869))) (node (node (node (lf 40133852274697) (lf 11543371820) (lf 40133852274697) (lf 40133852274697)) (lf 3154468903) (lf 136903762026649) (lf 16980484285)) (node (node (lf 1946361877) (lf 139651399532616) (lf 1946361877) (lf 1946361877)) (lf 139100906021037) (lf 1585320401457250336) (lf 3309863)) (node (lf 88521223397517) (lf 7896134315035445444742) (lf 16846266603) (lf 3277151)) (node (lf 8338730055520019054755) (lf 123709085524113) (lf 62129856913489) (lf 12483354682))) (node (node (node (lf 95118293082253) (lf 13893058618) (lf 95118293082253) (lf 95118293082253)) (lf 62125695672337) (lf 2056411) (lf 3285391)) (node (node (lf 702645114753925252) (lf 131955623329876) (lf 702645114753925252) (lf 702645114753925252)) (lf 483359) (lf 15772459235) (lf 3473719)) (node (lf 10805829783) (lf 936859236700815496) (lf 62129722466349) (lf 3539301)) (node (lf 1368103) (lf 14430134419) (lf 132507124760752) (lf 15436144742)))) (node (node (node (node (lf 873787397950718084) (lf 125354526933016) (lf 873787397950718084) (lf 873787397950718084)) (lf 10994736874783114616866) (lf 1540282755446358038) (lf 17114783975)) (node (node (lf 3288604689) (lf 16644571200) (lf 3288604689) (lf 3288604689)) (lf 12550824099) (lf 1008926177527169180) (lf 3293455)) (node (node (lf 18143619768341) (lf 16644882534) (lf 18143619768341) (lf 18143619768341)) (lf 1613893) (lf 129757741859012) (lf 3342663)) (node (lf 53330676293657) (lf 14027432133) (lf 130307497500845) (lf 3539313))) (node (node (node (lf 7231862348606289805445) (lf 123155772080156) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 11068532859376786292748) (lf 119311441764505) (lf 16980598971)) (node (node (lf 12013707411) (lf 2031683) (lf 12013707411) (lf 12013707411)) (lf 1414197357163397146) (lf 123710025162911) (lf 3277083)) (node (lf 120407194837147) (lf 125908377247941) (lf 1108016365720617126) (lf 3375445)) (node (lf 8264866511433774596240) (lf 1712209) (lf 140203907735783) (lf 3506557))) (node (node (node (lf 13490004101) (lf 123156845821996) (lf 13490004101) (lf 13490004101)) (lf 909359) (lf 136903761928345) (lf 1720444884832075870)) (node (node (lf 5704458261) (lf 15033172047) (lf 5704458261) (lf 5704458261)) (lf 139101174472861) (lf 15101321425) (lf 3457325)) (node (lf 10537361549) (lf 44535120453701) (lf 1941613) (lf 3408225)) (node (lf 3020201989) (lf 8855446076609906966672) (lf 62129454063665) (lf 1105987))) (node (node (node (lf 112710479093893) (lf 125356808634426) (lf 112710479093893) (lf 112710479093893)) (lf 11879702701) (lf 16980386011) (lf 3416479)) (node (node (lf 1237015) (lf 123159664394326) (lf 1237015) (lf 1237015)) (lf 11732696719620588290078) (lf 15772442787) (lf 3506491)) (node (lf 14966579351) (lf 745549) (lf 68726792233005) (lf 3457383)) (node (lf 11745419427) (lf 186922681647172) (lf 811091) (lf 2031751))))) (node (node (node (node (node (lf 286739) (lf 85772107743256) (lf 286739) (lf 286739)) (lf 1450151) (lf 119311307530437) (lf 2023603)) (node (node (lf 1302673) (lf 12885450816) (lf 1302673) (lf 1302673)) (lf 132504104607919) (lf 15101239501) (lf 3178761)) (node (node (lf 5838659603) (lf 138552827412566) (lf 5838659603) (lf 5838659603)) (lf 12953460897) (lf 59930162520101) (lf 3408193)) (node (lf 35736342749209) (lf 1925325) (lf 139104127639781) (lf 3309933))) (node (node (node (lf 2483134469) (lf 139648178307096) (lf 2483134469) (lf 2483134469)) (lf 129205167038635) (lf 119311441748167) (lf 2056315)) (node (node (lf 14026940553) (lf 14227767363) (lf 14026940553) (lf 14026940553)) (lf 2523156) (lf 69825498701911) (lf 3227927)) (node (node (lf 10805780631) (lf 139654083887216) (lf 10805780631) (lf 10805780631)) (lf 55530236715013) (lf 1892455) (lf 3195211)) (node (lf 106113677910173) (lf 13758931085) (lf 9298226494919463764140) (lf 3506547))) (node (node (node (lf 581639) (lf 138548935098396) (lf 581639) (lf 581639)) (lf 8707709976289488486540) (lf 119311441666201) (lf 16846119099)) (node (node (lf 1220629) (lf 17047249022) (lf 1220629) (lf 1220629)) (lf 1126003273486385306) (lf 8265145767599913156766) (lf 3244321)) (node (lf 981871590655615122) (lf 8412670172895966150788) (lf 1925227) (lf 3539285)) (node (lf 2886000675) (lf 62128917192721) (lf 140203773485231) (lf 10200743943))) (node (node (node (lf 1155085) (lf 138550008840236) (lf 1155085) (lf 1155085)) (lf 1071953480082866342) (lf 6376087635) (lf 140204243271902)) (node (node (lf 86321931657363) (lf 16913129596) (lf 86321931657363) (lf 86321931657363)) (lf 532539) (lf 6913040483) (lf 3424565)) (node (lf 1302559) (lf 44535120437257) (lf 59930565189677) (lf 3539297)) (node (lf 15369281699) (lf 6107619411) (lf 13577312604388730732592) (lf 14227767303)))) (node (node (node (node (lf 1335429) (lf 10201096216) (lf 1335429) (lf 1335429)) (lf 1450121) (lf 14564368581) (lf 1859795)) (node (node (lf 1187857) (lf 13893107776) (lf 1187857) (lf 1187857)) (lf 106114751766673) (lf 15101173917) (lf 3178765)) (node (node (lf 118207768879251) (lf 131956428636256) (lf 118207768879251) (lf 118207768879251)) (lf 581699) (lf 57731139018789) (lf 3522881)) (node (lf 35736342732825) (lf 1053962173398220994) (lf 132507057823949) (lf 3342703))) (node (node (node (lf 10000343173) (lf 10469531676) (lf 10000343173) (lf 10000343173)) (lf 837765199746654370) (lf 9076798002144061571222) (lf 8389615675)) (node (node (lf 7674638256168252833928) (lf 15033172035) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 319511) (lf 69825364418591) (lf 3424537)) (node (lf 1269787) (lf 97926681079912863791333380) (lf 13208364209916567371814) (lf 3342667)) (node (lf 106113677893785) (lf 647239) (lf 69826572574823) (lf 3219847))) (node (node (node (lf 1630343) (lf 11543273516) (lf 1630343) (lf 1630343)) (lf 3288719399) (lf 123709622493337) (lf 25502392442)) (node (node (lf 1946329107) (lf 131954818023496) (lf 1946329107) (lf 1946329107)) (lf 106115557187741) (lf 193520556818512) (lf 3227941)) (node (lf 1279039888305635340) (lf 98531217785703672605851654) (lf 7449960491) (lf 3490135)) (node (lf 12013838499) (lf 132506252353741) (lf 9372022478413690945710) (lf 11543085063))) (node (node (node (lf 9887797112474236461060) (lf 13087752250) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 62126769446959) (lf 8255135771) (lf 3227907)) (node (node (lf 117108525703317) (lf 123159530176596) (lf 117108525703317) (lf 117108525703317)) (lf 532511) (lf 6913024035) (lf 3359031)) (node (lf 253975) (lf 12101532530700077006856) (lf 62129722662957) (lf 3424613)) (node (lf 15369281669) (lf 14698586323) (lf 132507124990128) (lf 15033171975)))) (node (node (node (node (lf 1335443) (lf 116558433779736) (lf 1335443) (lf 1335443)) (lf 32438613270563) (lf 972894631594852500) (lf 17114800375)) (node (node (lf 2214731785) (lf 125357211287616) (lf 2214731785) (lf 2214731785)) (lf 16174817457) (lf 16980287645) (lf 3211535)) (node (node (lf 963857191877664902) (lf 16644866148) (lf 963857191877664902) (lf 963857191877664902)) (lf 1630403) (lf 13134550210374361710628) (lf 3227973)) (node (lf 53330676293661) (lf 5167947789) (lf 132507057627309) (lf 3457393))) (node (node (node (lf 11074183301) (lf 13892812828) (lf 11074183301) (lf 11074183301)) (lf 59926672416805) (lf 123709622509781) (lf 17114833147)) (node (node (lf 5570207763) (lf 15436636262) (lf 5570207763) (lf 5570207763)) (lf 2039961) (lf 123710025195735) (lf 3162395)) (node (lf 10404369013426501156891) (lf 125908377215173) (lf 1108016365720846502) (lf 3227987)) (node (lf 123705863905425) (lf 1695943) (lf 110621361574202983892762670) (lf 3416479))) (node (node (node (lf 9740205138888510980100) (lf 13892943916) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 385067) (lf 136904298930377) (lf 139105000063164)) (node (node (lf 46731190542357) (lf 14227767375) (lf 46731190542357) (lf 46731190542357)) (lf 139100906021021) (lf 1585320401457250336) (lf 3195179)) (node (lf 103914654638235) (lf 8486430125394151096454) (lf 15906726059) (lf 3318163)) (node (lf 1351717) (lf 132505178546321) (lf 62129856913457) (lf 12885426183))) (node (node (node (lf 112710479126669) (lf 116560715481146) (lf 112710479126669) (lf 112710479126669)) (lf 62126769446929) (lf 1794203) (lf 3293443)) (node (node (lf 954848893111279762) (lf 16644735060) (lf 954848893111279762) (lf 954848893111279762)) (lf 1040443) (lf 15369789603) (lf 3506487)) (node (lf 14966595743) (lf 972888033719779464) (lf 68726792429645) (lf 3359079)) (node (lf 6912532515) (lf 14698569875) (lf 132506990543024) (lf 16107044871)))) (node (node (node (node (lf 1089541) (lf 126454038577176) (lf 1089541) (lf 1089541)) (lf 10994736881380318601250) (lf 1540278906820018198) (lf 17114783959)) (node (node (lf 5436088337) (lf 138551351017536) (lf 5436088337) (lf 5436088337)) (lf 12550824083) (lf 1135030266031079580) (lf 3326223)) (node (node (lf 1261025489527685140) (lf 138553901154406) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 46734412161093) (lf 129757741858980) (lf 3408201)) (node (lf 53330676293649) (lf 1712333) (lf 139104127393965) (lf 3359091))) (node (node (node (lf 1105927) (lf 125354795368476) (lf 1105927) (lf 1105927)) (lf 11068532859376786243596) (lf 123709622509769) (lf 17114816747)) (node (node (lf 14161191059) (lf 2031811) (lf 14161191059) (lf 14161191059)) (lf 102816351084699) (lf 140202833862815) (lf 3326235)) (node (lf 102814874558611) (lf 125907840311429) (lf 62129454243941) (lf 3391829)) (node (lf 1335331) (lf 53331750395977) (lf 132507192058031) (lf 3539325))) (node (node (node (lf 10268844169) (lf 125355869110316) (lf 10268844169) (lf 10268844169)) (lf 16040468655) (lf 8265118743802991411352) (lf 1148555360443678942)) (node (node (lf 1946329093) (lf 16107823216) (lf 1946329093) (lf 1946329093)) (lf 139100905906333) (lf 123710025179345) (lf 3522861)) (node (lf 12684894365) (lf 40136939708425) (lf 62129722712165) (lf 3440993)) (node (lf 6778363941) (lf 1728595) (lf 13577312605488510992464) (lf 1597575))) (node (node (node (lf 112711552966797) (lf 131953878499386) (lf 112711552966797) (lf 112711552966797)) (lf 106114751783085) (lf 15101288605) (lf 3449251)) (node (node (lf 1677910035) (lf 125358687682646) (lf 1677910035) (lf 1677910035)) (lf 1581121) (lf 8634112179769926238370) (lf 3277119)) (node (lf 999887088878043286) (lf 876621) (lf 110016382146554406048989228) (lf 3506535)) (node (lf 15503515811) (lf 186922681647124) (lf 203417839222866) (lf 16912449543))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 94568200896536) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1368201) (lf 14295916741) (lf 2056419)) (node (node (lf 1433745) (lf 13087801408) (lf 1433745) (lf 1433745)) (lf 12953460909) (lf 16980386005) (lf 3211529)) (node (node (lf 5838725143) (lf 139652339056726) (lf 5838725143) (lf 5838725143)) (lf 106115489988768) (lf 55531981545509) (lf 3440961)) (node (lf 53328528793625) (lf 1794243) (lf 130307900350637) (lf 3211631))) (node (node (node (lf 4630618117) (lf 94568469331996) (lf 4630618117) (lf 4630618117)) (lf 102816082649251) (lf 122610110881991) (lf 8523849851)) (node (node (lf 11879587985) (lf 14228676692) (lf 11879587985) (lf 11879587985)) (lf 20669825044) (lf 53332690001951) (lf 3277079)) (node (node (lf 14563877013) (lf 16913465468) (lf 14563877013) (lf 14563877013)) (lf 55531042086981) (lf 61029942616103) (lf 3244363)) (node (lf 123705863954585) (lf 1941709) (lf 1957999) (lf 3252619))) (node (node (node (lf 1122439) (lf 139648446742556) (lf 1122439) (lf 1122439)) (lf 8707709974640019669132) (lf 136903762043033) (lf 2072701)) (node (node (lf 15944596496403) (lf 116561655005256) (lf 15944596496403) (lf 15944596496403)) (lf 9224218816401005428890) (lf 9371954918371161129118) (lf 3359011)) (node (lf 1286173) (lf 1630279) (lf 7315742763) (lf 3359063)) (node (lf 6644129827) (lf 101553310987325458780586000) (lf 140203773452463) (lf 10201653272))) (node (node (node (lf 24740957921293) (lf 139649520484396) (lf 24740957921293) (lf 24740957921293)) (lf 1450033) (lf 8255168603) (lf 1148555360443678942)) (node (node (lf 117108257235091) (lf 17046683727) (lf 117108257235091) (lf 117108257235091)) (lf 4362559535) (lf 7181475939) (lf 3473717)) (node (lf 270367) (lf 12101532530700077023300) (lf 68726792478765) (lf 3342691)) (node (lf 125905692565667) (lf 5839151123) (lf 132507192107217) (lf 14228185172)))) (node (node (node (node (lf 1597573) (lf 13087473688) (lf 1597573) (lf 1597573)) (lf 96768164659336) (lf 14564368533) (lf 1859763)) (node (node (lf 1140957193) (lf 116561118134336) (lf 1140957193) (lf 1140957193)) (lf 132504104607917) (lf 16980385949) (lf 3195149)) (node (node (lf 118208171548823) (lf 16644833376) (lf 118208171548823) (lf 118208171548823)) (lf 680003) (lf 59930162274341) (lf 3547567)) (node (lf 53328528777241) (lf 5436448837) (lf 132507057823917) (lf 3375473))) (node (node (node (lf 13221568645) (lf 13087506460) (lf 13221568645) (lf 13221568645)) (lf 1053937981860438178) (lf 9076770979996205891734) (lf 8523833451)) (node (node (lf 1204243) (lf 15033983072) (lf 1204243) (lf 1204243)) (lf 20804059158) (lf 105784551419033653416149022) (lf 3473689)) (node (lf 32437539397651) (lf 97926681115943859833552900) (lf 13208337187768711561254) (lf 3457357)) (node (lf 123705863938201) (lf 778319) (lf 62129856897071) (lf 3277179))) (node (node (node (lf 1122313) (lf 13087637548) (lf 1122313) (lf 1122313)) (lf 401455) (lf 136903762026697) (lf 208915598884972)) (node (node (lf 46731190509587) (lf 16644636744) (lf 46731190509587) (lf 46731190509587)) (lf 139101174472891) (lf 1585320401457250336) (lf 3211559)) (node (lf 1279038238836817932) (lf 98531217821735768159698950) (lf 109412288176133265261609002) (lf 3539287)) (node (lf 15235063971) (lf 132505178579089) (lf 1974385) (lf 11543830572))) (node (node (node (lf 9887797121270329483268) (lf 109963645616186) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 35737416605713) (lf 1827035) (lf 3252619)) (node (node (lf 117108257235077) (lf 125358553464916) (lf 117108257235077) (lf 117108257235077)) (lf 1040449) (lf 106993846205060452603936802) (lf 3408183)) (node (lf 6375596055) (lf 119311039013061) (lf 68727060930637) (lf 3457381)) (node (lf 125905692565637) (lf 14295916691) (lf 1085498367919390896) (lf 15033491552)))) (node (node (node (node (lf 1597587) (lf 117657945423896) (lf 1597587) (lf 1597587)) (lf 58826892337187) (lf 1761367) (lf 16712130791)) (node (node (lf 3288473609) (lf 126456722931776) (lf 3288473609) (lf 3288473609)) (lf 16174686353) (lf 16980222109) (lf 3244303)) (node (node (lf 963857191810515078) (lf 138553766936676) (lf 963857191810515078) (lf 963857191810515078)) (lf 1728707) (lf 13134568224772871192612) (lf 3211591)) (node (lf 35736342700049) (lf 7315496973) (lf 139104127590605) (lf 3482023))) (node (node (node (lf 13221666949) (lf 116558702215196) (lf 13221666949) (lf 13221666949)) (lf 11068262641749675245580) (lf 119311441764553) (lf 16980599019)) (node (node (lf 10109185061857406386195) (lf 16107044931) (lf 10109185061857406386195) (lf 10109185061857406386195)) (lf 16644571288) (lf 140202833862875) (lf 3195163)) (node (lf 10404369013426501148690) (lf 117111478853765) (lf 1071983720075411622) (lf 3277139)) (node (lf 123708011454617) (lf 1827023) (lf 132507192090855) (lf 3441021))) (node (node (node (lf 9731907717) (lf 116559775957036) (lf 9731907717) (lf 9731907717)) (lf 7449468971) (lf 123709622395033) (lf 2089087)) (node (node (lf 1677893637) (lf 14228774996) (lf 1677893637) (lf 1677893637)) (lf 106115557073053) (lf 193520556703776) (lf 3244331)) (node (lf 10805813403) (lf 8486466157489704943750) (lf 16040943787) (lf 3342687)) (node (lf 3020202019) (lf 132506252353681) (lf 62129856716849) (lf 12886007872))) (node (node (node (lf 112711552868493) (lf 117660227125306) (lf 112711552868493) (lf 112711552868493)) (lf 11215908654132681342992) (lf 14967070875) (lf 3326211)) (node (node (lf 954846693886673028) (lf 138552693194836) (lf 954846693886673028) (lf 954846693886673028)) (lf 1040431) (lf 15772475619) (lf 3522871)) (node (lf 10671579287) (lf 972891882211819656) (lf 68726792429613) (lf 3408231)) (node (lf 6912598055) (lf 8043744303020015894674) (lf 1007715) (lf 16107233392)))) (node (node (node (node (lf 1409359877) (lf 131951596797976) (lf 1409359877) (lf 1409359877)) (lf 102816082665643) (lf 1540282755446259734) (lf 16577781975)) (node (node (lf 5436219409) (lf 139650862661696) (lf 5436219409) (lf 5436219409)) (lf 102266595197074) (lf 1826911) (lf 3358995)) (node (node (lf 1261021641035644936) (lf 139653412798566) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 55530505183301) (lf 125909249589412) (lf 3424585)) (node (lf 87046200935750735069642768) (lf 15906513101) (lf 9298240007368016167116) (lf 3391859))) (node (node (node (lf 73735) (lf 126454307012636) (lf 73735) (lf 73735)) (lf 6936768500368374268044) (lf 136904298930391) (lf 17114816731)) (node (node (lf 10403111059) (lf 16912449603) (lf 10403111059) (lf 10403111059)) (lf 846779546229620890) (lf 140202699612375) (lf 3490077)) (node (lf 120409073885339) (lf 125908377182341) (lf 57731273498697) (lf 3424597)) (node (lf 2617548835) (lf 62128917192781) (lf 140203907735727) (lf 3359103))) (node (node (node (lf 13490069641) (lf 126455380754476) (lf 13490069641) (lf 13490069641)) (lf 11745452199) (lf 9150593986187843240088) (lf 140204511772910)) (node (node (lf 5704491029) (lf 2031695) (lf 5704491029) (lf 5704491029)) (lf 864795044787617948) (lf 15101272273) (lf 3178801)) (node (lf 12684861589) (lf 44535120453641) (lf 68727060930667) (lf 3473761)) (node (lf 6778298373) (lf 5839167571) (lf 13577312605488510992432) (lf 13422878792))) (node (node (node (lf 918820095555379332) (lf 16644522042) (lf 918820095555379332) (lf 918820095555379332)) (lf 132503030849709) (lf 16980336853) (lf 3482023)) (node (node (lf 2080579607) (lf 126458199326806) (lf 2080579607) (lf 2080579607)) (lf 4362477601) (lf 1876069) (lf 3326271)) (node (lf 1318945) (lf 12175328519692063703106) (lf 132507057873125) (lf 3539303)) (node (lf 15503581351) (lf 1531270608053633044) (lf 2056439) (lf 16912539772))))))
set_option maxRecDepth 524288 in
private def p2485735 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x37c54a4ac98c4e1932563c5f90c912b16086842c958707ac4f54ac18c4e2ab255fc5f30bea0e9c2a8838c957b11c4237842893970e841ce83708cfb19f4151466586260c541b842938526272a331c6650bfe198a55dc57f157313cc28e49cf87720ecc2f947438e86273c3284ab78c9a17e41fd4ab587be1072559c3c10bc92ac655682a4955f13c44e14aad8dca286c3264aab81f6127c2164aa989e213cc2e64aa78aae08ba552c1ed0a392a8e0f18221047d2a8611081d2953f0f942508418953b1edc3244a9b8f5619a400347158f4e1c5254cc2b51015271e081811e8d131e9c34449c38c3616ec299474b93861d2a3d9c9c70f652a5e06f83df152b0a94549c96b07f91cb6396837e9523036c4b8c123054325c41504a8f8242254c1804a8d81b62a2e09186b18d621d8c37482a49513034c1524a8787860daa542c06106e92a0e2a08323150614bc29581f50b522512541c4eb09da2512540c5f907f929fe07f80fd12a1299e1908a6694fb127c2194a7b8eda1442498c98f0bc90a361a4852e84fb0a3413e808a84ef09dc498808294f31dbc2884a77878227660c784d68edf27643b746ad8d5a1ea453ac75d14d529ce2b4864a8d671ea435646838d061aca34ac695010529c6272852a94df0ad44944a6d818a0a92535c3c109ad1c9e393837e8e7b25c439e4a6987be0fea533c4e50a2129961ef80db07f9298e19085430a3126f60cd811c8d03037c52d467f854a1ba434087430dce19fc3b7832113792986081811c937b26f428a4a5f8c6a18ec4418a5f05ca227a52fc63514bb0acc49449c18642270252dc3210805296615a882494af09c41804a5583d61472529c51b14a30c6c2014a4f88aa188a526c0db07fd292e14a85f48e53165c28e467386fe19cc394423180fa09220e8c25f03a208c2524c7630d61251e279894694830ce428f495392a61ab233ec6e50dce19f433f87b70ede2902523c2d3044a091a522c4f11465290e0208043055d29062898a3f8bee192a4fdc655074227ea51ec0db05551d1e3e087468dfb1a643c486fc814f05d4053808a8d43001c07186690f561a8251dc4f113ad28e60f6833f0a3d28de2dc85810bd528d64ad8a1e9467079428e47bf8f7e1f043704a318506022a517c57f145b13cc28d4a2b81de1052514c4f903fa14e2513c6070cbd279e31a89e685330a64142808a944b07dc0fa8950944709d4510c3c50bc9287e313864a943b0aa44ad864a94371ea43db436986d202641b34a1981b60a9250bc5f7142b252c28a4a138b7e0a0c2f94a118f6e1cfe3d4873e93c31b94374867d0d021edc3a189e0941f0cd428d4a0d8b5a1772505c35108651c96392837e8d7f1a0435f4a09912a162c44c4a07897218743304a0585ea227a501c221058d280617782c313ff18ec320892a93fb09ec0454159858205641644547846e08f42a3821c93f718dc31c838c88d311a426949f9936227de40582b3104127d64b583fe93e7185431149f192d60aa24f7c4f10a3527b62cc851c93d713c428f49e98b1614724f3c5bb0cbd1b8e155867b8cf61b8a4c9c3510c3e10ba33dc67b1325279631385770c95278e316864c93c310042fc864c93bf185c30c835693bb180428e49db8bfe0b0a4ecc7970f71275e19a851e93ab006c189831506e9274e153894f0a2927463b787970e81273e3b187ba939b079428f46c18d061b0236dc7970db5272e140808a8ed71e443da876a93931dac33d87910bc9271e33d875b09ad27162c98654938719f43ae49ab8c1a13d44d5841493830f7c1ff49bf8972187421646b78f5a1ada4dec5fb07fd26ee4dd8287051622624ddc84b052a21824dcc5990ca926de0f5820e936b24dc38246d58f5a1b52453c8a7003526ce1e8837693630ad44d7c2b1113526b63f388d7011526ae073801a93530fbc061476d8f521db2436c86d0fa6006a4d3c67d0e7e100a4d2c45b088a240a4d1c2950be5268630b8622933f13d428f499d82f205124cdc08306fe1a543d6872493330e2c24e44058c1a101428f495792ae0c024cbc70b0ec31d8c3b0499589a21ecc3da875a93271c14180499187d610ba4c7c9550f211de63d487788def1a0c37b498d8f821efa4c5c4f10a6926260bb80bf0225261e25284d0930b19ec150c6e30541260e15a881093030fac216497f8f861bc63d486f092fb1f0c4bdc7a90e9525e61f6861292ef163c1488249014617d2375c6830dd525d61f5842892e7047c37189718f6a1aaa4b7c55b0c951e762fe864d0f3a1f043d8496d92da1edc33e86e50e7e0a8c28683fa92db1944285850905460fec4b5c9590dd125a63ce85fc92cf0f7c1fe46858106015434987ab0d091a7603982488cf3020c33c869c92cb0774151496383a208024b0c58f0a39111e22388c892bf193c4aec2a512b724fc3db49598d021d0a4abc70512ab1ed43d943f587ea184a3bac7c10ee91bb63e086ec92a71ea43834951800e020c33587ad0d2919be003866d8cde19b24a7c6e7129b1e5c3b7494b8ede19fc37382a28e1b1a0c38649498f6a1cf24a3c47b09160e324a2c00706fe19b43d3872692871c1c4a0c2a3127f19f4372493d87ae0a5c2f9493b800e19e433b49398c5a192a49bc7b50dc524d614585ec9267020c13c89318d261eac36f43898712006a497c1f70b5e14b2496c3bf09ad) (q (ReplayFast.packedGroup 6 0x24ec1f180cb07fd235e4728019001e005c3d047ab91ae1eaa58dc6370c7222f258cc8bd0b22226246ec5930b3a237400c800f002e006a58bc2f905ee1a520c9c19309ad2c56020803f02410e3e1c7840296270c5c18c861296230eac1d784d4961f0efc2664b0d87c20a42585c30f06160ffa0b7c18502de04720d0c6c303412c26187831105212c1e5808519064e1c4a582c56b0e4d2aa60c783c115512c0e2d6865a96031574273851295ff0f841fe4afd8662146a57dc04f02451eae00787aa917b223445e477b801e1dea57cc041007e047a33dc67b05492bde38c834b054e14ac57ac7350dcd2bce07d811e95e3066c0c6883a95df1d1c3544aa99552178a576c0d507f9098e299853904c6172a4bec65b12fa1062554c79915071d8426b4a7f8cea1c641a64a1b87be2a4a4edc4e50a5d21b6007886c910f003c44347dd8fba0a9a4b1c4a30952266a10ac21509da07224a9c3e301fa02da3a6c00f0e9923161f183fc9183110c44448bd8032005c0078794917315b453148b58886188a459c6070cb922be39086ae91570efc4cd48a78a9a001c36c821a8e9b005c00c874c90db006400b886c8ef7006400b877a8f5700643d544af8ea612ba451cae71143127c33048878032005c3cb43238646100a427c4f1105f147c28e83a300c5203e4a9812282ef186c2e08532817f05dc05f81168fff0b44039823e8fef24240ec87f3915a236c3f689508fe309b42af899a8fdf0f5c2fa47eb83e60abc07d87e7840e04aa34ec2d10d391f8e11086b900311f8614e8a1b002d1f7e14e8ad1092604f400b864305851f7649b86ee8fb710ac216861f06a91f662798612870f0a7414d83868f9f015c05647cb8c0a276a085c29d07de042c0a080c28f8304e415f47b585360b1a3d7c609082914de29b86010a751eb646b8221044a003c3d5c0170f111ea64468225001e22341108225002e1e523d3c62d1439006e3fb801a8f471fbc3d147a18ffe1e823cfc7c70f3d1e5e3fd87968f2b1f5c3ca47898fce229a3c1c7eb0f111e063f987828ef71f2c3c047638fe21dea3aac8030ec51d363e787548e4b1f7c3a6438d8fc60e32380c7e10e4900f601e8700862b013418a43098fb60c221a0c3b506811e96025896286af0ed41ab4353876a0d4a1aac3b506a90d3e1d6834e869b0eb41a6434b875a0d2a1a7c30d069d0d36186834c86970c341a5438d8fba0e3200cc0190719003e007838c802f005c1c6401b9172006a3d1c8af00351e86460801a8f3f203c00d4797917a006a3cac88700351e26455801a8f0722d400d4781905e006a3bdc8b300351d8e462801a8eab213c00d474d9142006a392c8a300351c063ec801a870f0e1c00d4315862a006a184c30900350c5e18b801a87030e0400d43138626006a18cc31900351bfe38086fe8d7b1c0435e468b8e021a2a1bfc75506fd020e3aa8082800f1d5400346718f1219c21f4c7a707d11b463d386d08d9b1e9c36646a58f4e1a92351c7a70d451c663d387188e271eb4392466b8f5a19aa387c7ad0e251a3e3d6868e8d271eac34946b58f561ad236ec70f0db91cae3d4872a8e3f1ea438f46c78f6a1b1a39cc7630e991c8e3b1872287331e5c1cc47378f2e1e5239ac7970ef51c863cb87208d3f1f0434f41c98f82072205bc7c1016d18ce3d786328bfb1e8c2fe472f8f4a17f2395c7a10bf91b1e3cf85fc8a9f1e0c2a7469f8f02153a1f4c73507d11a6e39c83e88d2f1cdc1f443998e5e0e621bfc72b06fd072636381c8816f1a7c05b40838d36020a349c693010519d634b8082800f19d400346718ce2001a4e7c31d150519964e78664948f010453f49fb862627ea4d5c31913551a1601f8684928f0c644a349df8b12291a0fcc04303f10fa618783e88b670ec42d943c987560f22196c30b065916d61d885b489670ebc25944af875e12ba258c3af09610cbe185832e86570c2c1954055807e01521a7c045069d0d36022834c869701141a543c787560f1a084c04102110f661dc8aa8814f0edc0534341862a277a031c3130681011e023806287670ecc1ec43db87660f6a08bc049022d044e0248112822b012408a496384be258a2e4c3b90b9108060258200898f0edc26343f7862e0fda1a1c3130685172e1dc85ca89fb0c6427e44c5876e13121abc31506ad0d4e18a83528b9b0ee42e64355862a0d52553c261154d2626024898895d72a043264ae98c3e0d442994ae787be040c20d4a8586a22a1234cc69901052b96278851c95c7040c43b466b8cd6001a3dfc7bf05492b1e111824093fb127c33346f98f821be24b4c28913f919a600381e10cd21eac3644767958e0ff2148c7c112d109fe148827f011504ce09982ba8cef07cc15744ef800e13bc33b87010ecd2b8611082c08d73190c160466d8266001c33686b895bf07541534add88e611bc3304adb92b60aaa50dc643044a0b02372ca1b0dc92b662dc865e95af163c2914ad58c8615442aa865f0c0a0b02361c6c301050d6e266835b08311b0e34987ab0d852b4e2c78ab183d6148a513c5c10cbd10c606f8ab0885710ac30184308d971eb436549c38c3e0d4421846fd85f61bf404146998f121a62162c5bb144e270a15fc2c50c160afa50dca1b13c52b46239847505852afe3138ab08ccb199455f434586260d12567c5bb0be52b360bf83069597) (ReplayFast.packedGroup 6 0xbb417586930d0a1b7c26b83c104f20a8c0eb8bc290eb0e4433d8881012e1f4443588710adf0bac176856e90df18a42b3864a8adf1a4c36f864d0ca218a4315856f133615ec13c46af87222dec33d888110e22f64382870b129225543b086af10f2066c437887512e6193426b80d90bf202641fd82eb05da0d94342486f96f62f6438289370e061bb41c887d110d621c44f98439089e21dc437810305da014c02882a3055e0bac0df8bc297b32dec5718b9f90f21abe35788751657112c4f94ae383360c02357c39116f621c4414887702060f7c06d8a1916c60bac17686e10dd21d1c5248959156a0474526819706ba1a121c8c6af10ee0e445cf8829887e27ca357cb7b02060e4415988690d5e2a3c0c6882917b21fc45bd4391856621a43578b7b10f2066c18087070d662b8c438886b0cf622045bd86af056621a443c841703360c0438587610e0e1acc382895509a22cac26b89570c9a0e4431386290c5619cc3a984b295c72b8c0904bb58ad2287a357c6af16f619ec549888092e725544a48aea8fe3040c06d897314311abe43a86af10f2112c3f84b9f91062a6e15982ef10d11b2604380468d5f2f6c5bd87d110d621c4159886903361fc421c844f151621dc43780d70192040c09086a90d561abc37689370e420abc15182eb037e19ac54d8bc30d9e1b2404f826f03f2078429f8bb48fe30acc4348b9f0c4515be2b787f097b70acc176886897b3122443a4bd7856621a25eac349083d2f4e3a884b0971b05ec0894a65820629945c682ae97a3040c1a48b91083a17ec1578b5d0a5d2e463a786f7055d2dae5c88966932310e430c8b6b132205ec23784c6979f040c1a48ab4978b047c06580d90cd52a7e3158a9f178a193253cc6510bf629e25e6c60308292f2e315864c979315bc3284bc786020bb4175819d13352f164aa874897672ecc26644a1894e12844cd4b4f893e2d3a5e1c6950cd62f0606482a4926324c43284bbd8ae21942549c0db12ba036c3268a190bf22a4a2afc55f17792efe13687f113362ef6314864a932b26543264b3f87821504506436d967e0db25ddc75b177325543284bb78a822ed61a4836a97671d2c20c4a718a7a16b4538476f8ede19425bfcb7f083d2ec627a851f0a3a165c0314baf885e10a40bd80b902252eb61ab844306a92eae349868d00d92e961e084d4974709d418049bd8b3226f243ec62f10f92c161ef8418937b07ac57248ab8aba2c1243ec631133521ee2fd852a90db18c432d4849866e28aa3e9c3c511551cf613385e28cf719ec43e82b310d21cf443c82b51012066c3e9886d10ee186445a862310de10e443a80db14322db437486e7149225643b0894d137a03ec42483fd14b6100c1ee887b06360d9428d84cf09e2127c1aa84329093156c2c9858b109221ec5c3c1dd064229342fd851690db19ec43e82b3056a20245ca8b8710ea21b424a82de87b317d42f5825d07b12e4e1a3841e8cf71cf443c8ba510de0f041598869056a20240cd867b10ea286454186e88cf70acc434867b04e2212415a8809170e21dc5d18b92970f0acc434873d10f2066c0818b9510ea2e1c16e88291753034c5d3c6b102392e965d182b5116a188c4048877089e2e5443a4ba3856621a45cfc61505de220a269c19509a519ee15988690e7a21e415a880903362e7c41480d30cf52e8649b82a4973f0ad44048b9f092a21d25cfc2b310d21cf443c819b136b26d41804b9d832a037c33d4b9b8c2e2e16227862290db2e142c0886c973314ac3be87790e721f0c20c85f916992e5e2a8865e81f325ac52d40f581ea002c07c4b9581b6286c50c48b58c3222d25c9c4390c452e464a48748971f1ce4374473d85661cf25c6c9590de92e2e0ee82aa8e7b1cf424388748e7b21a45a3887707be123c41482b51012040c06a818d07fa1cf408e4b8992d628f25c3cb850b1221b25c2c6550c6e21b2439c41b15de0472436c87308fe21b25c1c18f023927ee2c5865513f6181c28d4b818742148a5bfc7390ef92df62a88654969f2d3c32e4b7b856a20225bcc1e703de0e225bbc4f10a7121b6248886c96eb114420a4b738e561eda5b8c0db15292dbe4b582a496db066c54649b5936a28625b5c619087225d2407c0d70dc60c04010880e8057035c5b181230d5624dc4a482a7005629325b4c1df054d2d8e010802316c52b8614d8ae096cf0a7409e82c294630a5c5184b6580a225425b1c9f5054d05ae0a5815102d601bc347869496c329243b0811d155613425afc3d106f12d7639a86f296b70f941f389448957107420f83e70cde12aa5acc22b03a512ae39384ab0ce92d5e19a851f16ab183420a495792ae19425a9c5c50cbd2d46359875c969f169c2954b4d894a196a4c7c64b131e17725a5c64b1693256c1514b478c3210fc3114b4587fe1cf408f4b438a2217ec1fd4b4187c22cd43264a4f8c2a293a4d3c9a70c912cfe3908740967b0f1459dc19909ad15262a4829096731c7c3db4b3785e60bc433a49a7934e1eda59ac7b70e7e0fea599c3e307fd2cc62738510965f16e431e865c965b1c9c274866e8f0b1b5434a457d8afa0dfc3c24b2b830e03fc0904b2987560ebc2664b27861e0c2c1fd4b2595f22c2c4cd4b2380a6048a505c61f14152c862d4852a963f09641574b0796022c1c2b58712963b15ac2ae850f0e5a))) (q (ReplayFast.packedGroup 6 0x1ba43ba8723139e30a23b4c601105d00be310802e8bb30f0c0cc836b115e0482017c6150f0e24642ec801d10060d0430c89070c2e247c15a8825005e03140788037005a211c25587470ed20dd446947698206239c40088c3069214fc5e881f703ea107c20e817107ca0f9c33587510d2a12c41e18053185622bc1b544ab8dc20a92017c6150c32241c2ec82b5104a040c25587871232007430b891f11ce20044618603082a0c6c19b802f11a60d2429f8bd103e607dc0fa82b3041e227c59c87690ee21d1c391841d06d20bb41f389509673185430b891f0f0e246429f8619120e040c27285150a220774433828b124a15a44958495090e211c5788ba88957185430185d9007200d420a8453104a1e1c48c844f11a6112c48981d503d212aa3c3c5d903da176419f86010a3d1dbe11282c68bb3308430a86030bb224643b7835917ca20946198b3903aa2fb41a1844b12261e1c255c4ab10cd1e1e30a85ff03c60b445b387548957185430b891f0c32241c29f8bd103ea07dc08188e71002230c25580c901ae19ac3c382a30a7e0d2437086e710f6253460a8bff187315942d944ab8a7e0d2427282a70dc21ba437387471492253408e8c15184606642554bed967230cc30a8c2101d21d540e58158967330cc30a8c210bb21dbc1ac8be5104a185c48f89190a7e186448386050c022fb4074875517a206f40f981f703a6088459c4c338c2a2d9259cc86703ba2ce25f6c5d90ede0d64301862106852f96301845301da0d0a59cc53f0692139447388011186031407682a9104a1b8437486e702061d1c524894d023e30546118053095715942bc84aa8edf1854610876f01d21d5459c81cb02b22d9644182e5184d05662ff860502b12ce661084890c2a18644838c210ede03b441281030bb224640748755018a181430089130566227c0cd811d05ca1aa435582790dda24dc15782a703e607740e9822110cd1dbe30a88d3089e176448c8c210c06105424483a1090230645b2876f0c2a244c49282b3113e2ce40ee88670516160c2f68557048205841214b658c2a3084244891303aa0acc44f8b398c2a186448382b511ce2094081819b05461ba4524876105da047409084d705d6035c5f2476f8c2a176448c8c210c06113c24a892b0c2e247c272876e8bb318543018b650bb2234c2278a83866a10522eccb651506308430a8c3303aa125449586150bb2185c48f8619120e0d243018bed104a114c20a848906362ce25f6c6150bb2185c48f8619120e0d2408182a30dc224fc5f64c339506308430a8c3310ce30e424a892a9873180428e855b0c2a0ad415988250912227c4898c37833630d6138895696732ce44894c338c0214741d38c210c2a161c2408c1896cb308430a860101d21d540f284130a3d1b26364820e9507308430a8619120e185c48f88e71002230c3008a83018a03b407488250eaa040c0de81e513ae234c1a482a5174e1b8437481670dda1d1c52482af083a047c0fb83e700a62d92541cc210912185448986210c2a249461086030c0210541d08481183215fc28e81d5056a0acc10482a3104a227c2fa86e903360eec54145cd810e1732618c6b1185530be0ca8a6a967330a459c8650985b162432a4c2b82062e0a614c3c10a820d9a5f6c7470f6e2fb2613c2b3113d30964ad865098470c940ef85148edf15a429e876e984318544238619120e0acc44f82b5104a307e0818c1d81a606345d34c1b8eae12c260cc8e90032005c3aa45d98c02156c2b8851d03d6219a2ebc5d90bad305e47a83eb12053056272853f0a25304e2a0834910f5304604e809b0bc121ee3a3877510f61072607c59904913036078879692e7036c4b94c0b866a28b2604c33f0a4213cc23f8491001d301e31b85850ca930163758764980715b45ff876b14190d4e0268352980318442144bff83ba15b45ee497d8a8216b44be4bfd81aa296a5fdc4f903fa14d24edc53f13b52fe61e1819d09ad1d2e3a5841e97ef14fc272828c97eb0c7c1928944927b011c043893d07ae17342a885f48e5f107439c872e86db0c841e0836d14b52dfe1a4810316fe14aa5a1c64f0f6e1cfc3b68b42872306541c84ab79292255455b4bf3947213cc2498481001d1dbe20a831b0ede14421a1c41507420d0a5f8c3c1031e0e425f7c76f14cd2fb632585f908392fae0f5884a97d315c450f4be786360eec027837297cb02643424be3911e09c442b49e58f6e27925f0c5bf0cbd2f7e2b48bdd89ca14f428947d389ca14f429645d78fa6175c34f4bdb896e18fc3304bd9805e0d12575c6e9127e25643db8aea97af037c0698814906b189c4ca477b906a1dea5ccc5f90cb525f61a484a5173217dc2fd897c973f23842c28597110d2dee47085910b02221a14fc019002e003c1c6829f16252cb631485630c952a6e1ff85fb0a2129562738b2c93cf093c26b84d1013e05c433a424d84a20934296497386420ffa43fc61b13cd21e60ec81df0cd60334152487783b219ba43ac5b709ee2ba2118c28b046121c6278886b8b1e29523e8c09701321792197c023065d1ece13c887e8dbf16ec30d865e8d5f026404a84d48cf7017c1b943918f66194213cca9b11062f5c5cf887110d61f4433d88810d5e0e4404b827912ba15ba13cc391003e2dec0cd86af012e1f44435887110ea1ef43dd86eb0ec2) (q (ReplayFast.packedGroup 6 0x27b2652c59b0b0e221a651c2e50f6532864d8880a993f005c3cf4c9d8356022a64dc48118f132661698654992f18d432f40ab815617b264ac5a7093e198a4cbc9970601324e25f8660981b03a46064c918b12221a647c483092e221a646c5850a41322e0f685209913063c4154c878c7e321663c851e9907129c5d24af395e610ca640c00f002e00643c14c7f802e003c00c87a298fb0c4c28f4c7b8792133263cc33f06760e3400b8019062531de19d859b0a4531d62408493110d2c66501847f110d013644c858116310126024804d085d31ce1388ae298e316ec29a4beb892222f20e7c40d0a46146c0e7860f09e6005c1c6800f16250d0e1f58343085d101e30684070a412e362ad857117d62b921dbcb8d085108861db822085270edc1494c09876e302214fc3b7053d2fce1db8bf293f70edc4fd4a31876e28c2007c3b7001d005e1db80168fbf0edc3ef47e1876e1f8213ec3b704f900661db801884ff0edc13f4299876e0a624a3c3b7128d022e1db808a95a30edc5688017001e0e345894aab823a2aac5d24c6f88fe12444434c6d929a14424dac271136931ae56082a297eb13dc3218bf498d318dc31c888698cf250c1804c6591ea318e4218495124d1dee24a847f09221dea630c05900751dae533876b0bb9317e2a08349020621ea614c31b069230a262ec1d917852e8e0ce8ba283270f140c948e187be037c1fe488d8192035c49d43b791c20edc4464c49869210625cbc5710c952dae2fc8b0294230c842b483fb14221922573c0d3055528ce0ce867893ff07a462449c9887625d2472c0b1055d0ee6137899a876f0edc1dc82ef11c923a6389826904de1a52472c66311d10fde07e82ae876b23941da83f7111b0acc446422b853608aa4b4c48311791ae606d8b6b15cd0ed617783b489f713d451943f7853618ec16a84fb04560fda27dc2d50c76280a211c543078227221fbc48300310ed6472863b053600bc2118221076a0fdc48c84f503ca184c28e85970b0a11c400c43f78c76108c01782d50536005462884950caa120c00c84fb0aa20fdc3094423805e0ee41db865d11d10ed627f88e505aa18ec1da829b0b9e108c48f8c510caa1ae42d0442389fe239416a863b0b9e27fc62886550b4213ec4b443f78cba0fdc211862293ff1ed44334969805e239431d829b0c2613fc16a85cf002a1ed44338c51092a19542d084830aa20fdc32e842317c923964728969122d2396472822118ba0b3444e82ef005e27fc49585cf09ea079428e851f0746168c0f284f5172e147262ec8e5044221941da891d18ba13d43da891698bb2394110829b0b9e25a448b81e50a3a147c1d186b90b45316e2258be492d30ed448e88e5044221943dacbff084b1dcc3758964876b13e430b81fd076a14e415982b50f6a2274411896905361094309496985de27fa212c42513e60bbc4954425884a24141a98b95089e23da3dac61709f20a6c31d861305aa1ed23f1c455087e0d4a3dac29b0c1211c424b8019045708ac160463182da0472110c63105a208843f181e3074e091a318c2d10026003431882210fc600644b487b498b3185c29a4a1d81b6287262bc6430c82172a12ec25d0b952c9e59380d10cd52a8e06d88208fc7004c006863105a201f43f14aa183fa2a824b4c139002625a45514c55848a08fc2ad81d50a25314e48a89210ad2249a371c0d3031a1b8a628c63514070e9c32a4999870a2662318c2d1027e19141c38a028197032c46245d18c62128c32d85d109990dbe29189dd0bea188c1cd836f0765313e2f9839f0bd9279649f89e487b30f6428d4c4d852a0c1a625c261057d312603c8248988f020c3c54c458c7a2b62621c94912aa1d9a3d3c57703ba1e9a3dac6430f69310610f823e8d73155435c4c3f8b021952562c3f3158930f62ba8650987724dc15148d78b1a15fc46b46c38d86067a619c2e50cc219043d94aa1853613e40f18aa086870fac4ba8baf02f60d0c0058112984318643114c19856a208a5fac2250b0616dc2ac4bef8c8615541644bed8c1a146a5f2c02f0c452efe5aa851a9763283c19a845116a9176602985d8975b0d0431149538196254a590c4fb16410ed61da83b90a6d2d8e13a8bbe8baf0eac2eb49cf8616273a4f3cb1113cd2d6e1858bf486db150c1b644a18a7e2fba1d7c3af09412d660708b6292c70ebc4b14b41801a2ec2187c30f16b51f8e14d87e28463165411842c58c360b1259cc62b1681294e2c38a5294cf14fc533453b8c2e14ea590c29b16b12bf62c68afc91bb162c4f748558b1223720bbc4f702ed1d3642a874c910f2384443410b81ce042a563c04d17590d06026834086af01341ab4355809a0d52529c1e7158d293618082e7033a19d24a8c8e9001e3062417c6010b16294a3eec3e107c624ec38d872d06962c82017c615005e309a0b7c0db0fba0aba017c82f12a2185401788f90c32241c08183df0c2e247c47380db054e1b8437486ed0e8e29241578ae7179e047408f816f03ee02545b1868492a320bc30a802f11f2075430c89070c2e247c473860112a20c6c28f891906421854469882f005e23e430c890710060d045268a59809e1fc2526c62106e9254606d810307be2d1452680210e761d1437687470d060abc5738bcf023a07dc0b880950d0922be3378b36905f185452c47878dc2) (ReplayFast.packedGroup 6 0x1f3e31a864111010e7e1cf87ce932b18b44ca487382e221ca318c1670c611fce5e5894480571fb446d86790e3628643748a490dc21dd406d8a8b023a0ab407e852d0bf613b401587f28a5b14c42968361069521ce0b3816d10e535e606d8a611431329651885f4933b329443140ad8ae2255a03ac075015901b623b899c804b08ec11c802500d90d8e040825b0bc2177c1b183c69aef281c4814d758af619426b9c85b140e21626b8c4b309a107ee1fe846b0295074e0fd81d29adf016c01d4aa587ae1f3a163c643058d1dbe321876e874b0e945524d6d99ee35ae07081db055533de67b866e9ab30cc46ac4d69825a052a6b3cc8d18dd359608c8d6385fa0ada654c93715111e0642f822119521e0256dcac901a62b6a4a3ca51128d340668082aa94c31ba45248a609ac326444d08354858f15541634d5f881a28b24b8c0d312e1357614e83149ab709c40ee86e2895703142554d598b1a148a6abc57b0ace1cb26aac6430fb1354e0ee8b489aa3163428d44eb89d614aa364c6c90b95308621c8c20962b03a407887a28f0b2c5457787849a9f112c4d04343887218641a14cd781ce335a686c33513ae34345ab403980720c4a6a6c0e901e21e7a297c493008b12046544043808a010c2974d238aea1442589c00f00322c4a670c93719c52ca6193856b15351f761ef87dc964f038459343d996520f62657c61f195d1dae2a0876a87570eac6704a5586222952601c53d180533ae24a8cea99bf0a7466f4a85888a2a12674c2d31a450eb602283ac909311444244ca985a233a2514c6171451325e30e8ca8975b185464b4a278c36289a46bc58b11ad1f8e3f18bac9a9703441524d49804e01ba6a3c275032306441804d45841217d26a1c0db1a020a926a0c593193134fe152896b138134f624788389a770ad440d4b6196c21d1269cc1c503f134de18583110a2134d65b087bc99d333a432180169a67065c0298a8e9a630e841a249478b16251c28d4d2f87be31224f4c94713d13396044822e88d711ac1f1813698f7160c63f4aa58066018a548c58f0be922c6188830b0a2e22c21e4cd1105de202c44783c9147b2a4c44e49df916a2222460c0db130a1d6c0cc8ce515211a2e4cd89f115fd0f6633c89630e6631ea1e4cd1105de223c40583d907920f6468882ef1a0e2304449880b111e1a2c415818f01b62e8444586ab0eb6047409184d702da00841e283c105ee1a12345c64705aa0ed44ef45cd8b3a22f21eccd1105de202c44780db0d16226c51e86e9172a256444888b5111222642018a5b0636225450488dd0a36148c1ec839d09e608241d985cd0bd9230617a88688d170bbc4498d11111e202c06d898511361ddc3ad8a3d0dd225641fe896707ba224430c88c10c8e0bd4434863b05aa2d9c1da868b0f2a2a9444a468b85aa1a2a552c40312ce296c18d88911112016c2218375068e0d4453888968d17191c31d8b67076a1e5455289688793341c0ea80db172a0a9444886e9116a2564444840306420c6c1c7c8951412148a1b2c40309ae048c04c838f06ca0f2402a868b0e652d863758a1893bf18ec0ea8497090625a4682889503ba212c4ef8ce900f21e52460c82b031e135c5b083c1118125a624b89689a5b1adc34a4d2b972a2242694c1f31a4f013c1074d2587c60a42675c63b05aa33aa662ccc511b9348e2c482250481348619384029a3f2e843ad4d1d892e120c64f4d1b9042346654989269a2f19ac34380549a2b07544f44d13829a033409b48e985da23a2688cd0914dd23a64748bc69a1f25942bb8c2487730bb443783b9178d343607789aa966703445994c8d89e63232552c4f30b0a2a924f2c9e512c9342e3238c6490f31a5443c82a29a130ad4683c2ef1135341627985850a392dbe0df81f893eb038419489f519fd2cce5b78b329a0703841948cff1a0325ac2014ce781a2339a67fc0e116d12cce0688b3299fb03e41524cfb83ae076c350442383ba15b41388423117133e60f589dc988309ec6204cf783ae0a8a67ac29d0c2533ce45f8627161133c619c852299df0f7c1f18108918b03444624ced8e760fea1fac29d07e933ae5018655090616043d54ce9853a04f43b7801699cf0f8c54a4ce58132135a600c6051801338e06f82a4946706245194ce1813a1b0a636c7410bee31b2669c5991931026e04d8cd299bf04f45b38609018529d60ca8a7496d72dac20d4cdd80c2336e19a837499b32a94031851a99af03bc3cb4beb88fe2faa665c1391995335619a837099a7027c26a4337866e00ea058c3e701621072668c1bf0a5d333e4928bff10cd33363c785de94eb29d43404c9d8346327264cc63b1931332e0d18162996f120c65b4cc9892e2542663c83f069220c23c2c041008a107a173c1951329086e37c82910576139c1738785043529fe09a80b68307060c0c88674875b0eb453f4cc5874223742c5806300722b92661c63b0ca929d639f8a749983189c2184cbf867a00ea65ec12d02fe058a65dc17902ea058a65cc491193d26e616c89b8993f003c00c8c9e996f125c0074a2b867e28aa649c63f1925289e31e8a26996b2084659c2fd136132c63208b6683df0cfc0f78520995f19742138532995b218c2ca8583110d32ae2c6857f110d32a631f84bf0cb9323e64788428e3b1c741b34ca783da07943cb49ed83d6)))) (q (q (ReplayFast.packedGroup 6 0x1246b2885f033600ac00f885710c227cc21c835f10b1007e0248d65003e217a4a5c1031751217e32b802b17ca21740c680d3054a1ba4524811d0206217c48ec8ed087223ea42fc44b168e298242ec83718b620ea42dc479041a1992428c607190d1e164a58bfe861b2f2c393404980921254015830d0091137610485ec861b18d417287b305aa280c32a848315aa1eaa03ac2a5019233da024c30d10ca01d426e8853109a1f340cd804910ba1e1442c835f10c21f3e2b4874d17721c123a6c2ed05d61d321afc1030056215c1af81970e9d1e16015890b10ad1d365d183b50f7a1bac15282a301ae3172024c2e50f660c34432807509ba214c42687cd0056215c0cd84ff17e6012442c8103032e1d3c3de835f10c20ed438187050dda24dc15782a50546035c06481bf0cd10ed65718ba30add0d7e17287b30c82195c0178b851866197c428849f0b76107c1a4885e8093190432b802f08720fac024849309021d343ec829d05360e22186c07509ba007c01588f702320b943d987cf061a245c0ee82a30dc224fc3a3870718e6248c4f98439120a040c11a430d8cae00bc5f9890b061a0ed414d84fb09ea248c4bc88d6861b1e841f780e9053a04f44d48d550592339408a423585ca1f3c32b802f170a30cc32f88d1093e16ec20f83491239065e38686eb0d061bdc18082a302420abc13381d51a5106161388196803f216c485818502060bb41758657005e066c619849f0f0a007c5718a8f0e061c143858747126e1d8420f8b110d5e0c34103401f85d60bb4081801f0336099c137835f126e0a8c0ea82350c9617e420d874f0d061bdc0908d29055d0d7e3a486ab0eb6107c08e81211622135406b835e803f066c3d887bd0f761d1c38686830ec2107c571811d02422c4426a826f003e0d7e1af8684830b236445487e90309242e32b8be290b700ac46a87e5114a061226ec0750ff2237c45d8863124e06160c2819783362b8c382893712aa0a8c15281d703b6032449d864d0c56355c4ab418585da0bac137856f12b6081a03acb6d1aca328c32b802b00ea23dc62d891080eb00ac03a88570912216a03ac641057201d43f688db115a00ac4768657005e065c0c282eb040e1b84373893f0dda1d1c4a687b7177a243432f84dd170a16ec48488cb12161fbe2bb81dd1829137601588ed0cae00bc6198be5093e10e422788fb06a6232c08182af083e07cc1a48b771215081e15181d7186901d632b802f032e06140bf802b05d60bfc6198a070cbe122446a87e511d61a5408186d500ea23bc2bb81dd12ca1b84373893f0dda1b6c3db82af047221bc0e2821c80eb23ac2d384bd0cae00bc5ed8a4f13e60d4c46384dd0fde23cc2b88c7f11e2289c2e38b770f5626b4102820700e931fe2a08c1319991fbe2df85b9135a1eac14b858d0fdd30d615181db17852db65b68ca297c710e45f24b6d9aca2db4595cbe31656244442d857118692dfe24f85a716fd2f8e01582fd10ae23dc5f180ac96db3594320865700562db45c4c85718b6216a5b6c02b0cae00bc5b688ed115a236c3f6890d170a2f94465843911f60d4c08182eb05da30cc162849f12160d245d3841f0192035c3a7870d0dd60c0467b826f0ce92db632b8c5b0cae00bc015865f17b62db25c3c1dd0cf92db647985b9091a1eaa530c8eb14a3298415249e982320ada4dfc8f501f6040c4818c17086a26fa43bc1df10ed015e0f48079047e0924112848d0b3d00ee02b81e90075251e06d89e903aa2e244a349b597c2022a471c9a10bae16ec1028c97195e313c30784f70db122ce24d88a38b160e841ce8d450a45220e1ea85f49103162c52885228e37299c467439782a20e5c327468983ba298a2ebc9a10b7614dc29a8427116507ee2c685ea80572e54177802b152624ac172890703f6036c489819b05da0bac50c8b6d0dc21ba4373893f14921afc4ac8761129a1c1c344855b1252175c49288b50b26162c4698867170e24622ebc19b05de239c4008c7315c62e8c2eb46899106297c47388010caa0b544238a9502960544235808f1a5907ee5a3802b007f0bbc494402b85de00fc3448a5f0ffa328c34482ef14be00ac0c6819b03f62bc424182d518a2195456a8c7e83f7281c69e40978742165c4f7402b94321ba43b082ef007e00bc3448a5f0cc2127c26881fb143224fc383830101b62a2c04b82ed05d61a2401f8bad0b4e0bbc0178a5f0cc223ec01584bf121621fc513890d18fe26d462882d31ae507ee50c893f0e0e0c0406d8a8b012e1ba437086ed1486256435f82ed05d60ae434482ef14be281c24788d910721a5435b81fa807f00fc0cd818d0d12210c247890e807f35e4177868914be35dc44089030e360bac17680db14321ba44ac8aff127e1c1c3b08a8b007e0bbc18088df1ae11c6e177868914be281c487468995261a2417287ce8d13346417787fd0d1114b638d852c8ffb28643708747005e228a344ca19127e1c1c374876112b20bb417582ef1526238c3fe80db0d12066c57f8b6d060235c604b86790eae35c26bec3c509ad35ee32f8add140619542a886d89617155c13085c88db30e3400b8b128d13241450389108baf020c36c86990ea619d4344812315fe175c2598219174a000402a48818336243a2ebc6990ea62bfc0918b0b096613545d2868500460ffc2fc85fb0bad) (q (ReplayFast.packedGroup 6 0xe2c2d2419793a227020c6c41b0832041c1d640b78cb6093c43e409b81d21e5203ac8930cae3444405818f0eca261c44881470eca224c08c818f14d6222430c8409081e1d9444984d709a20eec24f842d01720de401680f280970ec462385b2808b01d40ed82a2807716342fa401f83d6341200dcd650036007c01d890b194612541698c99090e31442c48af108fe1dec4a58c80808318d432b802f0b260a2c23f85ed092216e414f403d993211fc42a403b994600ac32b802f05a63264628858915ba1eaa00dcca3074600ec32b8d65005e007c320801b0f12112c2278af106a6012c04d8041008a00f2025c01b007635943c4844b089e0e8c6b2835315e2195c017804b01a620e4081819718661d3c162885c810f0a2c0f5886b0b1e21c427a85f506de02940438201136d01066b2803b089e112c020809b889600ac41d8c1f1239012e57882a514a22a2c49f89050fd2236445488c900a61c1c3db856f060100f601e80d3108a20b43e4883310821f3c41e404583d608d456184f10a7231e44bc804b067e0e1a020caf1007a034c06b80c9105a1f244198839108220c441f810305da15045e887e5144900f60208a511209006e1d1803b1aca007c11082d10f12112c2278529016e14bc022809b003600240f4807918821204249800f044a08fc14487c10115006e00d83090e0200f439287a10ec615a42a18708813714bc11081eb18ee08d40c684810719011601d801f05a20a2c022804983d227fc11884810b06003a022c01f1aca0b4401d878908960ed41d182210a5202dc2278d650b9e066c32b802f003e08cc02281d505461b84374893f0dda1d843838a4316222b8c17682eb186624cc24f809a808b0b44118828b06a608841198481008a1e0c3b1872500920b143c043b5851607ac4bb858f06dd02de227844b05a200ac48e8911115a236c3f688cb02061e8c48483b5003a01e424087ad121a15a42a1867d05d60bb40ec87e50fee2f0c06483e70dc22e9c65e80b68fcb09d469947ad83d20a2c1188c7b13fd0ed624983b48f4707ac63b8bf3076914a62948b148f1327cc6b2452981e214a234ecc9b082901060cd8ba7054a0104081893f1202236445488268a53066c06280e914a21e0a1dac221008a1e8a1d1cd65121600ea11ac587157106360f58bf3063231f202bc5290bb900ee02b80c50056359400f8119031a2f5c41b8ca30cae00bc01582d1044219046198b670f1201e401d8add1976131201dc2210c820b445b3878903d201e46208bdb097a00ec4d6418d80ae359400f818d194500ee03c81e9007506360158119018a2f5c41b8657005e0b44110864118662d9c25f84c30f1207a403c8c41135a00ee144869d00761ffc1d187ac80af00ac47b823500ae066c5304057803e359401588f7046a0b943d98657005e23b45ed8c33097a0ed4320802b02fe063441b82d104422d9c3c481e900f231044d682890ffe2a9434e80570b361eb21dac02b14c108d66b2802b054a24fc3db8707114a1f9446a8657005e08d457182e50ade0ed43d9808d11e61904330865f098616fc4d6485783d632322cec59d192120a66168b188e9b016c19b404982060d2429f804917a21aa40f98d2702411c2633e81d903be0bac176874d0e0a1c2449b873714462f0a413c70710bd203e24f841e8dc731e46a846af94fa2e92296c95d13c506161ce86648093040c3a3841f093e30ca00fc185003e0124357852d031a1b8c4a588588dc7195c60f802f0dc621945c288c88dc7316c47d46af90c214b601588b51216231c42b8865046b20a44764049803e061432b802f009200ac41b8833104e08d4138819b121620e40818c73151e203c38582eb05da30cc3b0849f174a1abc342401f803e061432b804900561b8c2968857171227cc21c88e310b1214e29f8349182a30e4295452d90a6218445988f113e6113c46888e3031a23f446480d312ca1b843748a8b0eea29240288053023a03fc45488d90fd20bac1568bad10fe291c33c85a711fe13a429648f191c62402468c9f311a2238e0698c30839f124431a858b08fe073a468c4911202162c23f840d145a3202459c861031a00ac069865713e6316c528891c90c30634015894b11d5214e485802b10c2132445a818d0cae00bc31a88f3118e238c06988f1116623bc4b281dd09ca14fc42948b395ba22ca430c90b0c6a281c47646e38cae00bc0158837104e21045c289f3087220e408186e3107a25943708747186621fc42ec49f198e107a371c58b1abe1dea0c2c01f009200ac47a886310860614138885d121e1b8c6ad81d5122a219443088ce90cb31cc3858761031a29aa430c3351acd21760c6802b137e2ea20c2c843031a00ac47a892101a60614528890290a71b843748a8b142a1dd4524835d023a1f3615689da86bf30fc58c41858ff6187423f8c6f16f616e459785ed098628c200fc0490cae00ac6b2802f003e173c1af84c9033606143e688f710ca09c463987070e161acc3b08d5b01a61b8c48b8c2b03aa241421c83eb1556234419a89990a4621361d385a28f9b2174429884d0f9a034c1528ba1127e1c1442fc7b7076921762b88c36830b211441687c910660614413435f805608d40c68b2a846b195c42e401f9aca0124015885f003e23dc422892313e610e40698905020630ac5778234803f) (ReplayFast.packedGroup 6 0x225400e8439082222444cf838f094a1e5444e8725075902f603a801d018a27cc22984111016267c3ca80e919121dea05cc127005a223c026889506b200740628899101603dc07a83c9017a02e41528b950c2a27cc374893f112225643db820508662b1c42782030bad08164478899098612fc102889d11ae125c207420591321f5c518840315020c6c327855b194a146c2f684f30b7e22f41e7808a809b13fc1ac80c5009a225c1aa809b040a224415a834319fa223a102c53f069212ac0af8a98839734fc447415f82061d1c43d8c95083d026e0168893018a227c68883c91322202c44882a50692040c37087470e010136062802d11260d6400e82b5101601341e489a1054a10e4374889106a629246158a29013620aa026c89906b216ec0268353192e057c21389a082bf22642dd8617165e197445e8607189e08140e5404d858a2262016c2b5009a00b4447404d82be225444c8d4f112e14fc22587e300ea202c1ac801d018a0d0c4488bd113e607cc62d8487113a0ed44dd857700990ed649e820e82bf0314016888f089601d42438c5b0c4627742ad804d913a00de51a82a4805b2d1c44884c9018a1f5444583f907be0ad440580f50206051c3f882a514a2014c37088730dda2c7c0d0401d913200d40168037009a224c2978889003a225428f860109e2188c44b84590896202c4478b47112203c650c8b8f179d00760af889d113200b401b804d112614bc444801d018a0ed444780f101de353c415880b112e139429f8d4f112e1f54445888518b62d1c3138891020629441a48bd1031607d43978b1707ce19aa297c45516bd0ed60268893018a34fc5a3889082bf01344498487091e0ad407a404d824e14bc44e84c9076a057c241804c824f344409389f2876b0314358878082bf03c41da815f0ca91e0640584c9018a20ac07a8c2b112222d448584391ac114be062852f111e03c4077882b10160a94374893f14921edc6158ac917c622423bdc51f0c02188c21c8a51112114be062852f109600dc01a8763112a15dc0ee82ab0dd224fc4ac87b70ecd1d8e291855b056a202c1528b71127e17e454e452f806e00b401a80c511322b5c15a880b112a08cc4dd820f03e62d845328a5b13be22421e4c3c9113d012611082d10a5e01243ca46f789ea25821b7c6f7089e2b2419a836f0f7a10543758a6c8def040c20b86270faa222c442888906a61bdc44b861709e214cc29c85a703e62d344bf82ae8def0bdc17c8103094a189c1a4841f0e9e25ec37586f70f86081c1578b4d0a4e1762392c18f10691c7655b871c8e1308844034701894a107a2d4c5df0bca16bc1d545a5859e330a294c47f197113ae2d484ea8833065418043a380362082118c88f01b62e8435583590746226c118840f01f62e0c41543a38232125c41580f507450ed652f8635079108c64478119076a103c07a8230881f25a4204c4f319b108c6264823109350ed606d88b50a4622440ea89f112cd0e8e0c7815917421aac08e80fb0fae13ec5f6851b0a46183c0ea81ed054e0e0437480c30d7e35a2118c47508e213ec28d85230c1e07b4061879483e30bbc47c802b1049056606d80d3111e12544154075913601d400a8159006a0ad40af80f280eb00d43ca80e902b203140ea82ab127e1edc44d8075113a0b8c0f5889503e22264105c5690ca107c606281d5055624fc3db80e70b9e2b2420440759136056401a879501ce07c40f582d3112a21a403a82f5081101d606281d505561bac0748075105507c644d80c503aa0aac37580350f2a03a441581f10416226403ac413081e121c03a8be48417162c209840f0a361804311415982b2226a0e5c61b18e1056615a823111320ed444a80c503aa202c20481591126112c5a38d4f0fc6224444b820b02060a9c4d986e111121d1c1a4853f083e196443d415984620ed444a84091016226401a81d502b2005407481f110562b6c44e89c5081e0e8a0acc409101600d40ea879501e606f40e580c5054e1b8437486ed0e8e29240ac8c211121056606287d511162214252810308360bd4157811d023e096417c83e710d206640ac8675170a19bc02888888813202c44c8035018a07543ea888b113e00bc62d8be3170a224c448888906a60a9c08186e10dd21b9c3768775149225341578c2b023a0964318882b03320b1404180e9112e1e2c3ca84e510a6078c42543b58462226401a80c503aa07943ca80e701d2202c41582ab0dd224fc52487b711360ed462d8be3112630ac44843b593f60ec6564889c86df0cd430683ed17da2bf42bf88bc84630ed41188889018a075415586eb1136113c1d8836e876b2254118888903aa226c22783b51736225a1dac0c505561b9c4a686eb17be0dbe44e848706de27cc44f42318462226a1d6c0e9105508c611883ad113a0ec606281d5055624fc3db81eb177a212a1d6c231006a03140ea82b503ca202c3ca80b9017a03a441582ab0dd229243b083ad090e224a118c89506b200d406281d5056a0a9c373894d076208c441543b1806a03a43ca81e310962ffc44b8a2906a610e44d04231818a0a9c37487611492202c2a1814701e602e405e83ad1126121c11843ad86b21f5c0c78c2b174a224424f84390fb50e8e2ff8622871b25f4448437988720d4a1b7c495082601d44154231913a15a433e42018706))) (q (ReplayFast.packedGroup 6 0x1f0654282308f5b270c11847a598b208c23d1cbf504611e8650582308f132a84118478396ee08c23c0c525158d1dee5748230858b0b14118426384c608c23b1c9ef04611d3e43a82308e5f2e6c118472591ba08c229dc53b04611b7e36f82308e032abc11846ff95ca08c20bbc17704611ac64d082308c432b3c118461f948a08c230dca3b0461185e4c9823083ff07fc11841fd83fa08c21a8c351046116f62de82308b8f171c11845c18b8208c22dbc5b70461170e2e1823089f313e411845ff8c3608c22ebc61f0461173630b82308b9314943d245bb8a4a172229bc537046114d629a82308a7314e411845338a6608c227ec5bb046113de29284fc89e313dc118435789e208c21aac52506ad065e292835480270c845088c6d07f50046177801b0ea90026004880305de065c3eb40098ff6004c0048011032e1e5400d82b50f8d15fe2bf85ea8a5f0a1c18344ab82ae0afa213c0d716d110462ff89c4832f0acc3fd406d83ba065a00ac6410cbe198400a8aa705820afc14e806c802b005414d806d0585103e18d8ab0879318b45cb43b585b230b21d8caeb05490eb64cb8a6a87273094671436f8cea0dbc4cd438f88a233721b7c87716010d7e43b8726868715a41a0c95d0ca108c611888970566246a118c91b05de08c2191c62b0c910bee07f81810239065e0cb88b88463247c15a801b1039084e43b82a2840f15a42a18510840b063c4b841cf9a961fca0e5c5430393007444d419190de35d4186416d87e210a425f8d1082bf040c06d873b0e8a1bb43a386eb0d060abc55a82a7023e0474318825900420254342808306921b4c5b7412787e60434217412186be18dc637410987ce0f941878b5b1a4503de157816d021103d62af8bcb1792266c5b1819081d318545c240c98c7a2d4a05ecd0d19ba28e40f28314813702f442540878056006c47c890717c624a2026c747131a2daa024c04d13e626842438048809b01342798bea809b283c2c28bea8093222444f8893003a225c1aa897d1322224201ec59b0b0e22f2016c62d052100764d8880b003a00b4444809b089e0132016c9b111320074310880b0faa222c442835901d222441a98103007a22740248895005a224c22e808710960dbc44f8aaf112e0d24064886905e20bcc07a86e10e8e107c24f8661165e181c31f86e3117903d608182a3040e07540b78abb0d5221443a3880f0cc10326320888511161f5408182b901ee035c0648aaf112e0d2407a8661093e107c3a78b910dd61a0c0fa82a319ee05bc33581d502061f5c3ea888b162e227c3208aaf0cc2225c24f8349083e1d3c5c8868303e607dc0908675009e0594518820e81eb040c3ea888b110a061c0cc80f50546081c0ea82f704b22aec44f82af10a22abc37a8661112e1ce424f8bd481ef2e9c1528187033203d63708ac10dda2c7c37e402d889600b2024c03d06b203a41a988911362226400e880b01ea049c024844b0395012644e880b1122040c1ac83531132224c22e815f01ee0122093c869024e281207bc0f713ca227a0afc82b031e2e9a093c2c5054a225c37083490a7e057a07ac03d113a26c440580e91122040c1ac8353113200743ea888b110a036c06980c901ae223c415844b112603d444f80f7009221a409386ef0dea24dc52482a303b219bc59b816f80a60664090412782061f544458885055e0b1444b83490a7e07d42ec88ae81ef07744b285770dce253460a82c5112d03d640580db111e034c41582f510d22794024c049113100f64d8880b01d222440818899003a00f444f80f5111e112c4498159174e063c17a882b19d621a207ac89106b2202c1fc80db1a7e11744a3889481d326c400e880b087210fc447889301b603a450c86e912b2296c44780db06b2226444a8a091146220411881ed00c503a64d88899003a10e421f83c90cae202c44780db0faa222c442889d01d22254043884b16e2286467385f90bf60f8437086e9127e25643db84030172193c18d83930ab6159c6ab876313de251437f81d5112e07d40e4821302de085407f82fa81d326c400e8439111e202c06cc0db16c2296a020c0d3185500f644888990c2a18d432b87fd111e036437080e9112a2594425803d008103a630a8657039e2f9206cc1030c6a1d1c330887f093e2f5444b40bd8b12173204dc443013502e606c832281370ad400ec80b003a222404d88931342188c5f288970c2a1864448810306921c043a787490d0625541e48ac9113a12540ac8c2b1055026e00e888910162d1c4d08be51122225c04d80f1111d026e2438489113a20ac03ac0d3157d007644c801d07a201d43f1885b06ed01d644c801d111e202c06d83d10fc62d1c1bb83711122013c18d810307be2d1200ec8931016007403a8b85116a2f943018891082a0cd444a809b113a12540ac8c8914a1026e4058893094a226439282f51a1e20ac4348049909626ec024407593e60f2200eca99003a222445a8899018a224404d889f00ea224c1e483f902062e9c152818f05ea24fc41588690f6e33ac1d84075912202e4447801d111222641e880750c460d0452c837681730074444889900ea0f443f1841306e1026e4f98075803a2224227845b0886202c026c891005b2e54447401d805a224c1ac804d112a02e405e889f1a22202c00e89a1112e0d5404d401d80ea) (q (ReplayFast.packedGroup 6 0x19cc25749718aee2e1a4b4c2ad04b2034c15286e914920bec08f8ba7012a1bf2031c3cd00c52546249848112a1258606d8a1d13e22a024a7c729178a1a524a3c94714be195424a82db113e34440f849478b0224f24a2ca6f104924f62418cc892672eec26848b3819a22ca48fcd4b1ad9247667b8190923705ec095491386ee0e6c1ba49118a360e6c2f5490f91b2194225dc4b7108106a60d484bb09c1199614a8664921b0e74270490b851617d2484c01b10290e2e1c1838b0b3d06e60d481b9011524161e883769203253c3f748ff8c5a257a47ec01b056a205247dc7ff0be523ce15186e7127e25343db8a3f0a2d23c622a843f06a504be55d8c84818f04bc063814a91db061c43f48e9805e184a2bfc5b70afd21062ff88408fdb175c1f587ec86570cac38a872691cf112c31148dd85de09c4433c01b10cd1e1e3c3858511ba2fac447473986920f043918739176e107420f805107ce129c46fc66f0ce9237665088dd1a5626c440588b51112186400e862310ea10fa46ec7870b0a25a441541a1812a068246dc51b0a3a204e18d81d51a011e1e15a880b0f0e01246af8bea8f0f007444287d5111e036c50c86e912b2259c44888b50c322224311843f0806339c57f831b0a36148c3b184f303aa1e1c4b4835d040a20aa186c81306190d7e409835e906f204c41b436f90260dba084c8130211073e40981ce82bf204c0af419190260642455c813115502de40980b681eb204c07a48d99026355a46bc813128921e640988788d17204c34548d5902624ca468c81311d10ee640983b890fb204c43e48cb90262952464c8131465086e409821a8307204c0c146c390261b0a3eec8130fb909de40982769173204c526478790261e1a459c81316b522be4098b62915b204c5e148a990262eaa451c813178d15be409856e861f204c18746fd90261bf20b5c81302d522664098b1c912f204c59b41a190260682449c813162d222e409899a9103204c583487f90262c921bfc81306fd19ce40986728e27204c389472d90261cb233cc8130cf11a6640986988d2b204c34a40839026020a349c8130d251c9e40987268ceb204c33a487b9026273a394c813148d1a1640986848b2f2a8c47a403990f6165c39486390c6e181c00b80190072146a43dc5970c0e0e8428d45978c7218dc2cb8017001e006452f82ef0f2a0acc5cf47298c72181c39482b3173e31a41d0852090eb037c1e08d1f13b11ca652f82ef0c7218dc3038729117903ce0a380f290e7187425c8441085116be2d7826b0bc521c65a48bbc8fdb0d443f648658c3a12e4597486187a217d227cc4f903fa2172427c37706ea0e6c0074819897219721b1c24f06c51b8e1c186e28f8f1f1c00e46898ada1a22264c445109d07ee1e581fa88c31324230445f8992117a0ddc4c903751276264849c8937132424d44998992126222ec4c908b90ece26483b287b713241ed44c78992131a262c4c9098913862708818836b06d440c41b9837220620d3c1a7103106a60d48818896b12d440c447d88fa206223dc47b103111e623c8818836f06dc40c4435886a2062220c441103110f621e881888af115c40c44df89be20621ebc3d710310f4e1e9881887a30f4440c44db89b6206225dc4bb103112f625e8818896f12dc40c44b9897220621e6c3cd103112162428818891b123440c448b89162062244c489103106be0d78818891f123c40c44d989b22062226c44d1031121e243881888b3116440c443f887e2062225c44b103106ce0d988188893112440c485f874e2e0242ec5d706a214e242dc1eb0dfd115622a88189027237c15a88df0566204c44582ef0036239a1c7c451071d1cbe15282a3005207821bcc72f06f2188a359c4d709a2027c1d7457d85de24a424a88470d6624942be886708fe124400f89508d6700bc311849108fe103451789508afb0bbc6398707010e1acc020438d871a22221afc35f0af91fee19a84510ff521661908a1484f70a2413d808a881f1d042fb894d040d07462ad840e814b028c052824303a2083a42ac2d11961203e0668876829308942c3824680cb01940a4438f866a0184407838f03ca07b41aa87fd07d6039c20a485189ea0c6240cc8551126243c428881890ab0acc487485386ae184a428c2ef0036244a427c351024d21162c586fe908313f432e483f886e185a41ec63709e216dc2ac483b8b0a302a41cc2950b0216dc2f640bd88a202f241bc123023e062c5234113822605ce0b9830690330ad440c4015859e005201ac03501e520d615982b51132207c177801b124920ce0298a8683a70a6c11381d290630fac2eb8612806f034c01b40098012327201cc009007102f600480bc905b00244da48278012329240ec0091625203e0048d0c900700245bc47ff801228c21c3c009070d09f6004827c86270024189431980120c623fec00913a90e260048388862f002418b438180120e023edc0090fb509fe004827e8533002414c40a78012029a3fdc0091355022e004808a8527002414943418ab60d023fbc1fd0a6d1fce254816709a11fb621b84288cf7034c5c1452587aa19ea1dbc3b7085d004e2a183210ad229e400942318a4a2c2a04bc09704611fa65fd82308fcb26f411847e393d608c23ebccc504611f3e51482308f93262c11847c7971a08c23e1cac30461) (ReplayFast.packedGroup 6 0x242c40341ef83de201a548cd41100d05260a4880684f709ec40340a5814a201a42ac855100d216e42d88068f871f0c40347898f12201a1dac3b5100d1e8e3d18806882310444034935926a201a297c52f100d2136119884c840308cc10046f78dee201a01ec03d100d2a3e5488806905320a44034a879882201a2cec59d100d215e42b8806938b27144034235846a201a542cad3100d1dbe3b7880693ff27fc403486b90d6201a53eccd3100d1f963f2880694f333a44034a6f98ee201a4f6c9ed100d0886110880694a7294c4034a0598aa201a4fbcae1100d200e40188068f531ea440347e18fc2201a13ec27d100d27a61198aa684ff09fc40349b7936e201a039c073100d01c60388806844b089440342238446201a2d1c2330b4516262c488068b0f161c40345a18466168203cc079100d0b7616e8806850f0a1c403422f846608ba116c2330459091e12388068487090c4034245848a201a03ec07d100d01de03b88068b37166c40342418482201a124c249100d0b8611982e08b07160c40345958b2a201a2c9c593100d16662cc880685a70b4c40341e983d2201a0f1c1e3100d0a26144880685170a2c40342d785ae201a168c2d1100d0b8e11982e29033187440c49b98c760b0241ac8351241236e37682ae83030f7c06a8a510fe2062c0c082f116b21a12424c62d08061d1439f86eb0f6e0aa442485050c9d212639f87b70e7607640ef862d0c9e0a442b1857513d11fee01c89b8843f087c40344df901208843cf423f847e201a22ac60d10921fea199c3331a6101b6502834e803f208400f881b091e121c402881517ae0a943748959152a100c1ef8321102e22d4408401f80da201c00f88da80db01b4243881480db0acc40582ef00da204416fc45517c901b60368a29102d01b6036848f100901b61fc84df103e051c5eb82df00da206a16fc2330566202c177882513ee005416f49f7980e236a26fc4df104a0bbc4fb44df91b628dc26f89f31041236e23d88da9223163448848db8916327a407c4b90cc51c066038528872315a440f8577100e156c4854341832a0e4426b85750ac61d943ad86eb12aa2e84151880f06190b9e24f82ef104a00bc61941eb90160d040f582e7103d163e2c7880685cf0bbc41280e913e610e41a98701102e2044017819505ca1ecc3208661093e0b9c26885f90eb21d1c6244341868220520e8c80703a22ada1a0cacb0bf210c20f5c80b14de09c440381eb11b62044227833516ae2ac4062834091b7202c5378271100e06541e088db0872135c1c888170eba156c38f8ab11852216a537c19506022e74382870b102a25543b08651177a156c4038ab1066a30bc4084a6d8f8a20342b4865110f21ef246dc80b05de2f9200ac8050c2a334c46d80151015236e40a80df19a627cc30a803917421d6c5658ce307ba0f7c37489c1102e1afc5148443032a20440a58c2f025a20d42c5865f11b62a9c532c60f059128c61728808881b103428d42518bca09442ee436b87a228c2197c36b065e0d9a165c63716f90a3e14782cb060d298623784e094b32464177889494ab18dc61f4a4f88f629362458886948f15c45a541e783ce201a40eca830c220fbc1f683a710390c0e181830504890c5600c800f002e0c52522ca97100929063d986e58dca0a8a51fc3a7110d28ee015881a921f1934315890e92f70d64223844f11d7205c01588ea8c2f110c1a8861712f614e251ac619005e0bbc44842a18082034c150415f81b60f7c0af83fc946707ac40344a7894e059c26a4a31834e13821dcc2eb1aea0ee2514c619087f10fc3114a2795ae201a419c18f01aa27645a8811c8e730d243a38775169e34ba391c3490e4620cc5e8810303ea07dc39c4101869213ac12683af020128962b48ab294430a3c4034a118596201a207c3df06420fec2078a10943b32644034a0b832a255a12fcaa7045a097c29a4a098b9a098a503c55b0ada195416cc2d9100d1f762728321064e1f72502c719115527be0698b8a90db333c48c41078cde041c33a41018692312420f83e50202222a251c43512e9119623284cc833b128c43641898312067434a49eb87f627a61f189df87c2235a031c3d100c502ae05583b293b709cc510486783ca219a4eac2b311e9274624a88f50566223a2a5caff11ad08ae321822a898b0bdc34244778c0e13c432a8a030b4105e623b8179098915262a58548939f06746be48798dd61c346a382eb05da21e24e1c6d10ce9270627a829b0c2516d62888b3109ca16d24dfcbc90abe073a4dec1f306a6105c07b49bb8c5218ac39349b58bbe26d42ee48538072214a4dac09f04ed25ce32086de90cf13d44eb486396c22ff2425c15f12e5201e43182b3056a212c40382ef10cd26ce16c8c0e935b27a441049ab89e215624d4c6e90dce25644a68a9a93431584445499f8e262f4a482c06108ae24124cdcb3513c5111e4d28447119d266666b88f4932f033443b89e6836b1adc09b41a7836a069c045499387de0c5a4c8c955123e06424c5c2a305d2075c337897f84d222e242ec23305bd09a613782690ce91eb642e87ad12f707cc07d82ae812b0254342470987ce041420d418d901220143848d4c813b02741ef83fb06b606324bbc1ed1481027604e84d0834307cc1568b930a6d027604e84cc823f04740d0811e895f))))) (q (q (q (ReplayFast.packedGroup 6 0x241c0818c1d0721137e243892a85af0b5c04344c9928a12860158c271251122617d824f106e1f44342445b83321f44091444386721f0205ec335017a039c1f78b74887f1114109c5d7042510961768674880b338c04343cf93b232a43ad43b985ba19542c4893c8723122404343698bf2257a1a0c62d148d0c662478086836706cc043424f84b6093c2ef42e785ee09dc2f241418c3a324a03bc29d05820b0c10f81430282022c3f0827b00ee092216fc58f0dfd09e61f5883e8427018427c84c90ff9021e0438842841b0a744744087856a0acc402882b00360bbc423404b8d5a048a022c5bd03fe1f2201dc3cd0075005600a85cf056600741778045108e0ad441280d3041a066c5288086808b0054159821314b2173c00e82ef056a07c40228705126e0a8c0ea8abb12a1011610685cf056600741778015128e0ad4412892b03360c041098a59118620040f88bf305da0b9413c804510d6012c168860716ce0c62022c26f04d215bc4ad8044842708342e782b3003a0054177894712560ad4412819b03e2230c40082130e0a0c041728267058a09e413782d1044225443ef858313fe0042109c9371782084a162c2ed05d623546a9856e842724dc4aa821303cd09fe17a87b2841b0ad400a85cf05660074177836903e1079e3268c3d13750596464890e81d30c8442440a58c5a1e72025c1e70ded00a632083b119ce03842fe86e10f62247200ac2b50c2a083400a86410cc1005630a820d165e00a42e782b3003a006c40a801501d20b14025874319ce20343e281650f66278c29687bd0f76038438686eb0ec20ba415181d513160a2c13f85f50776029426b83b305fe0e6c45c8a8510ee23ba13fc55b0b1e1284477420d8b9e0acc00e82df002a00a43a1804b093e130c13f87ff0f66278c3dd8761099a0eec2fa85f30b72083216fc029009603a454d427f84fe16e410686410b9e0acc00e8615097e130c1fe882d079e209a106c0150b9e0acc00e801b005220540b2804b0e8603a416286570ab612844778be50b1a083422e427f8c82185432f41658c2a13f40b286410cbd00a601481658f660acc2e782e5003900a6320801501d2012c2e782b3003a185432b8be3188a059421f88111046205c4f986df0c820d2454f8029103614fc4b8822109ee09fc2498481001d09fe11082b909be264c67a4029901a1f145f98029127e1c1c3db83b90572215426f402997e620343e281470c820fe415282a303aa00a420289c1002202bc35081d710a905962e782b3003a006c02585cf056600744028195002a208c40687c503d6206c1a083bb05ce0e4449940158b9e0acc00e801505be18d430a8ad8802b09fc159801511de13942e7801d01d20b1429f816504f22a440ee801b10b2205200ac5cf05660074074816504f2012c32b8be513f6117416a8417010e005216fc47f09220ff20b2c5cf0566007430a8165188a006c29441658b9e0acc00e82b902ca242213fc6350dbd083625f83fc82cb0acc2e7801d005628c2074c5cf0566007415a80e907960f5430a8c45088503a615a845b0b9e0acc00e8425041a1ecc13f80e900961d0c316801b14261f144068815011619340b2852d0f7a0384068870d0dd633dc4bf420d88b6109413f80e90b9e0acc00e86150c8220b4622866109820ad43a183fd041a17d42c68840841b09fc32086df0c2a20b433084c306aa0ad42e782b3003a311426083fd01d223ac212845b00360b7c106837285bf1d0c18d833105be15dc477445b856a0acc48585950b0609fc2e7801d0c2a110e1fe863f17c2022c2608660884b27cc22d85cf0566007445a897b146e03a400d88151a3a291213fc0e9056602144f9845b00be1ce4477844304fe22842ad82970c421e04272837306360774212851691430214413427f84fe164c2fa444381d227cc22d82b300be173c00e844312f60214450827f0c4217d43c0855b06e60c6c00d82de9143173c159801d01d227cc22d87430e72210668788ee8e87208c01588f68e730214413805f13e6173c159801d088625ec30a8c4508b603a42ad858d0b160ff431f843f1046205416f831b0ca20dcc3d8834706aa1d1c582849f108110fe2e782b30036007216fc823102a0f7c3a183fa80970b7c02542c5902200ac463404b8b9e0acc00e801b13060b142e782b3003a006c02582b50cae20541b4c44b17c90b1635888f10589012e2e782b3003a006c02582b50c2a10fc40b404b87f2173c159801d0036012c15a88ef06d22aec54b8735900a217c23e8c9e86d3173c159801d03aa0da430a82a30dc217f63a388a11a5d0da63208ca28097006c30a804b06d218d460c43698a7e1ce2025c01b00960ad43e2404b8a7e0c8427283df0692195c54e86250c821ecc2fe8721129a1cd4179836914ce2fdc295856303ee012a54ec53f0c2a1ce216fc65705bd212e1ef884a9093037c4244a9b8cae11745f243fd80322a6a067c3e3019e0ff2477ca3b11dd07ae41181eb10091f7619487dc93d72c0428c85150ad613a44f54987831e261c5a88c2a9537005c007801092f318fc4bc401180221e7a39cc3df09ca0c8439c8cec947728ec44a48078c6e0ed23fdc7fb100d137e26f8806860733e4403428f851e201a12fc303100d08ce119825e88ef08cc23b49b39366201a436c23310d9237611988dc9217) (q (ReplayFast.packedGroup 6 0x111e1688086884724fc07a440985de23f40cd4405844a26aa1e6c47908920cd41e88cd5145e121418a43bf8c5a2c221dacb730c950e8e25c819a872b034c06d89d1010d0da64708681088d02ae05585ea836b06d44494363887a12d427040bb98ea021a01ac1cd181a02ec01a433d8906021a15ec481010d08862db89348213087c0dc852e81b313b4668402991360b943d98d0f1136341c0cd803f12420e8c32384ff18a600a43de865080531fe445d86eb10f20a9404380c505a2088442a879708fa123403c800f1996089401440ad81ae33da01fc0151a0e066c01f80ad01b2219422084b9110e0f3427081a70b7e203a06cc015015a04241aa80d9120a233a06cc109007e005406c8887079a240c040892704b6165419e877f0dd60af219ec53f0692139429585a7051617c215ec015090a123420288f484b7077448082a282130054683819b11360b944b987b281b30054683819b188a005404089271a0e226c0568903033618f42dc86010bfe0d5448288cf01b207640fa82a315ea2fda06cc53f09ca151400a87f901b21b84373894d0fde308c08485830522156431682250f6503664b285830ab20894651403f802a226c01f825b104200ac06c425b87a20054683819b096e115c509836a807f005401f80d988f223d201fc015119e0364410803f002a233c23e808701be0364410847104b6065c4398d3f1205096e31f84ba84ab11f4043408188f6020211dc9a90dd21b9c4ac894d07fe145a0a0c5bd0bd90206040819b002a0504683419f8fd21fdc2eb8352828300540a08b7b052a067c2fa88cf079a221c41c84870a7e06b448a4141891e050404341ad8b020e14204419f852a21820a0c1410c6e121c00a88f501be0ed40cf891503ba0aa433f86e9119e25641e88967120610f4332419f81be13cc68a82a90dd22564201831b145d057627385650a25050600a8a4c822f0c7446b40ad802a0ada040c081002a293a040c5b9002a121c47a808107be123c56580868103005431a8819120500960128045903e00544104025904615c4138880d0f8a00c438287910602059c5de87bd0dd61b746b58d4b19ee1a440228a0b174619d412a825b004a0efc2f04045977a1ef43758d6b101a1f146a58cf70e621b143db873f0dba09c401887050602059c3c8857107f201140cf867517ae09541b4840104760e541b14045977a1ef43758d6b101a1f146a58cf70dae1b7413880310e0a0c043c8857101023044048823d0476075c2a682e5043900c649b899080130a7414d8009056a1e5a004c2b5135e0ad417e80090956182c302866080130ad4022860f015a002401884c8801303ac0048045015a0ad44938d0f122a0cfc0f68c608013011405682b50c1e249c0048d0f122a11bc24c833d074e322a004c29d028212f425c811701d6002402c84d9025500c601880330a3d050615a803f807e26c2056c9b109ee120c16a8497015a003a064c8f5119e108c48a40ad8c162b5432a404585a201e4075800902c60af4665802984f607a411f40098012137c27d8029008a01ee41a80150991011601481ad09f6011444e889503ba21c2022c4fb005205fc1388c6703ba02b448b4029835a13ec02c80c901d6183c4bb81ed00f6003c29280450b461bfc29082b5067e23d430282ef0336050449388bb0ff2233c0148902808b068c02c81ed0012181402287ff041e17240ae4525856a226a03dc07b197d13ee0648cb689ef0bbc0cd44ab9a0e066a064c0090c0a12ac064819a89bf0b4403c81e9150d13264938d0f122912ae0d68d0882bb057425544a187d610dc541433386e20ddc1998bd888b312ec0cd43ff8bf614041ff4213888a01843a785d706a2084c0b6884e8773149404543ad81be2e2a1bcc17102ce2e920d7c1af010d098e05f82be84bb05c44da42598ab615c418141fd802a20d20f8c2ef111225f451a40ed81da021a0cdc19b099223e20cdc19b125609644948015124a07c44698543123207f40ea8871146507f612c8929002a24940f888d30a8624642a08357147207f43aa8993005e1bfc12e85530fb20a745b2425d9252096400a892503e2234c2a0854312320d5c017837904c507f612c8929002a24940f888d30a8624642a0835714720ad401784fb03ca07f43f4855104ba1b220f8c3b91251066e494864703362f9426f845911f21284412419b9252096400a892503e2150c2a08919056a1f941598825113e066c46e83ac83e324a446982b514ba227c49481f10773113c5f242599252132447c84f70a52113c229843911a620944838353077209644958103092a021c0c78ba884b3040c4948015124a230c4008259054a2f0406b852c84b3040c1e086e10dd224fc3768a490ec21edc157816f0abe2f2c5e48259094e222a296c929002a249446188010546075429682af0dde25542af8bc9061a33dc43b891906ae08d4504452d925200bc00a88c3100207cc0df85390a6e19ac27886cf0b96092c0fc43b9899223e4494852908a6209421c8907020613dc00a8925089e234c1e088c310020d243918bd10bb21eec374877103ea07dc1dc892b054a035c456864d02e217e45d943b99252114c412801514be14b443683b91512021a296c929056615f444f452997ca24a207ac7070f6e0bac17680f489ef132447c8929056a0acc5f18825113e) (ReplayFast.packedGroup 6 0x1734473809b04f221a204dc01302ca26c440581a10d52026c292889081370684370801302ca13ec0bd809a8343004c0b289b1101613ec37681a102b222441f5840909e22faa0acc98d0e8e05620d0c4c70137026c4444159820612940d0841b0b4e2e6204dc01d07821e1c44a81cb0c76004c0b289b110161254248847f17d605640c7896509e20a9c53587a9013607543af855914f21cdc2d3873c898f004c0b289b1101600743748761098e222453b849483431d1c3768103094a068415744c794921bb400981651362202c24a8beb008213c444883eb081109e617a84fa82f709e43f6817b08fe131a292c041092913ee27d801302ca00bc52f84c909822faa27dc01302ca26c44058be3112200bc5c288890f0e22540e58a5f09ca13645bf84c887eb00743da84fb0136287443483f50c4513ee009847f02c901362528103009a1aa402044f7885e05ec26344ef8b4e1322271c5a709850d3e09e876e802713dc44487d509de22544d8880b1096224400e83210396036c27e8a2909ee22242778895003a004c44e83c10faa26c4405884b146a036c0e58321110a13ec52d8d030e761d143a086ed0dd61c844a682a706ce07641a7855b0caa2c6c6718496869f0d1c1908a670a220d3c27187170a7219ac0f983f689fb15b40ee89a9054d13ee43182dc89ef0ad445a8d2b101513be54c87871479139e50f889c89c312f404544df827205f2244c4ab09910b8e0698488828f051c171449d828e21720ddc1470375126e0a3849a85c3051c24e4163828e0b8203fc14700fd05160a38144810f058c04342dd85ba021a246c48d010d068e0d18086834b0694043407380e6021a0b0c161010d01e603c808681d703ac04341b18362021a0d5c1ab010d125624a808685ab0b5404342cd859a021a16dc2db010d0396072808680fb01f404344938926021a24bc497010d04fe09f808682ab0554043415782ae021a0adc15b010d04ee09d8086827304e4043415382a6021a09ec13d010d131e32b84c6833719740cd44d98cc2066a264c65f0335130e331819a897b12f40cd44c18b82066a25fc4c1033512ee2e2819a897312fc0cd44b78986066a25ac5c7033512ae2df819a891f16e40cd448389fa066a240c5ff0335117631f819a88ab18f40cd44258c3a066a208c6410335102e21b8980823f2be408f44098c32185a188c31109dd07c60f8802e86570c2c19544058a8628921b5c45706d50fee1f083fa87eb0bd401743858c8a0fd2181c6430809056600d815885a30a2c5474121802a048214bc29711050a3600a8cac84af0b642084253802a32aa11ec58f060507b62c0883c83d707b467841e184a634e20e8c01516f506fe1598165891e223a05ec45501790246151893f05d61edc37386db003609c411e8c6705da02440b286c282ef037c671893f13c20c2c07a4001856a0002012c1bf03860a32008c257114d000600d82ef002200045148be5102e112c204802507be28cc56582350e69004665181d1091e006c17e82ef033600040f5802f0c8200446a684f51382102c4e6401180360bbc0cd8641002a207c000882303c215c413881d1091e0bf40f5802f17e6004427a89c1053607944eb851f12f20fac4088c7906a60f0416881768023006c177819b0c82005440f8001104607842b8827103a2123c17e81eb005e00444c9829d1aaa184c34e8357089e20441e082d18a8224c20f0c01b0002074424782fd03d628cc11a8a6f0902327a0e8c01b0002208c01281e10e0a25540e8865083c3006c0008823101a1f1400a881f06b61ef4375801b002a207c3e2880d05fa0bbc000882306b61edc39f87b10dda0bac1768ba30cea1b34352802507f207ac27f8d4b054a0a8c06280e103aa07840de81bf17ca0b9440482d1055e03dc07d8cef082e337c1fd845d0f3e0c6c03c8d6e86b70bb45e58bc90abe22bc4514001803600541ad8409056a207c3e2880d003e0e1400086ef0dda24dc381891f174610361758424870b29f4651437d99c63014617435b88fe006c15a82ef0336124438083fd0ca613cc20689f28597233c00a88cc846f1fe400a87f4843b27f40cd41cd896e066a0dbc47f036e328a0e3c3bb099d006e177801b0335071645d8015116d06de24883fd0b12287204ec0dd019a235a01ac0d5031e0542004c45707a206dc5304005839a0fe44cc803480070e143714001891e0004382893719c62594043848f00560bf417287b3056a009451d82d5180e3472000c015091e12d417282eb05da000449b891f106a2e8c33a4001802a20d4177819b0f6619042478271173a021c0008bad05aa12ac5018483059600241fe400184e2123c25a830105d60bb45d18675123e24fc3db81650dce1b6c37489590dc22e7404387b305de066c30a802b004a0024000800303b6339c337400385d60bb45d18675123e1b9c36d86e912b209c45ce86950daa151c00180e1004e100a001c6950daa151c11b88a906fa0872000c2eb05da19d4352871504e22e740cd86410eb61d243bb802b000200140eb82370422071410b81c705920abc07b8cef082e0a440bc83fb00062c3c333835b013a169c3e9832c846f08e411b8573115112d645d802b056a2032255c6410c2a0b546bd40038006119c31989cf0d3101c6042827b00e207a4124448f881223d223ec5c90485))) (q (ReplayFast.packedGroup 6 0x109420884d8889f120c49a41cf83b2077c59681ce88871304527436b88aa123c0d4408981120daa21cc01f1045102e26085588813111c3d9409b8822026a1a6c3df069a07640ef84090dc224fc3db82ed17962f242af867311ae1aec068810514fd10260ef81d90ad2352c43b89bf0f7a1ee4386873705da0bac33a8275060213bc608434d87be15a4151867d11e61b8429e83270a021d1c14882ed0c5618a44dd899f0e320d34582426f8e0e1edc20c826f0add1016208848886d712f41b5438d852a0e321fac1b3059a3132131c26302550f36223808705860ea403c838709310aee15d84690cd90ee6177802f002a297c16a8655140616842a884c8822f24541dc8895003634ea05cc0db0f1e1e444c68949130a067446284030172075c08b43bd875209221dcc2b312290ebe20884c305821364118848082f3104426184c9084a05e209cc2c30272022a1c6c483189e0e321d6c49f09c50e9e0d8808a873310441cc4261882209821ccc44702720b0a1c9c45509b10e362408483014609e20d0c3bd03410e0e25e829286c70e8c26c4345906a24542a188ce866701e40f4828b04920e9c2c182bd001d0c5e1ab84810dfe168c2608455050b14cc0d4835284f3120c2644261843e0b0212ec3f312ee0c5a116c443087d083662b8201853a07b609e82c2838f00242f641a9874610940cd403f874610942514009838e020400a89270352094c48a83a7110e15442a9828d0ab600fc0ee80090cfa233c29f8140838f020400a89270352094c48a89e5051906a60408015124e11e447a82550ab60e4a004c081002a249c2ad85cf07a2071c12983cd08e611d400488f50b2e011447f8b950f66240c21e8363035206e414c85f304c20b243078977070d071e0408015124e0f442ad85cf038e11d423c8201001223d42cb804511fe2e543d98903142210f41b181a90372312c47d41c7802a0e9c443855102e70f444d1414189021322042c0a308b21204042411587fa22f2051c4810c0e117422a8085862a14ca005c00b0ca602141428140810b021400582d9059e0054051822d03da31ba051c08508fe124441c8018810b002c16d8015010a211439281d5063623d406f8d00810b002c00a82db05b2028c04085cf010a175c1a88115088a011448a88f5031e034c50c81dd152a2a2c4c286e907ba013c355875b12b2047420180fb06361e841b9849f038d045655e89cb0935044e57d8372810b002c04282da8017028c0058351041a005409082590679002e106800b067a175c090808482230dc45ec837680170444106846f08e2048405189fb03fe002c219833d010b005412c400b852a002c04281730115021604282b10229002e14a8383157a11140054111841a18e423784710caa0e0c09080a313f6020400a85370b7a17a42f383330562117c3d0800b8226002c08883450771096647a823b952e240a106c259041a028c52a823b002d09660518a5504760062106c0a3041a2954007823b87961644525420d802a1e5a0d0c57900d60c7c1cc40a38146005441c8c6e814706841068383002a1f5c040891511ea0a5411d8a4b067a0ecc06f8a5b0156028c3a282d904921bac56f423b802a23d4190823b0562165a11dc59303ba156c11d82a6841b173c16541a19072173c165801511ea00543eb8915002a221c2c881a114420e742fa41a1892e02ae34087450dd60eb2024c013113500f61f58435084a0e8c20587da806f127c07d87a0803b283c0554013802600f43584013856a202c0d08895041a012444e803d0026059400e80370c4507c62ad85711466147201bc02f03e2096401b420d818a068444a8049113a0074152893f0f6e08340178259143d083601e862283e3180c54181f10721068601e81a117c9017e1ba837100be0f6a0d0c01d0a7a012444e89710ad213943ea86270342072e2d687b10f721dd44c68737125e097458141a18092139a04dc44713ed00f600981650872114c448880b0206026c00e801302ca112c22788890782012444e8453101610e444883530faa00f40e581a1112a15a44b8820d04f21bcc37a873714921d842f2816f04ee061c641427987820abc0f9853b0b4e17743c7879b0f320564341876102de129c37e420d8c5a24e44c787b10b4e1bb433b85368343004c0b28439089e0d4c04d85cd06ae14e40f985330b4e072c00e844b11120f040d085dd11b61e3a0e5c09b0b9a004c0b28439089e0d4c44481cb112a1e0c0f9820d0de20aba106c09b0026059421c844f06a61f3c44481cb112a0d5c51c879513260684024889d0f6e24e44348a1f0822083201ecb1f013606842e6801d00260594225844f11120f0421c83530dde1bcc4aa873704a2072c44a8357007a14cc2d3826b0bc100f604d801302ca10e422783530f9e0d5c51c879503421734024889d10b600f449c838510d10686024889d003a15a43e38894820305e40cd409b80260594225843911220074227888912fa0d242a083c100922274229880b110a1f540818bd10e4617640fa81f70efa1eec3cc86e90ee213ac04d81010dfa1a541e486cb0e5d04060b8874b094d026e2a084e50ad210141038323063e04041d7888b0e8e061c3ac8ba48093004c0b2801d09f6026c0d08049089e10e41c640498136004c0b2804907ea22520d0c013090e059204dc01302ca) (q (ReplayFast.packedGroup 6 0x278c3d98bcb0aea158c2ad8237038a026c223821b03aa0d7c12480af00f21e5a10dcbcb1876082e382875b11462fe42b741cf846e071433e81df03b219443de87bb0dd61d8415280b5816606544cb8a0a816707f411b81c5106a1a8405782e50f66026c22383330f2d001e0fe8237038a011441a828b0166001c28582a3127e1edc32685f912d9001e32887b10f7a1edc37686eb0e7e1db41518d4b19fe07540ec850d000e19c453486d30d4e03dc0f9820f05d6018438d81f8816708dc0e28045106a0a2c05982cb00c202d42b18575039e1ec43de87b70dda1bac39f82a31a9633fc0ea81d90a1e19c41078a690d4e07cc07b41cf846e07140e78bcb0c9a079c37086e9127e0dfc2fb87190eea1d84383878b1146063417f82eb0d65063616581fd106a240c1a582130a5609342d940b58cfa19440ef81d90f7a1eec37587611a9621dc33582eb0312279c4ab40b38642340c6738b390166158c2ba835f11962852059c65116861edc2fb8a7a810701240148117010614f405a80b302ca29b441087c5101a15a415e84930ca20ff43d887bd09e21304376870d0dd61e945d1840d05460a940f988e510ed02ce3e2880d0ad219443de86eb1a961c345d180b2816b045c041853d009200a42b480b50ca21ef415a88bb0ff221e205ac0b502ca0ad424982bd0352221a05ac5690ca21ef438686eb1746352c15a88bb0ff202ce1bd82a28107045c02480830ad219443db876d1a6e1ef43d886ed148621e2041c117009200a42b4867d03aa0ebc1fc80b3101a1f1410d87b3031a026c041881104161ef43868ba3081a21dc057879f00f21d32041c3c10ad219f40ec893104da09d41e983230f621ef43dc86ed0dd61cdc176840d054a177434a80830da221dc472878b016a07e42da854909ca0c7c1da862b0e2502ce024811700520ebc1ed85690cfa07640ef83f9066e1ecc49c87b10dda0efc52180b2866f03b408b8049005215a433e81d501360ad445d88cf00c219443d887bd0dda1c345d18383015e1e5c03c833687b7045c01485690cfa07640ef83f907b61ecc49c87b1077e02cc15a87f887b700a404d82b50ff222ec1e081170ad219f40ea893104ce09d41e987b10f7a1bb4375840d054a21dc47280af03e61e5c02c820e87a709d42b743238eda1edc1768323179222ba1d7c56902ca19443dc873714461edc3b68d370f7a1bac3d886ed0cfa352c1c1ca4306f721dc20640a981520f6a0a6c46902990d8632a833d03a220d2181c48104f10ba62608302843719f40ef81d9016718b449c87b10f7a1c3437582e917460a9435080b50166086a1a6c1ab04c1050625a814080df0ebc1c18172805301bc0148a5f06c60ac400f82b3090e0a7e3fc890302be23d20e6c655140615442d041b994060a7a037c06f028a00a20a7c28706990516159892680df10840148145022e0acc3fc88bb039a034c1fa87b30372240c03783d3119d01be1788a890dc20bcc373894d0dd21afc524874701a6271c1b0805300a21a5434c868f0ea612c41bd81310f4e01bc0a741b9822e00a40a282b3084207341fa87b301a61fe445d842509b2117422a888707a6233c20d81b9121a10d407488f487a70f4c225441b805205141598421039a0fd43d9862d151224fc3db84c30956106a1faca890dc21bb43fc82fd0572104426c84251206040c4b482ae87a70a541cc41cd80520acc21083d303990ebe20882cd07ea136430283ae87a700a40a282b3084a1364149c45d08aa06ce2468886828b045c014842105660e8c25e8293028a06cc48183d30572058c229cacd12950f4e1d18421039b240c5ca839111e906ce48181030ff20bf43d989650dc21bb4157896902e706cc1668306828b0e8c08b802908420acc48187f9117612f414981cd093e0d3406986b9151223d437086e90dce24fc3a38a49129a1edc0a287b30c5a0d84467844907a6022c0b9844b98a623fa0b9c4ab02e510e6303853487a70f4c332841b98a6193a1b0c103138e1c2420d841f00a60d841ae85fb112e21dc28a41458822284408482c1057e0a740a244218052103e1598cb487d318ac314832a878f0fa444b434d8366081e16b83068353120422a84c1099100f607d8103007a240a02bc48508f2221c22a84c1035100be22a8886805300a424380568053103c02b804900522f8c6b14029881e015c0248117003600a421c880d0f8a011440b802f08962e142b486b11022139429e83490cfa07641c880f510f224fc3b687790f7a0a9410384eb179622ca02bc34d00920594015801f056a015c0408835022e1ed42214057869a012408b816514be015c1b1c42506c5015e015801f06320ad43fc88bb010220d4481845319c61b841ef84e505220bac176893f0e0e351c02b867908ce306a02bcce30dc20f7c272829105d61bb417680df1a7e24fc38386e70e6e253437489590d7e1d1c6a386790d2619d4399868d00ae15742b5888b08da053c6a4840080af14f427283df0a26144443b8327020a0f1c2108057055d114e15a84438902297c22184c8869b012408b834d05ca114c3d9440f88b2045a1ccc00910c10d3622c88eb069a05920e7c1cf05450d3601587c5101a10e44108045005e0b940bb87b30822103c1a64261888e0e64130808a805300a4493445988b2117e15a892688b30ad401444538746) (ReplayFast.packedGroup 6 0x2a400381ab0052045c05089d505660a1c2408bd705b2297c410829f009e07540d484d9097216741de8886809f340c3fc815f031e22ec15389850dd21aac3ad89590246047417d86810806348457f804f010603ec467831b0e260d44059854506e60e7444340a1814202d2064c46f09b102862e7828717ae0b6452f80c903aa0c1c1598821053e109426484d9046205d411f80a10375032652f82a70dce25345038bdc816b0a1c16c81fd106a01142c98257053e02d407c8461032e075455e82490752126a05ac0b514be03220e6c33d0f5506ae00380a9035605120dbc53d09ca0a9c37486e7143625644a68d2115fe2c0457b87268357201c1598c8e8347124c4434015924e0054491418d834a0e9a0abc411099102a60ab8117000e0acc0544157800e0acc0c681170132208401481a311ea055c0d48c6e834727bc374876112b21afc52481dd0542034c0c780ab006a052c5468ce71a060bec57f806701061a1435b82f1026d063600386470566319400382b30132208416d8157001611dc08b88350ada297c0ee83f901b605943738a1b129a240c53188cf039a1dea0bcc2f1111504e614a8411059a068418386050f9606c416081790272089c4f4415d81aa033c2a54157822e077404c8007005205740ab818d03fa2ffc3b9876d0dd61edc5de8ae7104506360ee84e5124e2084151857704b6063c06986e90dce24fc35f8959129a1edc0a8818d0a2e193c034806b07f20fa20abc1dd02ae1e1441a415783ba005414a89270aee0a8c49f87b712721ecc16681a1060e055c3e541a188220b34202830709b205d41d3418d8b2e1d9c47a415d8132001c17e8029022e05740d0818d03ba13942e782cb008a14fc1ca818f12ca08144e98ba70dc20d743ba87cc8343045c0148007013205740ee82db031a03e62e7801502420b2c0b2859701f223d20aec15d031b1ed441a41658b2e0a9a0aeca5f03ba173c00a804502ca048416d82a102b9059600a8a5f03ba165c47a82a7143605764818425019202d652f8488814f195419e81d081330ac4003c0070091020e343875100aa12cc04c84ce800f020c0038029022e006c0ee80a7008a09c44a18418814f020c0038029022e029c05a82710ada282c22f40a783ba0654151893f0e0e295c0c6816514be20d4090849d060620d40ee82b505461b9c4a686e10eea1d1c3fc8a5f09ca029c165853f184606840ae8c6f091e1324212890317ee130c0fa849f061e3122053c4e5056a0184228810106aa0dd4489831b0a2e156c23f88870826123c2f684c305061ffc053891a831b063415a80ab152e233c4818213106a09c45ce418d8f6a20d40fe80ab152e0b2c4818ca30203109452f84050193040426c40938d0a253a041c0490106001c00d809310420ee46514093810600a404980c90091040625c84b703a20a5c04540c9802a0b943d982d50192123c64740c994be191c264860502f22802049c083092a0124003883504e200a408b856d03ba020c52f87b512ca0b9424082b50dc21b9c49f87b30ff2032437686db0e0e0b5403082391746084420689b9057e1b4414d81e1013e0abc07d8497191e024c2608100829b10440f64083822e001c04180b583fa02a668789268107001c08b81dd0092006c2b689650dc21b9c376894d148622c40488082800f001c02480a914be02d44e288348153012400380a9016b0b4c65140a9809200a40548007022e02d40db81650056208453a8a97102222d447540b5809200a4054800714be045c05a853d05d605340b282b5105105b6212890282d729ac467414d832a037c6718b9d05ca0bb437086e90dce09d437686bf12b22534521814b16521a540b586b7065211ac20040b5809200a4054800714be045c24082b511761fe443c8745016a20a40b240b5856a23843408b9d06d2240c4678267087e0d443e081e9006605b42ce82488153001c05a82dd14be02a205ac007016a0ad46474115884a01e40f482470492155c13d84b7033502d616e8589016903ae1c480e5853a0d3a05aca5f0ca902ce24083f109720d4421940a9940619542c4833d0229027e07580e50f2d02760d581a30115024e222835106ee02a409540078092006c003808388be208a013c3210e8a1dcc1fd88ab10ee19fc07089ea800f01240148117010620d414581fd038a08dc0038165004e02742ad85630aea142c15186e9127e1afc3b087070f6e0bb45e5872d11461af417f82e50ade1ecc046809f0126104405982cb0436344c0a840b388220a2c1ac853f0902120c0cd85ef093e0ecc2698492813b08dc0e286510f7a1eec375876105460a940ef81d90169009e00381650416073c2ba8563046e071402280270f7a1eec38686eb0d821d8415182a503be0764059819508320274162809f0299009e41a82cb00c215d42b1855b02ca07f411b81c50516278c5e5864d03ce1ecc1bf86250bee1c643c5821b032a009c0ea81d906be083c04e81f317421c14377877711460abc082818c804f0a8c50b86e906561afc06e802702a1086e24982bd110e123c11285590bde183c1ea82608417073c2ba856303fa08dc0e288350516082c3de87bb0e1a1bac360876105460a940ef81d90166065420c809d058a0f0c0a6c0930299082e2ba8563046e07145e5821b04162e8461d81d90139082e5e5820a8437)))) (q (q (ReplayFast.packedGroup 6 0x15a432487bb0ec21fcc47a88210ad219243dd8761167a1edc39f80cb0f721cdc3b687f91176165c6908aff00da093c1b740678126208447a87f91176009c08b859700ce0c8404a4067804e23d408b80931042340c00387f911760bd431384310b2e269c20185630aea1cec3a286eb05f205940ec8505161a019a04ac1171a06001c313809503b2143c283864918861ec43db86ab0eb6349439f83650cd606644494095800e045c4b085630a060bdc08b8d03000e189c193809503b2143c32487b1052234944ef409591822614355875b0c620f62036c06d134e100c28589f080db14342848960804f001c17780490566009a01bc4970399009e00382ef0092024c45d87f911ea249c4108027001620d401b8007022e057c06d83c10a860c8400a8a5b06da1cec3a0873f00a6263417c87210e6e1d7417383670ba201b201bc8cf000e0bbc024800b106a23d404988210ff222ec08b80db02be240c1a8809905ea0254681803703b202d469080a70b56057205ac18f0e8a1cfc341875d0cf6048c0c980fd1a2d029e003898d033a045c0ec8d0301b600545768d21019e2a0444c85fb02ba21dc34f86d705ee086201bc18f01b60a9c4c286e90d561d6c4ac867b09a200dc57640998126208447a800705de01243fc815f120602ac3d984f9002a0b64143863b016a07a41008796804f23d40498821124e1fe445d8007022e029c41a853d0b5a026419083c10ed6036c1528b330dd6009a04cc007124e029c41a82ef0092024c410809911e902de045821f057d026600385ad022e14f43fc88bb002a0a1c06d81b703aa077c0ec80ab0f6602d40c7809915da100c57f88990fba1dfc3ba86830f1e0b8a04cc53d09ca1cec3a2873f0eea1a0c3ae892f013102d653c8c8e81570bd400340a7802a001c177804905b2024c14381170b2602ac07c81d504920ea405340ab800e0bbc02480150b260b6448583cb014f31a432a4093814e001a02ac2b3119d00560548014809f0a040ff82290b86099200ac0550156249c2438093119e005400385cf068a1fe445d82ef0092103c08b80150782001c60181dd0ada0a8c4a086e10dd21b9c3ae87930dda29244a689db04a20de428c851311260c94274804f0cd502ae00382ef009223d404988cf002a045c0ee86890ee61bac1588164815302ac0034093800e02ac02a8093124e121c05a811703ba001c05b80a9054205ec48140b7802a1ed408b4095831e0354354873b0eb2048c2018be713b1024e4938015022e02d40ee88f501be0aa4373894d17fe1b843768359000e0bbc02485cf081e024c04a8903087a0d4417a87b3059e11dc3d6848b09b6044204ac007022e0f7c35c87f11af227d425682f70129024e47a8093016d02d602a80b4818f121c0a240b5800e0bbc02482b3124e0c6400382ef00920acc63180a9000e02d406380ab85de02aa05bc0db022e077400380150ada0a9c27e86e10dd21b9c18586ed149225644a68737148602da063c8f50232165c3fc88bb002a001c08b81dd0ada059437486e7149225644a68737016f2bfc22d8881112502d6054800705de024c055c2b30091024e08b80150a7a001c08c81dd06b215b445d87f911ea165c0b2815f0dc21ba4373893f1206263452489590ec2253439b83511a420ffc28b831b065202ac04986590bc20eec2658112815702ac05a85d3078a196c31782f705f21a2a05acaff0bc213542d885ab033223b2049c4a904d609cc2ea8963012621f410b854e815709cc2ed85d509aa061c05b40a9800e0bbc4fc40a785de26c2033c67311ae1aec09a8952809f0fdc07e81f902de270a020c71311250056003804f03fa005400382ef0392010403d8045859e09fa020c01503fa045c49080810082001c17781c90156037c0ee82a70dd2292435f82b1008a0bec01a8d03040a019c262407b9242048447a4071837e23d2020c04100f50156003804f93ca045a020c00705de072441a802f05b618ec053402f84fe001a016c45d005d00a6212845d002312e426c4007809e004405a80a9000e00a408b80d30686034c0c781fd038a08dc49082a50dc21ba449f8a490d7e1edc020814b120604b4212802d0f66104450889f7051e101416184d902ea0a7425c808b0f2e0a34038402d81a6063c0a8814b0c5a031c47f8131072e156c2b1844f0e2619cc2728687005a1a5c0748a8d1a06023c02a411b82a60afa008c0a9000e0b5c05a804f0c8e046c2e780110f66026c0d581a503620c140458261043e181414e82bf02ae054c25d825f047e167c0f48380835702a404d8411000e0b5c14382b303560b0c13082c1027a04fc03982250f2e221c1cf80708357001c054828701360b5c0278647053a1e5c03c81e9049208fc1c58225147d004608b804f005215a449c87bd0dd60a8c0ec8bc1084e1eec3b087b90e6e1ec41df86f90dda18b400380a9148606ac0bf81a50362022c125866b05fa0bcc34a83c5037626d400882ba837714f40a0c481096a07fc21c81408357001c05481a185ae14ba08dc0a9000e0b5c0278029106a288408d87b30a5e05fc0d281b1011612ac261849f1329047625585ec82370b5c0d0852f0c0a06c413040b5881e001a050c0fb02361aba04cc11d1afa1ca2027c04f013202a40038a5f05b20acc414404f809e02660a28006806f0f7401b404f8132) (q (ReplayFast.packedGroup 6 0x5360a6819f8f6600540acc2e5113505360f8848103f2044412982250f1209d41c2831280af357441840158562000e00180078566004a001c0150006249c4d68007012e08fc24081f903be07ac2d282210466015a090c1f902220fb44c9813103d5015e01c81f908fe102c00b4027853a053200ac1f1090e07c441082ef007207e41ca801503aa088415586e102b2240c41882f5053a1eca00ac1df000f11fc09840039176191c0038003002a07c40ea89ad10420a8c01e86e100ae1bb415781f3035212040fc838d03ce0d4c426812080270004009401584a6001e15b8007000607c40f2838d004d001e00181f908f209d2001c1f1000e0754410848103f2094c151893f0f6e067c1508bbd120624840018483002a00b425c819a833f094c0ea848103f208841f782bd002a24841a08a470f66189467a401583f2000c241824f0039001e41081f103f20794467800703be03e42ad80cb005a00542408bf104f2248200ac1e5119e1fe424081f907f204440ef80f9019600b412f892104fa168c1e0819f0a6615141c4899306a602bc0898417053a1ecc1a0862d0792075c0ed87b70f76005449d872b0ec2119434d425f857a093a003c25f12420794467882103f2001c13a8bf1057907c60f8809284fb07e40ef80f90aa2032c2d1427581f2073c0d141f18562249c0f881d518d507c6313882103e22a2449f87b712de077a0f8c1f103ca07e413a811103be03e406585a30aa2067c18982f50f6604f414e82cd058d09d60fc82bd025d07c64938253104207c4544893f0f6e287c2ad823483e308940e782bd0345001e0f8800684db2144003425d84ba001a116c22d000d007600e8006835b06b400342659ab2001a001c003000d0006000800684bf0b7c00340bd817a001a00ac015062100ee01d800684b71284003425790ae001a129ca33000d094641d8006849f094c003424d9006001a123c599000d09163f28006847f1fec003423d933a001a11cc015065d08de11e8006846b216c00341ef83de001a118ca6f000d08a640e8006844f2a0c00342258f86001a110cca7000d086e4e080068433219c00342179366001a109c853000d08466038006807300e4003420b9222001a097c12f000d081e2bf8006840b005433441498292001a100c977000d07fe1c7800683fb28bc00341fb90be001a0fcc357000d07b63b1800683d7187c0034097812e001a0f3c783000d079630d800683c31f8c00341df8dfe001a0eec1eb000d0766168800683a307ec00341cf846a001a0e6ca85000d072e66c800683932aec00341c599b6001a0dfcbb1000d06ee6468006837328ac00341b7880e001a0d5c9ed000d068e63c8006830f20bc003417b9816001a0baca53000d05963b4800682bf2efc003415d97da001a0adc9dd000d05465168006828b3024003413593ae001a098cb9f000d048e5a080068243283c003411b93f6001a08ccafd000d045e513800682271f6400341119472001a084c9b7000d041e2c38006820b161400340f98a3e001a074c1e5000d036e19c800681ab005419640cf8b36001a065c33b000d02ae19f80068153146c00340a78a3a001a04cc521000d01ee291800680cf13d4003406589e6001a02ac58f000d013e2c58006806f0cc4003402f866a001a013c00706ae147c19d8316802b13fc003c007002a029c0498027114a00bc248847f100e00640078064805f009c02781c4804f00bc01380a9000e024c2078055002a001c049806705b2029c03d8037120602ac3d9809901aa233a01bc007005e013401b409986b200bc08b8015000e024c16c80a700f614f42d682870ff20bbc20b80cb0dc21b9c3ba898d0e6e29c40ce834b0e3222ac17c8098819700dc0698015019d019e0038093006e019c4934055800e09fc05480070126103c003802f006e034c02a89871205015601780070126032c493817b00aa035601780070126005450880a700f600dc069818f050e29ac3b286eb019f0a9c0ea8a7918dd032e0038093006e019e56487bd0dd62a242074037800e00dc0494065802e0c22027c117000e22fc67986270ad2010e3d88648806f010c24a803680870514003801500ca0bf4027804303fa20d413f8a2105ae02ec2c18225048a056c15f4043822e139429e806714862d740214067800e045c29e856909ca189c00a8066809f00540328007009e07f441a827f0f4602ea027c0650566001c13f8015050e173c06581a50362031c045838b009e068a065c015040d031e16b81a5036209f4045821f0236091201bc0a7002a201c01b40b5867a06e2053c3f900cb009c017c02f00ca01c2017c00705de01240178015029d00be0038cc1005e001c1778049014e0acc00a892708f61672053c00705de0124159800705de01242d2892681330054003811709ca16b449789b4812b0414083409385de0122032c06501260ad4683800681270ac4032c00705de0194063804880cb01240328007022e2ed43de86eb05662084544839080cb07f40038d07056220d400a828b03fa0e641658065002a121423c828d0442221a032c821000e0054145811709ca14fc04983911512034c37486e70d7e253417a87b3189a04240bf82bf140a04b40324093802a001c508827e80db2af427b8428804f02a40134067839629ca013c007004e189c049811700ce) (ReplayFast.packedGroup 6 0xf0459f85e30ae615841398040806b00d400280570ff222ec41088cf11ea016c02f80030a820f042d6818f01a60a945d38a8b0dc21ba437380ff00a626343b08737033a24b450685af1341017e143825318de29e413f405b808a016a02bcd0b006b00d447a404784a6015c41a4035856200d402380030b5a001449388cf0c4e0f042a0806905ae017a034c571131d017e13f8287060e0136129818d014a054c5434035806a011e4938075104100d641a892709260af4635888703aa0722017c003052a001416b8055039a094c12480ab048201cc2e48047041d001615982b10009007e23a87cb0191004e01c82db06c10016009800500560b3c3d98319005e23d400f83590302240c17a801300720d8a017c487002500160028821053e004c0268019000a08fc1ac841711ea20840c780d3054a2e845d386e90eb62a5454680ff0d7e256401a40058026013400c882100d200bc01c83eb04b6109463781bb000a044a02dc11b10690136026805b0ff2208447a859700be063c6718ba119ce2a545d386e90eb60f8407f86bf03260bd4047405f8026006616d801880b720d4009804f0b4a09fa026c02f0026094402d883500be000c4818821009a02ea02fc251005e10dc23f8491062a017a02dc04f092202a423f808480270acc49382b10025008e6ba81110321004e0098821002f2a4c47a4013800601ac1aa8083004612142248479005e004c10c81c506e2016c26d89930986089c07980170aa205ea041c003004601ac1aa86270c9a112410c81c500b6264c11380c512b901ae01180c1090a11e401f83a3084a0e4c18a402385660ac40098023104201a647189028047008c493403587c200d4201806900d6020c38780d4811f06d40a5402380260d6405e8bd70ff2208447a818f16e20a946a18a8d0bf20f8c1f086e9127e2e9c01186bf0f6e03fc01a83970296035404787110e2a1ad444b8136817b096c06280bd106a030406d895d1779036e212801304a600dc09a82e10c0e0042060c25b018a2afa05ec25b018a10dc0098295157e00a40c282e080270acc1588012816f00bc22880ed037e07f43d78bcd045102d614c811d0115004e68d8012814b0b3405b4013802623d201bc253019e00da042c6010c0e183c03286d88027249c009802f017602140fe8920810b02ec032813503aa21c2009c253026a08c40e786010c0e183c15e86d88007000c00982b3000500ae01c80bd0ca9005606d81e901f1002e06d81e900f5000e0058003002a110a001c0150016021449080b51136000c47a89270182002c05281b3002a02d444d892700160214490800311ea1fe445d82e50f661044052802b09021304082827100621c14175830105da1b0c0cd8141011a1382082c015047a0ba2052c9270016005404280b51136000c47a8921014a03063fc8176814b002c12a40159a0e0ac400580a50916000c0fc8015039602f623d8130802b208400580a50072000c0fc829f0bae13e41a8843d04ba005430940b381f6047a052c0b3124e02943138d07124e0ac400188f5104202f42b88d350c9502f611e82348167249c313800311ea002c2188254814b002c6838921014a0a5401d800303f200240e540a592420a540058398814703a4091408583f2120c05183d103a2081c042405780aa015a051c0a503f2120c10580a2814b12040fc84830509025e16a80198422323a005c097000623d400c80df022e04c400580030052096200cc019014a025a00cc019000623d406f800b012e045c098825903f20804059810509f203043cb4019817a1ecc005809703f2080400c8158817b000c47a8119012e02f411d4119812e000c47a80bd1206046419e8130823307e40ef80a903aa0c6c151896b14d1045e0ef881303d904162eb83f10425002e68382b1022e233c00180971a0e002c49088f5104221d4052cc8f020a029208bc27f1a0e025c05e840f00060a7a05ec1f90402175c27c825d017a1e5a052c00303f207b41d081ca812f249c05a889b000623d40158d07090222ec3fc81f9014a233c673811700621c14377875b05da0bac0908bf912421a6424180970d4e26f42994117800623d449380b511360ec406f80c51a0e000c47a802b10420504129809d010e328a052c0b51136000c47a802b1042249c68380a5022e08b44814117800623d445d87f900621d2438281f90242248408b8119005904861d882eb05da2ef44388ba30f6e075c34a873f164d045e24081f9090614cc1a3821d1609029605a889b1a0e000c47a802b1042249c45d87f9028208b4129890307be2a5c1d88ce7013a031407080870f66029437281c30409021e223811708ea021c03c8073070e098208bc1fb093102d6493800311ea2a4c65a4097890207e42418534803300e404b81410016120416d8211016a0cf40ab820d062a00640f383130406078201bc03700f5044638a80d4817b0a7410940b78362069405b4057822e0e941244015885e03041db400380060ad400a814d00ae04c424080bd007207e409081df03da084c11081a3053a04420a6c47f00ad005600a8d06822313042ac81f903d608ca05ec24500af067c0a681f1017a104424081f90222015c13e84c101d2264c3098387053a068c1c085a3015102f620884810906015e0fc8533000602f408887e900ae0d4a0d4c0cb05c1))) (q (ReplayFast.packedGroup 6 0x226c45d87f90032191c1fc81ff032e233c2a083c1004200ec00f802e807715c413889308043000c1a4854105d60f0454f82ed00761ec43de87b70e8e1dd438686eb0e3e2e8c15282a3176e1a54058802101b219aa01dc003078215042af8bc9115e1c9c45187150e0e1c7c11c402f800a000c000825303fe065c04983f91206305c21d8425005e06e420a82bd0926049c25b8313047a221c13d822302ea058412140198002006406280ed01de039c13680051136248445d87f904420a94053893f04de015200fc0050002024c1fc8903182e10ec0254019906a00ec01e8019032a1fe445d826f127e0a9415180dd019a07540eb8cf7039224ec02d846311b2282c499817104d100660008003003600ec01e8009106a0fe405b87f91176233c00c8903069201043d887bd0e8e1bac151801f054901066ba801b10de2a7c18688d10d461c0c3828747126e0a8c15281db0162038a00cc003000202dc0cb842507d610ec0dc8127057a10541368019062500f600180010076002441a80550516073412982e500ae032c05581c9014e1ecc3cb802d00b6183c08581430592087c2e4808b00ba083a01dc005113500be2128974805302ac5aa81ee8037006c00b401f816233ea000c005002e000415b4017800a0122009c44701361044083811501d50026049800585660ac40018821000a233c01488f5003e005c00980090ff2065c6a18ce115960a7c67387770d560f84212887b06ba0132014c821003e005c0048013000600144678197007e240c1a4803d15121b843a38c13075a107a00fc003002e173c410801300120014467819705fa014c3d9801f11ea165c50c80f10dd2240c52483a3084a0bcc1b184c30c1211542dd8433049602ca00fc00300260c64493800900a61ecc00288cf002e150441088bb0ff2065c17e803f007a240c5e881f7029e15c400f82a5174e1ba40b3803a803f000c1a4862d0052010a00bc013124202044938821003e00bc00b8003002602044938a890dc21bb400480050ff2065c01f8903052a0102017c01310420024017829f05260d8a017c0030012014c3d98013003e208400288cf032e0bf401f803d12060d2401782a50dd20bcc178803b9492047a017c821007a2484040892711761fe401486e10f620a8c0ea81d70392223402d893908c62362014c0030e8e236c179841d083e07d41f284b1111a1d5a00fc013124200bc004c2b1002600244938045005500264108005119e22ec0098009003e0e442cb82f500be1ecc03982550479007e00185ad151200a462f86e08013189c4108005119e22ec3fc883500d22a2406986e10dd224fc52489590f6e00ec481800911ea350c3278aff05f6007c18d831d039a159c17b887e801320d4004827e8077000c3a380d30692040c4e388db083a0bec00f82f700a207d41f388de8013000c0098435052a00ec0028197001211e40e38a4b110e136c3218557180210ac4c482c880d320d414a801302e609fa02fc95d17d100a6001862715121b8449f898d0f6e2c0c0b8802880a7004c037404d87460d8c069860915e5010632382fd0206114c1578163057225a2017c05503b208dc12983d7016a12f426c8607014d00a65e5855f179212ba00fc18b16450066074812e80270ac400288cf00260bf44108029047e00641ca818f003e1ecc001882111761fe41528ba715161b8407e805300a2225c33782ad03ae085200fc039059e169400f8130805300a400288cf10420f041e78029124e00144678821002600bc02f804d0f660f244ad804080bf249c41088bb0ff21eec3748bc90abe0a945e080ad0619013600182b9124e20842b88005119e0f042a087f905fa1d8449884cd14d601a413581690df900be0018005119e2084014854111761fe40098197005e1ecc02f872302da013202fc9270c5a208445d87f90df61eec37482f31792157c5e582a517820a8c396888d0d7a0704099404d924e20841e088bb0ff21d84026893f0f6e0bcc5e4855f1796135c0cc8178809b000c493882115261fe445d85410e46305c4818761149218b41528bc10546035c050820502de07d427682af0dde25543638bcb078d00be00182d71042004c0028197082200bc026823d027e1f2c15e8471079a11845d7829e805f0b5c4fb828704a6092403b807904da0c4c04c4029996a00bc4908013009e0a5452585ed073a123c637888700520a7a017c2b1005d012e21289c9082a11bc0d4402f8006248441080050026065c01780d3031e2a245288ba70dd2240c07d8761084a0a54014824f0bda292c24783bb110e133c1cd849f02ba10ca017c9270026248401780050272012c3d9405b849e068c03d404b8c5a20844678aad008318b445d87f905462f040ed8cf70c9a1eec3b08069112d00be16b802f00b5004e6598012806b072c1d080a88027000c00288cf006a004c410806b07f2165c02588750a8216b445d87f9191e151405c87bf0081012e0018005119e0f042a085ad0ff20fe417e806d031e20cc554804b00a603fc02f406d800a323c143825304ae0e9410b4013806a001403580130562000c06f892107f2065c23088211432096454a86e907ba25640c3806c80e7031c0d0406b8562346c01a406987862cea02fc2f704ed016e0028835052a011a02bc06703c6029a01ac2b10069010600185ad033a) (q (ReplayFast.packedGroup 6 0xc01c800704a60034052806f01520b941338903119e1ecc212803703ba0b4c53c89f715a20e1c058400d84a6073c64740038012005c00180010072001c490804f0caa02040068029011201bc0ca80050dd2240c35f84250202052c20280b3013a0064096822f14c900360048921009e323c24784dd0391000e00b8001000e24845488ca28003005c004800711761fe44938001000602b405782e50f66003413885710062024438286ef0f220754175830105da01e4039807b0bc20234017803d119e0abc025808501f6010404f806703a6022c25e84de801b002404d844704aa123444380e5049a003c3cb4003800e24840008003000e249c006802900d60222006c0170012001c3fc88bb00621d244908021119e00444818075093e0b943d984110026136400680e900d9004e004841109b2130c009860513d2088409e82c88027002420884d9098618140ad89e9049e04fc1644011801202bc490808f07460dac12a890d110d000e00f80248003000400b8007124e004c00a87f9015a004400588cf0f6600bc1e0800300ee240c0198a9f00c60262009c017000e22ec3fc877f0eee1c344aa835a80070024223841104a6109400984d9000612dc067807d04f6092200ac017000e22ec3fc8031177a1c143de8ba305da0bac37580ab0ce90046004800704a6002c3d9809b013e021c05a860f053a00543cb400b85ca005a001c009084a00b400888868003001c49380071242006c062800b1206000400b800900b6001c490801b0052011445d87f9119e00cc176800300621ddc3a4875b05d610745fc80950cf20174029878d0f3a00fc31485b28007073414580470636111c05087b28003005c003890300b6006c0248029008a22ec3fc8359004e00c438286ef05d600040ea82a30dd224fc4ac87b700460072000c009002e001c132802d009622ec3fc81c9110e000c107826705061ffc1808001027612fc0c4817d0cd603ec02982ae8007005c00182e50f6604fc164860f04020e1a013c04b00aa094c0e6828b02120c6c00180a10812090200dc017000e22ec3fc8ba1054a1c1449f80610f6e0c6c5e5864d0ca20734314857b11a1002e20b8007124222ec3fc800b037a009c467801b010601dc1458047008a00a410284471481009e00580e90012005c0038265005a019c21280a7049e0fc410d8ca2801700d400b8009082e017c025800711761fe400581d504a6088415186e500a20fcc49f87b3008209bc013829d02aa030a01ac009084a105c003803b119e006c02a8253039a0a2c00f80930626090c03f8003009a083a00dc017000e020c022807711761fe401886ef0eb60bb41758bf90d321a54353866b00a6006a00fc055039a0a2c00f400b8012105c02f804b084a001c45d87f90392099444383f1097201c4216879700ae016400587ff0062083c37780688033006401a40478032011a04ec0190145021e00c80868003027400040b5869a000204fc09f00010076534801c816700640d640b18032126a057c1af00010016002849c815b05dc00e40ab923e0072018c031003902a61be801c814b2e7400e40a19336007204cc71d0039024e00c83a4811f1104000408999c60072042c4570001000e2e4800281070ec400e407f824e000200dc01b01ed01ee00d85a9000501e600d83aa80ef339c00e4075800634bc00e407380361b0a038cac5000101be54b801c80db00640b2406b95d60072034c7eb0001018e00e887b000501864f0801c80bf2694000405d89da000a02dc3df00390166087800080af0494000405383ea000a028c10d00010136094800080970184000404981a20072022c0e10039010e200801c808304ac000403f8a62000a01ec527000500ee0cb800280670d24001402f8a82000a014c0df0039003e22380790292003a012c019039a018c0ec4021800202243ff839880170154005401f8002000c1298059006611f4107401d80e2006600f80050002001c44d88bb0ff2249c00e80c501da008400e8001000e248400c80ef01ce09b41108479025d007600280071136249c00e88bb0ff2006401282710ae20bac01480af072203d40108957127e037467b81828053000c002800101260064003889b124e007401281ff032e00fc17287b30ae209c42e78479089a0884014802f13260e440db884d00b2255c0a3855502fe098a017c003000a0004308860d012600640ff8197007e11340e981a7005e213459087e7017e2fba017c60d014d00a60008005003211340038391090a06e40a3888704561e5a012c0050002000c003889b124e007445d87f901260064226802907de0e4411380f5032e233c49f8779005e00fc2a082a3004a240a014c001003211e4003823d089a00a400e8797037a0e44017c005000e226c49388bb0ff203d4010893f01ba033410282a2803b0014000801908f2001c490824f0126113400e815f0346123c10481c6803f0064243401d8002006423c844d039204bc0d18b54803300040018005000e226c00c8195003a007c13881ff08321c2c3b0816a8033001c00c8c62803f00140038019124e226c6518253048e125400382d318de12440a2814914f20a2403f401d800a001c00c8927012624840278c6f09220194247801c80330004002801911361fe445d801f018a03b4010c4230549007e00280030002) (ReplayFast.packedGroup 2 0x1c00080030056002c00480050631002600480070002000c04b80890dd22564014802b0072293c329806502a2029c18d822100860a741ee805b02da184a005c0010006001c52780650355000e00b8003000e003413880a50002002c04b87b2801b005c0048001048e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2485735 : (runProg 6 (evenMask 217) (s2485735,get4 s2485735 0) p2485735).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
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
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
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
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h27 h30 h31 h44 h58 h59 h60 h64 h84 h92 h110 h116 h122 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u90 := (R u26 Z1288 26)
  have u91 := (R u27 Z1341 27)
  have u28 := (R u92 Z1394 92)
  have u95 := (R u31 Z1553 31)
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u25 := (R u57 (R u27 (R u26 Z1239 26) 27) 57)
  have good : Claims4 f s2485735 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3937,(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z969 u91 91),(R (R Z2142 u46 46) u58 58),(R u121 Z2936 121)⟩,⟨⟨(R u7 Z305 7),Z4063,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u84 Z1213 84),(R u110 Z2362 110),Z3337⟩,⟨⟨Z500,Z4143,Z500,Z500⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),Z2544,Z3613⟩,⟨Z759,(R u101 Z1890 101),Z2781,Z3801⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3957 u60 60),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1054,(R Z2196 u59 59),(R u92 Z3088 92)⟩,⟨⟨(R u71 Z362 71),Z4080,(R u71 Z362 71),(R u71 Z362 71)⟩,(R (R (R u26 (R Z1309 u25 25) 26) u28 28) u30 30),Z2383,Z3412⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R Z4162 u60 60),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,Z1726,(R Z2592 u122 122),Z3656⟩,⟨Z782,(R u110 (R u101 Z1936 101) 110),Z2802,Z3837⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3976,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1124,Z2256,(R u121 Z3144 121)⟩,⟨⟨(R u65 Z427 65),Z4100,(R u65 Z427 65),(R u65 Z427 65)⟩,(R Z1495 u95 95),Z2424,Z3458⟩,⟨Z637,Z1760,Z2653,Z3712⟩,⟨(R u1 Z817 1),Z2028,Z2843,Z3881⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4013,(R u84 Z187 84),(R u84 Z187 84)⟩,(R u71 Z1171 71),Z2275,(R (R Z3260 u95 95) u128 128)⟩,⟨⟨(R u26 Z460 26),(R Z4127 u60 60),(R u26 Z460 26),(R u26 Z460 26)⟩,(R Z1551 u90 90),(R Z2486 u128 128),Z3563⟩,⟨(R u110 Z698 110),Z1828,Z2757,Z3762⟩,⟨(R Z887 u20 20),(R u57 Z2070 57),(R Z2883 u64 64),Z3919⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3944,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u92 (R u84 Z1007 84) 92),(R u110 Z2150 110),(R u121 Z2940 121)⟩,⟨⟨(R u71 Z330 71),Z4067,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u84 Z1220 84),(R u110 Z2368 110),Z3353⟩,⟨⟨Z515,Z4147,Z515,Z515⟩,Z1659,Z2553,Z3617⟩,⟨Z768,(R u101 Z1899 101),Z2788,Z3823⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3964,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1064,Z2217,(R u57 Z3110 57)⟩,⟨⟨(R u71 Z369 71),Z4087,(R u71 Z369 71),(R u71 Z369 71)⟩,(R (R (R u26 (R Z1313 u25 25) 26) u30 30) u58 58),Z2392,Z3432⟩,⟨⟨(R u92 Z592 92),(R Z4166 u60 60),(R u92 Z592 92),(R u92 Z592 92)⟩,Z1732,Z2613,Z3666⟩,⟨Z794,(R u110 (R u101 Z1940 101) 110),Z2807,Z3861⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4001,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1128,Z2260,(R (R (R Z3179 u46 46) u58 58) u64 64)⟩,⟨⟨(R u26 Z443 26),Z4106,(R u26 Z443 26),(R u26 Z443 26)⟩,(R Z1499 u95 95),Z2435,Z3488⟩,⟨(R Z673 u30 30),Z1773,(R u37 Z2712 37),Z3718⟩,⟨(R Z833 u25 25),Z2034,Z2855,Z3897⟩⟩,⟨⟨⟨Z264,Z4050,Z264,Z264⟩,Z1184,(R u37 Z2291 37),Z3317⟩,⟨⟨Z473,Z4131,Z473,Z473⟩,(R u31 Z1556 31),(R u57 Z2497 57),Z3569⟩,⟨(R u7 Z714 7),(R Z1842 u44 44),Z2764,Z3775⟩,⟨(R u84 Z902 84),Z2086,Z2889,Z3923⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3948,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1023,Z2158,(R u121 Z2944 121)⟩,⟨⟨(R u7 Z336 7),Z4071,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1224,(R u110 Z2372 110),Z3375⟩,⟨⟨Z532,Z4151,Z532,Z532⟩,(R u37 (R u1 Z1678 1) 37),(R Z2562 u58 58),Z3632⟩,⟨Z772,(R u37 Z1908 37),Z2793,Z3827⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3968,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1075 u69 69),Z2221,(R u57 Z3117 57)⟩,⟨⟨(R u1 Z389 1),Z4091,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u92 (R u84 Z1437 84) 92),Z2406,Z3437⟩,⟨Z609,Z1750,(R Z2620 u59 59),Z3691⟩,⟨Z798,(R u37 (R u7 Z1974 7) 37),Z2815,Z3873⟩⟩,⟨⟨⟨Z156,Z4005,Z156,Z156⟩,(R u7 Z1139 7),Z2264,(R (R (R (R Z3184 u30 30) u46 46) u58 58) u64 64)⟩,⟨⟨(R u26 Z450 26),Z4112,(R u26 Z450 26),(R u26 Z450 26)⟩,Z1534,(R (R (R Z2458 u44 44) u46 46) u64 64),Z3501⟩,⟨(R (R Z678 u30 30) u46 46),Z1799,(R u101 Z2729 101),Z3752⟩,⟨(R u65 Z849 65),Z2054,Z2862,Z3907⟩⟩,⟨⟨⟨Z285,Z4054,Z285,Z285⟩,Z1197,(R u110 (R u101 Z2307 101) 110),Z3323⟩,⟨⟨Z484,Z4135,Z484,Z484⟩,(R u31 (R u27 Z1564 27) 31),(R u121 Z2516 121),Z3575⟩,⟨(R u31 (R u7 Z725 7) 31),(R Z1865 u116 116),Z2768,Z3782⟩,⟨(R Z915 u90 90),(R u121 Z2102 121),(R Z2909 u128 128),Z3928⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3953,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1044 u5 5),(R (R Z2191 u44 44) u59 59),(R u121 Z3028 121)⟩,⟨⟨(R u7 Z341 7),Z4075,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1228,(R u110 Z2376 110),Z3386⟩,⟨⟨Z546,Z4157,Z546,Z546⟩,(R u101 (R u65 Z1704 65) 101),(R Z2567 u58 58),Z3645⟩,⟨Z776,(R Z1931 u46 46),Z2797,Z3831⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3972,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1098 u30 30),Z2252,(R u121 Z3137 121)⟩,⟨⟨(R u65 Z415 65),Z4096,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1447,Z2414,Z3445⟩,⟨Z628,Z1754,(R Z2644 u116 116),Z3706⟩,⟨Z804,(R u101 (R u71 Z2000 71) 101),Z2834,Z3877⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4009,(R u84 Z181 84),(R u84 Z181 84)⟩,(R u31 (R u7 Z1146 7) 31),Z2268,(R u31 Z3231 31)⟩,⟨⟨Z455,Z4116,Z455,Z455⟩,Z1541,(R u110 Z2462 110),Z3524⟩,⟨Z684,Z1818,Z2748,Z3758⟩,⟨(R u26 Z873 26),Z2059,Z2875,Z3912⟩⟩,⟨⟨⟨Z290,Z4058,Z290,Z290⟩,(R Z1205 u20 20),(R u110 Z2356 110),Z3328⟩,⟨⟨(R Z492 u90 90),Z4139,(R Z492 u90 90),(R Z492 u90 90)⟩,(R u31 (R u27 Z1572 27) 31),(R u121 Z2529 121),Z3589⟩,⟨(R u71 Z746 71),(R Z1870 u116 116),Z2772,Z3787⟩,⟨(R Z940 u20 20),Z2117,(R u57 Z2924 57),(R Z3933 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3938,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u92 (R u84 Z998 84) 92),(R (R (R Z2143 u44 44) u46 46) u58 58),(R u121 Z2937 121)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4064,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u84 Z1215 84),(R u110 Z2365 110),Z3339⟩,⟨⟨(R u27 Z503 27),(R Z4144 u60 60),(R u27 Z503 27),(R u27 Z503 27)⟩,(R u92 Z1644 92),Z2547,Z3614⟩,⟨Z761,(R u101 Z1891 101),Z2783,Z3805⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3958,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1056,Z2197,(R (R (R Z3099 u116 116) u122 122) u128 128)⟩,⟨⟨(R u71 Z364 71),Z4083,(R u71 Z364 71),(R u71 Z364 71)⟩,(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),Z2385,Z3415⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4163,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,Z1727,(R (R Z2593 u116 116) u122 122),Z3658⟩,⟨Z785,(R u101 Z1937 101),Z2803,Z3839⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3977 u60 60),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1125,Z2257,(R u121 Z3149 121)⟩,⟨⟨Z436,Z4101,Z436,Z436⟩,(R Z1496 u95 95),Z2427,Z3469⟩,⟨Z644,Z1761,Z2659,Z3713⟩,⟨(R u1 Z821 1),Z2029,Z2845,Z3883⟩⟩,⟨⟨⟨Z189,(R Z4014 u60 60),Z189,Z189⟩,(R u71 Z1174 71),Z2276,(R (R Z3261 u95 95) u128 128)⟩,⟨⟨Z462,Z4128,Z462,Z462⟩,(R Z1552 u90 90),Z2488,Z3564⟩,⟨Z699,Z1830,Z2758,Z3763⟩,⟨(R u84 Z891 84),(R u57 Z2074 57),(R Z2884 u64 64),Z3920⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3945,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u92 (R u84 Z1010 84) 92),Z2152,(R u121 Z2941 121)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4068,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u84 Z1221 84),(R u110 Z2369 110),Z3359⟩,⟨⟨Z520,Z4148,Z520,Z520⟩,(R u37 (R u1 Z1666 1) 37),Z2554,Z3618⟩,⟨Z769,(R u101 Z1901 101),Z2790,Z3824⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3965,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1067,Z2218,(R u57 Z3111 57)⟩,⟨⟨(R u71 Z370 71),Z4088,(R u71 Z370 71),(R u71 Z370 71)⟩,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z2395,Z3433⟩,⟨⟨Z594,Z4167,Z594,Z594⟩,Z1734,(R Z2615 u59 59),Z3668⟩,⟨Z795,(R u37 (R u7 Z1962 7) 37),Z2808,Z3866⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4002,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1129,Z2261,(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨Z444,Z4107,Z444,Z444⟩,Z1528,Z2444,Z3489⟩,⟨(R (R Z675 u30 30) u46 46),Z1787,(R u37 Z2714 37),Z3719⟩,⟨(R u65 Z843 65),Z2049,Z2856,Z3898⟩⟩,⟨⟨⟨Z267,Z4051,Z267,Z267⟩,Z1186,(R u37 Z2294 37),Z3319⟩,⟨⟨Z477,Z4132,Z477,Z477⟩,(R u31 (R u27 Z1558 27) 31),(R u57 Z2499 57),Z3570⟩,⟨(R u31 (R u7 Z719 7) 31),(R Z1843 u44 44),Z2765,Z3776⟩,⟨(R u84 Z903 84),(R u121 Z2093 121),(R (R Z2906 u116 116) u128 128),Z3924⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3949,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1024,(R u110 Z2161 110),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u7 Z337 7),Z4072,(R u7 Z337 7),(R u7 Z337 7)⟩,(R u84 Z1225 84),(R u110 Z2373 110),Z3382⟩,⟨⟨(R Z540 u91 91),Z4152,(R Z540 u91 91),(R Z540 u91 91)⟩,(R u101 (R u65 Z1692 65) 101),(R Z2563 u58 58),Z3633⟩,⟨Z773,(R u37 Z1911 37),Z2794,Z3828⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3969,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1076,Z2222,Z3129⟩,⟨⟨(R u1 Z392 1),Z4092,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u92 (R u84 Z1438 84) 92),Z2408,Z3439⟩,⟨(R Z621 u5 5),Z1751,(R Z2641 u116 116),Z3696⟩,⟨Z800,(R u101 (R u71 Z1988 71) 101),Z2830,Z3874⟩⟩,⟨⟨⟨Z159,Z4006,Z159,Z159⟩,(R u7 Z1141 7),Z2265,(R u110 Z3204 110)⟩,⟨⟨(R u26 Z452 26),Z4113,(R u26 Z452 26),(R u26 Z452 26)⟩,Z1535,(R (R Z2459 u46 46) u64 64),Z3505⟩,⟨Z680,Z1813,(R u101 Z2734 101),Z3754⟩,⟨Z859,Z2055,Z2865,Z3908⟩⟩,⟨⟨⟨Z287,Z4055,Z287,Z287⟩,Z1198,(R u110 (R u101 Z2310 101) 110),Z3324⟩,⟨⟨(R Z487 u90 90),Z4136,(R Z487 u90 90),(R Z487 u90 90)⟩,(R u31 (R u27 Z1565 27) 31),(R u121 Z2519 121),Z3577⟩,⟨(R u71 Z736 71),(R Z1867 u116 116),Z2769,Z3783⟩,⟨Z917,(R u121 Z2106 121),(R (R Z2910 u116 116) u128 128),Z3930⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3954,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1046 u5 5),(R (R Z2193 u44 44) u59 59),(R u121 Z3036 121)⟩,⟨⟨(R u7 Z342 7),(R Z4076 u60 60),(R u7 Z342 7),(R u7 Z342 7)⟩,(R u121 Z1279 121),(R u110 Z2377 110),Z3388⟩,⟨⟨Z547,(R Z4159 u60 60),Z547,Z547⟩,Z1712,(R (R Z2588 u116 116) u122 122),Z3651⟩,⟨Z777,(R u101 Z1932 101),Z2798,Z3832⟩⟩,⟨⟨⟨Z87,Z3973,Z87,Z87⟩,(R Z1100 u30 30),Z2253,(R u121 Z3138 121)⟩,⟨⟨(R u65 Z421 65),(R Z4097 u60 60),(R u65 Z421 65),(R u65 Z421 65)⟩,(R (R Z1472 u25 25) u30 30),Z2415,Z3446⟩,⟨Z629,Z1755,(R Z2645 u116 116),Z3707⟩,⟨Z806,Z2011,Z2837,Z3878⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4010,(R u84 Z183 84),(R u84 Z183 84)⟩,(R u31 (R u7 Z1149 7) 31),Z2269,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u26 Z456 26),Z4118,(R u26 Z456 26),(R u26 Z456 26)⟩,Z1542,(R u110 Z2463 110),Z3531⟩,⟨(R u110 Z687 110),Z1819,Z2753,Z3759⟩,⟨(R u26 Z881 26),Z2061,Z2878,Z3913⟩⟩,⟨⟨⟨Z291,Z4059,Z291,Z291⟩,(R u84 Z1209 84),(R u110 Z2358 110),Z3331⟩,⟨⟨Z493,Z4140,Z493,Z493⟩,(R u31 Z1577 31),(R u121 Z2532 121),Z3595⟩,⟨(R u71 Z749 71),(R u37 Z1875 37),Z2773,Z3789⟩,⟨(R u84 Z944 84),(R (R (R Z2138 u44 44) u46 46) u58 58),(R u57 Z2926 57),(R Z3934 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3939,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u92 (R u84 Z1001 84) 92),Z2145,(R u121 Z2938 121)⟩,⟨⟨(R u71 Z320 71),Z4065,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1217,(R u110 Z2366 110),Z3351⟩,⟨⟨(R u27 Z509 27),Z4145,(R u27 Z509 27),(R u27 Z509 27)⟩,(R u92 Z1649 92),Z2548,Z3615⟩,⟨Z764,(R u101 Z1892 101),Z2784,Z3816⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3959,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1058,Z2198,Z3105⟩,⟨⟨(R u71 Z367 71),Z4085,(R u71 Z367 71),(R u71 Z367 71)⟩,(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),Z2388,Z3425⟩,⟨⟨(R u92 Z578 92),Z4164,(R u92 Z578 92),(R u92 Z578 92)⟩,Z1728,Z2594,Z3663⟩,⟨Z787,(R u101 Z1938 101),Z2804,Z3840⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3978,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1126,Z2258,(R u121 Z3150 121)⟩,⟨⟨Z440,Z4102,Z440,Z440⟩,(R Z1497 u95 95),Z2430,Z3471⟩,⟨(R Z647 u69 69),Z1763,Z2700,Z3715⟩,⟨(R u1 Z823 1),Z2031,Z2847,Z3895⟩⟩,⟨⟨⟨Z247,Z4015,Z247,Z247⟩,(R Z1177 u95 95),(R u37 Z2287 37),(R (R Z3262 u95 95) u128 128)⟩,⟨⟨Z467,Z4129,Z467,Z467⟩,(R u31 (R u27 Z1554 27) 31),(R u57 Z2490 57),Z3566⟩,⟨Z705,Z1831,Z2760,Z3764⟩,⟨(R u84 Z894 84),(R u57 Z2076 57),(R Z2885 u64 64),Z3921⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3946,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u92 (R u84 Z1013 84) 92),(R u110 Z2154 110),(R u121 Z2942 121)⟩,⟨⟨Z334,Z4069,Z334,Z334⟩,Z1222,(R u110 Z2370 110),Z3372⟩,⟨⟨Z523,Z4149,Z523,Z523⟩,(R u37 (R u1 Z1672 1) 37),Z2557,Z3619⟩,⟨Z770,(R u101 (R Z1904 u69 69) 101),Z2791,Z3825⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3966,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1070 u69 69),Z2219,(R u57 Z3112 57)⟩,⟨⟨Z386,Z4089,Z386,Z386⟩,(R u31 (R u27 Z1358 27) 31),Z2401,Z3434⟩,⟨Z599,Z1735,(R Z2616 u59 59),Z3670⟩,⟨Z796,(R u37 (R u7 Z1971 7) 37),Z2811,Z3868⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4003,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1135 7),Z2262,(R (R (R (R Z3181 u30 30) u46 46) u58 58) u64 64)⟩,⟨⟨(R u26 Z446 26),Z4110,(R u26 Z446 26),(R u26 Z446 26)⟩,Z1529,(R (R (R Z2456 u44 44) u46 46) u64 64),Z3491⟩,⟨(R (R Z676 u30 30) u46 46),Z1788,(R u37 Z2716 37),Z3722⟩,⟨(R u65 Z845 65),Z2051,Z2858,Z3901⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4052,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1191,(R u37 Z2296 37),Z3321⟩,⟨⟨Z479,Z4133,Z479,Z479⟩,(R u31 (R u27 Z1559 27) 31),(R u57 Z2503 57),Z3572⟩,⟨(R u31 (R u7 Z722 7) 31),(R Z1844 u44 44),Z2766,Z3778⟩,⟨(R u84 Z906 84),(R u121 Z2096 121),(R (R Z2907 u116 116) u128 128),Z3925⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3951,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1028,(R Z2167 u122 122),(R u121 Z3026 121)⟩,⟨⟨(R u7 Z339 7),Z4073,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u84 Z1226 84),(R u110 Z2374 110),Z3384⟩,⟨⟨(R Z544 u91 91),(R Z4155 u60 60),(R Z544 u91 91),(R Z544 u91 91)⟩,(R u101 (R u65 Z1698 65) 101),(R Z2565 u58 58),Z3635⟩,⟨Z774,(R u37 Z1912 37),Z2795,Z3829⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3970,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1089,Z2250,(R u121 Z3132 121)⟩,⟨⟨(R u1 Z396 1),Z4094,(R u1 Z396 1),(R u1 Z396 1)⟩,(R u92 (R u84 Z1440 84) 92),Z2409,Z3441⟩,⟨(R Z623 u5 5),Z1752,(R Z2642 u116 116),Z3701⟩,⟨Z802,(R u101 (R u71 Z1997 71) 101),Z2832,Z3875⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4007,(R Z164 u20 20),(R Z164 u20 20)⟩,(R u31 (R u7 Z1143 7) 31),Z2266,(R (R Z3206 u122 122) u128 128)⟩,⟨⟨Z453,Z4114,Z453,Z453⟩,Z1536,(R (R Z2460 u44 44) u64 64),Z3519⟩,⟨Z681,Z1814,(R u101 Z2736 101),Z3756⟩,⟨Z864,Z2056,Z2866,Z3909⟩⟩,⟨⟨⟨Z288,Z4056,Z288,Z288⟩,Z1202,(R u110 (R u101 Z2311 101) 110),Z3325⟩,⟨⟨(R Z489 u90 90),(R Z4137 u60 60),(R Z489 u90 90),(R Z489 u90 90)⟩,(R u31 (R u27 Z1566 27) 31),(R u121 Z2523 121),Z3578⟩,⟨(R u71 Z740 71),(R Z1868 u116 116),Z2770,Z3784⟩,⟨(R u27 Z932 27),(R u121 Z2109 121),(R (R Z2911 u116 116) u128 128),Z3931⟩⟩⟩,⟨⟨⟨⟨Z35,Z3955,Z35,Z35⟩,(R Z1049 u5 5),(R (R Z2194 u44 44) u59 59),(R u121 Z3037 121)⟩,⟨⟨(R u7 Z343 7),Z4077,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u121 Z1280 121),(R u110 Z2379 110),Z3390⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4160,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,Z1723,(R (R Z2589 u116 116) u122 122),Z3653⟩,⟨Z778,(R u110 (R u101 Z1933 101) 110),Z2799,Z3833⟩⟩,⟨⟨⟨Z88,Z3974,Z88,Z88⟩,(R Z1102 u30 30),Z2254,(R u121 Z3142 121)⟩,⟨⟨(R u65 Z422 65),(R Z4098 u60 60),(R u65 Z422 65),(R u65 Z422 65)⟩,Z1490,Z2418,Z3449⟩,⟨Z631,Z1757,Z2648,Z3708⟩,⟨Z811,Z2022,Z2839,Z3879⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4011,(R u84 Z184 84),(R u84 Z184 84)⟩,(R u71 Z1165 71),Z2271,(R Z3258 u128 128)⟩,⟨⟨(R u26 Z457 26),Z4125,(R u26 Z457 26),(R u26 Z457 26)⟩,Z1546,Z2466,Z3534⟩,⟨(R u110 Z694 110),Z1822,Z2754,Z3760⟩,⟨(R u26 Z882 26),Z2064,(R Z2880 u64 64),Z3914⟩⟩,⟨⟨⟨Z293,Z4061,Z293,Z293⟩,Z1210,(R u110 Z2359 110),Z3333⟩,⟨⟨(R u27 Z496 27),Z4141,(R u27 Z496 27),(R u27 Z496 27)⟩,Z1606,Z2537,Z3610⟩,⟨(R Z754 u95 95),(R u37 Z1876 37),Z2776,Z3791⟩,⟨(R u84 Z947 84),(R (R (R Z2140 u44 44) u46 46) u58 58),(R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59),Z3935⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3941,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u92 (R u84 Z1004 84) 92),(R u110 Z2148 110),(R u121 Z2939 121)⟩,⟨⟨(R u71 Z321 71),Z4066,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u84 Z1219 84),(R u110 Z2367 110),Z3352⟩,⟨⟨(R u27 Z512 27),Z4146,(R u27 Z512 27),(R u27 Z512 27)⟩,(R (R Z1656 u95 95) u128 128),Z2551,Z3616⟩,⟨Z765,(R u101 Z1898 101),Z2786,Z3820⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3961,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1060,Z2201,(R u57 Z3106 57)⟩,⟨⟨(R u71 Z368 71),Z4086,(R u71 Z368 71),(R u71 Z368 71)⟩,(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),Z2389,Z3427⟩,⟨⟨(R u92 Z588 92),(R Z4165 u60 60),(R u92 Z588 92),(R u92 Z588 92)⟩,Z1729,Z2601,Z3665⟩,⟨Z791,(R u110 (R u101 Z1939 101) 110),Z2806,Z3854⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3979,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1127,Z2259,Z3158⟩,⟨⟨Z441,Z4105,Z441,Z441⟩,Z1498,Z2432,Z3477⟩,⟨Z652,Z1765,(R u37 Z2710 37),Z3716⟩,⟨(R u1 Z830 1),Z2033,Z2850,Z3896⟩⟩,⟨⟨⟨Z261,Z4016,Z261,Z261⟩,Z1182,(R u37 Z2290 37),(R Z3263 u95 95)⟩,⟨⟨Z470,Z4130,Z470,Z470⟩,(R u31 Z1555 31),(R u57 Z2493 57),Z3568⟩,⟨(R u31 (R u7 Z713 7) 31),(R Z1839 u44 44),Z2762,Z3774⟩,⟨Z897,(R u57 Z2080 57),Z2888,Z3922⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3947,(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R u84 Z1019 84) u116 116),(R u110 Z2156 110),(R u121 Z2943 121)⟩,⟨⟨(R u7 Z335 7),Z4070,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1223,(R u110 Z2371 110),Z3373⟩,⟨⟨Z526,(R Z4150 u60 60),Z526,Z526⟩,(R u37 (R u1 Z1677 1) 37),Z2560,Z3620⟩,⟨Z771,(R u37 Z1906 37),Z2792,Z3826⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3967,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1072 u69 69),Z2220,(R u57 Z3116 57)⟩,⟨⟨Z387,Z4090,Z387,Z387⟩,(R (R (R u27 (R Z1365 u25 25) 27) u28 28) u59 59),Z2404,Z3436⟩,⟨Z605,Z1737,(R Z2618 u59 59),Z3675⟩,⟨Z797,(R u37 (R u7 Z1973 7) 37),Z2813,Z3870⟩⟩,⟨⟨⟨Z141,Z4004,Z141,Z141⟩,(R u31 (R u7 Z1137 7) 31),Z2263,(R (R (R Z3183 u30 30) u46 46) u58 58)⟩,⟨⟨Z447,(R Z4111 u60 60),Z447,Z447⟩,Z1530,(R (R Z2457 u44 44) u46 46),Z3500⟩,⟨(R (R Z677 u30 30) u46 46),Z1791,Z2722,Z3724⟩,⟨(R u65 Z847 65),Z2053,Z2859,Z3902⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4053,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1196,(R u110 (R u101 Z2304 101) 110),Z3322⟩,⟨⟨Z481,Z4134,Z481,Z481⟩,(R u31 (R u27 Z1560 27) 31),Z2511,Z3574⟩,⟨(R u7 Z723 7),Z1855,Z2767,Z3780⟩,⟨Z909,(R u121 Z2100 121),(R Z2908 u116 116),Z3926⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3952,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1030,Z2170,(R u121 Z3027 121)⟩,⟨⟨(R u7 Z340 7),Z4074,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u84 Z1227 84),(R u110 Z2375 110),Z3385⟩,⟨⟨(R Z545 u91 91),Z4156,(R Z545 u91 91),(R Z545 u91 91)⟩,(R u101 (R u65 Z1703 65) 101),(R Z2566 u58 58),Z3644⟩,⟨Z775,(R u37 Z1915 37),Z2796,Z3830⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3971,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1097 u30 30),Z2251,(R u121 Z3136 121)⟩,⟨⟨(R Z410 u25 25),Z4095,(R Z410 u25 25),(R Z410 u25 25)⟩,(R u92 (R (R Z1443 u90 90) u91 91) 92),Z2411,Z3443⟩,⟨(R Z625 u5 5),Z1753,(R Z2643 u116 116),Z3703⟩,⟨Z803,(R u101 (R u71 Z1999 71) 101),Z2833,Z3876⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4008,(R u84 Z179 84),(R u84 Z179 84)⟩,(R u7 Z1145 7),Z2267,Z3211⟩,⟨⟨(R u26 Z454 26),Z4115,(R u26 Z454 26),(R u26 Z454 26)⟩,Z1540,(R (R (R Z2461 u44 44) u46 46) u64 64),Z3521⟩,⟨(R u110 Z682 110),Z1817,(R u101 Z2742 101),Z3757⟩,⟨(R u26 Z869 26),Z2057,Z2869,Z3910⟩⟩,⟨⟨⟨Z289,Z4057,Z289,Z289⟩,(R Z1203 u20 20),(R u101 Z2317 101),Z3327⟩,⟨⟨(R Z490 u90 90),Z4138,(R Z490 u90 90),(R Z490 u90 90)⟩,(R u31 (R u27 Z1571 27) 31),(R u121 Z2525 121),Z3579⟩,⟨(R u71 Z742 71),(R Z1869 u116 116),Z2771,Z3786⟩,⟨(R u27 Z935 27),Z2112,(R u57 Z2923 57),Z3932⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3956,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1051,(R (R Z2195 u44 44) u59 59),(R u121 Z3039 121)⟩,⟨⟨(R u7 Z344 7),Z4078,(R u7 Z344 7),(R u7 Z344 7)⟩,(R (R Z1282 u90 90) u91 91),Z2382,Z3401⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4161,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,Z1724,(R (R Z2591 u116 116) u122 122),Z3654⟩,⟨Z780,(R u101 Z1934 101),Z2800,Z3835⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3975,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1123,Z2255,(R u121 Z3143 121)⟩,⟨⟨(R u65 Z424 65),Z4099,(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1494 u95 95),Z2420,Z3456⟩,⟨Z635,Z1758,Z2650,Z3710⟩,⟨(R u1 Z814 1),Z2025,Z2841,Z3880⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4012,(R u84 Z186 84),(R u84 Z186 84)⟩,(R u71 Z1167 71),Z2272,(R (R Z3259 u95 95) u128 128)⟩,⟨⟨(R u26 Z459 26),(R Z4126 u60 60),(R u26 Z459 26),(R u26 Z459 26)⟩,(R Z1547 u90 90),(R u110 Z2472 110),Z3545⟩,⟨(R u110 Z697 110),Z1825,Z2755,Z3761⟩,⟨(R u26 Z884 26),(R u57 Z2067 57),(R Z2881 u64 64),Z3916⟩⟩,⟨⟨⟨(R Z295 u69 69),(R Z4062 u60 60),(R Z295 u69 69),(R Z295 u69 69)⟩,Z1212,(R u110 Z2361 110),Z3335⟩,⟨⟨(R u27 Z499 27),Z4142,(R u27 Z499 27),(R u27 Z499 27)⟩,(R u31 Z1614 31),Z2541,Z3612⟩,⟨Z758,(R u37 (R Z1888 u5 5) 37),Z2780,Z3792⟩,⟨(R u84 Z950 84),(R (R Z2141 u44 44) u58 58),(R u121 Z2935 121),Z3936⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2485735 ok2485735)
