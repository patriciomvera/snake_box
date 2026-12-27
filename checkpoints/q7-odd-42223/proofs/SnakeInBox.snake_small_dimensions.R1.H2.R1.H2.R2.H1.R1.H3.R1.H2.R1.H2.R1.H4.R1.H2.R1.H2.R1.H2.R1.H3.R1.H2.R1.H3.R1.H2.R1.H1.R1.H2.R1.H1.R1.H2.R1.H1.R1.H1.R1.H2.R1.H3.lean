import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2479550 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 125357211287616) (lf 155653) (lf 155653)) (lf 26940786663461) (lf 778319) (lf 1859795)) (node (lf 253969) (lf 12953460905) (lf 16846135515) (lf 3252619)) (node (lf 118208171548823) (lf 106115288703129) (lf 15772459235) (lf 3342673)) (node (lf 2617548835) (lf 98530627489893313900199942) (lf 7315742819) (lf 126454038577176))) (node (node (node (lf 4630585349) (lf 15302418532) (lf 4630585349) (lf 4630585349)) (lf 8560081976655523119240) (lf 123709085524113) (lf 17114783959)) (node (lf 1695903) (lf 11289650596080848748562) (lf 123160135155868) (lf 3178773)) (node (lf 14563877015) (lf 35738356211759) (lf 130307497435301) (lf 3252619)) (node (lf 55528894275619) (lf 468418346611146760) (lf 1957999) (lf 17046929534))) (node (node (node (lf 1122439) (lf 14362992726) (lf 1122439) (lf 1122439)) (lf 15906152589) (lf 51132995510293) (lf 2056411)) (node (lf 1543675923) (lf 29140413874196) (lf 123710025195735) (lf 3178801)) (node (lf 121506572230797) (lf 17248559289) (lf 131407143526599) (lf 1105987)) (node (lf 15369314469) (lf 876635) (lf 17248936173) (lf 105565196386356))) (node (node (node (lf 110511187370117) (lf 126458199326806) (lf 110511187370117) (lf 110511187370117)) (lf 16040468655) (lf 9076798002144061571222) (lf 572022031244836926)) (node (lf 10182836929063844724740) (lf 101717107859607) (lf 123710025212113) (lf 3195205)) (node (lf 12953313437) (lf 55530236715013) (lf 7047258153) (lf 17046683655)) (node (lf 56628540203047) (lf 6241755205) (lf 974931) (lf 12214460470)))) (node (node (node (node (lf 1204357) (lf 13423370312) (lf 1204357) (lf 1204357)) (lf 57727649128457) (lf 1827023) (lf 2023543)) (node (lf 385031) (lf 1581233) (lf 1810525) (lf 3326211)) (node (lf 118209782145171) (lf 864792845495992472) (lf 1876069) (lf 3211615)) (node (lf 3422904355) (lf 7896134315035445444742) (lf 9224444023324234498218) (lf 12215091254))) (node (node (node (lf 9463472261) (lf 17047249022) (lf 9463472261) (lf 9463472261)) (lf 1400875) (lf 1728595) (lf 16577650871)) (node (lf 3288473609) (lf 12148170899) (lf 53332690034775) (lf 3211543)) (node (lf 119309428007049) (lf 69823350956063) (lf 1044961022799544484) (lf 10201653272)) (node (lf 55528894275589) (lf 114912455614601) (lf 13503516619794991923246) (lf 11274838056))) (node (node (node (lf 1122313) (lf 15302516836) (lf 1122313) (lf 1122313)) (lf 129753781928076) (lf 50583239688212) (lf 8188166236)) (node (lf 5570224147) (lf 101167217918116) (lf 140202833862815) (lf 3195187)) (node (lf 6375596059) (lf 581699) (lf 8781695141208057757862) (lf 1695751)) (node (lf 12148056197) (lf 1794253) (lf 16040927409) (lf 12080242740))) (node (node (node (lf 110512261177481) (lf 139653010145376) (lf 110512261177481) (lf 110512261177481)) (lf 1071953480082866342) (lf 123709622509769) (lf 1153061709118554334)) (node (lf 47830433718291) (lf 1107986675685277862) (lf 15101305049) (lf 3227975)) (node (lf 15101075615) (lf 97926681079912863791333380) (lf 128108608659657) (lf 98966247473176)) (node (lf 100616656707747) (lf 14832771277) (lf 1007667) (lf 123157516910646)))) (node (node (node (node (lf 1335431) (lf 1695939) (lf 1335431) (lf 1335431)) (lf 468400752277372936) (lf 53331750395921) (lf 974903)) (node (lf 9961593105864873607174) (lf 11879653521) (lf 53332555767885) (lf 3227913)) (node (lf 1253401) (lf 16845725851) (lf 59930430971941) (lf 3178861)) (node (lf 12013838499) (lf 44535120453701) (lf 1639370194860933196) (lf 13423050824))) (node (node (node (lf 13221601413) (lf 117661166649416) (lf 13221601413) (lf 13221601413)) (lf 1400995) (lf 6107619411) (lf 1007723)) (node (lf 1187981) (lf 1466531) (lf 53332690001951) (lf 3178789)) (node (lf 10537361555) (lf 11732696719620923834398) (lf 61029942616135) (lf 11275395112)) (node (lf 11342749859) (lf 8560226109437932765320) (lf 16040943791) (lf 13892911144))) (node (node (node (lf 40133852274697) (lf 17047347326) (lf 40133852274697) (lf 40133852274697)) (lf 3288719399) (lf 531476438915366982) (lf 2089087)) (node (lf 945853788618670227) (lf 34638307680279) (lf 8265145767599913156766) (lf 3277117)) (node (lf 423372451913875478) (lf 1630403) (lf 1908841) (lf 1106004)) (node (lf 8412526037914533249156) (lf 1794243) (lf 1153052362330144976) (lf 123157382692916))) (node (node (lf 9731940485) (lf 1369121227842846736) (lf 123159866687688) (lf 17249067201)) (node (lf 47832446984211) (lf 1107986125593821334) (lf 9445746397716005191888) (lf 3195211)) (node (lf 12953297041) (lf 125907571875973) (lf 128108608430249) (lf 13087473688)) (node (lf 127005875314855) (lf 15906480325) (lf 549504032302579762) (lf 12885450816)))) (node (node (node (node (lf 873787397950718084) (lf 14362894422) (lf 873787397950718084) (lf 873787397950718084)) (lf 101716705222823) (lf 14027432137) (lf 7986798679)) (node (lf 1695889) (lf 3557187619) (lf 12839366271999406669900) (lf 3244303)) (node (lf 1677901832) (lf 16778608794) (lf 486445941139456036) (lf 3244399)) (node (lf 8338730055520019054755) (lf 57729796874249) (lf 15906676941) (lf 14362574934))) (node (node (node (lf 73735) (lf 139651399532616) (lf 73735) (lf 73735)) (lf 11879669901) (lf 14430134419) (lf 17114816747)) (node (lf 1450129) (lf 29140480991253) (lf 69825364418591) (lf 3227943)) (node (lf 14698111123) (lf 35738289143856) (lf 4353927054535982596134) (lf 12214919222)) (node (lf 15369281699) (lf 647245) (lf 140203773485287) (lf 125355600674856))) (node (node (node (lf 79791760533807327459983364) (lf 15435874388) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 4228243495) (lf 122610110881991) (lf 572024230805094494)) (node (lf 29138736029701) (lf 531458844581576742) (lf 53332622934096) (lf 3277119)) (node (lf 10671579287) (lf 46734412161093) (lf 7047274569) (lf 15033491552)) (node (lf 56627600613411) (lf 1679437) (lf 1153052362061512880) (lf 105565330604086))) (node (node (lf 112710479093893) (lf 1450159) (lf 6376104027) (lf 3162371)) (node (lf 84023517546408279781031942) (lf 106115288719529) (lf 6778806307) (lf 3342667)) (node (lf 15100747921) (lf 1026930679425286276) (lf 15638012073) (lf 10201235480)) (node (lf 6715398561535624495238) (lf 8707854109071898083468) (lf 2023603) (lf 13893107776))))) (node (node (node (node (node (lf 286725) (lf 126456722931776) (lf 286725) (lf 286725)) (lf 22542605918217) (lf 909391) (lf 1859763)) (node (lf 385041) (lf 11879653521) (lf 14832853147) (lf 3260675)) (node (lf 118209782161559) (lf 101716973658265) (lf 15369789603) (lf 3227987)) (node (lf 3422855203) (lf 98531217785703672605851654) (lf 7315742763) (lf 139648178307096))) (node (node (node (lf 2483200005) (lf 15435874371) (lf 2483200005) (lf 2483200005)) (lf 8560118005452542083208) (lf 14027399313) (lf 17114783927)) (node (lf 1695919) (lf 12282405043) (lf 121510666272924) (lf 3195157)) (node (lf 119307280507017) (lf 35738356211743) (lf 1062977070778040516) (lf 3187075)) (node (lf 29139809902597) (lf 114912455614661) (lf 69826438324327) (lf 98967321215016))) (node (node (node (lf 1237127) (lf 15033172047) (lf 1237127) (lf 1237127)) (lf 96768433094796) (lf 50583239802948) (lf 8255283293)) (node (lf 3422724115) (lf 32988905898004) (lf 140202833862875) (lf 3211569)) (node (lf 14832345229) (lf 140750441873584) (lf 135805726941383) (lf 1597575)) (node (lf 99517145063557) (lf 12175328519692063703106) (lf 16040960209) (lf 12080144436))) (node (node (node (lf 110512261111941) (lf 139652339056726) (lf 110512261111941) (lf 110512261111941)) (lf 11745452199) (lf 9076770979996205891734) (lf 9445881521099734106334)) (node (lf 10182981044251920580612) (lf 100617327796375) (lf 15101321437) (lf 3227973)) (node (lf 15100797085) (lf 55531042086981) (lf 57731139051561) (lf 17046757502)) (node (lf 88858040197222780681601030) (lf 7315497029) (lf 974899) (lf 13893025846)))) (node (node (node (node (lf 1335429) (lf 647235) (lf 1335429) (lf 1335429)) (lf 216195324652584968) (lf 1958095) (lf 1040503)) (node (lf 385055) (lf 1450129) (lf 53332555817045) (lf 3350935)) (node (lf 118209782210711) (lf 833265998702641304) (lf 59930162520133) (lf 3244383)) (node (lf 3615787041520735256611) (lf 8486430125394151096454) (lf 1941613) (lf 12886179904))) (node (node (node (lf 11074084997) (lf 13422420040) (lf 11074084997) (lf 11074084997)) (lf 163834346455083) (lf 5839167571) (lf 1144050110474928310)) (node (lf 5435957257) (lf 1499315) (lf 69825498701915) (lf 3227927)) (node (lf 972878684850667656) (lf 69823216672815) (lf 1062975421309026468) (lf 1277959)) (node (lf 10773132748219717271556) (lf 128107668906183) (lf 13503584176538449985582) (lf 13087604776))) (node (node (node (lf 22541666164741) (lf 15435874383) (lf 22541666164741) (lf 22541666164741)) (lf 129754184581260) (lf 1761367) (lf 8188166204)) (node (lf 3025491222364862709779) (lf 12148162724) (lf 140202699612375) (lf 3227955)) (node (lf 4228112407) (lf 680003) (lf 9076843046387410583718) (lf 1105999)) (node (lf 15369412773) (lf 1925325) (lf 17248936113) (lf 13893009460))) (node (node (node (lf 110512261243017) (lf 126459138850916) (lf 110512261243017) (lf 110512261243017)) (lf 1450033) (lf 123709622509721) (lf 1153061708850118878)) (node (lf 30238650343447) (lf 1107986675685277846) (lf 141302345474257) (lf 3260743)) (node (lf 10537345169) (lf 97926681115943859833552900) (lf 128108608659625) (lf 100065759117336)) (node (lf 127004935774371) (lf 15906513101) (lf 811091) (lf 125356540198966)))) (node (node (node (node (lf 1335443) (lf 688195) (lf 1335443) (lf 1335443)) (lf 468400752277356552) (lf 53331750363153) (lf 8523800679)) (node (lf 1187975) (lf 12953460881) (lf 6510321749) (lf 3326217)) (node (lf 13745439023113) (lf 11946770586) (lf 57731139018789) (lf 3244397)) (node (lf 11476983971) (lf 40136939708425) (lf 15906726117) (lf 1278031))) (node (node (node (lf 13221798021) (lf 123158724870216) (lf 13221798021) (lf 13221798021)) (lf 1925291) (lf 5839151123) (lf 1007707)) (node (lf 14026940557) (lf 1466515) (lf 69825498701855) (lf 3227941)) (node (lf 14698127515) (lf 11732696719070564040734) (lf 61029808365639) (lf 12080021511)) (node (lf 99517145063587) (lf 8560262138234951729288) (lf 17114718439) (lf 11274977320))) (node (node (node (lf 40134926016521) (lf 14362001492) (lf 40134926016521) (lf 40134926016521)) (lf 4228259887) (lf 531476438915366934) (lf 69827243663423)) (node (lf 29138736029715) (lf 30239992635415) (lf 9371954918371161129118) (lf 3326269)) (node (lf 1302683) (lf 1728707) (lf 7047274597) (lf 14362001415)) (node (lf 1368103) (lf 1925315) (lf 1153052362330144944) (lf 125356405981236))) (node (node (lf 10537279629) (lf 1369129474381430800) (lf 123159866687640) (lf 141304358772929)) (node (lf 47832447049751) (lf 106115288719541) (lf 1859683) (lf 3244363)) (node (lf 15100780689) (lf 125907840311429) (lf 15638241481) (lf 109961363914776)) (node (lf 100617059360931) (lf 13758931085) (lf 2056439) (lf 13087801408)))) (node (node (node (node (lf 1089541) (lf 15033172035) (lf 1089541) (lf 1089541)) (lf 128105521160359) (lf 15101206733) (lf 7986798647)) (node (lf 1302663) (lf 3557187603) (lf 123709890977949) (lf 3260687)) (node (lf 1677885448) (lf 137450900242586) (lf 468429893160960036) (lf 3285391)) (node (lf 1351717) (lf 468418346611163204) (lf 1941733) (lf 15033663584))) (node (node (node (lf 188423) (lf 688207) (lf 188423) (lf 188423)) (lf 15906250923) (lf 14698569875) (lf 17114816731)) (node (lf 1712273) (lf 33538661720085) (lf 105784551419033653416149022) (lf 3260711)) (node (lf 981871590655615122) (lf 4362584124) (lf 4353900032388126785574) (lf 12885426183)) (node (lf 125906229436579) (lf 745549) (lf 131407411994799) (lf 126455112319016))) (node (node (node (lf 79791760605864921497911300) (lf 17046683732) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 7449468967) (lf 122609976533143) (lf 572024230805094462)) (node (lf 46730922074117) (lf 531458844581576726) (lf 6510329948) (lf 3326271)) (node (lf 14966579355) (lf 55530505183301) (lf 7047274537) (lf 15301640199)) (node (lf 30239724216359) (lf 5436448837) (lf 1153051262549885104) (lf 12214362166))) (node (node (lf 13758472325) (lf 106114751783081) (lf 6241869907) (lf 3187075)) (node (lf 100615582834835) (lf 106115288719513) (lf 7181492323) (lf 3178833)) (node (lf 15101075609) (lf 1026932878448541828) (lf 1049465172316979368) (lf 117657945423896)) (node (lf 8486285992611741450374) (lf 1695823) (lf 2056419) (lf 12885590080))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 139650862661696) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 26940786663433) (lf 1712335) (lf 1728691)) (node (lf 647185) (lf 1450153) (lf 14967070875) (lf 3285391)) (node (lf 100615985488019) (lf 106115288604825) (lf 15772475619) (lf 3277139)) (node (lf 3422871587) (lf 98531217821735768159698950) (lf 7449960547) (lf 11275567144))) (node (node (node (lf 4630683653) (lf 15436636262) (lf 4630683653) (lf 4630683653)) (lf 8560118009301034123400) (lf 15101206673) (lf 16577781975)) (node (lf 927837191354318982) (lf 1482931) (lf 123160135041180) (lf 3227925)) (node (lf 12416393353) (lf 69823350956087) (lf 1062977070778040484) (lf 3219847)) (node (lf 55528894308389) (lf 119311039013063) (lf 69826438324271) (lf 100066832859176))) (node (node (node (lf 1368199) (lf 15034081376) (lf 1368199) (lf 1368199)) (lf 129754184630436) (lf 50583239802900) (lf 8255283261)) (node (lf 5570207763) (lf 101167217918116) (lf 140202833862871) (lf 3309873)) (node (lf 120956816408716) (lf 1597507) (lf 9076870068535266394310) (lf 13422878792)) (node (lf 125906229469349) (lf 1695949) (lf 16040960177) (lf 13087703092))) (node (node (node (lf 92919001391241) (lf 125359358771296) (lf 92919001391241) (lf 92919001391241)) (lf 16040452267) (lf 9076798002144061472918) (lf 1153061709118619886)) (node (lf 1237015) (lf 135801968320663) (lf 141302345490641) (lf 3342661)) (node (lf 12953313433) (lf 55531042021381) (lf 7047028777) (lf 10470227992)) (node (lf 88859811084653856798556166) (lf 7315628109) (lf 1007715) (lf 12214501430)))) (node (node (node (node (lf 1597573) (lf 1695811) (lf 1597573) (lf 1597573)) (lf 468400752277372964) (lf 1712209) (lf 974951)) (node (lf 647199) (lf 106114751733905) (lf 6510321755) (lf 3178761)) (node (lf 6715326495144419672198) (lf 864792845495894168) (lf 59930162520101) (lf 3277151)) (node (lf 11208532131) (lf 8486466157489704943750) (lf 7315742821) (lf 1278019))) (node (node (node (lf 13221568645) (lf 13893173320) (lf 13221568645) (lf 13221568645)) (lf 1433771) (lf 6107603027) (lf 2056315)) (node (lf 5436219409) (lf 12282388643) (lf 53332690034719) (lf 3277079)) (node (lf 1269787) (lf 69823216672799) (lf 1062977070777794724) (lf 1278087)) (node (lf 10773348921001831055364) (lf 8560262142083443769540) (lf 16040943847) (lf 109962437656616))) (node (node (node (lf 40134925950981) (lf 15436734566) (lf 40134925950981) (lf 40134925950981)) (lf 1433647) (lf 47834326425623) (lf 8188035132)) (node (lf 10403111059) (lf 12349513892) (lf 140202699612319) (lf 3195197)) (node (lf 6375596055) (lf 811075) (lf 9076870068535266164902) (lf 1695879)) (node (lf 15369281669) (lf 1794255) (lf 17248919785) (lf 12080283700))) (node (node (node (lf 6198790635083801870468) (lf 139653278580836) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 35737416622121) (lf 119311441666201) (lf 1148555360443678942)) (node (lf 47830836387863) (lf 9076626847213796245654) (lf 17248821469) (lf 3342663)) (node (lf 12953297049) (lf 125907840344261) (lf 15638257865) (lf 105563317338136)) (node (lf 100617059377319) (lf 14027432077) (lf 811059) (lf 126456051843126)))) (node (node (node (node (lf 1597587) (lf 1597524) (lf 1597587) (lf 1597587)) (lf 92919941079177) (lf 12396576851988690042896) (lf 8523800663)) (node (lf 1302673) (lf 1466419) (lf 6510321741) (lf 3162383)) (node (lf 1677901844) (lf 16778674346) (lf 59930162274341) (lf 3260781)) (node (lf 12013854883) (lf 44535120453641) (lf 1941739) (lf 1695900))) (node (node (node (lf 882795696314450053) (lf 125357748158536) (lf 882795696314450053) (lf 882795696314450053)) (lf 15772016811) (lf 102157552558725185994768402) (lf 8523833451)) (node (lf 1187977) (lf 1482805) (lf 69825364451415) (lf 3309861)) (node (lf 10671579283) (lf 1581121) (lf 61029808136231) (lf 12080701492)) (node (lf 125905424130211) (lf 8560262142083443769480) (lf 16040911023) (lf 117659019165736))) (node (node (node (lf 40134926082057) (lf 15033172052) (lf 40134926082057) (lf 40134926082057)) (lf 7449485359) (lf 531472590289027094) (lf 69827243532351)) (node (lf 46730922074131) (lf 34638307581975) (lf 1843297) (lf 3211583)) (node (lf 1302679) (lf 1859779) (lf 57731273498697) (lf 14362402902)) (node (lf 25841275035683) (lf 1925339) (lf 1071986469257216176) (lf 126455917625396))) (node (node (lf 13758505101) (lf 11879702697) (lf 123159866572952) (lf 17248821441)) (node (lf 84022336846697872777953286) (lf 101717107974313) (lf 6913040483) (lf 3260747)) (node (lf 15101075613) (lf 1026932878649893058) (lf 15638241449) (lf 10201194520)) (node (lf 127005875298467) (lf 15906611405) (lf 2023651) (lf 109964048269376)))) (node (node (node (node (lf 1409359877) (lf 15033983072) (lf 1409359877) (lf 1409359877)) (lf 6789194545579406164104) (lf 14027432081) (lf 7986667575)) (node (lf 1433735) (lf 3691405347) (lf 123709890863261) (lf 3293455)) (node (lf 10268893321) (lf 4362575925) (lf 486444291670442020) (lf 3309935)) (node (lf 29139809902627) (lf 468414498119122952) (lf 1941709) (lf 15302099044))) (node (node (node (lf 319495) (lf 1695828) (lf 319495) (lf 319495)) (lf 11476967565) (lf 51132995624981) (lf 2089211)) (node (lf 14027202705) (lf 32988906012708) (lf 105785658228184424664121374) (lf 3309863)) (node (lf 10537361549) (lf 4362584112) (lf 4353927054535982366758) (lf 12886007872)) (node (lf 12148088997) (lf 745551) (lf 140203773452463) (lf 139649252048936))) (node (node (node (lf 92918464454789) (lf 123159664394326) (lf 92918464454789) (lf 92918464454789)) (lf 7449600047) (lf 9076798002144061571270) (lf 572024230804963390)) (node (lf 46732801155093) (lf 531454995955236886) (lf 6510329936) (lf 3350935)) (node (lf 14966579351) (lf 55531042054213) (lf 57731273269289) (lf 15301927012)) (node (lf 56628540153895) (lf 6241787981) (lf 1007735) (lf 13087719478))) (node (node (lf 13758603405) (lf 11879702697) (lf 14967087323) (lf 3195139)) (node (lf 118207768879251) (lf 101717107875993) (lf 6913024035) (lf 3211601)) (node (lf 15101075601) (lf 1630279) (lf 1925227) (lf 123155503644696)) (node (lf 8486322024707295297670) (lf 663631) (lf 2056403) (lf 117660629778496))))) (node (node (node (node (node (lf 1106053) (lf 13422362691) (lf 1106053) (lf 1106053)) (lf 26940786647049) (lf 1695943) (lf 1126035161941164210)) (node (lf 253959) (lf 12953460881) (lf 9224371956933029675162) (lf 3293443)) (node (lf 118208171532435) (lf 864792845495992488) (lf 15504007331) (lf 3277149)) (node (lf 6644097059) (lf 127008023060679) (lf 16040960235) (lf 12080873524))) (node (node (node (lf 4630814725) (lf 17046683715) (lf 4630814725) (lf 4630814725)) (lf 8560118009301034107016) (lf 8265082710607389065360) (lf 16577781943)) (node (lf 1187857) (lf 12148170915) (lf 1826911) (lf 3277077)) (node (lf 14564139161) (lf 69823350956079) (lf 8707908163813707907236) (lf 10200743943)) (node (lf 55528088969221) (lf 128107132035271) (lf 69826438291503) (lf 105564391079976))) (node (node (node (lf 1630343) (lf 15301640271) (lf 1630343) (lf 1630343)) (lf 129754184630412) (lf 46734747664404) (lf 7315628093)) (node (lf 3422740499) (lf 12349513906) (lf 123710025162911) (lf 3326257)) (node (lf 2080595991) (lf 565315) (lf 9076870068535266394278) (lf 647175)) (node (lf 125905424130181) (lf 1679555) (lf 17248936169) (lf 109963242962996))) (node (node (node (lf 110511187435657) (lf 126458870415456) (lf 110511187435657) (lf 110511187435657)) (lf 16040452263) (lf 9076798001593970114710) (lf 1153061709118619870)) (node (lf 30238247673875) (lf 828762948696850582) (lf 141302345474265) (lf 3211591)) (node (lf 15100797081) (lf 97926090784102505085681668) (lf 15638257893) (lf 92369177608216)) (node (lf 88859811120685952419553286) (lf 14027432133) (lf 1007699) (lf 117659958689846)))) (node (node (node (node (lf 1204359) (lf 1597519) (lf 1204359) (lf 1204359)) (lf 468396903785332744) (lf 53331750395977) (lf 974935)) (node (lf 647215) (lf 12953460905) (lf 6241869909) (lf 3211529)) (node (lf 7895918115861830975622) (lf 864792845361676440) (lf 59930430971973) (lf 3318163)) (node (lf 11476967587) (lf 1646665) (lf 7315693645) (lf 1597596))) (node (node (node (lf 11074117765) (lf 13422461000) (lf 11074117765) (lf 11074117765)) (lf 15772016811) (lf 5704933395) (lf 1040507)) (node (lf 9731940489) (lf 12282388627) (lf 69825498701911) (lf 3326231)) (node (lf 10671595675) (lf 11732417495893667069982) (lf 1892455) (lf 11274616839)) (node (lf 10773348927598900822020) (lf 7969930299079227113608) (lf 17114718443) (lf 11274936360))) (node (node (node (lf 22541666230281) (lf 17046683727) (lf 22541666230281) (lf 22541666230281)) (lf 3288719403) (lf 52232641372183) (lf 7248511036)) (node (lf 14161240211) (lf 1499191) (lf 140202699579551) (lf 3244349)) (node (lf 6375858207) (lf 1614019) (lf 9076870067985174806694) (lf 688135)) (node (lf 125906229436549) (lf 1925327) (lf 17248886961) (lf 117659824472116))) (node (node (node (lf 7379382255801213173892) (lf 139653412798566) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 35737416572945) (lf 123709622395033) (lf 17249067233)) (node (lf 47832447000599) (lf 1107986675685179542) (lf 17248821465) (lf 3162443)) (node (lf 15100780697) (lf 112713432342661) (lf 15638257833) (lf 10201096216)) (node (lf 127005338443943) (lf 14832738501) (lf 679987) (lf 139650191573046)))) (node (node (node (node (lf 1597603) (lf 14362001475) (lf 1597603) (lf 1597603)) (lf 128104447402149) (lf 12396644407632502292496) (lf 8523800631)) (node (lf 1433745) (lf 3691421747) (lf 6241820749) (lf 3211535)) (node (lf 13745371906056) (lf 16778674330) (lf 486445941139456068) (lf 3211631)) (node (lf 15235080355) (lf 44535120437257) (lf 15906726117) (lf 1278036))) (node (node (node (lf 1105927) (lf 126457259802696) (lf 1105927) (lf 1105927)) (lf 11879669925) (lf 14698602707) (lf 8523833435)) (node (lf 11879456905) (lf 33538661834773) (lf 69825364451359) (lf 3211559)) (node (lf 14698143899) (lf 35738356260913) (lf 4353927054535982596166) (lf 12214255623)) (node (lf 12148056227) (lf 8560262142083443753096) (lf 17114718383) (lf 123156577386536))) (node (node (node (lf 79790579942186610048679940) (lf 15301640276) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 4228243499) (lf 531476438915268630) (lf 69826438225983)) (node (lf 46732801122323) (lf 279253416822489110) (lf 53332690051153) (lf 3244351)) (node (lf 1826975) (lf 1613893) (lf 57731273498665) (lf 15033171975)) (node (lf 30239321546787) (lf 1053962173398220994) (lf 1153052362329948336) (lf 139650057355316))) (node (node (lf 10537246853) (lf 12953460911) (lf 1794139) (lf 141304291655872)) (node (lf 84023517438318590189256710) (lf 101717107974297) (lf 7181475939) (lf 3293515)) (node (lf 12953264273) (lf 918844288368394372) (lf 128108474212521) (lf 13892780056)) (node (lf 127005875364007) (lf 14832738445) (lf 2023635) (lf 12885549120)))) (node (node (node (node (lf 2483101701) (lf 15301640259) (lf 2483101701) (lf 2483101701)) (lf 8560118009301034123428) (lf 15101206729) (lf 17114783975)) (node (lf 1433759) (lf 3691405331) (lf 123160135155916) (lf 3326223)) (node (lf 12416393367) (lf 173727132655668) (lf 486445941139210276) (lf 3342703)) (node (lf 55528088969251) (lf 468418346611163144) (lf 15906676941) (lf 15436316774))) (node (node (node (lf 581639) (lf 14362001487) (lf 581639) (lf 581639)) (lf 15906201765) (lf 46734814781461) (lf 2056427)) (node (lf 1204243) (lf 32988906012692) (lf 105785658223678075989245982) (lf 3309867)) (node (lf 14832345243) (lf 4362567728) (lf 128108608413863) (lf 1597447)) (node (lf 11342749829) (lf 876623) (lf 9372022478413690945710) (lf 100067638165556))) (node (node (node (lf 92919001325701) (lf 125358687682646) (lf 92919001325701) (lf 92919001325701)) (lf 11879702695) (lf 8191327264458147414166) (lf 572024230268092478)) (node (lf 46732801122309) (lf 531458844581478422) (lf 6510313552) (lf 3178821)) (node (lf 10671595673) (lf 46734143692805) (lf 7047258185) (lf 15436144742)) (node (lf 56628540137507) (lf 7315529805) (lf 974947) (lf 109963377180726))) (node (node (lf 139271) (lf 12953460911) (lf 14832853203) (lf 3227907)) (node (lf 100615985504407) (lf 106115288703145) (lf 15504023779) (lf 3244369)) (node (lf 1008911880251703440) (lf 56630687899719) (lf 7449976939) (lf 125354526933016)) (node (lf 1384489) (lf 647239) (lf 2056371) (lf 123158187999296))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x21c622985ef05b5 0x21ce07984b10646 0x77429c85ed05b1 0xf4e1e9801890eb) (w 0x21de2b781f10449 0x21e60b981630149 0x9c434a87230d81 0x1a2c344487b8122)) (q (w 0x1c84379487d800a 0x21fe00283c30cfe 0x19fa440c297057d 0x1a5a33fc0050d02) (w 0x14048867d0e4a 0x220e21d86068d03 0xaf2442c0730495 0x166c2924887834a))) (q (q (w 0x21d630d88749113 0x222e2cd81cb0a49 0xb62446c19b0579 0x5f4052488f83ba) (w 0x64c0fe489182d2 0x244345869e9127 0xb7234fc6ed0d17 0x225630d85390bda)) (q (w 0x149244bc12f062d 0x17242e2820d0336 0x72c16545c584d6 0x22662ad88368b93) (w 0xb2244dc1790149 0xa94162489d838a 0x228624d83d6913f 0x4c418d48a3893a)))) (q (q (q (w 0x229e0ee8538914b 0x136a454c4a70cb1 0x33408648ab895e 0x15ac2a348ad82b2) (w 0x156c10648af89fe 0xaa416348b183ba 0x22d607280d09167 0xf0c34b87250de1)) (q (w 0x56c09d48b78122 0x1aee38d86ba9173 0x15dc18181c50445 0xc0418187a69177) (w 0x22fe2b987d2917b 0x23063a8883d0149 0x62461c41f0769 0xa141104815902a))) (q (q (w 0x7042bb8220918b 0x23261c3854a918f 0x176a465c62108c1 0xa24466c41f0cea) (w 0x10ac22348cf8b36 0x234e15382c491a3 0xed246ac27b0149 0x89246bc405080e)) (q (w 0xbba46cc27b03da 0x7b446dc2e70bf2 0x237e14b82c091bb 0x641a783510765) (w 0x238e311866491c3 0x239627a85530a35 0xbac473c5f3062d 0x23ae2f3864c91d3))))) (q (q (q (q (w 0x1992375c71b0dd5 0x7c411148ed8b66 0x23c631182ea91df 0x6f4479c285044d) (w 0x23de0db82c491eb 0x148a47cc1b70595 0x6d411148fb89fe 0xacc158801891fb)) (q (w 0xa140e0822691ff 0x240e0f680a49203 0x1972482c2750149 0x4bc4744907895e) (w 0x8c418d48e98556 0x242e054833e9213 0x1182486c4930891 0x1884333490f8bfa))) (q (q (w 0x1bc41e14911898a 0x24560de82ca9227 0x119a48bc22d0149 0x166c2964919870e) (w 0xc5248ec1c11237 0x225c052491f845a 0x17a43264921923e 0x5b40b787fe9247)) (q (w 0x16dc13e85d8924b 0x178c2f4865c84fb 0x19842ee865e924f 0xa4057806e8cbf) (w 0x1be10f822105fa 0xafc057c5ef088d 0xe6a494c0dd0cc3 0x114a495c39d0156)))) (q (q (q (w 0x1214269492d8856 0x161428b492f82b6 0x18bc32549318afe 0xc5c242866c9267) (w 0xe342b88388926b 0x24e6392867c926f 0xf0a49dc4f50a31 0x1b7a33dc67b0dde)) (q (w 0x37c1b486ef0e46 0x18c422284430786 0x24f632485e70c66 0x24fe05c82610149) (w 0xa4e149827f0149 0x25062a285fb0cc9 0x250e2c985010a45 0x11724a2c0ff0149))) (q (q (w 0x25262608947886e 0x252e0e681b90031 0x38c33c87230d41 0x2e4052494d800a) (w 0x1b624a8c157129f 0xccc4a9c69b0e36 0xaac18b49558122 0x256606e82c292af)) (q (w 0x256e2ab81dd0419 0x257628c85e50c95 0x257e01d803d05b9 0x152a447c61b111d) (w 0x13fc31283870ad2 0x226e0b3889a92c3 0x14a24b1c5e50a31 0x1f4125496586e2)))))) (q (q (q (q (q (w 0xf0c34286f492cf 0xba237ac7070d0b 0x15e42ed470783d2 0x25ae08e821c92d3) (w 0x111a4b6c0dd0581 0x15ac292496f81ba 0x25ce17e82ea92e3 0x15dc29249758206)) (q (w 0x183443749778bf6 0x25ee02a811a92f3 0x11224bec10305d5 0xd74468497f86ba) (w 0x146c2f584469303 0x26160e9820c9307 0x17cc4c3c10308c5 0x13d428b49898bfa))) (q (q (w 0x263621584429317 0x1fba379c6f30785 0xdf42a2498f8c22 0x264e02a82129323) (w 0x148a4cac5670a49 0x11124cbc36d0ae6 0x7c417449998856 0x267603e82489337)) (q (w 0x2424cfc4f50a6d 0xdfc29d46978d2e 0x3bc30e82da9343 0xb042f784449347) (w 0x262e1ae898a934b 0x1a024d3c1a511bd 0x11124d4c0eb01ce 0x14141eb49ab8bce)))) (q (q (q (w 0x26b61c389490a8a 0x21fa4d7c4930889 0xeca4d8c4fb09fa 0x17e416249b380d6) (w 0x26de06e811a936b 0xe7a4dcc6010a9d 0xa5c16e49bb8826 0x26fe0e982f0937b)) (q (w 0xf0a4e0c2a50595 0xc7440246f98df2 0x271617f82cc9387 0x118c232843709a5) (w 0x272617c88dc938f 0x272e30f85b30a89 0x193c32482bb12c5 0x1a424b1c493135e))) (q (q (w 0x1ac11246918e42 0x273e39086e2939b 0x19e639186790009 0x11424e8c62f0cb9) (w 0xafa4e9c4310952 0x8c40cc49d59246 0x276627f89ca93af 0x19324edc0e508c1)) (q (w 0x178c15f49dd8c5e 0x12941e484a093bf 0x129649182bc8943 0x27861e383d1093d) (w 0x110a4f1c42b08a9 0x279e32689e58bce 0x27a620584050bb1 0x14062c985010a49))))) (q (q (q (q (w 0x19a633585f30cd1 0x2352335c1010149 0xa5c15e48d5851a 0x226644c87ac93d7) (w 0x27b61a783510759 0x22642b285590f75 0x102c20486688f77 0x11942d088a89133)) (q (w 0x18941c384ff0a8a 0xfbc1f483ac93df 0x16ec335846493e3 0x26b41eb84e10842) (w 0xe1c4a489f1076a 0x114a270c46f0c4a 0x182c4bc45bb81ca 0x11fc23e845c8cd7))) (q (q (w 0x18941c389f1093e 0x5ec250494988da 0x161c1eb497982da 0x161e2ec85db07ea) (w 0xbac17480ff1205 0x224e11688929207 0x20040e088c7048a 0x1cf44018553050a)) (q (w 0x13862708948935b 0x13cc40081c10a4d 0x110c2f883570a1e 0x26b427087fd0856) (w 0x122431786490b16 0x154439e87f90fe6 0x138603587d90c22 0x127c287c47d0cd9)))) (q (q (q (w 0x16cc2ea841f07d2 0x187c31e8551050a 0x165428783d68a4f 0x18f43fc87f30b66) (w 0x143e29383f50c3e 0x154c400859b1359 0x1384402850f1006 0x13863ec829700d6)) (q (w 0x1924287c58b0a59 0x144c2f383571002 0x237c22284490336 0x1224270876d01ba) (w 0x1112270c7d90aa2 0x17942f385190576 0x162c244864f0c92 0x144c2cd88008a27))) (q (q (w 0x149e07e84608a27 0x25262f5843f0a35 0x110c322850b0be1 0x258e15d894912c6) (w 0x193c4f385150579 0x14542f38648935b 0x258c46f8449088a 0x26b63088297135a)) (q (w 0xf5c4f8c2330629 0x1fe43f9878b0936 0x50447f831a93e7 0x8cc12489f580ee) (w 0x1e2c24e849b07ae 0x1fe43f988df0336 0x6fc12449f78e7a 0x18fc4f988ff00ee))))))) (q (q (q (q (q (q (w 0x127424d83d70466 0x27ce39e87f90fe6 0x23fc4fcc483062d 0x25dc1f78371093e) (w 0x26b440081c10a5a 0x1cf43f989f30ffe 0x1224270878b0a26 0x18fc1eb44e18fb2)) (q (w 0x13862bc84e08a27 0x200429583ef0a25 0x66c0d285fb0902 0x1fe43f988df13ee) (w 0x1e2c2ca88a08a27 0x1fe43f9851307ea 0xda436e86e48a27 0x1a2600283e30d12))) (q (q (w 0x11142f3842f0c92 0x237c0ce81a30892 0x122428987ff135a 0x144e3f8873b071e) (w 0xaec0ce868913cd 0x1642344c0d701be 0x160437187210e26 0x10fc1f185f106d2)) (q (w 0x394024812a8dc7 0x200a450c2dd041e 0x22840e981dd12c2 0x110c21587fd08da) (w 0x1a2425286450dc6 0x1fc439d838f0912 0x1db406f82970c22 0x1296400851301ba)))) (q (q (q (w 0x137a344c8ff062d 0x19242f3844307b6 0x12243ff84a5127a 0x5bc3fb87f1071e) (w 0x144c06e876d0f16 0x12944d68924894b 0x144c06e878b0eda 0x252c29244a58912)) (q (w 0x8dc2c445138b36 0x7e42a385f30a4a 0x175413c85130026 0x127c1eb841f0b5a) (w 0x148a289c4ff0b36 0x13fc2cd855107de 0x1584400855b1006 0x1f6415a8307094a))) (q (q (w 0x1492371c4e10f4e 0x1fcc34448a189fe 0x120c45081cd0e7a 0x1fcc37185130902) (w 0x200c2a8873d0ff2 0x1584400859b0ab6 0x1f6415a8307094a 0x221a252c4e10f4e)) (q (w 0x16dc33444e1852e 0x1a2627188910a27 0x1762371c1750f29 0x1ca2450c56d0b66) (w 0x181a49ec72d02de 0xdec1db494b91fe 0x150c4a5497793da 0xe3423f84810a82))))) (q (q (q (q (w 0x17641a880470b0e 0xdee1a7837a88ff 0x11a41bd847f0761 0x15e42ed83f512ee) (w 0x99c448447f883e 0x11fc00381bf0442 0x1b8c2bc85d9119e 0x11fe33a841f0512)) (q (w 0x120c44882650631 0x13a44f685870902 0x10420f86750bb2 0x1b8c144857908fe) (w 0x120e2ce85d688ff 0xad4274c30b0685 0x11fc4bc82890cea 0x150614b82d888ff))) (q (q (w 0x150e30786110fcd 0x252e1e283cd093d 0x223a4bbc48113f1 0x182c4c749ed852e) (w 0x27ce2c58648931f 0xc6618c85ff0625 0x58405289f7845a 0x27e6250894b027e)) (q (w 0x26924a0c5b31281 0x8844fdc0dd0336 0x15e44fc80450e52 0x12840b882890912) (w 0x66c2c5824a93fb 0x37431788df0c92 0x27e439c87290ec6 0xc2c1a186710286)))) (q (q (q (w 0xad4144817113fa 0x11fc4bc84a10912 0x27e60b889f893fb 0x11fc25089fd0082) (w 0x27f6227853a88ff 0x1a6a4ffc2d508a9 0x254c048469b8e36 0x128a500c33112a7)) (q (w 0x1192501c3c5079a 0x1192502c625070e 0x199222fc45f0bee 0x11fc25244658b72) (w 0x15d44d6880088ff 0x245c12344a58aa2 0x245e0a1816b02be 0x252c24486490b16))) (q (q (w 0x2002503c4a10e7a 0x110c1ab835d123a 0x12242528a070bce 0x166c48b44a58ffe) (w 0x1e9c2b289ad1002 0x122439e894b094a 0x292252c4a10ffe 0x1294145827902be)) (q (w 0x1296250873d1296 0x64052810701a1 0x1dc116823111fe 0x92c12280730282) (w 0x23fe250894b13c2 0x1e9c4d6c055136d 0x1ff42c588ff050a 0x10a42f3842b0c92)))))) (q (q (q (q (q (w 0x37446f89af0336 0x1fd43ff84a50eda 0x11fc244873d0fb2 0x23fe0eb818a894b) (w 0x1282503c9790949 0x18842694a0993f2 0x1d5422f846308fa 0x3744d784290856)) (q (w 0x11c04d87590e52 0x281c23a8a090086 0x11fe23f84a51296 0x129631e86210cd9) (w 0xe4626c839108a1 0x281e33885b30ba5 0x10ac4c684af0721 0x282e4a484429413))) (q (q (w 0x1e2a506c5950491 0x22da507c47f02de 0x283a508c4b9096a 0x27cc1244a0f92f2) (w 0x11140cd89f50bce 0x228c4d282330c7e 0x1cf43b680dd0f16 0x11fc24487f30ff2)) (q (w 0x15d43d849f3941e 0x914116889093eb 0x179c324858b0512 0x3744d284450336) (w 0x5d450187650e5a 0x1224507847f13e6 0x27ce06e888088ff 0xaac31e813f062d)))) (q (q (q (w 0x3743b64a0388fe 0x259c0cd89a5122e 0x1cf44a58977093e 0x19242c5847f0556) (w 0x122450188050c5e 0xbac0af830e922f 0xa2c13c80a50216 0x1ff43148917050a)) (q (w 0x252c24482b51412 0x182c23f82ab0e7a 0x245e3ff8a03100a 0x91c2b682650b7d) (w 0xfa41fb85870bae 0x27844bb849f0796 0x258a2c3c2ab1296 0x15840d289a5056e))) (q (q (w 0xfbc11b852b1002 0x1204097849f0626 0x1e9c49080a50bf6 0x161c142828b04f2) (w 0x19242c589170fea 0x1cf44a5848913ba 0x182c31786770ffe 0x11fc1558a03100a)) (q (w 0x120606e89a48627 0xbec4b389fb0e51 0x10c02282e70512 0x25dc24f83f513f2) (w 0x27522c3c4890556 0xfd42eb491781ba 0x161c23f496387d2 0x6943bf43138626))))) (q (q (q (q (w 0x16bc33245878ece 0x27e6337866493c3 0xaac4f8c63f13e1 0x174c27585d493f7) (w 0x1fcc4fd88a289d7 0x228e23f83130ff2 0xaac021804505cd 0x117a504c0a51407)) (q (w 0x5d44514a0f8206 0x228e3c583138626 0xbc2509c5ff05d1 0x10c02287630c46) (w 0x66c2408764942b 0x128c1fa83f70496 0x25e424482ab12ee 0x18a408582ea87eb))) (q (q (w 0x228c14483f48217 0x1172189c47f0626 0x1c9438b43f5894e 0xfde1e185a90de2) (w 0xc5223fc63f0629 0x9e405246f18462 0x11a427848a38516 0xb024bcc4c5083e)) (q (w 0x164250bc5190bda 0xf0c37787230e22 0x286631786488ddf 0x91a50dc5ed0a31) (w 0x17ec2a34a1d8b3a 0x288606e82be943f 0x288e174811f05e1 0x147a512c4931349)))) (q (q (q (w 0xd741cd4a2786ba 0x28ae24986489453 0x872516c1dd041d 0x19f40024a2f80ba) (w 0x28c60f782688cfb 0xcba519c5f50a55 0x68c33f495392a6 0x19b251ac29b0532)) (q (w 0x28e63118a378c7a 0x24e600289390d51 0x26ca34dc69b0121 0x3bc22949b3870e) (w 0xe1c2a24a3b8856 0x26ac3264a3d8c4a 0x290627a8538947f 0x24ba456c0431159))) (q (q (w 0xd441c5492f8812 0x16fe20585be8717 0xe321c4c3510711 0x1024268438d86a2) (w 0xde61a7837889a3 0x134a1bac34f06e9 0x1140fe44d38812 0x7e602281f883fb)) (q (w 0x4320fdc04503f5 0x10c087410d8086 0x109e2028426821f 0xdda036c04100d9) (w 0xa9c47b4377869e 0x2546204895091ef 0x3da49fc40b127d 0xec07c40f78076)))))))) (q (q (q (q (q (q (q (w 0x105e1fe841681f3 0xe0a1c0c03f0701 0xfc1c24383807e 0x15e01c8056870b) (w 0x16a02cc03900b1 0xd1c1b3405b8072 0xdae1a3836a86cf 0x12ea25ec4010979)) (q (w 0x100425f44bb8802 0x16a620185a8897f 0x10521b4c34706d1 0x100c2d5441587fa) (w 0x10d61a584348b57 0x7920f3c03d03cd 0xec07a41e5807a 0x78e01e81e281eb))) (q (q (w 0x233a45dc06b1175 0xbe446c48cf8ae6 0x24062ba890091b3 0x247a47cc2a711f1) (w 0xd4449b4a438556 0x24ee2a9893a926f 0x26c249ac6411269 0x100c1fb49b1869a)) (q (w 0x1a2633a868887ef 0x2482439c61d10e5 0xec4d449218556 0x240e17e89029353) (w 0x124f7c56913dd 0x1a1c00246838d06 0x1a1e34c8090800b 0x24234ac6950121)))) (q (q (q (w 0x1b2415040918d3a 0xa8636582a08d33 0x10d21e1c6f70785 0x1c0c21a469d8e0a) (w 0x1a563918694886b 0x1b32351c7250d45 0x1c9437046c98e4a 0x19f6392867c8d97)) (q (w 0x1a62366c7251225 0x1c8437446998e4a 0x1a9639086a48dc3 0x1aca355c7210d55) (w 0x1c8435c46b38e42 0x10d639084348d73 0x1c52150c7210541 0x1c6c34146e98e36))) (q (q (w 0x1638780048d07 0xf0a048c70f0121 0x1b7434943c38e1e 0x1abe36e86ae8d27) (w 0x1b4a363c6dd0d8d 0x1b7436d46d38dba 0xd561aa80188db7 0x621a7c34f0031)) (q (w 0xd4c00c43c7878e 0xd161a2801886a7 0x621a8c3510031 0x1cfc00c43d187a2) (w 0x1bde40780188dbb 0x62381c8110031 0x1eac00c47059012 0x1c5641480188e1f))))) (q (q (q (q (w 0x6238dc8210031 0x209400c47218f1e 0x1c9640c80188e47 0x6239fc7c50031) (w 0x1f7400c478f8fe6 0x1dc63b880188f57 0xf5a00cc81d0031 0x341eb4015802a)) (q (w 0x5e00b83d6801b 0xe021ebc74307ad 0xd241c143818692 0xe161a483848707) (w 0xe0a1c0c3ff0701 0xffc1c2438387fe 0x1c0e3a68702870b 0xe221c5c4070715))) (q (q (w 0x101c1c64389880e 0x1d0e0228892871b 0xd421a2c7410689 0xdc36e4351808e) (w 0x1bde3a586f68dbb 0x24da1ebc74d07ad 0x1d1438247c5880e 0x1c3e398870e8e0b)) (q (w 0x1c6a38ac7630e29 0x1cb4390471b8eba 0x1c8e3af87228e43 0x2052392c7550e49) (w 0x1cd439f472d8ea2 0x1d4639e878e8e7f 0x1dc23c7c7390f55 0x1d6400c47718e52)))) (q (q (q (w 0x1eae30e8a3a8033 0x8c411980150ea1 0x1fe4119800d0ff2 0x5c00681d08fbb) (w 0x91c12185950b36 0x1bcc2c781ac8fe7 0x202633c867f0d62 0x8b411887030149)) (q (w 0x165400b871a901f 0x5439648118b36 0x8c4119800d102b 0x4e41e84819907a) (w 0x15242fa854c903b 0x208614b82da8a93 0x20963c281a50f39 0xc62414c2b10635))) (q (q (w 0x244e0528893825e 0x1a7443e84f90be1 0x12ac25786f90d0a 0x239e2fc88e6926f) (w 0x244a51dc4f70be1 0xc5a13bc277050e 0x18f418a42878c7a 0x255a522c2ab1227)) (q (w 0x19fa523c641026e 0x255a524c2990536 0xf42525c1330c82 0xe2a526c2b30562) (w 0x293e22f84610c4a 0x190409c84c1090d 0x121e320848694a3 0x294e15989f10029)))))) (q (q (q (q (q (w 0x11fe118847f002d 0xc5452ac23103f5 0xb9c17585f30c4e 0x17d417442e78556) (w 0x8c40d881e90332 0x1bdc3404a578556 0x14142c44a59868a 0x15843db4a5b8b72)) (q (w 0x16e42a24a5d90ca 0xfc41bb45b98c3e 0xe1252fc5290a4a 0x26a234fc3ff0d3e) (w 0x129c3334a6183ae 0x129c26d4a638f56 0x29860ed8a6094cb 0x1c8240ac0171029))) (q (q (w 0x1172533c017002a 0xdf422f4a698c02 0x10e400b835294d7 0x117c2308047086e) (w 0x54006875094db 0x3439f4a6f802e 0x1112538c017002a 0x39c0654a73885e)) (q (w 0x12c1074a75885e 0x45402789a894ef 0x26e42334a798236 0x29ee027811a9373) (w 0x29f625584b3116d 0x29fe2b1835d1305 0x7742ab84f50a75 0x1b841c14a818c36)))) (q (q (q (w 0x18544834a838d0e 0x104c2078a7c920f 0x2a1e1ae851a950b 0x2a2606b80df10fd) (w 0x1e3a545c2a30589 0x1f8c00b800d002a 0x29c63e58a70951b 0x2a3e20a867b0df5)) (q (w 0x2a4627a85570a31 0x2a4e19383290d0d 0x2a5601d8039022d 0x29ba533c00d14cd) (w 0x3941784a6f8ff2 0x3440a4a9783a6 0xdb42b48522902b 0x10b424584449533))) (q (q (w 0x5c00a870e9537 0x7241664a9d801a 0x2a763d88a9c953f 0x2a861a5834d0be1) (w 0x2a8e20184010cb1 0x111422383e106d1 0x1a5c36f867d085e 0x24e407c4aa58d2a)) (q (w 0x2a9e25780f89273 0x2aa621684790889 0xcf2555c14d0229 0x1c2425d4aad84de) (w 0xd2c1a38446955f 0x2ace55484ba9563 0x2ad6013867d0d6d 0x2ade02580270425))))) (q (q (q (q (w 0x2ae61fe840109b9 0x2aee1a983550c0d 0x112255ec04b0235 0xc3255fc3dd07b6) (w 0x2b0616582cd0546 0x136a561c41509bd 0xbcc1634ac5895a 0xe408c4ac78546)) (q (w 0x13f429d4ac98076 0x2b3624584da9597 0x842567c055041d 0x832568c20d003e) (w 0x52c08a4ad38336 0xa8c17982c495ab 0x2b660cf851895af 0x1a5a56dc1a5142d))) (q (q (w 0x1efa56ec32d0656 0x183c4964adf8c22 0x2b8e0e9853895c3 0xba240ac83d1029) (w 0x188c572c2a305e6 0x2a5e54b821095cf 0x842574c07d07f1 0xd2575c2130302)) (q (w 0x69c1094aed80ee 0x13143344aef8096 0x2a5e54b811895e3 0xb6a579c6b1035d) (w 0x2462530c2d914c2 0x10dc30349198c4a 0x207c3ad88b695eb 0x2ac445b4af7908e)))) (q (q (q (w 0x15a42924af9952a 0x13e456c4afb89fe 0x2bf64af873695b3 0x2bfe1a583470885) (w 0x83a580c2a90f1d 0x2c1616e8b038226 0x2c1e1fe840109b1 0x1262584c055073d)) (q (w 0x3ac08c44998dea 0x2194337886c8deb 0x2c36137833e9617 0x2c3e3b08827116d) (w 0x842588c42d0885 0xf403f808904e6 0x1be4363887d0072 0x2c4e36282728d8f))) (q (q (w 0x9cc5754b158122 0x1a5c048867d0d8a 0x2c660ce867c962f 0x2c6e1b281a71305) (w 0x2c7613683270671 0x277258fc2d50421 0x13e433f4b218926 0x74c1744b238de6)) (q (w 0x19e45794b25841a 0x2c9e2f5853a95e7 0x145a594c4fb0be1 0x9541fb4b2b89ee) (w 0x2cbe0d7820e965b 0x2cc612d82550419 0x136a599c42f0be1 0xc341664b35829a))))))) (q (q (q (q (q (q (w 0x2ce62178446966f 0x137c22183db0829 0x19bc5784b3b8926 0x2cf627f888a95e3) (w 0x217259fc4930c99 0x22aa5a0c833070e 0x72c1664b438926 0x2d1e247864c968b)) (q (w 0x2d2628b85eb0885 0x7e25a5c35d0ac6 0x12bc32c4b4d84ce 0x185c32e4b4f8c2a) (w 0x2d4e3178b51864a 0x120a5aac1dd0421 0x19f2241c28b083a 0x1a025abc29d053e))) (q (q (w 0x17525acc0ed01d2 0x10cc43f4b5b881a 0x7dc4a24b5d8862 0x251617d82e905d6) (w 0xeda5afc5e90cb5 0x69428d4b61883e 0x2d9637086f296c7 0xaac1754b678702)) (q (w 0x227e0de889e96d3 0x2dae14b832505b5 0xc5a482c2911209 0x1bc25b6c2b30262) (w 0x6a41604b6f8562 0x2dce20c83f896e3 0x2dd633e86e70701 0x1784215842f0a76)))) (q (q (q (w 0x52c35680f696ef 0x2de616e82d90d06 0x152a5bdc3230675 0x158c4c94b7d89fe) (w 0x2dfe1bf85369327 0x2a225c0c03306ed 0x2982544c48b0922 0x2a425c1c5ef0bc2)) (q (w 0x9842df4a91834a 0x114a130c5db0ba2 0x2e1607789a30bde 0x14da5c3c6370cb1) (w 0x39422f4b898bd6 0x2e3631b88b69717 0x29225c7c0c701e9 0x10ac2284b9186c2))) (q (q (w 0x2e3631a8b8c9727 0x42a5c0cb810a45 0x2e5623189c70c0a 0x145a5cbc19b0595) (w 0x17d44c34b9986ae 0x944a64b9b8c02 0x2e7e2f28648973b 0xe7a5d0c4890c99)) (q (w 0x30407a4ba386fe 0x2e9e21489ae974b 0x26ba5d4c1d30a79 0x2eb62158bab81ba) (w 0x28d61618a35057d 0x2ebe1938329116d 0x2b8a5d8c1a50a3d 0x2e7c28b4ae38b42))))) (q (q (q (q (w 0x2ed650d82bc9767 0x19f452480d3057d 0x29225dbc6970d0e 0xb0c15e8bb981b2) (w 0x12c425488b69777 0xb6410082bc977b 0x2f0624686f2977f 0x2f0e326864b07ca)) (q (w 0x2f1624686330c99 0x2efe14b8bbf0671 0xb725e3c3db116d 0x2c7c08c4bc996ae) (w 0x35406d867c963f 0x2f361bf89e29797 0x21fa5e7c61b01de 0x1a5a5e8c58d033e))) (q (q (w 0x124c26d4bd396ae 0x5760ae810c97ab 0x1a060ed81d70d01 0x115a5ebc7090979) (w 0x34c33e4bd986fe 0x23ac4d74bdb81b2 0x1b0413848eb8926 0x2f760c082bc8d83)) (q (w 0x24a25efc2850ba5 0xdfc228492986ba 0x2f8e0ee853c97c3 0x1372593cb2708a1) (w 0x187c3324be58156 0x19bc3314be78b66 0x159c4ec4be9898a 0x166c0e0852493b3)))) (q (q (q (w 0x2d3451e4beb89fe 0x2925f6c4ff12c2 0xa144b34bef82c2 0xa3c17f821e97e3) (w 0x16b42828a3c97e7 0x2fbe0b88bee97eb 0x19fa59ec5671679 0x17b428d4bf78342)) (q (w 0x17b44434bf9857a 0x189c17e82e897f7 0x94429c4bfd83e2 0x53c3434bff84aa) (w 0x94c26f84db015a 0x4ac0aa89049803 0x300e17e81f1044a 0x2742602c1550255))) (q (q (w 0xbf44774c07864a 0x30262de866491df 0xd9e33c86df06cd 0x30224a2c6271289) (w 0x3fc1774c098c3e 0xc14146827b014a 0xbbe27b8b22851b 0x1bcc34e86350be1)) (q (w 0x111c2f585169647 0x18c42c6864a9817 0xa6c06982c0981b 0x26ac3244c0f834a) (w 0xaa418082c69823 0x234e0dd88d29827 0x2bd631d862115e9 0x18942b883870a99)))))) (q (q (q (q (q (w 0x253e0a9894e8a9b 0xc5a3cac79514cd 0xd442a54a67854a 0x6d627f81c7036a) (w 0x3056004801303a1 0xdea60bc2ad06a1 0x14fc1c5402d805a 0xab40fa82ec8a7f)) (q (w 0x130c31d86669833 0x5660ac810e9837 0xeb260ec069044d 0xf142028407005a) (w 0x102c2048662983f 0x308e15487509843 0x2b7434b84b30cb9 0x16dc3324c258c2e))) (q (q (w 0xece1c383b2984f 0x89a614c6fb0829 0x70c38a4c2b8092 0x71c1134c2d8366) (w 0x169c32d4c2f80c6 0x2fba618c613064e 0x30ce15582e903da 0xec20acc0cd02b1)) (q (w 0x1c1a61ac06306e2 0x6fc1134707855a 0x30e6141805d186f 0x30ee10f802b0449) (w 0xbb261ec1ed05d1 0xd4a61fc043008a 0x43a620c1b30386 0x18f4332410f855e)))) (q (q (q (w 0xfac05d84269887 0x1962622c5d30bb2 0xc743b64c478c5e 0x1142625c7691893) (w 0x313625789070bce 0x313e1ad836110fd 0x2682628cc0d1785 0x5124d0c55509ea)) (q (w 0x104c26e4c538262 0x315e20984de98ab 0x316621c810908cd 0x9ee1a1827b17dd) (w 0x30f262dc60508b9 0x11c1c44c5d8556 0x2df62b58b7c8713 0x317e30185f51335))) (q (q (w 0x2d9e25784ab16cd 0x7c42b88c5f1191 0x18a40ac48c98c4e 0x2e662c58b9898bf) (w 0xba2517c1bf145d 0x189c5be4c618556 0x17d42924b7d83e2 0x2e265c4845498c7)) (q (w 0xc5c1fc813f0275 0x1c40048033047e 0x124c18e891698cb 0x38e01180e298cf) (w 0x214400b80150e29 0xd840d4851a98d3 0x31ae119831a86c3 0x2a1e27a8555150d))))) (q (q (q (q (w 0x2f4e027804b17a5 0x31a2636c46f16c1 0xe2a634c851001a 0x11c1c6438b808e) (w 0x1f1602387c4871b 0x16e229fc0450a7d 0x18e452d45b98a0a 0x2fd62b68bf494b7)) (q (w 0x294262cc62918b1 0xfc34f4a518872 0x265e2cc89968d3f 0xb2a54cc4ff1531) (w 0x13fc4ca4c6f8552 0x261e3148986932b 0x30f25f4c62117d1 0x19c46134c3d8c46))) (q (q (w 0x30be2bb8c2e98e3 0x235a61ac5771869 0x15544c548d7983e 0x28be1418a2e9317) (w 0x2d1a53ac29f14e9 0x15a45f64c1f8c66 0x250630f894097db 0x6d25f8c59d17e1)) (q (w 0xac423f41b58ad6 0x295e17e8a5688ff 0x2c3a408c59d1021 0xd2c5ae4b0f909e) (w 0xd9e1a3836696bb 0x9ea5f5c56717d5 0xbe4619427b85f2 0x2d9e2008b669867)))) (q (q (q (w 0x2e22464c2f91191 0x100453e4b898c32 0x296636e8a5894fb 0x2842639c6150cb1) (w 0xec5ac4a118802 0x2e1630e8b8496b3 0x1a025c1c34b1705 0x18744384681807a)) (q (w 0x2ef62008bbc90e3 0x2a12626c6151899 0xd1c6274a858802 0x2f4e01c8bd2989f) (w 0x3002601c56f1805 0x17ac5bb4c019572 0x2a965588aa496ef 0x152249bc401126d))) (q (q (w 0x152263ac4070816 0x29d263bc045008e 0xd245b34a7581aa 0x2dde1a58b7696cf) (w 0x148a49bcaa1126d 0x4cc2434aa18c02 0x16542d68588890f 0x16dc2e945ad8466)) (q (w 0x2dae30b8b6a98f3 0xa5c30d81dd05b9 0x141c0d889d698f7 0x249c44749d78562) (w 0x31fe077838498fb 0x7e2640c2fb05d5 0x17ec28388e31812 0x302630f85490a8a))))))))) (q (q (q (q (q (q (q (q (w 0x320e0d1819d0cfd 0xb0c15e8bb918a1 0x15408c4bb9863a 0x163c24a864e990b) (w 0xc742f482bc990f 0x1d3c0d28bb9034a 0x2eea644c8131076 0xc943f54c8b863a)) (q (w 0x1ab407c4c8d90da 0x10e42934c8f8d36 0x324609983168a4f 0x8b41214c938c82) (w 0x20a631f8828992b 0x2cc24f0c63913c1 0x8d418a4c978336 0x326e048871c9933))) (q (q (w 0x46264ec1c91381 0x1b4c18f4c9f809e 0x1962651c6f91943 0x2c02652c65d04ba) (w 0x1dc1254b01854e 0x302e1ae8c0a994f 0x16545464ca98abe 0x4cc09e82470b3a)) (q (w 0xb1a655c22d0632 0x32be3df8cad854a 0xfae2ec83eb0ba5 0x2fba658c63d18e1) (w 0x1ce40b082931956 0x17fc6384cab8fc6 0x32d60cd82cc9967 0x32a65bcb9f0a32)))) (q (q (q (w 0x35453940cb81d2 0x2c6e06d8b1a94e7 0x46a65cc0dd0889 0x29344844cbb8152) (w 0x1a5a484c1330c82 0x2f6e64f811717b6 0x192a4ddc0531375 0x167c00b4cbd8bba)) (q (w 0x91c2ce87f2997f 0x32fe2cb8cbe8fe7 0x922660c62f120d 0x146265fc1b9197e) (w 0x91c121858b0336 0x275e0f589d69987 0x2c484807d08fd 0xc743ec447f8022))) (q (q (w 0x331e44988a2998b 0x33262f685df05b1 0x332e21580ef08a9 0x33363d9856110ad) (w 0x2c484847f0fe5 0x6640db89d70022 0xac4118850703ea 0x333e18e8b208333)) (q (w 0x8c444988a30331 0xc4c3fd41998022 0x242466387f299a3 0x11fc11880110016) (w 0x922663c9d7056a 0x4c3e981b71022 0x2424118847f197e 0x4e66380110016))))) (q (q (q (q (w 0xb5e16f85e305ad 0x2c4848595002d 0x228c12342df8022 0x5c414812f05be) (w 0x2c484823108fe 0x228c50e400b8022 0x11fc18c812f05bf 0x2e00580110462)) (q (w 0x288a23fc0df1491 0x1e8a408c94f04be 0x193a414c7d30ac2 0x5b43ca49098926) (w 0x28761e683cf078a 0x21044dcc6251371 0x15408c80e501de 0x10242058a1d0eee))) (q (q (w 0x27043e54a23880e 0x1fe4669c31d197f 0x20b4317864b1446 0x288e4268c750ada) (w 0x18f466ac61f1841 0x1734511885119af 0x28c0ff81f918ea 0x8c43f1884d0b16)) (q (w 0xb2c3e54231847e 0x192c66cc31d1447 0x18f430f866c99b7 0xb2a66ec4090816) (w 0x150416c87cb052a 0x28ac41e4cdf8c22 0xc943fc8675108a 0x18bc63a81d319be)))) (q (q (q (w 0x10142ec8cdd10a2 0x8c43d8856f0816 0x21342c5823f0476 0x69451142318fc6) (w 0x13cc3d885610a32 0x101c63a854503e2 0x288e20586270556 0x24cc155823f19b1)) (q (w 0x102451c88510b16 0x26fc1074cdd8816 0x1f2c0d280e5137f 0x1ddc17980550232) (w 0x33743fc8a1d0686 0x17342b7882d0f62 0x189c51185510ada 0x21242c582310556))) (q (q (w 0x21342cd823b047e 0x288e66c89328463 0xbe43e58a910f61 0x288c3fc834305e6) (w 0x102c1558a3910a2 0x29e266ec8490812 0x337e40683fb0882 0x338614f80e705b9)) (q (w 0x28743bb8cdf06ce 0x18bc2d3864907c2 0x69c0ee861b0e92 0x14e449d851715b2) (w 0x13d4297857b071e 0x214430d85511092 0x337e3d881dd1132 0x3bc21a86831645)))))) (q (q (q (q (q (w 0x28743bb811501ce 0x68415d835b08f6 0x145c1b089330c92 0xa5c2f8893b1316) (w 0x15e44e2882d0f96 0x2264428862f19be 0x13d4406874907f6 0x1f8c30d85511092)) (q (w 0x8ec2cd85cd19ba 0x214266fc58b047e 0x334c4998ce38cd2 0x337c3fc84090816) (w 0x8fc118858b0b9a 0x28e4277867699bf 0xec41668129061a 0x1f2c416835711ae))) (q (q (w 0x102c548898b0a2e 0x13d420384050812 0x21243d88557107a 0x28404c817e8253) (w 0x235c1d8806b09de 0x262c28b882d06ae 0x162c20384050aa6 0x4a441e884909ea)) (q (w 0x27a411f859b0b16 0x30ac3d841298476 0x24ec15d8a910236 0x24cc1a08a1d0eee) (w 0x19c442889c10f96 0x212466f89e90252 0x162c11f823b0b36 0x5d43ca41298462)))) (q (q (q (w 0x8ee2b78c748463 0x2a2a46bc6231841 0xa8c1634a8b85ea 0x2fca615c2f51843) (w 0x27a25f9c575038a 0x1f8a10cc21b0432 0xb7210dc84d03e2 0x21f43f189e98182)) (q (w 0x1be40d081a91472 0x18cc24a82bd057e 0x192c3278c0d0bd2 0x19bc3fc8845063a) (w 0xfec204840b0ce2 0x90a66fc80d0e92 0x24da672c19b027a 0x275c32c87030036))) (q (q (w 0xb0442683f70182 0x20343a48ce51276 0x124c24687b1050a 0xa5c3178649092a) (w 0x1e5409483190262 0xf3c2cd88490b16 0x1c0a673c3c5079a 0x275c41683b100c6)) (q (w 0x1474426855f06ae 0x101c202893b0a32 0x4c467384f719ca 0x150416e832b0632) (w 0x1ec41428129052e 0xf141e787950b9a 0xc743fc8675108a 0x212466f88511266))))) (q (q (q (q (w 0x14762c583cd0b36 0x13d42a9813d1985 0x275e0f8884d0632 0x1e544eb851d0fc5) (w 0xa1409483cf078a 0x166c42483cd0f62 0xa9448a451d83a6 0x1834308821a922b)) (q (w 0x1f2a10dc7b10a3a 0x86e3d8821b122a 0x214451183430ff1 0x10240fe81950cd2) (w 0x15bc10b82190146 0xa1420584050bb2 0x18bc46b88508433 0x337410c451d8c5a))) (q (q (w 0x17642b78217109a 0x162c202840b0436 0x8662cd87b1050a 0xc743fc82f90685) (w 0x86c61587ca8437 0x86e142851d0c96 0x102c3178a3910a1 0xc743e5451d8812)) (q (w 0x87c17c82f50ff2 0x1474325893b0336 0xa142c5821b0b9a 0x8ec426859b1092) (w 0xc1408d87768437 0x87c18e82bb0ff2 0x8642e682210092 0x32fc3d8819b050a)))) (q (q (q (w 0x4c438148d78336 0x20b44c5883c93af 0x24ec46b85d90af2 0xa142c584050816) (w 0x166c424823b109a 0x226246bc7b10432 0x110441e4a238ce2 0xa9418a4cdd9102)) (q (w 0x193c66e87cb19bf 0x162c325862d0a2e 0x8ec426855309ea 0x86c3f1859b1092) (w 0x4a410c88d70f62 0x86e18e89328433 0x8ee426898518e9 0x31d40e98b970419))) (q (q (w 0x13dc1f08b2c91af 0x11e45cb85190a3e 0x235c19b865d0cb6 0xc743e582a5101a) (w 0x1fe430586490c96 0x166c31788490ac2 0x235e426858b0432 0xa9446b8b971275)) (q (w 0x18bc325831d0f96 0x166c3fc88490b16 0x66c0d28cbe91af 0x7e265fc93b130b) (w 0x272c63a85071472 0x235c4288cbf109a 0x101c05184090816 0x166c42481ff0b16))))))) (q (q (q (q (q (q (w 0x24ec42448d78432 0x7e24c2c849130a 0x6943e58ad711f2 0x33760ff80a30336) (w 0x6542a285f30629 0x28c20581f9032e 0x65663a81ff080e 0x189c2a284f30a31)) (q (w 0x213463a8cdd032a 0x21242b088d7130a 0x162c203840b0b36 0x2702094c2190252) (w 0x32fc42641958336 0x28ac1188844832f 0x20f41e683cf078a 0x2142118c58b0c5e))) (q (q (w 0x4a42e682311132 0x20b4513883c8463 0x154449d884d0ada 0x102c3058ce29133) (w 0xa9466d48d78812 0x66c66b88510c5e 0x6943e581971132 0x4a42e6858b1132)) (q (w 0x86411887f91092 0x40c5b441298b36 0x175a0cbc2fb0c52 0xb9a10cc6750512) (w 0x175c1a0811501ca 0x28c202840b0512 0x3740ff87f90252 0x72438140a3907a)))) (q (q (q (w 0xbcc16681b70463 0x102462c80a30f96 0x1fe450e8777080e 0x29ec56a89528147) (w 0x254a4c2c74907f6 0x1b32513c74907f6 0x15b437e884d0b46 0x125402a882d082a)) (q (w 0x136c26e8119091a 0x20341fd8a2701da 0x320c1094a27895e 0xcbc26e86d7015a) (w 0x1d245138081009e 0x34c2578551101a 0x33046238ca5130a 0x12bc56387cb0a3a))) (q (q (w 0x21043078a2310a2 0x1ddc37188450146 0x28e3fc82cf143a 0x21340e980e51371) (w 0x102c44782d905b6 0x8c2371c4070812 0xc5c4e087950262 0x102c2a785fb0a0e)) (q (w 0x101c1e683cf078a 0x2d0c41e4231854a 0x214411886251082 0x31fc4dd42319446) (w 0x21f43408bdb0dda 0x15460780d90dea 0x75c406874907f6 0x26164d381db03ba))))) (q (q (q (q (w 0x1e544c2816d0eed 0x212441682310f96 0x77442685670ada 0xf341e2855103a6) (w 0x1fe405187e3079e 0x2616226853a8463 0x32b24dcca1d0ff1 0x8c08b4a1d8602)) (q (w 0x30945e98b57041e 0xb5c64f832b065a 0x20343a483fb05ba 0x2b4453d8b14822f) (w 0x289e3a483fb0046 0x212402a85731059 0xfec4d4819f162e 0x3ac2a8880d0e92))) (q (q (w 0x16044994b1781ce 0xaec34186c71646 0x124c3e5819d1906 0x137c4e0848d092a) (w 0x29ec0278b1f015a 0xfec0cd8a27162e 0x39c075880d0e92 0x18bc08b82d10656)) (q (w 0x15443fc8a2310a2 0x8340278b148d8f 0xfec19586c7041e 0x18bc08b80eb0e92) (w 0x1fe43088a2310a2 0x1ddc05187e30aa2 0x2e5c10746c79372 0x154440683fb17a6)))) (q (q (q (w 0x20b2513c29501d6 0x2134108856d00aa 0x1f2c51385a704aa 0x1b1c32d86e30a82) (w 0x26e43bb81171082 0x184451188510c5e 0x15443fc80a30fc6 0x26e43bb811701de)) (q (w 0x288c428862f0462 0x1f8c30887f90aa2 0x86442240a38146 0x4a4202840b0146) (w 0x27143e540a38ff2 0x25fc47282bb0336 0x45e2498b3f06ba 0x329a10cc1bd1389))) (q (q (w 0x45c41e4231837e 0x211431787b10ff2 0x175c338867510a2 0xa3c424884d105a) (w 0x1ec42ba856f0af2 0x101420587f90146 0xbdc16340a38252 0x275c18c4117854a)) (q (w 0x1b1e11b81b70392 0xf1415287950596 0xb5a371c3cf079a 0x1b8c2eb49b983ba) (w 0x101420586510cee 0x135405183350252 0xb2c0ee8ad28dc7 0xa9466a87e3109a)))))) (q (q (q (q (q (w 0x1024205863d1472 0x271414287b0938b 0x173e2a8826b0b9e 0x124c4e2c35d13cd) (w 0x288e0de8cd293af 0x91403b8c6f101d 0x1d3405080990496 0x314c11e831a944f)) (q (w 0x6dc0e487030262 0x1e544a582a5144e 0xf341e783c50c7a 0x14ec22784da9297) (w 0x193449185e505ba 0x21442e7894a944f 0x173e09484d50dc6 0x102c371c66f0cd1))) (q (q (w 0x9ac19f494b8812 0x20b45bf884c95a7 0x163442485730ace 0x2c562a885810afe) (w 0x182c46b866f10a1 0x175c276814491af 0x10142058237047a 0x1c0c09883190252)) (q (w 0x2b04381c1c9036e 0xb1c17b82f5066a 0xf3c1e287950546 0x173c42280a3079a) (w 0x2c8e192833a962f 0x20b25edc94b10a2 0x1ec425d85791746 0x9bc05680a90e1a)))) (q (q (q (w 0x95459688b70d0a 0x214432e865b0afe 0x102c13585d70cde 0x20343a483fb080a) (w 0x211446b85510252 0x7743604ba3867a 0x15fc59682d70cf6 0x214432e865b029a)) (q (w 0xcf413585d70cde 0x102c5d1808b0102 0x4a440683fb080a 0x1972360c84511ae) (w 0x175c3378851096e 0x1014205833d04d6 0x26e42d444b78252 0x24422f871d01ca))) (q (q (w 0x1ec4186826f08d6 0x12d412a88411446 0x19bc428865d0cb6 0x1024205826b0bae) (w 0x1d2420383fb080a 0x12dc1e083350252 0x1f8c5ed82a5058e 0x173c42288d7162e)) (q (w 0x29a42a744b78146 0x28c25b833c9447 0x29a60e589c0896f 0x192425b858f0d81) (w 0x2c5c3f18a691092 0x226225bc0a30b9e 0x29a44248647032a 0x211458b87e317b6))))) (q (q (q (q (w 0x2142360c0a30b9e 0x214244cc62f1296 0x102420583250dc6 0x1b0444c84b68dc7) (w 0x211458b87e30dc6 0x214225bc0a30b9e 0xcea2e7c94b13ba 0x15e441646c1863a)) (q (w 0x77422a87b106fe 0x21344208a2705aa 0x1b04336861f0c42 0x179c28e88510fc6) (w 0x102c32689dd0c5a 0xc742e788450812 0x1774326451d8aa2 0x20f228ec31d0a3a))) (q (q (w 0x1f2c422851d0926 0x12ea2e7c0a3096e 0x2c5432d86590652 0x1dda371c6f30afe) (w 0x20f406e879502de 0x1dde1e683cf078a 0x18bc40683fb0dc5 0x316442043fb8e16)) (q (w 0x1dc416837f101e 0x91412585790a76 0x6942d487b103c6 0x16443ca8ca50cb2) (w 0x1af41fd83c108f2 0x66c00287130e32 0x17b414c829b1492 0xf143bb82bf0586)))) (q (q (q (w 0x28404c83cf0812 0x1d343a48407079a 0x13542a88129101a 0x18bc5ed87e315a6) (w 0x252c428821b07ca 0x27d44244099863a 0x20f2050c1a90346 0x26405082c301be)) (q (w 0xc7428e85cf11ae 0x26605184b70f96 0x19da050c62912f9 0x102420582891472) (w 0xf0607d82ec8147 0xfee204840b146d 0x27ac424819b18c5 0xfee18e83fb09c2))) (q (q (w 0x2e5c2b0895b0475 0x9ac1528a691092 0xfec3e582850f62 0xa143fc86770f62) (w 0x174405187e30512 0x4a4202840b0baa 0x5bc3ca40a38132 0x28c1e683cf078a)) (q (w 0xa943818cd88147 0xf1418e87cb0f2a 0x19d43fc83cd079e 0x101420580990ba2) (w 0x1fe4135833f0252 0x2642ea85d10cea 0x8ee09484050816 0x1b1c336830d1369)))))))) (q (q (q (q (q (q (q (w 0x1f2c31e87951472 0x1fe433b833f063a 0xf142058289050a 0x9ac1e683cf0812) (w 0x2642e885d50476 0x28c20584050252 0x28e07284568133 0x62a094c19303f1)) (q (w 0x1a4402c423b89f2 0xf3664186f2878b 0xf3e1748c5f11b5 0x5121fdc2590419) (w 0xaac4ba440580ee 0x25ba204c629080f 0xaac176440b86ba 0x147635580f8896f))) (q (q (w 0xf7626d83dd09b9 0x1b22e7c2050231 0x10dc2434691816a 0x141431f85ac8d8f) (w 0x16b618e878a8a0b 0x1b8e3c4861d0f31 0xeca381c92f08c1 0x200a031c06306de)) (q (w 0x26443c43b3863a 0x29604c80a48e17 0x2242389c0991241 0x26444d47498132) (w 0xa4e04c82928e9b 0x228a3bbc099138d 0x26450447b18132 0x1f8e04c89028f97)))) (q (q (q (w 0x5a344c0990d11 0x26413b40178132 0x1fe604c8a6c84ef 0x52406c09914a5) (w 0x26400640158132 0x20b604c8904801b 0x2fba41ec0991289 0x26460148418132)) (q (w 0x212604c8b94908b 0x30ca13dc09904f5 0x264146484d8132 0x214604c894e851b) (w 0x23523f9c0990fe5 0x2640cc48798132 0x224604c8cc68333 0xb7a009c0990025))) (q (q (w 0x26440842df8132 0x2e04c800a9023 0x12fa04cc58b0a49 0x117225fc4df08f2) (w 0x16cc2a3415d82ba 0x7e60c681f89133 0x26244dc1d311b5 0x52c08c40998336)) (q (w 0x1ecc64488569147 0x2154205886491ab 0x3744ef440b8bc2 0x2352481c7fb11af) (w 0x319c42d48d598ce 0x182c40288690c16 0x3744e182be920b 0x248630585e310b6))))) (q (q (q (q (w 0x32f40cd858b1329 0x15b44e54945857a 0x25162f189449297 0x253e5dc8bf718a1) (w 0x25d6429838713b1 0x9ac2cd8b5b073d 0x20bc2b28055067e 0x16cc2b3897506fa)) (q (w 0xc74510885913b2 0x183c30689210bc6 0x319c3d948d591aa 0x2eac3fd48d591aa) (w 0xafa46ac5e111aa 0x25f606e8975863a 0x178c46a88550ffe 0x16cc2b685d091ab))) (q (q (w 0xe244ec8860936b 0x272e3078852938f 0x13c24fac88710bd 0x272c26284691742) (w 0xc742ee866f083e 0x178c4e389f49397 0x19a24fac60f0c1a 0x19bc30688590b66)) (q (w 0x221c42b4a09898a 0x272c50489f4910f 0x272e46a8921063a 0x272a4fac049075d) (w 0x2bc24e5c5e312fa 0x200c3fe8a098b66 0x183446a89211396 0x16cc5f448d58c1e)))) (q (q (q (w 0x1e9c4be87b29397 0x302246ac5e311aa 0x19c41c385b30ada 0x289e305885a92fb) (w 0x5400b800d0e45 0x19c42d988e294a7 0x29b643387e911c7 0x1362569c8e30a85)) (q (w 0x238c46a4af1882a 0x184446a8cab162b 0x28544204b17944e 0x2c5c3f68c710556) (w 0x183446a860b0c12 0x1e2258bca270c22 0x2c5c5138611162a 0x2c563068b170f3e))) (q (q (w 0x2c5e2b285611069 0x289e513863d1629 0x182c2f089af10d1 0x17844d74b1581ba) (w 0x18443068a6d16b7 0x2c5431e8b1501ba 0x62513c8d5144e 0x29b600a800d002e)) (q (w 0x3400a80170e49 0x2e565698860962b 0x235430581750f41 0x24445ca4ba1944e) (w 0x2e84307860d0ce6 0x2e8431e88d5144e 0x289e31e891091ab 0x31825cac2af182d)))))) (q (q (q (q (q (w 0x19ac0f8860905f2 0x24164c7890511aa 0x5140aa80b102fd 0x277e18e89de8163) (w 0xbc25d0c1ed0149 0x4cc5364ba38556 0x116e22d8a389757 0x15bc2d985491746)) (q (w 0x253e18e894e9773 0x2f6e2b584ff1131 0x7c42a58c3b1729 0x17fc4714bef8c06) (w 0x7c417c82e91807 0xaf404c864a982f 0x1e2204cc5dd0bc6 0x183c4304c259956))) (q (q (w 0x1146304c338c1a 0x1fea426c2f9109a 0x3745ad4c5f863a 0x235c3f24b5b98be) (w 0x215a63acb5b0c22 0x364069894f17b6 0x20ec409874f13be 0x18240f8890311ae)) (q (w 0x2d6c48288d50bba 0x235c42c490398ea 0x235e3068b5b1206 0x151c41984ff0815) (w 0x7c42b785b30a9a 0x235c433885d0fd2 0x183448288d50c12 0x3092205c6110c1e)))) (q (q (q (w 0x2354482840b182e 0x1c8a2a6c6110c12 0x1e7a46bc00f000e 0x102c2a687ed109a) (w 0x2354304860d0c22 0x153618e87fc8817 0x16f4385484d8c1e 0x28542d684c50cda)) (q (w 0x270c31e884d0556 0x2136205860b0c12 0x213642686111989 0x2136426860d0765) (w 0x1522481ca1f17d1 0x151a482c56f0b66 0x214a3e2c54f0f8a 0x253e30785e31442))) (q (q (w 0x253c481c56f1205 0x16cc30488d50816 0x213449088d503e2 0x240e2d989029243) (w 0x24843088a210fc9 0x2162490c84d0bc6 0x2134490860d1442 0x284c333484d8bc6)) (q (w 0x43a490c1f105f2 0x248446d82e90992 0x1d22087c1f105f2 0x9ec3d04749987a) (w 0x263c20586750ec6 0x9ee30588d5109a 0x19cc304810f0a85 0x24840ba8788821f))))) (q (q (q (q (w 0x18240878673098a 0x9ec30888d50222 0x1d22087c84d0816 0x199c38385ff11ae) (w 0x30cc3f684c505f2 0x184413d8673021e 0x2354205884d0c1a 0x5ac389410f8c12)) (q (w 0xd742b1851a84f7 0x15fc596440b8bbe 0x174c27285d48e93 0x213602f812a89cb) (w 0x235617e81f111b5 0x17862f0835d0885 0x146a033c0670149 0x35c58c48d78bbe))) (q (q (w 0x178c15f82bd0046 0x168425386689243 0x23f60f488fc929f 0x17824efcc3f0fc5) (w 0x343b84a138926 0x2c6631e827a943f 0x180c2dec5bd0f89 0x7c417e89df014a)) (q (w 0x21de416887696b7 0x296a5edc5dd167d 0x5c38d4a5b8466 0x2925f4c00d002a) (w 0x543b84c1782d6 0x1b1e26586c6987b 0x102a5efc56f17bd 0x594052440b834a)))) (q (q (q (w 0x7342954c3f82ee 0x31d631e8b6c8a57 0xa32232c63908c9 0x3fc478428d83e2) (w 0x322634f839e98ff 0x13fc30589c30131 0x270c15e4cab8ace 0x182c43685e3034a)) (q (w 0x32f446a87bc997b 0x183c431898f0206 0x32ac305810f0f06 0x32f608188d49957) (w 0x182465582fb16d1 0x183c431898f0206 0x32ae305810f0f06 0x16cc4ec845b16d1))) (q (q (w 0x183c3bd8cab0c12 0xc3c08786110ed6 0xaf222dc1ff056a 0x161c08785e31892) (w 0x116e0ff810f08b6 0x2f6a2c3cc5f1289 0x32fe307885d0a9a 0x2f6a4a2c31d1289)) (q (w 0x2c62663c7e9198a 0x16b4669c2ab142a 0x18443ec860b19ab 0x1ffc59f8cab08b6) (w 0x161e2ee8587128a 0x217c0d2831d0579 0x25162c3860f0bc6 0x221a5cdcb9b1295))))))) (q (q (q (q (q (q (w 0x161c18e88878bc6 0x20cc5a08b9a99af 0x21940d288d706ba 0x4bc05248d794ba) (w 0xc745ed88d69683 0x116c0ff8cab0c1e 0x331c66b89450b0e 0x1f6246bc61119ae)) (q (w 0x20040d282bd19aa 0x182c2f1858711ae 0x161e22d8cab0c22 0x183c46bc16f0f31) (w 0x232c2fe89ca928b 0x251426281031197 0x18ec00b49459956 0x5bc3c44b9b8c72))) (q (q (w 0x116c2c38945198f 0x32fc429445b8c22 0x271c42f45878c1e 0x11bc42988310816) (w 0x1834087877b0b0e 0x161e22d8cab0c1e 0x11b442a840b1065 0x102e087877d10ca)) (q (w 0x16cc4ec84591471 0x116622d85871956 0xe141cd892b082d 0x1b9c37e83e50882) (w 0xafc490864b0c9a 0x1fa45ed87e4870b 0x116618e861108b2 0x11642058bdb110d)))) (q (q (q (w 0x102e2c3845b063a 0x1db43ec8cd30f15 0x1844305810f0816 0x31241c2440b9956) (w 0x1c9c3bc87730aca 0x135423584690ede 0x178c22d85870816 0x183c306810f0bba)) (q (w 0x3400b8c3c870b 0x1844471876a8817 0x11660878cab070a 0x116622c863d1955) (w 0x18f41c28ad31955 0x300c640445b9956 0x182422d81030b0f 0x116622c83851956))) (q (q (w 0x11641c286111849 0x2a342658946870b 0x26cc2dc83b507ce 0x11b41c3806b0ae2) (w 0x2d6c032887688b3 0x182446a8a0301fe 0xe143da82fd1956 0x116e087860f0ef6)) (q (w 0xe1418e8bdb0f65 0x17742c387a68bbb 0x18243b387b70206 0x116c1c28cab021e) (w 0x32ac3048bb88b0f 0x161e2c381f108b6 0x1e9427f856b0131 0x18442c38cc5070a))))) (q (q (q (q (w 0x1f7c50987e48133 0x1dac1c287a508b2 0x18246558543021e 0x177630885870fd2) (w 0x1faa2f1c13101a1 0x18442c385dd0132 0xa3c2b78c448133 0x116404c86710b66)) (q (w 0x161c2a1876b0f4a 0x32ac308810f0c12 0x11ac4654099870a 0x1d9c3da8103098a) (w 0xe14655860f021e 0x7c448143858132 0x32ac04c838508b6 0x28242a143858c12))) (q (q (w 0x2666558099070a 0x2e8c1c2c22d03f5 0x182431e8a4516de 0x43c3c081030cd6) (w 0x26461986110fda 0x1ac09544598c1a 0x1fb4203845888b7 0x30cc08787810c22)) (q (w 0x26604c860d0c12 0xae01580330761 0x10e4084870301a1 0x24bc62c410f855e) (w 0x101e21c810901a2 0xbc222cc12705d5 0xd22a1c62703ee 0xfdc32c458786e6)))) (q (q (q (w 0x189c17545dd994a 0x1a8633c86a08cd7 0x11c408182ab0cd5 0x1c0e1af84428cd7) (w 0x221e1ae8a0b12fd 0x29fc27b84f91511 0x6941ae851b110e 0x238e18e87a29197)) (q (w 0x3062335c1270cd5 0x37c16149038c4e 0x24be596833c9243 0x123424a857f0bb9) (w 0x19fa4a3c933128b 0x15fc1fb49b3833e 0x1e5a4e3c48d092a 0x16b43d08a099642))) (q (q (w 0xf6c5b24a138f0e 0x136431a86370706 0x12bc4838c4d131a 0xfc4f187529513) (w 0x313440b4ad38076 0xffc5414b5b8692 0x2d962578b929507 0x2e9407a80c7057d)) (q (w 0x2e96194833a818f 0x277410d89c7188d 0x204c3d984af163a 0xaf24e3cb2110a6) (w 0xf3606b83e3079a 0x248c32786310c66 0x124c59f89d513ce 0x209c42787bd10b6)))))) (q (q (q (q (q (w 0x14bc18e89c70ec2 0x17c24e3c66b08da 0x241c2c28329171e 0x1b325c7c635169e) (w 0x2ee626d83dd0916 0x1b9c37686af171e 0x10ac5b28ae10706 0x1f5c3e787cd095e)) (q (w 0x11b44e387c30f92 0xb3c088866b071e 0xc743e8466b8a5e 0x40c1558458938f) (w 0x1aac06389e288b3 0x9bc1948a931506 0x21741c7833f0676 0xb3c088845908e2))) (q (q (w 0x1d5c42186270a5e 0x271c3e887b7163a 0x19ae335885510d2 0x176c32d82590b89) (w 0x1bbc2b385a50ba2 0x162c255840d081e 0x124c5158ca509be 0x200427f86770c5e)) (q (w 0x1fc439d87f71196 0x1ffc3fa8565100a 0x137c2bf8a848b8b 0x124c51589d10cb6) (w 0x1b6419789c78c5e 0x1fdc16785c50d36 0x1f0440287f10e76 0x19ac3ff87a70fea)))) (q (q (q (w 0x20142598bd48b8b 0x137a542c66b0ffe 0x2a142e284130926 0x104e33587ff0fea) (w 0x241c652814b065d 0x1bb45dc86db0c6a 0x2d9457083830dce 0xe3c23687fd095e)) (q (w 0x1fdc29782cf0826 0x19ac3ff88050fe2 0x2532197c66b0ff6 0xafc15e81a3033a) (w 0x3182209c5ef0866 0xcbc17e81f10c4e 0xba430187c4865f 0x7c431386590b42))) (q (q (w 0x16ec25b45c5895e 0x7c431385c50bce 0xcba25bc7fd095e 0x394570432f822e) (w 0x19ae2578ae08b77 0x1b6e0dd81cf0ea1 0xe1617883850629 0xc523e2c7b10495)) (q (w 0x19a0c9c2f10326 0x9bc54740678082 0x2a1619e83dd09ba 0x2e3e46d82630629) (w 0x2a14136837f07ed 0x2ee61ff833d07ba 0x241c32f86350c6e 0x30661a484af1807))))) (q (q (q (q (w 0x30ce01d803f08ad 0x1e7c61ec37f0f21 0x64e0c98384988b 0x1162630cae10f99) (w 0xf3432744598c52 0x17a43188633131a 0x218c59f849313aa 0x333c413884f1386)) (q (w 0x1aa406343cd95a6 0x32ae2d180c78d9a 0x2d3c24a848d08a6 0x27742578413174a) (w 0x20ec4098c5f0c5e 0x1142209c85910a6 0xd241a58817095e 0xb3c0888412997f))) (q (q (w 0x33161978459079a 0x33143a984af1865 0x11641e6885b08b2 0x238c59087b2879b) (w 0xf361e687bd198b 0xd640618b29116d 0x26bc221801b01c2 0x1a5c214873f0d46)) (q (w 0x12ac259846718b2 0x315c00584db094e 0x1f341c587c70926 0x444314810308da) (w 0x30c43e487c30e66 0x1f32594c7d50c5e 0x2ca43e78cd39686 0x284c19783cd0fae)))) (q (q (q (w 0x24b41948caa879b 0x123c31789d10cb2 0x2482509c31d13ba 0x17c429c8a490402) (w 0x2a4c45b84fb067e 0x2c34618833b0ab6 0x284c25c833b0cae 0x206c167842b091e)) (q (w 0xc7432589dd07ca 0x217442187570c5e 0x219c088845910aa 0xf343e888690f6e) (w 0x1c60b4201865e 0x17f43a888971486 0x136c253846718b2 0x11b43fd838b0926))) (q (q (w 0x2c15586290206 0x124c3fd43cd8f16 0x11663fe84af09b6 0x80440287ff079a) (w 0x98c52a4201865e 0xaac18a82e9079b 0x284e1d98b209243 0x80252ac59b0f89)) (q (w 0x18a44b94201822e 0x28423849738206 0x29f2594c20105fa 0x32ae32d8c310b46) (w 0x236a594c2ab1651 0x21825d0ca031742 0xabc2034cd58cd6 0x28262d68a08880f)))))))))) (q (q (q (w 0x25ce233860512e5 0x237460bc15f182d 0x5ac5d04cd785fa 0x80466cc2fd02be) (w 0x3376667878699b7 0x336a671cccf0f9d 0x337467184af0b76 0x23022ddcb2908da)) (q (w 0x23744748b2982d6 0x16ec100879705fa 0x315445b41218242 0x2e9424a848d0b46) (w 0xc744ee8c471862 0x20fc3a988310c5e 0xafc35280e28b77 0x168c18e8bc3057a))) (w 0x179c21983ff0cb2 0x16ec22984570bde 0xe3997e 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14942159955973048942596),(5,1335453),(6,128657491853445),(9,127004533039204),(10,128657491853459),(11,128657491853475),(12,1008895386771816544),(21,8560226109437932511365),(22,125358017388681),(43,9740061028098951421956),(44,9740205143287027277828),(45,9740205152083120300036),(49,574474001664461018863875989637),(51,905319193217540233),(54,756688309946753156),(55,4706014259377751952948559950749830),(72,14942214005766452543494),(76,974901),(80,968375087236792473),(81,680108421227929670),(82,95668115996806),(87,46733808001044),(88,67707963330589116440182935),(99,144294678971646624732332548403913621176343),(101,26297162067840549613895699),(113,2386451983240201439378830946597498303797198870),(122,10256632915856673923090),(123,10256777031044749778962),(124,10256777044239291965458),(133,968375087236792479),(134,819742003801809042),(135,76775866352538295909933203),(139,12282405017),(144,345764107577313764805725740126869222334529),(148,819750801170038951),(172,117658147291287),(174,4990007617582793537179848369430674),(201,75566940559927120074440854),(202,1482789),(203,118210453495961),(204,127005875265693),(218,74357461333478982599090322),(241,10846928735012546469922),(242,10847144907794660253730),(243,10847144912193109426215),(252,819750800968704165),(253,1035923583082487970),(254,1035927981531652258),(256,628941247809623318617528672374),(268,12953493673),(269,69826236653621),(280,1062946280425365637),(285,3726467505962992566307),(304,77380624464303882124443856),(315,869292046271357062),(317,1126000522693910662),(318,9445881511201578803369),(323,17114218650),(326,609136321915757308587025834118),(329,106114751643782),(336,14646958017495987142674),(363,34088551759894),(367,923331392703660166),(371,828762948428431510),(375,2048768509300306193827614299308036),(393,121501739647029),(396,1392794),(407,628943363688174656190011351158),(418,89070240825411),(423,887298196832829572),(424,109412279795844),(425,950348591616016516),(426,1022406185653944452),(432,3837377684774920298501),(435,207996898847158477818741964804),(436,11953940561512800755716),(437,11953940565911115702276),(442,125358017413317),(443,112163609419908),(444,125357748953220),(445,125358017388676),(448,179226167279687),(449,179227241021511),(450,619044377066922967649819574422),(452,14362935495),(453,15436677319),(454,15436792007),(456,292183169190877664491053064261),(473,1035933474257084469),(480,74355727132375418844422291),(481,14942340130748496445506),(482,14647039066893768007684),(483,923326993851793540),(486,126455314186407),(487,6789226075724600008856),(488,986377388634980484),(489,1058434982672908420),(491,128657491853447),(494,6510329933),(501,1153052362061488304),(506,9076770979996205891679),(507,33551602663466231138893870),(509,3837206520499544596516),(514,120956816408709),(515,9371954913971772252307),(516,118209782292633),(517,1053962173263577112),(521,21011472477725933909132458259864793886335787270150),(522,1513254010118275088),(523,1513262256791060496),(531,1008921229187940496),(538,14647120165776485146642),(556,963875881897173056),(557,7969898764534040174742),(559,999917878962077846),(562,1153061708850094311),(575,119989023840511192100675590),(576,414377898519330841),(577,140753461944465),(579,999920078253867165),(588,262472305979671137239970709570),(592,15034196124),(594,140203706269911),(603,38385799289369219713125961222299852864),(605,12913153249393756520478),(606,12913288357932669026334),(607,105785658232688024023072798),(616,1008928926708973726),(617,1144037465621479582),(624,454896551404675113),(626,8781713156156256149680),(628,77378373718302819108585624),(629,8781713156156256133296),(640,129208187396260),(642,1925351),(647,1044961020786016365),(649,140754602934447),(654,14647102133782165250066),(659,9076798002144061104275),(661,1062975421309026437),(671,128106528039079),(672,531458844581601318),(673,1040432131183337622),(676,1071984270166769830),(678,963875879145414709),(707,8449532113851935424645),(724,1648378493627318318),(725,1648386740300103726),(726,105563585749045),(732,1148547113166889158),(734,631423777496863933121885970598),(735,1144045712696983726),(738,38385799269561876336406985169624113239),(740,15369412786),(743,220698924346974230),(750,2576168112700570624422408457125954),(752,535983887169003593),(753,945853788819996819),(815,69826371108926),(816,382843355748802580),(820,140754603065566),(821,572010484829167638),(828,14351864145614343290884),(829,14352044320389790793794),(830,14499438098204019703812),(831,14647012050793696116740),(832,1582191373794258791636246970105860),(833,14794586003383372529668),(834,14794766178158820032578),(835,14610172612439680614406),(836,1148541614870241414),(837,15089787958356128956422),(840,92369178402948),(841,3350793),(842,14351918195407746891782),(843,14462598659850004201478),(844,14499384064906310729746),(845,14794640053176776130566),(846,14757800630218742456338),(847,3763523139640452431888),(848,10219793473103403728900),(849,3219733),(850,3252501),(853,3252503),(855,3350807),(857,3252517),(860,3252519),(861,3285287),(864,4362584117),(867,1148538865957134493),(868,3219773),(869,3219781),(870,14499618272979467206722),(873,3350845),(877,8449473576404306247744),(878,89070240825351),(880,3252551),(881,117659959263351),(884,3285357),(885,3285319),(887,32947139744651717431099458),(888,16778674339),(889,14610298737421724516418),(890,30238650343432),(891,89070240825423),(892,15053020595190753755202),(897,414377900465790981),(898,900808995714924616),(899,1107986675685204131),(901,123706736353414),(903,756693807639068712),(905,1126000522693836934),(906,1144003375592931454),(909,1026909785281298532),(912,89070912028804),(913,1035916984536039526),(914,963859390498111574),(918,89070240825428),(927,810737003167514676),(929,126456052408487),(932,33551713343930673396203569),(934,123706736320646),(936,864780198695960640),(952,729666712316706840),(955,628947897159993720095179522198),(967,819744202422255670),(970,128657491853468),(981,423386199433338905),(984,11879563398),(989,126457260343401),(994,1062939682617262214),(997,828762948428349584),(1006,981896881839104064),(1009,74355690216364324613652614),(1017,8043591160838724321420),(1020,609137229680181815514833797252),(1028,148380726074083323128878091581093799051268),(1030,14631403667),(1031,6309498122223804792964),(1032,74355690216368722794455174),(1034,128657491853396),(1036,119860459036756),(1038,986377389238960260),(1040,531458844581601302),(1042,1026913084486623269),(1044,1026919682362122292),(1046,97318121750662),(1054,69822587350213885338714246),(1056,106114550308998),(1058,69823435900436328175698054),(1060,5152341173534668555019712390946966),(1062,7969822195092963901573),(1064,97318457270406),(1080,423386197889835030),(1081,436896996973273119),(1082,4058752127206357917737),(1083,69822255308815611099938950),(1084,869292046204256390),(1085,23575861470592067547824134),(1086,15089733908562725355524),(1087,2150158270771006118228631549427716),(1088,32989040254996),(1089,9224480046622621188243),(1090,1062946280089821329),(1091,3837377681477190885412),(1092,127558718603428),(1093,127558718603445),(1094,90713736257586),(1095,463904850171019305),(1096,127004533039157),(1097,11409809565),(1098,4058752127205888016406),(1099,137450900152477),(1100,9408947490659057287334),(1101,101167351906343),(1102,1031425481885761705),(1103,12349513897),(1104,9445881510651823202480),(1105,34636696854536),(1106,1125997774787289235),(1107,35667370430758769427669033),(1108,1004372544080232558),(1109,69825498677335),(1110,100065961246871),(1111,9076870067985375895718),(1112,463901001410486308),(1113,12349513875),(1114,945853788618645527),(1115,2150158270771006118235229424582662),(1116,1004422574141300882),(1117,8449514108801221181593),(1118,833265447134036008),(1119,1049449226176331828),(1120,95668115996756),(1121,8560302678878136615048),(1122,1044928033423917192),(1123,8449514106052442112136),(1124,8523364146487569604777),(1125,17282012708759935339513769215345893382),(1126,8707908161613006905520),(1127,125909182521537),(1128,47834460618772),(1129,125906430894243),(1130,1040432130579177622),(1131,123709420675158),(1132,8560158545546373832840),(1133,101167352037526),(1134,828762948495548566),(1135,30240126828564),(1136,574469467638996418572978274436),(1137,810740296265998376),(1138,56631627382820),(1139,2023578),(1140,828762947421708438),(1141,53332018692116),(1142,1153061709118619879),(1143,70126220757662197494259848),(1144,1148519072331612310),(1145,1044936279962452104),(1146,1044936280767799432),(1147,12349513891),(1148,1482915),(1149,1062977070912282820),(1150,70126146975197199200444552),(1151,29620711947609596695445539),(1152,125906430795912),(1153,1040432681274597526),(1154,1148544911861424294),(1155,572024229395619902),(1156,59380138156092),(1157,35738154573833),(1158,53332018757652),(1159,9261373532570816012438),(1160,1153061709118447831),(1161,17114218666),(1162,1482921),(1163,414377898989232153),(1164,8523395679382683590806),(1165,127558718357668),(1166,127558718357673),(1167,16778674351),(1168,9224480048819295674536),(1169,6174507059),(1170,86321931223104),(1171,69825297104947),(1172,3726625148993857298457),(1173,468414498119122961),(1174,531476438915391510),(1175,274854729019115365489818738750),(1176,499958389490360388),(1177,8523710524),(1178,1148553160883396786),(1179,11602029752402043787644045980056605914803732529156),(1180,1744450650320982405170890815881220),(1181,59380540940324),(1182,15100600344),(1183,131403519082630),(1184,1153061707910537414),(1185,129208187396292),(1186,21103969179244585970833338045695762498),(1187,21103969179244585712556401366290415676),(1188,3837377677628765667349),(1189,1148544913740734662),(1190,207993875130454222513822023684),(1191,140754602025055),(1192,122607426191494),(1193,193137991266166129909121024006),(1194,311984466277931287501548421126),(1195,16778715290),(1196,382838957232390169),(1197,3800484172986323378212),(1198,486445941139144740),(1199,64874877435911),(1200,1040457422434017446),(1201,1153052361323290800),(1202,8560320698774203957381),(1203,1062962223813787805),(1204,9445795929614049476777),(1205,55617081717386495296479383),(1206,382835108740366361),(1207,382851052867067929),(1208,8707903660214080315556),(1209,609133602644387472207548457110),(1210,35737685082132),(1211,14832853170),(1212,9445881507354093740233),(1213,40134926082068),(1214,9408879927316784357544),(1215,454914145604149268),(1216,454911396825079828),(1217,3837377677627759034388),(1218,292185285143130405016711774231),(1219,7969961829224420925593),(1220,9261238420732495978649),(1221,486445391383535689),(1222,50583374045252),(1223,17047142519),(1224,9076870068535266394183),(1225,3726571092053158297625),(1226,129757876101284),(1227,125909249663177),(1228,50583374045204),(1229,9076838516946374115497),(1230,1062962223411134621),(1231,4353927054535982620742),(1232,4353895527688249614374),(1233,391847256133091353),(1234,414377898519330836),(1235,454893802491289620),(1236,1582191373794443236556237485244420),(1237,67626139820052),(1238,382846104058011673),(1239,53332018872340),(1240,255045572327589054522597621764),(1241,982954919004692093313122091012),(1242,9445881513402145833161),(1243,46732801155080),(1244,463904850170945558),(1245,3837359656632314044433),(1246,531454996156563478),(1247,609121814252370951897174278152),(1248,1482916),(1249,1144019866924589109),(1250,454914145604149308),(1251,2576158202832620894532526059929606),(1252,869295345141883030),(1253,1148555359436939479),(1254,70125113957525223174881433),(1255,3252549),(1256,69826907979838),(1257,531478088451285062),(1258,50581561843732),(1259,454916894383218748),(1260,140203236565190),(1261,9076798002144061571095),(1262,8523579452),(1263,74355727132375419045748880),(1264,140754603131115),(1265,531472590490353686),(1266,67626139820100),(1267,50583239688252),(1268,4353679326865300561939),(1269,32989040255012),(1270,463904850171043881),(1271,4685803660271455836545386384670838),(1272,1925298),(1273,382838957366747161),(1274,7969930299079227113481),(1275,1433754),(1276,1148555360443678945),(1277,1925303),(1278,292185285143130409415026720791),(1279,35666521781434042695475239),(1280,311984466314865308045613858822),(1281,12349530247),(1282,8523395679932774949014),(1283,9408902454662783312048),(1284,864776898885722165),(1285,31435797966661147397750805),(1286,129204026114188),(1287,8191327264457341984921),(1288,2576128491667288936085706539925510),(1289,69520318749578716292751413),(1290,100617260425342),(1291,3984965149811403948052),(1292,8523710556),(1293,486445941139071012),(1294,12953493657),(1295,70730204146695338711990296),(1296,382838957232504857),(1297,609138438938069845619039060134),(1298,436895896656183316),(1299,140754602959063),(1300,3837377677628564643910),(1301,67077457846357),(1302,3837386668332527419400),(1303,828755251309977733),(1304,8781690607368437842089),(1305,1112518865702125732),(1306,119988322837214792702394374),(1307,140204243271902),(1308,140203706269879),(1309,4501537037571811065906),(1310,8781695141208057897161),(1311,50583239622676),(1312,4353927054535982620710),(1313,16778715311),(1314,17114259626),(1315,14698340511),(1316,14647012061241271173124),(1317,14698340509),(1318,120408536825988),(1319,67103352950441143751065734),(1320,1013430877136019603),(1321,1053968771273293926),(1322,1031414485225668742),(1323,100616656674969),(1324,3286111874179291240596150509764612),(1325,140203572158695),(1326,1026943871617933408),(1327,8560320698774136848516),(1328,19607695129203419520865495694713159684),(1329,633902378359595103555808583705),(1330,14966071388),(1331,16778698906),(1332,1876149),(1333,999917878961684551),(1334,1053965472738410592),(1335,1053962173263904832),(1336,1053962173263806516),(1337,50583239335955),(1338,382836206641291283),(1339,3837107435809445978117),(1340,1582191373794443268086382813413380),(1341,22541666254865),(1342,2576128492272046993798200480104454),(1343,3726625148992582090772),(1344,463926291654434857),(1345,30830265051100522454581254),(1346,17614238570641620622615758229662580777),(1347,463926292661215268),(1348,21103563479053288078062407182604320830),(1349,100617462030500),(1350,1053962173263822902),(1351,262470492148165809933201719312),(1352,486445391383273513),(1353,119688341966159519812812806),(1354,1677885447),(1355,609121814252163755527989567496),(1356,1062976521022054601),(1357,53332421550100),(1358,1053962173263708200),(1359,12349513861),(1360,1062977070777917636),(1361,69827176611919),(1362,136127071398036826470888273034426607255556),(1363,688333048816540419273290604562),(1364,52232909922324),(1365,52228882898964),(1366,35738288988177),(1367,14462679751585358856222),(1368,5704802324),(1369,105784551419031454325391380),(1370,89160825144518992206118918),(1371,3837233542096906035205),(1372,794703),(1373,75566940325728392431321220),(1374,22541666254853),(1375,46734680629268),(1376,864790645533081752),(1377,12396648917279309365264),(1378,53332488708127),(1379,12953510069),(1380,204807),(1381,4353900032386247475235),(1382,53332622925909),(1383,3837251552646923583513),(1384,468400752277372933),(1385,117655663714311),(1386,34636696854548),(1387,106115154485412),(1388,486445941138989091),(1389,3984965149811403989012),(1390,118479416146543790589607942),(1391,100067638698036),(1392,51682885672982),(1393,8818295833249102749794),(1394,1107991623487627430),(1395,1148524020133961894),(1396,8707854109071898083485),(1397,468400752277348360),(1398,882795697455300741),(1399,3837377657284981891077),(1400,101553347939368097936900112),(1401,247607957051727731906119254020),(1402,1148542164492017842),(1403,564532698138107373520033136656),(1404,17614096571487847502423012084151386128),(1405,1062976521022021796),(1406,100063477383175),(1407,6174711875),(1408,819754649997312054),(1409,31433584114150981452881941),(1410,2393581841383643347899954636202005),(1411,6510313551),(1412,3837283095438648746009),(1413,1157550457016320096),(1414,35738154770449),(1415,628911625031406149845175746576),(1416,50583642480708),(1417,1819489437118480400),(1418,1053962173935091798),(1419,125357748199465),(1420,1148518520830763142),(1421,3837377677625947004933),(1422,571992890830872617),(1423,31434395847458016481976328),(1424,69825498619964),(1425,69823350931511),(1426,609122116668419397081599647780),(1427,35667149065321336745279526),(1428,783713207118405716),(1429,486447590608248900),(1430,33551602663466231138893873),(1431,5922721126019523259307649279262724),(1432,499956736397221924),(1433,4501537032622934736915),(1434,53332488216599),(1435,7084369478953727197336),(1436,46733807747091),(1437,12396648913431421321232),(1438,15504023733),(1439,67076719550524),(1440,783712657228300422),(1441,69825498636373),(1442,15369437365),(1443,67076316897340),(1444,3984965149814021595204),(1445,3984951634066867298345),(1446,1076460377775333538),(1447,572024230268117079),(1448,572024229194113079),(1449,69825297129527),(1450,3837386668332997222408),(1451,14499438109751106387972),(1452,1764762774112797123438590556241924),(1453,963840145755758654),(1454,262469585527588075253608267780),(1455,572022031244574771),(1456,8560302678878136598664),(1457,3837377684774584754217),(1458,4686004472810408943686),(1459,38387305919409498479984711),(1460,135252279746710),(1461,571992890495377430),(1462,16778502291),(1463,2048163),(1464,454892702778163205),(1465,8707854107422362206348),(1466,212947450041573385342862540804),(1467,2109625640120602663034315274764292),(1468,160627567726412864958653021312499385942020),(1469,35738154885151),(1470,1040457421293019305),(1471,35667370430758769427931209),(1472,71335183677961895713243301),(1473,205521622862499596563317391364),(1474,423386197889835033),(1475,572022031244836955),(1476,4058752127208035762198),(1477,999917878962077719),(1478,2576170576490284032236265043787782),(1479,9224200799803472732310),(1480,982954919263072627079889969158),(1481,531476438915391558),(1482,109413689352324),(1483,12148162597),(1484,1067461420562292834),(1485,140204578537635),(1486,207994783005455591848856928262),(1487,7248568412),(1488,6789226070776260771984),(1489,135252212498582),(1490,69823350931487),(1491,116004986986516),(1492,6161744005855139651654),(1493,8634085144973324542048),(1494,436896998315434009),(1495,21103644591356310488466182758950109190),(1496,3984965149812410720297),(1497,486445941139406916),(1498,3984965149811873849380),(1499,106179065827373837923690248959914928029700),(1500,151102985151467319398692978347661893025833),(1501,119988322837214792366891014),(1502,2150175607069896720337866078683142),(1503,35665710034617308832768041),(1504,119687567288492211101597762),(1505,119688157624837165476757564),(1506,6510305340),(1507,17614096561584326929975633642000613382),(1508,973056536625205464232729034756),(1509,118780098020886115820675078),(1510,4353895519991534002198),(1511,3800421139085892444185),(1512,148379895306585960579731324446134734209028),(1513,1582191373794627758048966672064521),(1514,6510329941),(1515,14462814860124271362078),(1516,4353895523839958917142),(1517,65427452108860),(1518,270245118056128547),(1519,1153052362330136745),(1520,4353895523839958990921),(1521,35667370430758767548620841),(1522,53332622319625),(1523,140754603163879),(1524,1053967671761666148),(1525,15504023721),(1526,69823915659915026832359586),(1527,609136625549169268745078964393),(1528,112711284588701),(1529,1031430429688012966),(1530,129208120172745),(1531,982954919004746136508650536964),(1532,3837377668281373466660),(1533,454917992216961065),(1534,1040432131183288473),(1535,4353900032388126613551),(1536,14610258206123582955526),(1537,2576106208444350321819104200605737),(1538,972878685253345416),(1539,572022030170857527),(1540,77380661366798129219289256),(1541,3984965149813551734804),(1542,7181475900),(1543,454892702174224403),(1544,59379802611732),(1545,106115020038291),(1546,1026919682362613907),(1547,95668048961670),(1548,38386973832966980556537897),(1549,1153061708850012379),(1550,70125113957525223174865041),(1551,6107603004),(1552,12349530293),(1553,7084364974254185283648),(1554,12953501750),(1555,1153061709118619823),(1556,1747441190741540880),(1557,12282405033),(1558,9371761233896812986494),(1559,8449514110450958409861),(1560,572024229798092847),(1561,64877494984711),(1562,8449545644995675234437),(1563,8560118009301033877637),(1564,1044936279962296453),(1565,8560118009301034123397),(1566,900805694293991495),(1567,106114550276230),(1568,7785341243557791547526),(1569,140754603131118),(1570,1035937875927687239),(1571,69826908110942),(1572,864774695432921112),(1573,864790094702682136),(1574,572010484829044798),(1575,2150185509078721673959301611405318),(1576,119688157602319167339905084),(1577,120956816351372),(1579,53332488560657),(1580,999917328065290387),(1581,9076798002144061472947),(1582,1107986675685253289),(1583,105558753910837),(1584,810699615812091926),(1585,1112518865903722660),(1586,41542796948617237451180931734974898309),(1587,436895897461628953),(1588,1144042962843959422),(1589,137454725513370),(1590,8560302670631463493768),(1591,12148048019),(1592,1148555360443310255),(1593,572024230268092503),(1594,17114046611),(1595,130857454854279),(1596,9445881513402212679855),(1597,463901001746030614),(1598,4685936917165052977193),(1599,9408668240540568117401),(1600,9076667379610442473622),(1601,119988322805682997972582406),(1602,40134926082070),(1603,55531847393340),(1604,2109623164542644871220977918410760),(1605,119988322859732790503743494),(1606,9371972910221762240575),(1607,1744480360882367976155257424183302),(1608,137453651771549),(1609,14698299549),(1610,96768768639116),(1611,743154968391180329),(1612,137454725513391),(1613,13540261456164526620678),(1614,1482885),(1615,22541666271249),(1616,224854423347252),(1617,262470492037476332793594617908),(1618,572024230804963375),(1619,1062946280089821317),(1620,486444290798067732),(1621,1416263397509954253663455898288411655410941958),(1622,1507509),(1623,101167284011060),(1624,140204242903215),(1625,1148553157863170223),(1626,12349513765),(1627,6789217030038277103708),(1628,414377900465627161),(1629,26939712765969),(1630,1040449723704877209),(1631,963840147165290563),(1632,69825498636350),(1633,6494019602855209246818),(1634,6641584541098335281192),(1635,123707273191478),(1636,54429986775078),(1637,4353823461296977666073),(1638,125355600715860),(1639,572010484694786101),(1640,121508920295477),(1641,810717758425325620),(1642,69521130406317959513022486),(1643,6752269525636653170822),(1644,824251651078693014),(1645,5152286702056434226108747570397302),(1646,6641530497902806999105),(1647,16778698922),(1648,531454995149824019),(1649,64684172749259681047420993)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2479550,get4 s2479550 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2479550 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18bc4ee8947188d 0x38e65f80e30766 0x1f543e38bd90f9d 0x57c05240e381c6) (w 0x17ac44d853a8b77 0x336c3c5489b88a2 0x2b843fe49478242 0x251c07281030ff6)) (q (w 0xe2c4b949478242 0x1ff4314810308da 0x4844a384a7095e 0x3082090c201065e) (w 0x45c090494785fa 0x6cc0e187248243 0x70c3964973859a 0x78a5ecc2cd0366))) (q (q (w 0x236a610c67d0d6e 0x1e6a62ac6571752 0x20b46174cdb99b2 0xa6414d8c2099cb) (w 0x219427a85f10a72 0xc9c32b865519ca 0x206c0ff801b0676 0x872673c7590eae)) (q (w 0x295c00c4ce9905a 0x1ffc17e82cf19ce 0x23f4672801899cf 0x1d642a8855310ca) (w 0x1ffc18e8ce699d7 0x10ac57082fd19d6 0x48c42e847110aa 0x39408180fb01fe)))) (q (q (q (w 0x219c10087d119b6 0x62090c121065e 0x482091c1b30386 0x872090c201128e) (w 0x40c66c41c383da 0x1d8c66b4cd98f42 0xac21187e299af 0x20b4112822705c6)) (q (w 0x15e407f806b05fa 0x295c38a42e38ec6 0xb8e66b80fb05c6 0x1d8c2bc882d0449) (w 0x336e0d88ce894af 0x3fc17182e514ad 0x1e8403582fd19ae 0x80466c838d08e2))) (q (q (w 0x1152090c121065e 0x1dda100c4330182 0x18a41c582e382be 0x17f438942e58206) (w 0x103426e84a708c2 0xcbe3148033076e 0x175a52bc4ab1599 0x24ec3d8858b0cee)) (q (w 0x1244df4cd78336 0x14dc2d08cd6937f 0x156c1d388bf09ea 0xe9e023837d0f46) (w 0xcbc17881f30e7d 0x137a197c0a50c52 0xe9c1974cd7881a 0x43c0cd89bf02d6))))) (q (q (q (q (w 0x11c29782e50556 0x1e8c2ad86290eee 0xcbe17b81210206 0x13d445f89650fa5) (w 0x7cc29d835109e6 0x5ac05282f103a6 0x1ddc1be8047065e 0x1e8c2ad8629021e)) (q (w 0xb9417b81030556 0x333c0af81210a5e 0x338c17b8ccf0f0e 0x11820f9cb4305ee) (w 0x17f4320809f09a6 0xaac0c9409f83f6 0x136c253890f0327 0x1ff20fdc6290926))) (q (q (w 0x4840fd82e59686 0x1ff20fdc1f30a5e 0x7ec07281030cd6 0x27c0c941f383e6) (w 0x2c155862905e2 0x7ee3a78412813f 0x4841678111013e 0x1e5a197c1f30a5e)) (q (w 0x7ea197c32f03e6 0x40c29782cf0222 0x1372197c1f3065e 0x22dc19f83a7815a) (w 0x30c46238ba50b46 0x12bc4ee8495091a 0xcbc3d944138c5e 0x7cc3e6432f83e6)))) (q (q (q (w 0xd9a197c2f7065e 0x7cc3fd44f387c6 0x2d405241f3865e 0xcbe155812b171e) (w 0x1eca3bbc0611729 0x7ee2978ccf03f6 0x28408b8b430f9d 0x45c3e648bf8556)) (q (w 0xaac05081fb117e 0x7ee0f982cf0222 0x17cc3c588e9065d 0x1cf457080e505d6) (w 0x1fec15580a10ffa 0xaac05087fd095e 0x7ce0fd812103e6 0x28409587770715))) (q (q (w 0x7ee31481031092 0x5141888811048d 0x18fc3208a6d00fa 0x12240b587130be6) (w 0xc7410d89dd0b16 0xcbe3cd82ab0eb2 0x1ffc19781170fa1 0x40c04f41f383e6)) (q (w 0x5ac0af88c0813f 0x20465fd851a8eef 0x27c2a18ccf0eed 0x27e15581210206) (w 0x27c3bbcce310a5 0x21260038c16813f 0xaac2a181990e7e 0x1f3c3138103021e)))))) (q (q (q (q (q (w 0x7cc090809f0faa 0x27c66e8796813f 0x6660538712813f 0x86c623894513b9) (w 0x32fc257831d0c5e 0x27c0f98cd30896 0xe444c6409f822e 0x284c42c43918856)) (q (w 0x11842fe827a917f 0x129c25787fd0206 0x2c8424984db0b5a 0x200c313873d0242) (w 0x7ce04f87c103e6 0x1fea474cbe50421 0x27e08b809f03e6 0x27c3ff832f0fa1))) (q (q (w 0x28c44d409f822e 0x4aa051c55906fe 0x301467241f381f6 0x7cc2bb88fd11c2) (w 0x7ea197c2fd00d6 0x4840fd489b85fa 0x10409541fb85fa 0x251617e812a921f)) (q (w 0x189c2b581b511dd 0x179c2e241b583e2 0x12da2e2c4af08a6 0x7ec04f44b7997a) (w 0x23be667882e83f7 0x27c17e81210255 0x23be47787c692cb 0x12bc0718cd50146)))) (q (q (q (w 0x317c20940e38eee 0x32fc5708c331076 0x39463084af117e 0x7ec3bb84af12ca) (w 0x39446e85ba8827 0x104032806b01c6 0x27c17e81110826 0x28243e640e383f6)) (q (w 0x1cfa071c0e319ba 0x2134157872d199e 0x189c17e890305da 0x3942e241fb83e2) (w 0x32f417e877703f6 0x38e04f812101c6 0x27c090889b08b1 0x27c17e80e3096e))) (q (q (w 0x20cc072845a81c7 0x7ee17e80a3125a 0x3fc17e81f319cd 0x7ce2a9806b128a) (w 0x7ce0f9832f10c9 0xcea197cc550675 0xcbc0728b890cae 0xcbe051837f0ab2)) (q (w 0x7ec19781f31065 0x48444d885d0856 0xc743ac809f05fa 0x1f4442a88670ffe) (w 0xabc00c41f381c6 0x7ee313890305da 0x7ec07d87070031 0x7c431382fd00be))))) (q (q (q (q (w 0x7ec3ac884483f7 0x27c09080e303e6 0x2bb204fc09f128e 0x4861b880e3839a) (w 0x9ec31689c3167d 0x27c43487a10ec6 0x7cc08b87d683e7 0x2a1c43641f3813e)) (q (w 0x27c0f9885a83f7 0xa6414d8b9c813f 0x25320f9c2bd0586 0xd84176c2990536) (w 0x6945fd82bd0586 0x104e21c85e2865f 0x116634d826f15a1 0x3dc35486ad16ae))) (q (q (w 0x100c2d383490966 0x14ec14f89270076 0x223c4dc88751992 0x1b6c165445b83ba) (w 0x16ee59087e4896f 0x1eb419287bb08b5 0xc9422d45c58fbe 0x1f9c3da85e38ab6)) (q (w 0x171608885c508da 0x197a36dcc191899 0x17a416c8b650a6a 0x1e943d9832516a2) (w 0x17f40684845895e 0x14e2426c13116da 0xb2a329c5f10ca6 0x304222489b8392)))) (q (q (q (w 0x19f45ab842f05b6 0xd9428d48dd95fe 0x1b9c24886cc9207 0xe0c31a86371512) (w 0x2d6c5b2890707fe 0x1a9407049458896 0x110c3798023085e 0xb640ed85a88d4b)) (q (w 0x241c493865f0c6a 0x116433e4965895e 0x169c07b86a90d5a 0x21d414e829f029a) (w 0x7744478c7d1372 0x33244fe4459864a 0x7742ad8c7d1372 0x15140c68b4c937f))) (q (q (w 0xf9428f49fd8a96 0x2a2666787e49427 0x407b4aed8f7e 0x1a5c34388dd0d56) (w 0xdda46ecc57166a 0x22fc3ea4b4d839a 0x112c088845b88b6 0x1eec04f8aed08e2)) (q (w 0x1b6c2e28860917f 0x27c45f838f08da 0x1b6e66787be8b8b 0x1a0c45fc6a701c1) (w 0x67c0d3842f15db 0xd74443897f0886 0x2e26159841292ff 0x26541ec8b4d11f5))))))) (q (q (q (q (q (q (w 0x15fc3e986ef0ace 0x196c4bf858b0956 0x18bc2498a2b13a2 0x1ccc3e187c90f8e) (w 0x2d362e28111199e 0x17941a68aa305dd 0x35c06f84910916 0xd744d388870a36)) (q (w 0x26441cd4b8f834a 0x1bbc20783590ace 0x196c25585a10afe 0x1f1c3178a2b13a2) (w 0xd6628487c30f92 0x23be5a6856511dd 0x1a7c1ce82050679 0x2efa4c8cc57166a))) (q (q (w 0x23bc3f287cd18be 0x25143bb48ef813e 0x2d36236838f0a5e 0x2d4431a86371509) (w 0x20ec42984af150b 0x11b45a687e51026 0x27c2e288ef071e 0x1fc44e387f48b8b)) (q (w 0x15040ed87fb0e76 0x1b8438c896491df 0x11b43fe8b650706 0x1fec4f688ef071e) (w 0x27c2e287d90f82 0x23be249897e8b8b 0x171207ec0fd0825 0x2a22209c127195a)))) (q (q (q (w 0xc94657809f064a 0x104e093809f0826 0x214207ec2b301f9 0x9241258145045a) (w 0x3f43a881cd00ee 0x28ac2c5800b0e7a 0x20042e2c62f0626 0x11c43fa85651196)) (q (w 0x1fec39d87f10fee 0x232c23682e49197 0x32b43e042e58ff6 0xb96093841305ca) (w 0x2512465c22d0fe5 0xe3c23687b5108a 0x25963d283250f66 0x3f400581c90e1d))) (q (q (w 0x11c466787a3059a 0xb943d387b312ca 0x2efa172c127013e 0x22cc00c4471863a) (w 0x259616681c9036e 0xc9409384710fa2 0x1ffc04f87e90f6e 0x12bc5a9412785ca)) (q (w 0xb5a172c7a50f6a 0x196a4e3c03b007a 0xc945424a8993ca 0x2d3659e879c950b) (w 0x1e2c09384130f09 0x49e093879b024e 0x2d6c2288bb90cbd 0x2d442f386350c6e))))) (q (q (q (q (w 0x316a209c4af064a 0x15b44fe4b658bf2 0x2e5622e82cb0c02 0x3f4005889b0f1d) (w 0x1f9c66787bf054a 0x2d0c04f87e50f12 0x4825cec09f0fca 0x12cc542412180c2)) (q (w 0x35c06f826f0d02 0x20d42a089a7067a 0xc94403882b0f8e 0x224400d872c950b) (w 0x269c0eb80c1129a 0x21645b5854101fa 0x178c40987cd10ae 0xc944e381110896))) (q (q (w 0x1c8c030812a9123 0x2dac07e800b01ca 0x1684511412b8faa 0x17a4493865b094e) (w 0x189416b82db03a6 0x2dae35480f69447 0x116e19287bb08b5 0x13fc3e3856506b1)) (q (w 0x44422d8625199e 0x1f321acc44b064a 0x4c5f6445b88e2 0xd6466785090faa) (w 0x112c2f1832508b6 0x23bc3e940138222 0x2c5c5428ccf0f86 0xb8a1acc325138e)))) (q (q (q (w 0x18941c38a2301ca 0xc9409383590256 0x2244088844b0bc6 0x2e7404f83070026) (w 0x12441fb4013998a 0x12bc6018c4c8257 0x1dda171cb5b10a6 0xd660098b9d0826)) (q (w 0xe4432f825b0255 0x2d4431a86370a82 0x1e8c2578845128a 0xd643d487b30f6a) (w 0x2e74192809f0026 0x6ec0e787228027 0x17bc38143598596 0x237434b82db16ae))) (q (q (w 0x32221c8c9c718ae 0x135c19e826f040a 0x76c0eb83910827 0x39451143918802) (w 0xe4222dc387140a 0xe460ed841315fe 0x26ec1658c970d35 0x3dc22f86ad06fa)) (q (w 0x17a414f80e50cb6 0x112c1c882d905ae 0x10042538325138e 0x2b4402c43918966) (w 0x20c0ed868d0422 0x16341fb867b165a 0x28ac02cc58f0cb6 0xe4440388350c5e)))))) (q (q (q (q (q (w 0x112c2f18325162e 0x162041c4ab0802 0x21ac3178a2b0ac2 0x20c1c7845b1046) (w 0x301c25384010956 0x112c2f18325054a 0xb6a02cca690222 0x20e14a860513b6)) (q (w 0x4c5ce812700b1 0xe462f1885880b3 0x146c2bf83e314f9 0x17b450d81db0cb6) (w 0x124616d82d70bd2 0xd6c53e8b8d1475 0xb640ed84131322 0x313a1adc4b3064a))) (q (q (w 0x286c32d851b0afe 0x17a42f6829d053e 0x1184214835a89af 0x76c20980e518ae) (w 0xc9426b82d905b6 0x12cc25584a70896 0x129c04185c886b7 0x104e3128325180e)) (q (w 0x20c4178b9706b5 0x215c4e884a708b6 0x14bc3128413199a 0x1d3c409883b0722) (w 0xc94093811100b2 0x1662258013173a 0x14ea1adc1a71205 0x26e4072845f06fa)))) (q (q (q (w 0xe4627a855703ba 0x1c3a041c5f90105 0x20c07e800b1136 0x49c02c89d1094e) (w 0x1660098b9d064a 0xb640ed812b09b5 0x249c32f86350c6e 0xc945ad865d18fa)) (q (w 0x3dc05f87248257 0x1a6c35688f90392 0xcf4137826d0922 0xc944e38b5b0336) (w 0x158425784b30802 0x4ac257885f1382 0x4c5ce811114d2 0x2e7419282e300b2))) (q (q (w 0x27c02c82e500b2 0x15944bf8b4c8027 0x129c3cf845b0f22 0x33044e887990bc6) (w 0x1e5c5048cdd0926 0x4c3c2872b0f1a 0x49c0888b9d064a 0x166056887a8027)) (q (w 0x94412a8b5f05b1 0x171425b87c08257 0x12bc3fe808301fa 0x27c3ec89d1094e) (w 0x23ba0edc78b0ff6 0x200c22d87f5171e 0x129c25787fd0722 0x76c400856113a2))))) (q (q (q (q (w 0x1f6439d87f10222 0x12da0edc7fb013e 0x3f42e287c1054a 0x124c26d84af0ffa) (w 0xb8e009878b0ff6 0xb9622082ef0a35 0x110c2f8836305dd 0x269c06b80df1292)) (q (w 0x29021c8c297034a 0xe1c5ca441383ba 0x1fd420988030c4a 0xe443e0897f054a) (w 0x12bc32b86550ffa 0x124c26d84a70956 0x76c17188010ac2 0x1fc43fb81270222))) (q (q (w 0x27c3d387d90e76 0x2e2a009c0130ff6 0x156c29e889506fa 0x31ac00a412783ba) (w 0x11c20edc2b30262 0xacc44142e3864a 0x12462b1897e8723 0x12de215842f01ed)) (q (w 0xfdc38f84110d15 0x96c29a84118b52 0x21cc228865f09ba 0x179c31a863705b2) (w 0x12bc1928b510bd2 0x15741bf8b2689af 0x156c4df84588b8b 0x33c18b4459864a)))) (q (q (q (w 0xb2c0e481b70032 0xb8c3e886050bfa 0x4c408f80d08bc7 0x2c4e081c90032) (w 0x1f443cd8965054a 0x27c3f485e305c6 0x4e00987ff0f6e 0x32522f1c3031959)) (q (w 0x100432f465584ea 0x35c59c47038806 0x1eee142824a8e3f 0x38412d80251511) (w 0x1aa435686a30d36 0x1a8e38180c101ee 0x196c356825b0d35 0x1a8c22285e7096e))) (q (q (w 0xc0c44e44b78e06 0x20d62f187868d47 0x211618188b312e5 0x1f3418188b317b1) (w 0x220e05684de90e7 0x271c26b4891867a 0x16226bc3250e06 0x16619e84df04aa)) (q (w 0x2bb244ec4b309b5 0xa74222844306ca 0x12dc16d48dd8bde 0x12de448889d05b2) (w 0x12dc26b83471319 0x221a25bc325138e 0x154c4cf48ef8abe 0x1b6e18186da9207)))))))) (q (q (q (q (q (q (q (w 0x1b6c667889f0f7d 0x38c3e946db8fb2 0x1cfc46e835700be 0xa7c07e800b0886) (w 0x1f0c24984b70bde 0x38e08887870e66 0x6fc3dd44b7913e 0x3f43a887bb80ee)) (q (w 0x2c26d84af0ffa 0x18bc3c58a2b0b16 0xc0c25b489f8926 0x38e36d8ccf01c6) (w 0x2d6c26b88450eed 0x227c36d80e3064a 0x292071c013013e 0x21ca25bc16b180a))) (q (q (w 0x1f943fd8b23063a 0x38e009809f01c6 0xb3226bc2a90591 0x1f4418188b30246) (w 0x1b6e19286c08247 0x27c3f480130246 0xe0a009c0e30ffe 0x14c34040e38dce)) (q (w 0x38e07189e2908b 0xc0c4598c2d0599 0xc844418696913f 0xf8c19d86cd067e) (w 0x2dec32786310c66 0x1d844e18b3f13ce 0x2014249884f104e 0x13e432285f0928b)))) (q (q (q (w 0x1a9c341896595b2 0x26644c6802501c2 0x3f446e88630856 0x21b438a8561017e) (w 0x2c16585c90392 0x209c3b081110f42 0x1f5c44f87bd054a 0xcfc1368b0e8d07)) (q (w 0x193c318863307c6 0x2cfc4f38b0d16f6 0x124c44f87bd0d06 0x21a442d89450fae) (w 0x4c402809f0fde 0x27e19b8b248027 0x284a341c4ab09b5 0x25bc3b7489f87c2))) (q (q (w 0x23761a583471026 0x251631b84ab0cb9 0xe9c3548aa70231 0x364549867d0152) (w 0xb0c5dd82990536 0x196a4b9c325057a 0x2c34549405980b2 0x1ac42bf81ad0cb6)) (q (w 0x145452486790de6 0xb0c4b7821b004e 0xa6414d848f092e 0xafc31789170bde) (w 0x210c40d875701ba 0x4c18e8ccf0efa 0x23043208896922f 0x259c442822d1032))))) (q (q (q (q (w 0x25cc2c5819b048a 0xaac5d2833b0436 0xcfc3cb85bb04d6 0x204c41d8c5f1646) (w 0x245c3bc88550e9e 0xa2c442421b8026 0x2f9408c45bb8e26 0x16c3498700922f)) (q (w 0x2ac55f8397082a 0x16e22484df0236 0x1a2c53e870115e1 0x1db406e8a248d27) (w 0x1bba4b9c0130ffe 0xfd24bfc51507c6 0x15cc62384750716 0x14b4519857f0ace))) (q (q (w 0x14541f188010dde 0x11243fe842906ae 0x162c5d68a9b135e 0x3743f887f71456) (w 0x1db43fd84930c5e 0x1fec4b9819b0ffe 0x2b0210dc0130436 0x30ac3b543f58396)) (q (w 0x2646655878092e7 0x221a4cfc2650b7d 0x15cc2ea48878ac6 0x17bc0f3818a934f) (w 0x29824edc4430a6e 0xe942ea4a0996ae 0x101c08784750756 0xc34656410f8c52)))) (q (q (q (w 0xcf46558748880f 0x137c1ef88910cb6 0x15443d885da9427 0xaac314810b013e) (w 0xc3c50983250f7e 0x1f0c39987350f46 0x1a0c26d858b0c5e 0x16204fc4df081a)) (q (w 0x23bc3e94059913a 0x176c2bc85750f8e 0x1ddc206809f050a 0x28ac2c58b4309be) (w 0x27e31784931642 0x28ac2c58cd70bad 0x18bc32d85a10926 0x1dde33b833d04d6))) (q (q (w 0x163410980ab0d25 0x17243bf856111de 0xa8c19b84df07be 0x18bc2498b211456) (w 0x1dbc39387670ed6 0xc9c19483250eea 0x3e464284148d27 0x2a4c34586ab0e02)) (q (w 0x284e1938329064a 0xbc4313862910c1 0x218453487ea90c3 0x74c2ad8561054a) (w 0x327c105821301ca 0x137c1ef8a13009e 0xcdc5518b4314e6 0x18bc1928b211456)))))) (q (q (q (q (q (w 0x163c324420b8926 0x284e2c6864890c3 0x18bc52b8861116e 0x2b241054a1b8926) (w 0x1bcc28e81188417 0x286c2c7858d0156 0x29cc28eca5709be 0xa8c2e487b91686)) (q (w 0x1e9431784931456 0xc9410587a90f5e 0x82e56483270652 0x286e02a85650425) (w 0x27c3bb820b0d25 0x82e009821b0cee 0x1dfc5ef858f1321 0x196c44885a10b92))) (q (q (w 0x28ac2c582a513a2 0x1dbc393862f0926 0x197420080588d27 0x2b24317849300b3) (w 0x2f2a349c1ff0d26 0xe5c1cc839513b6 0x3e420a8119022a 0x1a5c35586b90df6)) (q (w 0xca41928a930d2a 0xe5e5398aff064e 0x14bc29b855104c1 0x110c2f7818b03ce) (w 0x1aec37583690702 0x1aa435686cb1796 0x46c08c80db01f2 0x160c1cb80ab18ae)))) (q (q (q (w 0xc94377857d0b02 0x2bfc2c583270652 0xf7c2068a5714e6 0x124c28e40f989be) (w 0x2bfc539865701f2 0x28ac55184db1686 0xc9c194832503fe 0x25cc56484930c5e)) (q (w 0x27c1058693064a 0x27e009821b0cee 0x3e621c810908c1 0x2af20f3c1cd14a9) (w 0x180c445420b81b6 0xec64742618b92 0x194419a809e872f 0xe663528448813f))) (q (q (w 0x27a28ec1ff1581 0xf7c53e4693832a 0x2bfc26f857f04da 0x286432d833d1122) (w 0x2b24249862f0cba 0x324c538405980b2 0x197615589fb17e2 0x1cfa352c03106ed)) (q (w 0x42c08487b1194e 0x1efc155862905d6 0x2c2c58735064a 0x1e1c5a187cf00b2) (w 0x18bc04f819b1432 0x1a4c3b487330926 0xcd432880130436 0xc3c32e87868217))))) (q (q (q (q (w 0x27c0cd83250f7e 0x1944009821b0d26 0x1ccc02c810b066a 0x18bc24986930ed2) (w 0x194419a821b0026 0x27e0cd851c80b3 0x13c0c282a11525 0x142c10682130be2)) (q (w 0x193450c8443066e 0xc943ab88430436 0x21944a480d50c5e 0x1643be81ff14ba) (w 0x42e19a86510026 0x42c24b848f05c9 0x206c3ab884301aa 0x21940ff8a5d1636))) (q (q (w 0x194400980590efa 0xe5c08a410b866a 0x1462150c99914e6 0x123c45b84f70b1a) (w 0x29ec4c183630542 0x210c52e88650216 0xc940ff881b0eae 0x1643be8329064e)) (q (w 0x29a419a86510026 0x194419a821b0fa2 0x86c3e8809f00b2 0xcd4328801300b2) (w 0x42e2e782d6813f 0x1f42fe843b03b5 0x4c40588c5301a2 0x43c508885c8163)))) (q (q (q (w 0x6419e826b04de 0x2b040cd81c91662 0xcd42c5858f0afe 0x168440d87570ca2) (w 0x21940ff8a5d0016 0x1654536410f94d2 0x5fc05c824b0906 0x1dc202812f0266)) (q (w 0xcd405880190392 0xb1a150c00b054a 0x286408782e5861a 0x7fc15282a10912) (w 0x168432883350cee 0x18bc3cd89d10cb6 0x16404f821b0fa2 0x27e19a86510026))) (q (q (w 0x1eda087c3f10069 0x86c3e8809f122a 0x16602c8651066a 0x6f40e481b70e1d) (w 0xa86313899a813f 0x14da28ec42b17c1 0x230a2e7c349069a 0x1a4e1c6865d8af2)) (q (w 0xeba35cc37d08a9 0x307405246bb881a 0xb0a365c579105a 0x18fc00a47578882) (w 0x126c24e81db83b6 0xc5c32081da8eef 0x1ddc40dcc5300fa 0x724391882d8262))))))) (q (q (q (q (q (q (w 0x84242ec00b1382 0x8b438548c380aa 0x145a4c8c31912e7 0x1c6a4cdc347069a) (w 0x2c4e081c9105a 0x1b324edc2a50f3a 0x5bc3c34a238fb6 0xa9442e879e9477)) (q (w 0x314c03e81da90bb 0x83a544c777150b 0x1a5c34c8183030a 0x27a0c1cb0d163a) (w 0x1a663c289c11512 0x27c24d843b090d 0x2a263c289c10d32 0x20fc201840118e5))) (q (q (w 0xcc3d88966954f 0x2af61bc8163000e 0x299a55fc58b0ba1 0xe16151838502b2) (w 0x2be2430c49710c1 0x111a554caab1552 0xa6c29c81e3156a 0xafc16185ed0532)) (q (w 0x2ff441144478856 0xf5c3854ab58ede 0x9144b3822d0466 0x15fc063892c95e3) (w 0x2d5c16d40c78cae 0x2c3e14d82be925b 0x19410e40d781ae 0x2c061518b00843b)))) (q (q (q (w 0x1192094c2630251 0x188c5b442638c3e 0x2c763118ba288cb 0x3e22a1c2ab0a85) (w 0x2642a040f98c52 0x208604c88208a83 0x225a4d0c6191341 0xfc54148978556)) (q (w 0x147630c851c9507 0x26f2591c2f71165 0x15c403149bd8132 0x2c962fc8bee80c7) (w 0x277a146c6270519 0xacc42649df85fa 0x2c9e0088cda909b 0x79a209c5570825))) (q (q (w 0xd3417741e7800e 0x11c604c847085df 0x26fa2abc6190b89 0x100c20845c58c2a) (w 0x116e30b845a8823 0x277a4dfc09518c9 0x186c20949df8c46 0x49e30d81268827)) (q (w 0xcea4dfc3c9137d 0x249c16d4b2d8576 0x2e220a3c149028e 0x13c54141498212) (w 0x2ce64f1811900aa 0x14ea5a6c58f0a2d 0x1e625adc03f007a 0xb225afc78d1422))))) (q (q (q (q (w 0x324c2054b89839e 0x2112205c2ab13f6 0x195c29b4845809a 0x2e3e1bf851d1717) (w 0x15cc030837118d9 0x1024150869280c3 0x1a4e23782fd00d6 0xb2a5cac033069d)) (q (w 0x16745744b978c06 0x39408c4ae98836 0x34c51a4b9d85d6 0x86a5d2cc8b1906) (w 0xc745d2421b8132 0x60e0c185f0974b 0x2ee634a86fb082d 0xcf4076826d04de))) (q (q (w 0xc440a240ed8232 0xf9423c87489777 0x13723a4c93313ba 0xf761ee8bbf9852) (w 0x2cc25c2c4af1709 0x125c3774bd98a2a 0x2fee0de830c97df 0x26a2260c4c10ff1)) (q (w 0xb6416d81e103be 0x786663876a83bf 0x102c574859d1579 0x78408b8abd8eca) (w 0x2ff43d64c03864a 0x154c2b0855f106e 0x2eec4ce47ad8556 0xde400380330e26)))) (q (q (q (w 0x2ebc03e8ae9014e 0x162c2c7858d0816 0x18bc3258c1f0eca 0x20de393876f0eea) (w 0x20243d48409102d 0x2a1c1b081a50342 0x26240c9499d89ea 0x18a4204846b0206)) (q (w 0x2d6c1c5899d1062 0x20c63d6852f09ea 0x1772408c1a51021 0x177655186cd155e) (w 0x2ad43d4834716c5 0x135441885dd069a 0x18bc55182ab0f5a 0xd6c22347a98c16))) (q (q (w 0x1be4063887d01be 0x2e3c2f888070532 0x10ac06b8aa309ea 0x31e305844b15a6) (w 0xbbc2f882b90a35 0x10ac1ae898101be 0xe0c07a8454888f 0x201c36686e70d52)) (q (w 0x10ac56980c7088e 0x28ec06b87a90896 0x27745518861091e 0xc943178c0d1266) (w 0x182c3d683270652 0x28a063cc03106e 0x216427a837f1716 0xbf420482a110a6)))))) (q (q (q (q (q (w 0x1eb4155832f0f66 0x1d3c409882f0f9a 0x300c30580c70ef2 0x28ea063c32503c2) (w 0x31c62580f5863a 0x1e72063c3351806 0x31c0f0c77f02de 0x314c1b78770818f)) (q (w 0x102c005807d15d2 0x4c44c8432f8eca 0xc94197876a888f 0xc9408b8cc6865f) (w 0x1ea6063832f0d53 0x1d5e0d287571021 0x1d5c3d6c16f0f09 0x201e155869313ba))) (q (q (w 0x28ec40385610f59 0xc9466382ab0d26 0xaac3498ccc900f 0x6940f988109063) (w 0xaac41886930f66 0x1d3c40987e50f9a 0x31c1978325100e 0xcbc3d480f50f52)) (q (w 0x1de2063c1e1018e 0x194419a801300b2 0x127420541f38c16 0x31c192876b0eca) (w 0x1a4e08b832f83e6 0x122434980f513b9 0x3d619781f3018e 0x2a32197c31d0c99)))) (q (q (q (w 0x1e2424d849d13e2 0x1ea61528693864a 0x18bc3d4832f0f7d 0x31c244832501ea) (w 0x290c59440c783e6 0x24f41e340f5912e 0x2ba46298abd06de 0x2c205807d093a)) (q (w 0x1c3b8432f8eca 0xcbc0f947a9801e 0x7cc51d8117065f 0xcbe06386c1065e) (w 0xb8c403ccad0ed1 0xcd40ff830d0c16 0x22c1fb42e38ed6 0x24543b4408b8bba))) (q (q (w 0x1dac17186db0ece 0x20c664e878e85c7 0x182c22c83491501 0x20de25a892e88b3) (w 0x22a49ec48f1621 0x22e305865b106e 0x22c57f86471335 0x27441ae8931127a)) (q (w 0x182c317865b10c2 0x26060b787908117 0x17c45ab8aad0d2d 0x20dc27b85a506b6) (w 0x196c430842b0972 0x271c22c89d10c5e 0x235c30585610e06 0x129c51d885d08b6))))) (q (q (q (q (w 0x22c4c0846f13a2 0x1c0c4e3845908e2 0x135430585610676 0x191c4c6881688e3) (w 0xd1c411899b08b6 0x22c4c0846f08e2 0x135419d89d1094e 0x158438189c708b2)) (q (w 0xb8c0f98cc70c16 0x191c57f839888b3 0xd744c58a87127a 0x116e54487a28733) (w 0x2312238c5e30f8d 0x14ec47281d30336 0x1974636837d06ae 0x11c4237857900d6))) (q (q (w 0x13d42d1839908b6 0x18bc3058861063a 0x15e418188f48733 0x12e651d847180d6) (w 0xe64045898108b6 0x1c0c4e8865b094e 0xc74317860b09aa 0xc7425c408b8676)) (q (w 0x22c2af89810f5a 0x116417181f30676 0x7ca045c0c7065e 0x1e5a045c08b03c2) (w 0x22c0f9877902de 0xdcc22383c68117 0x2c205849d15d2 0x1d94192876b0e52)))) (q (q (q (w 0x31e19d81f30116 0x78619a8a691895 0x1f8a063c08b018e 0x7044808c6300ca) (w 0x162c17e8a030aea 0x1d32171c2ab1266 0x1ac2ea88c704ce 0xa142cd8575083e)) (q (w 0x92c03b8376865f 0x246c197878917e2 0x1ce42cd81c1050a 0xc94045857505c6) (w 0xb8e19d81f3018e 0x16642c984c11539 0x1c3c281818d0a4a 0x40c31480fd05e2))) (q (q (w 0x15cc23787850f6a 0x28d2197c2ab00c2 0xcfc1378a9308fe 0x142437785810be2) (w 0x182c1bbcaa30116 0x5bc3c643998856 0x112c56987ad0732 0x182c17180c703e6)) (q (w 0xcbe19787a48733 0x11843fc836d1541 0x15f42bf8659094e 0x156c29d440b8b16) (w 0x1bbc1a4834d1046 0x27bc17881d30816 0x142415581030c52 0x1e3a205c60b1546))))))))) (q (q (q (q (q (q (q (q (w 0x102c3c4800b01fa 0xc94237862f11ae 0x125c4998399065e 0x18bc17189dd091e) (w 0x7cc04580610ae6 0x28ea030c325018e 0x31c04581f314d2 0x7ca030c33b00c2)) (q (w 0xcbe17180c70f5a 0x112c569842b06ed 0x24ac5dc43778c16 0xddc1a483470736) (w 0xca40f984d50aca 0x112c5698aa3064e 0x260406343778c16 0x13921bbc37703e6))) (q (q (w 0x131c32c85a10f62 0x1e521ccc58b094e 0x14140fa8abb06e6 0xe2c2fe84371542) (w 0x3e45078a4f02de 0x114235858b0732 0xaac081862905e2 0xf344c4831483eb)) (q (w 0xbc40fa85670a7e 0x235c23581030c52 0x331c305862f0556 0x123c24b893306ee) (w 0x31c04581f313ba 0xcbc030862f05c6 0x1aa451d4061864a 0xcec06381f300c2)))) (q (q (q (w 0x7d65c0852480c3 0x1c2a171c3f30d49 0x107c4d3432f84f2 0x1efc1558b9c86ef) (w 0x4440ff830f064a 0x26645594399866a 0x1a6c554870d092e 0x16426a8a7b1556)) (q (w 0xfce305862f1546 0x79a205c2b31059 0x102c39f807702c6 0x16418e87870016) (w 0x12ea223c60b14d2 0x1c2420b808101da 0x196c49886cd0dfa 0x182c3178aa313a2))) (q (q (w 0x2ee42f9819881db 0xca419383990f7e 0x24f41d080ed064a 0x16426a835d00aa) (w 0x1f0c39987351546 0x1f4c43081ff1052 0x182c3178447063a 0x30c42d183f281db)) (q (w 0x182c317865b13a2 0x1dc197824a8333 0x1cd402c840b0e7e 0x324a1ccc60b0016) (w 0x122424383f38c0a 0x16542ce864914e2 0x274425383990b16 0xb9a1ccc62f0c16))))) (q (q (q (q (w 0x9e43d8873f020a 0x2ba42ce896706de 0x27ec6498a71093a 0xe6419287bf0556) (w 0x7fc187860b00b2 0x2c39a83350222 0x4cc3d888ca820b 0x1cd40a281630e16)) (q (w 0x256c38987be85cf 0x1fcc3ea826b0516 0x29c431f82330a0a 0x1dc173849b093a) (w 0x1f1c082819b03a2 0x1e1c39a800b01da 0x7fc02c831d0fa6 0x1cfa076c4470c16))) (q (q (w 0xa14082c2310816 0x292c3df41d18016 0xfcc24384a716a2 0x16743248a710912) (w 0x18bc0e8858b0b2a 0x164471831d0f0e 0x1f12076c0ed0c16 0x74600380770392)) (q (w 0x9bc2d18a111629 0xb84106885d08ce 0x29413481d303ee 0x66c18680731662) (w 0xc441658cad048e 0x7fc15283350be6 0x196c2d089d1094e 0x7de097860b0c5e)))) (q (q (q (w 0x91c0398713080d 0xf1c1e981f712e6 0x7fc19a87b106a6 0x4bc0e8834506a2) (w 0x146a0fbc00b0262 0x24c417786f31366 0x9bc10942e1927a 0x2cc43928a11009e)) (q (w 0xebc2c6851508d2 0x11043828a19083e 0x104170835706ba 0x2a8c02c811103ee) (w 0x36c06a865b13a2 0x21842b0834506a2 0x3b409781d10e36 0x18bc22381310016))) (q (q (w 0x4c40e886dd0c16 0xe6600580ed025e 0x107c1d784ef0bad 0x2184170835d0e0a) (w 0x1c6c1a2826b0ac2 0x1b4564833d06a2 0x1f403981db06f6 0x4441cc8145080a)) (q (w 0x7fc005844700b2 0x18bc32d85a11546 0xe6606d80d50c16 0xc6c1e9c23d0595) (w 0xe640998641028a 0x7da1ccc0ed054a 0x15b41bc41f78266 0xfce1eb8c7715d2)))))) (q (q (q (q (q (w 0x1584430850503ee 0x4c40e8871b0e46 0x2c02c8133025e 0x182c317865b0b42) (w 0x29fc2b6870483ef 0x9142f9819b0a8a 0x1ec2203c3510636 0xd544b984071126)) (q (w 0xfcc202800b054a 0x2c38d87230a0a 0x153a1f9ca85080a 0xd4c42e8351008a) (w 0x121c30085f70876 0x6640fb840507e6 0x129c2d08399152a 0x16408889d10cb6))) (q (q (w 0x2c07684470c16 0x191c56c41998c5e 0x1584558899916b2 0x8f411c8af083ef) (w 0x56211cc319028a 0x107c1d782f108d2 0x286c106870503a6 0x1cc0cd85f300da)) (q (w 0x25cc1238245062a 0x7fc088834f0f62 0x8e40988351025e 0x2392036c00b1926) (w 0xd5c56087230336 0xf5c1788ae90c4e 0x27ec0368043008a 0x74438d878f0ac2)))) (q (q (q (w 0x324c11c812f0262 0x4440cc8325066e 0x111c3058059066a 0x7fc00580ed054a) (w 0x302c323844880db 0x206a0ccc55f06ba 0x27c1654239854a 0xe66152823d8472)) (q (w 0x221411983d7101d 0x1c3c5f88285048a 0x4bc09881d1013e 0x3b403683990266) (w 0x764391406d8016 0xec40cf856d041a 0x13c3828a59083e 0x239c54b804900aa))) (q (q (w 0xca419383370d26 0x29cc07682a500b2 0x158458d83510912 0xe6630584470e36) (w 0xcf413584ed0bad 0xb841ae8705083e 0x21841cc865b0b42 0x1b7438d85611636)) (q (w 0x1274005844706f6 0x29cc57f80590eee 0x182c3178aa30912 0xb840b181d085c3) (w 0x4fc076860b00b2 0x92603b824885c3 0x1ddc1bdc09f1381 0x1b4170860b00b2))))) (q (q (q (q (w 0xf5c4b9406d81da 0x182c02c8c930632 0x2702170c0ed054a 0x35406542418482) (w 0x13dc27a82ef0bba 0x32e55185ed0bd6 0x90406589731985 0x182c02c84d50652)) (q (w 0x111c5f4812d01da 0x2c00686dd068a 0x4cc1eb87b10262 0x32e09785950b3a) (w 0x330c27b84f5125d 0x904005834512e6 0x2c6c3d880cb0cb6 0x345f483d70ac2))) (q (q (w 0xb84099812f0262 0x18bc50c848f092e 0x3b4223860b00b2 0x32e2ce85950b16) (w 0x162c50c84890479 0xdea11ec0ed054a 0x1b4065823d0262 0x23e4390406d81da)) (q (w 0x8f631f8c6a8197 0x299a120cc9d01d9 0xa9411e87950c82 0xf4c18c42e181da) (w 0x7dc1cb437b854a 0xc941948327022a 0x7de53d85611636 0x145a1ccc37b01d9)))) (q (q (q (w 0x24f4177851b17a2 0x2a4c0c2867e87a7 0x83421f804f0be2 0xf4c19b81f70426) (w 0x18bc43085611636 0x22d44dc41858c16 0x10e407c879f0f12 0x175c5af856d09ce)) (q (w 0xcf4135826f09d6 0x196c25385a11662 0x1454285818513a2 0x1e4424486490b1a) (w 0xf4c1ab835d07f2 0x90406580bf0732 0xa9402c82e10836 0x1cac3c6879301da))) (q (q (w 0x158458d862f10c2 0x7de30584470f3a 0x2d7c253846901f1 0xcdc137858d13a2) (w 0x74c3cf820d1276 0x32b418682f10a86 0x182c19a83150be6 0x15840ff872b054a)) (q (w 0x8b4122819b049a 0x1ec44068075014a 0x13b44b142e1801e 0x142c0c2865b0b42) (w 0x1e541fc84890c92 0x92c123819b0466 0xd743c8841f05c2 0x4e41e987b106ae))))))) (q (q (q (q (q (q (w 0x3c05f80cd026a 0x2c6c0fb82410196 0x3b402c81110ac2 0x2184395878d0f26) (w 0x1b431784470f3a 0x245407641858c16 0x4dc3ca41f78f0a 0x1c038807b014a)) (q (w 0x1b40c281f680e3 0xc6c11f82ca80f7 0x1e5432080ed054a 0x32a0c2c5950b3a) (w 0x61407681390482 0x1ec2ca859d0f2a 0x6cc165406d80da 0xda4057818a80f7))) (q (q (w 0x30342c08583154a 0x8144e78b4715f2 0x2a4c105897b040e 0xc9c194862f10f6) (w 0xcfc08d80a91592 0x1b44ee84971266 0x32e3178aa2815f 0x60a076c60b015e)) (q (w 0xc94305856105de 0x29a44ed41838652 0x60e15a81130306 0x12ea0c2c2ef0a35) (w 0x15fc32c85391672 0x8240c285910b02 0x60c08c8207040a 0x1a6c34a870d0e22)))) (q (q (q (w 0xc9c19484d510f6 0x18bc06d80d51592 0x10f42208497091e 0xcfc076893313ba) (w 0x3b6036860b00b2 0x2c343c28c930d31 0x2a8c0764183854a 0x16403681830c5e)) (q (w 0x1ce45a040ed8c16 0xbd41bd822d0f12 0x6f4166824b048a 0x221417a87888307) (w 0x6f41428183059a 0x3b648a80ec8307 0x3743c3800b0209 0x16419f80af04d6))) (q (q (w 0x24cc2c580ed0196 0x29c2082c06d0c16 0x324c173807d13f6 0x3743df87870556) (w 0x182c0658059015e 0x1b44ee8489064a 0x1b419d80ed020a 0x1c4c04f8b3680db)) (q (w 0x1ef4398863d18ea 0x245458680af8f0a 0x1b419a8111014e 0x21ec0ff82e481db) (w 0xcfc5648955059e 0xa9403683350222 0x30ac3f540ed81da 0x2442082c2a50b92))))) (q (q (q (q (w 0x7de31e81b38cde 0xb3460682f51445 0x9c436181bd020a 0x279a11fcc1f03fe) (w 0x41411f849706c6 0x2bc0b987b6820b 0x289c432423f8f0a 0x172442f886d1616)) (q (w 0x8240c28241854a 0xcd4220823f040e 0x1454102823a830b 0x19fc114824104e2) (w 0xf0c37983150d8a 0x2bfc327862d0c62 0x6144f3864d1246 0x4160828c1f054a))) (q (q (w 0x125c4f383630481 0x2b8408c8bd5020a 0x3540368111067e 0xc8c0a5814f01b6) (w 0x20607680870102 0x307c491818b10fd 0x61665d833e820b 0x2060408ad501d9)) (q (w 0x2060408253067d 0x3b62ef818705b9 0x61e40b8753116d 0x230a0c5c1cf0595) (w 0x16cc4fc42058aca 0x119458e82f5079a 0x3b431985f08413 0x1c3433f8b57097a)))) (q (q (q (w 0x8a634d86870d2e 0x131448884ef08bd 0x1c2c00380470e4a 0x2d408788848477) (w 0x29b40bf88510392 0x8ec087c7590032 0xcd45b78233045a 0x4bc5b68c93062a)) (q (w 0x8ee1528317027a 0x13c057809f17e1 0x45408c80db0452 0xdc3a083d714ea) (w 0xcd40b9870b15c2 0x324c1918321025a 0x8b4119842b16da 0x8ec077861d062a))) (q (q (w 0x44403682cf115a 0x8b408782a5062e 0x4bc09e8b6f0466 0xc5419a8c9316da) (w 0x2be08882a5062e 0x1e4409b836f0f29 0x12402880a5006a 0x29d41148119014e)) (q (w 0x6c0e4807115c2 0x4b40368721000e 0x1cac3c683230642 0x3bc21586e316de) (w 0x8cc11681b30f32 0xc5c167879b062a 0x462087c0af054a 0x12f449e82290042)))))) (q (q (q (q (q (w 0x29c34d870d15c2 0x3c05f8135014a 0x1b8c21580ef021e 0x1e6c11681b30f32) (w 0xc8c057878d0e56 0xc5c03682cf0642 0x1c2a010c2a5062a 0x285438540af8e72)) (q (w 0xc54036822d015e 0xdbc41940af854a 0x2a5c0248055006a 0xb3417a87b714ba) (w 0x29b403985c90392 0x8b405286230032 0x1d643f48b6f0466 0x324c5b6812f015e))) (q (q (w 0x2be1528315062e 0x188c0d981590411 0x8405787890f36 0xc5418b83370222) (w 0x1e82010c2a50102 0x843b1886912e6 0x86152806d062a 0x4c416581c9078d)) (q (w 0x1c2c005822d0632 0x1d8c43487a118d2 0x8431e863f0c82 0xb2a010c2a500da) (w 0xb3c057ccad17f6 0x43e15283350222 0x1c3a096c59d03a1 0xec209bc09f1516)))) (q (q (q (w 0x1c1451c86670b8e 0x2a5c5ea8055094e 0x2d405d81370ac2 0x1c6c50a8713069e) (w 0x2dbc5b6878f06a2 0x3205dc2a50b92 0x4bc64980bb025a 0xa9418a8233062e)) (q (w 0x188c41840bb80da 0x2db45b7810f0176 0x2ee0108081066e 0x199c2e085cb0495) (w 0x1c45ea84a70cda 0x2dbc18b87210392 0xa9418a822d0466 0xfe41c78378821f))) (q (q (w 0x19b433385c1082a 0x2f5426f84a7081a 0x1d4053868b0e02 0x20342e480a507b2) (w 0x2400781350272 0x1cac18b8493021e 0x8b401084d50942 0xc8415283150176)) (q (w 0x12435d40098646 0x115408c84df188a 0x10ac077898d06ae 0x187c3cc8473071a) (w 0x44400486090c42 0x2ec010849309aa 0x724038824a8013 0x3340c1819280e3))))) (q (q (q (q (w 0x17042e580710e42 0x129c51c86670b66 0x243c4862317aa 0x2ec5b78233045a) (w 0xa9418a83170042 0x1c540968c688013 0x8cc6498b6d025e 0xc5400487a116de)) (q (w 0x26152806d062e 0x10ac30786b9075d 0x52441c886308e6 0x6f43de830d1326) (w 0xfbc0aa817f016a 0x66c072886d07d2 0x22cc42685c90162 0x2c44d871518de))) (q (q (w 0x18fc32087a118d2 0x8426a80090c7a 0xcd40888081066e 0x22e2004c2a500da) (w 0x183c5c94021890a 0x2040fb883e8103 0x1b442783ff0802 0x2d655c88428163)) (q (w 0x2f1a004c0090162 0x19344f380ad0c62 0x124c26f833f183e 0x2ee5c9883e8163) (w 0x16dc385410f87fe 0x20fc0c341378cd2 0x2d5c07685f082ff 0x1efc63387e881db)))) (q (q (q (w 0x129c09b87868307 0x24443e780ef15c2 0x27cc39a863d0cde 0x306c54641878012) (w 0x15f4519866f15d2 0x14542c5887f0fd6 0x192c0cd802706ae 0x125c3c489590cc2)) (q (w 0xa6414d8489091e 0x37415f89d50bd2 0x1efc3f087db0e6e 0x1f420c3c009030e) (w 0x1f2439987c30162 0x60c190832313e6 0x4da058c009030e 0x1f3c0778ae1094e))) (q (q (w 0x18f439a866f1222 0xc7400487870f7e 0x66c45841378162 0x1f54118824b11c6) (w 0x19b42e085b30b96 0x1f1a0c1c0770cce 0x2f3c08c835713ea 0xe343ea80ef131a)) (q (w 0x188430f87cf08e6 0x129c20681830222 0x1f442498bd509be 0x2c63a873f026e) (w 0xc743c387bf0c7a 0x2c600480b1066e 0x1c2a09bcc1f10fd 0x1cd43c3863d1486)))))))) (q (q (q (q (q (w 0x61e05880090307 0x6b20d9c401021d 0xda412c8253040a 0x1b5435a86df0666) (w 0x145433e80050cf2 0x2374330864b004e 0x125c4ac8ad5152a 0x27542f482990536)) (q (w 0xb3c0368111057e 0x61c18e80dd0162 0x16744df8884800b 0xa2c39f8187883a) (w 0x2c099813114e2 0xc5c3c389fb0e26 0x1cd405882ab148a 0x162c2dd41f78012))) (q (q (w 0x1e6c4ac864b0336 0xc7406e82bf0bd2 0x2c40fb8c670eb2 0x12142684005800a) (w 0x18f400240b182b6 0x2ba46498c68800b 0x9c1ab887f0afa 0xa6c3d089590cc2)) (q (w 0x123c24b82950532 0x1d844ea8a210912 0xcd44e18827109e 0x1b4633886901ba) (w 0x1b400280090fae 0x262168444800b 0xcea0fbc15709a1 0x17243ce4205800a)))) (q (q (q (w 0x8a65b68aba8413 0x8e609887770471 0x13ec3268bef0c95 0x8ee60f85e509ea) (w 0xec211fc66f12f1 0x309c052406980d2 0x226c63787148483 0x1e8415281bd0016)) (q (w 0x1740df803484e3 0xb865cf851880bb 0xa0c11883f100b9 0x29c40978077014a) (w 0xc5c39f822d0466 0x1cd45b683151926 0x2854114405d8016 0x44448a82c7061a))) (q (q (w 0x226c005806d066a 0x188c0574229854a 0xcd408882a50452 0x6fc32a870a8453) (w 0x1cd463a873f00ee 0x1cd44b942838016 0x2ab45308295062a 0x238c0c187bf0c22)) (q (w 0x31d439f801b0506 0x2c3e187c9000a 0x11d20c1c229040a 0x20c2338c3b0756) (w 0x74c072826b094e 0xb6c19e8bd50f9e 0x1efc30889a305b2 0x17e430282ab0612))))) (q (q (q (q (w 0x2db402e873f052a 0x2c00283350222 0x17611481830fa2 0xf6c20a80550de9) (w 0x282422186fd0d2e 0x82c26f826d1706 0x1efc308833d155a 0x124c3e187c90e66)) (q (w 0x61c5384083800a 0x2db464987b10e7e 0x291444b89fb0f96 0xc3c04182ab1486) (w 0x60c3e8805d11c6 0x44411487350016 0xe1202ec205066a 0x2ab4530408391da))) (q (q (w 0xc7402e4183800a 0x2cd41cb405d840a 0x12b42c686cc830f 0xd8c33f869515b2) (w 0x110c37f86fd0df6 0x81c02a89491676 0x9b42498a7317aa 0x9b44d4810a8453)) (q (w 0x60c14e8aad067a 0x2d143ce85611636 0xcd4088830d0f0a 0x18443c9878d000a) (w 0x42e3c389150f12 0x188c33789110105 0x20e615811116de 0x64c03880cd0e41)))) (q (q (w 0x28e433385b30b82 0xcf45ea826b094e 0x2dbc61580830f36 0x188c52189fb14ce) (w 0x16b400287870216 0x18f4102833500ba 0x32b45fd89c080bb 0x8e444d871480e3)) (q (w 0x1c2041c00b054a 0x2cea038c111066a 0x2d2c2f38bcb0dfa 0x1d84608864915b2) (w 0x124c036805d104e 0x10b8ac2 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,46733606772761),(4,50583642480660),(5,1335453),(6,128657491853445),(9,1144037463540572278),(10,128657491853459),(11,128657491853475),(12,1008895386771816544),(16,122606016749714),(21,8560226109437932511365),(22,125358017388681),(43,9740061028098951421956),(44,1008876143438897217),(45,29319845709392280281055236),(46,140193437327385),(48,572003886282801176),(49,69823436044571310682349701),(51,905319193217540233),(52,70125372288515545213771921),(54,69824693149721),(55,4706014259377751952948559950749830),(56,100067705364505),(61,99517749076131),(64,51682885673030),(65,1144038012558221438),(69,125352848924696),(72,14942214005766452543494),(76,974901),(79,99516876472360),(80,968375087236792473),(81,55617339742085306919870537),(82,95668115996806),(87,864791196161425560),(88,123160269340827),(90,1835087),(93,7895737939986469216326),(99,83571407069208),(101,8523792463),(107,46733271146515),(113,118479084213250051027828758),(118,65300800039084272446061023127299735556),(122,1126000522693910612),(123,10256777031044749778962),(124,999917878961954963),(126,118208037331091),(130,79327569584701403055800749858026997611026917022023684),(133,267425577441638600769731239952),(134,819742003801809042),(135,963835197752254543),(139,12282405017),(144,1031434826123780229),(145,1008899235531980852),(147,67103352950386161659338793),(148,100067035119783),(149,4686004453566807679023),(150,923337440017752197),(155,17613995142108063862293932303865397252),(163,4686004453566807531547),(164,118209782194323),(172,117658147291287),(174,4990007617582793537179848369430674),(191,529870376669163829950157144080),(194,292766962805800977),(195,1967621538516223598103160948932624),(197,125906229543045),(201,9224480048819228442774),(202,1482789),(203,118210453495961),(204,454910296508047380),(217,117655663714383),(218,69823915515782244624121992),(225,55617340003333672759754888),(232,1062949028466237573),(237,119860458922131),(239,19608202219155280939571775580621897732),(240,1031407881914130456),(241,10846928735012546469922),(242,10847144907794660253730),(243,125904685727877),(249,123153825669144),(250,8707908163813707972808),(251,123160269373654),(252,819750800968704165),(253,76775201828336747751743524),(254,1035927981531652258),(256,531472589483319315),(258,46733606748185),(260,99517748969572),(261,46731995848709),(268,12953493673),(269,1144037463540359221),(270,55617081717386495296479377),(276,637593731034180984897380934113933521326922872933968822276),(280,1062946280425365637),(285,3800475182281756524604),(286,15772041370),(287,1148541614803312841),(288,77380661420849016429740166),(292,1062942981554937989),(304,15571132597),(305,140754603040999),(312,139650124816510),(315,869292046271357062),(317,1126000522693910662),(318,9445881511201578803369),(323,17114218650),(326,69822587350213336656715910),(329,106114751643782),(336,1040432681274720425),(363,34088551759894),(367,923331392703660166),(368,486445941139406884),(369,13423386765),(374,207993875831552096154192756740),(375,250093812170447533423001124868),(393,121501739647029),(396,1392794),(407,123706937680006),(418,89070240825411),(423,887298196832829572),(424,109412279795844),(425,950348591616016516),(426,1022406185653944452),(428,8486533697738810474598),(429,3837377684775725506565),(432,3837377684774920298501),(435,207996898847158477818741964804),(437,11953940565911115702276),(442,125358017413317),(443,8781713154506988527792),(444,125357748953220),(448,179226167279687),(449,179227241021511),(452,14362935495),(453,15436677319),(454,15436792007),(456,1126035161941237907),(459,212949262803023434589264822288),(467,53332622581777),(473,1035933474257084469),(480,74355727132375418844422291),(481,14942340130748496445506),(482,14647039066893768007684),(486,126455314186407),(487,6789226075724600008856),(488,986377388634980484),(489,141574247866755143292279379746247659274244),(494,1747449988042522640),(501,1153052362061488304),(506,1031429879932190872),(507,33551602663466231138893870),(509,3837206520499544596516),(514,120956816408709),(516,118209782292633),(520,18445188629502782599727253331441336326),(521,495452590638030889),(522,1513254010118275088),(531,1008921229187940496),(538,14647120165776485146642),(559,999917878962077846),(562,140200082071702),(568,110513066680473),(576,414377898519330841),(577,140753461944465),(584,2048751176628414411501050836221958),(588,262472305979671137239970709570),(592,15034196124),(594,140203706269911),(603,65288783444721757643145350),(607,105785658232688024023072798),(617,1144037465621479582),(619,101167217803411),(624,454896551404675113),(628,77378373718302819108585624),(633,269896318663066720822047588356),(640,129208187396260),(642,1925351),(647,1044961020786016365),(649,140754602934447),(654,463922444504834121),(659,9076798002144061104275),(661,1062975421309026437),(671,128106528039079),(672,34088551882790),(676,1071984270166769830),(678,963875879145414709),(683,3800452665382795550758),(707,8449532113851935424645),(724,1648378493627318318),(725,1648386740300103726),(726,105563585749045),(732,1148547113166889158),(734,631423777496863933121885970598),(735,1144045712696983726),(738,4685936913316762279977),(740,15369412786),(743,531485236149411907),(752,535983887169003593),(753,12148088985),(809,2576158204948905274243567503949862),(810,96218610172044),(815,69826371108926),(816,382843355748802580),(820,140754603065566),(821,572010484829167638),(828,14351864145614343290884),(829,14352044320389790793794),(830,14499438098204019703812),(831,14647012050793696116740),(832,1582191373794258791636246970105860),(833,69825498677339),(834,14794766178158820032578),(835,14610172612439680614406),(836,1148541614870241414),(837,15089787958356128956422),(840,92369178402948),(842,14351918195407746891782),(843,14462598659850004201478),(845,14794640053176776130566),(846,14757800630218742456338),(847,3763523139640452431888),(848,10219793473103403728900),(849,1031423832416919705),(853,3252503),(855,3350807),(857,3252517),(864,4362584117),(867,1148538865957134493),(868,3219773),(869,60755311621173496046141574),(870,14499618272979467206722),(873,3350845),(877,69823350890549),(878,89070240825351),(880,3252551),(884,3285357),(885,3285319),(887,32947139744651717431099458),(888,16778674339),(889,14610298737421724516418),(890,30238650343432),(891,89070240825423),(892,15053020595190753755202),(898,900808995714924616),(899,1107986675685204131),(901,123706736353414),(905,1126000522693836934),(906,1144003375592931454),(909,1026909785281298532),(911,46733808017427),(912,89070912028804),(913,1035916984536039526),(914,963859390498111574),(918,89070240825428),(927,810737003167514676),(929,126456052408487),(932,38387490409368233041166385),(934,123706736320646),(936,864780198695960640),(939,31435797971164746488389673),(952,729666712316706840),(967,819744202422255670),(970,128657491853468),(980,89070643503128),(981,423386199433338905),(984,11879563398),(989,129753714761861),(1006,981896881839104064),(1017,8043591160838724321420),(1027,101165270728728),(1028,148380726074083323128878091581093799051268),(1030,14631403667),(1031,6309498122223804792964),(1032,3837377668281373466665),(1034,128657491853396),(1036,119860459036756),(1038,986377389238960260),(1040,34088551882774),(1042,1026913084486623269),(1050,92919202783284),(1054,69822587350213885338714246),(1056,106114550308998),(1058,1582208708279871308746537518120969),(1060,95668048961669),(1062,10537320595),(1070,126458938171494),(1072,67076987985997),(1080,423386197889835030),(1081,92919000891444),(1082,4058752127206357917737),(1083,69822255308815611099938950),(1084,869292046204256390),(1086,15089733908562725355524),(1087,2150158270771006118228631549427716),(1088,32989040254996),(1089,53332488364049),(1090,1062946280089821329),(1091,3726656680789190975524),(1092,127558718603428),(1093,127558718603445),(1094,90713736257586),(1095,463904850171019305),(1096,436899745752399889),(1098,4058752127205888016406),(1100,9408947490659057287334),(1101,12148162693),(1102,69825498677279),(1103,468429892825489444),(1104,9445881510651823202480),(1105,34636696854536),(1106,1125997774787289235),(1107,35667370430758769427669033),(1108,1004372544080232558),(1109,69825498677335),(1111,9076870067985375895718),(1113,12349513875),(1115,2150158270771006118235229424582662),(1117,8449514108801221181593),(1118,833265447134036008),(1119,14757629459343813525508),(1120,95668115996756),(1121,3837251556495415623705),(1124,8523364146487569604777),(1126,8707908161613006905520),(1127,125909182521537),(1128,47834460618772),(1129,125906430894243),(1130,1040432130579177622),(1132,8560158545546373832840),(1133,101167352037526),(1134,10201096245),(1135,30240126828564),(1136,574469467638996418572978274436),(1138,56631627382820),(1139,2023578),(1140,31435650401695414199042065),(1141,53332018692116),(1143,454914145604149284),(1144,1148519072331612310),(1145,1044936279962452104),(1146,1044936280767799432),(1147,12349513891),(1148,1482915),(1149,1062977070912282820),(1150,70126146975197199200444552),(1151,29620711947609596695445539),(1153,531485236082286662),(1154,1148544911861424294),(1155,572024229395619902),(1156,59380138156092),(1157,35738154573833),(1158,53332018757652),(1159,972878684850667655),(1161,17114218666),(1162,1482921),(1163,436900842579345425),(1164,8523395679382683590806),(1165,127558718357668),(1166,127558718357673),(1167,16778674351),(1168,9224480048819295674536),(1169,6174507059),(1170,86321931223104),(1171,69825297104947),(1172,3726625148993857298457),(1173,468414498119122961),(1174,973056536625236998775969464324),(1176,499958389490360388),(1177,8523710524),(1178,1148553160883396786),(1179,11602029752402043787644045980056605914803732529156),(1180,1744450650320982405170890815881220),(1181,59380540940324),(1182,6107603012),(1183,131403519082630),(1184,1153061707910537414),(1185,129208187396292),(1186,572022030372397118),(1187,100617462030489),(1189,1148544913740734662),(1190,207993875130454222513822023684),(1191,140754602025055),(1192,122607426191494),(1193,193137991266166129909121024006),(1195,16778715290),(1196,382838957232390169),(1197,3800484172986323378212),(1198,486445941139144740),(1199,64874877435911),(1200,1040457422434017446),(1201,1153052361323290800),(1202,292185285069271356831969910819),(1203,1062962223813787805),(1204,9445795929614049476777),(1205,55617081717386495296479383),(1206,382835108740366361),(1207,382851052867067929),(1208,8707903660214080315556),(1210,35737685082132),(1211,14832853170),(1213,40134926082068),(1214,9408879927316784357544),(1215,32947139699609123483566117),(1217,3837377677627759034388),(1218,292185285143130405016711774231),(1219,7969961829224420925593),(1221,486445391383535689),(1222,50583374045252),(1223,17047142519),(1226,129757876101284),(1227,125909249663177),(1228,50583374045204),(1231,1144045712696983723),(1232,463926292795432998),(1234,414377898519330836),(1236,1582191373794443236556237485244420),(1237,67626139820052),(1238,382846104058011673),(1239,53332018872340),(1240,255045572327589054522597621764),(1242,9445881513402145833161),(1243,46732801155080),(1244,463904850170945558),(1245,3837359656632314044433),(1246,30240126844950),(1248,1482916),(1249,1144019866924589109),(1250,454914145604149308),(1251,4161200135),(1252,869295345141883030),(1253,1148555359436939479),(1254,70125113957525223174881433),(1256,69826907979838),(1257,531478088451285062),(1259,454916894383218748),(1260,140203236565190),(1262,8523579452),(1263,9408663734191557648528),(1264,140754603131115),(1265,531472590490353686),(1266,67626139820100),(1267,50583239688252),(1268,4353679326865300561939),(1269,32989040255012),(1270,463904850171043881),(1272,1925298),(1273,382838957366747161),(1275,1433754),(1277,1925303),(1278,609136625549358428175966994597),(1279,35666521781434042695475239),(1280,311984466314865308045613858822),(1281,12349530247),(1282,8523395679932774949014),(1283,9408902454662783312048),(1285,31435797966661147397750805),(1286,129204026114188),(1287,8191327264457341984921),(1288,2576128491667288936085706539925510),(1289,67077390770268),(1291,3984965149811403948052),(1292,8523710556),(1294,12953493657),(1295,70730204146695338711990296),(1296,382838957232504857),(1298,436895896656183316),(1300,3837377677628564643910),(1301,67077457846357),(1302,3837386668332527419400),(1303,828755251309977733),(1304,8781690607368437842089),(1305,1112518865702125732),(1307,140204243271902),(1308,140203706269879),(1310,8781695141208057897161),(1311,50583239622676),(1312,4353927054535982620710),(1313,16778715311),(1315,14698340511),(1316,14647012061241271173124),(1317,14698340509),(1318,120408536825988),(1320,1013430877136019603),(1321,1053968771273293926),(1322,1031414485225668742),(1323,69825498669141),(1325,140203572158695),(1326,1026943871617933408),(1327,8560320698774136848516),(1328,19607695129203419520865495694713159684),(1329,633902378359595103555808583705),(1330,14966071388),(1331,16778698906),(1332,1876149),(1333,999917878961684551),(1334,1053965472738410592),(1335,1053962173263904832),(1336,1053962173263806516),(1337,50583239335955),(1339,3837107435809445978117),(1340,1582191373794443268086382813413380),(1341,22541666254865),(1342,2576128492272046993798200480104454),(1344,463926291654434857),(1345,3763460089245669244944),(1346,120960910074003),(1350,1053962173263822902),(1351,262470492148165809933201719312),(1352,486445391383273513),(1353,119688341966159519812812806),(1354,1677885447),(1356,1062976521022054601),(1357,53332421550100),(1358,1053962173263708200),(1359,12349513861),(1363,117656267997263),(1364,2150170652287092988375870247960592),(1366,35738288988177),(1371,3837233542096906035205),(1372,794703),(1373,75566940325728392431321220),(1375,1153052362061512813),(1377,12396648917279309365264),(1378,53332488708127),(1379,12953510069),(1380,204807),(1381,4353900032386247475235),(1382,53332622925909),(1383,3837251552646923583513),(1384,468400752277372933),(1385,117655663714311),(1387,106115154485412),(1388,486445941138989091),(1389,3984965149811403989012),(1390,118479416146543790589607942),(1391,100067638698036),(1392,51682885672982),(1393,8818295833249102749794),(1394,1107991623487627430),(1395,1148524020133961894),(1397,468400752277348360),(1398,163423802475811881415342080004),(1399,3837377657284981891077),(1401,247607957051727731906119254020),(1402,1148542164492017842),(1403,564532698138107373520033136656),(1405,1062976521022021796),(1406,100063477383175),(1407,6174711875),(1408,99517815881782),(1409,31433584114150981452881941),(1410,2393581841383643347899954636202005),(1411,6510313551),(1412,3837283095438648746009),(1414,35738154770449),(1415,32988905766931),(1417,1819489437118480400),(1418,1053962173935091798),(1419,125357748199465),(1420,1148518520830763142),(1421,3837377677625947004933),(1422,140200014823574),(1423,31434395847458016481976328),(1424,69825498619964),(1425,100617461899411),(1426,70126220762173494709846185),(1427,6789163018732545753224),(1429,486447590608248900),(1430,292768064196616213),(1431,5922721126019523259307649279262724),(1432,499956736397221924),(1433,4501537032622934736915),(1434,53332488216599),(1435,7084369478953727197336),(1438,15504023733),(1439,67076719550524),(1441,69825498636373),(1442,15369437365),(1444,3984965149814021595204),(1446,468429893161033796),(1447,572024230268117079),(1448,572024229194113079),(1449,69825297129527),(1450,3837386668332997222408),(1451,14499438109751106387972),(1453,531481937547378695),(1454,262469585527588075253608267780),(1456,8560302678878136598664),(1458,999917878962077875),(1459,38387305919409498479984711),(1460,135252279746710),(1461,14462634679850527547410),(1462,16778502291),(1463,2048163),(1464,454892702778163205),(1465,8707854107422362206348),(1466,212947450041573385342862540804),(1467,2109625640120602663034315274764292),(1468,160627567726412864958653021312499385942020),(1469,35738154885151),(1470,1040457421293019305),(1471,35667370430758769427931209),(1473,205521622862499596563317391364),(1474,4685909891718998056985),(1475,572022031244836955),(1476,1031425481885761669),(1478,2576170576490284032236265043787782),(1480,982954919263072627079889969158),(1482,887299847174111366),(1483,15235195044),(1484,1067461420562292834),(1485,140204578537635),(1488,6789226070776260771984),(1489,135252212498582),(1490,119988322859732790839287814),(1491,116004986986516),(1492,6161744005855139651654),(1493,8634085144973324542048),(1494,436896998315434009),(1496,3984965149812410720297),(1497,486445941139406916),(1498,3984965149811873849380),(1499,106179065827373837923690248959914928029700),(1502,2150175607069896720337866078683142),(1503,14315110302044614361104),(1504,119687567288492211101597762),(1505,119688157624837165476757564),(1506,6510305340),(1508,973056536625205464232729034756),(1509,118780098020886115820675078),(1510,4353895519991534002198),(1513,1582191373794627758048966672064521),(1514,6510329941),(1515,14462814860124271362078),(1516,33551713352943919494979625),(1517,65427452108860),(1518,270245118056128547),(1519,1153052362330136745),(1520,4353895523839958990921),(1521,35667370430758767548620841),(1522,53332622319625),(1523,140754603163879),(1524,1053967671761666148),(1525,15504023721),(1526,69823915659915026832359586),(1528,112711284588701),(1529,1031430429688012966),(1530,129208120172745),(1531,982954919004746136508650536964),(1532,3837377668281373466660),(1535,4353900032388126613551),(1536,14610258206123582955526),(1540,77380661366798129219289256),(1542,7181475900),(1543,454892702174224403),(1544,59379802611732),(1545,106115020038291),(1546,1026919682362613907),(1547,95668048961670),(1551,6107603004),(1552,1338772745269375909803418336673796),(1553,7084364974254185283648),(1554,12953501750),(1555,1153061709118619823),(1557,12282405033),(1559,8449514110450958409861),(1560,572024229798092847),(1561,64877494984711),(1562,8449545644995675234437),(1563,8560118009301033877637),(1564,1044936279962296453),(1566,900805694293991495),(1567,106114550276230),(1568,7785341243557791547526),(1569,140754603131118),(1571,69826908110942),(1572,864774695432921112),(1575,2150185509078721673959301611405318),(1576,119688157602319167339905084),(1577,120956816351372),(1580,999917328065290387),(1582,1107986675685253289),(1583,105558753910837),(1585,1112518865903722660),(1588,1144042962843959422),(1592,1148555360443310255),(1594,17114046611),(1596,9445881513402212679855),(1597,463901001746030614),(1598,4685936917165052977193),(1599,9408668240540568117401),(1600,9076667379610442473622),(1601,119988322805682997972582406),(1603,55531847393340),(1605,119988322859732790503743494),(1606,9371972910221762240575),(1608,137453651771549),(1609,14698299549),(1612,137454725513391),(1613,13540261456164526620678),(1615,22541666271249),(1616,224854423347252),(1617,262470492037476332793594617908),(1618,572024230804963375),(1620,486444290798067732),(1622,1507509),(1624,140204242903215),(1625,1148553157863170223),(1626,12349513765),(1627,6789217030038277103708),(1628,414377900465627161),(1631,963840147165290563),(1636,54429986775078),(1637,4353823461296977666073),(1638,125355600715860),(1640,121508920295477),(1641,810717758425325620),(1643,14026547292),(1647,16778698922),(1648,531454995149824019)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2479550 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ef411481870231 0x42c2c6858f1552 0x2ab45398bd504da 0x1ef42b08b1b067a) (w 0x124c534886d1856 0x1c4167808310d2 0x209c4278761000a 0x1b43d0806d00ba)) (q (w 0x6a45fb400580ba 0x144e187d680e3 0x1b402e8205066a 0x1bcc3198bc2800b) (w 0x1b60f8890480bb 0x1152041c5950019 0x16aa085c3490696 0x14ea0c1c4031936))) (q (q (w 0x61e307837f0ab2 0x8160bc8c3f0025 0x6360c6819105d1 0x6460e781bb06a5) (w 0x243a0f7c1ef0b79 0x7a459342298086 0x11440798a828473 0x165c00a428388a6)) (q (w 0x187c44c42958b3e 0x1012173c56f05cb 0x210218dc1d102a6 0x9dc123434b93ee) (w 0x188c17443698466 0xdee1e788e686df 0xce21c2c4af08ad 0x182c4e8865b0e92)))) (q (q (q (w 0x18c450943998c5e 0xf1e364831e8757 0x20121e7c4af0f55 0x9745e9421b8436) (w 0x7744dc841305ba 0x199c0ad831687af 0x104c40143d98482 0x230a1f4c5a10b66)) (q (w 0x66c47943f38aba 0xc4409782de880f 0x310a188c07d028a 0x165c537440b8b66) (w 0xc7439a44178b3e 0x52c07b44478e7a 0x2d3207bc2dd05b2 0x10cc2188b5d189e))) (q (q (w 0xd862f883610863 0x103c33e804d073d 0x11664dd88b70d2e 0xa862b78b250541) (w 0xddc38582650631 0xcbe2cd8131065e 0x1fd40b789ad0ed9 0x6e40e68751065e)) (q (w 0x25c2197c78b0e7a 0x9243a8437789fe 0x92600581db0fba 0x19b222dc47b0be1) (w 0x124c26d84a70b6e 0x18f418a85f90ff6 0x249460b8013045a 0x11ee04c873d02de))))) (q (q (q (q (w 0x25642408647142d 0x1db43fd847f81ba 0x11ee0d2856108f6 0x17c2243c4d51249) (w 0x35c09b443d887a 0x121e243876c826f 0x246a256c0d3161d 0x2944124432f865e)) (q (w 0x66c005859b0ea2 0x25bc3fe85ef0582 0xd5c1b6837111a2 0x33442b9832f01ba) (w 0x121c3fd847b1002 0xb044bd87f48583 0xb0624387fb01ba 0x2c0e68c750ea1))) (q (q (w 0x9241b983f8865f 0x1dc0a28133082e 0x137c2068b6d0ea2 0x124c31e832f0016) (w 0x20043fd821b0626 0x51616087ff08f6 0xb7412e80f108b1 0x17b427e84fb1992)) (q (w 0x61c4e9853d0962 0x183c0ee837f0aae 0x7741cb421b8aca 0xd741e942498d3e) (w 0x4c1fa42c190c2 0xc4e26a88050c16 0x13c26f80ad0425 0xdce53e8bd4865f)))) (q (q (q (w 0x2cc432d825307f5 0xf4c28a832f06e6 0x158458d88610756 0x1db453983131002) (w 0x2014305862f0026 0x7fc39d87f70fe2 0x124c26a81450f82 0x1bfc56143138ff6)) (q (w 0x29cc10681d50cfe 0xc7c08241d5865e 0x137c20a86fd0d92 0x29cc0ea824f04a2) (w 0x1a52082c493065e 0x105454786fb158a 0x1454197810509be 0x158453983d30a16))) (q (q (w 0xfd440041058926 0x1fdc3f8876d020a 0x1f043fd81ff0e76 0x15cc1304105828a) (w 0x93e0af81d083ab 0x9860a288f90f81 0x9ac1f48cd70ba9 0xe1c4e987fc86e7)) (q (w 0x200c2a4887f06fa 0x8344ad81d303ae 0x1f6430883e906e6 0x2fc1e985151646) (w 0x1fdc3f882610ea2 0x93c18984930e76 0x75440085610b16 0x1fec0a287c10fea)))))) (q (q (q (q (q (w 0x2a41e2871884c3 0x256c598820f0b56 0x2ddc221437383ba 0x7741b9819f0a2a) (w 0x6343a843738826 0xbdc3118b23059a 0x15b41b98802831b 0x93c0c687d904c2)) (q (w 0x4440ea88010ac2 0x1fec249873b020a 0x19440a287c10b16 0x2002082c7f50626) (w 0x282c4c1418d83aa 0x1fec2498365034e 0x163c082424f8ac2 0x1f040c6858d049e))) (q (q (w 0x1f02082c7f5028a 0x12420c6c14514d2 0xb02127c4930222 0x275c58d864514e6) (w 0x634400824f0eda 0x1fdc3f881050aca 0x1fec24981450e76 0x193c1b18ca2820b)) (q (w 0x179c31886330886 0x1fdc3f88a2b031b 0x1fec2498105028a 0x4145348800820b) (w 0x1ea082c1450f82 0x1c4645407b854e 0x190431f8a52828b 0x7a410e89de84c3)))) (q (q (q (w 0x21620f4c2fd055a 0x200c08b8781000a 0xc4e42e8866843b 0xd0a10ecac70439) (w 0x1884332437384fe 0x8fe344823e872f 0x21621e2c1750f3d 0xf1443383e98926)) (q (w 0x6341ac886a87f7 0xcd415a8b6d10b2 0x192441182a50c5a 0x1e7c425858b07f6) (w 0x91c4cf85d6831b 0xf2c206807d0512 0xf1426f886686b3 0xf14433835907d2))) (q (q (w 0x19a20c6c79f031a 0x904132862103ee 0x244c0b0884102e2 0x1e7c0c682a50c7a) (w 0x6361e2875f0792 0xa943af8c991081 0x294a0fbc18d04c2 0x63415281f71926)) (q (w 0x1234324418d8f3e 0xd0465641f78c66 0x294a0c6c18d04c3 0x1c8c119812f025a) (w 0x31d418a83171926 0x184402c886f0c7a 0x2c26a821d0fda 0xa940c688030f3e))))) (q (q (q (q (w 0x22320c6c31310b2 0x25fc15e421d852e 0x17a431889e70c9e 0x216459f8493183e) (w 0x6343ea884b1046 0x6341d987d48467 0x91a0c6c233066a 0x21041a5822d027a)) (q (w 0x30fc65989de8467 0x2102132c62302ee 0x1d7c119431386e6 0x634401879f0512) (w 0x294c099834a8683 0x1d7c1a085950b3a 0x6360c688030f3e 0x89a1a0c0710de5))) (q (q (w 0xb0a1acc06b060a 0xdce06f8661004e 0x24a21d9c2ab0629 0x219a0ccc0dd0332) (w 0x14401818d078a 0x31e21e2c8590f02 0x1d5c32643e984f2 0x1e7a1fdc2bd0bd2)) (q (w 0xf140c6886702de 0x645a188c0831b 0x1d8c0088007001e 0x26c049809d163a) (w 0x18a43aa8043008a 0x111c03043c58e72 0xbec17b87510e5a 0x44003800f0e52)))) (q (q (q (w 0x10c0228b1d0ec6 0x1446044159406 0x44003800f0ea2 0x105404e809b0126) (w 0x1c841e2873902ea 0xf160088007001e 0x11602180451745 0x112030c00500c1)) (q (w 0x1d52022c739078a 0xebc22f8357131a 0x137c3a284a7081a 0x10c249824f09b6) (w 0x11c0208741006e 0xad411483030e62 0xf16534875c849f 0x3c00c872d049e))) (q (q (w 0x62127c011000e 0x3c003872d0926 0x15d448e44158022 0xebc3a2835d0eba) (w 0x1d54183898d06ae 0x1034390845f02da 0x105426d84df094e 0x11c02080430452)) (q (w 0x1cb41278019059e 0x114008800f000e 0x93e33886668453 0x1eac25786710e29) (w 0x1140088007001e 0xc7a183c0050e7a 0xa74491867f0d9e 0x105e0228741006e))))))) (q (q (q (q (q (q (w 0x63417f81dd0e61 0x298c2fc861f058e 0x3bc183841705ba 0x1439e80d501b6) (w 0x1c544cc80dd0e6a 0x11430887ab095e 0x640088007001e 0x1ea420a8007001e)) (q (w 0x2dc2183c0110452 0xc1c460441781b2 0xc1e04e809b0126 0xc1c3aa8a6508bd) (w 0x3c00c80470086 0xc1e20a8011000e 0x24c25787ab1181 0x1d54022809d0136))) (q (q (w 0x17f402185f308c6 0x18f438a4415808e 0x8a43d48307082a 0x44003800f0032) (w 0x8a422584728453 0x105602a8a2c860f 0x1d7222cc6811609 0xd5c17783b10ae6)) (q (w 0x111422185f101b6 0x11c020874b006e 0x195c209447394e6 0x15cc398875d111e) (w 0x1d7223dc0450af2 0xb2c0cd88e503aa 0x17e423d83b106ae 0x10a448c8467031a)))) (q (q (q (w 0x286425583df08e6 0x11c02080430c5e 0x129c24980450c22 0x53c22c41d5881a) (w 0x1544398832f14c2 0xb1c1d8819b05fe 0x110c06d83570596 0x119c3028429088a)) (q (w 0x10340ea87150c42 0x2f5426f8a73094e 0x1d043a580430926 0xc1c3aa80470082) (w 0x1439e822908ea 0x1ea402286110e5a 0x44003800f0032 0x10c5d3846683ab))) (q (q (w 0x3c38a8621008e 0xf7e3aa8011000e 0x3741ef84a717a9 0x195c16a853887bf) (w 0xec40c6855103be 0x10a42f583571232 0x32e4224840d0156 0x1d043a5804309be)) (q (w 0x37402280470082 0xf7c5ea8493094e 0x26dc08a88df003e 0x11d40ea873501ba) (w 0x1c00780190e5a 0x184400887a90452 0x1061838755008a 0xa5c2f4831f167d))))) (q (q (q (q (w 0x36c33f86cf000a 0xdc022829f053a 0x1ea400c872d0e82 0x1040088007001e) (w 0x7544d788c083ab 0x26c04980410bde 0x1c0078019013a 0x2a410740418022)) (q (w 0x2cb415e41d5841a 0x1d4414b831d057e 0x114008800f000e 0x77c0ca873483bf) (w 0x110c0128aec860f 0x17bc14e829f088a 0xf7e0228741006e 0x116634085e30e61))) (q (q (w 0x1143a0874b0182 0x10bc22c44738e6a 0x1d043a58473135e 0xf1222cc735008a) (w 0x1d721e2c44906ca 0x29a43a28731110e 0x26343aa846d0bc6 0x1cb424980410452)) (q (w 0x3c00c81df0e6a 0xc1e1838011000e 0x2cd422c80250789 0xf7c16d82d9060e) (w 0x44444881df0e6a 0x1d4439684930082 0x44003800f0032 0x119a0efc0450c22)))) (q (q (q (w 0x1d54214862114ca 0x10c4c68443060f 0x643968493008e 0x10a60088007001e) (w 0x9446f83c50e69 0x1cb42498045004e 0x44003800f0032 0x26bc4cc8306878b)) (q (w 0x1cb424980470086 0x44003800f0032 0x16ac20983828087 0x1b3410086e10e2e) (w 0x1d54254887f0de6 0x12444b2874508da 0x1d741ed83ab0ac2 0x29a426f84db0e62))) (q (q (w 0x111c18e83df0bc6 0x8a43a0874b006e 0xc8402c84930222 0x64021843f078a) (w 0x184400981df0852 0x1cb43a880450082 0x10e008800f000e 0xf8c19f8883116d)) (q (w 0x2cfc60f864f0c62 0xc8419184290086 0xdc3a8801303be 0x11430887410e96) (w 0x6439684930082 0x5b40088007001e 0x3c00380410e42 0x5d439040378022)))))) (q (q (q (q (q (w 0xdc003800f0022 0x10e534808a8083 0x5bc3904045800a 0x1d440028729006e) (w 0x4400780070082 0x27404d80931182 0x262478008800f 0xe5a007c2a5050d)) (q (w 0x14bc31540118c7a 0x1062b3818c806f 0x16fa023c52f0715 0x14bc1c640598a5e) (w 0x26e27f818c8127 0x63204ec5b30319 0x152c0c641df8a8a 0x8a62a3818c8403))) (q (q (w 0x7f2143c5490319 0x14bc3a141fd8a5e 0xc8e2b6818c860f 0x6321c5c5690319) (w 0x14bc2bd438d8c4e 0xf162b8818c872f 0x6321edc56b0319 0x18940c643df8ade)) (q (w 0x111e30f818c8853 0x6320f8c1f10319 0x16d40c644498a0e 0xe1e1c3818c88b3) (w 0x6320f5c1eb0319 0x22840c6447392c2 0x121e518818c88f7 0x632248c5b90319)))) (q (q (q (w 0x2bec0c644b1940e 0x12ee54c818c8973 0x63225ec83d0319 0x2f9c0c644c193b2) (w 0x13964ca818c89a3 0x632273cbf50319 0x23ec0c644eb97da 0x13be4a0818c89db)) (q (w 0x63227fca3d0319 0x2cf40c6450797d6 0x1416282818c8a2b 0x63228dcc090319) (w 0x28140c645439192 0xf3629783cc8a8b 0x632031c0630319 0x272c0c6454791aa))) (q (q (w 0x152e4be818c8a93 0x6322a7c94b0319 0x98c0c64557936a 0x159e43b818c84c7) (w 0x6322b4cbdf0319 0x22bc0c6456b94b6 0xa36146818c8adb 0x64a2b7c9fd0319)) (q (w 0x6d40c641938a5e 0x14be2978920836b 0x6322b8cb7d0319 0xb940c6406d80da) (w 0xb9e173818c85cb 0x632150c2a10319 0x7bc0c6437786ee 0x636205818c83df))))) (q (q (q (q (w 0x1a20aec15d08c5 0x1cb2034c5790846 0x188c55d440b800a 0x108e003878f1602) (w 0x24e22bdcc250fb1 0xe04565457d8076 0x29600380a48b03 0x1d322c1c0070e25)) (q (w 0x1c4a84597800e 0x1be003806e8b4b 0x24fa149c0070525 0x1c3d845b3800e) (w 0x9de00382768b6b 0x23821a9c00706a5 0x1c1e845b9800e 0xd56003835487a3))) (q (q (w 0x203a1a7c007069d 0x1c52645bb800e 0x16fe003881c8b7b 0x12f22e5c0071575) (w 0x1c42044bd800e 0x18060038c408bbb 0xb7a30fc00710f1 0x1c2b342df800e)) (q (w 0x18960038c3e8acf 0xa32313c0071631 0x1c13d428d800e 0x18ae0038a5484f7) (w 0x1b2a25bc007096d 0x1c120465d800e 0x19860038b948483 0xd2a344c007182d)))) (q (q (q (w 0x1c0c8434b800e 0xf6600383d88323 0xc421b4c00706d1 0x1c1024311800e) (w 0x8fe003823e840b 0x992119c0070465 0x1c1894265800e 0xc4e0b28292800f)) (q (w 0x2e405246938686 0xbba05cc25f02aa 0x29234bc71f01be 0x8b4052469981fe) (w 0x1a9607f88da8d3f 0x310a354c3050c3e 0xf6c27646b98c46 0x1aee04e866287b7))) (q (q (w 0x1b1617b82a31711 0x64621c81910595 0xd2a365c00510a9 0xb92367c293025e) (w 0x2732172c0410136 0x9742d546df860a 0xdbe155836e8dc7 0x1b42b3806b0711)) (q (w 0x5dc25e406d85fa 0x11240f582e682ef 0xf0615783c085cf 0x1fa2232c0fb08c9) (w 0x6fc00c846513d6 0x4c18e819b0362 0x26419a86cb0efa 0x212403b8654897b)))))))) (q (q (q (q (q (q (q (w 0x1e6c0058c750032 0x1b2c3be85678026 0x12f604c84bd066a 0x1df404c83350acd) (w 0x2cb415f45678d96 0x159a37dc29713d6 0x12f417e87e9043a 0x876365877d063a)) (q (w 0x62232c2fd08c9 0x87409144bd98ea 0x2eaa091c6cb0efa 0x8cc1a5859d0b2a) (w 0x48c3ff8281043b 0x25ac4e441238f36 0xd0a2b3c62503da 0xa2418086cb8ce2))) (q (q (w 0xa2410e879a8dfb 0x1df400287ff043b 0x35416046ff90aa 0x4a06ac20b12f6) (w 0xb06313820b82da 0x82e37f820b0f35 0x1e6a160c60d0581 0x57c315470182da)) (q (w 0x2c63a801900ee 0x13844f588650336 0x1fa438087ff063a 0x1bfc3cd820b0582) (w 0x82e09187b70c1a 0x64097812d14d9 0x31d45338c9313e2 0xb06152863d0016)))) (q (q (q (w 0x1f440b6860d0026 0x4e37f879b0416 0x20cc105c1210979 0x48c3db8a5d0aca) (w 0x2c10544bd8016 0x1dc0af81e68417 0xe2407e80190c57 0x6600584c10416)) (q (w 0x6443281a507f5 0x48c3db831d097a 0x6416087d08033 0x1ffc08881f310d2) (w 0x1e6c42a8013043a 0x9dc12140138dfe 0x48e1808a9e8033 0x196c32c832b1421))) (q (q (w 0x82e1a086ee83e7 0x876207849509bd 0x2ae460084951781 0xffc20185368487) (w 0x15cc1f4859684ef 0x9da160c66f0b36 0x20ea1a0c0990ab6 0x9f42cb43e9800a)) (q (w 0x18213ec41f0cde 0x103e41d83fb863a 0xa3c466852106b1 0x9f4427840f0fee) (w 0x15d4237806b16c2 0xd6614786de84fb 0x140d9823f0fed 0x2d413e87751076))))) (q (q (q (q (w 0x1fda11fc099109e 0x32c11f427d87d2 0x26413b85591056 0x9da11fc3410f5e) (w 0x26411f88470aa6 0x100c04c8658847f 0xd0611f85e50802 0x1e4c18e81750fed)) (q (w 0x80c347805687d3 0x35c1cf80230cfa 0xaf429e82bf1442 0x26441585591076) (w 0x1d1c20183ff07fa 0x13f42f6880b010a 0x1dd2101c23f07d2 0x80c16088cf04fa))) (q (q (w 0x13d44238341109e 0x124c26c4203847e 0x2d610180b4847f 0xffc1fe85551451) (w 0x9f62b28b088407 0x32c427863d0a91 0x2c1a160c0b50132 0xb0400983418926)) (q (w 0xb0604c883b0366 0xe6a1cfc55f1451 0xfa61ab83ff07fa 0x80621483870401) (w 0x5c00a800d0ded 0x16dc00880b0881f 0x18f463885f9062e 0x5d433885dd0a26)))) (q (q (q (w 0x2c60ba80128023 0x4a0bac6730025 0x5cc00944bd8cea 0x5be0b7801282e7) (w 0x4a290c66f0025 0x106c009449d893a 0x131626280128837 0x4a261c4c30025)) (q (w 0x131c00944c98992 0x138e2718012898f 0x4a20fc41f0025 0x109400944218842) (w 0x11be2378012884b 0x4a234c4690025 0x5ec009446b88d6 0x126e24d801282f7))) (q (q (w 0x4a0b4c1690025 0x58c009416782ce 0x5f60be801282c7 0x4a0bcc1790025) (w 0x1354250401389e2 0x134e26a84d28943 0x127a213c4d5084d 0x135423a449f89aa)) (q (w 0x135626a867688eb 0x144a102c0970409 0x15e41ac44f18ce2 0xe1630a838486b3) (w 0xa82289c2fb0d25 0xc142b342a1860a 0x51e30b81468a93 0x10522aac03d1841)))))) (q (q (q (q (q (w 0xffc12444158aba 0xa0e30e82828493 0x7ca051c6130145 0x186c1eb41f38c2e) (w 0x1576040883e87af 0x11642ec456788d2 0x2022cbc0a50526 0xe7a040c40107fe)) (q (w 0x1dd2309c3ff07fa 0xbdc30ac7f7000a 0xb1615182c515ae 0x213a040c0811075) (w 0x183413b461b8196 0x32a337c55309ea 0x6ec37b46738c16 0x19ce339884e8ceb))) (q (q (w 0x9f61ff83fd04f9 0x154c13bc4f504ed 0x2ae4290861a8cef 0x1dd417b80a08d1f) (w 0x5d415187f7000a 0x1844427817f0fc2 0x2ae4347860b0c1e 0x23404282c10f92)) (q (w 0xefc1de83b9011e 0x8fc21040a19076 0x4040528067076a 0x20ec20083fd0a8a) (w 0xed2080c46d070e 0x131c05280670842 0x99c0808ab908da 0xe1c239809b09fe)))) (q (q (q (w 0x10041ff855d0716 0x152c3fb40679076 0x5fc0ff883b000a 0xef403387750102) (w 0x214047808d0772 0x32a080c673077e 0x18c207423f8c22 0x117421b843906a6)) (q (w 0x8fc4278491098a 0x7ac3f08ab908d2 0x10a41c384730a86 0x234042808102fe) (w 0xefc1de83b9011e 0x1dd400287f70716 0x4043d7883b00ce 0x19e0e7867480c7))) (q (q (w 0x149c03380410a51 0xe6c23584c506ae 0x213c3ba84470366 0x184411f827d1572) (w 0x20ec04d83ff07fa 0x1ebc2b282c10f92 0x206031882b0a0e 0x297c3628ad70c29)) (q (w 0x40616087c91076 0x141c3d7856507d1 0x19ca0d9c0631056 0x103c21d86070c76) (w 0x6cc4a185230b32 0xa8c020810100ce 0x1f2404087e1071a 0x18e04d80630582))))) (q (q (q (q (w 0xeb2040c6131075 0x1004087838708d2 0x2ae420f83231076 0x5fc1c384ee8203) (w 0x214305860f109e 0xef41dc808f011a 0x43e19180a1077e 0x20ac23485a50025)) (q (w 0x213c3178aa70c26 0x17442ed809d08b2 0x28441d83ef07e2 0x15720d9c063108e) (w 0x10041ff83b5070e 0xdd401685671076 0x20ec20083ff0366 0x204415402d80c6))) (q (q (w 0x2ae401681b38646 0x211a016c063108e 0x145a0d9c0630366 0x2742af835d157e) (w 0x182c087884f1056 0x211c050883b0bbe 0x211a087c1b300c6 0x20aa040c0630102)) (q (w 0xb408780810202 0x20ec1a0841e805b 0xe7c415402d805a 0x20ec1ff83fd005a) (w 0xb22016c063108e 0xb1441d4063823e 0x20601680b50f92 0x10e40aa80630219)))) (q (q (q (w 0x117c01680b50f92 0x18e040846916ca 0x18c22e86210c35 0x18e234802d0c1a) (w 0x1ebc423856104ed 0x117421c860100ce 0x1834065884f0c42 0x20601680b50f92)) (q (w 0x19e0338677108d 0x18e234808100c5 0x2d43e4860d00cd 0x19bc0164067805a) (w 0x20ec03382c48103 0x3e401680b50f92 0x5a4086406788d2 0x213c33385fd08c2))) (q (q (w 0x1f8423480a1047e 0x16dc05240cb80ce 0x32c2fe8461020e 0x213c31086670cd2) (w 0x19c3f0817b047e 0x32e050846902fa 0xffc080c55b17c5 0x41e016860d0806)) (q (w 0xb405a80430f91 0x4a021c83b000a 0x14a41b683a30946 0x12dc153850315ea) (w 0x22ec113825f03fa 0x11a405081c50aee 0xc0c035806700c6 0x20ec00287750f5e))))))) (q (q (q (q (q (q (w 0x213c01680b50f92 0x40406587f70086 0x19c3f0808115ee 0x234042840307fe) (w 0xefc1de83b9011e 0x1eba009c02d0c1a 0x2d943f081270d46 0x143ba846b141e)) (q (w 0x80c57b80470806 0x23441d80131056 0x21404783b9077a 0xb405a87c9077e) (w 0xffc5d48bf28087 0x156405a87c90806 0xb4306820315ee 0xee41de808d1076))) (q (q (w 0x18e1df8085011e 0x1dd43f0846b141d 0x18c3d7827d020e 0x20ac02380430fee) (w 0x186a009c02d0026 0xb43068013098a 0x20ec20083ff0176 0x4e55c802d0c1a)) (q (w 0xb62f682d30a75 0x26a2021c1f10ad9 0x4c4d840638026 0x206009880880cf) (w 0x1a1a042c01314f1 0x4c379408d8026 0x2860098694811f 0x1a6a048c0130121)))) (q (q (q (w 0x4c34540b58026 0x32e00986f88177 0x1a12080c0130d99 0x4c33d41078026) (w 0x43e00983c2821b 0x1bba08fc0130931 0x4c45b41558026 0x7160098adc8367)) (q (w 0x29820fec0131525 0x4c50042038026 0x97e0098bb6847f 0x1a02133c0131705) (w 0x4c5e142778026 0xa9e0098c5084fb 0x254a160c01317a5 0x4c17742c58026))) (q (q (w 0xb4e0098b8c8593 0x21fa177c0131089 0x4c1e943418026 0x8ee009823a86eb) (w 0xf5a1cdc013151d 0x4c1b0439f8026 0x4de009813686c3 0x86a1d1c0130861)) (q (w 0x4c34b421b8026 0x35600980d4875b 0x172105c0130415 0x226c39640138026) (w 0x5040e48a0c80bb 0x76c40c823d0816 0x50615288150016 0x19a211eca690f99))))) (q (q (q (q (w 0x14842da83b98992 0xefe22386ba877b 0x165a1e1c6eb0e19 0xc8c25e817d02d2) (w 0x121426943d3883e 0x2c345d281fc87af 0x31c1f7c33b07d3 0x1e5c13d87e487e3)) (q (w 0x9ee4098399064a 0x9ec31f86411029 0x159441789970ff6 0x156c0ff8ccd0136) (w 0xff628a87cc84f7 0xfc41fe43ff863a 0x1d3c40983ff04f6 0x7fc666855b0ff6))) (q (q (w 0x127424d814084f7 0xfe4629834e8283 0x106c2ce807d0636 0xc6e0058c93102a) (w 0x1d3c4098c5f07d1 0xc6c3e6434f8ff6 0x324c40a834f093a 0xc943f282ab0f2e)) (q (w 0x15fc0aa431b8ff6 0x1c642d4434f87ca 0x4b404181d087d3 0x1cb420281530107) (w 0x2c1528c93150a 0x10e1c6804283a3 0xa6c2f880c5057d 0x31604c80710a1a)))) (q (q (q (w 0x160a1f8c5991029 0x131433343fd8c7a 0x443cb43ff8c42 0x100e20f83b48803) (w 0x1cb2057c335015d 0xb2c44d8237114a 0x1cb211bc00b054a 0x1e5a207c89b18ea)) (q (w 0x6dc0e4872d0262 0x5040e844219382 0x10de04584318f2e 0x138c26981610941) (w 0xa9418b8641001e 0x5f4052400f8842 0x7443cb417d82d2 0x12240e8400f801e))) (q (q (w 0x10ee25384db0f2e 0x274222ec5b50bad 0x29a421b445f8c16 0xa9418b863d10b6) (w 0x1084007843b0ff6 0x2dbc2078796801f 0x2052207c2a50c7a 0x32440e8823712c6)) (q (w 0x1643cb85f3054a 0xdc2f98a4313f6 0x83a01bc40f0896 0x223c618814d0582) (w 0x1ecc0ee8c7d1372 0x72c0de808b199a 0xc9431789c10336 0xdc42986290fca)))))) (q (q (q (q (q (w 0xde207885b1026 0x17f421c86f100b9 0xb4072837d08ce 0x171444789b910a6) (w 0x9ec30582a50fca 0x11a02cc7b3066a 0x214c07c8c5908d2 0x2ab42c78a1114fa)) (q (w 0x6dc39688571276 0x27040cd81c90396 0x117c32d85a300b2 0x30c4305874f1026) (w 0x214a02cc62f0f66 0x74424481491156 0x1cb4045831b0f2e 0xcd40e481cb036e))) (q (q (w 0x17619287e513f6 0x24543d980591382 0x103c42d8037001e 0x2fc46498814801f) (w 0xa9466681bd0f2e 0xde00785150a0a 0xcbc19e826d14f9 0x136c4e0819b00ba)) (q (w 0x163c48a87b30282 0x74424486490756 0x1e5c317874f1026 0x145442b808b006e) (w 0x3e007840f10b6 0x192401bc58b0465 0xa2431781d10912 0x3c3fd840f10b6)))) (q (q (q (w 0x2742b4400f8f2e 0x176142896880b3 0x7c41ef8285043d 0x187a07cc1bd05ea) (w 0x50617f834302d2 0x31fa051c4af0145 0xf9c2e841498546 0x5cc05242338a46)) (q (w 0x9ee2ac8b7e846f 0x6d62a380fb0369 0x3c3e684e10fc9 0xb042008c5e8583) (w 0xb0600787cd10b6 0x23413683210671 0xaf2136cb7b161a 0x248c31883e30416))) (q (q (w 0x307c32689e70c9e 0x94161431b81ae 0x107c1db4027804e 0x24c40c1433d8af2) (w 0x14dc495814d04b6 0xd7428e89e31342 0xda20c1c37f09ea 0xaa40ae43698b2a)) (q (w 0x23dc38a415d8c0a 0x29da1dbc8b3153e 0xb7c6344401834e 0x177409e8133045a) (w 0xda21a5c34b02a6 0xf540ed871500ee 0x76e005834b0796 0x145c1ad83630681))))) (q (q (q (q (w 0xeac56c86490bca 0x67c14e88fe8697 0xb621b4c67f0592 0x6240eb822b04ae) (w 0x23c1a086bf06d2 0xeac1a5858f021e 0x39c0eb867c821f 0x6265ab892d05b2)) (q (w 0x23403186e10b01 0x237a115c0ef01d6 0x1e8212bc1a301b2 0x2e4400941db83b6) (w 0x25742c682bd17f2 0xd2e1378b548027 0xe9a1b4c3250df5 0xf2e25788e9095e))) (q (q (w 0xf561d083e107ed 0x11441c186e107d1 0x241c32f85e70c6a 0x2f941ea43e9895e) (w 0xdf4143855107d2 0x104426c81d30b42 0x96c2f384510a6a 0x21c4079892705b2)) (q (w 0x112c65f865f0c6a 0x18444838637138e 0xc0f243d5895e 0xf841d082ef00ae) (w 0xa0c169868d0d7a 0x13641ea80a10122 0x14d414384110aa2 0x11440e9825b06fa)))) (q (q (q (w 0x18dc31a85a105b2 0x249c07980f10bce 0x32fc43889070cbe 0x12bc2258611138e) (w 0x14cc5a74003970a 0x261432940578bca 0x17ac02b84508507 0xa0c16e42d3895e)) (q (w 0x17bc16884528507 0x1041ef87b885a3 0x15442d4857f0a32 0x16a20f2c1e50302) (w 0xbfc3b342ef8afe 0x2efa1eac8bd0eda 0x192a1f4c4af0142 0x3a1fbc57f063e))) (q (q (w 0x32b445e876d079e 0x194426a878b020a 0x4621e7c003064a 0x1ecc3bc805501de) (w 0xc0417f8bd5081f 0xf3e65683cf095e 0xb4c29885350505 0xb44195832d1506)) (q (w 0x3bc48b8457095e 0xfdc0804283895e 0x14d41c186e70d92 0x1b8404742d385ba) (w 0x17c402b85850706 0x125424682d3089a 0x334c1e7832509b6 0xb442258cbf0c5e))))))))) (q (q (q (q (q (q (q (q (w 0x18442578c470006 0x416082878a80af 0x62e0c581bb0ee1 0x158424a83cb07d1) (w 0x21340c5877f09b6 0xc043b282a51382 0x39416a83d5020a 0x311c1418057070a)) (q (w 0xf3c19586111866 0xc192832d19a6 0x15e6698cad095e 0x1c740ff81e5050d) (w 0x17ac1be85350d7a 0x115c048840f03a6 0x245c14189bd08a6 0x16845a1877901de))) (q (q (w 0xcac19684af188e 0xa5c3088afd0006 0x1e5a02bc057059e 0x22ac24987fb02da) (w 0xe02b8003064a 0x318a02bc41f0ba1 0x26c14381df03f2 0x1e2c2d683688317)) (q (w 0x5ea0ddc00302f6 0x145404541e58006 0x32b418187850b8a 0x4440f2878b064a) (w 0x7ca0ddc1bb0f0e 0x163c2c685d70b42 0x29a43c8879d083e 0x1e1408c804f00aa)))) (q (q (q (w 0x162c25e82890282 0x1e2c317872b0f1a 0x12d4229414181de 0x227c2f584f7020e) (w 0x18442b081950a32 0x8643c2419581de 0x29a43ce819503cb 0x192c50c831f0da2)) (q (w 0xad43c680030282 0x6ec3b2878b0c5e 0x6ec15282cf015e 0x3bc06e8114815f) (w 0x192c1f1836a8283 0x1e1c0a08796832b 0x2be0dd8765015e 0x50622481eb0401))) (q (q (w 0x2920ddc4930635 0x9f20b3c17902ce 0x192c2c68013018a 0x4e326855f092a) (w 0x15220f5c28d0541 0x7b431241f38d52 0x236a0f9c1f303f3 0x8060f982fd042a)) (q (w 0x5ea10ac9c90c49 0x40c42d88530146 0xbf4417821504ca 0x189213ec57903d6) (w 0x7ea13ec27d11b2 0x28e3cc87910146 0x171c0fdc2690c49 0x1a9430f82250a26))))) (q (q (q (q (w 0x7cc0c781f905fa 0xd6413280a2831f 0x7e40f581f30336 0xbf40b6827d02f6) (w 0x28c0e387208147 0x85407d81f302da 0x40c10a40a3831e 0x47410040a38146)) (q (w 0x7b405240a38146 0x47602f8c368207 0xab40f4829113bd 0x7a615689de831f) (w 0x2e820e1c2750385 0x119410241eb826a 0x17dc17541f38c1a 0x3ec17e81eb01a2))) (q (q (w 0x1552068c2af03e6 0x7a439241eb84b6 0x214a0f4c05f00ca 0x251c3e7854d00c2) (w 0x28e05187fd10c6 0x2f661780bd1869 0x4720f9c0d10e49 0xab439282fd050a)) (q (w 0x25403641f9855e 0x7ca100c0a313be 0x19410082391872 0xbf40fc89df012a) (w 0x6c40c741f38146 0x1e640e18848831f 0xbf406881e90e4a 0x346051818f0146)))) (q (q (q (w 0x85c0df83c10e49 0x7cc1ef818f01a2 0x1024051862305fa 0x7b434487868147) (w 0x3172068c2fd11b6 0x44404587d70c46 0x19ac3eb418f85fa 0x15c20d8c7cd0c46)) (q (w 0x112c1c487c7179a 0x40c11141c38c1e 0x24c39f81c7017a 0x1ac2bb81b511fa) (w 0x28c22582fd0386 0x2f607f80fb01ca 0x2f407f818f0149 0x1972081c0d10f9a))) (q (q (w 0x60c3e380690066 0xbf403680930aa6 0x183c07f87330896 0x2f404587d70fa6) (w 0x44406887cd0146 0x1c1c39f8103012e 0x3940d880fb05fa 0x100a034c0d10146)) (q (w 0x2f5a036c06b08de 0x5e408140978202 0x7bc34c406980d2 0xbf44ef860311b6) (w 0x7c41c680a30896 0x1b62bc806c817b 0x32606480ef0869 0x23a068c3570a1d)))))) (q (q (q (q (q (w 0x148426840fb80e2 0x40e29083fe81ff 0x9ea0a0c3c50281 0x13ca0bcc9a103d6) (w 0x2ed414c829b004e 0x2f720c7c2bd17f2 0x6c625685550532 0x14dc29d825b03c5)) (q (w 0x97412a83388387 0x7a6290847a838f 0x16aa0f5c63d01fd 0x29040f841c7838e) (w 0x96419c41ef83a6 0x7ce27a853917fe 0xd0a0b4c1690525 0x5a41a140b98172))) (q (q (w 0x19c405c4169897a 0x7e62b28ace8173 0x80657280b911e1 0x2cca101c1c50405) (w 0x156c4534205853e 0x9ac10842158c22 0x38414e86a0842f 0x142c32282050be2)) (q (w 0xdd2111c43f004a 0x145c1ad8643040a 0x27a2112c49709ea 0x8c1074265853e) (w 0x2d341ba401d803a 0x9d62f5842f04d3 0x9f63188633011d 0xeac324858f0195)))) (q (q (q (w 0xa1e0ad83d68507 0x542146c0050115 0x3ae07581470966 0x314286845b011d) (w 0x16342c782bd13ba 0x80a0a3c62f1266 0x75411541518cfa 0x2d5c12e819f05ba)) (q (w 0xe0437381890cfa 0x7742098a8119c2 0x3aa0c4c5610c22 0x125416440eb865a) (w 0xaec06982e10a32 0x80e0e989bc833f 0xa4642980030fc9 0x243211bc163046d))) (q (q (w 0x28940cd8c1101a2 0x18843f340d18926 0x9640f142a18c46 0x966245844283c7) (w 0x24422a814d17c1 0x70c2aa86bd0866 0xdfc29b825b16b6 0x12ac5c341c38c1a)) (q (w 0xabe0288118855b 0x4840058c750e7d 0x16d43f941218f0e 0xb4600287688593) (w 0xd7458d82750885 0x9dc5e442d38ac6 0xb5630b832d038a 0xbae24986830505))))) (q (q (q (q (w 0x17942f389ff030d 0x214a0c3c37f0c22 0xd52196c77b000a 0x143bf43398892) (w 0x3400a835086b3 0xe1c42f4369802e 0x38a1b5c561162e 0x1342071c0ef1796)) (q (w 0x1b3c01b43758ce2 0x309c0b340379456 0xf163068902870b 0x18bc61883270731) (w 0xd8c4f28860864f 0x88e30882228733 0xefa1e5c32309fd 0x28e21e7c521098a))) (q (q (w 0x18343058783013a 0x20c5b6833887ab 0xf543b284cb099e 0x1e0c307877b0bf6) (w 0x2643b4860d0c16 0x17840f0877e8107 0x1ae219cc49317b6 0xf2c3b983390a42)) (q (w 0x182c3c1809d0106 0x1de4306860f0ef6 0x1db417982008107 0x1da415186090106) (w 0x20e30587830132 0x104100c5990465 0xce6063876c8467 0xf2e31788a9024d)))) (q (q (q (w 0x18840ae819108c5 0x49c2538c470f06 0x394209877f059e 0xdf410a85ed05ba) (w 0x18442ad81dd0a7a 0x741328b7482bb 0x11d42498445071e 0x574393876f0ef2)) (q (w 0x14f427e85eb0896 0x18442ad821503ba 0x64615485c882bb 0x1dec2278bd50ef1) (w 0x77416e853d02ba 0x18442ad82150bda 0xf56058876482bb 0xf521ebc26516f1))) (q (q (w 0xad4403415d82ba 0x7fc167815d061a 0x1d9401b8c4882bb 0x9944a643d5967e) (w 0xf543bc43e9803a 0x57410a85e50ed2 0x1d9425e800687ab 0xb3c0ff830b1892)) (q (w 0x8ec4a643f78ed2 0x30410a801d09fa 0x7742ad8c7b057e 0x1c9c3b78403852e) (w 0xf540ae83f70ed2 0x2c7c129806282bb 0x2dd21eac113003a 0x215a1fbc3f315a2))))))) (q (q (q (q (q (q (w 0x173c10a84130476 0x4ea204c55b0c22 0x2c43ce440f8b7e 0x744bd44119002) (w 0x90c370867f0702 0x3bc1fb83370822 0x225429e84fd09f6 0x1d6c670821510ea)) (q (w 0x156c3088413103e 0x90e0ae840903ba 0x19f405d801d14f5 0x2c4a204c6e70dda) (w 0xaec0ca44218122 0x1b9435881af01ba 0xe8400e887d0cf2 0x65602a80ad12f6))) (q (q (w 0x10540ca83d512f5 0x65601d81dd0ab6 0x19f4025801d0235 0xfdc0ca83810dce) (w 0x13f42ad81dd0076 0x85429e88750bca 0x184467088950b9e 0x90c28481dd0ab6)) (q (w 0x3bc44a419582ba 0x5740ca81dd0ab6 0x44418e840282bb 0xec30885cf02ba) (w 0x6560ee855b112a 0x193458683e50365 0x282121c64b178a 0x6bc05286b1014e)))) (q (q (q (w 0x834568822d025e 0xcdc18b83150f3a 0x6543e982a50486 0xb3c1908c8d0c7a) (w 0x52c01d86110b9e 0x13f42f281dd112a 0x156c43a821509f6 0x8740d941958826)) (q (w 0xcc400182ad0702 0x2ec05a86ed0db2 0xec308853d0b9e 0x21d40ee88950296) (w 0x65410a84fb0ab6 0x2004008879c835f 0x876195801190da 0x1dc0af869f0031))) (q (q (w 0x1e74005884d0e36 0x6bc05381d50336 0x2254072815d043a 0x20042ad887503ba) (w 0x189200cc413032a 0x4141448245045a 0x6600c859b02ba 0x8340ea82530841)) (q (w 0x6540cd8018832b 0x77444a814b0076 0x85a00cc55b10ea 0x12fc26e41958092) (w 0x6bc1e18380835f 0x14e1a580ab00a6 0xe040008395165d 0x1ad437681af01ee))))) (q (q (q (q (w 0x24405d870d0d5a 0xc940ee8053016a 0xcdc10840018642 0xe0406083951102) (w 0x1ab437681af01ee 0x14c05a80bb0e1a 0xec0ee855b0c22 0x419083250296)) (q (w 0x14f4209815d0222 0x22540a5803b0c22 0x85427e85ed03ba 0x62ad88750032) (w 0x84433f8be50119 0x2841ee405395a2 0x3c4227805304de 0x6419080010436))) (q (q (w 0x21d401d814b09fa 0x22542e782150a7a 0x60ee855b0c22 0x21b200cc55b10e9) (w 0x3c3e640538826 0x2461bf853c801f 0x1e2a050c7cf0f8e 0xc7411d40ab82de)) (q (w 0x5ec05540f1869a 0x854000815d01e2 0xed40ca85da8157 0x20bc237841f0ae6) (w 0x40ae859b0156 0x18442ad81dd0122 0x2014078885a8123 0x14f42f2844f0cb2)))) (q (q (q (w 0x12f42908c7b042a 0x40ee855b0c22 0x244055885681e3 0x24610a84f501e2) (w 0xaf444081a307ad 0x5ec3fe40ab852e 0x85427e80ab063a 0x57408881dd0c22)) (q (w 0x2443a988170002 0x5ec0ae40918126 0x4843eb40f18002 0x1f040508019064a) (w 0x5740ee855b0c22 0x28653480f10122 0x18f418a822d02cd 0x1f4c4008c8d054a))) (q (q (w 0x3c405080190826 0x40ae82cf0122 0x28619a89c28123 0x1964050817b1009) (w 0x13f425384c50156 0x173c10a81270bca 0x156c30882cf15fa 0x11ac225811103ba)) (q (w 0xa5c0ae80010122 0x2ac0ce82bc8143 0x18f408140ab852e 0x24400c83250fae) (w 0x1f0200cc0a10002 0x29a4050801901e2 0x11ac30883cb00a6 0x660ae80010122)))))) (q (q (q (q (q (w 0x13140ae846b024d 0x6600080910032 0x2c43b280ef0f31 0x14e0ba8669098a) (w 0x24602783a7163d 0x2861a4834d0a75 0x1502078c1db1385 0x13b2081c25b04ba)) (q (w 0x7c02d412187ce 0x3745128493136e 0x16e16a82d6803f 0x49e169835d0449) (w 0x7541068b3104e5 0xd0436181d90a72 0x576306855b0202 0x307c0cac39b09bd))) (q (q (w 0xeac1cc89d7161a 0x282c48641af8926 0x29ac01641d98926 0xb644789b901ca) (w 0x1dc210ac3591001 0x5400682178816 0x85610a88568437 0x8763f280050ed5)) (q (w 0x88c54d423b8fb2 0x45c3c78205021e 0xd1408882b50c9a 0x76428583650dba) (w 0x1cb40cd849305c2 0x72c38d809f0ac2 0x43c0ee82648487 0x1c54211854f04b7)))) (q (q (q (w 0x18b4319862f1356 0xd540ec83650486 0x124c36e834506a2 0x27c2b0819b0e5a) (w 0x1e3a04fc1cb0e36 0x183c3088725130e 0xd441a989c1013e 0x183c04f89c08487)) (q (w 0x27e121846d0e4a 0x44415a8107117d 0x111457f8399017e 0x10ac22183650756) (w 0x88c0fb42438926 0x11142218243183e 0xad42498ad315fe 0x1c12121c42b0222))) (q (q (w 0x154c07c409f813e 0x8bc1dc80a484df 0x10944f085f50b12 0x16bc2ca83bd0bae) (w 0x4dc160422f8c72 0xaf41a380270532 0x2a440d288110b1e 0x154c60684f516b6)) (q (w 0x16d44b342ad8132 0xc5c54e812f0b3a 0x27ac3c2819b1922 0x16ea15dc31d0f4a) (w 0x31d41188315025e 0xd82160c317110a 0x2645ad8297030e 0x1e240c3c4f50aa6))))) (q (q (q (q (w 0x114216ac7910f32 0xdfc13d83a3129e 0xb8627a855316b6 0xc242ec8ae3043d) (w 0xad420f806d0af2 0x8dc16a43378132 0x188c18e8c0d0b6e 0x5c10d43498c42)) (q (w 0x175c261859d0437 0xd2629083490cd2 0x3454681870e09 0x5e00b8015162a) (w 0x19a42eb84c30b3a 0x16dc0b341878a42 0xc746068349030e 0xb520c3c6210c46))) (q (q (w 0xcdc0c385c30582 0xcd431080930336 0xab415d82850342 0x17e42f986230ca2) (w 0x8bc18e8c0d0d82 0xb062a984f50a42 0xb0433484c3002d 0x68419b81870836)) (q (w 0x188404983350336 0xab415d82850d82 0x188c18e8c0d0ca2 0x148411785f90be6) (w 0xd9a00bc55309ea 0xa6406182e1026e 0x1f6c150858f004e 0x24ec47282c3057a)))) (q (q (q (w 0x2d6c311801713d6 0x154c18e8c0d09ea 0x92200bc5210132 0xcec08c88a3161a) (w 0xf1429c83930362 0x63c0e3827b03e6 0x292409b8719129a 0xd1c01382990186)) (q (w 0x239416182bd0b1e 0x13d45ad89eb1276 0x2642a9831d181a 0x1b8c0f18538804f) (w 0x19f438c86b70676 0x2645ad829b1492 0x6840d484f50aa6 0x5640c940c3834a))) (q (q (w 0x20ba0acc2ab062e 0x2920c3c773000a 0x199c10d85b7099a 0x1cb20d8c9e10cca) (w 0x10141e841c7839a 0x78e0998c750016 0x7ce1538c8704f9 0x8be19a82970af5)) (q (w 0x86a124c14503e5 0x92213dc9fb1926 0x8c410b4249895a 0x76e0ed8804842f) (w 0x76a14dc22d0489 0x10020edc85b000a 0x6262b0818903ba 0xfb40598573084d)))))))) (q (q (q (q (q (q (w 0xa242eb85d30496 0x2cdc0e5859b0ce2 0x14540e580010b42 0x2ce16781ff0222) (w 0x2b2418e8ba504d9 0x41400287cd1026 0x12c20e5c1db0166 0x1c3c8426d8082)) (q (w 0xd5c5198c42800f 0x1540fc83a10336 0x174c2068573000e 0x156c0ee85a10bae) (w 0x19c4144826d0002 0x166c059830b0396 0xb3c0ff81db0222 0x7fc08884e8800f))) (q (q (w 0x2f2436140b3859e 0xe402582730456 0x2cc410781d5041a 0x156c0ee86110142) (w 0x26e40a7839e8397 0x2bcc1fb80ef08a6 0x3384050804b040e 0x17b429d829d0bde)) (q (w 0x3bc64f41d583ba 0x95420484210702 0x14ec0ea86f50422 0x338405085ed053a) (w 0x129c04840a183ba 0x52c12e8669047e 0xcd4050888f05ba 0x1d6a048c5a103ba)))) (q (q (q (w 0x242050c03f1502 0x76c33880b3056a 0x2842ad80010512 0x29c21340918c22) (w 0x95421085d907d6 0x1541f983970dea 0x16840ee81ff071e 0x15404881ca80ab)) (q (w 0x19c419a80010142 0x16e2000c28903b6 0xe941d4800d002a 0xfac4f0863b1736) (w 0xc8c1ba847b0a36 0x56223809d0ce2 0x404e84471885 0x600381db0ce2))) (q (q (w 0xb12003c3c70389 0x1564a284ab194a 0x912048c2ab02ed 0x28ac2c58247005e) (w 0xf44078862f0f2e 0x190409c84f116de 0xc640bd8289090a 0x1752017c625045a)) (q (w 0x11c22c81fb0a7e 0x1e64293846708da 0xfb4640857b0006 0x167407882870be6) (w 0x33c489831505be 0x4ec15980cd101a 0x5941168319005e 0xa2419a817b0c4a))))) (q (q (q (q (w 0x15840cf8ada805f 0xd0c2e68c38808f 0x6c023878505f2 0x290c2df817d014a) (w 0x1cac1448957148e 0x1e742c5802f0eca 0x19045b784770b36 0x2862ca859d0f2a)) (q (w 0x1d940ff801f0f2d 0x11a419e40b3805e 0x66405787910f32 0x17e4658879703b6) (w 0x195418a80310052 0x6fc059817d045a 0x166c3ce802f0eca 0x16542ce87950c82))) (q (q (w 0xa619a80a10af6 0xc2c3c2804702d1 0x11dc2c5872b056a 0x105c2ca859d0f2a) (w 0x166c3ce80a1045e 0xc5a023c02f0eca 0x11c01485bf0b7a 0x16743ca864116de)) (q (w 0x120449b40298b2a 0x292404c84db0416 0xcc2023c683011e 0x27b408180ab01e6) (w 0x183400c81dd18f6 0xbec1e6836e8143 0x1b5a059c63d0766 0xa5c05082bd1906)))) (q (q (q (w 0x1cac3b280b30f12 0x1e843c283350f1a 0x188c1ff81588143 0x27cc475878902ea) (w 0x35c050811101ba 0x93a050c7a10c7a 0x64c0ac81090042 0x18f44ab86230166)) (q (w 0x1d9406e8a7a8043 0x40c0a5823f005e 0x1e2400c8c7b13da 0x1cac3d080a10042) (w 0x2aa010c785066a 0x1e343958111005e 0xc2c5ea81688143 0x7744f686570142))) (q (q (w 0x18343c480af0032 0x2860108785056a 0x54c1228c150275 0x1e5418c859d132e) (w 0xbc42fd8641079a 0x2ae4fd82ab0326 0x290c3cc8bad02f9 0x1e4405585f30c52)) (q (w 0xa2408a897b01ca 0x3740508785056a 0x5ec5a187988157 0x2840558765032e) (w 0xbc59040218042 0x28436587a08143 0x84140817b060a 0x66c01482448143)))))) (q (q (q (q (q (w 0x27243c489f311be 0x4540728281045a 0x84050876501ba 0xa400f817c8053) (w 0x840ff80a10eca 0x14c57087988043 0x13c42db84a7098a 0x5a4179817d0f12)) (q (w 0xa601087870dfa 0x1e143c480010ec9 0x1e1c17f82f30602 0x14e3d080290042) (w 0xa63d080010051 0x1e1401082190f0d 0x2e457340298052 0x14c3c482a311e2))) (q (q (w 0x1e8401087870052 0x1e8418986ca8053 0xa6014876500a6 0xb340db8c130e41) (w 0x14e01087870246 0x2fc0ae8a5702d1 0x7240db8b1b0e42 0x86416687850336)) (q (w 0x154c27a858d0b1e 0x1e1c19a878d0e56 0x14c3b280290042 0x73c154872080a7) (w 0x1e7446982cd058e 0x14e010878700a6 0xa43178a2b02d1 0x1b4c065405380a6)))) (q (q (q (w 0x125c24780a1863e 0x2ae3178a190c96 0x1e341418a690f39 0x16441ae81888167) (w 0x1ba405983bb127a 0x191c18f86d10da6 0x168c05580af0c5e 0xbfc3c2872b0032)) (q (w 0xbcc3c483010eca 0x8401480530f0e 0x622059c78d066a 0x193460f834f024e) (w 0x2bc2d180ab0166 0x1e243b2855b0032 0xbfc17983010f0a 0x1e1c014862f00a6))) (q (q (w 0x1e3439583350042 0x2f642d540218c1a 0x15fc0808717044a 0x641a78497091e) (w 0x123c030860d0ab6 0x2204033843c8053 0x18341b9829701ae 0x1cac0148785106a)) (q (w 0x1e2c00287650f1a 0x190c24784970042 0x2a7c0a4840e8053 0xbdc5338b2316de) (w 0xe12029c63d0f0e 0x124c00287650a42 0x1843d086230c7a 0xa43c480210f16))))) (q (q (q (q (w 0x1e4423887848053 0x30416e89c503ba 0x29a407087890f3a 0x41c01280530d4e) (w 0x18cc3188a3f07c6 0xad432689e70bd2 0x143b2860d0f1a 0x843c580610f42)) (q (w 0xc6c3c340678052 0x1e34395802900ce 0x9a411180088053 0x13d41ad8205021e) (w 0x156c32386450c1a 0x1e8402987888013 0x29a43ce828d0012 0x178c3c2878d0e56))) (q (q (w 0x1d94014831d0f0e 0x26010878b000a 0xb419284a50f41 0x642d0855b0c1a) (w 0x13145a987a08053 0x178c3c2402d894e 0x1d94235802d0052 0xa6010878b000a)) (q (w 0x1d9401481170f11 0x1e1c010878b000a 0x125c31880968053 0x193c3258c1f029a) (w 0x1e4461e851d13c6 0x184004860d0f1a 0x24ea016c0210f16 0x1e1c5a2879d196a)))) (q (q (w 0x4941d740538012 0x143b2846f083e 0x1e441ab80210f16 0x2427a898b0a2e) (w 0xc0c3c282090ab6 0x1e1c152809300a6 0x1e2c00287650052 0x45c3c340298042)) (q (w 0xc0c12d878480a7 0x17243ce8553196e 0x18cc6088443004a 0x14c3c48a2b0bce) (w 0x1e1c0148493054a 0x1d94306878d0e56 0x24010878b000a 0x4b))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,7121010719334940876825),(1,69825498636343),(2,5704785945),(3,314456115116164926995905511430),(4,85769222676565),(5,1335453),(6,128657491853445),(7,17180557364),(8,125352782102592),(9,302087898541575205822409383942),(10,9408744807231657410662),(11,77078134155931315805364277),(12,60480052191273),(14,468396903785209861),(15,436895896656216089),(16,106113341907029),(18,85768819875892),(19,4649043432866125881380),(21,8560226109437932511365),(22,60452046828806000131874876),(23,869280500257628213),(27,869281047933362261),(32,15638241382),(33,1071982617677865062),(34,99514325835841),(35,95043827631324189314992213101654527154276816144875524),(42,21103969179240354066210739760404758534),(43,9445804952208547586144),(44,1153061708178464870),(45,21102833208305177705690436478886264836),(46,1153051260939215017),(48,69824693149756),(49,163424709612943488351884935172),(52,6752319071829623316532),(54,905332388095271008),(55,574464631271698236443916009613),(56,119989614136321549866778630),(61,12148088995),(64,18112881600836621668677578244063543300),(65,100615515463704),(66,163424709612975018497213104132),(69,125352848924696),(70,1783450743219552262),(71,1783483732595408962),(72,106115154255974),(73,14362927207),(76,974901),(77,15369789542),(78,17114718310),(79,54709870771772868245856328),(80,32039854976030800708345908),(81,100616656592982),(82,11678236816),(88,12953296992),(90,1805968741356404742),(93,1841997538375368710),(94,9408663729242681507942),(97,171519927288435408734588848687888036421669),(98,8052418702966253915166232799387654),(99,83571407069208),(100,119989208389033215431745559),(101,1837526928123854914),(104,8560320627847918428180),(106,2474711493702188371379720393269254),(107,46733271146515),(113,160630226608409319519566150775684569669638),(117,572010482681241625),(118,65300800039084272446061023127299735556),(120,139646432944181),(122,1126000522693910612),(123,688330328327437770552456183826),(124,100617462030438),(125,2150185509078647855449013489909766),(126,118208037331091),(127,140204510593120),(128,1769972933713297474),(130,105559626350633),(133,64877025058838),(134,1751958535203815490),(139,12282405017),(142,8560118009301034016901),(143,32040076413534074370097218),(144,8707908163812567130214),(148,100067035119783),(149,4686004453566807679023),(150,923337440017752197),(155,2150145890765781392725942449782788),(160,968384432145981542),(162,982954919004800188500741865478),(163,314472437016704794838673276934),(168,1416257944351127874002426289137878434924511236),(170,4021867644610805334082),(177,10671595616),(179,11678195808),(180,12953518176),(183,10537345120),(185,10537279584),(188,1315884179831969530346907214614195100960571396),(189,12953264224),(190,12953436256),(191,529870376669163829950157144080),(193,2555875795345253617333169390428166),(194,292766962805800977),(195,109961363914817),(197,4827797863493787298636242756108390),(198,140754603130982),(199,257522056647681663110960414726),(200,15369412755),(202,262472608174232548351396036624),(204,454910296507981849),(207,147019264522554177662047339304984873320452),(215,30528955996461942887120937),(216,633902378359595167881735831617),(217,262470491963644309505084358662),(218,8449433037409784758374),(221,3579051192555890188294),(225,1159778962943571528766736403032183491249963012),(227,1031415035249967188),(232,120958427045972),(236,3837377684225969913892),(237,17046683673),(239,9076870068534930620518),(240,1031407881914130456),(241,140202498285725),(242,106115020062760),(243,125904685727877),(244,9408776336827094974560),(245,17113596000),(247,55314591999032214910992485),(248,100616656707686),(249,1783480984286019644),(250,8707908163813707972808),(251,7248552027),(254,14610393299268996825094),(256,9445804950009323208909),(257,91812912341014),(266,125357211713636),(267,584360897514491699811400695873),(268,12953493673),(269,1053962173263577153),(270,100065759207478),(276,9076870068534930358374),(280,1062946280425365637),(281,9445804948359854268518),(283,11678228576),(284,6789226070776596381832),(285,105565331324982),(286,15368618036),(288,9445881521099733450896),(289,35560520382238844951607293346256166967),(292,250093206822035454981455421446),(299,247727119315181573),(300,436899197338927172),(303,10967348041037323117371441203246055428),(304,17248559285),(305,140754603040870),(306,531454995149791251),(307,25087498400989216531152900),(310,9408902453010965594214),(311,824258248953372773),(312,139650124816510),(314,2109620688360445503514210801336324),(315,163424709428498568361369796612),(317,7527095838672378069057),(318,217711557312578),(321,15053092658833045274690),(326,125352849088577),(328,963870384339034196),(329,12953460894),(330,130307497607315),(333,129754184671396),(343,40133852315665),(356,8043591157540055138444),(360,810731501515186228),(361,250091696365773243590698541062),(363,34088551759894),(367,112711351648396),(369,13423386765),(370,140203101831270),(371,140199075274854),(373,123315119623181584432799810),(374,207993875831552096154192756740),(375,1648378493828644910),(387,100067035111527),(392,138003474915485),(396,1392794),(397,3394583751818794672134),(401,15638012006),(403,571993440922337327),(406,117657945423937),(407,31435650392684366317953041),(412,105563317854232),(416,262470491963644302907209203716),(418,89070240825411),(423,4095668131704727093314),(426,124805442584708),(435,207996898847158477818741964804),(436,128657491853511),(437,8412611571668608532521),(441,46733271146501),(443,1062975417483559014),(444,125357748953220),(445,9113520335361215348888),(448,179226167279687),(449,179227241021511),(451,118210990497894),(452,14362935495),(453,128108474212454),(454,16577388646),(456,1126035161941237907),(460,55531511914573),(461,32039854998554296940249104),(469,7181475932),(470,2048768509300564448245748093591558),(475,139650326241406),(478,140203705901152),(479,1153061709118423142),(480,9076626847212990832787),(482,60480052568134),(487,1148555358362189920),(488,120407396073604),(489,110513871437920),(492,9445881521099733614736),(493,1062975419295539302),(495,15637749862),(500,160630558854513990077229373878108516687878),(503,314456719652857205905453948934),(504,1067481769916973140),(506,1031429879932190872),(509,69824693149749),(510,140200014749840),(512,3837377653436489867269),(515,1044936279962222629),(520,125351037239360),(521,495452590638030889),(523,454892702778204165),(525,14027432032),(527,14027399264),(528,2361403943107344596998),(530,14026940512),(532,16577650790),(536,815204314749870105),(547,17114783846),(548,15235047526),(556,16040452198),(557,4501537032623471943730),(558,1153052362329948318),(559,8523595838),(569,1031442525658071142),(575,3837377677626752401433),(577,140753461944465),(579,8781442908838841098342),(591,121510666272865),(592,14832336993),(598,32988905807891),(604,1062975419631042662),(605,1062975419899781222),(606,17248559200),(608,140203102093414),(609,140202699612256),(610,140202699579488),(612,140202699120736),(616,140754603163750),(618,141304291393633),(619,101167217803411),(624,454896551404675113),(626,129757741351014),(627,129207046316134),(629,69218936178212807294337126),(630,1062977070777794662),(640,129208187396260),(642,1925222),(643,15369314406),(650,15369412710),(656,17249067104),(661,1062975421309026437),(663,9224480023530461003879),(683,9445881513400602271846),(693,140203572158566),(695,609136625364764877852272533606),(696,1031433178601300070),(702,212945636025510547506212257796),(707,8449532113851935424645),(726,105563585749045),(729,16040468638),(730,1450142),(734,14698307716),(740,15369412786),(741,9224480020230516654212),(753,12148088985),(786,12953436313),(787,140200014749849),(789,125904618725509),(810,96218610172044),(816,108312969625746),(820,140754603065566),(833,69825498677339),(836,11678228633),(840,92369178402948),(846,14757800630218742456338),(847,11476910224),(853,3252503),(855,3350807),(857,3252517),(867,1148538865957134493),(877,69823350890549),(878,89070240825351),(893,292768064666525749),(894,140200686035097),(912,89070912028804),(918,89070240825428),(927,810737003167514676),(936,864780198695960640),(970,128657491853468),(989,129753714761861),(1030,14631403667),(1032,3837377668281373466665),(1034,128657491853396),(1040,34088551882774),(1042,1026913084486623269),(1050,92919202783284),(1081,92919000891444),(1088,32989040254996),(1089,53332488364049),(1092,127558718603428),(1093,127558718603445),(1096,436899745752399889),(1101,12148162693),(1102,69825498677279),(1109,69825498677335),(1128,47834460618772),(1134,10201096245),(1135,30240126828564),(1143,454914145604149284),(1146,1044936280767799432),(1156,59380138156092),(1157,35738154573833),(1158,53332018757652),(1162,1482921),(1165,127558718357668),(1167,16778674351),(1169,6174507059),(1178,1148553160883396786),(1181,59380540940324),(1182,6107603012),(1196,382838957232390169),(1199,64874877435911),(1203,1062962223813787805),(1206,382835108740366361),(1207,382851052867067929),(1210,35737685082132),(1211,14832853170),(1213,40134926082068),(1223,17047142519),(1232,463926292795432998),(1234,414377898519330836),(1238,382846104058011673),(1239,53332018872340),(1243,46732801155080),(1246,30240126844950),(1259,454916894383218748),(1262,8523579452),(1264,140754603131115),(1265,531472590490353686),(1266,67626139820100),(1267,50583239688252),(1269,32989040255012),(1272,1925298),(1277,1925303),(1291,3984965149811403948052),(1292,8523710556),(1294,12953493657),(1295,70730204146695338711990296),(1301,67077457846357),(1303,828755251309977733),(1307,140204243271902),(1313,16778715311),(1317,14698340509),(1330,14966071388),(1331,16778698906),(1332,1876149),(1335,1053962173263904832),(1336,1053962173263806516),(1337,50583239335955),(1341,22541666254865),(1346,120960910074003),(1354,1677885447),(1357,53332421550100),(1358,1053962173263708200),(1371,3837233542096906035205),(1380,204807),(1382,53332622925909),(1389,3984965149811403989012),(1391,100067638698036),(1397,468400752277348360),(1399,3837377657284981891077),(1401,247607957051727731906119254020),(1407,6174711875),(1409,31433584114150981452881941),(1414,35738154770449),(1419,125357748199465),(1424,69825498619964),(1429,486447590608248900),(1439,67076719550524),(1444,3984965149814021595204),(1448,572024229194113079),(1451,14499438109751106387972),(1453,531481937547378695),(1459,38387305919409498479984711),(1460,135252279746710),(1461,14462634679850527547410),(1462,16778502291),(1463,2048163),(1465,8707854107422362206348),(1468,160627567726412864958653021312499385942020),(1469,35738154885151),(1483,15235195044),(1484,1067461420562292834),(1496,3984965149812410720297),(1497,486445941139406916),(1498,3984965149811873849380),(1506,6510305340),(1524,1053967671761666148),(1528,112711284588701),(1532,3837377668281373466660),(1542,7181475900),(1543,454892702174224403),(1551,6107603004),(1553,7084364974254185283648),(1569,140754603131118),(1582,1107986675685253289),(1583,105558753910837),(1594,17114046611),(1597,463901001746030614),(1601,119988322805682997972582406),(1608,137453651771549),(1609,14698299549),(1615,22541666271249),(1616,224854423347252),(1620,486444290798067732),(1622,1507509),(1627,6789217030038277103708),(1637,4353823461296977666073),(1638,125355600715860),(1640,121508920295477),(1647,16778698922)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2479550 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x112c016809300d9 0x2424002876501ee 0x6043c286ab0c1a 0x320c15f80df035a) (w 0x125c13e80710d66 0x1cac3c680d70c9e 0x2432585e9057a 0x94010878b063a)) (q (w 0xbf462e81668053 0x1e1401487890c46 0x17a413e82bd1906 0x35c327864b092e) (w 0xc7403089090f42 0x1e343958009004a 0x843c580050eca 0x67414c82bc8013))) (q (q (w 0x962548acc8043 0x256456d86471349 0xadc326402981ba 0xbc2d6402d8bd2) (w 0x2fe4220802c80a7 0x1d9402982bd0586 0x7fc3ce88250052 0x1e84290818c8053)) (q (w 0x2cfc0bd878b00c2 0x1e241c685e900a6 0x13b2016c009052e 0x1d944b783570b36) (w 0x2402085ef005a 0xaf40298764805b 0x5ea016c02d12da 0xa2413687a11642)))) (q (q (q (w 0x19e029859b0012 0x1840dd80ff0f41 0x1cac02980670f16 0x2222036c0090f1a) (w 0x26c020802d0336 0xf4a014c0090052 0x1406e878b01a2 0x155a016c7910012)) (q (w 0x2cfc3d0841f0a42 0x1b43c5862d00c2 0x1d94029859b00ce 0x15943ce8791005a) (w 0x2401485510ac2 0xb600485148053 0x13242ce841b08b9 0x98c334863b0f2a))) (q (q (w 0x19e290809d09a2 0xf6426184830f29 0x2742238521077e 0x24d2036c63d0a0a) (w 0x1e84152809d088e 0x1e2c0168009051a 0xde204bc0290f0e 0xfe412583230066)) (q (w 0xa2c20e80750baa 0x56c34f40338b3a 0xcc51b8317062a 0x1b425080970f2a) (w 0x274282863d054a 0xb414687a1088e 0xa43c380090f16 0x1d9416987908067))))) (q (q (q (q (w 0x1e3439586fd002a 0xa2424981ff0012 0x277465082ea802b 0x1e3400a87a10c5e) (w 0x1e1c0198493066a 0x19c3d040158052 0x1b6004862f00cf 0x5a418080d50ec9)) (q (w 0x15843c6872b00da 0x1b41e9879080db 0xa43c380150012 0xb43ce40158066) (w 0x560148787002a 0xa622c822d090d 0x1e14147800902fa 0x540f2402d802a))) (q (q (w 0x54016801f0f0e 0x2c840178834805b 0xb43b280150f0a 0xb6016876502f6) (w 0x111c04e86711885 0xb6004802d0f42 0x4740de84d70e41 0x241ef82e7050a)) (q (w 0x1e2c00287650606 0x1e8400a8785005a 0x56016878b008a 0x14c03081bb00cd) (w 0x143b280150f0e 0x1e34395802d0f16 0x166c27240098012 0x260048796802b)))) (q (q (q (w 0x203414280750495 0x8b409c8135014a 0xb61598315062e 0x68c1f48b0d00c5) (w 0x1bec63d8321033a 0x183444089eb03ba 0x3140c7402f8ab6 0x109404e85d88067)) (q (w 0x272022c5510aa6 0x76c3c140538aa6 0x3f4121886280c7 0xa941c7889b013e) (w 0x1fbc4c780090016 0x216c0028783022e 0x140b7878280cf 0x216c033806d8012))) (q (q (w 0xc041db406790da 0x2203ac1db0f06 0x1d440240978162 0x69c13a406780ce) (w 0x27e24981d90886 0x27c03a806d1009 0x1584033883906ba 0x209c13887bd10da)) (q (w 0x19e534885b0ec2 0x22036c5611021 0x5bc004407582da 0x216a031c0630157) (w 0x1d8403180f10376 0x18e03387d7104e 0x75c46f8b031379 0xac1654067833a)))))) (q (q (q (q (q (w 0x2be20f81e88057 0x2c63d380050f65 0x1622059c5b10d11 0x17fc30180b30b2a) (w 0x1952059c689046a 0x4143d340b9837e 0x2e603b80b8818b 0x18a066c09915bd)) (q (w 0xb22067c1110116 0x3403c80d1845a 0x1a240af80b3054a 0x342006c0cf03c6) (w 0x28dc006814308fa 0x1a2415285f90b6e 0x79a006c0cf02be 0x3140af800d00ee))) (q (q (w 0x161a006c16d02de 0x2e4006407980f2 0x33443e0400d8d12 0xd1418e81ba8167) (w 0xa94396873f0dba 0x34158816d0ea2 0x5ac12040b98566 0x2e429086670992)) (q (w 0x1d4205cc5f90bfe 0x2e4031816d07f6 0xacc006873f0e5a 0x1ff2006c2a50562) (w 0x61c3fa40b9865a 0x35611b8008819f 0x3862a9855b0f71 0x3c6400828d10ad)))) (q (q (q (w 0x22079c1630011 0x3a4157410382e6 0x26842af81790386 0x41e22c85d281d3) (w 0x2dca087c3710a55 0x15bc165411d80fa 0x172a091c2a50852 0x17ec2248b6d0056)) (q (w 0x324c5f484190246 0xa9427384290012 0xdac3f5800310be 0x292c00440038006) (w 0x4761b6811c8057 0x16f201bc0370011 0x26c3208c91021e 0x47453780090b36))) (q (q (w 0x1414059859b0012 0xde31780368167 0x462087c4c500c5 0x25d406c825f1216) (w 0xaf40d08b7b12be 0x20841908297063a 0x42c40b411d8132 0x6c2085c099023a)) (q (w 0x2fc407f8521002e 0x94c046863d014e 0x1ed419f833b028a 0x66c08580ef102e) (w 0x34c4af8b7b057a 0xc7404c84e112ea 0x47a00bc2970222 0x192c2c7850d08b6))))) (q (q (q (q (w 0x5fa046cc0d0c9a 0x2245ad83cf08aa 0xec01f807f010e 0x2642c785110102) (w 0x1f7a01dc1a1034a 0x2bc022801707fa 0x14c1de83cf0a42 0xf8428b855f0aa6)) (q (w 0x18c01d864f023e 0x17942f3862f0c66 0xaf420b808d0c5a 0x26460684ad000a) (w 0x106c54e4017863a 0x1644f083bd0bae 0x14840618447013a 0x162c14b8c0d0ca2))) (q (q (w 0xc742f4864b034a 0x117c0c281fc8077 0x11dc23c803b00c6 0xae454a81450102) (w 0x303425681a50352 0x17a432589230532 0x3a42be403b863a 0x154c054818f0232)) (q (w 0x97c38c82ef067e 0x3642568005028a 0x26418e83270586 0x2c5428216807f) (w 0x44401f872f050a 0x83a01fc0090b16 0x97c01cc039007a 0xca401f8b0d0ac2)))) (q (q (q (w 0x192c193845f0cb2 0x26418e82c301b2 0x106c282821a807b 0x148404e83bd0bae) (w 0x11e401e8063004e 0x163c01d811f08ee 0x248c32584890b16 0x17a42f68299052e)) (q (w 0xc7460680050222 0x9c00b8008804f 0x92200bc11111ba 0x204c00b831d1592) (w 0x14840314017800a 0xee21887cc804f 0x18c01d85c90115 0x1f34152800f0a42))) (q (q (w 0x3d418888148077 0x2415589fb1926 0x31c317864d0912 0x3c26a803a807b) (w 0x1f9419286fb0077 0xf63288335007a 0xea01fc31d0479 0x9ea01dc3350ca2)) (q (w 0x70414282ab12ce 0x1f9408880090b36 0xec1f787b30db6 0x1d3c409803f007a) (w 0x22c00b803a807b 0x4b201dc03d10ae 0xc5c396849f025e 0x18f41528c7512ee))))))) (q (q (q (q (q (q (w 0x2401ec00b03a2 0x1f3401d80630a42 0x5e42b8017001e 0x19451782390e59) (w 0x7c405e83c1012a 0x27aa022c44705fa 0x23d40cd87cd18be 0xcd414283df044e)) (q (w 0xec03180450fca 0x1c40f981ea80a7 0x1d3c19a8c5f13d6 0x16601d80631026) (w 0x1143f280bf10e6 0x1cb2032c03b00c6 0x14c02f806505ce 0x80a029c03b00c6))) (q (q (w 0x6fc44082210182 0x1643968c5f00be 0xcd414283df05ce 0xec03180450fca) (w 0x215c02983030f9a 0x162032c0170ef2 0xc0c3e68065017e 0x18c02287e500a6)) (q (w 0x5c3bc88570076 0x18c63a8008808b 0x2e6401a40538076 0x17c0df80770462) (w 0xa14004800b0e5a 0x1142a984f500a6 0xd642b80170ef2 0x3c290803d0f99)))) (q (q (q (w 0xb0c17682bc807b 0x1cb40d2801b18be 0xcd463a800b007a 0xec03188130e9e) (w 0xd43d98857002e 0x18f403140178012 0x139201ac03b0037 0x5c106819b0b32)) (q (w 0x10409085d4807b 0x11600b826b0b36 0xec03181d305c9 0x1594022803d002e) (w 0x11604e8062807b 0x1b1c00440538076 0xfc32788150912 0xe240fa858b0b26))) (q (q (w 0x14c01e84c10082 0x5c04d803b00c6 0x141c3d9403d905e 0xfc201ec017007a) (w 0x14e1c584b90a02 0xa5425d856b1029 0x14c0e681b90e5a 0x6e41c8866080a7)) (q (w 0x166c00a805309da 0x26c01d8063088e 0x5c01e838b006a 0x1e405b8966806b) (w 0x31d440a872d0b3e 0x2c64889f107fa 0xf463a81c6807b 0xfc017403d8016))))) (q (q (q (q (w 0xd400b88130e9e 0xaac31e803c805f 0x5c01d80630012 0x31d4118872c806b) (w 0x1ecc2cd82850016 0x5c01d8063005e 0x243e680350fca 0xbc5348016805f)) (q (w 0xf8c0d78154802f 0x1934318890913ce 0x5c2498aff178a 0x143b480690f46) (w 0x220c05d402f802e 0x1efc5bd8321067e 0x32c19d8733005e 0x2f1448489e707c6))) (q (q (w 0x124c326863115fe 0x2bfc0dd402f802e 0x257c19940358926 0xbc01a80870112) (w 0xf8c19d81010daa 0x24244f389230c62 0x2bfc030864d178a 0xb7a017c0170926)) (q (w 0x2ec05380a5045a 0xee1268688806b 0x53c03e815f006a 0x324c4f884db14e2) (w 0x143b4800d0e66 0x247c3444035802e 0x2ec44e80630c7a 0xd401d8891001a)))) (q (q (q (w 0x1ccc2498aff0196 0x5c002831d0ed2 0x1da201ac02f0012 0x1f4c00480050c56) (w 0xc7400b84930732 0x22ac031403b805e 0x124c07e8c750f9e 0x1f4a01ec7690012)) (q (w 0xfe24983ab03ce 0x1dc0af80d10d11 0x11dc0fb858b0f76 0xec0af803f006a) (w 0x2c01e873f00ee 0xbc18e80090ed2 0x22005c017000a 0x33404180630c4e))) (q (q (w 0x5c002800b0c16 0x3600680088017 0xe22017c005002d 0xd605185710896) (w 0x5a01dc0170ff5 0xa3400b403d80c2 0xfe18e89ea802f 0x8ca029c42d04b1)) (q (w 0x125c1cc40598136 0x186195812a80bf 0x51a032c6190305 0x187407140698c16) (w 0x1e6311806280e3 0x18a03ec62100c5 0x18ec031407f8c72 0x20e22380628103)))))) (q (q (q (q (q (w 0x18a043c67100c5 0x199403140898b6e 0x23633380628117 0x18a04ac66300c5) (w 0x194426a40638cda 0x27609880088133 0x22051c13d0011 0x4fc00440a9825e)) (q (w 0x2de0998008815f 0x2205dc16b0011 0x1dc00440bd82e2 0x1ce039800880ef) (w 0x2205fc1610011 0x224045400982be 0xe1c66587fc8183 0xa641a040c386fa))) (q (q (w 0x32e16182bd01be 0x15a068c01b00c5 0x3cc2da40578646 0x189418540d38bb6) (w 0x2f405240df8686 0x41a074c15701c7 0x20c04540f584fe 0x3f600d8045010e)) (q (w 0x20403f836903bd 0x29ba03fc0830bf6 0x104c02240818436 0x168400280170ece) (w 0x43c03e809481ff 0x31e01780c6812b 0xaac0f6837b18b9 0x114043808a8203)))) (q (q (q (w 0x77c04a83888117 0x41e002803a812b 0x1bb45ab86af01ed 0x13f45bc40f78dce) (w 0x3dc1c0853b0bda 0x156c0ee8265003a 0x2a60548316803b 0x2a207bc01b123d)) (q (w 0x2ec05240a98036 0xa94085c0f70152 0xcd407882150233 0x3dc05480e281e3) (w 0x3de15280f6823b 0x104208fc48d0d05 0x184210412181e2 0x26bc003826680c3))) (q (q (w 0x184108400794f6 0x2b4575412384ee 0x36c19784df15e6 0x13c07388570926) (w 0x207c3ad8a7b193e 0x48417f87b9056a 0x200465682f30fd6 0x44c02d404f81e2)) (q (w 0x1e003812304ee 0x84c011890d10ad 0x13c030804b156e 0xbfc3dc800101d6) (w 0xbcc3f586110242 0x1d6c0788cad1002 0x215c53980068097 0x184415a875b0c9a))))) (q (q (q (q (w 0x13c02580eb0c5e 0x1ee40908001103e 0x32b417987eb05fe 0x215a003c0f11002) (w 0x1e09080070926 0x1ee458b85510005 0x48417f800701c2 0x200465682f30fd6)) (q (w 0xbfc3dc800101e2 0x32b417987eb0242 0x1dfa000c0f11002 0x3c44008001143a) (w 0xbc055877e8003 0xdc00840038822 0x1e400800310ae 0x1c000800b0005))) (q (q (w 0xe00d80c08003 0xeac1b186330141 0x292003cbb30c92 0x2dba008c0f70152) (w 0x1104491404b8036 0xc7415e82c300da 0x43435881aa809f 0x2cac01184f9075a)) (q (w 0x157c654851f0a2e 0x1c327402386ba 0x69423f803a800f 0x2ac3b680010ac2) (w 0x40c07b80a480b7 0x16c3e0806181e6 0x13e0d2804e80b7 0x13c030c0610ed1)))) (q (q (q (w 0x402d803b000a 0x2c43b3404f8156 0x13e02780ab00b7 0x107c2ec808901a9) (w 0x664036c7f50af2 0xec3e080ab0eda 0x125c01140a1850a 0xd742af8b49127a)) (q (w 0x4615280108047 0x162c054c24b00e6 0x6f43f8873b0046 0x284036803b03fe) (w 0x9c0278001050a 0x1f400d808c80db 0x307c07d407d821e 0xc7401f80d7181a))) (q (q (w 0x1c9c3b5805f00c2 0xfe01d80050ede 0x303406581a10681 0x123c24b80d706e6) (w 0x1dbc3b4831d0636 0x7ba030c0050e4e 0x107c17485d90b42 0x3e403281870af2)) (q (w 0x18415182f504de 0xfc03c860f050a 0x140558727065a 0x1f201fc0270076) (w 0x13c036803f004e 0x6c66f403f8002 0xfe04b803e809f 0xfa030c00b0189)))))))) (q (q (q (q (q (q (q (w 0x741914065818a 0x61c2ea80251536 0xa2c1ae858b0736 0x184404f8cb7014e) (w 0x1c9c18680ff0022 0x137c20681190476 0x158402f8aff0756 0xec01f84930016)) (q (w 0x287a00ec0650002 0x2bc04e80b707f2 0x1cc1ab808d0b82 0x6c06889fb062e) (w 0x1c9c008804b013e 0x136c20684a7022e 0xa8c2b08aff09be 0x1e401d84930016))) (q (q (w 0x74032803f0002 0x46400587a6803b 0x7600e8767007e 0x7600e810700c9) (w 0x42c2fc8a6500c5 0x29404484930036 0x1db401d80bb0012 0x1ec61182ca804b)) (q (w 0x1c2c5824b00ee 0x1f040de84930fe2 0x7fc01d8285003e 0x30c5cb81de800f) (w 0x20c02287f50c22 0x9bc2a9855f0fb2 0x1f040de80070aa2 0x740ff803b003e)))) (q (q (q (w 0x285a003c03f0002 0x4a025cbb5033e 0x92009c6470c86 0x32da003c03f000e) (w 0xec00584930606 0x18e0538194804b 0x8c0fb83ab0022 0x943b7872700be)) (q (w 0xec249800b03fe 0x4402f80628047 0x1dbc51586330c62 0x157c249800b0bc6) (w 0x2a2008c03b0046 0x442c581bd050a 0x7401f80010016 0x1e0038107000e))) (q (q (w 0x2605d80090149 0x6c00180e90119 0x2fc0714003810e 0xc2fc811c8023) (w 0x3640254003800e 0x760518318800f 0x3bc07380b50d39 0x8e08d811500a2)) (q (w 0x4617c81010021 0xa5c033825702a1 0x103402e40258c16 0xc50c84df0b16) (w 0xc04c803f8926 0x2614d800880a3 0x23bc515819b0b16 0x18bc00080510fea))))) (q (q (q (q (w 0x1fd2028c4930006 0xc00b8099007e 0x14c6508282807f 0x7c01f835d13ae) (w 0x1fc414280510672 0x18bc00080170f4e 0xa01fc4930006 0xfe01f8051806e)) (q (w 0x3241e2865705b5 0x47c26d808f16ce 0x17c450c83ab0b1e 0x18bc000860b09ea) (w 0x452029c2970006 0x145c0d0836701ce 0x1254323893b033e 0x154c0348053091a))) (q (q (w 0x414b841709ea 0x17cc17840538006 0x5c48a87a680bb 0x237a02fc0970006) (w 0x1f0411d8309080e 0x7b402e8a4280c7 0x12407280630556 0x1fd42bc89b7022a)) (q (w 0x35419c80dd0332 0x1f043d380010156 0xc02f8017012e 0x2ec42208ada8093) (w 0x74123405d8ac2 0x35413c801d845a 0x190453387c080bf 0x2864040805d016e)))) (q (q (q (w 0x17c2c5859d0b2a 0xc00b80490002 0xea024c0ab012e 0xfc024c049012e) (w 0x3140288048807f 0x7fc00180170092 0x1d43bc4017807e 0xa4052403f802e)) (q (w 0x292014c0bf017a 0x2fc05e8293003a 0x162c246804a803b 0x303c012801d065e) (w 0xc0d28297082e 0x5c01f80490e9e 0x1f32012c0010ac2 0x3e00b800f04c2))) (q (q (w 0xa040144025804a 0x5c3f280250f66 0x12e10c87cc8053 0x9340fb819f0045) (w 0x2f400e80a50b16 0x1240008017017e 0x105c02985f100d2 0x3ac317860b052e)) (q (w 0x154c27a80490006 0xfc3f280290002 0x1ecc02580170e9e 0x8e00b87e5004a) (w 0x28641d5858f008d 0x400180490c5e 0x460888010804b 0x4c3238033011d)))))) (q (q (q (q (q (w 0x18bc00b80010b1a 0x12424a848d0006 0x46008803e8027 0x1234009800715b5) (w 0x158402481a50072 0x94420040078002 0x163c02a81b315de 0xeac44e832f004a)) (q (w 0x8a003c0070c92 0x303c00340118022 0x1ecc666800f034a 0x5c317874f0022) (w 0x401182cf066a 0xfc02480030c16 0x5c01d80171026 0xe026839c8003))) (q (q (w 0x2003c5090001 0x29a4000400f8a2a 0x4e1fa80008023 0x200bc5070001) (w 0x166c00040238aea 0xa64458000804b 0x2019c5030001 0x149400040398a5a)) (q (w 0x11e1b88000807f 0x2024c5730001 0x246c000404b8a52 0x14e0f0800080a3) (w 0x202ac1f50001 0x11cc00040418082 0x17e275800080bb 0x2031c09b0001)))) (q (q (q (w 0x6d4000406586ee 0x1b60c5800080d3 0x2003c007069d 0x80400040438086) (w 0x1d60dc800080e7 0x202cc0590001 0x704000407787b6 0x1f60e6800080f7)) (q (w 0x2040c1910001 0xd40004015802a 0x60598000806b 0x1fa044c0450085) (w 0x114020808b00b2 0x19202cc38d010e 0x10402a406580f6 0x1ec016405580c6))) (q (q (w 0xb8c018814107a2 0x1ec14080770496 0x4a41448244805b 0xc8c1c3805d0ade) (w 0xb8c125403180c6 0xf2402a405180a2 0x10a4320802d0062 0xb401b8290805b)) (q (w 0x124c40a402d804a 0x162c2ce85951432 0x192016c02d003a 0x3143178a2b0b16) (w 0x3c018c03b0016 0x15607e802d805a 0x162c24989e51455 0x12e025803f06ae))))) (q (q (q (q (w 0x18c06283df00f6 0x17602a800b0076 0x6f401d80630095 0x12e02e805507be) (w 0x8a2027c129009d 0x20c03180450082 0x12c02e802d009e 0x17c03a8014805b)) (q (w 0x36c0768070802b 0x278c1c181150dce 0xf2025c42b01de 0xb443e0403d863a) (w 0x1140138094809f 0x1fa02ac08300c6 0x18c022802700e6 0x942ed405580aa))) (q (q (w 0xb425e841f0512 0x2ac027405d8646 0x2ac19c405f8076 0x18bc00a87fd0096) (w 0xf43ec87f10e76 0xe3c02e803b00be 0x5600b80cd005a 0x37a001c35f0005)) (q (w 0x12f4144802501ea 0x12e00b802d0082 0x103403682790ba9 0x13400183a106fa) (w 0xe012804106be 0xa7c5ab814d16d5 0x8a40e982d905ae 0x1f0c03187cf0852)))) (q (q (q (w 0x17cc48f404d8e66 0x112c1c481df00da 0x196c2d08003009a 0x34020802516a2) (w 0x14192862f0aca 0x1efc3e3804f0f46 0xec06680630f82 0x2ac4d683388007)) (q (w 0xf43fa80058f4e 0x54025803b0006 0x15a001c017005a 0x360228027004a) (w 0x36006804100a9 0x142001c02d0006 0x3c0014015804a 0xe200bc02b0007))) (q (q (w 0x72015c04700fa 0x5c4fd88150b3a 0xc401b80310006 0x2016c097002f) (w 0x1bc32a4001818e 0x1ec07980d50b66 0x140f8804307be 0xec3e080010fea)) (q (w 0x5c0638003005a 0x1600180590003 0xc00580890189 0x400680050002) (w 0x404880028003 0x5e01880aa800b 0xb601a806b00d1 0x5e0008005002d))))))) (q (q (q (q (w 0xb400280610019 0x3c00b80030002 0xcc44d83548003 0x87a001c0810c06) (w 0x9403d8245060e 0x8c00a40058002 0x9400e400d80f6 0xcc03a803e801f)) (q (w 0x8c1428004802b 0x19c2d38084800b 0x16c00c855b04ae 0x31c3f88309000a) (w 0xce402780dd0476 0x1600780010076 0x5e0078105003d 0xa14122822d01a9))) (q (q (w 0x2da200ec02500f6 0xac00a87510212 0x3c31480250092 0xc3c00289ad019e) (w 0xce400b801d00b6 0x3c01d80c7009e 0xac34883b0800b 0x56012841f0092)) (q (w 0x54015c97b019d 0x2e404988d106ae 0x5c00e805b000a 0xec063804f01ba) (w 0x1600780010672 0x4c0024015922a 0xa2002c00f002a 0x3c00940038006)))) (q (q (q (w 0x1f0400f801c8027 0xec0ff80230006 0x34a001c00f0eda 0x9c0128049083e) (w 0x1f0406e802b002b 0xc3d380c50026 0x3c002876d0076 0x1e400d852e8007)) (q (w 0x52009c21d0002 0xa140064015800a 0x1c00c8012801b 0x8409b86310c96) (w 0xdcc0068767061e 0x5418d848f092e 0x14c393876f000a 0x2c017803b009e))) (q (w 0x4400780010006 0x2ac00780608003 0xa1400440038002 0xc000802500f6) (w 0x22 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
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
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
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
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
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
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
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
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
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
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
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
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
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
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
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
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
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
  intro h14 h22 h28 h44 h56 h58 h60 h62 h64 h74 h80 h86 h93 h94 h95 h106 h120 h122 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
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
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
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
  have good : Claims4 f s2479550 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4073,(R u1 Z5 1),(R u1 Z5 1)⟩,Z971,(R u37 (R u7 Z1973 7) 37),(R u121 Z2942 121)⟩,⟨(R u7 Z304 7),(R u86 Z1219 86),(R u101 Z2310 101),Z3322⟩,⟨Z526,Z1432,(R u121 Z2519 121),Z3696⟩,⟨(R u1 Z814 1),Z1787,(R u37 Z2706 37),Z3955⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4092,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1019,Z2055,(R u121 Z3037 121)⟩,⟨(R u71 Z331 71),(R Z1256 u29 29),(R (R Z2378 u106 106) u126 126),Z3412⟩,⟨(R u80 Z579 80),Z1558,Z2586,Z3854⟩,⟨Z873,(R (R Z1844 u44 44) u164 164),Z2806,(R Z3979 u14 14)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4117,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u86 Z1121 86),Z2135,(R u121 (R u93 Z3150 93) 121)⟩,⟨(R u1 Z389 1),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2409,Z3545⟩,⟨Z687,(R u80 Z1651 80),Z2632,Z3913⟩,⟨(R u86 Z903 86),(R u37 Z1885 37),(R u120 Z2887 120),Z4019⟩⟩,⟨⟨⟨Z182,Z4142,Z182,Z182⟩,(R u71 Z1165 71),Z2219,(R (R Z3236 u64 64) u191 191)⟩,⟨(R Z461 u14 14),Z1375,Z2463,Z3633⟩,⟨(R u80 Z787 80),Z1728,(R u60 Z2662 60),Z3937⟩,⟨Z935,(R u37 Z1910 37),(R u57 Z2921 57),Z4039⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4080,(R u65 Z21 65),(R u65 Z21 65)⟩,Z989,(R u101 (R u71 Z1999 71) 101),Z2999⟩,⟨(R u7 Z312 7),(R u120 (R u86 Z1223 86) 120),Z2329,Z3327⟩,⟨Z535,(R Z1443 u124 124),Z2541,Z3752⟩,⟨(R u1 Z828 1),Z1813,Z2748,(R Z3963 u14 14)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4102,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1023,Z2064,(R u121 Z3041 121)⟩,⟨(R u7 Z340 7),(R u121 Z1271 121),Z2383,Z3424⟩,⟨Z592,Z1563,(R Z2591 u122 122),Z3896⟩,⟨Z884,Z1851,(R Z2829 u56 56),Z3985⟩⟩,⟨⟨⟨Z141,Z4121,Z141,Z141⟩,(R (R u86 Z1127 86) u94 94),(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩,⟨(R u1 Z402 1),(R (R Z1338 u74 74) u122 122),Z2418,Z3555⟩,⟨(R u7 Z720 7),(R u37 (R u1 Z1672 1) 37),Z2643,Z3918⟩,⟨(R u86 Z907 86),(R u101 Z1891 101),(R u120 Z2892 120),Z4023⟩⟩,⟨⟨⟨Z186,Z4152,Z186,Z186⟩,(R Z1177 u95 95),Z2254,(R Z3261 u95 95)⟩,⟨Z497,(R Z1389 u95 95),(R u80 Z2474 80),Z3645⟩,⟨(R u80 Z794 80),Z1735,Z2676,Z3942⟩,⟨Z945,(R u101 Z1933 101),(R u57 Z2925 57),Z4043⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4084,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z995 u28 28) u148 148),Z2026,(R u60 (R u57 Z3003 57) 60)⟩,⟨(R u7 (R Z317 u5 5) 7),(R u120 Z1227 120),Z2340,Z3353⟩,⟨Z546,(R u93 Z1493 93),Z2554,Z3810⟩,⟨(R u65 Z845 65),Z1819,(R (R Z2776 u22 22) u56 56),(R Z3968 u14 14)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4106,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u93 (R u86 Z1054 86) 93),(R u57 Z2076 57),(R u62 (R u57 Z3110 57) 62)⟩,⟨(R u80 (R u71 Z362 71) 80),(R u121 (R u93 Z1279 93) 121),Z2389,Z3488⟩,⟨(R u93 Z631 93),(R Z1577 u29 29),Z2600,Z3900⟩,⟨(R u86 Z891 86),Z1867,(R u120 Z2836 120),Z3989⟩⟩,⟨⟨⟨Z159,Z4131,Z159,Z159⟩,(R u7 Z1135 7),(R (R Z2191 u44 44) u171 171),Z3211⟩,⟨(R Z436 u74 74),Z1353,Z2430,Z3602⟩,⟨(R (R Z728 u16 16) u143 143),(R u101 (R u65 Z1698 65) 101),Z2647,(R Z3922 u106 106)⟩,⟨Z914,(R u101 Z1898 101),(R u120 Z2906 120),Z4027⟩⟩,⟨⟨(R u86 Z285 86),(R (R Z1205 u22 22) u56 56),(R (R Z2270 u106 106) u124 124),(R u120 Z3299 120)⟩,⟨Z509,(R Z1393 u95 95),Z2482,Z3663⟩,⟨(R u80 Z798 80),Z1754,Z2683,Z3947⟩,⟨Z952,(R u101 Z1937 101),(R (R (R u57 Z2929 57) u58 58) u185 185),Z4065⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4088,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1001,(R u120 Z2049 120),(R u57 Z3013 57)⟩,⟨(R u71 Z322 71),(R u57 Z1244 57),(R Z2351 u14 14),Z3385⟩,⟨(R (R (R (R Z571 u16 16) u28 28) u44 44) u140 140),(R (R (R u93 Z1497 93) u94 94) u95 95),(R (R Z2563 u58 58) u178 178),Z3821⟩,⟨Z859,Z1837,(R u120 Z2791 120),(R Z3972 u14 14)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4113,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u86 Z1105 86),(R u121 Z2106 121),(R u121 Z3142 121)⟩,⟨(R u80 (R u71 Z368 71) 80),Z1296,Z2401,Z3501⟩,⟨(R u93 Z644 93),(R (R (R Z1628 u28 28) u64 64) u160 160),(R Z2616 u179 179),Z3906⟩,⟨(R u86 Z897 86),(R u37 Z1873 37),Z2843,Z3993⟩⟩,⟨⟨⟨Z163,(R Z4135 u106 106),Z163,Z163⟩,(R u7 Z1146 7),Z2201,(R (R Z3232 u64 64) u191 191)⟩,⟨Z454,(R (R Z1363 u28 28) u155 155),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3610⟩,⟨(R u71 Z742 71),Z1723,(R u60 Z2655 60),Z3926⟩,⟨Z921,Z1905,(R u120 Z2910 120),Z4035⟩⟩,⟨⟨Z291,(R u120 (R u86 Z1212 86) 120),(R u37 Z2278 37),Z3317⟩,⟨Z519,Z1425,(R u57 Z2497 57),Z3670⟩,⟨(R u80 Z802 80),(R Z1762 u106 106),(R u120 Z2692 120),(R Z3951 u106 106)⟩,⟨Z964,Z1957,(R u121 Z2938 121),Z4069⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4074,(R u1 Z6 1),(R u1 Z6 1)⟩,Z973,(R u37 (R u7 Z1974 7) 37),(R u121 Z2943 121)⟩,⟨(R u7 Z305 7),(R u86 Z1220 86),(R u101 Z2311 101),Z3323⟩,⟨Z529,Z1434,(R u121 Z2523 121),Z3701⟩,⟨(R u1 Z819 1),Z1788,(R u37 Z2710 37),Z3959⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4093,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1020,(R u120 Z2056 120),(R u121 Z3038 121)⟩,⟨(R u71 Z332 71),(R u121 Z1265 121),(R (R Z2380 u106 106) u126 126),Z3413⟩,⟨Z581,Z1559,(R Z2588 u122 122),Z3866⟩,⟨Z878,Z1845,Z2817,Z3981⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4118,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R (R u86 Z1123 86) u94 94),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u62 Z3166 62)⟩,⟨(R u1 Z395 1),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2411,Z3546⟩,⟨(R u80 Z693 80),(R (R Z1654 u94 94) u95 95),Z2637,Z3914⟩,⟨Z904,(R u37 (R Z1888 u5 5) 37),(R u120 Z2888 120),Z4020⟩⟩,⟨⟨⟨Z183,Z4146,Z183,Z183⟩,(R u71 Z1167 71),Z2220,Z3258⟩,⟨(R Z462 u14 14),Z1381,(R u80 Z2465 80),Z3635⟩,⟨(R u80 Z788 80),Z1729,Z2663,Z3938⟩,⟨Z938,(R u37 Z1911 37),(R u57 Z2922 57),Z4040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4081,(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R Z991 u28 28) u148 148),(R u101 (R u71 Z2000 71) 101),(R u60 (R u57 Z3000 57) 60)⟩,⟨(R u7 Z314 7),(R u120 (R u86 Z1224 86) 120),Z2330,Z3328⟩,⟨Z538,(R Z1444 u124 124),Z2547,Z3753⟩,⟨(R Z833 u145 145),Z1814,Z2753,(R Z3965 u14 14)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4103,(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R (R Z1047 u5 5) u22 22) u29 29),(R u57 Z2067 57),(R Z3050 u124 124)⟩,⟨(R u7 Z341 7),(R u121 (R u93 Z1274 93) 121),Z2385,Z3425⟩,⟨(R Z596 u74 74),Z1571,(R Z2592 u122 122),(R Z3897 u14 14)⟩,⟨(R Z885 u22 22),Z1852,(R Z2830 u56 56),Z3986⟩⟩,⟨⟨⟨Z155,Z4122,Z155,Z155⟩,(R (R u86 Z1128 86) u94 94),Z2170,(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190)⟩,⟨(R Z410 u137 137),(R (R (R Z1339 u74 74) u94 94) u122 122),Z2420,Z3557⟩,⟨(R u7 Z722 7),(R u37 (R u1 Z1677 1) 37),Z2644,Z3919⟩,⟨(R u86 Z908 86),(R u101 Z1892 101),(R u120 Z2894 120),Z4024⟩⟩,⟨⟨⟨Z187,Z4153,Z187,Z187⟩,Z1182,Z2256,(R Z3262 u95 95)⟩,⟨Z499,(R Z1390 u95 95),Z2475,Z3647⟩,⟨(R u80 Z795 80),Z1737,Z2677,Z3943⟩,⟨Z947,(R u101 Z1934 101),(R u57 Z2926 57),Z4044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4085 u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z996 u28 28) u148 148),Z2029,(R u57 Z3010 57)⟩,⟨(R u71 Z319 71),(R u120 Z1228 120),(R u62 Z2341 62),Z3359⟩,⟨Z548,(R (R (R u93 Z1494 93) u94 94) u95 95),Z2557,Z3813⟩,⟨(R u65 Z849 65),Z1822,(R u120 Z2780 120),(R Z3969 u14 14)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4107,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u93 (R u86 Z1058 86) 93),(R u57 Z2080 57),(R u62 (R u57 Z3111 57) 62)⟩,⟨(R u71 Z364 71),(R u121 (R u93 Z1280 93) 121),Z2392,Z3491⟩,⟨(R u93 Z635 93),(R Z1579 u29 29),Z2606,Z3903⟩,⟨Z892,Z1868,(R u120 Z2837 120),(R Z3990 u106 106)⟩⟩,⟨⟨⟨Z160,(R Z4132 u106 106),Z160,Z160⟩,(R u7 Z1137 7),(R (R Z2193 u44 44) u171 171),Z3226⟩,⟨Z443,Z1355,Z2432,Z3604⟩,⟨(R u80 (R u71 Z733 71) 80),(R u101 (R u65 Z1703 65) 101),(R u60 Z2649 60),Z3923⟩,⟨Z917,(R u101 Z1899 101),(R u120 Z2907 120),Z4028⟩⟩,⟨⟨(R u86 Z287 86),(R (R Z1206 u22 22) u56 56),(R (R Z2272 u106 106) u124 124),Z3300⟩,⟨Z512,Z1421,Z2488,Z3665⟩,⟨(R u80 Z799 80),Z1757,(R u120 Z2685 120),Z3948⟩,⟨Z954,(R u101 Z1938 101),(R u121 Z2935 121),Z4066⟩⟩⟩,⟨⟨⟨⟨Z35,Z4089,Z35,Z35⟩,Z1005,(R u120 Z2051 120),(R u57 Z3014 57)⟩,⟨(R u71 Z327 71),(R u57 Z1245 57),Z2359,Z3386⟩,⟨(R (R (R (R Z572 u16 16) u28 28) u44 44) u140 140),(R (R u93 Z1498 93) u94 94),(R (R Z2565 u58 58) u178 178),Z3823⟩,⟨Z864,(R (R Z1839 u44 44) u164 164),(R u120 (R u86 Z2792 86) 120),(R Z3973 u14 14)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4114 u106 106),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u86 Z1106 86),(R u121 Z2109 121),(R u121 Z3143 121)⟩,⟨(R u80 (R u71 Z369 71) 80),Z1305,Z2404,Z3503⟩,⟨(R Z647 u69 69),(R (R (R (R Z1629 u16 16) u28 28) u64 64) u160 160),(R Z2618 u179 179),Z3909⟩,⟨Z899,(R u37 Z1875 37),Z2845,Z3994⟩⟩,⟨⟨⟨Z164,(R Z4139 u106 106),Z164,Z164⟩,(R u7 Z1148 7),Z2214,(R (R Z3233 u64 64) u191 191)⟩,⟨Z455,(R (R Z1364 u28 28) u155 155),(R (R (R (R Z2458 u16 16) u44 44) u64 64) u176 176),Z3612⟩,⟨(R u71 Z746 71),Z1724,(R u60 Z2656 60),Z3927⟩,⟨Z922,(R u37 Z1906 37),(R u120 Z2911 120),Z4036⟩⟩,⟨⟨(R u86 Z292 86),Z1213,(R u37 Z2281 37),Z3318⟩,⟨Z522,Z1426,(R u57 Z2499 57),Z3689⟩,⟨(R u80 Z803 80),(R Z1763 u106 106),(R Z2697 u124 124),Z3952⟩,⟨Z966,Z1958,(R u121 Z2939 121),(R Z4070 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4078,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z976,(R u101 (R u71 Z1988 71) 101),(R u121 Z2944 121)⟩,⟨(R u7 Z306 7),(R u120 (R u86 Z1221 86) 120),(R u101 Z2317 101),Z3324⟩,⟨Z531,Z1437,(R u121 Z2525 121),Z3703⟩,⟨(R u1 Z825 1),Z1791,(R u37 Z2712 37),(R Z3960 u14 14)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4094,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1021,(R u120 Z2057 120),(R u121 Z3039 121)⟩,⟨(R u71 (R Z333 u69 69) 71),(R u121 (R u93 Z1268 93) 121),(R (R Z2381 u106 106) u126 126),Z3415⟩,⟨(R u80 Z589 80),Z1560,(R Z2589 u122 122),Z3868⟩,⟨Z879,Z1849,Z2821,Z3982⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4119,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R (R u86 Z1124 86) u94 94),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u62 Z3167 62)⟩,⟨(R u1 Z396 1),(R (R Z1336 u94 94) u122 122),Z2414,Z3550⟩,⟨(R (R Z703 u74 74) u94 94),Z1659,Z2641,Z3916⟩,⟨Z905,(R u101 Z1889 101),(R u120 Z2889 120),Z4021⟩⟩,⟨⟨⟨Z184,Z4147,Z184,Z184⟩,(R u71 Z1171 71),Z2221,(R Z3259 u95 95)⟩,⟨Z493,Z1387,Z2469,Z3641⟩,⟨(R u80 Z790 80),Z1732,(R u60 Z2667 60),(R Z3939 u14 14)⟩,⟨Z940,(R u37 Z1913 37),(R u57 Z2923 57),(R Z4041 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4082,(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R Z992 u28 28) u148 148),Z2011,(R u60 (R u57 Z3001 57) 60)⟩,⟨(R u7 Z315 7),Z1225,(R u62 Z2332 62),Z3351⟩,⟨Z540,(R Z1445 u124 124),Z2548,Z3754⟩,⟨(R u65 Z840 65),Z1817,(R u62 Z2758 62),(R Z3966 u14 14)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4104,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u93 (R u86 Z1051 86) 93),(R u57 Z2070 57),Z3105⟩,⟨(R u7 Z344 7),(R u121 Z1276 121),Z2386,Z3427⟩,⟨Z599,Z1572,(R Z2593 u122 122),(R Z3898 u14 14)⟩,⟨(R Z887 u22 22),Z1865,(R u120 Z2833 120),Z3987⟩⟩,⟨⟨⟨Z157,Z4123,Z157,Z157⟩,Z1129,Z2185,(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190)⟩,⟨(R u65 Z424 65),(R (R (R Z1340 u74 74) u94 94) u122 122),Z2424,Z3599⟩,⟨(R u7 Z723 7),(R u37 (R u1 Z1678 1) 37),Z2645,Z3920⟩,⟨(R u86 Z909 86),(R u101 Z1895 101),(R u120 Z2896 120),(R Z4025 u106 106)⟩⟩,⟨⟨⟨Z188,Z4157,Z188,Z188⟩,Z1187,Z2258,(R Z3263 u95 95)⟩,⟨Z500,Z1391,(R u80 Z2477 80),Z3651⟩,⟨(R u80 Z796 80),Z1750,(R u120 Z2679 120),Z3945⟩,⟨Z948,(R u101 Z1935 101),(R u57 Z2927 57),Z4045⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4086 u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,Z999,(R Z2034 u56 56),(R u57 Z3011 57)⟩,⟨(R u71 Z320 71),Z1235,(R u62 Z2343 62),Z3382⟩,⟨(R (R (R (R Z569 u16 16) u28 28) u44 44) u140 140),(R (R (R u93 Z1495 93) u94 94) u95 95),Z2560,Z3814⟩,⟨(R u65 Z851 65),Z1825,(R u120 (R u86 Z2783 86) 120),(R Z3970 u14 14)⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4108,(R Z87 u74 74),(R Z87 u74 74)⟩,(R u93 Z1064 93),Z2086,(R u57 Z3116 57)⟩,⟨(R u80 (R u71 Z365 71) 80),Z1288,Z2394,Z3495⟩,⟨(R u93 Z637 93),Z1606,Z2613,Z3904⟩,⟨Z894,Z1869,(R u120 Z2839 120),Z3991⟩⟩,⟨⟨⟨Z161,(R Z4133 u106 106),Z161,Z161⟩,(R u7 Z1139 7),(R (R Z2194 u44 44) u171 171),Z3227⟩,⟨Z444,Z1358,Z2435,Z3608⟩,⟨(R u80 (R u71 Z736 71) 80),(R u101 (R u65 Z1704 65) 101),Z2650,Z3924⟩,⟨Z918,(R u101 Z1901 101),(R u120 Z2908 120),Z4029⟩⟩,⟨⟨(R u86 Z289 86),(R u86 Z1209 86),(R (R Z2275 u106 106) u124 124),(R u120 Z3310 120)⟩,⟨Z514,Z1422,(R u57 Z2490 57),Z3666⟩,⟨(R u80 Z800 80),(R Z1759 u106 106),(R u120 Z2686 120),Z3949⟩,⟨Z958,(R u101 Z1939 101),(R u121 Z2936 121),Z4067⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4090,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1017,(R u120 Z2053 120),(R u57 Z3015 57)⟩,⟨(R u71 Z328 71),(R u57 Z1250 57),Z2370,Z3388⟩,⟨(R u80 Z577 80),(R u62 Z1513 62),(R (R Z2566 u58 58) u178 178),Z3824⟩,⟨Z866,(R (R Z1842 u44 44) u164 164),(R u120 (R u86 Z2795 86) 120),(R Z3974 u14 14)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4115 u106 106),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u86 Z1108 86),Z2124,(R u121 (R u93 Z3144 93) 121)⟩,⟨(R u71 Z370 71),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2406,Z3505⟩,⟨(R u80 Z680 80),(R (R (R (R Z1631 u16 16) u28 28) u64 64) u160 160),(R Z2619 u179 179),Z3910⟩,⟨(R u86 Z901 86),(R u37 Z1879 37),Z2850,Z3998⟩⟩,⟨⟨⟨Z179,Z4140,Z179,Z179⟩,(R u7 Z1149 7),Z2217,(R (R Z3234 u64 64) u191 191)⟩,⟨Z456,(R (R Z1365 u28 28) u155 155),(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),Z3613⟩,⟨(R u71 Z749 71),Z1726,Z2657,Z3928⟩,⟨Z926,(R u37 Z1907 37),(R u57 Z2919 57),Z4037⟩⟩,⟨⟨(R u86 Z293 86),(R u120 Z1215 120),(R u101 Z2304 101),Z3319⟩,⟨Z523,Z1428,(R u57 Z2503 57),Z3690⟩,⟨(R u80 Z804 80),Z1765,Z2700,Z3953⟩,⟨Z969,(R u37 (R u7 Z1962 7) 37),(R u121 Z2940 121),Z4071⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4079,(R u65 Z19 65),(R u65 Z19 65)⟩,Z982,(R u101 (R u71 Z1997 71) 101),(R (R u121 Z2945 121) u122 122)⟩,⟨(R u7 Z311 7),(R u86 Z1222 86),Z2325,Z3325⟩,⟨Z532,(R Z1442 u124 124),(R u121 Z2529 121),Z3746⟩,⟨(R u1 Z827 1),Z1799,(R u101 Z2729 101),(R Z3962 u14 14)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4101,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1022,Z2059,(R u121 Z3040 121)⟩,⟨Z334,(R u121 Z1270 121),Z2382,Z3417⟩,⟨(R u80 Z591 80),Z1562,Z2590,Z3895⟩,⟨Z880,Z1850,Z2824,Z3984⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4120,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R (R u86 Z1126 86) u94 94),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u62 Z3178 62)⟩,⟨(R u1 Z401 1),(R (R (R Z1337 u74 74) u94 94) u122 122),Z2415,Z3551⟩,⟨(R u7 Z716 7),(R u37 (R u1 Z1666 1) 37),Z2642,Z3917⟩,⟨Z906,(R u101 Z1890 101),(R u120 Z2890 120),Z4022⟩⟩,⟨⟨⟨Z185,Z4148,Z185,Z185⟩,(R u71 Z1174 71),Z2222,(R Z3260 u95 95)⟩,⟨Z496,(R Z1388 u95 95),Z2473,Z3644⟩,⟨(R u80 Z791 80),Z1734,(R u120 Z2674 120),Z3940⟩,⟨Z942,(R u101 Z1932 101),(R u57 Z2924 57),Z4042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4083,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z994 u28 28) u148 148),Z2022,(R u60 (R u57 Z3002 57) 60)⟩,⟨(R u7 Z316 7),(R u120 Z1226 120),(R u62 Z2335 62),Z3352⟩,⟨Z541,(R Z1446 u124 124),Z2553,Z3756⟩,⟨(R u65 Z843 65),Z1818,(R u62 Z2770 62),(R Z3967 u14 14)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4105 u106 106),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u86 Z1053 86),(R u57 Z2074 57),(R u62 (R u57 Z3106 57) 62)⟩,⟨(R u71 Z361 71),(R u121 Z1277 121),Z2388,Z3430⟩,⟨(R u93 Z628 93),(R Z1574 u29 29),Z2594,Z3899⟩,⟨(R Z889 u22 22),Z1866,(R u120 Z2834 120),Z3988⟩⟩,⟨⟨⟨Z158,Z4130,Z158,Z158⟩,(R u7 Z1132 7),Z2188,(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190)⟩,⟨(R u65 Z431 65),Z1341,Z2427,Z3601⟩,⟨(R u7 Z725 7),(R u101 (R u65 Z1692 65) 101),Z2646,(R Z3921 u106 106)⟩,⟨Z910,(R u101 Z1896 101),(R u120 Z2903 120),Z4026⟩⟩,⟨⟨⟨Z189,Z4161,Z189,Z189⟩,Z1199,Z2267,(R u120 Z3298 120)⟩,⟨Z503,(R Z1392 u95 95),(R u80 Z2480 80),Z3661⟩,⟨(R u80 Z797 80),Z1751,(R u120 Z2680 120),Z3946⟩,⟨Z950,(R u101 Z1936 101),(R u57 Z2928 57),Z4049⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4087,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1000,(R Z2035 u56 56),(R u57 Z3012 57)⟩,⟨(R u71 Z321 71),(R u57 Z1239 57),(R u62 Z2346 62),Z3384⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R (R (R u93 Z1496 93) u94 94) u95 95),(R (R Z2562 u58 58) u178 178),Z3820⟩,⟨(R u65 Z853 65),Z1831,(R u86 Z2786 86),(R (R Z3971 u14 14) u106 106)⟩⟩,⟨⟨⟨Z88,Z4109,Z88,Z88⟩,(R u86 Z1103 86),(R u121 Z2102 121),(R u57 Z3117 57)⟩,⟨(R u71 Z366 71),Z1294,Z2398,Z3500⟩,⟨(R u93 Z641 93),Z1608,(R Z2615 u179 179),Z3905⟩,⟨(R u86 Z895 86),Z1870,(R u120 Z2841 120),Z3992⟩⟩,⟨⟨⟨Z162,(R Z4134 u106 106),Z162,Z162⟩,(R u7 Z1143 7),(R (R Z2195 u44 44) u171 171),Z3231⟩,⟨Z450,(R (R Z1362 u28 28) u155 155),Z2437,Z3609⟩,⟨(R u80 (R u71 Z740 71) 80),Z1712,Z2651,Z3925⟩,⟨Z919,(R u101 (R Z1904 u69 69) 101),(R u120 Z2909 120),Z4033⟩⟩,⟨⟨(R u86 Z290 86),(R u86 Z1210 86),Z2276,(R (R Z3313 u124 124) u126 126)⟩,⟨Z515,Z1423,(R u57 Z2493 57),Z3668⟩,⟨(R u80 Z801 80),(R Z1760 u106 106),Z2689,Z3950⟩,⟨Z961,(R u101 Z1940 101),(R u121 Z2937 121),Z4068⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4091,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1018,(R u120 Z2054 120),(R u121 Z3036 121)⟩,⟨(R u71 Z330 71),(R u57 Z1251 57),(R (R Z2376 u106 106) u126 126),Z3390⟩,⟨(R u80 Z578 80),(R (R (R Z1521 u14 14) u22 22) u29 29),(R (R Z2567 u58 58) u178 178),Z3825⟩,⟨Z868,(R (R Z1843 u44 44) u164 164),(R u86 Z2798 86),(R Z3975 u14 14)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4116,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u86 Z1109 86),Z2126,(R u121 (R u93 Z3149 93) 121)⟩,⟨Z387,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2408,Z3524⟩,⟨(R u80 Z682 80),(R (R (R (R Z1632 u16 16) u28 28) u64 64) u160 160),Z2630,Z3912⟩,⟨(R u86 Z902 86),(R u37 Z1880 37),Z2858,Z4017⟩⟩,⟨⟨⟨Z181,Z4141,Z181,Z181⟩,(R u71 Z1161 71),Z2218,(R (R Z3235 u64 64) u191 191)⟩,⟨Z460,(R (R Z1366 u28 28) u155 155),(R (R (R (R Z2461 u16 16) u44 44) u64 64) u176 176),Z3632⟩,⟨(R u80 Z785 80),Z1727,(R u60 Z2661 60),Z3930⟩,⟨Z932,(R u37 Z1908 37),(R u57 Z2920 57),Z4038⟩⟩,⟨⟨(R u7 Z303 7),(R u120 Z1217 120),(R u101 Z2307 101),Z3321⟩,⟨Z525,Z1431,(R u121 Z2516 121),Z3691⟩,⟨(R u80 Z809 80),Z1773,(R u37 Z2703 37),Z3954⟩,⟨Z970,(R u37 (R u7 Z1971 7) 37),(R u121 Z2941 121),Z4072⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
