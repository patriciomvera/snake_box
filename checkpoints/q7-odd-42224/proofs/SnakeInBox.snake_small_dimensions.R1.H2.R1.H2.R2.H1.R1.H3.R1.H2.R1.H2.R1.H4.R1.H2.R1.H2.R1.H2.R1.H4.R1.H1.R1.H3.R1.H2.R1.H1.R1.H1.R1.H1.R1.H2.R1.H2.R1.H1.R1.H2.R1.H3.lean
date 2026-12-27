import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s2292668 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 102266124582956) (lf 155653) (lf 155653)) (lf 26940786663433) (lf 15906513101) (lf 62129856929895)) (node (node (lf 3288604689) (lf 139651399532616) (lf 3288604689) (lf 3288604689)) (lf 62126769446957) (lf 52232641470487) (lf 16980476124)) (node (lf 119309428007049) (lf 12550774941) (lf 139103053766869) (lf 3309873)) (node (lf 53330676293661) (lf 42336097181701) (lf 1892515) (lf 1695751))) (node (node (node (lf 188423) (lf 13423247432) (lf 188423) (lf 188423)) (lf 58827026571307) (lf 1958095) (lf 140203907735727)) (node (node (lf 1812127763) (lf 138552693194836) (lf 1812127763) (lf 1812127763)) (lf 132503030833321) (lf 119311441764505) (lf 3187075)) (node (lf 119857371906203) (lf 4362592315) (lf 1826911) (lf 3342667)) (node (lf 123708011454621) (lf 127008023060679) (lf 131407143297191) (lf 85772107743256))) (node (node (node (lf 79791760533807327459983364) (lf 117660227125306) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 486415151055323148) (lf 132505178579089) (lf 132507192107217)) (node (node (lf 117108525703317) (lf 139654889193596) (lf 117108525703317) (lf 117108525703317)) (lf 4228276247) (lf 8255168603) (lf 3162383)) (node (lf 2214846491) (lf 96114251527134608856825886) (lf 140202833862871) (lf 3277151)) (node (lf 1368227) (lf 8560262142083443769540) (lf 1941739) (lf 92369446043676))) (node (node (node (lf 385041) (lf 139650862661696) (lf 385041) (lf 385041)) (lf 12819243183) (lf 51132995624981) (lf 8389615723)) (node (lf 118208171548823) (lf 34638576050203) (lf 68725987057749) (lf 3178785)) (node (lf 14966579355) (lf 35738289045536) (lf 53332488618016) (lf 10469212167)) (node (lf 2751782947) (lf 1794255) (lf 8389500973) (lf 94569274638376)))) (node (node (node (node (lf 1335431) (lf 11543371820) (lf 1335431) (lf 1335431)) (lf 26391030841352) (lf 15906611405) (lf 69826572574767)) (node (node (lf 10805715085) (lf 15033172047) (lf 10805715085) (lf 10805715085)) (lf 62125695639569) (lf 47834259308566) (lf 69827176546398)) (node (lf 7969822186296669536392) (lf 12953493661) (lf 123709890928797) (lf 3178821)) (node (lf 53330676293649) (lf 5704884293) (lf 884804) (lf 14362001415))) (node (node (node (lf 1237127) (lf 14362771542) (lf 1237127) (lf 1237127)) (lf 10994736881380318609451) (lf 62128917192781) (lf 8855513644349823500462)) (node (node (lf 3025491222364862709779) (lf 131955757547606) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 106114751733905) (lf 123709622493385) (lf 3260675)) (node (lf 51129237069845) (lf 4362592303) (lf 69825498701911) (lf 3260753)) (node (lf 123708011454609) (lf 1646665) (lf 128108608430249) (lf 102264782405656))) (node (node (node (lf 110512261177481) (lf 138550948364346) (lf 110512261177481) (lf 110512261177481)) (lf 1433647) (lf 132506252353681) (lf 132507057660081)) (node (lf 116560313417877) (lf 4161159190) (lf 14967087323) (lf 3293455)) (node (lf 2080595991) (lf 140200686117039) (lf 140202699579551) (lf 3162479)) (node (lf 2751766563) (lf 8560262142083443769480) (lf 68727060930667) (lf 105563585773596))) (node (node (node (lf 1302673) (lf 14362001475) (lf 1302673) (lf 1302673)) (lf 16040583343) (lf 50583239802900) (lf 8523833435)) (node (lf 1253401) (lf 549473243359428634) (lf 68725987057693) (lf 3309861)) (node (lf 8191210140627843104918) (lf 12953575601) (lf 123710025179345) (lf 11543085063)) (node (lf 6912548903) (lf 1679437) (lf 139104396091627) (lf 11274838056)))) (node (node (node (node (lf 4630585349) (lf 123156845821996) (lf 4630585349) (lf 4630585349)) (lf 6789194545579406164104) (lf 1695823) (lf 110620845065368920025317422)) (node (node (lf 11879587985) (lf 16912449615) (lf 11879587985) (lf 11879587985)) (lf 97318524526761) (lf 122060287959238) (lf 572024230268092478)) (node (lf 17044376608787) (lf 16980123805) (lf 139103053717709) (lf 3211591)) (node (lf 123705863954589) (lf 117111747322053) (lf 7248314404) (lf 15435874311))) (node (node (node (lf 22541666164741) (lf 16912908412) (lf 22541666164741) (lf 22541666164741)) (lf 26941055131661) (lf 62128917192721) (lf 62129856716849)) (node (node (lf 46731190509587) (lf 131956428636256) (lf 46731190509587) (lf 46731190509587)) (lf 483379) (lf 1008925627905638600) (lf 3350935)) (node (lf 144131132739452940) (lf 69823350956063) (lf 52232909938719) (lf 3277139)) (node (lf 2617548835) (lf 43985364631620) (lf 128108541313192) (lf 10201194520))) (node (node (node (lf 24740957888517) (lf 12885549120) (lf 24740957888517) (lf 24740957888517)) (lf 7449485359) (lf 6107603027) (lf 1085498367919390896)) (node (lf 47830433718291) (lf 106115288703145) (lf 1810525) (lf 3277077)) (node (lf 6375596055) (lf 864796144299262110) (lf 1843297) (lf 3285391)) (node (lf 2751766533) (lf 876621) (lf 68726792478765) (lf 13892812828))) (node (node (node (lf 1433759) (lf 16912449603) (lf 1433759) (lf 1433759)) (lf 35737416622125) (lf 121510599237781) (lf 2072701)) (node (lf 13745371906056) (lf 104466155389082) (lf 68725718491165) (lf 3309863)) (node (lf 53328528793629) (lf 12953460897) (lf 123709890896033) (lf 12482723847)) (node (lf 96218610196643) (lf 6241755205) (lf 139104396091565) (lf 116559507521576)))) (node (node (node (node (lf 4630814725) (lf 139649520484396) (lf 4630814725) (lf 4630814725)) (lf 8560118009301034123400) (lf 909391) (lf 140203907735787)) (node (node (lf 1543675923) (lf 117661971955796) (lf 1543675923) (lf 1543675923)) (lf 132503030849705) (lf 999917878962077846) (lf 17114579134)) (node (lf 10404368998033204142098) (lf 16979959965) (lf 9298167940976811344028) (lf 3195211)) (node (lf 88521223381137) (lf 56630687899719) (lf 7382818886) (lf 16912449543))) (node (node (node (lf 40133852274697) (lf 109963645616186) (lf 40133852274697) (lf 40133852274697)) (lf 59926672416805) (lf 123709085556937) (lf 508967238280806448)) (node (node (lf 46731190509573) (lf 138553901154406) (lf 46731190509573) (lf 46731190509573)) (lf 3959840787) (lf 6241869907) (lf 3326217)) (node (lf 10805813403) (lf 69823216705583) (lf 105785658223678075989245982) (lf 3244381)) (node (lf 3422904355) (lf 114912455614661) (lf 8255299691) (lf 126454038577176))) (node (node (node (lf 95118293082253) (lf 123158187999296) (lf 95118293082253) (lf 95118293082253)) (lf 7449468967) (lf 6107586579) (lf 1007667)) (node (lf 2080563219) (lf 105565532881064) (lf 68725718605909) (lf 3326231)) (node (lf 12819112095) (lf 35738356162593) (lf 53332622934096) (lf 3187075)) (node (lf 99517145063587) (lf 12175328519692063703106) (lf 68727060930637) (lf 126454307012636))) (node (node (node (lf 5435957261) (lf 123158724870216) (lf 5435957261) (lf 5435957261)) (lf 35737416605737) (lf 118761551593620) (lf 8389607516)) (node (lf 84122774184073) (lf 16980123835) (lf 105181121531399715324264476) (lf 3309867)) (node (lf 35736342732825) (lf 680003) (lf 1013431976714698912) (lf 548871)) (node (lf 1035923583015338118) (lf 6241755149) (lf 1080994218401956012) (lf 131952670539816))))) (node (node (node (node (node (lf 286725) (lf 105564659515436) (lf 286725) (lf 286725)) (lf 26940786647049) (lf 14832738501) (lf 69826572574827)) (node (node (lf 5436088337) (lf 14227767375) (lf 5436088337) (lf 5436088337)) (lf 62125695672337) (lf 52232641372183) (lf 2089087)) (node (lf 6789122479188201341064) (lf 16980074669) (lf 121510733455517) (lf 3326257)) (node (lf 35736342700049) (lf 5704851525) (lf 1925283) (lf 1105999))) (node (node (node (lf 319495) (lf 1474639) (lf 319495) (lf 319495)) (lf 32438613270563) (lf 1712209) (lf 140203773485287)) (node (node (lf 3422740499) (lf 139652204838996) (lf 3422740499) (lf 3422740499)) (lf 106114751766673) (lf 123709622509769) (lf 3195139)) (node (lf 1286173) (lf 35738356244527) (lf 53332690034775) (lf 3178833)) (node (lf 106113677861009) (lf 963883583378350214) (lf 1071984270166769830) (lf 92369177608216))) (node (node (node (lf 79791760605864921497911300) (lf 123157785346106) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 486415151055273996) (lf 132506252353737) (lf 132507192107185)) (node (lf 117110136316053) (lf 3422871575) (lf 6376087579) (lf 3211535)) (node (lf 2214846487) (lf 106115691405487) (lf 123710025162911) (lf 3318163)) (node (lf 1400995) (lf 7969930299079227113608) (lf 1958123) (lf 94568469331996))) (node (node (node (lf 385055) (lf 13422362691) (lf 385055) (lf 385055)) (lf 16040468655) (lf 46734814781461) (lf 8389615707)) (node (lf 86871620378758) (lf 279255615845777434) (lf 53332555767837) (lf 3211553)) (node (lf 12819095703) (lf 35738289045536) (lf 123710025212121) (lf 10470088732)) (node (lf 56627600613411) (lf 1925327) (lf 7315497005) (lf 12080971816)))) (node (node (node (node (lf 1327238) (lf 13892943916) (lf 1327238) (lf 1327238)) (lf 26391030824968) (lf 14832738445) (lf 69826438324327)) (node (node (lf 10805715081) (lf 15435874383) (lf 10805715081) (lf 10805715081)) (lf 62126769446929) (lf 51682885550102) (lf 69827176546366)) (node (lf 7969822190145161576584) (lf 16980123829) (lf 139103322218701) (lf 3195205)) (node (lf 87045020344130017658339344) (lf 5167947781) (lf 884772) (lf 14362402902))) (node (node (node (lf 1368199) (lf 15033860192) (lf 1368199) (lf 1368199)) (lf 10994736881380318601250) (lf 53331750395921) (lf 1974385)) (node (node (lf 1220629) (lf 138552827412566) (lf 1220629) (lf 1220629)) (lf 132504104607913) (lf 123709622493337) (lf 3285391)) (node (lf 18143888187405) (lf 4362592287) (lf 53332690001951) (lf 3342673)) (node (lf 7084274890716363292816) (lf 44535120453701) (lf 132506789159081) (lf 105563317338136))) (node (node (node (lf 110512261243017) (lf 139650460008506) (lf 110512261243017) (lf 110512261243017)) (lf 3288719403) (lf 8265082710607389065360) (lf 1085498367919587536)) (node (lf 1237015) (lf 3355754518) (lf 14832853147) (lf 3326223)) (node (lf 4228112411) (lf 140200686117023) (lf 8265145767599913156766) (lf 3211631)) (node (lf 3020202019) (lf 8560262142083443753096) (lf 62129722712109) (lf 10469531676))) (node (node (node (lf 1433745) (lf 15033172035) (lf 1433745) (lf 1433745)) (lf 8781505959783715651750) (lf 46734747664404) (lf 8523833403)) (node (lf 18143619768341) (lf 549471593488007194) (lf 68725718556749) (lf 3326245)) (node (lf 1318945) (lf 12953575585) (lf 123710025179297) (lf 11543830572)) (node (lf 6912532515) (lf 5436448837) (lf 132507057873069) (lf 109962437656616)))) (node (node (node (node (lf 2483134469) (lf 126455380754476) (lf 2483134469) (lf 2483134469)) (lf 8560118009301034123428) (lf 663631) (lf 110621361578709332567638062)) (node (node (lf 14027071633) (lf 16913129596) (lf 14027071633) (lf 14027071633)) (lf 106114751783085) (lf 999917878962077846) (lf 140203773386943)) (node (lf 32437673631771) (lf 12148121757) (lf 121510330736797) (lf 3227975)) (node (lf 106113677910169) (lf 13691846853) (lf 7248314404) (lf 15436144742))) (node (node (node (lf 40133852209157) (lf 17047126142) (lf 40133852209157) (lf 40133852209157)) (lf 59926672416811) (lf 101553310987325458780586000) (lf 62129789829200)) (node (node (lf 15944596496389) (lf 138553498501216) (lf 15944596496389) (lf 15944596496389)) (lf 417827) (lf 1008925627905540248) (lf 3178761)) (node (lf 414348759850500116) (lf 4228341807) (lf 69825364418591) (lf 3342675)) (node (lf 2885984291) (lf 40136872591368) (lf 1925227) (lf 116558433779736))) (node (node (node (lf 42334217805837) (lf 13893107776) (lf 42334217805837) (lf 42334217805837)) (lf 4228243499) (lf 5704933395) (lf 1085498367650955440)) (node (lf 2080579607) (lf 106115288703129) (lf 53332555817045) (lf 3211543)) (node (lf 6375858207) (lf 1144019871287689390) (lf 53332690051105) (lf 3309935)) (node (lf 3020201989) (lf 745539) (lf 8389533805) (lf 116558702215196))) (node (node (node (lf 927837191354318982) (lf 17046683715) (lf 927837191354318982) (lf 927837191354318982)) (lf 35737416622121) (lf 120960776315076) (lf 68727732019293)) (node (lf 17593863946248) (lf 12953542837) (lf 105180088500219139439820828) (lf 3326247)) (node (lf 35736342749209) (lf 869299194036617376) (lf 1013431976714764496) (lf 12483354682)) (node (lf 127004935774371) (lf 7315497029) (lf 132507057627309) (lf 117659019165736)))) (node (node (node (node (lf 2508919334607006007301) (lf 12483723322) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 8560118009301034107016) (lf 1712335) (lf 132507192090799)) (node (node (lf 1812111379) (lf 123159530176596) (lf 1812111379) (lf 1812111379)) (lf 132504104607919) (lf 122060220711062) (lf 140203706269886)) (node (lf 10404369013426501148690) (lf 864793395117523100) (lf 9298167940976811278492) (lf 3244363)) (node (lf 106113677893785) (lf 98530627489893313900199942) (lf 7382818854) (lf 16912539772))) (node (node (node (lf 40134926016521) (lf 12482895930) (lf 40134926016521) (lf 40134926016521)) (lf 59926672416781) (lf 132505178579145) (lf 62129789599792)) (node (node (lf 10182728842672787832836) (lf 139653412798566) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 12416622741) (lf 8255152219) (lf 3178765)) (node (lf 14832345243) (lf 69823216705567) (lf 123710025195735) (lf 3277149)) (node (lf 225203073663139875) (lf 114912455598217) (lf 7449960491) (lf 131951596797976))) (node (node (node (lf 112711552868493) (lf 126456722931776) (lf 112711552868493) (lf 112711552868493)) (lf 7449600047) (lf 102157552558725185994768402) (lf 679987)) (node (lf 5838659603) (lf 101716906541208) (lf 51133398294557) (lf 3195163)) (node (lf 14966595743) (lf 35738289045536) (lf 436900847076114464) (lf 3219847)) (node (lf 99517413499043) (lf 1695949) (lf 68727060930605) (lf 131951865233436))) (node (node (node (lf 2214731785) (lf 126457259802696) (lf 2214731785) (lf 2214731785)) (lf 26941055115281) (lf 120960574849172) (lf 68727664902236)) (node (lf 101715631349911) (lf 12550840493) (lf 123709890978005) (lf 3326251)) (node (lf 53328528777241) (lf 1613893) (lf 1013431976446263456) (lf 1105987)) (node (lf 1384489) (lf 3984911095072614285324) (lf 1135037413930401964) (lf 138549740404776))))) (node (node (node (node (node (lf 286739) (lf 11543273516) (lf 286739) (lf 286739)) (lf 26391030841380) (lf 15906480325) (lf 69826572574823)) (node (node (lf 5436219409) (lf 14228774996) (lf 5436219409) (lf 5436219409)) (lf 35737416572945) (lf 51682885648454) (lf 69827243663455)) (node (lf 7969714099905612644488) (lf 16980074653) (lf 123709890928845) (lf 3211583)) (node (lf 53328528744465) (lf 46734143692805) (lf 15705358498) (lf 14227767303))) (node (node (node (lf 581639) (lf 1695924) (lf 581639) (lf 581639)) (lf 58827831877675) (lf 53331750395977) (lf 140203773485231)) (node (node (lf 5570224147) (lf 123159664394326) (lf 5570224147) (lf 5570224147)) (lf 132504104607917) (lf 123709622509721) (lf 3227907)) (node (lf 18143888236565) (lf 35738356244511) (lf 69825498701915) (lf 3211601)) (node (lf 123705863905425) (lf 1035941177416278150) (lf 132506789404873) (lf 94568200896536))) (node (node (node (lf 92919001391241) (lf 126456320278586) (lf 92919001391241) (lf 92919001391241)) (lf 11879686315) (lf 123709085524113) (lf 132507057856721)) (node (lf 117110136348821) (lf 4228177943) (lf 6107586587) (lf 3244303)) (node (lf 4228128799) (lf 106115691405471) (lf 140202833862815) (lf 3342687)) (node (lf 1351717) (lf 8560226109437932765320) (lf 1941613) (lf 12080873500))) (node (node (node (lf 9961593105864873607174) (lf 1695811) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12819226791) (lf 51132995510293) (lf 8389615675)) (node (lf 963857191877664902) (lf 549473243359494186) (lf 68725987057741) (lf 3277089)) (node (lf 14966579351) (lf 4362469408) (lf 123710025212113) (lf 11274616839)) (node (lf 3154452519) (lf 1925339) (lf 68726792233005) (lf 102265856147496)))) (node (node (node (node (lf 1409359877) (lf 116559775957036) (lf 1409359877) (lf 1409359877)) (lf 101716168335497) (lf 15906480269) (lf 61030076833839)) (node (node (lf 11879456905) (lf 16107044943) (lf 11879456905) (lf 11879456905)) (lf 91880723694654925561987088) (lf 122610110881943) (lf 69827176415294)) (node (lf 7969822190145161560200) (lf 12953428125) (lf 123709890863261) (lf 3227973)) (node (lf 87046200935750735069642768) (lf 5704818693) (lf 7248314404) (lf 15033171975))) (node (node (node (lf 1630343) (lf 15436513382) (lf 1630343) (lf 1630343)) (lf 1417261) (lf 62128917192777) (lf 62129856946257)) (node (node (lf 15944596496403) (lf 139652339056726) (lf 15944596496403) (lf 15944596496403)) (lf 132503030800529) (lf 119311307448473) (lf 3293443)) (node (lf 51129505521685) (lf 8523358271) (lf 69825498701855) (lf 3195219)) (node (lf 8265006124671624773776) (lf 40136939708425) (lf 131957033582792) (lf 10201096216))) (node (node (node (lf 900812294115631238) (lf 12885450816) (lf 900812294115631238) (lf 900812294115631238)) (lf 3288719399) (lf 8855378520966094717072) (lf 1085498367919587504)) (node (lf 17044108140563) (lf 4161060886) (lf 14967070875) (lf 3195157)) (node (lf 6375596059) (lf 140200551866543) (lf 9371954918371161129118) (lf 3244399)) (node (lf 24741763391493) (lf 630851) (lf 8389501035) (lf 109961632350236))) (node (node (node (lf 1302663) (lf 15435874371) (lf 1302663) (lf 1302663)) (lf 1450033) (lf 414377900465750036) (lf 8255266875)) (node (lf 18143619751945) (lf 4501284809600976371738) (lf 51132995575837) (lf 3211559)) (node (lf 18144022470681) (lf 12953526449) (lf 123710025113761) (lf 1474567)) (node (lf 6912598055) (lf 6241787981) (lf 139104127639725) (lf 11274936360)))) (node (node (node (node (lf 2483200005) (lf 131952938975276) (lf 2483200005) (lf 2483200005)) (lf 8560081976655523119240) (lf 647239) (lf 110621361574202983892762670)) (node (node (lf 14027202705) (lf 17046683727) (lf 14027202705) (lf 14027202705)) (lf 132503030849709) (lf 122060287959190) (lf 17114710238)) (node (lf 32437539397651) (lf 16980025517) (lf 139103053717661) (lf 3342663)) (node (lf 123705863954585) (lf 14228750533) (lf 1892455) (lf 16107044871))) (node (node (node (lf 40134925950981) (lf 105565599039546) (lf 40134925950981) (lf 40134925950981)) (lf 59926403964965) (lf 101553901283135817486237712) (lf 62129789829168)) (node (node (lf 46731190542357) (lf 139653010145376) (lf 46731190542357) (lf 46731190542357)) (lf 417811) (lf 1794139) (lf 3211529)) (node (lf 414348759850500108) (lf 4228341791) (lf 105784551419033653416149022) (lf 3178845)) (node (lf 3422855203) (lf 43985364631560) (lf 7449976939) (lf 117657945423896))) (node (node (node (lf 9887797112474236461060) (lf 116561118134336) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 7449468971) (lf 6107619411) (lf 1085497268139327664)) (node (lf 47830836387863) (lf 101716973658265) (lf 68725987057755) (lf 3227927)) (node (lf 10805829787) (lf 1144019871287689374) (lf 53332689952801) (lf 3342703)) (node (lf 10773096719422698307588) (lf 876611) (lf 7584194637) (lf 117658213859356))) (node (node (node (lf 1187857) (lf 116561655005256) (lf 1187857) (lf 1187857)) (lf 62125695688745) (lf 990910679573102740) (lf 68727664902236)) (node (lf 17593863929864) (lf 12953542829) (lf 105181121531399715726917660) (lf 3195179)) (node (lf 53330676293663) (lf 565315) (lf 8302034753247350751392) (lf 12885426183)) (node (lf 783718705347707014) (lf 5167947789) (lf 139104127393965) (lf 123156577386536)))) (node (node (node (node (lf 1105927) (lf 12886376512) (lf 1105927) (lf 1105927)) (lf 1400875) (lf 1695943) (lf 140203907735783)) (node (node (lf 3422724115) (lf 126458065109076) (lf 3422724115) (lf 3422724115)) (lf 106114751766697) (lf 123709622509781) (lf 140203706269886)) (node (lf 120409073885339) (lf 1135009372759752860) (lf 9298154428528259072156) (lf 3260747)) (node (lf 123705863938201) (lf 98531217785703672605851654) (lf 6912786470) (lf 17046683655))) (node (node (node (lf 40134926082057) (lf 13893058618) (lf 40134926082057) (lf 40134926082057)) (lf 59926403915789) (lf 132506252353741) (lf 62129655382064)) (node (node (lf 10182981046450943836164) (lf 138554572243056) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 12148056213) (lf 6241869851) (lf 3195149)) (node (lf 10805813397) (lf 8523341871) (lf 140202833862875) (lf 3211615)) (node (lf 11208532131) (lf 128106595131529) (lf 549499634927362090) (lf 138548666662936))) (node (node (node (lf 112161730035853) (lf 131954281152576) (lf 112161730035853) (lf 112161730035853)) (lf 11879702699) (lf 1744981) (lf 8187953202)) (node (lf 5838725143) (lf 105565532782744) (lf 68725718605853) (lf 3277083)) (node (lf 10671579287) (lf 4362584112) (lf 53332622934048) (lf 10200743943)) (node (lf 99517413531813) (lf 1794253) (lf 62129722466349) (lf 138548935098396))) (node (node (node (lf 3288473609) (lf 131954818023496) (lf 3288473609) (lf 3288473609)) (lf 62125695672361) (lf 990910679573102740) (lf 8389492828)) (node (lf 119307280507017) (lf 12550840477) (lf 139103322218715) (lf 3178801)) (node (lf 35736342732817) (lf 46734412161093) (lf 1013430876934635680) (lf 13422362631)) (node (lf 26940786663461) (lf 14027432133) (lf 1135039063399170220) (lf 139649252048936))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 109962706092076) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 22542538801160) (lf 13758931085) (lf 62129856897071)) (node (node (lf 2951695242168969035784) (lf 14362001487) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 62126769446953) (lf 51682885648406) (lf 69826438225983)) (node (lf 7969822190145161576596) (lf 12953493677) (lf 139103322218709) (lf 3350935)) (node (lf 53330676293657) (lf 4899512325) (lf 7315431461) (lf 14228185172))) (node (node (node (lf 1122439) (lf 14228553812) (lf 1122439) (lf 1122439)) (lf 10994736874783114616866) (lf 62127843418185) (lf 140203773452463)) (node (node (lf 5570256915) (lf 126458199326806) (lf 5570256915) (lf 5570256915)) (lf 132503030833297) (lf 119311441666201) (lf 3252619)) (node (lf 51129505521691) (lf 69823350956091) (lf 53332690034719) (lf 3244369)) (node (lf 123708011454617) (lf 1035945575865442438) (lf 132506789404841) (lf 12080840728))) (node (node (node (lf 110511187435657) (lf 131953878499386) (lf 110511187435657) (lf 110511187435657)) (lf 15906218125) (lf 132505178546321) (lf 132507057856689)) (node (lf 98966516727957) (lf 4161159206) (lf 4501428942933745877018) (lf 3260687)) (node (lf 6375612447) (lf 140200686117051) (lf 140202699612375) (lf 3309933)) (node (lf 24741763391523) (lf 8560262138234951729288) (lf 7584194667) (lf 102265050841116))) (node (node (node (lf 1187975) (lf 14227767363) (lf 1187975) (lf 1187975)) (lf 16040452263) (lf 50583239802948) (lf 8523833451)) (node (lf 117658348609670) (lf 549473243359494170) (lf 53332555702301) (lf 3227941)) (node (lf 14966841503) (lf 12953575609) (lf 123710025212065) (lf 11275395112)) (node (lf 56628003282983) (lf 128657491869900) (lf 110016824881924623630434348) (lf 105564391079976)))) (node (node (node (node (lf 2483101701) (lf 117659287601196) (lf 2483101701) (lf 2483101701)) (lf 128105521160329) (lf 8707854109071898083468) (lf 69826438291503)) (node (node (lf 14026940553) (lf 16107823216) (lf 14026940553) (lf 14026940553)) (lf 91882494582086001678942224) (lf 122609976533143) (lf 69826371108926)) (node (lf 1269787) (lf 16980123821) (lf 139103322218653) (lf 3293509)) (node (lf 87046201075363972919820304) (lf 97926090784102505085681668) (lf 557092) (lf 15033491552))) (node (node (node (lf 1122313) (lf 16107602032) (lf 1122313) (lf 1122313)) (lf 26941055131685) (lf 53331750363153) (lf 62129856946225)) (node (node (lf 46730922074131) (lf 126458870415456) (lf 46730922074131) (lf 46730922074131)) (lf 132504104607889) (lf 123709622395033) (lf 3326211)) (node (lf 51129505521677) (lf 69823350956079) (lf 69825364451415) (lf 3227987)) (node (lf 1335331) (lf 44535120437257) (lf 131957033582760) (lf 109961363914776))) (node (node (node (lf 24740957921293) (lf 109964048269376) (lf 24740957921293) (lf 24740957921293)) (lf 4228259887) (lf 5839167571) (lf 8892402629997261095088)) (node (lf 1677910035) (lf 34088216215574) (lf 122060556427418) (lf 3227925)) (node (lf 4228112407) (lf 140200551866527) (lf 9371950412022486253726) (lf 3260783)) (node (lf 3020234789) (lf 745549) (lf 7315742765) (lf 10469629980))) (node (node (node (lf 1433735) (lf 16107044931) (lf 1433735) (lf 1433735)) (lf 26941189365801) (lf 50583239688212) (lf 8255135803)) (node (lf 17593863946260) (lf 12819325083) (lf 68725718556701) (lf 3227943)) (node (lf 35736342749213) (lf 12953526433) (lf 123709890961617) (lf 1474695)) (node (lf 88859811084653856798556166) (lf 7315529805) (lf 139104396091597) (lf 13892911144)))) (node (node (node (node (lf 4630683653) (lf 138550008840236) (lf 4630683653) (lf 4630683653)) (lf 8560118005452542083208) (lf 778319) (lf 132507192090855)) (node (node (lf 7674638256168252833928) (lf 17047347326) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 106114751783081) (lf 118761685827734) (lf 17114710206)) (node (lf 50031738724379) (lf 16980025501) (lf 8265136760400524181660) (lf 3162443)) (node (lf 123708011454623) (lf 1630279) (lf 61029808136231) (lf 16107233392))) (node (node (node (lf 22541666230281) (lf 12482797626) (lf 22541666230281) (lf 22541666230281)) (lf 26941055082509) (lf 101553901350691461298487312) (lf 508967238280806448)) (node (node (lf 46730922074117) (lf 131956831289446) (lf 46730922074117) (lf 46730922074117)) (lf 3959840803) (lf 6376104027) (lf 3227913)) (node (lf 414348759850450956) (lf 8523341883) (lf 105785658228184424664121374) (lf 3195229)) (node (lf 2886000675) (lf 43985364615176) (lf 7315742763) (lf 123155503644696))) (node (node (node (lf 9887797121270329483268) (lf 117660629778496) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 4228243495) (lf 5839151123) (lf 1007699)) (node (lf 5838675991) (lf 106115288604825) (lf 53332555816989) (lf 3277079)) (node (lf 10805829783) (lf 1581121) (lf 53332555735073) (lf 3252619)) (node (lf 95119098552483) (lf 876635) (lf 7584194605) (lf 123155772080156))) (node (node (node (lf 2214731789) (lf 117661166649416) (lf 2214731789) (lf 2214731789)) (lf 62126769446959) (lf 120960776315028) (lf 8389607532)) (node (lf 88520954929301) (lf 12953542813) (lf 105181121517887267174711324) (lf 3260715)) (node (lf 18143888220177) (lf 581699) (lf 1013431976714764448) (lf 12886007872)) (node (lf 1035923583082487942) (lf 7315628109) (lf 1135039063399415980) (lf 126455112319016)))) (node (node (node (node (lf 73735) (lf 1474627) (lf 73735) (lf 73735)) (lf 32438747504683) (lf 1827023) (lf 132507192058031)) (node (node (lf 5570207763) (lf 131955623329876) (lf 5570207763) (lf 5570207763)) (lf 97318390276241) (lf 119311441764553) (lf 3162371)) (node (lf 102265185861787) (lf 1564735) (lf 9298167940976408625308) (lf 3293515)) (node (lf 123705863938193) (lf 98531217821735768159698950) (lf 16040911047) (lf 17046757502))) (node (node (node (lf 79790579942186610048679940) (lf 116560715481146) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 486415151055323172) (lf 123709085556881) (lf 132507192107241)) (node (node (lf 99516339658901) (lf 139654083887216) (lf 99516339658901) (lf 99516339658901)) (lf 101167217803412) (lf 6376087635) (lf 3326221)) (node (lf 14832378013) (lf 8523341855) (lf 123710025195679) (lf 3244383)) (node (lf 1351843) (lf 119311039013001) (lf 16040960235) (lf 139648178307096))) (node (node (node (lf 253969) (lf 138551351017536) (lf 253969) (lf 253969)) (lf 11879702695) (lf 51132995625029) (lf 8523849851)) (node (lf 84023517438318590189256710) (lf 1531963) (lf 53332555767885) (lf 3326235)) (node (lf 12819095707) (lf 4362584096) (lf 53332622835744) (lf 10201653272)) (node (lf 1368103) (lf 1925325) (lf 8389501005) (lf 139648446742556))) (node (node (node (lf 5435957257) (lf 138551887888456) (lf 5435957257) (lf 5435957257)) (lf 35737416605713) (lf 1761367) (lf 16980484317)) (node (lf 119307280490633) (lf 16980074677) (lf 123709890977949) (lf 3260721)) (node (lf 53328528777233) (lf 5167980613) (lf 1925351) (lf 13422878792)) (node (lf 22542605918217) (lf 14832771277) (lf 1957999) (lf 12081004588))))))
set_option maxRecDepth 524288 in
private def p2292668 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10d2308c4190c21185620c86148a73105c29c4535882e14d229bc4170a6d0e3e1ba838e8087007c0214041803e010201fc01f007d0e7e012839e873b00941ce439b804a0e6a219c413086510de209843681bf008406f49ad883e26b2026c0270099113620d844c8897106c22540e78052039a071c02901c5039601480e483ef00ac0fb4629884218a20fac02b03e907e601581f88a9b107c2a6454f883e153a2a5c41f0a95241e014890694ff27fc33c4a7d8a8215da53dc44f01ae121a1e3c3a1078d1b1e36380649337037c003899b0da529e6270867894ef035c165491787b2245c39e4a7581ae2102351c6a3000d29ce1c183b294e3138433d494181222502537c53d0d3129b62a08443094615ca535c2a7052a01ca38cc4610cb906fe3bb81bf00150d56228865c86a70d5403883528dff0f6430887190eb61d2a372c6ff0ea21b92534ca291031299e29084908ee720f43b94a6580960432531c665135d298632f867a94bf07142c54a5d8a6614bc48c4a5b88c6119a52cc397092d295e29085ff0d39295630e864c8dc31b84032418b80ca062c370c6c10eb21b82527c4690cae293a529c6230d2d2946302859a89330e8424c4a4f8ba619d2363c7510d8d293616284889497120c2ce4a498d16291e0ef85ff0b4529162f98650920324043e34a438b4a1874329451d82461472520c5d30cf9118e231858e947f134451447938f26002a51ec383145d28ee3298655081216fc1f34a398992124251bc40307fe0f0251ac54109210a5e15482969467011404b4a318842106c3294a2f8cf228b632b84669457113c244451f885a18f228cc51f07ba1462514c65f0cf1289e06584948ee71dcc0394a258196288e2908494944311542918484943f197c346469f8eb21a7c003470d8eae1c3250ec24d058d286e06b80f09433012c10c4a17819e03c235bc7570d6d28562f7868094271994508c4e90cf11c8639083d8941f16fc3294a0d864227e2505c49f08ed282628084ce940f212c502c32106bd280e190884a878f012c1e34a0189c211a24ffc65708d127f606980cf0d4d27ee1c1858893f3035c16449f787321672149c2a3052601ca4fac17b0ac127ce06287de93e30a041b246c38d8601924f7c28113cd27b61cc859893d709e41b249e980ca1c8c3ac86c093cf06041b249e5889e11a24f1c0b513951c6e38d83d893c305e41af49df889e119a4eec55301dd276e1c1859293b3061c07749d789c627324eac5d70b15274e143836493a314842ad49cf870624fa4e6c38308dd272e0bd89c9807a03d24e3c5ab0ca927160e6820a8e3b1cec355c3d90d561c724e1c0cb129927060f4859c937f00f407849bd83d20b1a4ddc5db11b926e60108023059526de0f48204936b07a410349b38a0211ea4d8c1a305520b5c1b949af8ba619da4d6c15b012201ca4d5c619135317a432549a782d60d7a4d2c32d06b9268e14c807293431604005429b855e0a6c039499f8bde0f9a38bc3a109211a86350871707b1267616482c701b607b40f586a693371d6c35149998516265e218863c932b197c33b499382be047a4c8c60511a1263e03e807b06c526362da85889317113c2434989876601fc1d849878cd60b924c2c6590d19260e31082990ca5260619b82c8868b12bc1a2497f8cb219e24bec265043125ee302863292f30e8424d49778e320f624bac2b106420b9a4b9c5c50d0125c61a6834f00e525be2a0869892db0cdc430495f8182257a1a2c19d02090d0e1a1834492d714a434649698bc219f24b3c4e108dd25964a9839492c7110c257857c92c30d241a58072837b08640de821a92bf145423b495d88060e524adc5c512b3134434049578ae615f40ad81aa92ab0774150821a92a71014201868092a3187434b40c9824603224a7c32106b525361d084969297197c4a4c5e10ced251e27789458cca19e24a1c6570cf10d161a28072928309840ac8072852f0a5c039493f889e11aa36dc75b0db524f63cb800a92771ddc46a493989a211da14ec939053a0a8442e493990060aac40a49378ede002a49ac00f0022163a499c76b001524c6271846e8deb1d6c37a492f85aa0b5c40e492d8f0e2214039492b888615f2494c7770015249e3b9800a8def1b743a886f6924b0c2c3d3447d818611f2491c2d305aa1f9a490c5410d29247e155865282430584090491d88060e4a48dc3370d19246603283d90d86245e3ad8718922b0f9428d49138a1211da488c31f121f148434c490d8a0e11da485c507095611da484c4e303021572483c15d01c5047608e84ce920b09e4481c17906c9240628684ff07cd23fe277867891fb0aac0c9837291f7019402186c10eb21aca47cc4d10cf91b2e38a86b180ca1ac436548f789d2157247ac2e50cee08cc1ae48f38bc2162a478c44f0cb923be27d850507cd23b60c3835e91d711242bc48e983020d7a473c1cf0b15044e09b813300a2045408986a7800e0194351875b0d851a9600386a70d49239606582c891c701a4035835091c3001c1ec86a50eae1c6a46fc5070d01237633286768d5f001c35886ae91b7020446cc065051e1b043ac86fc91af067c0c8807291ab076400548d38706119a468c1e90b35233e06b8488919b07b4303859a91970374295832b1193121c32d82c8918f10a42738560918b0c84461c28106b9) (ReplayFast.packedGroup 6 0x1cac3618b410cd618f431a8b6f0866180c4e48731098e063a583cb1d167219ac5958b4d16822c1a5bac30b062a0c5c5bb8b6d17321d843e587cf16ea2cec5cec365030603b4361820b038e1a8a5b9cb73174e20cc340882b0b8a2e7440e830f0ffe09f431e8423174215e25d3cb3f174b1a042e2881d061e239c3ff4ba3830e0d925d0c521105615045cfca7b10512e762e282870c7a18d441584230bfe15e434b853d063e2a8c3ff85f50bda2b9a5cdc31f0d2d2dce340830b062a17145cc863d0c6a108c2ff8b9b16e6218442c85790a42150453d885697370c5c1858551172e21845bb817b09c615742908694973309f41438802972f2b841b24b95867e0cf43614b938392162a5c8c14f01dd2e3e01b818301e92e360bf856095a318f456884310d852e2e143835c97132ccc2348b4f96a22d3a5c3c205001e08225c2c1af0e912e0e5b68b7717030c9c5514b7f856219725bec03d040d2ca61588b2896f7134c2ae4b798042007c0794b7786160c5c3e44b75864a05cc5b44b73850e2dc6190835c96df0fb41f5846e96db0c5418b87c296d71d4c30a4b69850e0d8a5b3c18716bd2d9613a825704b608142c3863496c70adc32e4b6186460d8a5afc413082e157a54fc187160a2d0436086c30d8e1ab43918741153e2d445af866d0e612a7e32d8321153d2d7e5828b4116a210d42af853916bb197406882b70d492d6e1f9846e96b309641634b57806200641054b5596a21cc25a9c42909be15625a8c46907e211aa5a7c6ab0e7613d239acb330d821b1c39a87410a6a113c49f846907e213d25a4c18716912d3601b80f501022b0c59c8af104160ac45a0866b16422d2e39e8b44969303d40188aa0968f173c39842ed8cd62cac19b89bd05d9131e228811709b62ccc2634b458cd60cdc4fc868d16872ccc29a4b4186f20dd42354b0795e21b0c3358b06967f061c4e94b3d82e60c941af4b3b84e60c8c1ae4b398cd62cb458080ee966f0a140c18362966b05cc0a880ee9667114425b846896630ae458f4b07960a2c1a597c45109a614942634b018cd605445804b2d828a051c346418f8dc2063a595c419082e1a22594c3790cb92c9615b8b24964f19ac2968b00964b0724231865c9647172c2ee873095a318f431a842915a12c7633583390c121a2a583cb070cb60adc15c846b071a1a8a583cb21160e2c742c74b21839207443518b1f88a6197258ec3890e612c6e18b87c08fdf1fbc1f34b198fce0c2c3f14b178baa1c6a58ac38312e61622589c3270d192c461938ad6961f0e0c2354b0d864e0d72585c6050d112c262af86310d1d2c1e2e3858a960b114426984689607180c2e3863496030cec3464aff816a138c099855d15fb043c29084ce95f70c9c4f04af98bfe1a5a57bc11505d52bd6121823f00aa089435086ba95e7214c1f34af18042007c0784a9d953a03ba577c32f06621ab2576c4350d421c8a575c66b064e25aa574c5c511cd2b9e41283e695cb239c3e14ae387060eda570c18702f21f5a56fc0b509c611a256ec66b12d52b6e0e7880e95b30c5c3ec4ad78cd62b3a56ac4d309be1c82569c42f084a2b12568c6030e612b3e302868a959b1ab4389839c959721fc564c3830b1d2b1e211863c958b14942968918958700dc0c280f4958300f41054abf81ea03bc01b89fc957b088c0dd4abb8062081a55cc453019e02a255bc27b009e090a4cfc80b133e205255ac45308d12ace26181188def046437b8226956322e42c0874e85db19ac34582ed04aa16ec557c0650ea61842556c5210a8229ec4554aab8f7216043a44aa981962602213c427076d2a9e2148918954b001c37c8226954709e41ae4aa1866e0ac44c08a9f95220b1a54eca250ab92a6e05c8051070a00d40e6801a952307945484a99863e1a62488c91114f52a161998a84952f0c2c4144a958ffe2a4e1858802952307844fe4a8f83c2071c10346cb882a1b2c1cf4a8d839e2752545c2810c792a262e2858a950f073c1054a85856207941634a8390d622243c686a6950309dc2e48918841b041410681069477197c50f835f06ba19e40a384b70a6a02044bbc6b10e891e3e0238447012d1e1e06786a90d9219723b1c5d30ff11d6e33e867709ba13c4330871a8eb3043408184a101cd1d5e35285df0e351d463c7800a8e9f1e6c00547498ebe002a3a1c78700151cde3b1800a8e0f1e7c005441d8ece002a1d3c41d074d0e8e20e83a2874b10741d2439f882a0e7a1cec41507390e6e20a839a873f0ddc1cf439d86ee0e721cdc37707351c0e38387028df71c1c37d46f38e0e1bca375c7070dd51b7e38386de8db31c1c36c46bf8e0e1afa35cc7070d710f663a183d880cb1d0c03240078e86001a387c7430e1d1aa63a886a88e671d443a747298ea21ca222dc75708b51bbe3ab86ee8dcf1d5c37346d58eae1b52367c7570d9d1c4e3ab87128d8b1d6c36247318eb625da351c75b0d451cbe3ad87368e171d6c38546cd8eb61b3235ec75b0d791b063ac86c08e5b1d643a4445b8e5e116a38fc73308b51b26398845a8d8b1cb422d43d98e3e0f62032c6c900c91b0636080648d5b1b1403240078d5a001a354c6a9000d28c65188a3a93fb00844fe46ff88321bfa47dc01f11f523f616b88fc920320f44804981856226020f7c02303dd116e1bc845a8c27106430944358826)) (q (ReplayFast.packedGroup 6 0x1f4c40683f7160e17445428ba71136220c43387851542246426e818e979f1994184867909d21f4a550c2b11106219c07a80ef0062035c5508b351132228c5ddc31f12dd0bae537812f10aa2cf45a28b3b0cca19dc33c87851106019437c86ad0d9e0fdc43386650b9a178448c84dd097212f45b1822717760bac15c80bd002e2f0e00a858e9777089c17482eb05721a940188bc3177529be0978a6f128e2f3a5e8c25904a208125e7c8dd0bc22c625e6c14105cd2f2e12886fe94df04bc3328a6f0cf12f0630c869494df04bc5e085e1025e13bc5e08a6f0f922f261898802978f07142c74a6f89d613642778b4516762cf453783130f9e17345e24a6f89d613642e68a6e978b1d843e5891897870d6407a4bc191ba04ba5dfc91902e60cc41af4bbd84e60cbc1ae4bb5871a07442c74baf89c228a25d6c2b113792eae2e6867697530adc11182ea971f0f643a34b6188a2119a5aecaf30b0624a25abc79d10e624625a5c78d10d624625a2c2851643060c1b24b1b8fae0c4c408471d8e3a13ca58cc309060e1f0a0a4c14905cd03b60768bae95ff13ac2ec8674955b104c20b855895370de41ba846694fb2bc45a0891894df20243b48805123104be09787e50fe21e8c3fd8a7d0ff22c643f18a6f15f62c6a537c7fd0d020c5c2f785e90f821fbc0bc89e115fe0c7c53787f494fb1e8c3fd8b190fc60c5418b87e1110a1f024dfc32706bd1ca601c80f485db18042cc420185160d92097c12f0f7a22844248201155a1ca441889bf16720bb24dfcb2110bd0bb6335862b112221c43cc82b1066e260434682c7019e14840f082ed006e2b0c07a88b31696020404185790d462d5c22183b710fd0bb61588337058e07940f0866b0d1a2ccc4c080cf05da27f436186c700621b6c3a080f5023205ec5a2472990be1ef44188bb510be2c84460862b10be2244438879906120c1c3ee8817160e1ca44598a850d8e1ac43a08bb9098e14dc53d88ab14fa128c43f803d137e2a6c54789fc96932d2435289c580622712394cb07160a2b7c271817b13c6113c2b0855d16de14e421a87290e812d260e381e104092cd61638a9105912c8605a8b20964b20c4590c3090fb92ab641888bd10be2a341838816840304bc3de88a110922ea41008b3d0f7a02d43ee8831155a23045c08ae38626205a556c7bd016e02bc44888710f322c943de80b7015e22444388799175622cc5568579088621fc01e820b041206c43528b3b06ca24fe0c186ac840304bc4508ba90f7a21245c7893f166a05cc5d68b3901de03d413688c101aa080c10088ab1392163c1c48b210abe22cc57185410af12c8643f862b084610d4521872711722a7e38989d98736167249fc12f11422ea43de8849112221c43cc893f0cd60c9c346868b0a422764139825916c20824459803d0af2110c43f49d98cd60c9c3468afb171e2d2439a493f825e22843de8ba90f322244424862b13b222cc4608b8f15c615e42a088ab127e0e3459d8a9e95c7108c221887f007a2b8a54fc89110e21e6435886ad0d862ee45908ac910fe110c2bc85210a8222ac2278b5d131527665c7818713b2272407a8031153e09cc5b04ba98f7a20c445e828712062ea43ee4bbb806207441054bb98cae19b43378b510e412ede0b9835e976b20c418487dd016a2ece0b68bb181a603ba5d4c31317512ebe10581b104112eb6192817306c52c96142827316492eae5d187bc96c3061c5b04b258d621ab435281c9164a163c336866f07121c825cbc3370d152c860e48b9716412ea65468816974f034c158833505912e962ea8730974302bc06680ee973b1d2c30a4b998baa171c2c387210d5e114c057846a972f0ae435249e993d210ca5c1c5830e9d2dd644983e6825f04bc3d9882706160c5418b8855101a24143e94b558a421a32442c17913e10fd644283e6825f0fd43d4812f0f4e0c2c18a87ab15eb2e043d2412f8f7e1e9c1858315062e1a043d587a50f4217140e7827913ce1edc551836504860c7c095812f12de27943da43f587ea206c1858315062e20d440089050f8d0fd61fa8af5016a2e0c5aa4b7384f6082a5a6caf30bde217257acb73169a1f1457d881d061e2bd43ff4b7386160c545c18afb10062ba43404b47887a15e257acb070cd6131c5a08af116722cac0e7858f15ea0e243618b4711cd2c1e01b817701e92bd6335833904de1a2c12c820495cb17c42fa888f07cd0fd61fa80b7015e02d4572876d103e208c3e28311063220743ff8b3b154609e41928b9c95cb2b9434043f5960e2dcc3408ba5168217145c7882f104617a42f785f115ce1ffc25a8279039e0d9410582430b1e05e401883f515e92dce34085c5062a0c2c5b98b7511ce200a5bac31515ca05e44f08365063e09e440c8815102217a434c853d133d2b962e28317062a2b925b9c30b16ea21745bb88530bd217bc0bd8b7296eb154418b8315030e2e5c13c881516da202c2f485ef16e72bfc1f34b0796e62c1c05a80af016e2dd45aac7c5169b0c4418c881d16472e043ff4b078cd62cac58e8b4d15e22ce45a086c30d621d145cc8b0716aa0c9c40e830f06221ffc3e2827d16452e663358b2b16722bc458e8b4d0d621d143618b41160e2d54193830b062a2e0c5cc88031647131c5918ba096ab2d04595868d0d162ccc29a8603089e2d525d0caf10d62) (ReplayFast.packedGroup 6 0x10646254aa788262a9a62bc41718ad1a9e01186a697d3105c5f44a5d882e2972263c66f098d2b1620b8ac497fb105c5fe4ca986ea32a25f5c37917d52d5e44a8b56978b1f3c5e24bcf8cde2f3a689c2b715792ae615a8ab8965f19a459746cb804a1b2a4cfcae5133d2a8658c8aa09a2302fc3a44ae58bda2b92687c80b07cd343641e83e6874f00b41d343a5805a0e92685c45108a61abc38a872107360bb2684c287040931ee01b803118f5341e337865c9a0b32840734c1381ae304a5d6c3211759340e32b867680d301a402280e70215123e44b83e6891b123c24683c28c73020c040863897fb14a42928bfc99ff33fc4184d01805200b424b43a3805a0e8a67fc30f0ffd1e4e0ec879299fb10bc0c4856099f710bc2af4cf986fe0e1c4704cf78a5225ac32b848499eb17143264cf38cbe1a22678c4ef0cf533be0f5859c99db1804675c2250b7933a647c8476923b247423c4ce789d219f2672c1c5057d338e197860f0d153386202865499bf06043d04cdd81560afa66dc1d9126533660ec870699af076449e4cd583b21d42669c3c519a310141ca4ccf90aa0a044064ccd8e061c82665c1d90e9d33262e9858a998f2e54361852d0d1916461f58590998b0ac419b82ce99870e541e04cc18096086a236c37906ea11b265fc0490435243624e890c997b13bc4f24cbb8cbe28423e8c7d107cd32e62d483a10b4532de210841f0d2924ae254892a996b27fc33a4bab8cc22eaa659c4d70a4a1572658c1df042132be2168558995b17142c44cab988211ca626cc4d0b1d318626e8c609487324c4a8829b148532a634f8709071d329e2e98994994b077c10a4ca38c3a1a72650c10d02ae042264fc24f0ac2157404281530d59327630e892099370aac16882129933127c2484a439486111c4b04c9780fa01fc31e4c95824e03ba649c61d0d2a059c34b4c9180fe01ec2af4c8f816a2792540c2a10c991bf6194832b0d621b0437e8a8109aa13946278721051e323633085d10ced2a0636086fd0cf219f43308663150224642f2828e94eb29d4079494389c2250c5004a818bb22a02645c0d3028a03ca644c3990915321e39e8536990b061407946a783ca07843534c8389a2313252cc2cb0b3a032c52c4c8186f631fe2e9858898fb061c270855c98f729143614c79899228c20fac61d12a2168c2c0826503e931de32d848898eb17340e488e098e703c4638c0af016e1a8a637c0ad0d4931b618f835c98d70fac48c4c6989aa19f2633c5d318cb138433e4c6389aa3186331867898bf176433e4c5d83d226d41d6859c98b70d741b28c0b0652062448c4c31850a30c262cc16b0205315e2958523123131561cc848898a7176c33e4c51865e0cc448c4c4d86f611ea2e4c5c91899313e13b8a81123231363308676989718243018918989305ec47b4c47815611da622c5b90cb9310e06182be98830dec2c44c3f885a157a61ec0ab08f1038e24b849102ca038a61dc6050b3118c63188aa70cce1a2a568c3630d1e25ac0ba81890c12180c334891915a22a9c1fb85588d771b0435d80549873030c23b4c2d8cce30b261bc44f090930d64c282c698670cbc13b8362962f171c58b4c3183120d92617c605159e1a3c3338ac4985b19a448c4c2b8b1e00bc6004c298196124a613c50108ed30963348688954f10c45534c2381ae27e432d8486984310b431d4c1f8bae18d260ec18706c5306e05a89d69833056c2a74c17850e269260ac8cd13f9304e0bd80ee98230e644e04c0f81ae03ca48ec91d08ed30364a9839298170cac604c17506bd301e22784530b3a1a8c388839a93470ab44d14c058cd62122601c32d06bd30061bd83c297ff0e5c51a4bfd87362fee389871a97f3055c0714bf7818211da5fac39308e52fce27d853d0aed2fc601880b301e92fbe32c868a97db173c4734beb88aa115c4704be98e3614c43564be7839e09f44db4a4585660ad4351470b871e1c2c35a444181ae0b32153c2a7088229125f2c3090f8d2f8e312869697c3197c5efc32d0d190df62378b0506fa24625eec5e111cd2f6e17380a10dbf0b9417385b702321b7c3904aa195421f125ecc28712052f5e19b8adc97ab0ac419b89bc97a70cd419986ac979f045c5974b4b89de28a2097c889169504a645a8881115a110c251857c81db04a440d81290f5220fc09780ed06121f1c05a89c589de29fa076c1290f5220fc41d88370ee204bc41a8bcf0cae198433189c50ce628bc23483f3002e02d405787210f8e1abc18980ec938b2d1441d88370ee219f427784eb0f8e1a8418986bb138903b6400827901da0d924e2c80104f20d941ae89c502e6015448c825304812f3e094883f025e19e433b84ef0f8e0c4c5e6c5e11001050615a865c825304a43d38129104e04bc09481411753251c3e28a6f15430c343ff4a6f8cca25220a0c8270cca19e433b876d103e208c40e84d909d62d1459d8b3d0b9a2462094c12f025205043d9894706121e8237dc14302a215720a0c7b30f56199433c84eb09b219dc2e68b3b0f621eb439086fb14de0c941758aa306be0adc113814105d129be3d887ad16761d7448c828516e10bae1928bcd06bd04a60978a6f05d6220c43387850cca23745508309060e19e43e9880d07ee02cc05684dd025217443908ba90d5d2a8646e83570cca2f3c18483070cf2))) (q (q (ReplayFast.packedGroup 6 0xacc15a81510c1e037c36986d71be21a8a709c3190ffd377e0408dde9c23073c2c74e0f96ee3772706cad30761382e18b8dcc9c130b1c16480db0d4d2ab6556846897f711fc6d28da912d610541ce86670cd22fec38884df0e612abe5ef89850d1e199c4dc8419155d381e1c6858e9c0b287c40b8e0390fe38060e78ac89bff2a6c3518a4508a60b2404c84689a6b0e0c4034aad955a26142ae82c7059205d40c48d349bfb2b4432c86670cd2137c34782c71bf7079437f4df98a52345a6fbc0e91bee129c6fa87f29bef1fac6fac32d1be707a44de8d4d11a2167415a89850042106430783770a5a037c36986d7148a37c63638285170d235646a8def809637a246ac0c302120afc01488d4927324e45144ded804e04226f2c5ab1bc937ae18a88109bd3030c48e4de786061ffa6f2c4470791358e2808d629bc70bec40b480b88ba15fc40584769b6736cc4164daf977a36b41af8daf06c93786575881a9b2f2ebc6cb4ddf810a157a405c80b0fa537765d7885e937f26fc40d4ddb884615825bdc52516f537663a586129baf0d7c1ae808104e21b826eac1d90e85374e1cc83b2833301140cc810298b302ac62c4dd18d16338c3058ac49b9f08cc2c54b138cd62c4a6e6cbaf0ff5372e2a9835e8317020c0c54dc986ba0d7c14286e09b8f0ddc1bc88690a5212126e2cc2d0cb9370e1d2849a9b8301ec3704dbf8fb236f61cc87cc9b770084012848a9b7310541b188251b7209cc1cc86fe9b730d8c412855f050a2bb2023c027008d2b461438ad09b6f17bc5734db598c232344f5872102de05f43584da186be06046d087d2970328a43fd88491702205a6d9c581126d36c6332865c99f705fc67d4daf850a2bba6d6c16f02fa1ab26d5c331181136a62948c36959b10545664da7860220626d2c37719ee21a26d1c021004a28ac3c44bfb8a5225ac67b89df0ab2199c334839d07d62fea6d0cbaf0fb9367e3ea8aeb0f8d367613c89e69b3320840c088331046207c3b684e319fa15742968d991b37138c4eb8a5b016202e40e486a49b331ab4577827306c5365e4558aeb10912c8e18c830510661f8c591881a94b70e0c52d89cc9a4b0e142334bdb82ea157224bcd250dfe1a220a4c14917b503e610880f9092d064e0d1819300e5365621183b69503169c5404d938a8e1a526c8c4a112bd363e083810d01c201140394ce5865233926c6c64b012b02543264d8b80f608226c4c31f14ad011e02380729b0f16d45e54d8590b61604494485390a622ba6c1c51107cd36061f883b09aff117440585129afb0f046bdc39107cd35e62888501091d34b6696857c9aef128c2bd4d758c320f9a6b9c447146135c625187169adf32741d2441f8a82107a6b6c61d0b4a192a5a6c85d0bd22d326b5c5ef0876192a6b4c3a50921359e44d850f0fa535861bd8d609acb0c7c1af4d638a222bca6b0c4d108e9357e2808c0c9abb141c6064d5b8e8a14e2467c8cf0a7135662b084b70a710f6e5d58918852f0f6c14b48ef87b623ba521c3db1485268e1ed89a285270f6c14943e787b60f9a4a0c3db128125c61ed897092c30f6c4b04a6b87b629aa14dc3db05350d0e1ed834280e70f6c03948d787b6235a69ccd39073d339613b835c981b303423948938b021d0a08ec4ff023921962c0893c90a716043a8483d8afe22e2412c55d07da157a289c8a10fba144c2818b749017145428085110fa10f6e41283db19ca214c6ac883d10ca23144054865904a219418a88929ab3219417f88929a87061c4f84d418312080269fc431171934e6357871499cb2094432830b112532de483849a961b012c48e48659a722192374c0070dd2075244bcce50b15223e1cc848490cb26bc1ed45d9871216222c9c37b0b2510862ec841b89e219f2208c2b1058d0f8e25b867887c331c436143db9a821044449841b1a861084447865104da0f841f183db196e225c5868d3f1a191e0619088e8883f127424844119a8221943c08411083e225c32f832d134a1a34345899514520d7c2da825107ee12dc59680811231107e6a1888f0836107c21086510d3609b46364d5783121ac26aac4e1147935360f482cc9a83214c6a1888f083610843288d41054a202c2f08d4c9a8335044494d53894212426a8c60b0e61353e19388e89a87223c6a183e115ca32142e28d4d8cee34e632f8d389a9709fc37e4d4984fe24626a3c5c51329350e4058d4307c60f6c2fd4d458e6209c413f86c29a8734fc6a08853107a0c8415885c5196e225c33582e506ba08bc2c54d418616209269fc2ff104934f615a80cf059534be1588d2e9a7727ec4104d398842107c34a88969a6f148453d4a25944a1a3269ac0990d4d34ce41782870fc534c632f896a9a5f0cdc163491587be245255ac0af156934b61fe84749a572ae42cc4d298ca610043264d278c321a6a692c68d04b61a22691c0650ea5348604c80f29a3f031423d4d1d8bbe139433e4d1b8cbe2eac4ca86790bbe135448c4d1980821ae438a46e18dc2063268bc985137932162f985eb16e9313e28086808c63104c3184c07806e32125c4cb4117112ff61bc8c0695730ddc5fe45fd815e2ae22fbc5f707be17f2568c52915a111b61458c4e86fb11b41be4735882e1cd25c4c417171134565bb881c993f2d7c64f4c7b803e31ea67cc37519f12b4e20b8ad29897) (ReplayFast.packedGroup 6 0x202a2aac3ef0aa935a647487c09a2f0cb45258df4995f197c1968a291b962f7a625c0c1127130a6347868d0cd2312a5a9c68f0d1a18245a98c2c96132c241b14b81889e114c06f4b1b81c2124a4c8c5e907e9224e2ca8d688e2f0c0440a4385862e384a0c5c42711261f9c0c58385067e0cf44c885210a521a1c42b88d110b62c6c38b884e9637048c6578854955b0e5c6144991870a0cdc41a833d067e21542718775109a21442ae855902fe019436086b10d5a1d4c3918715103a366c4c8839b13820bfc42f865f14e233cc2e6862d0c2126466d489df073a0e244c88434870b21540918775109a214455685210a52215c6dc885b09320e12556c4e30d1a26142ae85590cae199c33482c702fe05c423381e518d5062e44988550fce1dd44268851084e03a43e48aad067e0cf458d818b0a4214a434388571c3e213c468871710b52c6e2708de110bd2ab642a8775109a03a455685210a52215c6dc885b0932213c70f8e01103a1384401831510bd2ab642a8775109a214434689850cce0b1c1648bb503ca078455680db01ba1abc56a818a955b215450f885f130a0b240658d1710b6215c4a6884f103a380418a880293af14b43188701849a09445f782c68c63021403286310e020a3a449cd99065a224c6d088930fa61f0455687d50a52275a556c42711261f043e287d3065a03a423f8df50fb22ab429084990f9a380418a87c2955b2f7c3358a6785fe1f1a449c89314ce2e024ebc32d004236943468d17130a1a3c32b86670cd20b1c20c81e5176a2ab456a84df16351a16292858f07060e24342868b159e374430589d71bf306246e6c27f06c51a1633386851a5536e60f48d4d0196124c1cb859c944b19ac51289809b07196415982b50b161a2c2c785b519f101061048b8700812e0619682fd06262e041af85531a4b0cb450f8c05980a2f7a533c317112512661d084990196299a5c7c02119fa37fc36182c9148a196c69248938fc6209c1968893004236940748b8f104220a44118e1f0a5225ac6fc8dfc971f0cb407483a91c4638746fa88a69127360c4498dcd0fe1224e6c1889301d211fc6fa832d084e2e3c19680211c41360e3f1832d06320d7413c87fe971f20b44e1c3a11386299e1648a671309224e074847f1bea224c44e4b1b8dfe355c5b449d78b16163c1c48555971e179a213cb1b0aaa128425689d710d61fd442c87d7114a21e41968a4b165e109c2978d511166197c4ca868b14520d741fb85b5050e2f2a6a8c85910560cb45518dea99ef14046c14427865a292c435888911921a344c2868f01ba199c33482c71c120964557812f006a0e0421349d78aaa12842568b1b19ee214442687750fce1f2442b884f13ae0cdc41a881d05fe346e65d885e93af14a467d88c912d6261434789d701ba0b1c12c84e7185933de2aa84a1095a2c6c6cc87c10ec21f3c3e587d50f9a0cb42948c1115a2232c67b896b130a1a3c33386691b720b1a2aac55510b21fd41968b1b0fae226c4158aa310222d2c18a88b2965f0a140be83628aab2c6c68d87e710aa1f242718775109a21442aa833f067a37ec42784a710ae14a422789df1b5215742ac846907d605fc0928c2d172a2b345978d510d1137ee2aa833d067e21543e48caf8eea21344288dfb02fe32ba6fdc8550f92138c3ba884d10a215842178caf9b361ab22aac8550f92138c4268851070a129c42b8529089e277c2ae898508d2005c0bf81711c110e1642a87c909c62134427838513ae15541c18a5b08ce0edc32d81ff058d275e3468d17130a1a3c2ac8caf0cce19a416384251bf50e1642a884f070a138c42688510aba1584296842f0706275c23380b11c090e1605c83851261381632d86a7058d346e58d8d1b1b321f026abc1751aad346e58d8d1b065a368268dcb1b1a3528b6516868a9a37346c6ccc32d11d1008601080230599346e68d832d15462db268dc32d1a3611fc25883a91c3a209a68dc829094e209c6cc87c4963703a40918b1b0942346c444878d0fea2164452832d1c0a22cc50f8aa30a662044705c30110862a146e44e059a3637ce18b882a9a372c6c2508d1b10ae37cc42f8d31066e20d417e881c9be7346c6f0c3171039346e58d84a11bc2346c6ddc7f30ff614a45f04d1b8942346c294832d1b4a292c6dd88cb1a6225ac67b89850d1e224433386691be60b1a68dc32d0942221c3c4886911562a8c4078d1b0602210268dc65f17be14b45428c311a3537ce5688db983ca2abc0c48db89bc30c5c58d8b23860a3784250882885b30c5c16c4b1b82462c8c3fa8859065a2c6c4154d9786021f82591cb230fe2382c3f18b2382462c8c42a8e0f1039062e2ae818b0ab12c8e1968b231be6129c6cb88990a520c5c5f088a09b2f37cc253831705fa365a6f9cdf315460c4c4064df3862e0bf4189835f1c0a154c5c04b23903a37cc5918e25104d389e0c48aae9c4b129c711c3a90b2a2fec4144b23904e2c8c09180e90eda388640f88211062138470fc38314b6273423381c903a2114c6fbc6a90da202ea6f9cdf30752129c6fb8e1d1bf2227270ecdf917f537de6fb88a69be712c423f80e91be620b26ffccfd0df61b0c3568dff0daa000406f4e1b81061b8270cc8431c2f0ac4335865c949707a468b8a4b1a9938561968b1b95462c6a6f8c32d03d226f468b8d4d11a2)) (q (ReplayFast.packedGroup 6 0x8c41178117024a09fc0b58103150624640178381003523560eb81f3042921462f78d6886fb000444d837d089e20ac17f8e1886fb000442c882b06fa1c7e17f884286fb0cb43c6888901d219ac1588d2f13021a2c5808259062e1f5c1af82e71b5a04546a84001831600041be871f10a2217c31888571a620cdc41a82fd19761f22428c18b00021c7c1be82ff106a0cdc25884a115ba215a38fc37d10391bae12c8c2c8db30e6424582c50b391b5e0e082168d9b1abc38f442b894224721bec00103160df42158631195e21c43cc8891115614a44e181810fba0bf46024631894212c2215c37d195e20c21bec42b0002062c1be84b185aa2352215c32d122a00044af837d9b320004250837d0f8a0bfc6cf437d862e2c8c000c37d10aa000465788a086fb00046ee80e9175e20c4196835f03021f7417e88491a4a0ac42a98630843f175c2168a8a8003275c258818b000224bc40e82ff106a0cdc56e82ff106a0c544018b7705620cdc3358bcf05ce261c10f8225022a2c9c42b83370cd6138c3ba884d10a203a41be8cc501be1b4c36b87310d8e10ac5c6437d8d1617fc34687770eea213442881df06fa213c0258cb910b62b3c42e85ab0432085c4d182bd19410df62718ad30ac205fc092837c8d0b06c40f74001896200040c5831505fe0c5c16a832d06be331c0b581810196042c6cf804b145918c619680210c622f6c5e588e90d9918c6557837513bd00062588671031607ec074881f155e20a4553822d0c62138c3e2800105622e3a000c8291046207c3b6832d058e0b240658a2315aa1b643758b5301be2e04002800101320754235838310422c2429086851a352c26269868f04b22c225a9c4d300c614b45844a238cce288c5ef4631845a208c40f876d065a07ec5ed8b530cb20ad44c2868b17f614940c0863096a70cb45e58bdb058e1b340c08cb306c62d4c2b04aaf865a14a45578c34954f0cb43ff8df91046207c3b6818b01d228b468b84df1b060b1c1648aa70132114c06c846b06f6366c41685a9078d366e0f68dc4954f032c23f87ff1046207c3b6894d105a07ac553838d03a6163a6c1c81f0eda0cb432c89851ba2148468dc4991059345e23f832d0ffe37e4474881f0eda03a45ed86cd18b30ad45fd46cd858e1b341644bfb8cb60acc2348467071a37da5edc52d17b518c61b1856104a218c25a9c24d0c612abe1968427004214a44e18bfb119636a43478189073209645a98aae96131a3c2138ad516121c0c6ab860506c6377c1474b0989be1a3c2138ad50dfe355c5844bcb83120d8c5bdc0850ac112c625889d790aa209c1968317131f23a43e944b18316263c497881d16ee138c258831513ae200a258c4b110ae012c294844f131611a42ae80cb18b1275e253884f16ee0bfc2718835066e0ac41c18a5b130e08d42c4498f9796263c25883a917f60c54414498f97960c54196842700422f2c116818b03f6207c4c787c50302138c484836316f6275c2b0498f894e208440f847f179603a4564898f171f0c0440d498f87060cb421380210cd634bc5938bdf0d1606c412c898d171e2b4c56a83b7131e1ac25e5cbcb09620ea41968bfb10520c5c47487d497f70cb42948bfb1b521a3c4c28597058d2f2e2538a2d88fe0cb40748bcb122a28b4663c32d13020bfc1af81810f8d2f2e23f832d01d22f2c18b84270042207c3ff882107062b240e581d3154e114c04c846a979703a418b832d059a0b2432c868b04b2261429685250566109c010881f0ffe20845e58b8f070616244c684df0472316a5e5cd83104128b617f835f03021f1c5168553162528b6196842700422a6c37d8a2d0d9a0b1c32d82b3056a119c2348017154d28b60c48cfd06c609fc40346cd884e1b34234865717021a2c36b82590d8d1b36213809901be1b4c36b86cd0d8e02ec12c801714592a9e35786a90d461b5c06f806300be1bec663866715a9109e20c84170d1d062e213818b10b2346c4158d1711661fd41968aa301d22224435878d0fea2b4432f832d182e1a2c5538c610cee0d745148bab07ee2f2a553c32d143e148440880e9111221ac3c68ad1115e1f5c55388a50a66382a553c0c3154d35a62f483e69aa31b5406f4d1b831621643fa8d17113622cc4158b4b1c29345e0c58d510fe92d761968aa295a30cb45258df0901714042888b5c8317202c568818b1a361f220c5c80b0fce062c2138d6910ae20740618d170a521dd44268851149623244b589850d1e11dc06e86670cd20b1c26881e5127215626b4c80b084e2074625cc4b1a2f0cdc17f883498970bfc512883495a3202c0c5842712be312c42f4aa78932247248ac8e90f89202e48a880b1b7603a468b8aa7065a14a45ef86590cbe369416389b91122232c0f289c315a2389a553ccaf1155270e294832d17be196432b86670cd20b1c46584850d1e157c12c859712732a9c30886ff0eaa10ac35849158316109c40589150ff624e43f149159016062c21380e9065a345c4e18123030232ec3cc8891106222e4061847708f224542018b75096a132424884950742032c43f82cd05920d8c0fe8d82938735a44e18caf0fb9270e0748d1701860cb448e89c31172252c18988129ad31f1462588309273030c49c480b8316109c405832d12be35a2405c18b084e03a41968d1711d2257c3e287d90186) (ReplayFast.packedGroup 6 0x16722ecc2b11a5e261c34582590b7636ec30886f30ea913b62ef858880c72fbc6e684ed00c6207c411876d103619ac20e8551163a1a345df8afb0dd617640b98caf0d6231c43a28b63089e2ab22ecc06309da37345f7841d103619ac3458603177e1a3458e8acf105a0d8c31789fb104214846b885d897df37342768ba5864e206a276c4ed182e0cb45784b03906e19ac5944af191862db2375c06315e22d040318bbf084e10742a884ed0ce21baa371cbef13f113b631584ec8c13011c1e14063865a10742a88c171b9a109c6f1806100c609dc58e8c330c12063441b868b0c6a1b8c5818ba49bc710741968551182e109c010835d06be0a2c6f086e089eb13d454d4ba58cd22e926f0c143165a19641644c179b9a18ac19684ed06ba0d7c6728281182e336c40d4c17982e0cb401084271b5a1bbc5888dbb856219ac6dd8d2e9b9b0cb41ae862b09da0a0458445d9903e1db441485d914b937164098581126537061af835d01023732685c44f1a1536960598da499db172c67643c78b520f1a4cec021133927a632f89e89b4b0e1c6d24939883224e2209c4131c351556209855499db19b467640ed83f603b2696c5051a590f1e25383c6959b00945664da980923792642c0bf126d30a62f88c8497630dd42c74b43808a0842584c2ff1bcd294600f80230eca0a1c104476385161bfe0be836489db1bfc24188bd0f3221c4448832d09da1d8c05b8a50955b114429a4a5186be339465780eb1477291416444ed977e10742a88179016a28ec61980d701a61b1c3a08b430d1a30a427689fe8ec72efc20e85510dd71bac0b98bb08dd71bac3b14a3b82f202d407744838dfe22f419687bd083a2ac43028c3b0d161a3c32c85210592120c45584a515591bfe6d4886f111a1e5437f81fb14a2236e32f868b083a154446d835d04a228ea46dca2909b213ac32f8a1f0d160d741af853304a22c2446d4a519b522d2c3ed8a51129620526d4c32d169d2efe0c1828b06c52d3e32f8b4f0d152dbe17e82fb0f852d3e6e28676968b2dbc3d349e98cce19a438b47638d161a3430487348e2f195c5a746ff9bc627a432f87630ff221bc5df8b4b0fb62d145148bbd132a13ac26c87170dfe1a2a38bc86f111a1e541938c51108e174438b4bbf8ff222343ca865f083a154447f832d174336a43464763982e197c3b1867697332e2440d4b0b803e3702528c301064e211a4f4cde1177e10742a887fb0f3221c444888bd050e18145da8a51160618ec31a81e703c60fbc58586690e361cc45cc86a5195e2e844f44b0b87de2b3c585833113d2161c5cc8451096e119a5dfc65f194e1fe43ca888d10de338c5df4df189d6177c33a4bbf8cbe19dc5148b451756177c26c8bbe9bc337846f1c7fb182e22f26f0cca70ff21e54446886f15a137762e08584955b30ec55682c8995f05cc6574ddb84f2073c4db4dd1860a1f126e6c1470dc124fe0b9893e9b970c043ed4dc58c5e0d726ddc2e5036e07ba6dcc3750b112e265c487fe9a1300f410449e9850e342410581e7006e00f44f44da9977a0d7c0a38dc89b4b01440e98033003532fe2d589a3197e01ca6d0c50b0d01367e0708494983f0a0460f4d9b978e0afa6cbc2ff1071360e431877d10ee1f34403844f0d16338c346860b1aa229746b4c4ed0712119a6a8c17d1b9935261bb85989a8b113c4474d2589b219e268dc7e505fa1f0268bc0bf057d046e26284530235337e663884919b70c544004cc785fe378a5b7c7a905f61e920edc1db1507077466d41db83b61f8220ec41d0d060d5c4158a8316de22ca580c27116112a0e20e882b065a2c0417e884305622a0c408835d0cbe261c1198676998b2b841af4caf83061b0a541c31506262c04459441d8d060d5c54141db83b6107261ac4350b230fbc2c84add816e2b725c4c3010f892a0e0008b89065a2a0a602c3010fb92a0e4768a82971b376c3284b8997122e345b7cb6f062e0bfc3eb8afb108529260bc8c028dd7196432b8a49058e2d44375868e969f2d3c4ff4bfb9b2e1f025c7c279150d2e364158b89945a2dba5a9c32d16a52dbe19680010f6e1e9c5a9c31719be0d7a37fc5b50dfd2c9e12b859a964717fc32746b988de158407a807f16de0ebc21a80430d721caa584cc8d1a912c065a587d695bb00c407a4ad38e1a0e3a557c45108a60462553c38908dd2a0e5d787bc9493195c3338b88945b0cb447649c38cd21494346495f9816351462d4001800222d4430895f11822254439879d106628b427484e509aa1f7c5d58c5b0626270c40c4a2d8002257c46088330cf219f43328a238bc2275e42582fb1031270e13889a7981632346a48c5a92bf00044198861116a0c5c17f87df122b1e044254381862e20ca1bec18b145500ee01d86a6846309fc1b2418b8e220e72000c18b0002216411888b306fa20ac31888a50cbe0cb450f868b0a6614bc1968a29134a0d7c4ca808104a20fdc2da812e86fb00041188859113622cc32f832d0f1a22240748b4b0d1626941af808104a22cb437042318002062c415885906fa0b54061832d046237bc4d3810c84630c5c17f82d501860c5440887d710860cb425084ad114a0e8c43c8231115e0e0446288b0870319ac2d38a491a5d08c6158866b065a1e3443588891a5e26044c382e705d6338c345835d06be07ac06580db0b76)))) (q (q (q (ReplayFast.packedGroup 6 0x4bc29b8b57160229ec23043db863e2dbc27780b500c6250c4f282fb07b5258e12783648ef30f345d5841d12311cd6230887289eb177c33e446192de21a2213c3cd0cf219f45178a9b0cc20fcc355441d89d60e2451743db903220444b7880e87a713ac62f43cd8cc634920dac7df0fae1f6c3ec8c9d0fa903b6339865c80c7018c076418d903e2462076c1b506be05cc0bc835d0102109c0c683d3083a15443cc884910e219ac345868d04a22d3c49f8caf015e02dc35286db056e2acc1734063836a0d7c0b9816b06ba0204213818d07a6018c22e80e90cbe28a44ca868b09a2136427582510b6a03b44a5828f91b20a3c3bc8ccc836b06342138327109228a427584d9169620dc3b8832f06620f4c0da83cd03060f6a0dac427064e06344248a2909d6136432f88370ee20f4c05780b708ca11845d587210cba1abc0da858e884f06342138831084e0cb41af817302f20d740c683d3145213642758b890eda207c5804427831a0cb41af8179084e21c43cc817306ba02041e9841d0aa2301440b827115a1109e196835f02e605e41ae80810cbe28a44ca868b09b213ac12885b507c30bf45e243d39656197c44843cd945213ac1b280f500fa2d041978331083a15444f48d25175629f20c6c41d0aa219c457a83cd07a6206c193866b167a109c1ae835f0d161db440f818d0102094439a8b5507c10f4e1e68af512c50f36196802114920cb41ae841d06be02040b9855116da09c42138671195e1cbc5a780eb143a0f341e984f496ab0adc1118986969f109c5a0873495eb2924571c2ff1ba12b46657873501d6287663882b305911cd64f487350d19258e57d881a8fdb2d842c78c750b110496093812508d114d62c183e6873f001c1cf87d30a6a1b9618b88268a6b001c450865f0a6a0e7c1968e190aa21fb45a786e48fdb001c70745358a6a001c1cf87d30f0a220c1968e190aa22e843358305107d14d60038e19073e1e14441832d0aa2228432f8ba0873f001c196839f0a6a1fb44068315104d1fb6413853505fe36bc41f45359142383c5a785348f630b542d58e14873f001c433878511060cb44138aa3101a0e7c2ecc315114112661f58588873f2cbc32f867717560d7c5de8c610bbe05bc48c418d9c261f12003c39f065a001c70c85510932018c010842706ba0d7c040818d1bc2196450e86e089330e7c1968e190aa20084213835f1bc2375a1cfc32d000e018c29a8ad1073e0cb400387b11c321fb457184990bb216ac4b14aa9905a0e84414496388862d522ecc5d91b2e20822ecc0630cd6176224cc12306ba0d7c6a8826d04e205ac0b78499088616ac4b14499884e00842ca822d1042218c1d284990d1a360c29084a509262aa46cb47ed8fda1d943f48ae30fd612bc2218af496ab0d741af826d02d6258e4b184fd14612bd61ae835f1aa209c40b5816f0af612645aa4ad1873e018c5688815062a20ba568c32d000e018c3fc839f0f622b4470c4ae39c3a0d72568c063105e0d741af82d51c3a05ac6f284af0096042c065898109070bfc423439f865a001c3d88e1909060e7c2a88ad106be1f743cc8891106237846eb8ae295a31544568418d81021a2c596825103192b4632f8021084e287c3458e1b06b90e7e0318b4b0ff60e7c29ac42700420d741af817d02de1c0446c439f96960d741cf8830893330b41eac3890bc616221cfc2d504da38740fec87f0b56012c0de874e800f38642a884991c321ec41cf8671084e018c2a88aa3165e008456880070d161a3c32c86670cd20b241638bb502a2079436380650e821d1c29a8e09079a179c6dc400787aa0084597842700c6196433382c9058e2ed40f281e10c221d543a986b102de03641b1800703fa2ec21eac5510d1a0084597842700c62ef41af816f0d8e019436187410ea618441ea83d70a6a2ed457a439f873e372241ec83d16e937262a8849896c313645b04ad195a20ddc4e044998042109c5de835f1bc237221cfcb4b0f32109c4388ad111722cbc24180630aa22ef41af839f02d605bc43f80650d8612bc221875309321484346868f0cce184224cc79910e2109c24c8575115613444f280b915eb2914704439f86ba109c5a588710f322b441cf47b195ea1e9c3d882ff062a1ea43d28daf8562261c1ae88db845e373a3d8c7bd0eba1eb43d8806311b52bd66d787a705fe0c5457a87a89b5f1ec43ae8e190aa21ef432f88ff17410e7e1398383165e018c1af8daf02de1c4c710839f07620ecc60b820307de276a710c383139e04b44ef4e1f8b56194a70ec9fb04722b2270dc2511b811b96345835d06be09440408b2d031b0a3c372818c9c331a0c1ab8001083a1eca70ac04b12a9383e4a588a09c170b1c16481ed03d627f2702c55f104a10d2611c529184537fe6bd84729bfb0a043fc4dfb8f820c4c3f04df796de2e22513ca2701dd37d601e8b8e9bcf00e41da4de590ea018c43e4de3830e20aa6e6c2b113f1241e24d8907099d361e4ca8a2907ee12dc6c34d7189aa30ca63bc995145232341fb871c986717942e88720982f1b0439184368d8b14d4362873c97df035c63b89f8977f177c6284b1d896e11542424aad870e0eca523c0d70dc6291c16648658b56268c0de403b850a1bfa01ac03500751bce43288b68dd70c9c18087a88c070c5c3d0402587ee1b7a011c0250046) (ReplayFast.packedGroup 6 0x472002c0630c52210441b87711076035c1b2827f04e20d7c07780f306560f8400686ad0d86048c47d8a450d9e1bbc16580bd000a115c62a81ee8c530bf4118835f07c30ca41958c8d0aa21a0c2f083e087c71f545e280d70cc611541f1848687c319dc33e86590cae198c4dc811d09e21e2406b848901de03cc2438377082a00341f0411d8faa1f3c06b86c7023a121a2cfc1b306ae107e24e8541092a340420f859f12de1a54471816304d201ca2cfc54112de1a541a685c30b3e18a20d9c541083e2f044778a6d1add03ae031882700c6228440688670f0a220c1ab892101d6333c0afc9bb13e205cc4618329195e1bd40d940eb80c6226c074889f11ae20fc158832113f222642a08c9d178227841af87d302d623ac0af83f5074a13fc07548d780c6227c44d88a1101a235c6468b4702f20bf43e94b4780c6226406b889f0f0a220c341836506be03bc079827f04e20c7c195800d0d622ec43aa861312a227b444e4921830e0d9413f86fd11d9235e031854112de248418f834d069e24b403388d713c21f4a4a1c9430fa92b962e98ce8933f151c50449439b7e122a44acc4108f11c5e1f6871c87f3350c41741b3991a176c33e867712860fe41208243036608aa36dc2711761126e24d878a836f2b944cf85e9102904be2a38494816f34a41f3406380c602dc4198063016e04bc46086db02f20c5c3ef412f816e018c38b87df10e622543ce812f036e1b6c425817306ba2eec6d34af1873a28aa557c2ff06a128d66098828938f111c4e340b78e2e02da483c9fb10fd208e4b785410d2a09a464e8823036a0d440af81631b85208e5a78541178225bc1f384fd05de133a38bc1790db50466336866f0e2d03ae2a38906816f02dc08c87c5060a206c40f876d104603aa501c401089902de05b8a03025e3312501c317023125de1f385e911611ba62e083e6836b05641a840b782320c5c09780b715e21f6a05bc06302320c5c3e787610f961544097862b12ee1f540da89210bfe234450185990b3602bc05b839703da07ac51a8c71094632bc3e6835b159238743744a038b6e1f342cc84a317fd25de18b812f13f2256e17f82b10f8d16de1c189fb12b611ba08cc5b7023220c2480c59b0b7606ea37bc0490789057e22185411aed04662db8118823b1d0429b411982be0464097835f02e604720afca0310550476097835d025e0084411881f18be20ba08cc551025e018c08e8119105104763e2847f0a821b6c0b588eb02be150408e8d7512411b6e097835e8b6f16dc3cc889110e21f7417e80eb109116de09785b70f961d843e7835f036e05cc3e38c051bed16de501812f00c616dc08cc35f06ba0f340b98183023116de17e815f836e057a08cc47f1b46035c5f78a7b059a105429b824d12ed03ae158812f05920b1c5d3835f06ba033c075824d030632bc35886db17720b9c08c8aaf097a11a20dbc2b10cca04bc5d382c9058e0b9c172835d079a19dc067824d036e16dc11986f682bf04bc1ab8849108220dc3b8883b1406210c1af835d02d605cc62f8847124224044b7826902be238c3b949018a821a543e3861911d624042678d0c940704bc47648eb8a1a2d1a46bc8d711d613fc5018d7498bf0f4c1e6846c980b0d745ddc055079a2c02241c4430ae504be03184830642212c09788c105fe20ca5d8c07d04f223ea5d0c5ef0fa12e7e2f783e6972319b432e4b89816a138c4f24b678642210a5b0c0ab01dd08060c1820092230e6443f448392220c842414b4f8bde3682595c45108d12bd60e381e31a252a9e3ee850d1165120e2418aa71052206c18f812f106225bc4158d4316112a9e241831f154e21044b78843025e21246a18cda954f120c17f8aa7025e22cc6a18cc695a30e6c4e04aa7825e2eec17f88aa90d3138c0994483825e21a445e8483105d21a6097888710d2212440d883b0ee22a9c05a83170f8d21a618f812f110e2b4457a8869154e02d45958dd110612cae09782ff16430bf43ee4af58f1a061c5bc4aa7863e04bc5688aa7108621240c386990d2e14842a386191a1a17bc4ac855c954f2d040978aa715ea20c441587e3030e0d9413c8b0895eb04bc57a82ff030e04bc3fd836504f2331a553c32b065207ec5908aa710552c860fd832b065204bc57a8aa79642137c5534b21830e018c1b280f5160a01f436386c1123223643a087230b9e14e42af89fb08692bd617f88b295a325bc443c8ab10520bfc420412f80c6221c0978832956705145c84887825e221c18f86990a4231f441549438cc619844a14887825e0c7c4b786990a422e7a0c6c9b9104606323c4c8870f1128764a487e09407235c28688ea825f04bc0318a03064228740978771107620dc42183290656061c270856117460f3433c8a2f010a19846354a1d86422eec097831f1082243c53d4943923211b4590412f863e04bc50e888905fa1f3c05a8942943b018c44a896f110e0bf43e789e9816a32f2434cb6711110486266812087c31b1c3618741148a14dc331865c825f04bc0bc8b6f025e060c0b9817906520f34646805507c11e2643487891231015627583da8027090411f801300a9258e12d86348e6b178463243db8bca19f2097c96306ca04bc1ed44618e6a21aa097c31f06562de41e68c8d025e28bc54d867d07e62c02097c27f0d621d1403184e109d6)) (q (ReplayFast.packedGroup 6 0x242c58580c30fb21ee44fc88a7093a031a485cbc910b6028445c832105622434453890b13f21ee25e6cbc910b6211419088e91792216c42280a115b222e248dc66b123517f608a85fc9567034c0778ab3028e23225e4c2f3108a0c2c45c830714de204a365c24d0d952af60f08abc82e305c42ae4bc7871a1a920eec1dd0bc2204a5e2c5e10b112efe4b283c280af015c3fb4b3d80c60e7a2c9c5c50b251e4e3c982be907720ec4744b3b8302274a093c31510590286445886d004b199419082b105920b9c175835f0cee19e405084bd024e0092585c0c5017e227403187b8818f243406187b91aba031c57d830b10b524ae196862e8e331c6433c47178bb6172433b867d0c7a198c2ab87168d7f19e46b8867684af0d74102820b028a095c585405780ae2f74409405780ae06040be816f115e1afc44e8b3b050e24aa59dc05702fa05bc35f889d030222bc6308bab111621b43c8835d167613c449589190ba6258a59dcbab111621b43c8867d0bbe0ca448c46bf911621b43c8877904e60ca41ae405798c22eac116888b10da1e4459d889d09de19f42ef87210d7e00ec1b2835f176a093c02b8919029604d259dc9d318c22eac445886d0f2224ac45784e90cfa177c01d836506be093c6058918925722dc4168bbf0076318449582fb108924ae5d5888b10da1e443328b3b0cee177c48c8b3d064a24ac3dc4bbf86261f62495c1fb0956199441680c310da19dc31785c511760d7c1ae867902d609b42688d2d12562fcc1f385b10c321932536c313103906160c280370ac202141054957903a2f2442f81fb14d9244e02585a9042d101e2038394877b0ef423c414f88ae11545f58cf909d9037e16582c7029e037a475cae70b0624da37fcce5084214d419588ea8a6b17246308421123211b437f40f781ee2fe2063c4a90a0e11dc063850711be12a423983910dd10c6647387e6860711cc1c88534818f12a41f283dd1226237c2fc831506060c64419853d17e628240638195023d244e25488df169e17a41f38c270952141c22185730a7a20cc2548507088615cc29e88df0be220643cf857d122605ac0ad80c306160bfc15d82bd10c2255c425894f00d609e465f87fc922704f4489468583fe1a12144c2890411289619b8a24972f19ac5cb4bb98a4232225afc39916bd2ede06b844f091229ec16589f903c207a40f28153159a0e7401b8c730e21091612282f0976307a46a688d10596096c63d4b5f81ae2fbc2cc8d8909152d1e17e87c894db2f743f3458585f6161250ec28904ea2462506c6610b9a19d24b7c70d0e4d24fe22386529223031c23b462f8cbe287c345835d132a18bc6c3414d86760b9c0a6868c91eb0a2c13b86e091df0bf43d048eb98c20d741af816f08d9095619c82e504aa1a2a467c3dd07ca17e2448c3dd07ca17ea446c487090a037456648838d121a3c1278c2c9077061c2748a291746093c5bc8c610cfa19e4624856116be0fbc32b866102a6021448c86c706ee1d044674809815a03d23e7c65f007631845df86768f1312b423b46fd83f60012314cd050211167e0148dec882f031420b82be8b0b200c20fc1cf0fcd105e68f837b178d0fe61908aa287c709e46fe4379839e2b02125c7e50ff6199450e42338cf219f43328bcc8463199417282eb06ba19dc125823311b1064e06184ab021900060d2819300010806620847a83670fc42c4411d99460e92006c4191a46184a002c005001a205c4598187106227c445e835f063e0c840d988490d2e1a6408e85c30c3a16120e1c32b176d04860c18230801b001400681c302420fe441541c38242070c476882a83870c7c34b85ff0c3a378c5bc8365038609fc4158b5f1a921bf2006c005001a04841f1832104020de40c3884287c723b446188b086f3080417e8ae0840327c45bc836510de22346a588b0801b0014006812190222024402876911da2e8c18f86fd121e377a006c00d030e2b841f182fd108500365bc835f063e0c84090800c838722bc436888b1241048634b86190d32187417e8585023b070c09082f0801b210c41b883b124100160028831000a205c0758357023a22ac06b8799112200340b581790fba14240d9835d17de27e416688c904e20acc290893f0aee1bbc254891103dd06ce19082fd1091003645580d70f3221c444889f106ca03cc077835f117a09fc138800d063e0cac35686c317622914165895111720e640f5848908ae1a9208ec1b3083d0016075859f000a1ffc2a88683040205cc0c1882901ae04741f0876d02bd08062a886831052035c1b2827f04e20d7c5bc832b023a057e3c48415082e122a08ec37706f21222002c0eb0b3e15443418005023a205440780d7040223ac67288090ed20d7c19586c70e8218a44d7411d8aa21a0c3e7818302e605e42a8868307c6057c1f082fd02391f3e1f0836506be0a0413f832b0f2a21bc44687cf1151057e42388370ee220ec140815e800b18ac00287691012203c06b888311d705e43e182fd1002235e1588a0c910703cc1b2835f00fa0ca419588d8800b29bc00243e38cca0ac419088f4800b00140bc81730306154434183e307c20bf442088370ee220ec3e7c0d70f131b1c35887410c5219e433b8c3308aa12dc24346298cae198c29b848687c704741f0c32904e20d7208ec761191a0f8c1e785e51a06) (ReplayFast.packedGroup 6 0x216e0fb81030d2e1a543268d8d02ce1dec1308350908b09b44db482381ae26023cfc0d101e11e6e06181dc8bef0aa45194009845a17da000c00900011e5e00488648c3f002430f478b8012363a14bc009052d169600485a48f0700244d1429380120a4a3bfc00912811dee00489708eef00244b04773801229aa14dc00905351dbe00489ac868700241a14073801201ca3b5c1cf13b51d9e5da801d156a2382296c52d165a157237bc5ab088e1bda348c5210d21002e004800a8ebf18841a4869a800f244c00345958b2a250a3a1ca47000d189e2ca8ddc8c472354003461f9342001a30eca81000d185e52980068b6335b400343c7878e001a2d7c979000d16b665c800683eb07d400345a992a2001a2d3cc93000d169652180068b47295400345a1929a001a2cfc5a1000d07ce0f9800687430e8400345818c3e001a2bfc627000d126e3118006884f185c00344178b02001a1d3c5a7000d0e962d4800683f316542d841f78b4a001a0afc59503ed04fe2ca81f88243168c00341038c3a001a037c57f000d01b62ca83a680cf16542d7402d8b2a16b2015c595074900a6202840908e5009e2f48680801300243b7401d89b22caa004c06700de01b4015892d027e00243af84ab0186009c01481050b3e1d9c081816b082d0026081802d0f16019c037806d027e15443bd801d0012035c46b877305fe1e6c17e82fb03861cdc3b5817907c204841af832d02bd040e3bb888b02061dda1a2c0f115662ec20c9c12d01e5040e09f85510012009c033806f00da00ac49681030e9200b43c580d703261dec3c1800905e60c1c18489270ed61cdc4c08665174e323463086790a6e13c448b4193805a1e2c0048027027e019c037806d005624b4081874901ae121c32b83070cee17843b54103834e0b4c0c9402d80ce01bc036802b125a04fc24e8d00805704fc016802908ba00ac3c5810300c61d7c25284930a82208c3cf41038eee002408142d98ba627ea015c00900561ddc081c2f306160c24493879b128e1cda015c13f004e002401480630ebe00ac39b8d11033a0bf41898103124e1dac16a832115461d9a015c13f00c61d7c015879b05b21dfc2778056805700ac013800900520c5417f876b124e0c845b8835f154609b40b5876705aa084415e810285b3018c3af802d004e1dec3c1801d001212bc16c87370dfe13bc3cb8a2f0886300216cc75f004e00240148d11068904fe3b780090ea2216c004813f0e861d4416c84e3125222744848521084e11a40c0876f015601b40918067035a009c014810305aa105c3b34427805a00a4227849a85b3002444e8737115e00243a8813f0e860b643cd84e10ef61e0c00e8929084e0ca4195884514f20f3433e866107e6316c48c835916f5211600488b90ea1109e004875105b21e6c09f874309c222740748845059222ec2138017116d22ee004875105b21e6c45cc13f0e86138451748b794fe1e6a213c79b09c229fc3cd80e90f06026405d84270da121163bd801d18b10b660048737113a321445b800912521cdc037806d00ce0b640b5835f064221143b942d9913a009c014810305b20b543b748b780121cdc44e88af8336009c00480290ede3214169810290db081403e8206827f1dbc43680090ea224a444e877b0f0604fc16a8767082e060439b82fd062e249c012879a882f01bc036806700120d7c4f5832112660bec3b9413f818601b403380270052040c0d6813f082d22763b7889d00121d243a8806f00da019c436892906be0c843b982fd05fe1cdc41d879a914f00f44da46cb807a2b044da86cb040d227600487490ede00243a8818710b61dda445c30b0f3521ee2c580190b1121b6004875110b70024179830b0612249c3cd8a130e6d211617f876e905b29ec06b89dc8b3f030c16a859e9047002459e874284af095c1b2481391860d9431a863d028a096c20947f78656104a3ecc02f04211ee603d83b48f27127c24a47918ba6339a241cc690b92265433e84e50e622e720b8c4e302e10b760a28de0800f001c41641dd894211da02bc44f11a5001e003805705fe22e2063c31f11d1028619688c280af001c0638bc910b6028402b412787c236d2050cbc910b6028444e806309de1ee416a8a7f0cfa02ac0ee82be814307ec5e4885b014222bc3388007024e1ee40bc835f065a22ec17d8004824f12ac25840a19792216c445886d0f22049c241881301421ee416e81fb12410286093848310262f2442d800705aa1fdc13c80a0824f2f2442d888b10da1e440938483102609e43fb89210f721f6444e80c30f251f666058bba89070bec0034127800e028605080c785fa1f62050cbc913ce216a003cbc910b6211419080a11172001c45788e915b1001e4228007024e22da003c0c70b8a2f2442d8845014222e4003806311be2272003cbc910b6211405088b9018e171446f889d1792216c1cf88bb10460e9c18a88130f722f2442d845d000e22ec3408823169e242c22788a6818f2f2442d8845014222e45e688af018e227403187b9000e22ec09388b710462d3c1d388a7089e0c54409890b0d0217a41f3853d090627ec43d4483895e120a485c4d109fa19fc1f3861908ce0dec1c1887b095e110c4d58651078616ac136802f150e1fda093cbc910b6028445c88c5024e204a063cbc910b6028445c83210562))) (q (q (ReplayFast.packedGroup 6 0x227235fc4150d7d1bfe20a86fe890710542414025882a009238bc4150e2d095e20a8256829f10540a748f5882a23d258bc415162d287620a8a1c910710544414aed882a2bb2118c415046114d620a85348f9f10543e746db882a1b6a3f6c4150fd92e5620a8c3291c31054470428f882a0a3a3bcc4150ef12d9e20a8c76969f105460b4b49882a382a59ac41518a100d620a8034965b10546574b0b882a3702580c4151601236620a88d892bf10544af49a7882a269a577c4151bad2b8620a8c2c95b310546ab4ad5882a36b2370c4150dc12b0620a8d0a957f105467c4abd882a2b52236c41508d92ace20a8c2e8d4f105435346bb882a1aea548c41518b5052620a8148950f10545f546df882a1b7a540c415182929f620a8bd2831f10540c74a79882a2cd2535c41515dd295620a8b949233105448c471d882a1c72529c41514f90f6620a83d88d43105435046ab882a1aaa398c4150e611c8620a87208d63105435846c7882a1b1a361c4150d85019620a80648d8310543604a47882a2a4238dc4150e351ab620a86ac9487105455f4757882a1d5a3adc4150eb527f620a89fc933b10544ce48fb882a23ea089c4150225266e697898117ae07844cd4a19887a15f24eec2c313ed0d1620a80d706891d9e20a84e113fe28346f8876682331054158844f13ca1974416811893b31e940318802936b15042528490935b055426749a9832e01ca4d1c4450352001207dc0fb01ee0afa4d0c5450d35267e1d084a3078125e61d0806f147235ea4bbc443095214ec1d0806f1af925c622180c305a6069c083857d02ca13ec14d8a3092df0b54621496389f60f9a4b0c43d0a0a15ca4a8c4490eed25361d08c98812715dc0498572928715045e04941804e17da496c50b1169249e283857308863032490c4430ca9105620a861e922f12ac45b48bb850e2b0245bc50708ed22d627e83e69137150434a486b8ae615f40ad81a910b301cc14d85810ca5214e25781a70af9210e2e9886a90570cdc6dd41198cca0462408c24f12c509563358254829b19ac0a647f583962af22fbc4a9116d10662d584188af7068c2fb400180d600022a8c5071acd06b62a881ac8a37154428d45178aa2145a259c5510965112e2a8844a8a9b15442a6454b8aa2152a28cc5510a3100162bd80048aeb15d400245798af200122bbc577000915ce2b980048afb15f400241a5834a00120d4c1a9000906460c88004832b06540024197832e001229dc53b000913fe27f800489fb13f400244fb89f600120d3c1a7000915ae2b58004893b127400244a5894a0012251c4a3000912be25780048ad315a400245718ae200122b7c56f000910fe21f800488931124002456d8ada0012222c4450009110e22180048acf159c00245658aca00122a1c543000915162a280048a7f14fc002453d8a7a00122a0c541000910f621e80048a0b1414002450d8a1a0012285c50b000910e621c80048a131424002419d833a00120cfc19f0009143e28780048ac7158c00244ab89560012283c507000906860d08004895312a400247d7884e26a238fc2870c751066155871e882b105420c85988f6f15842ae808518ad1e3621284e50ac110462c1800a84d728a426a84e51b562c02002c00510a5049e62e858e800b20ac09387f503d2001417d841104d50a7e00e846f141a0e0c3b3873103c61c444ec4291853e0a44039412790560014093826b860e216210ec2b1058e0b940ef821d04d5075e2778a40824f049c00282fb1055049e09387b703ae0b54415441190862d9c20841d7800a075c189882a87f316ac66041d790860fe43eb89471136049c3db81d7188620aa0ebc1d70009049e093882b06260012093c82b024e0bec002412791761f5a002c3f9102200144a588b4800b049c3db878d10b20fe433888110bc2162c0e780049227077c64d490d89de32d2485cb49041200dc356478d8f1a20aa0f9c1d903e60e9c64d48d383b20b4415f411d823a1242458c3eb071e25bc219486b8b12162c33e84210eb600642778ad2824f0fe440885e11056049c061889b017e1f5c277886a824f20441fc85e1024d22261588db0824f20ac09382d5112d21ae33e83f8824f20ac45887d7024e21643c6c3f9102217841fc86770cca0bcc42141278fea20441fc888910d61e3409388b389e20f6a458c82b0fea22c442c82fd102209e45b8884291630c2441548a5895a12c243cc04504351d4612d86128807100c1ff83ca8e3f0b5c50c43f9916620ac1fc830b10b10fe641588b307f237aa36bc1030d290fe6459882b0e3e1b5c1fc87f48daf20ac66a88a5105622cc16a82bf0186226c46988590ea202ac18a881105fe210c46288b110f216ac02586d690f322cc2db887891772d9c4f048a5905622cc6f588a511a621643db88bb1be622ca45dcae113e109de13b832906c5229641588bb11a6216445982ff1149237e06b832d17de1b8c16683970bfe077c2cb88d5874e04822d0c49f0b4122ee3a8882b11660c5c459882b0f6e1c7c3eb88d310b2018c44d82df15f622ec45a48a5914a210a45dc8b31162160c67b86810bde22ec4bb48a58f6e235c45248d390560c2c45948bb8a8e267c4c986989173127c23948b799ee37fa457c3a7055617a4213864c913b03d4078817713f9075e0eb875091170c94432c16f06bd) (ReplayFast.packedGroup 6 0x162c33281c50b52169c41f834d0f0621e4039494f8dae169c2a5485b848a1764179883f0cca216a489cbdd0fe1216e4a4880c87eb0a6c1b489a0848b091445083f511460e7c4a743f587ea228407d870f0b520c7c1858317131e21521fac245114203ec387830b10aa0e7c45186d70a7a2644340850b173909161fa885b0e1e03ec45087f1048a228c1858c7b10a909161d385a90dae169c29e82450f06316a42dc8a101f61c3c6248855062e0bfc3e9883f1a9e228c2d4831f13c10fd645083f5129d1466576856087eb228407d870f0bb220341ab82791746300445186d70a7a264442d8df510e903ee2ec880d0a321ecc4898a3910aa09e45d185d9101a244c51c885504f2073c07d88750e1e110c4ce88a307ea01b447385c50bc21e1445086810ac613f42858c2e87eb110c25185410ae62f042688969114213f428583f497c7065c2a180049353110c2a089a30ebe26a40024a399226176440688e70bc23122489ca3910aa2f8c38780fb10ea1fc42d58c150caa194c2e285ff0b16166c0e28912982b28e442a80fb10ea1c3c2ec880d088631242f0830919ce1f4a51cca390a321ecc38785d901d630540c3835f063e31ac21185610abe134429086810c821a6a635c5190f6630540c3870f0fe20d7c5f180fb10ea16ac32a86530b8a17fc2c5859b038a077c10a802f18570b140794c15947214643d985d90fe203ac5f1870f01f621d42218921132219fc17f853d0ae620fc25188d711312f8e51c87f10a321ecc07d88750e1e1764136878305562154075836502d6061c0bc84430a8a15442bc4a39914617644068cb9133b14643d985d9101a252c66088a08a33267438780fb10ea146416a8be3114628e442a8c1504da37544f38d170fa5305602585ab07f206f410c81c5027e162c3108cf494732f8c45180fb10ea012c16a870f0b5628e42ec880d0556106462481bd0ce204fc3108c6a97c703a42ec880d073e32e251cca39133b26743f84a3981f621d438785ab05aa012c6ea821703be166c2ce85ff072e334c325499d8bb2203428c8bdd11420c2c42a82791829253e18588548a3303a407d88750e1e176440684430a3221541cf88a3129e05ac0ca81a500e6260c4f587f0930716ac4c1494f8e1e03ec43a8443095e1764406857d09a225a4074851910aa0e7c451870f01f621d422184af000a150403685450afa1324450850b13220fd430c865110ce011c5df486784c22f8a3c2cc2b04151466624870f01f621d42578443034e15f400284c907fe1fc42ec8bdd10190ffe2d582ab146103ee07d88550bb220341ff85e105e632721ffcca301f717644068ddb0fe203ec3d98cc5129e228207dc99d113203a41cf88a3075200ac2ec880d1bb61fc41ff8519094a150424985771baa03ea28cc78510ce146445085e107c231a42c4837f134d146618b82ff0fa61e0441f43ff81d20e7c451870f0bb213441ff8a390fa614643c08c7694730bf418b823311410ffe252854114722f042498dd507ea03ec1ff8004929f219c18b82ff0fa620fc0bc8da505620c844a7827f16913316406867112961bf44514cc1862e0bfc3e98afb107d32fe2f78b438a161a024cec70f0bb2203460887f1133a228c5a18cb990aa252c6244b4391be0e7a4cecc110fe21764406878513ee077c0f58b5f0f662d0c42a8c3311420bfc41f899d195f074c63ac3870b1d30ce1cc85e10b1219dc5d586570cc62afc06d8488933b219c1588321004a0b2445080dd062e26743e9817d04fe253a5a1c2d50e1e176440682ab18920bcc2f0883f0b1630cc0e28b4318e9324e0a78c57111d1c3e44f8caf107e1e1443382ff05fa0bcc4508c930fa518565f3827d039e175c458863d0c6a082c5e88bed0b1a10b421480110c2a0e3c3878752995f227c2ec8caf10190b3e18f836b06d2042c08680cb057a32c41674caf918a26ec651cc4910a9325e08a811711c122c62eb81cf04fa082c2c6863d192e00441d788b08bb3328c2ec4c09864a3022651c2fb107e0c1c42a88670049327646e883e9937128c2b94c99980a2782649c6ff10a932263b98650990b065c0d4807298fb0ca448c4c7b914231ec37287d298f722841cf8afb104e31de17f883e932317bc4c84c75868629bc41f4c6b888e22844a588a30eee1a5a62fc4430791316e21e844900e60fd430d85e90c9931662a0849098a311240024c3385a60dcc6198c4986162282620c1e9007a229c6848a8f039a09bc13d89fc9867069c0cd8a130fa530be5e083f4985b199433d4c178c821a52490c5ab12410a462a08698848b151434987830ca50586148834f0d3a05841224c1593ce0c5c3e94c0190aa0e7c1968c00980b2eac3e74c0190aa219c600862f1141300642a8c0110ea00f44138b8f062a2032600c855088607dc3eb892d0d0217c4551880c820f030c169810697ff15f421e8bf497f301bc2474395888607dc25183a110b2267c2be8a37072921660d4819710b10c0e181800a92ef0e8464c81f712ed2fce08a80ad02652fae0318bd790c22f4e1858832979b142423b4bc98a4225325ddc38f17631c3438d470b8e16010a38bca1f06ba0d7c25b8147050a246229ac365028a176c31a871704b614d2314c1dd0c512e7603783f4882b14f41f3426b882a09aa14fc415053d242e20a890a90871054421489d882a)) (q (ReplayFast.packedGroup 6 0x1f840ea85ab105b34d423786e789de2a820eac0e913b21f8415586e70e26193432a85ff0846166c2cc81eb105a0e0c56483b7001e0752416c8070736110c41689e496b713ac5ad4911895224426a5c75f190a15e2696c5110d01347e68f86129a4b181461d8589075618ca691c49d08e5347e12d825106b9345e0db88789a23278417e87c29a17110c2b94c05895211da38bca29180a2ef438b4c8785622002610c399163a1224447873101aa321a52bc42d1842295c2ac4d058a0211ca681cb3d101912f617384bd0cf53406642837299f312742484cf786e6068418e415d82ba133a62fc5ab18bd33a617f831719d2336418a82ff050233d65b68781100133a63ed8cdb8f02211a66ccb7113ce1f1a66ac53d09fa15e2669c5df12312d465ee88c0800300040d64b3396a22ccc667c731190d317e02584af18bd3336290890885c70b8c32c82e8998f01140d2810a998b112404b4b9d873227dc5ce85989983069c255810c9973012c257810a919f08b44674c59893a3162651c1a5032a01ca180c30109de1f6a63bc4a505221a540498c770aed3276116831a98f71a5434c8c778ef609a40da4c73834a31ae222800498b715042bb80930d2a056431280728b27164c3404c2f84fe09c43564c2389522996221857c8dc71f140a487a101ae29941968bef0dc60b342cb861e97cb21642bc4a6582921e8406b898115c1052600180e90f8a052453287c9065a1d8417f8b6d0f8e2bbc33582b105d529963e2830b02910fde2578a6482931f7432f87c501d21f2c0018a29132a0fdc5f28ae1066e0ac44c0891b0a5e05225f2c65f0ec21f2c196862f134a0d7c345860f05ba02043704bcd8886192a5a3c45701b6121a590c8ef0f51255e4ab87c8930b2c844244003930a2d1c65d86b300060cdc196817f10bd2d1e0018337065a2b8657082f3168d2b865f28834930b1acc418800319761f1419b881b065a0bdc40e493992461eac16887a28e9b13dc2ae42c18cb60b0424346b380060cb419b86b30c221bc617c881c8d67184440d468f809612b4086461185fe0c2c41a417f85e6212201ac8bd062e20ba001cc230a5211fc0108dc7119225ac347898501ba036c32b86690cce0b1c24282590b2e24e42ac817f0d8201944468ae10d661bc41f883b7006a00fc00181ee82ff14a44b58669004211fc6e3868f0cce232406e8985058e096432b84850b2e24e42ac855f1a621844648817f076e0fc4355873b070613da03cc07700f2157a308c05f0a5211fc6e3896b0d1e2f3432b86690cce121449c839d0ab21c4438987310e9a0fdc31e8610982b069c1b94bcd8a52377a39bc1d90e6d2a7e25584768c8b1914340489d81ae034c54f86ac84a7078444e8a47015a03cc0b686a68453291451d82c7019e078435141b9941a2aec2ef83d90e36238437c8bcd037207841148253058d2f3635281c9056607840dd4abb941a2e4c2c48bb514e30e244704a3183a22aea511c9fd18e61b0a144c0370511281e221819d095e15f24cec59f0c9d263e33c86610f6d0916122898f061623024c7c245060e20642f0824505e623744254915888628c21e3c49d08ed09164308915131e212c19082450f7e0f1c45188ed133a1f7c0628bcc933b0c844f087be931f0bf417d87df10320bfc46082450f7e05e41b281c307c209fc3ce86b110e6267248ac2450f7e21cc3ce898f10960bf417d87df1032245448183e1038609fc358899d991a31845ca841b16ad263e12287bf078e228c4c7849d11ae22b24c7c2450f7e061c50382fd0fbe20ec48ac2ff11810f1e48a83c71181245612287bf00c618b61858860878f09143df806310c20c243ef80b509de251c5118cb487630e641c18d45145627dc2cc89fb13120ec40a88259131a18b40064245982a2204025899d11460b544c7837b14e2245462488bf048a1f7c1e384ef11820c2c62d8860848b02fc12243c7982a2204025898f06f629c448a8c49117e2674451838d071221cc3ce8c2f01561c1c4f28469035e22b456083c6985f30544408a710096263c1bd8915189222fc16a810d034e218461788c118b70bfc4258315118a2062624c5ab08860f2a48acc15122a2202538cc15110212bc48aca710fbe312448a88c0989326744518a710fbe138c617c67d0bc2174c40c87b1117d29c64ce88a3185e0c5c4608a710cca0bf4425491586160bfc48a8860931f30544408589185e263c3ef4c2f862620642f083171181263e4ce88a310e61e74617846708de11442298463017226a440c87b1062a22fc4c788c09353178c2e789a8985f17144ce88a309a213bc34088c0982b267445188730f3a0e0c60a88c1062a0c5c40c87df13f617142f185cf12b228e260ac99d11460e0c51784ef0fbe0c4c5e28818980308f40e58c9702692e7612c800c9473119c237845108a602e423189a9839623824d0c5e113f5267666c896e93231cc46ec498f90e61e7418983070fbe1bfc43049138a0e303243cc5070d01216e07588268a6b14d41ae483f8eee1a6a387c19f00e5082627284d5134d01ee13c81e906ca2a8c1f08209191a0cac03d800d0b35176625189a88b4f13442bc4245833a043207dc53d0dad03ae2ec880d048a19c442d88551296228c07d87b3122607ec07540fb81f609142ec880d0e1e252c45185e117ba1fc41d382d50cee) (q (ReplayFast.packedGroup 6 0x1b9e17688e08d670cac16445d9871e005c00880f48a5b14b40dbc805036e009440b45a381860b54347431b803a205a0dbc1b70f020e143e142df80c62f2c37d86ad0d9e1b545c0846708d2005c04c80ba836f2dc4136835705be134427e850b0a0e143c687880d13b22cf440c831b0b4620540db8619088619422d1cb7106420ac4143835f0fc205ac3ff82d50767239465c431b901a16cc3e18321056220143b48d35058e119c237824d0cae114c05c846305ca06c455242df85be2064681831b102a0b7c40c832106ae0ecc403848386be05ac611431b85be20643358321159e187a16fc3570b4620344ec82df095e2c5440342df86ae168c40689d900c62dc424182870fc218ac19082df0ed20d7c0b5857d0aee14842a0880f1316032c0a188f502460c6c16a86811972331c50145a389061ffc5b882870fc20c845b689e10f4a12ac2584483902a1a040db853d0b46203424189270952201a2d1c6d70d060d5c3b489d918ee203c03683b1100e2eb462f87e08a6f00ec33e8bab18c2334a00ec01d10190ff600e881683ab30440374183941a19d42ef872082e705cc1298483102e284c55041738906205c00787a50ffe14dc2e685d307fa203c06b85a301e605cc401818302ee07520c1c483102e14dc2e9800f0f4a1ffc2e683fd101e035c2d180f301e202ac0b98803100a1da42ec87e10306094e1798800830703cc07882b1174e2a14165818f0166094a0b9c80f100a1da40128173030620042a58b9d0c3d168e1fe880f0906205c29b85d3102a177c2e687ff001e1e9401e87e10b46176446f86fd1031176640188d30015168e01e87e10066035c3b480ab018a03bc3e1893302f206bc4018a8718aa07ca1fec483102e14dc2ef85cd0ffe003c3d283a9100a1da424e8d23001611dc5fa83fd035e02ac06287c31766168c40189e1065205e463087291231168e2be816b190a03bc07a8249006600e44fe45378906205c00787a5100a2eac4ca86770cb2195c331858906f60dfc6918731101e1cf406b89f9090e054c29b454b865a3442241c4830a5b2c24400451f830e26644fe80ee8907003c3d284830ffd0ece00787a50ffe0cdc1d9880289070c2c4018321076727845b6400f801e20541d988170a5a120c2558c8108e9120e3b485d9101e003c40a83b3102e14b42a585d3085a18cc402851f04a2120a2a5c9f7073231fc0f582ed06f60e1c23a814f0956122451080db157d0ece1d98a94840302ac10043b3801e20542d188190752176435983b30d02254c21685f907ca152a359c00f0a5a11d42558ce90ffd152e2e286330bfe1a5434b81670a95168e2ec880f0d6612ac2d143b389563032007c7ff001e0ea41d9830b05fe33d440143b38c5612ac6af8d16801f1ffc06188170bb2203c40287690dce37144fb839903da07ac2cc847b06f6163c2c483b3131226342ef800f19251b9e0618a9e855f068c15780968bb314b40ee45a388ee14b606187fe89db141424bc4fb1a1d11962a08bc1020625846c98d0e868b2d7c407429d893a12ac4078b5f0f4900763ff829d00390b1633086630e35036622984ed0fd9007616287e1003a20143b4834508ca13ac2c48bb50ce603643f64345858a1f84401845d00c60e7c40c801d100a1da41e6867d0cf225fc51785d30cca005c40a81b901320b24165831f03d216a2162c01d100a1da414e880313b20b1437f84ef11fe2054630867d145e19841f9837b1a6a012c1a284af18910d16355874108ba2cf4474890913ce302c0c083290f6e14e2162cdf710020ac43328718853b075417984ef0465007600e8cb509de37dc0ccc8dd100100762e985cd0039046622184af0009036615a8b1e803b205408c87a508ba20143b480d90cbe00745ad839f100606643f08bb5053a069c16288071a6a2c3c22987ec858b1c6c38983a9088612bc002857d0a42134424b89e515a10a765da801d0cbe20143b484e1140214b4229899b0371066606c845d023200744028b5b073e200c3b4871b0bb21b5440a87a50b8a0a740cc89210832000c50081df08a6037a0ccc0d908ba04641cf882d1005036606c84e11032205408c88050ed200745ad89671402279438d8383071a196c229880f0daa201c35280df03be07840f587e1020616b206cc0d90ce627fa06cc769100a206400e8b5b0e361764355874107b21d4c390881502321e941a288010ffe0bcc40188ff0f861b9c06582c5058e168c3bd807503321f845da81e503c2238406c86b0833302fc16a81988b470a442d142c5863e0ca416285a90c26166a373c81905920c7c19582910a6e262c40745d98cb60acc15a8bc708d50d162ec83450ffd17661588815100a009440185d90b471974227880e868b201469a846f004a13bc40181d586121f0a08cc5cd003a03a44ec80630b8a07543f085d3102a0a7408c8921105904665d7811883ab174c3b4880502322d6c38d87130e6220542d181d5139e035c1a28af08b472ed43b38ac30566295453c41d581d2276437380e913b2203c22e88050ed211bc14f83951a6904660ea8b5b100a174c07489d9103220541ec87530ed2168c4008ba7128e2a1408c86131232203c468807515861504081883e8b471ffc07482f313b1075640c81d50ba620520eac7e116b6201438d80e913b2171415581d5074e168a0eac0e913b2) (ReplayFast.packedGroup 6 0x116412c83830046004c1eb85dd02ea06240c3800d0a4a19a43468359092d177610f835f0b97172c1eb802306560cb400645cb99fa10bc1b0c4b70abd01e60ba81890d85004e10f837706ea0dfc22c838300460d842e7821f00460ddc1ba838306fe11641b085bb0c1609641c3858b039601e435e872f09ee33f400985dd02ea172c2ae45dd99fa008c1ba86a30c161ac43a285390aba0d645228a3b014a311203cc0230e7a302c29c86c300f209fc0c4842f1922021a2e5c15306bd0d8639886ab06c21d2c39d827f0c2613dc5ed891888b317844a58c691756264212cc37706fe0dd4011839913ee16645108259134e27dc1cc859904b228841bb838706fe0e0c1ba802308b209fc29b81b10b16173c355872118ae1cec56c874c8a6f0e642cc82591442008c465895f0d861a8c5228457188911664fb83990b3209645108377070e0dfc1c183750046087c1b085cf0b761164120452d8146122222cc8cb06ca062435d43618e621aac390874b0e762b6430984f706c233f459a43778046163c2c481d3039608e42f085cf0bc60ddc1ff8181030e14b439886a308b214dc24b8399144114de2698466892f125c29b87dd0f8a0bfc66c45378a6e1b9445045378a6e20c417e854b96e2212229bcd91062e20a2296c18902ea008c36184ed88520d7224bc7bd0c061e9a232c46708a61144470442984b62c9a1ffc58907fb163c11c836486ef17842e2887112b2207c2f0887106ee0c5c3e5437799fa173c011821f030215842ae83fd06ee0dd46a4859d0b1e096411c836102a61a1c00643fd8bc6173c01183fd0756163c0e9823d026a04dc261809b13510ff6011859d0b3209645628613001a1d2c2938730877b178c2e78383153628e21c8c49d14490d1633582e716aa325a160c45109b6119a0c8c1910e1d037e36980de812b0254225429d8506265a129c8e70fc506de302839b0e2a1c4c0db897b0c6a021421486b1067e2aca0dbc5cb0bba2ae4612871a801f1ffc007880d036e0ff20ccc2b1066e19ac1738afd1235007625781a70219003e00e88030ffe152c0cc88010cca14b400741998ffe0074179880282e713a44fa400f8ffe0074401830b102e003c26884650cf1003e3ff8199100e0e4400787a502e620641298537101e127462d42538c2e0a441a2417382e620543b387fe82e7066440387ff003a200c0b9829d089210f43ff8199100e0b0400787a5077a201c00787a504a6203c24e8bf484a70074401881901ae094a1dec01d1006201c4a18777101e2d7c2d442c1853a11243ff801d100606dc40b84d10aca28a440c87771a4d0a763ff801d100606dc40b82c1053a00142b98c8509a21d7c5344391803a200c0b9c4ed02e50a760cc88070ffe08cc3d2849d101e06dc40b80d705820ef42688a2910320a741c843bd803a200c6a5881904a7260412942c18ffe066440382c10ac600740b9880285831ffc0cc82330f4a201c160857d09a2141c40b8a291032125c4078b5f072314dc2d442c1900e0074401856702e508ce2558de883331ffc00e8803033220543b4823308860b043d282d30186069c6608005077a25c2160c199102a08cc221801d10061da41c8880f01ae1edc26885070a0a13ec1ff88171a1e1f8451488190c3214dc2d4869b03d2353429082c08f6f205440780d7184605ac5b0847688831104160c2c105950e460cc88150466110c00e88030ed2125c5f1881905361edc61184730ae632141c8853b1a1e250430d88171a8e19423dbc199102a1da41198443092e206426885071452205a114c17b17e207a446889c11a7a0e6c38882290d46291412d81c9059621b444e478d97e2290a119c7ff003a200c0db8233102d1da63ff801d1006152c25487ff003a200c119c23309d22c62119c01d0466200a3b3c1b7194e205a2a5c30b102d14de00e8803063e0d1c64389f88a5b1ffc00e880314222c62119c2f3046506663ff81b7102e174c0cc44658cca094a0ccc01d10060bcc0cc41b79526007600e81b710020bf43ff401d8a5a205c40287690f8631845d5801d10320cb432f89a5145218bc1af8ce309e2020418dc16f123100762968817063600743b488050f861bfc40a854b100e14dc474849d08ca150444945378dfe0c7c1958329052213a44f38cfd0a6d152e29688170f862eac630831b003a1da440286ff102a0ea42a584e90302158433e836507de1d4e0428aec8a97127c22184978a82250c4b084970ae50c6e296831a803b14b440b801d0f86203c2a588070ed214b440b88050dfe20541ab875309a213a427884dd0952110c3b3832b0652308c2b9816b02b60d945d589190ffe01d414281ab09621f823b3c7690a5a205c40286ff102a13a426884828ea7203c2a588070a5a205c3b488050dfe1d4c3b3835d06be27840b5808102de1e9429b82730fc2168c3ff45378a6e23623b3c7690a5a205c40286ff102a0c7c196832b0652206429b87e10b521bf40368c5f0f491d4e0c08ce711d20d942ef87528a9714b440b88050ed2152c274818113ce23a43c687538652263a2a5c52d102e1da440287ff0a9620640db88010dfe20543a9831f06ba34441af87a502de12ac00784b109a21f8413985368a9714b440b81b71002152c51487a509a2003a3a9c5a918220a745af87e109621e92394c32916b11c660ba832b06c5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xfd434085ef0bd218fc1f3853d0d290fd628387b3125a250c3da83f50f5e1a0c3ae83b100dd0fd649686190bd2110c32886e507ea1eaa372c92d0bd2110c2d886e5088626ac378c92d0d011b962d587a3175a1b92375c36504da1bc212cc26b0f7e1eec375872304b11bae37587238f4e0c5c17f87a10f021ea2375c5e90bde0f9c2e2826b0f7e0d5c3d382ff0f5227ec19087af0dd6110c0b58cd48dd70d7c3d542598bd217bc1f387b30a7a1b5c4938a09095209643d387af13da0c5c17f85ff13261a6a118c2b106420d7c5b8808104611afe65f83e6854f0a9c007462f8a821a6a1acc2df059109ae3d3826b0f7a2d4c387426b8cbe1c3c3ae87ad1422318c33c89950f4209ac007862f06b21bac1af435986b2154c346462f89ca0d741b281890aa62cd42da8cf284d718bc32f826b0d7e2b641b2470f8e461ef4397800f0cbe1d743d6862f0e1e1e843758b0b0d1918be32f8ce3065e18ba387c7ad0eba1c8c3de872f132a197c19686ff125626941af8ce302de020438788d88e5f1c8c4a587bc8e5b09fc118472395561c8c3dd8b110dc91c8e1cf850710f217a42f783e70f4e0bfc0cc87a88e2f0c54007470f8b9a177c38b46fd896e1c72378c4d117191b963d482ff0f4d1b4e31e82510c6518e605889a88c1b110c31c45bd8a8231da110c60d044216f21bec0d718e20df21edc4ff07b51aee26480048d3b31e400246078886214a2d3c5a70cf50a8e151836f012d143e3da8063113109d60f48a310512174c5c989fd04ea181c31a413f837a04fa1edc3db0a162a9a1edcb750a1e1f42104c5db0c6901ee1168671103e1db440e820907b60f84209882f00f62a8c1af87e3028e106c37e88df1065051e0a381431191106e1ae827f191a2bbc3588c61172a106c390407b8eda207c40e820907b601ec4108413105e32341f0831f065a0cac41985a907321a7433c8677163a179448c86bd0107020c3dc469d8732195c52689f688270f842ed82810dfe27c41ae85350c7a0cac031841280f725a440e876d103e0f6c26886d30d3a13ac27885e507e2209c3e28b670cee237432c881b18fe20cc40e876d103e08241ed8603105e110c35d857d0b52064403d89830fc51b4e25d89488d3b134440e83e1191a1db440f820907b61cc4355873b0d7a2cb43d386d3123205f43e2869d140e20ba369c147028605bc4c584f28d7b0d7c1b2832b16011a76646873107c20f6c2ed82810dfe0d741b2832b165a104c5454603895e12a43014209903a207c3b6882907c21a744b4820912d2134440f876d094617844ca88330a82342c417828107a614d234ec821103a3234414881f0eda178433b867d0cc613442c4837b06fe0e0c4af8d23104d18e6651800487a70a042ed83e106ba0d9464683d3079a0c7c195869d123217fc31c46bb863e1dec1af89f9089205ac3d384ab0af9174663285e50ba2318c4af43db98c60f844d384e507b517de1588337130d124620885f68773141c239854109220ee42b946679a7229ca30bc383176a185a06ccbb501b1185e06c84668c07209c03187a6854b0a9400745dd8bd236da2e5c3110f8914de2888a148a6301bc57342f585ea003a276c5d7161113061308696897f19d43318aba830b06145764481888607dc4cf430f861e003a1dac38307122b0206ac30b0f8900fe41886f11035007e0098279050209c406a81d3039608e42c4802307320dd41bf801f076a2d3c25f843702a6054451d8724803f0dd41cc8599003e00fc25f8481188a277424444818cb6115c24086a505920cac35644bf8732223c24584570d4a0374356403f803e0dfc1ba8399150e00fc5f4888e807f007c35b86a5007e034424440d58b1e12fc1c3837f06ea09c414082790732008c2cc858b076a173c260803f01aa297468f800d0e9614c405340d58732223c245845501aa2462260c5cf06fe0dd435a86b7014e2fa422a888e897f004c140837f086e1c8c396872506ea09c41cc80230b32162c5a785cf014e184c298866906621a3208ec9eb0fc60d7c1bb811d073216642ff8b9b06bd125e08e802313e222f42f0858b039630ca22cc02308ba2cf41d8411d823a38741b2411d80260ea44f5836506be0a0408e8459115222643f98497115a252c1938886892f0c7c00986990d2e14f430c83e7092e17bc43c4497845a1bf222cc31f00260a4400983a906ee1fc43fe849d1296244c3fd411d8056047422c87f3136a0cb43fe4459805604741bb89b5113212ac258882886ef0cb41b0c2451065047618f87b504b21eec19687bf0a82047212cc7b3093a1ed2053c5cf0bc61cc2009c01311d20d84138801303020ddc10f82591816029a12cc1750b960962053c02306ee0dd41c3836104e209fc35686c30026060422c8a450d621d141bf89190b9e162c0e582370d4a14dc19685390abe0eac2cc8c45013e029c098445980460d8413f82710d621d14009818106ee16744fb859b075617742af86870a710d864f3801284b30eac2cc4013802609c427640138046004c03c8365181609fc361417586c21582009c02306ee0dd41c1837f04b2004c2cc83ab02ea0e1c522865d097e1cc42e785bd0b1608bc6468ba3092d05d639784590e62198433384f70ac215640ba8ad91ab512fe25f84b90ab1116626084bb0ab10f5e2928c248027087c1bb837506fe) (ReplayFast.packedGroup 6 0x3cc05780d702522a3c1314129848a1ff401e88730f3a199a01ac06310c2068424088730f3a00d4094850d09fe2fe2240c06310c221cc3ce803104c50a7e41982450ffa2fac46088730f3a02d42778cbd139211bc456888106f612041c4829e8c47127427d8bf481c700ac07143dd88e60e4c1ee843d12c230642be40dd81ba1aca30ec2bd07cd17ee6278d2d07cd17e63de8063114117d63d7806310e904fe09f82188be7271c66886f6813f027c36445f1800e1fe22b8c4d108fe01b4227877513ca02ac49783b1109e119c257804b07ee0dec2b883c28bdb114c05884688bd71da43bd8834876b0e341da45c98a0a0f9a151c50b0fdd003e151800e845b08b467b416182c2003a2decc89001d125e311800e877b187400743b3845a2242125c22d04950e763d8800e86fb30a40074341845a2b6a149c293001d0c763b9800e862b2554007405980b2003a14ac295001d0176116805c848f091c00743138bda003a186c22d0bf50c1e11685f880b7016c00743018bea003a17dc22d06390af62f5800e856b17cc00742b38be2003a150c2a1001d098e186800e84c30c4c007425b8bc2339a108c89f038e22f4108825b10b908ae11a88dd0455096e00387f910de1e545ee800f004a211c1808dcb03732ed44e280b1079a06e2108c8bd000e1fe40e6cbdd0ef5071e37981c7000e1fe418a8ddb001d071e185885c806f00dc5b9403183d234f44688211038e081c4368bd1006222746a682cb148a09820e3c1e91a7a07340e386a30e22096c166859d01ae0e6a12dc1c703d234f40e686a304b6098416580d313fa09ec485426184b61c143888063056216741cd8a7b0d0e054c1a0421183d200f44538c411a122a3c0e68d4d04f609bc3528c8b0d5902be0578a16806b035c5db8a2b05660ad41ce837d0e22286c01886a2800f1bcc003803504c222f201ac035105d07662268004806b24f413187bb05aa076415f821104c61eec01a87db0186227c13ec4ef0cf90846417821105f6001a131c82f04c622f400380350fb621bc13e885d00c605e417d800f11e6125c2f081d30b121d6c33e83f115a509f6179800684c7001c130c2ff105d08462f0800e800f001c4178307001e211c1858a6f1179001e42e80350fb6336c42e882f108e001c16a82bb0f76018c44f85c90a0e0f1c46b88a8800f09f444f85c9105e001c66b887d19ba16da084c9590779001e423827d113e217459e88bf0b92018c3dd85bd05620c8423f882f009612bc1d98ca3032a18bc08482bd127a07c4003821100da098c1308965078615b434d462f88fe039a2dec8a9094a150414885bd0d2a238c285826918f601cc0028163197211322e4c85d108e07ec3ca85c884fb18bc13e87ba8c5f2174417884703f61e5425580c308ee141c2e4c231117909f642e827d108d0a2624e83b9122509f6190803513c21f6a01ac82f006a0c2442e4035806a20bc437802505fa211a13acb0b02a6333a030c2110426012c016405f80c2017c29c873f0e821c4c399839b0c261662082c30b0f7901360f482b1137a34bc02681050f4a1c0c3ef404d856226f418f88d10bfe013434b87a4809b04140268a1303d234bc13a404d809a0ac44de81e91a5e04143d2827597a62302083c27d1005041615889bd063e2be4468408f90be2d3443c404d83d234bc5428bad11a21994594862f04ea0a2415882cb019607ec04788550f920674026408f90b6069c255804d020e1f12026c4ab0a1203042be8475020a0eec047804c851326bc3ff42758c5e199459482b1137a0cd40f482cb1a5e2a1446887b70f7e1e9445182750fbe31843ff85c9051210845ab42758a121ee413a88be8f73068406b8129061a310400747b78cca2ca40f482b10596032c4de8335063e26e46978a85175a17fc3dc87ff100234f406b87b70fc2003c646890b100709ec00648018f561e8418487a68fff199463086770cf216d427889908f7317fc0f486011376003c3dc87ab0fc21a6c63084210a8228743da8b8701b62e1447047b99376003c06580d705121edc3f08c61084224623dbc85510ae12742a084948c5f199459482b1137a0cd418f81e9059634bc5428bad11a217fc4a387b70c5e2bfc4dd800f0f721f8453687c88f73234430081e90f7e0a241aa8b568c5f251c332831f05621ee4007862f0f4a0c343ef462f8bfe18bc3f0c69b0a820c343e1c7a101ae1f523dcc055191a0f344c847b7928e0ac44de831f175a23442ff87b70f721f0c16983090d360c1c60a8545001e0a6c4dd87da8f8723441588bad137a0c7c33287b70c5f17fc31788f110ad1ee65d4881c8f6f251c15889bd03d234bc3d287df061220ca3d9c0c3078d1e96190896c8ef70c1c00747779bb61da617d800e8ecf328c50c474d888612bc28380c3184615cc61381950a9d1c566ac855e8e070c2417b883317aa206a218c49d01c50f5e219828d8d621caa0dbc605187623341eb839b036e1c543898703162e18cc31a843105191d161c183bd0b111cee13587aa8dcb1e9c18587ab05fe1ea419086e50f761cec00787a70616230c3d5473b862a1e9a397c53b0aed1c8e2bb809318f51c3e22181f710b11b9612c87bf07eb1c3c49287aa84b30fd412c892d135615945e042598d0217bc2f483e70a7a1b946a587ab0c560962372c5ef0bd20f9c29e8c1687eb)) (q (ReplayFast.packedGroup 6 0x2eec3868739191a13da051c3d30fb60a2c3ee80bb0fa61f2430f82eb096a134405183b900261f3424f83028773316424e83b900550a2e3e482eb01761f2c3b0828a87a712ec25a84d107a50f3e17585c50bc21a043ee40a3897212ec30f865d096e0f3c26882eb01761d843ea888f07da13543ee8487014625cc1f7c58b0b12074c0e58ca887db12ec1e784b509a20bac3e480bb0f961d841e987db0bae162c14581d309f21ce4569858887a70bac19189490fb90c8e34085e917410bae3e487cb0f8a0c8c3ee876905d50d8637187d486472db43e2418983121f6a175c0250f8d0b2e1f8871c85170a0429a42778646122213acb1d0e3a0fb46c0423f991a19e433e86630bca10a448c4189830e09dc28f41618bc62382032c06516d505463378a710b1d02ee05d861e82870cac48c40bb847e1f2422e8b3d0fbe02ec3e088d10bfe2e6c5d687c706ba1f1413c87688177050c11f87c901761f74190814982c21f1a0a1c23f0f9202ec3ee835f06ba1f140a1895b058d050e11f87c900c61e843e282d504da050c0c481fb02a218ac605876103da23640a483f91c3a1f320a8c23f0f92018c3d087db04ea1f040a88321056223145b882c704da1f140ef82d51506018213ac23f0f92050c6058ce50ec2350435686b70d62117459e87df00c61f2c46881e9050e2e2c3008041063e2af452b41518f8e02ec0a8416185fe1f120a1c23f0f9202ec3ee80630f8a05843ed8ce514ce1d8419082b116e20b241af828b02861b820b0c1610b8a08fc3e4845d167a1f7c05d87dd00c61e842f485ef0fa227ec27e853d0f9a12bc685416181761f743e28161047e1f2422e8b3d0fbe018c3d087170d020bfc27e850b0f8e1f4446287db12861f54036845918be1f320edc2a11241058605d823f0f921f045d687c702a31f1417f87dc82931cdc3e240bb829202ec63241498f8a02ec11f87c900c61e843e5876102c21f54036814902a219f433b83cd09d6196433080dd0e62333c4c580cb03b61f0416a8c5f19721f6c0b5846d06c9076e3a588d103d226f439487510d860a1c6c589d282a308fc3e4845d167a02ec3e587cd1b7a3514515867d0cee0f340a884eb0cc2333a0b0c7c502c208fc3e480bb11ba1f1c01580630f4212940ed849301962dbc33b83cd00aa323432c827482c305843e241db8a4215045f087de82c308fc3e480bb00c61e8423f88dd0f8e0ea4252845d0f961d8459e867d0cee1f7c26884eb058a150468587130fb60e6c1e9859d0b32077c0f485ff0f82076c0b082d500c102ee3e282eb047e1f2403187a10f96178433c8a2f0cb2198c3308a7f07e61aac00b86d10ba602ec3ed8099059628f40f487cd073a1f0213ac23f0f92117459e87df00c61f2c3b085d107c20b2413a831f05221652175c5e105d50c8e0a88cce85d719cc19187c709b213ac59882eb0cb60adc1b0838d178611aa1b0c4d909d61f2c3b085cd11c10bae11f87c90f960bac19086de86472dbc3e2423f81aa1f7411f832313290c965f1829a86471f1406a87dd0bc21dea11fc7df047e03543ee8735154108fe11f87db0f8a03543ee83570ef6176c131c8dd15c108fe3e280d50fba08fc1a387c7048719944a4877a847f0d5c3e2823f15c201343e082ab182a34043d0875f0a42150453d87d4847f1f141ab82d10f82013457041858bc2162432e845f0cf505ce5b18b93056e078c0e484510b1e0fcc68989010bce0f643a340cd84d2328a05ec2b507cd00d617a881a802b20cc00a803511820d843fe80bd039a218205ec1790fbe20cc5ee8260815f02b43cf405f893a348c2be837b1b2900d600a83810fbe05e45eb401590e618ac01a80af00be00541e780bd11820e043ef84e70ac2155424c40bd80be005401a84e50ac20fbc24c405f906602bc38b88c11066017c45180350b9a1624506837b09a213a44f9847a80bf00d45f588c109c2283200ac62b106600d412287fd10e61e7411f801517d62b7446084e10ac22ad447084e10c2e07240c240158c5600d4057823f019a017c06b801480bf20cc43982450ffa301c079803d15da05cc13087de802b20cc12287fd11460334439862b006a08fc35587410e361b3c12180ab00be00f4079809904c623dc05e801518e9098e0a8853880bf22b4439862b1102127c505847909a225e42b0855d00be2bb2121c6ab0e822b0c4e480ef15da1c540a8855e819b21cc3158833006a02bc11f83d90e8e1aac3a082450ffa1e7446085e707021f7c5f88b9311c202b40688ac3139203bc57680cd0e2908fe01a823f18c6230211fc0af0e2e20ca057c23f0bc223041c087df106609143fe8bf1015e20cc12287fd047e178446083810fbe2fc45f588a30bc6073c3ce88810e0e06bc12188ad093e163c1bd84730b0635e2121c0d11952163a068c0d1015a03ba11fc833048a239c3fe40af848a1ff40e7803710e600f45be8a4701e500d641982450ffa00d44608bdd04c500d613180af0fbe20cc01a82450ffa21cc3ce82ff10f2212c18585c50bde17a443081cf091e12d413c835b156e090c11f832506461b0c02982250e61098e4198263053f1c5c460426384c61dec4194263906621cc4308129804a275a057c833048a1ff401a8509018a0f1c45680d701e600f46028880806b20cc12287fd1146018c4308add053e1f7c2408035007a) (ReplayFast.packedGroup 6 0x14f41f385ef079e1944257829b0a1e215a1edc53d0d7e17a434085e90a8a159432586510f060ea40fc806e879f17bc2858651143213043b742a3842220ba148c12307b5090e03d883083eb255c3f340c5818a0002097c401060d006e00d87e705e61f9418582430ff5031e2f0867b09a213c4611816b01a20fba00dc12f00361fc43b287e9018e1f9417f87690ff607d414887a3095612840c084e90fe6279c67382710bca263a148c7650fd220ec0bc823e8513318464685e112d223cc27881d317761622125c1cb0d4908fe1d0832b06ca31844598b0083eb031c3f282ff0ff61da409787650fd207d43d1883b02f2104c1b285f1074209fc19583cf18c22c04278823e83eb031c3f282ff0ff61da400d87f1018617842c48d6112d1031e063801b0fe207d424e84ab0fe6235c3d141f580361fc406381f5116e030c3d18321056204bc57d89f9002a0a243f941f5825e1d943f487fb0dfe08c2063c12f018e284c3fd40c783ea0054097871704961fac00989e707c6031c2d4424b83021d941d489e704fe09c4140888b11d21ac418f872b0d32148470241f59a9e04be00083090fce0c5c3fd8d1b1bf61d9406e401b8eca106c00d80011bf6346c18b87fb01bb0ac419089bb0e5a2dc200dc41b0036037438b82ff0fca018c3d1845d167a00543f982b106421e0446282c906be12942a085f1019605ac5e08577025e0a8a06ec01b0fe6106c22e8b3d002a1d943f487fb01ba17441d0831f052103763b483fc8037006c38b8dfb0ed20ff43fd401b8eca1fa412587fb05fe0c5c3f2800108da19bc00d87eb01b70e0c4fd85b7195e18e42c7401b84961fec17f87e508da19bc3368659062e000420d844f0eca1fa446285f10642037416482c701b607d40f681eb1ad22464470804f126a02e41c681d300350f064b283c083eb0ea40fa446d84961fec17f87e508bf113c5bf41f583ee07d2125c67108be000417e824a88bf13bc4b4441b8fce0c2c18482f30ff600041fec9470fc90fb614d8c1487a702ac05f89e509c600021e7c31f065a0ee62d4801487430f841af89e102de106a0fac7eb03ea0c5c00083cf08ba0c2c3f38b3d01f703ec00a41f583ea110c3eb8cbf0fdd07d61dc8015129e0e840fa43cf8fd60ee400a85a50b52031c3f343b988ba2cf418587e68703125c0054361833a0002145cbf7000103060608000848b13f439741298a12000200ac8330252005431641098b8a1daa00ac1290516220412287fd02121efc00a88bf1176073c38b4303815603144e482eb82f200020e6c4ed13f504261458881039a04a43ce8381000227ec2e281090e2d073609488a301860734425838100021e0448b41cd85fe04a612287fd118207344308bdd025107364608245039a1ff2145c2450ffa0a2c175830316a10c8e254870f14c90c0e145862c85d71dec43041a18342000214fc4a919550a2e14f828b114609143fe88730f3a1c5c46080251096369c00084ef03710a7e12287fd04f22f745b888c105fe212a145c2450ffa0a2c3df8015117e2a3414587bf002a22fc12287fd17b20986130800085170a2c14f812990e604a2145c2450ffa2a3445f8279039e2f744db88c1070200044f389770e9906262e984ef097d052648d881a82831ef44558dcd109103563f282d1103502ee1ab82d712461f8a000c7c500020d5c57080bb14de2a8400040bb800203543ee40a38b5624fa000c0a30fbe0bac4a587dd03120004346866b0291000605187df000205040b582eb12961f7405d85510fa614842bb849d06c106263e480a3065a1f7a0a0c7c90146300c3ef40018f92028c3ef82eb0c3e02ec3e58761002600043d08187028206242c5887b03960a2c138827f1b561b0c47d86a31a4203d2145c7c900022e8c3d041898f9200043d0818705d6187c00980bb0bc606242ec83fc83130bac2e785e30f92028c3ef87cb0e121a84334852517bd05060c38013039e239c13c8e11183a00dc2f185d90e1a29aa000c61f0f920bac05d80130f9a1f143e980a30002376c3e04001818612b416a85a30096328400040a385d6187c3e480bb0fa6028c0a080130f9a25a40c485c50bae0f3c3ed8d7f0c320a2c3d084ad0f8a030c18185ab05aa168c0258d8d194206b2181c7c905d6028c4b487dd0c3e1f1417f87c7175a1f02145c1870dd5062605d87d30f920bac051814112d2187c00987cd0f96239c2c585890f8a1f040e9837b031235fc2d9832306061f5424f828a864702ec3e9816b030e168c3d043038ac215741f5852317750a2e05d87d308f202ac06187a1030e2a720c4c61f0f9205042c4837b01761f4c17580130f9a22e40a087c905d6187c00987cd0b16074c2c488e7014602ec3e98189095a1e843e1818701e615841f5807f0e1506263e482eb02821f142c4837b0b16072c0e980a312d21f7405d87d30f9611d468280ab01860c8c0c487a08283028c175861f0f9202ec3e989690fba15441dc83cf02821f542c487cd0f8a0dec25482ff08ea1f1c06188d70f41050630f80bb0fa60ea40158c590faa0bac1e788e70b161f143e081c516be25bc3d040a389a2028c1e7830309a20bac30f80bb0fa61f2c3b0858b0b1221ec0e5837b07e20a2c691871d09e61f5439c89ed0d4a16e422b814086070bac30f87c901761f2c009858b0b12074c145c3f1071e))) (q (q (ReplayFast.packedGroup 6 0x9c41ac429590b6018c14a8001121214841cf8015153223a214ac24d060a20c2126c85b09c219e43308a9b18c6319451783f30e4209343b68c0b06522a4456c8b7b0d610936270867918c6319451786590cc20dd41f9835f06ba1cc44dc82c7049a01e2148c2fd00010a362a986fc84bf150400a425d8d5a2464352822505722bda04ac0950c95023e255808e84972a441398918848b0a3421a42018b9e33aa0cec4a30a7600120ccc291000105b6281800082c313ec2e44155906204f6531881a827317e442f408f89f611da013c16109fa25cc047802702720c2c69d8826804f058427e8443004e14ec64d4027811e0c2c09c8827011e110c0b084fd061604e40138015027a0fd40aa800102ae05b406b80ef02d634dc2bc416d952e023a0abc0b5104d0556188808e827b023c188800102c213f4047830b004e05542528607027204f4187415582c213f4047830f061604e40d38607048a0c440008027027b12d400a82f9103e1db442d881b10522084335844f070611ac05c80b116c61abc6b489fb0b9e1c8209cc08f02c213f409c86070956357a09cc16109fa023c1858027002a0fd4188813d1222058427e808f0616009c00a82f90622000443c85c5061e357c24e881b10421db406d833b027200e410080f4827b058427e808f0616009c00a83f505f20c4400088790b8a0c3c0b5816d02ee308c6af849d0273207c3b6881b104220a433580db06721ab4087811d8cba162c6d284570495043e15c82b71b4a1a9206dc66b096a2d5434685211412043c17382e9057216241128abe811f058427e8027002a023c09c832d023a0fd40cc835f01b6206a08ec139004e0054196816109fa047425584831abd04e6047881c823b009c00a808f0681036e18282ea81230474410408f804e00540b0809101b613f429d84cf062e00040478245093a128c0758b3d016a04e2047c155011d04e62db884e81b7024418b80010e2e009c06d817906ca09e400d837706bd036e308836910ad02460b084fd004e1b9404884ab0f661d341ee40918dca058427e831700020bfc38b8091004e005425a839f01d621343ba8139125e055c09e81c507f2036c42741578a761294267857702aa047a09ec139125e058427e86810b8a02444ed884f18be01b41d3844318be012c329859f043104e60b084fd0d02171438b88e7003503de111822511c10246013801502c213f404880f70e2e1a042e286490afa15e429f8783003604f409c86e4827b058427e80f701221a0432485790a7e1e0c00d85c5062e000438b89050631048659e885a81ef03dc013801504da20741b2817900020d741828ba481ef02440b084fd0dca03dc2558c23122503de013815700290246048816109fa03dc18b8121027a06aa090c16109fa03dc34086470c92190c2e28717004e00540748ca30532097c00d819d0ae6148429d8c39073e03ac42b812107820e5c61b412190ae113c1d1884f111e04820cec0e9027312ac257839f01d61dac42740f78efe009c00a80f701d2328c0ce829504ba327409c84ab02af0e7c40e413982c213f417884cd0ae6192434040f782c213f4013801501ee04e409ec15502b6133a09cc091035604f4613834081ef02440b084fd0ad626b40d58139099d03960ab80f7078e03921b4c7a51b9908d6255876682c308d40b08507128105861b48027002a058431580eb167a2d3420886f087b71dd4426858f0b120f3e0e989a886d30f3c2f4816106d10f3e0b083e70bde0da643c8027002a0d0642d8b3d103908d60b086bf004e00542f4887910b62cf4427881d0e2e08d430842ef994612943c54173816a11ba0b0c027002a1afc2f4831100020d041fa816110f20b0c185885b104202d44ac89cc82c3009c00a83f505de0c3c17c8311000217a443c830b0b6619c431587e310b6207c3b6881b0cd606440e788e71c0e05cc598816085df0c3c2f48879061622bc17787e310b638044104341834e1afc188830f0bd221e41ef8027002a0d04252836908862f8c14d86510c3601cc02e878e86d30da41858357104219c401f8235959227ec11a85f686d30c2c41343418d7e009c00a830b06ae19c41a0803f105219ac22f43418bd20c2c43c882685df110c0fb87d685870aac49042598b9e162a0c8c0b5098d00ce05d8c14804f009c0c885ef082a09640198d4b12a21a6212cc1910bde009c45a4191804e1bc2019c191168600ca0c8c5ef006700cc01383e70a7a13f43914033804e00cc29e8b9f0066158c3404033806615bc34a86410d0100ce0198698811f0bfc08f4033804e19c4315836900d60f3c046857902d606940c8803310aa023c17788e28067000412c86d7109a01d418f80b501de03d406b834110ae17fc251859b109e0b0c0198b48879f0da401383cf00c61b940d2892d0af10f3e01383cf0bf6216a1e7c369004e17bc1f388e310b60bbe1778a0886d3009c4968c7b0af1023627e850b15e5009e30c86950bd221e430c89430a8a0da44d5865110ce1e0c039808d004e158c037806d03f225741e143698bd21594340434191360d0443b83db0d290d0644d845d08860f3c2f489ab0b6219442d5806d04da1fcc1b485450b7a0a6c1a088570a1e12bc3c2436991361a6c3bf836907c600121e7c443113624b41e78d4b1a160f8e42b84af0a1d0f3e221889b0a8a) (ReplayFast.packedGroup 6 0x2284438879901fa134427f887f0ade0e0c233846f08a2114c1e78462833b009c28284fb10790466192865081ff162c1af83650396074c197833104fe08dc3568135026e026c35240fd8a8a02642e284d114c203f404c84fb02421324013885f01fe069c08c40ff813217142688a6109f61714013856e81fb13ec04c85c509a2009c07e8a610add03f627d80990b8a134401380fd14c2228207ec0990b8a134401380ff01fa29843de40fd8886123c1f28099081217142688027016a03f42a3819d0ca60c34152419d94c2009c3fd879908860ea40fb853d0b1606745da81c902d603d423481ff17f903f604c85c509a2298401380fd1061026601380990996104c29f84c909f60f742a685530bf115362658413013214fc26483dd091e13ec07e8443103a0c540ce885b09a220a464787a68a7f132c321863f122a0262265c54d0a890c5664283490995026601383150a7e0af42d9857f0b02155c43b84d110ea277c4f285c50ade162c1c480170aae21dc227877d10c6072c00a8521090e026447086630cf514fe204853f0b0315fc07e88208aff0c54656838310b515be43f89fb114109de32b86610cc60e641bf8277111d15a612f8cf88aaf097c00a44cb8ace132c642455597aa212229fc54d07cd0d4e27d84090c3a009c2e0830c862b170418a40fd881216fc4b1853f01fa155416885bf0bfe10242ab87ef11a20d4a2abc0eb091e14fc07e855506ae17fc2e283530aae158e05a890c8aaf234449c453f81fa155416886410b7e18fc2ff84090b8a009c5ba815f09f6040c42c80eb0a7e0674483455581fa16fc2ff8409004e155416a89630aa6217c0af812102050d4e2e284d106a515562df8409004e0f9c27d81390aa7171447c454f9aca11f207fc73b00c603fa18ac40912c503f620485bf004e0c3407e420d985a20d207ec6430b7e18fc20485c509a2009c31580fd062a07ec10681df0ef60f9c27d80eb0a9e17e4031875d0aa308c45a2454f8bfe217c5308550862b03f42df85ff0812171426880270ef60f9c27d80eb062a1f9c42f88d106a7298408143158bfe018c09087a30277234408140fd8c8616fc31f85ff08121714268802701fa099c2c08413041a29840af40fd8c8616fc31f8409004e328c07e813b041b153c109413b8ef61904321863f0b8a134434e80270bfe12ac25284af01d604ec0818da311a21fcc1d887ea82bf23443fd40fd8ef616fc20485c509a2009c07e815f07ce040c27d813b824203fe530885e81fb077c651877b0c8218fc2048027062a011403980ff0ed203f42b18165041903f601386410bfe102400280fd02760d4c2a8c59b020503fe06180bf01fe1aec28e454f861a2a0a2a6c4c9002915261a5834900e5151e2d58443123d132e209846c82d316fc00a413b800a05a4255813b099614722a2c4090dd1150622181f7079514fe17982d30b8a13440138a610f7a212441188aa8a7b29844f288aa82bb05940ae44838b42120c4a640538bc6139c029837f07f514ee2808593136514d627183108a4b138c3a245238d86029c2c4451f8026187a28dc32d0a3623a4571451b804e230c417451790ba009c42f451582062352286c9f90cb226ba24ac49d04be1252284c4a700d9140e29080cb0b5d13fe0fb8bcc89fb12ac23a812909f32864611839283bb03040ee416d82da11da27bc12908ed11d6060812908e913ce1368cb0805300a45fa44ed8bfe13ae29080148907059424144df863e11e226cc059012d0bb61cc82ed1841134e2ff8014899b00042478578898f27e442b44c18f06387a25fc2bd0b7912f62098478835b12a42b48651035a195225dc5ff13da040a24dc41300e512662218c230b5615cc0ad82fd0f06283c6bd41ad83f2040a091c1230359125e091851685f7048c28d41ab824606aa0cfc12305f50176091805c823f048c08f4001833e0002249c50d0001123e27f800080b30164000419b83360002244c51500010bde17b8000862f0c5c000431186220002184c309000102fe05f8000827704ec00044838d0615321a9c68306a51206341854e802b1a5400a447d8d32005223cc697002911b634d801488cb151400a445f89360052220c62500290d361a68014869f0d3c00a434b869600521a4c349002910d62a380148837152400a44158afe00521a3c3470029104e31080148823186400a4103820600521fec69300290b3e1b382ce87eb2d0459943f395361192156c2ad0be508ae115822684a3198c25e4147867a1c02010c021147505160a28146820f0944083401f84fe007a15cc4e305710a561588294872b25dc1ca42018cda08021f1c37517750f76257860c87af004438543c18cbe1a2a15bc2b70fe9028e15680a2838f009c0e3439f895e31ca1c2c2ad138d0dde3fd87e9004a1f921b4c0d708810d66255847c8683009c0e3882e8677175c14089f113f6162431e816f07120f5a18cc3130e2e0c04573424b9756302c12543058d4a30ba17ec53d00290bc6487801484973474631824a826704cc09b8051192d0bae21e8ce0857302d40bd8136852b0c84163424d849a20c414a881b05721e04174c38500010b7e56c82df0aae2af431d85b50c790ae642d829510363024031876d103e0ae426984df16e20ac4190895f185e0b245c886d517010ae640d8a0503021db45b882b10642)) (q (ReplayFast.packedGroup 6 0x53e4b5876d103e2b3c417802710620f04346860b0c1e14842978183036620841cc89f71312078c1c38abf029e14b432e41b3804e20c41e0860b0bfe2f743b6881f088606cc40e82a50ca2171407e8b930b16162453086070af207441f887a702d606841f2c0d111c106ce3018a3f165e2cdc2ba83610f4d060e299852f14ba1ac42ef81b303050f7e23f806d0fc625ac62f833b959e001a026c3e507be0bec19d861f05f2013440d43ff888e194219dc81d03020f941ef82fb0ce202042088d6508f10cce2a483b88237046c19988bc8237046c42f82d50e9e030c45080bf01560ffc19d88ab13ca13440b289cf10fd05960d384af1972039c0b2857687ff06bc438879909c624c423483b5082d0cee08d885f1996030c3a780bf0666084419d81f1894a069c16a804b1972105c070829700c207c403984450af60174203840b091a15d2199c11b10be0b5415583328677030c450887f0bae27ea08dc0bf0186048416a88a10f32046c1ff82a305020d940be8ce506751096252846516350ffe06188a1017e02ac1998783053211940ca83dd10fe1e643a2838309a211ac2bb844f094a22aa199cccb0186228405f80ab10e21e641fc887f0e8a0e0c26d858f08d6114c1e789fa866309b414083f91179046e3cc80ab018602fc450818109c60d7c502836506560ca413f86c710d211a436e811a865f21c43cc87bd1062077419583290ed2061c1b282dd80c609fc617870d0516072c0e989fd0db603ca145c58b065e163a069c03d019e034c06b82070d962ab43534053884a014a135c8e1192e19bc1734113866629f46378112806f073c54282b7006e1e3453c8c6f14f9002607e80088467097c23e41418282211a0eec3211091051e46e85d3028321bc01240ff88220f9a06dc81f004902860a088490642217a040c0811062020409080ff0eda208405081470b8a0acc428851b10360c9c06d4147804e20840a388290a522bac40d8ae3004e1db440f818119f6157c4128b09084627ac00989e71b561f8c1368883074e2c8a0a3c027028e07745848d4f10350776410851f004d051e24481dd04d623b41938ae31035028605081468053127401440ff810203fc1198027014320bc0508b088467009c0a3c82f10362c446d940ff824202040a3826b030e26fc3b6881f04662c240c3828b09a2144428084890ac20f9c65989e711d203fc2d980850bc62cd2145c49f08e60dec1ff4233800620a20a3c121028e12b46cc828a828f0cb4119408181020c5c196814701020484198842708560b7447480270a0e11dc255826b02f22bec5b48846885723a40138b8b10f9109e181871686630bfc040430391d20d7401382810be10b76061830304d5051e040814705ba0484196835706be23b40b585a30e750b76013800701421c5a0a3c081028e09ac38b8317120a006a0a3c121095a030c45b832d0e2e048400181470f3608ce4748488828f0cb455187f28103048404087fb028e21fc11982dd0662109c19887810811109e06184ad02da000c45587690aaa120a198c0c3095a09e44f3816d0006376c24188aa85bb2d7416e88ab0186023c19884098ed22122198c3270cd61a2c1ae85ff04da0a1c45e844306fa193c52581f685bb0cb4551876910922c4c5d68bc88467051c09087bd10fe28b419684a90f7a2784113c0c509ed06760368784828f02043fd81470f7a00f45c78cdf01021fec0a387bd007a2e3c19389e104c1051e1d48147046604820a3c1210186000c21588aa81032694196819d03f61e64090835f01020cc4061814705ba1ab436186ef0dea089c424891d0522060425542279a5e17dc5cb882b03d616ec46d8226866304841af87bd11da05e409480c5078e0a440a0419d833a0482197c5e30bb10676196835f02d606742d180c50f7a061c25484f6833b05ac0bc85a30f79015e01380fd058621fc268819d0956129445080571155067607e82c3033907fe07e80050ca2132424083fc833b009c268819d03cf1dec418419d90fe1e644188de906121d1445041198232009c3fd801d033a21fc70088a1095607e4013887f0ff603f40af8c110bfe22ac325864d0aca367c14d419d8752079a08cc027033a0664450850509f604642e18b74833b009c3fd887f1c02228401387bd003a1fec0e7815f0bfe0464453887e823303f4221819d095204620f3c02710fe0664450850509f62dd40138b82833b007403680270ff6073c0cc88a10952110c07e878504da06743284199804e0074438879901fa11740cc84af02721ef416180310ff50666013845d03320f7c1f2851d0886007407e81ff064a01b419782c303cd0cbe013885f027204841b0825f000907fe2d5844303cf009c3fd81cf03fe009c0ce419988ba110c00e802709a206640f385ff0b320e5c19783250b56057a197c4af09461ef464788aa864b28dc66141e789a203f41928027033200742f6844310e21e64315864b0ca216ac13687fb039e239c5da8bed040a178c0f181e711c21a8c595874b016a184c3de8599095e0e5c3c2432588ba110c00e802701fa048442f82c30ff6073c0ce81ff908a19420cec5ff02bd0076013879901fa13440ce88a103fe040c213812110be06643a2887f088607dc1ca82c30caa22ac3fd826d039e279405580b510621ef4169820b005e00720ffc027033a) (ReplayFast.packedGroup 6 0xc74232845312c2095c0ea8b74839b19443268443087a07e441e41c7850e030c2558b7108ee141c0b088490eee01ba0a0c08b00ce01040a0840f105d050622e8287116220c443c85c5063218d417e84d280cf0104045809d00ce030c2558ae517ba00ec6308bab0ed2050409d80b104e606540c4819d0cca2ca4012419d906e1dc448c419589e213d2033c08b00820274033882f175600ec09d80db0eda206c058827302be2344006818982de0cac1af415f81f601bc24c8ae70a0a08d2058c4df06b9019e5d58c61007631fc5c589d314a2108440f8b6506350106045809d10b6018c020850117ba13bc031875d0f5a0652023c16f18f90106033885b011602740238041038e0a8c05885570bfe057c08140b1915602c443f84af0886114c09d81cd039e09e4105802f033a06220e6c5bd039302641be82fd0ae502c62278d6910e21e641c189cf0976277c05880b9025a163c0e486a50e4e137c1ad8285040610dc1db4041850e010412f8c6d08f901060208c1f0bfe137c5514041839a1c5c14383a900c622ac227835d06ca05f418f8799050e339456a847d0d6e148402081e91119073612b81cd13a5095e38b887e839b0a1c71088ab039a2dc442041b988720c1a023c85b013a13bc0eb82a3037212bc221845304ae19f42e285e1063a16f42ff8413194616640238073072e0f0c203878e84af040c27f85c50cf906e62778a3d0efa218c5ee81958cf219940dc41898206150403784ff080a0c32033c08b013a019c12f84a5031220c41a0855708fa09a465184f68313097c42d84ef103e28f4410867d108617142f081890545019e045885b013a065412b88311052009c1a08d3306ba0c7c23c847d0bfe148438f8c3708460e5c4e9816b095e009c2be892d064a019c22f425790b620a412b82a3081f009c4184257889e20841c18b0f13be04b44e9419590b613bc12b89690329095e27784af147a20820cac85b09de28f440f882913be19f4410884306f6171415181890886114c29085bd186e104c1cb86088313110c22983dd082616f2045c81d0116217c013885d151a1c5a044cc230886056c0d582fd0112036420883e71af60ad4207408b83121eac04e819510b6095c045815d84be125424e8961035a0f9c27d815d0aee024c0d541ad8822155a045c257013a06243d5819510b62f7429481ad0952110c611857302b60bf40d5808b01b210440818d7b00da0f0a06cc4bf01b106b604e81890f56065442d825710ae14a4427853d035a12ec00a41ad88ca0bf418e81ad057a02f229ec84f08ee02ac4e4816b17fd14a628284fb07ce104400a851f882211942b284be84af02740c4885d0ba61eac0ca881d1162083646e85ea832b13bc05a89e510ae097c42687750c2e213c2518a4f10ba279442b884d0eea185c4278443000a05ac5134189903a062406184ab08ee20740c4819509a214144b1820d10ba104412b844308a62f7425f425790ae0754427420d9992174c2c2820c832b030c047879b0a0a06541f34189813a216c277884d0eea14f4294885713ca02c44ef838317ba213c0c484af10ba110c28f84530ae6095c651452984be12942bb8ca30a52104c2ab453d813a216c277884d0eea14f442b89e50162277c1bd838317ba213c257818910ba03f422184530b7a104c081806d0c11114e03884528a7b216c294813b0aad14a604e881d10ba33244a3841f0bd5033612f85570aee033423e4195832a155a28fc4af14c9027626c809d0a3e14a413c8bdd0a02018c42d81290a7a009c41880c506f2301443f453d8a52027428f8bdd0a02018c2968317116222f2296ca8d105d14a62948d1510bd14a65ee851f89960ba413088310a3b207c6fb80251035140637287bc89fb018c13087a6897b15f42bb844908ca12f212bc2fd082612fc2de82b515e5027604e82570ff60c5c3f142578a0202741b082570a3a13f442d451d8a3a12bc22181990af914760138e0284af14040e780e90a3a0c5c417825710391476280809d0a372a3445e4501813a0ba427cc261106113de12f80050aae108c2ff871e84af0a1c12b409d813a2f7426cc01b0fc5027604e885b08eb12ac23a822706f6136463f882e89b312ac23a812906c213e204ec09d04c21f8a04ec36109ee02741f9c4af088615f400280fd08ca0c742de8413008e1364039409d84c20272076c863004a20e206cc2a707cd027669d85cd0bbe14042c381d10392207c3b6882101b21fb41f98b0f013a03b2280cac9104113de130845d0546174c26dc8dd1731133e3b488388997098440e44c984d20d3c03944bd80e612661a684bc891b03f42b9448383b6012c07e846b89323122229c46507b910ae1b981b383660a5a199c2ab074e0cca213c54908f106562ff88d108bd047e28384ab10f22c24189830107ce0bf42678577032a047a205c1eb1a2507fe0ff857c87db11b423283ec87bf15e407e8650868711e409dc5ff02750cce081865308920cca02ac5d109de19e411f83e10cc619840be816f00aa246219dc31f08f90a964f688208367119423e41838f4e035c245414f863e287c29085770af21274255844910521e9c1a188231035020e0a781b310621db440f83df10420e6469883c10d1a182c3078521030626240418383104e12ac1af881d034e28fc2bb41b3829e1f8c4b580270675)))) (q (q (q (ReplayFast.packedGroup 6 0x9400e8027000e00a46d1844f1ad2207c67287631612206c158832111162e441af8919024a19bc4ba40298e2e20a2012c00110b6018c00e8029004a14044d085f500aa097c25180630a0217843ae87ad00ee001c22188f90ae501de2f0806311861bfc0a189f080ab0004012885b0052143c03185010bc21d743d6841d07c22eac1e686bd07b2051437c8b010ef201dc4798241039608aa012c02910b60074012824305aa332c08d82be804b007402a84a504be00044d08025000e05dc0ce80ed023a0a641ee40258002268400e824305aa00940b98168804b1df443180250dfe05ba0b9c4ef18a505a61b080bf07ed0156000801d00aa090c16a811b01ce21fc257804b07ee32840b58ca313e2001c22184130981039e1c18d9a80ab000400e81fb02d2001c12180e713421df4431805501ba05be148883882d31784031828104860b540eb8361017e0fdc4d0877d1025050e54583290fed039e221845318be130403681028117040c1d3865280b3039c65c40298002007402c802910b6018c280875d0f5a097c0fd808b000e08c43d4819d0aae11f403a85ff02060c7c2cd81ed09fa0d7c0b7877880530074000805910b600a4252825f0286001c0b9855702ee104c0818073005610920a1c25f09f220c454182d50676050c43f804b073e06740b441438f3221c41c189fb0582171c2ea87310ec633941af816f0d8500a602c84a504be216c0fd8143000e0a8408e8177033a00a42778a3d0efa08c441c402984be12941b080290aee134451e4177834a314208ec443091a2482014c007035a129412f81fb06c200a408e8577033a1df42478493046234320a1c85b0ba609f4024408b80c61d743d685010dfe13f202cc05910b6018c3ae87ad0a0213f427786ff147a19f400385f50b8a076a02cc85b00b222ac0a18007011605ce15084af08860724490414389f221c43cc883115060b540a1825700961da40b4c84916e213cc14a414399ca1d8c2278d69070627ec71082c10b8e050c1af408b811621fa08ec36107e5022e25d8459077a03ec1be405983f601242778a3d00b2075c003839d0efa08c42674059809213bc5208007054228f433e88210b8a2482024c2610a3900a6150836100b2011466240018002022c024802710f2233c248801d0092009c003800110f2171428381b902d21eac045884d0eea213c014881d10ae184415889f9063e0bc4043c2b101ae121c2458657023a162453e83ad0756013c1418177010d01260dc800102d21eac045801d03f6217c0ea885d02ba05cc25485ab08860764611857308ca06ac024846b07090766045850509f6080a0eac5e1109a210c63f89af032a19f41bd86590b160b142688d2303961bbc42b850d04ee29dc40881ee837334540dc417390ae035c42783a3097605cc236831f17de0b341cc81df11a905ce290846505fa122c3c1839902e506e604581b590be1784046c2631039000600e885b036a009c003881d011a00020dac08b02d21eac42d885f0bc2158c000881c811b05a43d580b50116175c2c483891766009c0ea884f011a215c06b844f14f62794077852107ea13440b585b30d0206e42bc408d84be128c2ab847d04d2023417f81b50aed023612f80b5176613440468b2b144e16cc22f8177119a294a000c317011605a43d5885b03aa213c42f85e103b2000442b420380122bcc208864a8003178446e8a7b106a148423e831f069a0d3c4fc80730cb2000422285a683b3097c25181d9033a237441a41d9800231aa0eac9a110be20742db80b5062d05a60b4801d039b12ac258881c838f24ec62141b18762187a066c02704be1294066855708fa142c13481b511c607620cec25f0aae132423e4173874e040c0378d2915e505a642d801d011605cc42f8027000e175c4fd884f095e207449782ff02c6215c0ce81b10d0215cc2008169060d06c6046857108be00520cec44f009612bc2908c37090e0e5c0658cb90ada2efa0b1c25f0aae11f413481b506a2058c65c4173803a022c42687750ce205cc2778745109e210c257804b10ba16ac2218453189213043c182eb08220c3449041739342213c020881c8117022c06fc85f011f1c5c40e408b8996007440e8a830116037c3d5817310ba0574047884f0952022622181db01fa02242b9408f87520e8c42b84bb01ae17ac15889f9011e29da0b9c5d30419037e00e809d83f6248c621408f863e077c2368bb911a9022e40e885b099613bc00e808b10ba023c427844303b60e7407e82bd056a1eac57980b505fa27942b984a310ad023e2778383011e05cc3d5408f89de0e0c4ef884d0eea03a44fd846708de0b042f685cd0bbe196c05c84630eae1cc40d880de8117216c26582d9109a210a020c1fb06c202fc49183f6803b136404e808b003a023c020819d120a14020cec50102f21da438b81dd06bd023e04e808b003a0104047814197ba1da2047c195007631845d5808f02f227841b2827303120c840ce408f8f5a019e01287a8808301042808831004e2f6441740418312065401d8c6117561e9c40f876d12320ca44f0401d80820504061808f003a141c43c83590b8a0c641bd81cf0b190076045804100ce05040e388bd039a071c45e801d1092077415889bd0c3d00762558ddb003a126465184bc839b04ec061808f09560df42ab88ab039a) (ReplayFast.packedGroup 6 0x6a418f88ab13f2140402c80fb10fe22ac4508799036100660068830801f0034000802505a220c2006c01f004a0004006800705560ccc00c800f1a0230541b98071082601a40d0831508da097c2b5856d0ca21714049822d08da14842c4837b00b602644f4847301d502662c4837b1082199423980a080b71ea4332805a81270aac328846d05fa02da007c001004a0034003801f001e17841688019033e207c40d85890cca0ac4444867b030a0fc425c871d08f217fc100400f80020dbc119800105560b44007846d0126248422180990af1003e000833305a20b5c290800f00d2208441483990305016e3da87af0db20872007c46500020ccc03682d1055601cc224800f00b6024c25482ac8127208425d882880b716f43298247041e025a007c44905fa0aac2be80fd0a3e1954107800f00b60f9a00cc2ab06660bcc17b809305ea340460a8413003211b2049c2f705e60b5c17a833308fa00663d3876d0a42097c41480d71316060c243885b0732195c0638820801b007c01280010126003408f8019015211f40d3816b0ba6097c4d78a410b16198c332866109e2072c0e988370ee21ea41f288408153007c012800106e609b414b846508da17fc10440198ef604f2006c0930ba60bcc00c81b306e6069c64281a90f4e09240ce8a41016226bc0ca881f1052137432c86570cc21cc4176858b001a29dc376868480330bcc04985d305ae36e417a87a718a626bc63f88f30eb61db432c86570032072c35280ad019e325405440938366068417b8aa101ca0dca00fc025000215240d480d9003e17840498007089223e42bc409381da007c2f080d9000215241a3831f004a067c0848093094a128c24e80eb0ac626843d7401f81da03640008549035200941a58297068e046c22483df0af210443bd8161003d046e000834702360092049c8f90125047e0fd8a6301a9046e003877b02a903b606c80010a9206a4012834b052e0d1c076800708920f7c2bc84cd0822124c1f340ed86120552072c2d101c903660008549035200941a58297068e0c7c290825f05fa0ff407680d90bc2042400383330892151c328811f024a046c33b41258bc21eb43ae87a90f6a1ebc33282b107320944677848508ae1d242c183e707d223cc0e988e1044a0b9208fc2971466103402e4109833e04244d7811b8cb219944fc88408213178413e80eb01f626ec3d440fb835203ea06cc0010a9200941fe82fd06960d1c3bd815501b2001a07dc4ab0051036622480d881db00041a38309154203962f088dd103503364f68088814333c444c40698826151a014c2d700d1009600080290142009406687fa804b009401480a10ff621c43cc852104be22ac06ecbed039e035c5a383690916121c0f081e908aa239c2c780a7157e062a066c47d10e20c7c1a38549109201d415889f9115629e416481d11c0e032c24a88a0817b128c4d140b7897e02f2014c00101421fec2808029016e22f409d83ed05a620c2014c0a10a021fec01280010696152405b88bd023204ec014829b0892181c255865110fe042445040b7804a028454687fa8143028426c402986960a6c01440a197ba0096000802503cd022622f847880ab08cc455402580021dec01287e2808f141450c4029834e0d2c0148548804b00040238025068620ba012c34b0a920a4c0d48024808f174c46e8034805311240bb825f03fd0096417813b08920a9c25f83df05fa2b9a00fc85b003b251c40d4009893a0022006c0d70326286a004c25f092a03942bb4001803a00040128009004e21e400385c5001a007c01488850dc900a601380070a0e12ac14089f102d62b1c2be401f90f20c4c180811f0dca0f9c0bc82fd0a9d0036013800700aa0ba2004c001008e03a4012801d001a02240508179016e057445580d7003e12a42d58443001201b41e4802f01e5007e45580b710fe12ec00f84df06b5007e136801f005102de4f880068143009402380e9001a20c409480c5078e0a4405040898002011c006883104c205e403bc35f0ed20772006c001008e009422e801d00ee1784044817913e200341d48db905110026221810309fe130400484650ae50036003817906ca09b4138827f13c2070c5bc8c8d063e08fc006886308c227b40144089804a000400e807708ba178433b866312d232346dc82cb178901de0748077075212a402480b10112001a058cc7f06ea210a03bc0e903f601240bc89e103860d945bc8329064201dc3b48839106e1bfc00388d902ba00e453a4077809205e45bc80e903f6207c41086ff000e23640ae8039181e20a2023c0770f7a000400e80b1048602dc2f0875d0f5a19f40ca8677047e0e8426e866102fa011a05bc1fb0eba037459040b1800201dc3de875d0f5a00740fd87a701621bfc2a840b18eba23bc3d48665135e08c203bc077004a12ac00e82d501862c3423b810d02c2328c2b38441002901de1218831000201dc012801d03f6207c3b686ff000e08c4058881b1042057c0ca802b0ad220a44fb8bab18c227b40f68990816312ac241407788ea0092014c0fb02060e9c03780b6804b007401280290002009c0038055983e17fc14080b080530074012800110b6018c372802904be155c23e82690bfe11fc02a839f033a01cc0b1842505aa0e5c2cc8aa880ab2c240664029804a0ba438b800110b6)) (q (ReplayFast.packedGroup 6 0x178444b4065836a009202dc0250002016c03780651a861ef2032c0891a860192044cd430f4d01be01285d7011a217a02dc001004a175c002805b048601bc043c58b038a25ba037c24300de23144c2406f8bae016202dc85f103a298c570402580b60004012806f03021c5c5848077940a206a033c0010056019c21a8cb7141101be174802480cf12cc5fa405b811e009202ac6fb0a56262a012c02500aa016c4188001030e01da02dc055004a0004002805b107609843b681fb04622e62024c42d187e13b4319402580aa000401284f90f021024418402580aa0014000805b00ce01bc01285df0b9a07ec024818106ca23a412784e91816318c5bd828e804b00943d38ce700c90096673802480e3139426a866107c61622037c1fb00de17342ef804909d206044f388e911ee33f4631824f02a60a3a037cce704c2136a033c85b049a01642e685df1aaa09842708a9b0302279c2b08c630ea5016e02a805b000101963d688ef00cd009613080251041016e315879104c2051c5cc405998ca216a02ac00110be20741308a13009b1da441a4025818212b444a40199aca0ee2004c18113ce09c413f87450b120c0c1c489090ac2054c122400589b20014000800900322a34012818713d500960e78775109a009442d881d16ee05ec3088ae90d0213446b185b300de239c2c785e3009a2bd405980ad192e32a409a823b06f1009642e884d0eea073c40e8b77016a278c5c484e30b1e213c42b83890c220964026810300de009400a843507cd01360bd8af50265007e0e780b50b1e0e2427189e302f62c1c58282590a310066004800500020064047806310b61c5c41782b3189e1a0402682e8803300240008b3f003100260008009003e367400283170012007c13c800113ce007c0e78009000a0004126848900aa20bc34087a70bba030429d4055849a117430a4025820607dc6b5401f800a1c5c002801f10b6002400082e9004a20bc1598c4f0d020136288804d15cd009659d8000803f001438b845d0012093400040098f56006440e800910b6030c002841f0eea2a345f6853b169a1a043088d63056201bc46881e9040a041c19a82c68013001400080090032107c271881d109a1dd45da85ed17da239c2f1861105620adc0a8835511c100660478004801f202c34040099a2a001626c8001000a217c0048d9d00120014418800110be1e0466f4009800a002442f8001030e27ac27c400d807a034c07940098012006c3f18009801a002400287bd1062000400781810f0227ac204400f818609840e78ddb08ba01bc2898c4c800b003c006800117ba1da400c84e9000900665ee8260800b25143b888370009003e0068001001e036c40d400f801e13a44748a0d032a30c4630897f03120ca40c6400f97ba37da006c1f510be00043f38a13103a050441a400980020024006885b001e00643f487650ff617442708261083a06044748a0d0ac2318c1b28c0b0652021448c40198422216c00c879910e204ec00f8279039e2fb410281e508f2005418f85211bf20d8c56c872b157a296c61a8558803f216c09d826109d6242200cc85b09c22f7420e8a9b141a09840c08561147a318c6188aec801f0004004800d10b6003c3f487650ff6174437f8bfb06ed003e006885b050e319c3cc8719001e175c60f81cf1bb609644cc8bd100c9003e42d800f063e07746fb8ccd08f9003e42d88710f320a1c5b481811bee21241588a8505be0b22006c85b03ea1f9c42f894717ba17aa004c001049a2072002cc31049500060008005004e003400c80070616009418782f91036175c004816b06d60dc411988290562162c06b8a77038a077c049400980320034000842b0002001400f802501d2141c004830b05f2206c18f800e803f0004002800d003200942158027000e0c3c2eb82f906160c7c2a4801f04be216c4fd80bd1041009600c800d000a009c00086e5034e009425588790a0e15f4200857708ca097c02c8029089900960008019000a1b9400681a708560014000800d00321b94188830b0692009406482ee804b0004002800d0032009c185834b0dca001c0d3830f00b2216c2eb8d3a80330014000830b0fc60c2c18780270a5900360028027000200340fd800705a20b5c372801906220be41b3836f01aa08cc01288790a0e20a46e680550a4211b42bc85bf025d01563b6881f0bae021c14f8820804b0004002836704660be400681fb0622035416b86e505a2055c00f882910b60ac419a80d7089e262c5c883f4803f206c007cdcd105100360028001001a0c2c16d400d801e11f40028001001e11e41b682fd08ca069c00c800d0112105449680730d020f9c206843f012e04042be4019800a0c3c000400f86ce0002006c34117ce02ea002c001004a00340078019003e2c9402d87bd00aa035c038846d000a05ac64283710826099c00385d70b160714049c7d901e5001606b807108da17fc1b9826d0556001c2eb8637084600142bc84d1191e2284254850509f621fc0668b7480e31484232829706e605ac2b3856b131603bc62388a080b7069c215401f800200340f34019801e0004012800d063e0d1c2a4884905622c9400c877b003e097c02d87bd0592032c06784951142064405e8069914221c43cc887f120e0f3c564405b808a1294167401f8a920d2c1a388490562) (ReplayFast.packedGroup 6 0x216c3008237001e1eac0bd8175157e246405681110261003e04e881c800f0004004801300b60094002881d001e018c0038103074e0ee400a81670f06022c694844b00d62aba007c0090002009402d8013109e096c42f806f0b8a01643d58c1b001d01be004802500b6004c42780590002096c42f87ab1836216c0bd881d0f5616241bf837b0b16072c3088da5109a0ac40378897015603d4077803913fa10a45a4406f8c2221343ba82bb08f613446b185c317e616cc23c831f04d50166002800903f6016442d881d1246071a02cc0090026213c3ba805b004a149400040138012016c01280050002004c30f83a9109a1dd40fd806500b21eaa032c5d702f6162c0e58589118e0a7403283ef07ae2022032c3b515bd016640e884d0eea24bc02c85d709c6162c0e281cb0b120ed466e84688027002400280130f56019400381030772028c00a831f02ce01cc1a68265106a16b415884c680cb0024000805b004a018c004802500b60ea400987ab00022074002800700ca216c308817b03f60ac403b8857093e29640ef806f037e16ac10b8213005e1e0c079841b01961e4a037c2bb00dd01de5d382b102f621343ba80d71b9a304c53b80d101e610a405981eb11f61a7c027807d00fe1c2403b84d709ce0e3c1ed407782f61dd409a855b09860b841ed82410bc632a2037c5ab1416358c33f85c308f2005432681670f0501960028009004a016c1d48013000207ec3d580b509c605ec4268775171224c41c4838d01ea2ecc2f68469160a196c02186a30e62072c0f5890080871ad439e80430a7201fc2ad40138c3e002402d80250002004c031c25b10bd004e02d8001000a00240098007002e216c27181fb1246018c42b806f00ca161c4ef4065800a001c0098001004a016c0048775109a07ec4918611002e216c031885700de1714340804b0b56173c2f182b109c617b44f289df01720dec032843b092e12d4470822303d606ea031c1fb1246012c2d5806300ee05640ad847c80ef1e0c091806b027d01be2c581c507a60afa031c1fb1246012c253810b125203843cb401783f6248c02580070186168c2568c2719422d3403b401380122072007c00f10b5002602d8025000227bc004800100b600940c08005000e005c031806f00260e9c08180870b8a178c2f085cf0f3221c44f3826d04e209fc32788e90846157c0ba81531231021e0c089e704e209fc02988e91b72339c18f87990f7a0cac23685210aba157c26b895f0a4609641c3808c80df21fc41d87ae80c7001400380170012000402d8025030201bc00980630efa17d43d7836506be171422e82390d020a2c268870d193d01be002800700b600940fd83b9063e0c0a031c0130bea117403140178012000400b805b004a0604002806f01220e9c08180870b8a178c2f085cf0f3221c41b2826d0c9e257c2118174810f001400b8093010e216a049c05b000211740128181002e00240378c650add0246009808984b621fa037c61f002628146cb40098002016c01289ef00110166452885a8013000400b805b004a06040028009012201642f0808880b301641d4818100de02261d4808880b3117402c813881230004002802500b6005c00480070752060404b885b09c6024c2f185e10f3215841b2835f0656024204bc04b05aa16ac06185a3095a328431484030f06048c17d821900d6111c6d483b3027e2672049c04b000e16ac0c084e30126187a048c27104fe0912004c0070b560ea40c081fb0122002442d861f00c60d942e2826d189e1a04326851101fd018e0c0858b06ca0d7c0e9823704e209fc03184d109ce008c2c4838f06f61c2423d86c10156052c098406383020d7c2c581cb03a608dc09a8137004636e40a5809b060900260c0806309c61d741b2856104da108c32a85c5001102462d582d50096024442d80c30b4612b4613847719421e0c6b981228123012c16a85ab09c602442f185cf0c3e138c0118a9b0ac228e4211837b00c9024602585ab01221e0c04981030772059c00a40938b120dec2b0842300c9024652f83f8811b072c1d789fd01e501ee20d847c80ef0e140914065879614241e2401992fa04fa00bc05b004a00044f782430002016c0128181000a07ec00380170f4e1db440f890306060c7c1dc801304e2070c16e4017800a001c000805b03020064002881f0eda001c000824d08ba016c0128181002602441af8365009616ac194832b04da09fc61786c30d621c343aa8017038a074c11c82150b12077c1c7859b07a2184a00bc0130302162c2c785e30476029c1c784d7002e04da02dc05b00ca3452038c8fb1445019602d83170002019402d8ae30f4e061c03b406580b60c5c40e805b062e000402d8025000a07ec1268489018201942f8821f0f122082032c05b0002093424480c10d0217bc2f4847b07260304256816d1af5016e012800100ca016c038807b0f790226197835e80f720c40c3835f05220772038c5e100f601c41d4805908ba01be2f0806e80e301c4062807112d2320c5e2407190b626842fa406f91e619dc33e81d300e1016e002802504860224452806500de0004002802500b6001c12180890522212443f863100260e8c28a81df052902260378005004a0194121885b017e022443f8ccb05aa0cc4148854a81130b54073406f800a009412180bf05aa))) (q (q (ReplayFast.packedGroup 6 0x6c01284e31536007c00c401b800a00dc0038105006e0094003803909c6000400382f30616006c424879910e200ba01cc2d305560c2c3cc852503f900de000845d024200dc4a5885e803302d4498838d003100de000845d0242009400380370c2100be5e783d50bda2ed40174037800219ac22e8121109a1dd45e783d516620f6c1c6802f81ee17da012c005004900a648d850313010096003830900020204003831710bd001e0008007105e009c4a58830800f00044a58006802b16ec1a240098e361aac087865d0d92027c05280ee800f00543d380010c3e207c3b680090006001c3f181cf114e08a2003c001010220744178831001200543d3817b1966207c3b681fb004a162c12c80070bc632bc17c881b066e0ac41a240258002000c040881d1062002400a87a702f632cc40f876d0396074c00c82f9103619ac4c082b10f0d00660bd84e3016a1ae2003c00101022074418881f0b160964003828b0bc62ec200ac0e90002187c00180150fc600460e781e9138226dc2c78127040e0e6c13d80111a3100560008081103a20bc30f881f0eda002401f866b066e0ac42fb82551a5e246c5cb89c305ce2d542dd81df0b2e045420c8821157e3832009ccbb000100260028001106202042e5881c800f0aac000861f004e162c56482590b8a178c41085350b56195432684230bfe34ac2ac40059296000600280070ef600240098001000a001c17a8a131035004e0098005000e1dea009c831000a001c1874009800e2a8400240078c3e001400080070026002400a825b0a3600543cc87bd10e200644248347068500660bd8bf1056200da00ac1cf11e607a446881cf0f321ef447382050b9e041c17b8ba7109100260098009000e001400080150be200643c885d70f321ef4438817b00ca162c2168da50396014c1798c3f02ea0a74319863d0da62124300822f192e24640a982e2803300141848008802b0c2412d817f0612012412d87fb05560b44438879902f6005407580290b8a178c2e7801910fe369401284d109ae00bc2c781cb047a0f3c64b80ad026100be3cc837b08f602ac077874f019e06bc55f40259b4a173c2f1817b180236942c7840b004900a615582d104b621c43cc817b0b1616240e281cb03a60dec016887f00a60094268847b015603bc07a80cf00720112012c17b17e6009435285ff005201d42178549008500b62d5821b005e337407a4015974e138c05a82b9005a11bc028858b03960052024c30904b61ef2022c6a50051010e4e8846c80530ac453e8b48804b0ac4100859b0b3209ac1d68c2a803316ac3268655082604fc01783bf077630f407a4013800a0c2c004c00500020024009400f994a1672004c0050012073c546882f0b1e073c62e800f1041002600280070002172c3b6881f0f4e05ec00485f10bae012403240098002001c00285cb0f4e006401485e30b8a1f8c155817b103e2e9c01688270a6e00242d588211b4a00940e5840a805b05ec2718c1b171202d4498819101ea0e3405380428033001400c802985f2206a00cc0050002001c2e5876d103e1e9c2c4858b0396074c5d38015104e14dc1bd87e3055605ec00c882100a6009433f80670bb90096158881f0eda313c3408ae709a216cc5f98c9704d604d40278112803316ac004867f0bba11ec68280ab093e28d2004c64d189e002200ac17b09c60ae405a8389032204cc4ff804f04420972004c41115cd001e0028001000e002400a8019039e0094479879906120bcc42481e91822149415888ab10b6128452c4025839e23cc43f40198012006c00280150012001c00083090112096c3cc852501d6030c469825b0e9d0056002830b001300140008009002720c412d8a6f05ee206a004c007000a0004004862b0bae00b4410842d151a162c3f180bb038a18f413682130436077c02289f70a92004c4144009800e000400481fb03f220844178e0111ce04ec41385c50a6e0252004c005000e0d5c00085f1062220843f1892f0eda14944138019002a001429b805d00120aac2a4834906d6011401482af027e11c432240198a6e001c2508d5f11d5005600282d700120d2c2a4836b008a1d62004c8fd1362126c23c40078012175c4738006801300240028001002a001c185800f04b622f2003c0070036002200ac3090009002600380090bae094a004c009000a20bc007c13b039e162c2e284790696152414d83fe80131f8c003c3a9000a00040fd8007001217c40078015003227540e2825b12de228200cc5d709c6162c12d81cb03a61e644388589119a17b41c48d3f0d461c44361817100aa149c1cd86e6802b0c2c002400f80020014003800f04b620c2009c00505ae11e423e85ff0836166c14b81df00c1003e002800103f600242f885d7000e012c17c881b0562003c41384ad0026071400a806d0b120dec1e184230c6617fc21381a30051005600282d7002a01840e08936802b0aa414b854900f5004e0fd800913aa17c2007c81f0eda175c271858b0396074c2c48ced076a17b41c48d0711c10026002804b05ae0aac2d5813f037a104c313864c800f012c16b81fb0336001c2f8831100120c244188c67104d0026060868e800f0aac2d5801906e500160008005004a016c0048013000e187c427842d0bae21343ba858b038a072c029858913f60a74319863d0da6) (ReplayFast.packedGroup 6 0x448c87cf10c9002e000800f147e001c002800f00021cec00b80030ed22eac0058afb13c220dc3b887ce8017002c20b8477000e001400780010e76005c00185eb003231840ca8bab109a1dd40558b071672246200cc3390c1e0f0200bc001103a207c3b68c98801f00140008081103a001400080810013217c0018716800b00040028a3f00060024255877b034e00042bb82f50a420522006c0031541002600180090ef61e9a004c0030ef6000400182f5002e206a003c0010012001c006800f0fcd0036004800d0009001e0048007001a0004001808101bd001e0048007095612c40068011800633fa003c0090002001c007cca70101001e007800510be0004280800700062c22002c0030009003e004800d994e0002004c4d90be2000c1508009095600342d5804b18be31241cb837b0702163c0e2800e801b00242558011001a37a400c801b0002197c414832d0105006600c801b8002207c4954019800200ac6a9852117c1003600681cd00130044000800d000617c4150873b00120ea422185ab0032008430f845d0035008642b8001104620d40018769103900662d584430752000c150845d12ee006400dc0010cbe2f7c19683c10bfe182c32785c50cea162443d84b707e20f8a00cc00108fe12a4001845d103a089c026865f066e0ac400c4009801a0044004861f00021cec22e8003003609843b480208037006c41440098012187a010ca49000f001c41a401b8002197c40e881f10420e644f6860b003609d433c401f90360c9c40e401b82f20004011835f032a31841b28b35010a379a00ac9bf103900362f88011001a0004001877b034e0b5c150801506e5006632e814d05ce1a3408a81170d89005632f867909a2053a006c5f100060a8400080110cbe00342548547023a17fc2908688801b17c4001877b0f4e000c3bd80011042003401584311052035c1cc82a509161a1c5f7400d800600040068829104600d2006c3a7093a00343118530802317c400080810a2e009c00181e6801b141421e886a80131274071400583ce0c3c001c0011296000c002861e800f208c1c88856800b001400085d71a49000e0028a8d000e000c0068005000200643fd887f0012228417988490cd60ac419b80110a0227e45678029115500460d385a28013006443f87fb10e21e640038003001a000404080050bae006c2808011074a007c45580d714f6002400a401f801a0004014817e80371174168862b034e01041fb80ab0e9e332c0f888ab13ca13440b2401597de0e5c3a140098a661a1c515833d0c6a0a0c56640078002020442f80070019000e00a80010102001400180090f3221c40db8ab080130024185800c803300340008081000f187c0038610801300040018081000a21343ba8008802f0e444118828802b2a34002400d8002020400688308023001400085d70c0a162c43d88cd0c6a18cc2c481cb05060fac2198a8100e21c9419f8020801b207417c881b000e187a004c1b70c3d001e0008337000a2b5c0004005800a002400380010102145c006830b1179003600080090102145c00380270022005408c87fb002e03ac00c832310fe00045f6837904f609bc01e81cf10e21e64040800d01a605ac078805f1156051406e86c3031e14bc52e812b025a029c1bf859107f5006600380090002020428b801701d6009c00a87fb039e004408c801910fe07e42c5858f06f217141bd826d0c9a348c2ff89ed1155006600380090002020428b801701d6005401387fb0232110c61181970536073c46885ff1512194200bc009004e00543fd81cf1596005c0088009004e00543fd80010102145c08c88710f32110c1ca81f717ca22ac29080dc802f002401380150ff6004443887990061005600480270002020428b8007002a03ac00b887f00220bcc184884910e21e646d2866b05620cdc4fc8e1713022d5417384c5019e1b3200bc009004e0004221854705860d4c25483b30b7e308c2b98d7b032e348c2404015801200040408517000e0c24008802705e6212422e80010cd6009c158833713f222ac2fe865d08a201a422185470332128c2ff86910ae5004600480010102145c0038501034e0b4c00880eb0956030c023810d1bde0464303839306b100460008009004e020428b80070a02004408c860710fe0e0c70887fa8023000401382f3109219ac00b802705e62124158801111e222aa008c0570c0e00ac013887f03f60aac01982d3034e12942be85770892150c03982650706163c0e280f9057d002600280090002020442e88bd0616001a004c0050032009400380110012005400d861f039e05ec000802319662fc42c7837517da239c2c785e30e360f8c5be89cb03c631ba004c011000e006401280090029005e0f9874e80130aac168817b0002000c5bc8cb3061621c417988490cd617dc1128ccb005a21fc0298008802b0004040885f003200940088007000205ec65980030eea213400086110cd60ac419b89810bee19745aa80cf044a116c36483db0e360e2c3544011800e005400b861f0002000c008801b86161fea00bc00700320004040885b10be1cec000800310ae12846254015800e006442d8015061600043de80030c6222aa00ac0010102001c00c885b004a217c39d8611002e213c00080530eea213465782b1066e17dc00a8b968033)) (q (ReplayFast.packedGroup 3 0xd7a005c00d0006132a004c0010102217a003c00100062c0c3b4881e800b00040048005024220740018007154100260058007800a216c00380030ef60024003800305ea0072004c011000f00040028121103a00040028121001200040028b4b10b50016002845d00060004007800704c237dc4ca8a291756207c2ef801f002a0a3450f400b80060982003c001000a002c255873b000e29240004007800e0004002800b09561cec3ba849d10ae12a4427803d015e361401e800113da27dc6e9860b03c60e1c55f837f150e14bc447400b8002003c0038005001628fc0008c39103a26540ca85cd177a00ec630881f0eda) (q (ReplayFast.packedGroup 1 0x240f3885e8013001c0098004800f001c00182e90002003400489950002003400485df0b9a187c32f80050006002c130876d065a270c671873100f2) (ReplayFast.packedGroup 0 0xc0008081000e32ec002400380160024001808e8017000c18780098006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2292668 : (runProg 6 (evenMask 217) (s2292668,get4 s2292668 0) p2292668).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h27 h28 h30 h44 h50 h52 h58 h59 h60 h64 h66 h73 h94 h113 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u49 := (R u113 Z2488 113)
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u113 Z2932 113) 121)
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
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
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2292668 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4001,(R u1 Z5 1),(R u1 Z5 1)⟩,Z976,(R u101 Z1934 101),Z2807⟩,⟨⟨(R u7 Z342 7),Z4113,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1197,Z2183,(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨Z592,(R u94 Z1534 94),Z2361,Z3550⟩,⟨Z774,Z1725,(R u121 (R u113 Z2529 113) 121),Z3918⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4022 u26 26),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1027,(R u101 (R u71 Z2000 71) 101),Z2841⟩,⟨⟨(R u1 Z398 1),Z4138,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1221,Z2253,Z3318⟩,⟨(R (R Z647 u69 69) u73 73),(R u27 Z1554 27),Z2382,Z3670⟩,⟨Z800,Z1799,Z2639,Z3939⟩⟩,⟨⟨⟨Z163,Z4057,Z163,Z163⟩,(R (R Z1100 u30 30) u150 150),Z2053,Z2888⟩,⟨⟨Z479,Z4167,Z479,Z479⟩,(R u27 Z1353 27),(R u37 Z2290 37),Z3382⟩,⟨(R u7 Z707 7),Z1577,Z2414,Z3754⟩,⟨(R u113 (R u65 Z853 65) 113),Z1865,(R u113 (R u101 Z2732 101) 113),Z3960⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4078,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u71 Z1163 71),Z2124,(R u57 Z3110 57)⟩,⟨Z526,Z1461,Z2341,Z3469⟩,⟨(R u71 Z746 71),(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3897⟩,⟨(R u27 Z919 27),(R u101 Z1895 101),(R u50 Z2771 50),Z3980⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4006,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R (R Z995 u28 28) u52 52) u148 148),(R u101 Z1939 101),Z2815⟩,⟨⟨(R u71 Z362 71),Z4118,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1201,(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z596,(R u94 Z1538 94),Z2368,Z3632⟩,⟨Z778,(R u50 Z1729 50),(R (R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58) u178 178),Z3923⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4026 u26 26),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1047 u5 5),Z2025,Z2855⟩,⟨⟨(R Z410 u137 137),Z4143,(R Z410 u137 137),(R Z410 u137 137)⟩,Z1225,Z2260,Z3323⟩,⟨Z659,(R u27 Z1558 27),Z2388,Z3692⟩,⟨Z804,Z1818,Z2683,Z3944⟩⟩,⟨⟨⟨Z186,Z4063,Z186,Z186⟩,Z1129,Z2057,Z2901⟩,⟨(R (R Z491 u66 66) u73 73),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R u101 Z2304 101),Z3388⟩,⟨(R u7 Z716 7),Z1588,Z2427,Z3818⟩,⟨(R u50 Z868 50),Z1869,Z2755,Z3965⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4087,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u71 Z1175 71),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u57 Z3117 57)⟩,⟨Z546,(R (R Z1471 u30 30) u157 157),Z2345,Z3495⟩,⟨Z754,(R u94 Z1634 94),Z2466,Z3901⟩,⟨(R u27 Z926 27),Z1905,Z2781,Z3985⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4010,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1017,Z1958,Z2829⟩,⟨⟨(R u71 Z368 71),Z4128,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1209,(R (R Z2217 u105 105) u123 123),(R (R Z3237 u59 59) u191 191)⟩,⟨Z600,(R u94 Z1542 94),Z2372,Z3644⟩,⟨Z788,Z1749,(R (R (R u50 (R Z2566 u49 49) 50) u58 58) u178 178),Z3929⟩⟩,⟨⟨⟨Z155,(R Z4032 u26 26),Z155,Z155⟩,Z1079,Z2031,Z2869⟩,⟨⟨Z447,Z4149,Z447,Z447⟩,(R u57 (R u27 Z1248 27) 57),(R Z2270 u124 124),Z3328⟩,⟨(R (R Z673 u30 30) u142 142),Z1563,Z2395,Z3703⟩,⟨(R u1 Z814 1),(R (R (R Z1839 u44 44) u52 52) u164 164),(R (R Z2697 u114 114) u124 124),Z3949⟩⟩,⟨⟨⟨Z264,Z4068,Z264,Z264⟩,(R u7 Z1139 7),(R u57 Z2070 57),(R Z2909 u128 128)⟩,⟨Z497,Z1431,Z2329,Z3417⟩,⟨(R u7 Z723 7),(R Z1600 u91 91),Z2435,Z3823⟩,⟨(R u50 Z880 50),(R u37 Z1876 37),Z2762,Z3970⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4099,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1184,Z2156,Z3158⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R (R Z1499 u89 89) u125 125),Z2349,Z3505⟩,⟨Z762,(R u94 Z1646 94),Z2476,Z3907⟩,⟨Z944,(R u37 Z1910 37),Z2794,Z3990⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4016,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1021,(R u37 (R u7 Z1974 7) 37),Z2834⟩,⟨⟨(R u1 Z389 1),Z4132,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1215,(R Z2221 u123 123),(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨(R Z621 u5 5),(R u94 Z1546 94),Z2378,Z3663⟩,⟨Z795,Z1773,(R (R (R (R Z2615 u49 49) u52 52) u59 59) u179 179),Z3935⟩⟩,⟨⟨⟨Z159,Z4053,Z159,Z159⟩,Z1089,Z2048,(R (R Z2883 u64 64) u184 184)⟩,⟨⟨Z458,Z4160,Z458,Z458⟩,(R u57 Z1254 57),(R u37 Z2281 37),Z3359⟩,⟨(R u94 Z681 94),Z1568,Z2408,Z3745⟩,⟨(R u1 Z828 1),Z1845,(R u37 Z2714 37),Z3955⟩⟩,⟨⟨⟨Z287,Z4072,Z287,Z287⟩,(R u7 Z1148 7),(R u57 Z2083 57),(R u57 Z2925 57)⟩,⟨(R u27 Z505 27),(R (R Z1442 u91 91) u124 124),Z2335,Z3430⟩,⟨(R u71 Z739 71),Z1614,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3866⟩,⟨Z892,(R u37 (R Z1888 u5 5) 37),Z2767,Z3975⟩⟩,⟨⟨⟨(R u7 Z338 7),Z4107,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1193,(R (R Z2167 u105 105) u122 122),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z574,(R u94 Z1530 94),Z2355,Z3524⟩,⟨Z770,(R u37 (R u1 Z1677 1) 37),(R Z2485 u128 128),Z3911⟩,⟨(R Z969 u91 91),(R u37 Z1914 37),(R Z2802 u114 114),Z3995⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4002,(R u1 Z6 1),(R u1 Z6 1)⟩,Z982,(R u101 Z1936 101),Z2808⟩,⟨⟨(R u7 Z343 7),Z4114,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1198,Z2188,Z3211⟩,⟨Z593,(R u94 Z1535 94),Z2362,Z3551⟩,⟨Z775,(R u50 Z1726 50),(R u121 (R u113 Z2532 113) 121),Z3919⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4023 u26 26),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1028,Z2011,Z2843⟩,⟨⟨(R u1 Z401 1),Z4139,(R u1 Z401 1),(R u1 Z401 1)⟩,Z1222,Z2254,Z3319⟩,⟨Z652,Z1555,Z2383,Z3689⟩,⟨Z801,(R Z1813 u97 97),(R Z2645 u123 123),Z3940⟩⟩,⟨⟨⟨Z164,Z4058,Z164,Z164⟩,(R (R Z1102 u30 30) u150 150),Z2054,Z2889⟩,⟨Z482,(R u27 Z1355 27),(R u37 Z2291 37),Z3384⟩,⟨(R u7 Z710 7),Z1581,Z2415,Z3756⟩,⟨(R u113 (R u65 Z856 65) 113),Z1866,(R u113 (R u101 Z2738 101) 113),Z3961⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4079,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u71 Z1165 71),Z2126,(R u57 Z3111 57)⟩,⟨(R (R Z540 u73 73) u91 91),(R (R Z1468 u30 30) u157 157),Z2342,Z3470⟩,⟨(R u71 Z748 71),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2462,Z3898⟩,⟨Z921,(R u101 Z1896 101),(R u50 Z2772 50),(R Z3981 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),Z4007,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97)⟩,(R (R (R Z996 u28 28) u52 52) u148 148),(R u101 Z1940 101),Z2817⟩,⟨⟨(R u71 Z365 71),Z4122,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1202,(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z597,(R u94 Z1539 94),Z2369,Z3633⟩,⟨Z779,(R u50 Z1731 50),(R (R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58) u178 178),Z3924⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4027 u26 26),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1049 u5 5),Z2026,Z2859⟩,⟨⟨Z440,Z4145,Z440,Z440⟩,Z1226,Z2262,Z3324⟩,⟨Z663,(R u27 Z1559 27),Z2389,Z3696⟩,⟨Z805,Z1819,Z2692,Z3945⟩⟩,⟨⟨⟨Z187,Z4064,Z187,Z187⟩,(R u7 Z1132 7),Z2059,(R Z2906 u128 128)⟩,⟨Z493,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R u101 Z2311 101),Z3390⟩,⟨(R u7 Z719 7),Z1589,Z2430,Z3820⟩,⟨(R u50 Z871 50),Z1870,Z2757,Z3966⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4089,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1177,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u57 Z3118 57)⟩,⟨Z547,(R (R Z1472 u30 30) u157 157),Z2346,Z3496⟩,⟨Z758,(R u94 Z1635 94),Z2468,Z3902⟩,⟨(R u27 Z932 27),(R u37 Z1906 37),Z2783,Z3987⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4012,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1018,(R u37 (R u7 Z1962 7) 37),Z2830⟩,⟨⟨(R u71 Z369 71),Z4129,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1210,(R Z2218 u105 105),Z3257⟩,⟨Z602,(R u94 Z1543 94),Z2373,Z3645⟩,⟨Z790,(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),Z3930⟩⟩,⟨⟨⟨Z156,(R Z4033 u26 26),Z156,Z156⟩,Z1080,Z2033,(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨Z451,Z4151,Z451,Z451⟩,(R u57 (R u27 Z1250 27) 57),(R Z2274 u124 124),Z3351⟩,⟨(R (R Z675 u30 30) u142 142),(R u27 Z1564 27),Z2401,Z3706⟩,⟨(R u1 Z817 1),(R (R (R Z1842 u44 44) u52 52) u164 164),Z2700,Z3951⟩⟩,⟨⟨⟨Z267,Z4069,Z267,Z267⟩,(R u7 Z1143 7),(R u57 Z2074 57),(R Z2910 u128 128)⟩,⟨(R u27 Z499 27),Z1432,Z2330,Z3424⟩,⟨(R u7 Z725 7),(R Z1601 u91 91),Z2439,Z3824⟩,⟨(R u50 Z883 50),(R u37 Z1882 37),(R u50 Z2764 50),Z3971⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4101,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1187,(R (R Z2164 u105 105) u122 122),Z3166⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R u94 Z1527 94),Z2351,Z3506⟩,⟨Z764,(R Z1657 u128 128),(R Z2482 u128 128),Z3908⟩,⟨Z947,(R u37 Z1911 37),Z2795,Z3991⟩⟩⟩,⟨⟨⟨⟨(R Z61 u130 130),(R Z4018 u26 26),(R Z61 u130 130),(R Z61 u130 130)⟩,Z1022,(R u101 (R u71 Z1988 71) 101),Z2836⟩,⟨⟨(R u1 Z392 1),Z4133,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1217,(R (R Z2222 u105 105) u123 123),(R (R Z3262 u123 123) u128 128)⟩,⟨(R Z625 u5 5),(R u94 Z1547 94),Z2379,Z3665⟩,⟨Z796,Z1787,(R (R (R (R Z2616 u49 49) u52 52) u59 59) u179 179),Z3936⟩⟩,⟨⟨⟨Z160,Z4054,Z160,Z160⟩,Z1092,Z2049,(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨(R Z461 u26 26),Z4161,(R Z461 u26 26),(R Z461 u26 26)⟩,(R u94 Z1326 94),(R u37 Z2284 37),Z3372⟩,⟨(R u94 Z688 94),Z1569,Z2409,Z3746⟩,⟨(R (R Z833 u49 49) u145 145),Z1857,(R u37 Z2716 37),Z3956⟩⟩,⟨⟨⟨Z289,Z4074,Z289,Z289⟩,(R u7 Z1149 7),Z2086,(R u57 Z2928 57)⟩,⟨(R u27 Z509 27),(R (R Z1444 u91 91) u124 124),Z2336,Z3443⟩,⟨(R u71 Z740 71),(R (R (R Z1627 u28 28) u30 30) u160 160),(R (R Z2457 u44 44) u176 176),Z3868⟩,⟨Z895,(R u101 Z1889 101),Z2768,Z3976⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4109,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1194,(R (R Z2168 u105 105) u122 122),(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨Z578,(R u94 Z1531 94),Z2356,Z3525⟩,⟨Z771,Z1712,(R Z2486 u128 128),Z3913⟩,⟨Z970,(R Z1931 u166 166),(R Z2804 u114 114),Z3997⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4003,(R u1 Z15 1),(R u1 Z15 1)⟩,(R (R (R Z992 u28 28) u52 52) u148 148),(R u101 Z1937 101),Z2811⟩,⟨⟨(R u7 Z344 7),Z4115,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1199,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3225⟩,⟨Z594,(R u94 Z1536 94),Z2366,Z3608⟩,⟨Z776,Z1727,(R (R u113 (R Z2537 u97 97) 113) u114 114),Z3921⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4024 u26 26),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1032,Z2022,Z2847⟩,⟨⟨(R u1 Z402 1),Z4140,(R u1 Z402 1),(R u1 Z402 1)⟩,Z1223,Z2256,Z3321⟩,⟨Z653,Z1556,Z2385,Z3690⟩,⟨Z802,(R Z1814 u97 97),Z2679,Z3941⟩⟩,⟨⟨⟨Z184,Z4060,Z184,Z184⟩,(R u94 Z1104 94),Z2055,Z2897⟩,⟨Z485,(R u27 Z1358 27),(R u37 Z2294 37),Z3385⟩,⟨(R u7 Z713 7),Z1582,Z2418,Z3757⟩,⟨Z864,Z1867,Z2753,(R Z3962 u26 26)⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4082,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u71 Z1172 71),Z2135,(R u57 Z3112 57)⟩,⟨(R Z544 u91 91),(R (R Z1469 u30 30) u157 157),Z2343,Z3472⟩,⟨(R u71 Z749 71),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2463,Z3899⟩,⟨(R u27 Z922 27),(R u101 Z1901 101),Z2773,Z3983⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4008,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1004,(R u101 Z1941 101),Z2819⟩,⟨⟨(R u71 Z366 71),Z4124,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1203,Z2203,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z598,(R u94 Z1540 94),Z2370,Z3635⟩,⟨Z780,(R u50 Z1732 50),(R (R (R u50 (R Z2564 u49 49) 50) u52 52) u178 178),Z3925⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4029 u26 26),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1076,Z2028,Z2862⟩,⟨⟨Z441,Z4146,Z441,Z441⟩,Z1227,Z2264,Z3325⟩,⟨Z665,(R u27 Z1560 27),Z2392,Z3699⟩,⟨Z808,Z1822,(R (R Z2694 u114 114) u124 124),Z3946⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4065,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u7 Z1135 7),Z2060,(R Z2907 u128 128)⟩,⟨Z494,(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R u101 Z2317 101),Z3413⟩,⟨(R u7 Z720 7),Z1594,Z2432,Z3821⟩,⟨Z876,(R u37 Z1874 37),(R u50 Z2758 50),Z3968⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4093,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1182,(R (R Z2142 u58 58) u170 170),(R u57 Z3123 57)⟩,⟨Z557,(R Z1473 u157 157),Z2347,Z3500⟩,⟨Z759,(R u94 Z1643 94),Z2470,(R Z3903 u26 26)⟩,⟨(R u27 Z935 27),(R u37 Z1907 37),Z2788,Z3988⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4013,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1019,(R u37 (R u7 Z1971 7) 37),Z2832⟩,⟨⟨(R u71 Z370 71),Z4130,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1212,(R (R Z2219 u105 105) u123 123),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨Z605,(R u94 Z1544 94),Z2374,Z3651⟩,⟨Z791,(R (R (R Z1763 u66 66) u97 97) u114 114),Z2594,Z3931⟩⟩,⟨⟨⟨Z157,Z4050,Z157,Z157⟩,Z1083,Z2034,(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨Z453,Z4152,Z453,Z453⟩,(R u57 (R u27 Z1251 27) 57),Z2276,Z3352⟩,⟨(R (R Z676 u30 30) u142 142),(R u27 Z1565 27),Z2404,Z3742⟩,⟨(R u1 Z819 1),(R (R (R Z1843 u44 44) u52 52) u164 164),(R u37 Z2703 37),Z3952⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4070,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u7 Z1145 7),(R u57 Z2076 57),(R Z2911 u128 128)⟩,⟨Z500,Z1434,Z2332,Z3425⟩,⟨(R u71 Z733 71),(R Z1602 u91 91),Z2444,Z3825⟩,⟨(R Z885 u26 26),(R u37 Z1883 37),(R u50 Z2765 50),Z3972⟩⟩,⟨⟨⟨Z334,Z4105,Z334,Z334⟩,Z1189,(R Z2165 u105 105),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R u94 Z1528 94),Z2353,Z3519⟩,⟨Z768,(R u37 (R u1 Z1666 1) 37),Z2483,Z3909⟩,⟨(R Z964 u91 91),(R u37 Z1912 37),Z2799,Z3992⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4019 u26 26),Z88,Z88⟩,Z1023,(R u101 (R u71 Z1997 71) 101),Z2837⟩,⟨⟨(R u1 Z395 1),Z4135,(R u1 Z395 1),(R u1 Z395 1)⟩,Z1219,Z2250,(R (R Z3263 u123 123) u125 125)⟩,⟨Z635,(R u94 Z1551 94),Z2380,Z3666⟩,⟨Z797,Z1788,(R (R (R (R Z2618 u49 49) u52 52) u59 59) u179 179),Z3937⟩⟩,⟨⟨⟨Z161,Z4055,Z161,Z161⟩,Z1095,Z2051,(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨⟨(R Z465 u26 26),Z4163,(R Z465 u26 26),(R Z465 u26 26)⟩,(R u94 Z1331 94),(R u37 Z2285 37),Z3373⟩,⟨(R u94 Z690 94),(R u27 Z1571 27),Z2411,Z3752⟩,⟨(R u65 Z840 65),Z1860,(R (R Z2722 u49 49) u181 181),Z3958⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4075,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R u71 Z1158 71),Z2117,(R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u185 185)⟩,⟨(R u27 Z512 27),(R (R Z1445 u91 91) u124 124),Z2339,Z3446⟩,⟨(R u71 Z742 71),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3895⟩,⟨Z901,(R u101 Z1891 101),Z2769,Z3978⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4110,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1195,(R Z2169 u122 122),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z581,(R u94 Z1532 94),Z2358,Z3545⟩,⟨Z772,Z1723,(R Z2487 u128 128),Z3915⟩,⟨Z971,(R u101 Z1932 101),(R Z2805 u114 114),Z3998⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4005,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R (R (R Z994 u28 28) u52 52) u148 148),(R u101 Z1938 101),Z2813⟩,⟨⟨(R Z360 u136 136),Z4116,(R Z360 u136 136),(R Z360 u136 136)⟩,Z1200,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3231⟩,⟨Z595,(R u94 Z1537 94),Z2367,Z3613⟩,⟨Z777,(R u50 Z1728 50),(R u50 Z2560 50),Z3922⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4025 u26 26),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1046 u5 5),Z2023,Z2850⟩,⟨⟨(R u1 Z405 1),Z4142,(R u1 Z405 1),(R u1 Z405 1)⟩,Z1224,Z2258,Z3322⟩,⟨Z656,Z1557,Z2386,Z3691⟩,⟨Z803,(R Z1817 u97 97),Z2680,(R Z3942 u26 26)⟩⟩,⟨⟨⟨Z185,Z4061,Z185,Z185⟩,(R u94 Z1122 94),Z2056,Z2898⟩,⟨(R (R Z487 u66 66) u73 73),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R Z2299 u173 173),Z3386⟩,⟨(R u7 Z714 7),Z1583,Z2420,Z3816⟩,⟨Z865,Z1868,(R u50 Z2754 50),Z3964⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4085,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u71 Z1174 71),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u57 Z3116 57)⟩,⟨(R (R Z545 u73 73) u91 91),(R (R Z1470 u30 30) u157 157),Z2344,Z3491⟩,⟨(R u71 Z751 71),(R u94 Z1633 94),Z2465,Z3900⟩,⟨Z924,(R u101 (R (R Z1904 u69 69) u97 97) 101),Z2777,Z3984⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4009,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1016,Z1957,Z2824⟩,⟨⟨(R u71 Z367 71),Z4125,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1205,Z2214,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z599,(R u94 Z1541 94),Z2371,Z3639⟩,⟨Z782,Z1734,(R (R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58) u178 178),Z3926⟩⟩,⟨⟨⟨Z141,(R Z4030 u26 26),Z141,Z141⟩,Z1077,Z2029,Z2863⟩,⟨⟨Z444,Z4148,Z444,Z444⟩,Z1228,Z2267,Z3327⟩,⟨Z667,Z1562,Z2394,Z3701⟩,⟨Z811,Z1831,(R (R Z2695 u114 114) u124 124),Z3948⟩⟩,⟨⟨⟨Z261,Z4067,Z261,Z261⟩,(R u7 Z1137 7),(R u57 Z2067 57),Z2908⟩,⟨(R u27 Z496 27),(R (R (R u27 Z1367 27) u59 59) u155 155),(R (R Z2325 u105 105) u125 125),Z3415⟩,⟨(R u7 Z722 7),Z1595,Z2434,Z3822⟩,⟨(R u50 Z877 50),(R u37 Z1875 37),(R u50 Z2760 50),Z3969⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4095,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1183,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u57 Z3124 57)⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R u94 Z1476 94),Z2348,Z3501⟩,⟨Z761,(R u94 Z1644 94),Z2472,(R Z3904 u26 26)⟩,⟨Z940,(R u37 Z1908 37),Z2793,Z3989⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4015,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1020,(R u37 (R u7 Z1973 7) 37),Z2833⟩,⟨⟨Z386,Z4131,Z386,Z386⟩,Z1213,(R (R Z2220 u105 105) u123 123),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨Z609,(R u94 Z1545 94),Z2377,Z3661⟩,⟨Z794,Z1765,Z2613,Z3932⟩⟩,⟨⟨⟨Z158,Z4051,Z158,Z158⟩,Z1088,Z2035,(R (R Z2882 u52 52) u184 184)⟩,⟨⟨Z455,Z4158,Z455,Z455⟩,(R u57 Z1253 57),(R u37 Z2278 37),Z3353⟩,⟨(R (R Z678 u30 30) u142 142),(R u27 Z1566 27),Z2406,Z3743⟩,⟨(R u1 Z823 1),(R (R (R Z1844 u44 44) u52 52) u164 164),(R u37 Z2710 37),Z3953⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4071,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u7 Z1146 7),(R u57 Z2080 57),(R u57 Z2924 57)⟩,⟨(R u27 Z503 27),Z1437,Z2333,Z3427⟩,⟨(R u71 Z736 71),Z1606,Z2450,Z3854⟩,⟨Z891,(R u37 Z1885 37),(R u50 Z2766 50),Z3973⟩⟩,⟨⟨⟨(R u7 Z336 7),Z4106,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1191,(R (R Z2166 u105 105) u122 122),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z573,(R u94 Z1529 94),Z2354,Z3522⟩,⟨Z769,(R u37 (R u1 Z1672 1) 37),(R Z2484 u128 128),Z3910⟩,⟨(R Z968 u91 91),(R u37 Z1913 37),(R Z2801 u114 114),Z3994⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4020 u26 26),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1025,(R u101 (R u71 Z1999 71) 101),Z2839⟩,⟨⟨(R u1 Z396 1),Z4136,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1220,Z2251,Z3317⟩,⟨(R (R Z646 u69 69) u73 73),Z1553,Z2381,Z3668⟩,⟨Z799,Z1791,(R u113 Z2632 113),Z3938⟩⟩,⟨⟨⟨Z162,Z4056,Z162,Z162⟩,(R (R Z1098 u30 30) u150 150),Z2052,Z2886⟩,⟨⟨Z478,Z4164,Z478,Z478⟩,(R (R Z1338 u89 89) u122 122),(R u37 Z2287 37),Z3380⟩,⟨(R u94 Z694 94),(R u27 Z1572 27),Z2412,Z3753⟩,⟨(R u113 (R u65 Z847 65) 113),Z1862,(R u101 Z2729 101),Z3959⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4077,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u71 Z1161 71),Z2122,(R u57 Z3106 57)⟩,⟨Z515,Z1447,Z2340,Z3449⟩,⟨(R u71 Z745 71),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3896⟩,⟨Z917,(R u101 Z1892 101),(R u50 Z2770 50),Z3979⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4112,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1196,Z2170,(R u94 Z3204 94)⟩,⟨Z587,(R u94 Z1533 94),Z2359,Z3548⟩,⟨Z773,(R u50 Z1724 50),(R u121 (R u113 Z2525 113) 121),Z3916⟩,⟨Z973,(R u101 Z1933 101),Z2806,(R Z3999 u26 26)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2292668 ok2292668)
