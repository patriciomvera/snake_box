import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2320383 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 126459138850916) (lf 286725) (lf 286725)) (lf 170427993702422) (lf 135255904018630) (lf 3514795)) (node (lf 46730922074117) (lf 581699) (lf 1974385) (lf 1597447)) (node (lf 35736342749209) (lf 1712335) (lf 9408965512754617893054) (lf 13087604776)) (node (lf 10994736874783114616866) (lf 53332555816989) (lf 3522861) (lf 138550948364346))) (node (node (lf 1630343) (lf 136901614297257) (lf 1925227) (lf 3211631)) (node (lf 30238650343447) (lf 97926681115943859833552900) (lf 1007667) (lf 16107233392)) (node (lf 2886000675) (lf 132505178546321) (lf 3195139) (lf 13087637548)) (node (lf 16040583343) (lf 121510733455517) (lf 3440955) (lf 1695939))) (node (node (lf 9887797112474236461060) (lf 9224227824150620029082) (lf 62129722662989) (lf 3187075)) (node (lf 1261025489527685128) (lf 57729796874249) (lf 16711884985) (lf 10201194520)) (node (lf 88255274378863047984037892) (lf 1531274456545656852) (lf 3162383) (lf 109963242962996)) (node (lf 132503030849709) (lf 53332690051153) (lf 3424585) (lf 17047249022))) (node (node (lf 14027071633) (lf 106115691405495) (lf 139104127590605) (lf 10200743943)) (node (lf 51129505521685) (lf 1925315) (lf 16846119099) (lf 13087506460)) (node (lf 26940786663461) (lf 136904298930389) (lf 3244315) (lf 116560447045686)) (node (lf 12282405043) (lf 13134550210374361710628) (lf 3490133) (lf 2031695)))) (node (node (node (node (lf 4630585349) (lf 139653278580836) (lf 4630585349) (lf 4630585349)) (lf 7010591510958326464662) (lf 1108016365720617126) (lf 3424613)) (node (lf 46732801187861) (lf 1630403) (lf 62129856716849) (lf 13422878792)) (node (lf 53328528777241) (lf 1712209) (lf 17114800321) (lf 123156577386536)) (node (lf 1417261) (lf 68725987057749) (lf 3424565) (lf 109964048269376))) (node (node (lf 40134925950981) (lf 136901614280873) (lf 7181459499) (lf 3408241)) (node (lf 3691241495) (lf 954875284611965122) (lf 1666398938913718322) (lf 16912539772)) (node (lf 29140078338083) (lf 5704933395) (lf 3293443) (lf 123156845821996)) (node (lf 62125695688745) (lf 9298167940976811278492) (lf 3408193) (lf 15033983072))) (node (node (lf 1302673) (lf 139100906021045) (lf 62129722466349) (lf 3416479)) (node (lf 119309428007061) (lf 12101532530700077006856) (lf 8389615723) (lf 126454038577176)) (node (lf 30239724216359) (lf 121510330671253) (lf 3293455) (lf 125356405981236)) (node (lf 132503030833297) (lf 1585320401457348640) (lf 3195211) (lf 125357748158536))) (node (node (lf 1812111379) (lf 140200551866551) (lf 1957999) (lf 11274616839)) (node (lf 2214846487) (lf 6241755205) (lf 208915598884956) (lf 123155772080156)) (node (lf 10920940892388331929636) (lf 136904298930377) (lf 3178789) (lf 131953610063926)) (node (lf 169328347856932) (lf 1933541) (lf 3424599) (lf 125358553464916)))) (node (node (node (node (lf 1105927) (lf 139653412798566) (lf 1105927) (lf 1105927)) (lf 9076653869361651826838) (lf 57731273498665) (lf 3359079)) (node (lf 117108525703317) (lf 55530505183301) (lf 13577312605488510795824) (lf 14228185172)) (node (lf 35736342700049) (lf 62127843418129) (lf 16980582593) (lf 16644374568)) (node (lf 3288719403) (lf 68725987057693) (lf 3359031) (lf 126456722931776))) (node (node (lf 40134926082057) (lf 136901614182553) (lf 16040943787) (lf 3506545)) (node (lf 100066162565254) (lf 6912811079) (lf 2056403) (lf 92369177608216)) (node (lf 29139809902597) (lf 1744981) (lf 3449251) (lf 16644407340)) (node (lf 35737416605713) (lf 6510338079) (lf 3522881) (lf 15436636262))) (node (node (lf 927837191354318982) (lf 106115557138605) (lf 110016382146554406048989228) (lf 3539325)) (node (lf 7969822190145161576596) (lf 972888033719779464) (lf 8523833435) (lf 139648178307096)) (node (lf 88859811084653856798556166) (lf 990909030104334484) (lf 3375385) (lf 138550545711156)) (node (lf 3691421747) (lf 7181475939) (lf 3342667) (lf 138551887888456))) (node (node (lf 46730922074131) (lf 175926222913568) (lf 62129856897071) (lf 12080021511)) (node (lf 6375596055) (lf 14832738501) (lf 16980353213) (lf 16644276252)) (node (lf 101166882300070) (lf 1008925627771322520) (lf 3375401) (lf 105565599039546)) (node (lf 169328347742228) (lf 1892455) (lf 3277149) (lf 138552693194836)))) (node (node (node (node (lf 581639) (lf 16913465468) (lf 581639) (lf 581639)) (lf 101717107974297) (lf 62129454227529) (lf 3506535)) (node (lf 116558702772373) (lf 55531042086981) (lf 16175194289) (lf 15301927012)) (node (lf 88521223381137) (lf 62128917192721) (lf 1144052859925168320) (lf 100067101294636)) (node (lf 11879702695) (lf 105180088500219139439820828) (lf 3506487) (lf 139650862661696))) (node (node (lf 110511187435657) (lf 1414197357163462698) (lf 62129722712109) (lf 3424627)) (node (lf 18143619768329) (lf 1646665) (lf 16712130791) (lf 102264782405656)) (node (lf 55528894341157) (lf 1531274456545771588) (lf 3383707) (lf 102266661453876)) (node (lf 62125695639569) (lf 8523603999) (lf 3227975) (lf 2031811))) (node (node (lf 5435957257) (lf 139100905906333) (lf 139104127639725) (lf 3441023)) (node (lf 10404368998033204142098) (lf 876635) (lf 16980599003) (lf 100066027552796)) (node (lf 819750800968704134) (lf 188022797254678) (lf 3490073) (lf 12214362166)) (node (lf 3959873587) (lf 1876069) (lf 3375445) (lf 15033172047))) (node (node (lf 15944596496389) (lf 175926222913568) (lf 69826438291503) (lf 12482723847)) (node (lf 12819095703) (lf 663631) (lf 210015244730478) (lf 98967321215016)) (node (lf 101166882300040) (lf 14967070875) (lf 3195179) (lf 13893058618)) (node (lf 103366241173652) (lf 13208364209916567371846) (lf 3408225) (lf 131956428636256))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 131956697071716) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1396146124410372118) (lf 135255904018598) (lf 3539297)) (node (lf 46732801155093) (lf 680003) (lf 62129856946257) (lf 1105987)) (node (lf 53328528793625) (lf 1695943) (lf 17114833145) (lf 109962437656616)) (node (lf 102816082665643) (lf 68725718605909) (lf 3178801) (lf 139650460008506))) (node (node (lf 1122313) (lf 136901614297241) (lf 7449976939) (lf 3285391)) (node (lf 2080579607) (lf 117111747322053) (lf 811091) (lf 2031623)) (node (lf 6644129827) (lf 8855446076609906966672) (lf 3227907) (lf 109962706092076)) (node (lf 1450033) (lf 123709890928797) (lf 3522875) (lf 14227767363))) (node (node (lf 95118293082253) (lf 9224227823600260169882) (lf 62129722662957) (lf 3219847)) (node (lf 1261025489527668744) (lf 12101532530700077023300) (lf 136905708208312) (lf 116558433779736)) (node (lf 1368103) (lf 117112149942421) (lf 3211535) (lf 12080242740)) (node (lf 132503030849705) (lf 53332690051105) (lf 3457353) (lf 13422420040))) (node (node (lf 14027202705) (lf 140200686117047) (lf 139104127590573) (lf 10201653272)) (node (lf 8117288054694580748428) (lf 1053962173398220994) (lf 2072701) (lf 109961632350236)) (node (lf 22542605918217) (lf 136903762026697) (lf 3277083) (lf 123157516910646)) (node (lf 12550840499) (lf 13134568224772871192612) (lf 3539285) (lf 16912449615)))) (node (node (node (node (lf 1409392645) (lf 131956831289446) (lf 1409392645) (lf 1409392645)) (lf 9076653869361651925158) (lf 1108016365720617126) (lf 3457381)) (node (lf 46732801122309) (lf 1728707) (lf 62129722695729) (lf 1105999)) (node (lf 35736342732817) (lf 62127843418185) (lf 17114603713) (lf 125355600674856)) (node (lf 59926672416805) (lf 53332555767837) (lf 3473717) (lf 116561118134336))) (node (node (lf 22541666230281) (lf 136901614280857) (lf 109412288176133265261609002) (lf 3441009)) (node (lf 84022336846697872777953286) (lf 1026932878649893058) (lf 2056439) (lf 17046683655)) (node (lf 55528894275619) (lf 745555) (lf 3326211) (lf 125355869110316)) (node (lf 62126769446959) (lf 6510338139) (lf 3440961) (lf 15301640259))) (node (node (lf 1433745) (lf 103916399599773) (lf 68726792429645) (lf 3441021)) (node (lf 119309428072601) (lf 119310502125765) (lf 8389615707) (lf 131951596797976)) (node (lf 56628540153895) (lf 990910679573217476) (lf 3326223) (lf 126455917625396)) (node (lf 132503030800529) (lf 1585320401457250336) (lf 3244363) (lf 126457259802696))) (node (node (lf 1812127763) (lf 140200551866543) (lf 62129856929895) (lf 11275395112)) (node (lf 6375612447) (lf 7315497029) (lf 208915598770268) (lf 125354795368476)) (node (lf 10920940888539839889416) (lf 136904298930329) (lf 3309861) (lf 16644489270)) (node (lf 169328347856916) (lf 1876164) (lf 3473751) (lf 126458065109076)))) (node (node (node (node (lf 73735) (lf 16644964464) (lf 73735) (lf 73735)) (lf 9076653868811560468630) (lf 62129454243913) (lf 3408231)) (node (lf 117110136316053) (lf 55531042054213) (lf 13577312605488242360368) (lf 15033171975)) (node (lf 53330676293657) (lf 62128917192777) (lf 16712081633) (lf 138549740404776)) (node (lf 3288719399) (lf 68725718556749) (lf 3408183) (lf 131954281152576))) (node (node (lf 79790579942186610048679940) (lf 7084382990303170461848) (lf 1941613) (lf 3539313)) (node (lf 1253401) (lf 98531217785703672605851654) (lf 1728691) (lf 94568200896536)) (node (lf 55528894308389) (lf 51132995624981) (lf 3482023) (lf 138550008840236)) (node (lf 62126769446957) (lf 69825498701855) (lf 3547567) (lf 16107044931))) (node (node (lf 1187857) (lf 103915996946589) (lf 139104396091627) (lf 3359103)) (node (lf 7969822186296669536392) (lf 972891882211819656) (lf 8523833403) (lf 92369446043676)) (node (lf 100617059377319) (lf 990910679573102740) (lf 3408153) (lf 139650057355316)) (node (lf 3959857203) (lf 6778806307) (lf 3178833) (lf 139651399532616))) (node (node (lf 29139004465171) (lf 21475369008) (lf 69826572574767) (lf 12080701492)) (node (lf 10805829783) (lf 15906480325) (lf 1139548160517701820) (lf 138548935098396)) (node (lf 96768366002312) (lf 6376104027) (lf 3408169) (lf 12482797626)) (node (lf 103366442524850) (lf 61029942616103) (lf 3211615) (lf 139652204838996)))) (node (node (node (node (lf 1122439) (lf 17047683198) (lf 1122439) (lf 1122439)) (lf 136901614297269) (lf 62129454227497) (lf 3539303)) (node (lf 1237015) (lf 55531042021381) (lf 16174948529) (lf 15435874311)) (node (lf 2617548835) (lf 101553901283135817486237712) (lf 1144050660901912768) (lf 102266124582956)) (node (lf 11745452199) (lf 105181121531399715726917660) (lf 3522871) (lf 13422362691))) (node (node (lf 110512261243017) (lf 1414197357163462682) (lf 68726792478821) (lf 3539315)) (node (lf 18143619751945) (lf 44535120453701) (lf 16712130743) (lf 10201096216)) (node (lf 55528357404677) (lf 1531274456545771540) (lf 3178761) (lf 105565196386356)) (node (lf 62126769446929) (lf 105785658228184424664121374) (lf 3342663) (lf 16912449603))) (node (node (lf 3288604689) (lf 9298023808194401697964) (lf 139104396091621) (lf 3473791)) (node (lf 102815008792731) (lf 12175328519692063703106) (lf 16980598971) (lf 102265050841116)) (node (lf 1035923583082487942) (lf 188021991850006) (lf 3522841) (lf 13087719478)) (node (lf 3691405347) (lf 59930162274341) (lf 3391829) (lf 15301640271))) (node (node (lf 29139004497941) (lf 175926222913568) (lf 110620845065368920025317422) (lf 12483354682)) (node (lf 14966579351) (lf 647239) (lf 210015244730462) (lf 100066832859176)) (node (lf 32438747504683) (lf 1810525) (lf 3309867) (lf 123157785346106)) (node (lf 103366442524820) (lf 13208364209916567371814) (lf 3440993) (lf 16644833376))))) (node (node (node (node (node (lf 1589382) (lf 16644866148) (lf 1589382) (lf 1589382)) (lf 170427993604118) (lf 130857387475110) (lf 3375461)) (node (lf 29139004465157) (lf 811075) (lf 62129856946225) (lf 1597575)) (node (lf 53330676293663) (lf 1827023) (lf 17114800369) (lf 11274936360)) (node (lf 129205167038635) (lf 68725718605853) (lf 3375413) (lf 12885450816))) (node (node (lf 22541666164741) (lf 136902151184565) (lf 7315742763) (lf 3342703)) (node (lf 3691192343) (lf 125908377215173) (lf 811059) (lf 2031751)) (node (lf 29139809902627) (lf 696403) (lf 3252619) (lf 11543371820)) (node (lf 35737416622125) (lf 139103053717661) (lf 3350935) (lf 14228676692))) (node (node (lf 9961593105864873607174) (lf 103916399665325) (lf 68727060930637) (lf 3375485)) (node (lf 119307280507029) (lf 12101532526851584983048) (lf 2056315) (lf 123155503644696)) (node (lf 30239321546787) (lf 121510599237829) (lf 3244303) (lf 116560312827956)) (node (lf 97318390276241) (lf 53332689952801) (lf 3490121) (lf 116561655005256))) (node (node (lf 7674638256168252833928) (lf 105015911309487) (lf 130307497500845) (lf 10469212167)) (node (lf 8117414157133615890572) (lf 5436448837) (lf 1711436586065690716) (lf 10469629980)) (node (lf 26940786663433) (lf 119311307448473) (lf 3326235) (lf 125356540198966)) (node (lf 12550856883) (lf 13134568226422339960868) (lf 3359063) (lf 17046683727)))) (node (node (node (node (lf 4630618117) (lf 16644882534) (lf 4630618117) (lf 4630618117)) (lf 9076653869361651925142) (lf 62129454243941) (lf 3506533)) (node (lf 83418980732527781374738436) (lf 1613893) (lf 13577312605488510992464) (lf 1695879)) (node (lf 53328528777233) (lf 62128917192781) (lf 16980582641) (lf 126455112319016)) (node (lf 11068532859376786243596) (lf 68725987057741) (lf 3506485) (lf 123158187999296))) (node (node (lf 40133852274697) (lf 136902151184553) (lf 16040960235) (lf 3457393)) (node (lf 100615985504407) (lf 1026937276964839618) (lf 2023635) (lf 17046757502)) (node (lf 29140078370853) (lf 679955) (lf 3350935) (lf 126455380754476)) (node (lf 35737416605737) (lf 69825498701915) (lf 3473729) (lf 15302418532))) (node (node (lf 1302663) (lf 139100906021037) (lf 68726792429613) (lf 3473789)) (node (lf 6789122479188201341064) (lf 972891882211819716) (lf 8389615675) (lf 16644243480)) (node (lf 56628540137507) (lf 990910679573217428) (lf 3178773) (lf 131953475846196)) (node (lf 8855301943827497320592) (lf 1585320401323032608) (lf 3260747) (lf 131954818023496))) (node (node (lf 1220629) (lf 140200551866527) (lf 69826572574827) (lf 11543085063)) (node (lf 2080595991) (lf 7315628109) (lf 16980484317) (lf 126454307012636)) (node (lf 10920940892388331929608) (lf 136903761928345) (lf 3227943) (lf 138550679928886)) (node (lf 1387137825643986964) (lf 15839568068) (lf 3490135) (lf 131955623329876)))) (node (node (node (node (lf 188423) (lf 138554572243056) (lf 188423) (lf 188423)) (lf 106115288719541) (lf 62129454243881) (lf 3424615)) (node (lf 117110136348821) (lf 46734143692805) (lf 13577312604388730732592) (lf 15033491552)) (node (lf 53330676293649) (lf 53331750363153) (lf 16712081601) (lf 139649252048936)) (node (lf 7449485359) (lf 68725718556701) (lf 3424567) (lf 16644571200))) (node (node (lf 79791760605864921497911300) (lf 9150449853405433594024) (lf 62129722712165) (lf 3359091)) (node (lf 18143619768341) (lf 927851487757353094) (lf 137455463973042) (lf 98966247473176)) (node (lf 55528088969221) (lf 46734814781461) (lf 3514795) (lf 139649520484396)) (node (lf 35737416572945) (lf 8523604059) (lf 3178821) (lf 16107724912))) (node (node (lf 2214731785) (lf 139100905971885) (lf 139104127639781) (lf 3383707)) (node (lf 7969822190145161576584) (lf 972891882211803272) (lf 17114833147) (lf 94568469331996)) (node (lf 127005338443943) (lf 6376022039) (lf 3424537) (lf 102266795671606)) (node (lf 3557187619) (lf 7181492323) (lf 3211601) (lf 14227767375))) (node (node (lf 46731190509587) (lf 21475368992) (lf 69826438324327) (lf 12214255623)) (node (lf 10671579287) (lf 13758931085) (lf 2089087) (lf 139648446742556)) (node (lf 101166412513416) (lf 6241869851) (lf 3424553) (lf 13087752250)) (node (lf 846777897163571348) (lf 61029808365607) (lf 3318163) (lf 125359358771296)))) (node (node (node (node (lf 1237127) (lf 139654889193596) (lf 1237127) (lf 1237127)) (lf 136902151184567) (lf 57731139051561) (lf 3359083)) (node (lf 30238247673875) (lf 97926090784102505085681668) (lf 1007715) (lf 15436144742)) (node (lf 2885984291) (lf 101553901350691461298487312) (lf 3162371) (lf 105564659515436)) (node (lf 16040452267) (lf 105181121517887267174711324) (lf 3359035) (lf 13423370312))) (node (node (lf 756688309946753158) (lf 11585104749883086422042) (lf 68726792478765) (lf 3252619)) (node (lf 1261025489527685140) (lf 44535120453641) (lf 17114783927) (lf 13087473688)) (node (lf 55528894275589) (lf 1531270608053633044) (lf 3326217) (lf 12080144436)) (node (lf 91882494582086001678942224) (lf 1008928926708908190) (lf 3375433) (lf 16913031292))) (node (node (lf 11879456905) (lf 9298023808194401632412) (lf 132507057823917) (lf 3506559)) (node (lf 120409073885339) (lf 1679555) (lf 17114816699) (lf 105563585773596)) (node (lf 1035927981531652230) (lf 188022797156374) (lf 3162395) (lf 109963377180726)) (node (lf 3691405331) (lf 13134568226422340206660) (lf 3424597) (lf 15435874383))) (node (node (lf 46731190542357) (lf 1597507) (lf 8855513644349823500462) (lf 12885426183)) (node (lf 1318945) (lf 778319) (lf 210015244632158) (lf 105564391079976)) (node (lf 58827831877675) (lf 53332555817045) (lf 3326251) (lf 125356808634426)) (node (lf 1499191) (lf 13208337187768711561254) (lf 3473761) (lf 138553498501216))))) (node (node (node (node (node (lf 2483101701) (lf 138553766936676) (lf 2483101701) (lf 2483101701)) (lf 105015777091751) (lf 135255433986214) (lf 3391845)) (node (lf 46731190509573) (lf 1614019) (lf 62129856913457) (lf 13422362631)) (node (lf 35736342732825) (lf 1958095) (lf 17114800353) (lf 116559507521576)) (node (lf 128654538801323) (lf 53332555767885) (lf 3391797) (lf 13087801408))) (node (node (lf 40133852209157) (lf 101716973658265) (lf 7449960491) (lf 3375473)) (node (lf 3691175955) (lf 125908377247941) (lf 679987) (lf 16912449543)) (node (lf 55528088969251) (lf 6107603027) (lf 3285391) (lf 116559775957036)) (node (lf 35737416622121) (lf 139103053652125) (lf 3375425) (lf 15033172035))) (node (node (lf 1187975) (lf 103916399665309) (lf 68727060930605) (lf 3391869)) (node (lf 119307280507017) (lf 12101532530700077023240) (lf 8523849851) (lf 125354526933016)) (node (lf 56627600613411) (lf 119311307415701) (lf 3260687) (lf 123157382692916)) (node (lf 132503030833321) (lf 1585320401457348688) (lf 3162443) (lf 123158724870216))) (node (node (lf 1543675923) (lf 105015911309471) (lf 139104127393965) (lf 10470088732)) (node (lf 2214846491) (lf 6241787981) (lf 208915598884972) (lf 116558702215196)) (node (lf 10920688686960707141640) (lf 136903762026649) (lf 3178785) (lf 126456051843126)) (node (lf 1482805) (lf 15839568068) (lf 3408215) (lf 123159530176596)))) (node (node (node (node (lf 2483200005) (lf 138553901154406) (lf 2483200005) (lf 2483200005)) (lf 9076626847213796245654) (lf 57731273498697) (lf 3539301)) (node (lf 99516339658901) (lf 46734412161093) (lf 13577312605488510992432) (lf 14227767303)) (node (lf 53330676293661) (lf 53331750395921) (lf 16980582625) (lf 131952670539816)) (node (lf 130304812916909) (lf 53332555702301) (lf 3522869) (lf 125357211287616))) (node (node (lf 40134926016521) (lf 136902151184537) (lf 15906726059) (lf 3482023)) (node (lf 86871620378758) (lf 1630279) (lf 2023603) (lf 85772107743256)) (node (lf 55528357437477) (lf 14698586323) (lf 3416479) (lf 131952938975276)) (node (lf 62125695672361) (lf 8523620447) (lf 3506497) (lf 15435874371))) (node (node (lf 1433735) (lf 139100906021021) (lf 68726792233005) (lf 3506557)) (node (lf 7969714099905612644488) (lf 936859236700815496) (lf 8523833451) (lf 138548666662936)) (node (lf 56628540203047) (lf 972894631594852500) (lf 3277079) (lf 16644472884)) (node (lf 1466419) (lf 6913040483) (lf 3293515) (lf 16644636744))) (node (node (lf 29138736029715) (lf 1581121) (lf 69826572574823) (lf 11543830572)) (node (lf 6375596059) (lf 14027432133) (lf 16980484285) (lf 131951865233436)) (node (lf 10920940892388331913224) (lf 1117015867454554312) (lf 3260711) (lf 139650191573046)) (node (lf 1387137825643986964) (lf 15839568068) (lf 3539287) (lf 16644735060)))) (node (node (node (node (lf 319495) (lf 139654083887216) (lf 319495) (lf 319495)) (lf 101717107974313) (lf 57731273269289) (lf 3457383)) (node (lf 98966516727957) (lf 55530236715013) (lf 16175194349) (lf 15301640199)) (node (lf 87046200935750735069642768) (lf 62127843385361) (lf 16711950529) (lf 98967589650476)) (node (lf 7449468967) (lf 68725718491165) (lf 3473719) (lf 138551351017536))) (node (node (lf 92919001391241) (lf 1531963) (lf 68727060930667) (lf 3391859)) (node (lf 13745439023113) (lf 1035941177349128326) (lf 17114800375) (lf 100065759117336)) (node (lf 29140078338053) (lf 51132995510293) (lf 3547567) (lf 100067638165556)) (node (lf 62126769446953) (lf 6376087583) (lf 3227973) (lf 2031683))) (node (node (lf 3288473609) (lf 139100905971869) (lf 130307900350637) (lf 3408255)) (node (lf 7969822190145161560200) (lf 745549) (lf 16980599019) (lf 98966515908636)) (node (lf 127005875314855) (lf 188022797254726) (lf 3473689) (lf 105565330604086)) (node (lf 3557187603) (lf 6913024035) (lf 3244369) (lf 14228774996))) (node (node (lf 46732801122323) (lf 175926222913568) (lf 69826438324271) (lf 12214919222)) (node (lf 14966579355) (lf 15906480269) (lf 1720444884832075870) (lf 94569274638376)) (node (lf 828759099802173576) (lf 6376087579) (lf 3457321) (lf 12482895930)) (node (lf 101167217918100) (lf 61029808136231) (lf 3375457) (lf 126458870415456)))) (node (node (node (lf 1368199) (lf 101717107875993) (lf 62129453998121) (lf 3309933)) (node (lf 1677910035) (lf 97926681079912863791333380) (lf 1007699) (lf 16107044871)) (node (lf 6644080675) (lf 123709085524113) (lf 3187075) (lf 11543273516)) (node (lf 16040452263) (lf 139103053766869) (lf 3391803) (lf 1597519))) (node (node (lf 900803498022609030) (lf 9224227824150620029098) (lf 68727060930661) (lf 3449251)) (node (lf 1261021641035644936) (lf 44535120437257) (lf 16577781943) (lf 109961363914776)) (node (lf 88253503491431971867082756) (lf 12544200348022960848916) (lf 3178765) (lf 13087703092)) (node (lf 97318524526761) (lf 1843297) (lf 3408201) (lf 17046683715))) (node (node (lf 14026940553) (lf 9298023808193998979228) (lf 139104396091565) (lf 3539327)) (node (lf 1286173) (lf 1794243) (lf 16846250171) (lf 10469531676)) (node (lf 1384489) (lf 123709622493385) (lf 3195163) (lf 12214460470)) (node (lf 3959840787) (lf 13134568226422340206628) (lf 3473749) (lf 16107044943))) (node (node (lf 29138736029701) (lf 565315) (lf 9372026984762365821102) (lf 12886007872)) (node (lf 35736342749213) (lf 909391) (lf 17114718399) (lf 11274838056)) (node (lf 10994520702001000833058) (lf 68725987057755) (lf 3391789) (lf 131953878499386)) (node (lf 170427993702438) (lf 13208364209916567142438) (lf 3490145) (lf 139653010145376))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x9ca40fc4af03e5 0xeac1e448218366 0xe3c1e648238702 0x129c100438f861a) (w 0x2a41d8882586b2 0x20a6052835a904f 0x7fa415c22703e5 0xfee0a583fb094a)) (q (w 0x1d34416c2290985 0x9440f9482f8e1e 0x150432085829063 0x161a0dec045037a) (w 0x164410045838c92 0xc296852a9067 0x20d626684e68a57 0xfa241bc5310b11))) (q (q (w 0x18f42e548398866 0x20ee00182db0a46 0x176a41ec06d03f1 0x21062d4883f8c92) (w 0x7aa421c5370b61 0x18bc305484583a2 0xf7c424c58b108f 0xc29285229097)) (q (w 0x148432185428a47 0x16aa292c003008a 0x1e74002484d8c7e 0x19542c8479d8d12) (w 0x1842428c5a7109f 0xdc0bc46118caa 0x215604981f690a7 0x16a442bc6490c8d)))) (q (q (q (w 0x216e13a84e910b3 0x216a42ec85904e9 0x74c0f5485b8226 0x14d629a85e090bf) (w 0x7a22f0c8370c95 0x11741f448618266 0x219609681e890c7 0x14b6022852d0a95)) (q (w 0x12a22a5c09503f1 0xe5427448678c6a 0x21ae29a858c90d3 0x13a431a86550c89) (w 0x19242a946358952 0x163a437c58710db 0x19542d3458f8a6e 0x21ce19784b490e3))) (q (q (w 0x196443ac63f0bd1 0x101a43cc35910ef 0x18fc2ca487b82ae 0x197a43ec6590b2b) (w 0x41c13d487f8a6e 0x220e0f081f29103 0x221630a863f0cb1 0x130a443c6550ca5)) (q (w 0x222e256888986ce 0x13c61a684f103f5 0x22361c5810f0791 0x7da2cdc5370b35) (w 0x22461a6888f8966 0x130a30ac63f0c29 0x21fc27d48938976 0x21c432945b18b62))))) (q (q (q (q (w 0x7ca43fc27910e3 0x225e0f088958492 0x189a44cc87109f1 0x215c3144627910e) (w 0x227621684009137 0x17e244fc5a904f5 0x228e32388a18c92 0x8ac44448a58792)) (q (w 0x17fe30085fe914f 0x216413d48a98b5e 0x22b61d1834c9157 0x7da457c45707d1) (w 0x3e405748b1895e 0x7da459c20b041e 0x172245ac1e10436 0x11416d85430c86))) (q (q (w 0x164432a8550916f 0x213c2b84591817a 0x22ee44385f69173 0x15ba44cc89904e5) (w 0xfd427c456f8c46 0x22f6113817487eb 0x22fe11582270e21 0x1f9c3f985070fdd)) (q (w 0x1d44288874e9183 0x24c0fd48c38e76 0x231e15283e6918b 0x1dd63ba867b0009) (w 0x1fba304c63f0c11 0x142464c36d06ca 0xb423ebc6910fae 0x19ac00248cb854a)))) (q (q (q (w 0x118c1f447018e02 0x233e15283ea919b 0x16a22bcc6430af1 0x14bc44f48d18b06) (w 0x176a46ac60711a7 0x1ee400248a19142 0x1ed400247b98d4a 0x19242bf47b58d42)) (q (w 0x157e321855e8aff 0x1e1e33f87870009 0xb4c16882ef0645 0x2366192833c91af) (w 0xab2298c5310bf5 0xab616982d105de 0x7fa46dc28707d5 0x18a424a48dd83b2))) (q (q (w 0xf94297c6070a5e 0x2386324860691bf 0x1c8400248e38c52 0xc0c169466f8cde) (w 0x14cc2c547218602 0x239e00f817491cb 0x193a474c4b90805 0x12bc10848eb8c02)) (q (w 0x182c31785de8423 0xa1c14482d091db 0x23c60e881ec91df 0x1af633186bd0009) (w 0x902479c62f0c99 0xada47ac20d0956 0x23e626188f78972 0x13a247dc49f09d1)))))) (q (q (q (q (q (w 0x236c00248fd899a 0x131c22684e691b7 0x1cfe39f800491ff 0x2152480c4dd0485) (w 0x234c2c34903844e 0x9540f9458783e2 0x24160ab817491a7 0x231a483c1c702f1)) (q (w 0x23440f848c78866 0x242e23183e69213 0x1247cc02111f1 0x24406946918d22) (w 0x243e435833c921b 0x142486c3671219 0x199c002491182a6 0x1cfe339873e8ccf))) (q (q (w 0x1a42333c6e10ccd 0xdb43dc46918f4a 0x1a543d480048dc3 0x1ea604a81f68f4b) (w 0x822489c091019d 0x83248ac15304ca 0xebc27d491784d2 0x36c13388f49233)) (q (w 0x1d6c00248f583ca 0x1e863d080048eb7 0xb6a48dc265047d 0x60c48d491d8b92) (w 0x36c13382409237 0x13a248fc91b00a2 0x18fc2ee49218942 0x13a2491c64b0bbb)))) (q (q (q (w 0x249e26689259156 0xf84424c84903d1 0x13ea494c49d0942 0x134c11c492b8942) (w 0x7ac253833c925b 0xc941ac492f8106 0x15c02a82789263 0x11bc20a83fa80ab)) (q (w 0xfee31f864a80af 0x139a499c5e109cd 0xc6424a4935898e 0x74c0f449378376) (w 0x11bc1d784fc9273 0x147c2e382da9277 0x24f601d81788a3f 0x1421f9c3f309f1))) (q (q (w 0x213c32241c38386 0x194c32a8584927f 0x250607e82748ca7 0xd4222ac45507d1) (w 0x19042a64943865e 0x236001808d0a3a 0x7c22a6c6550bc9 0xe7c4a145e58106)) (q (w 0x171c320853e873f 0xc3418c82db0082 0x14fe45584e68083 0x105c0b545c78226) (w 0x128444c49438296 0x10440a581689133 0xf7c24e84e6928b 0x181e3038647128f))))) (q (q (q (q (w 0x191e00a80170405 0x139c4a4c85904e5 0x6cc223894b899a 0x253e0a581fe929b) (w 0x102a4a8c1d310c9 0x124c1618469055e 0x254e42685548817 0x124aac6010ab1)) (q (w 0x7fa3e0c7c10d5a 0x149c2e649578292 0x17362f8852785b6 0x1f02230c46107d1) (w 0xe2c3ff495989aa 0x2576041833c92b7 0x30a4afc19f08fd 0x6cc13d49618062))) (q (q (w 0x2596149834092c7 0x9ea4b3c29311b1 0x128c19e4969836e 0x110c1ef496b87c2) (w 0x44c05e496d879e 0xa4c20c83e492df 0x25ce1b684c292e3 0x1004203850d12bd)) (q (w 0x135626b84d50956 0x1bd24afc3cf07b9 0x23842b9497584ae 0x176e43685da92ef) (w 0x30c2bb862f0aad 0x6dc018816f10db 0x41c13a49798226 0x172e2e582da92f7)))) (q (q (q (w 0x15d24bec3130799 0x5bc13c884d909a 0x260628787fe92ff 0x82a2bac63f0ae9) (w 0x8c0b9498382ae 0x14ce299857682e7 0x26162d58595129d 0x14e629c80a51065)) (q (w 0x12c41a580c906a1 0x20ce04a81f48193 0xf3c1fc498784ae 0x21bc06149898562) (w 0x150e2a180449317 0x155229bc5370ab5 0x10fc27345558c7e 0x156647585588ab7))) (q (q (w 0xfaa305c8f30c15 0x182c1ee4347868e 0x23ce15883fc91d7 0x12524c6c0a50401) (w 0xcea4c7c4e71136 0x23942bb49919246 0x2396253833a8aef 0x83a4afc29312bd)) (q (w 0x4cc47849938286 0x26560e881e891e3 0x26324cbc49f0675 0x764138899990a2) (w 0x266e1c4833a84e3 0xf5e1ea83d71075 0x26761b6803b05a1 0xf724cfc24703e5))))))) (q (q (q (q (q (q (w 0xc94149833d11da 0x268630583de91db 0x268e0fb84b3069d 0xd3c4d2c4b303f1) (w 0x266c49184e8934f 0x26ae18a82c69353 0xd7e1d1835f06a5 0x80a4d6c3a50699)) (q (w 0x21bc0f549af83a2 0x1924303486f8186 0x25144bb83de8c0f 0x9ea4bbc3cf0822) (w 0x5ba4d8c0c112a6 0x7e24d9c1330836 0x21ba4dac1e3048a 0x214413a49b78106))) (q (q (w 0xb6a4ddc98d1373 0xe4427445d18ba2 0x130a4dfc4cd137b 0x21ac19d49c18972) (w 0x7ea4e1c1eb10d7 0x14c42f449c58452 0x16f22f4c3c90a63 0x271e16183570a9a)) (q (w 0xd6a4e4c09b06b5 0x16da4e5c09b055e 0x147400145b78c7a 0x464072451d8c82) (w 0x131c27d49cd8086 0xcac1d58356939f 0x16241fd84e893a3 0x16261f4876487f7)))) (q (q (q (w 0xf9a33dc67b00a1 0xfec0f549d3851a 0x1134223880293ab 0x2766192835a93af) (w 0xce24edc03b02e9 0x1c2a4eec4e9093e 0xb324efc139025a 0x11a420049e1851a)) (q (w 0x279623484f893c7 0x24421fdc4c707f5 0x2446106820b015a 0x1d6a3d8c7b10009) (w 0xc9419d475b8cee 0x128c19a83e093cf 0x7b42bb816893d3 0xb7e16f80048aef))) (q (q (w 0x27ae3bd83af0f05 0xa3418482af059d 0x27be0e8894e93db 0x151a4f8c1330e55) (w 0x147c2da45478c46 0x27ce26384e88c47 0x27d60a184690809 0x159a4eac08913a9)) (q (w 0xd5a4fbc5410c82 0x11215dc3c70576 0x50c20149f793ee 0x27ee4f4833893f3) (w 0x27f61dc83b5116d 0x8fa4ffc1331005 0x79412584df030a 0x19ee3bc867a9403))))) (q (q (q (q (w 0x7aa3bcc99109d1 0x190c31048e591ca 0x172616d847b0b92 0x1492310c4df047d) (w 0x704028499180ee 0x195443341c18392 0x219e25283de8393 0x168a2cec6550b39)) (q (w 0x6e445b45a38b66 0x280e246849508da 0xa502c65310bd 0x20c42f45218a42) (w 0x7540988522940f 0x13742804a0983ae 0xe544ea4a0b897a 0x151e2a3804493ab))) (q (q (w 0x283619280a506b1 0xad23d6c7ad0009 0xa2415b42b58512 0xc1618283bc856f) (w 0xaaa1dec30708fd 0x7c0ae42ab850e 0x56600f815882bb 0x56a183c30708f9)) (q (w 0x74058415b803e 0x2be00e80ae8163 0xfa180c3010645 0x6c01e403f8036) (w 0xaa614382a8807b 0x282a191c28911ed 0xbe418e447d84d2 0xace00c82b2863b)))) (q (q (q (w 0xd2019c0130065 0x9fc14e40358026 0xa8613f82a0853b 0x11ea1ddc2fd0775) (w 0x9fc14f447b85fe 0xc6e17c831a853f 0x2aa0a8c01702a1 0xec45e40ab802a)) (q (w 0x22f60ec820088ff 0x246a47bc1e51229 0xa2447c491583ca 0xab647782ac91f3) (w 0x17221ebc28507ad 0x79448f45c985fe 0x10617c804091df 0x244248dc41f12f1))) (q (q (w 0x125c1de4911843e 0xa216c4ff085a 0x151402240038a52 0x14a62a0804489ff) (w 0xb6a022c5490089 0x187421542db8b9e 0x150631b84a88857 0x12a22a2c6390951)) (q (w 0x195421544a98c76 0x152631785c28857 0x18b22e1c62f0c2d 0x18042e245cf8c5e) (w 0x17b630085ec8b8b 0x15022cfc6490b3d 0x18fc2e045418c92 0x151631f85448b83)))))) (q (q (q (q (q (w 0x15722c0c5b30b01 0x1904294455d8c82 0x148632185208a53 0x16e22d9c6431239) (w 0x18f42b645b98c7a 0xe2fa80028adb 0xb6a022c5f50089 0x169429e42db8bea)) (q (w 0x15962d285648a7b 0x122bec5a50af9 0xb740024287850e 0xa2e145800485bb) (w 0x12170c2e10009 0xa24002427d84fa 0x169634080048513 0x122fac79f0009))) (q (q (w 0x1a1417140058f7a 0xbec14082b285c7 0x180634687a08567 0xada15ac3030569) (w 0xc0c19142b78606 0x6860d0842c8647 0xa2213ec68304f9 0x442d242898042)) (q (w 0x169634585f4885b 0x1eb2171c68d05c5 0x1a743d845f58d32 0x1635480048c2f) (w 0x23ba181c30311f1 0x12fc43d461d8496 0x172c22581408c5b 0x50628e85230ad2)))) (q (q (q (w 0xd42028c60100a1 0x7440ff4569850e 0x18de0e882008c5f 0x18e636981330dd5) (w 0xe141cb84c90b95 0x1c3a31dc4eb09ce 0x148a31ec70b087e 0x19231fc1d503ae)) (q (w 0x2402032c0390642 0x164a190c1e504d2 0x18dc0f586418b06 0x10dc45b464383a2) (w 0x3d405846498356 0x1a060ec89568cab 0xaa2342c9530185 0xbce1f583e905e6))) (q (q (w 0x1252346c99912f5 0x4bc4b6479f8366 0x1444287878c8f43 0x155405280bc8f5b) (w 0x1ec6083827b0b56 0x1ef605e85390aa1 0x25a2477c1ad04e5 0x1ca439788f98226)) (q (w 0x24060ec899911de 0x221c4c689eb1255 0x44c13c85a7109e 0x1c6c3bd8783035a) (w 0x143c281850d1202 0x247626989189203 0x143c36285030da2 0x6b413985a7110e))))) (q (q (q (q (w 0x1ae648086b30d72 0x1b1627c84690805 0x602368c50d0e99 0x22da480c0030af6) (w 0x7644c6491f861a 0x1f9c47c87ec92af 0x106c14f834092db 0x59c0b480310176)) (q (w 0x6040008145023a 0xb5c1b98377047a 0xc2c164400183b2 0xacc018841f051e) (w 0x174419280a506b6 0x16d42bd85bb0002 0x44429480450a5a 0x11bc23682790202))) (q (q (w 0x1e9c3fc81b708e6 0x617f84d30d26 0x44c13c81b70f69 0x134c27c84fb0002) (w 0x1ffc47c88168003 0x169c32c896d0002 0x20fc29985490bda 0x166442785950b3e)) (q (w 0x6244ab85930b2e 0x1af428685030a1e 0x25c2000c6b90eea 0x400241678886) (w 0x8f628686ee8003 0x219216bc08303d5 0xc2e47785a90b06 0x1ee235cc50d0e5d)))) (q (q (q (w 0x11a44fc40018002 0x13e247cc4f90c5e 0x14443c3496d90fa 0x1444281879892f3) (w 0x600089789417 0x283e018841f02dd 0x25aa000c0010f71 0xff2508c41d0526)) (q (w 0x28560a58a13879e 0xaca50bc5c10c55 0x1250cc4ff0b72 0x11bc27c40018002) (w 0x287614584b49437 0x264250fc46d0b65 0x264608a81250262 0x288613988711435))) (q (q (w 0x11a42474a2389a6 0xe1c2e84a258866 0xc4c46f4a2786fa 0xd5a46fc1af0886) (w 0x20ea514c4f710ee 0x562515c0770116 0xef20acc401033e 0x67e2008407033e)) (q (w 0x169c1dec8871231 0x44c516c4d304f2 0x143c3b1876f145f 0x220a518c1b70a06) (w 0x44c3d248838436 0x28d628782791467 0x107c0b785330b5a 0x1ca251bc1b70062)))))))) (q (q (q (q (q (q (q (w 0x86c0f0812f11a6 0x28d251cc7470fea 0x11bc26984f910e2 0x6dc28187530e96) (w 0x28f62698a1a9477 0x1f40fa82570dd9 0x28fe3fb896f00da 0x1b403e897503e9)) (q (w 0x28fc51e87ff12de 0x5a40a1820f0136 0x16ac44385550aea 0x140c2878a350b4e) (w 0x28ec0f0821b036e 0x28ee10d84c292eb 0x28d251fc3710e82 0x1d4c26983af0b62))) (q (q (w 0x16c6281850f0e8e 0xb2c4f2c9e50801 0xb2e26984ef07ce 0x1bd403e895b0681) (w 0x95c1f3828d0596 0x221c41f888309de 0x130c51a85a70b52 0x16c410d85030a1e)) (q (w 0x22ca165c50f147e 0x22ce20d81690286 0x50c10789cb0809 0x1fd4234841b02d2) (w 0x256e269891909f2 0x256c35688b31011 0x15344438575064a 0x78451a85a70b56)))) (q (q (q (w 0x16c410d85030a1e 0x6dc51b82cb036e 0x202409787348597 0x9ec2d38887123a) (w 0x13bc1f48a390226 0xb2c277c88311a6 0x78410d85030a1e 0x2042165c1b70b62)) (q (w 0x105444387f7123a 0x143c51a89750b4e 0xb2c27781b70a06 0x28c42d8821b03c2) (w 0x1af40db85030a1e 0x44c43f8a3c8597 0x12ec3b387630ede 0x1af40db82cb0972))) (q (q (w 0xcea165c5030a1e 0x220a277c07d0716 0x20fc27786dd04ae 0x1eb419285110cae) (w 0x13be3d68a0b1232 0x123a2d8c5ff0c61 0x134c277463191c6 0xb2c3ab8a0b1186)) (q (w 0xb2e28880010d7a 0x25bc1ac854d0aa1 0x17fc1e444ef864a 0x9ec36d85af0716) (w 0x44c4f5888304ae 0x1dc439c877b036e 0x435e82cb0eaa 0x1ed4281850f0a22))))) (q (q (q (q (w 0x41c37442cb8a1a 0x3e4057487f8226 0xf7a07cc20b041e 0x23842df48b3825e) (w 0xf3c20883de8b7f 0x256e0b0827a9187 0x160c4b7c5a904e5 0x21b44d9497590be)) (q (w 0x272e096858690db 0x23343be471b8e36 0x153415983568efb 0x7b42bb8585028e) (w 0x15de2dc863f0a46 0x28c62d3888709f9 0x15dc27f827908e6 0x21b448d80250056))) (q (q (w 0x44c0db81330836 0xc9404f80a30efa 0x44c38d89eb09de 0x1dcc3bb877b0f06) (w 0x20c0db89750cf2 0x13da2bbc5030a1e 0x10542378493078a 0x162c2e78585110e)) (q (w 0x13dc15789e28cf3 0x221c3c882af86ae 0x25442c286790a9a 0x134c28888cd0e3a) (w 0x1eb450583af064a 0x25744f683ca8cf3 0x14d42ff878906ae 0x163401180310a9a)))) (q (q (q (w 0x1c744a889b70b0a 0xc941d78679119a 0x12ec3d68a0b0a22 0x221c48e467983a6) (w 0x4cc0f6871b8b0a 0x20c33c87738f1e 0x74c50587ad0a22 0x20c46687728cf3)) (q (w 0x1c740e98a0b0f5a 0x1dc42888679035e 0x15de28885770eae 0x44c33cc8d104e9) (w 0x1dfc3c987f910be 0x1444287850d0aee 0x27c29145778106 0x1dde09689f08ee7))) (q (q (w 0x9d23bdc45f0f69 0x19e442f477d8b52 0xb2a3c1c0830eff 0x600086bd0aee) (w 0x1fa2165c6230539 0x1a422bbc727119a 0x189c24740018002 0x1eb64fc81688c47)) (q (w 0x21b62368435091d 0xf1624983c509f9 0x246e21a83d107bd 0x25461e5848909f9) (w 0x1ee24bac46f09ed 0xda426140018002 0x24744388274936f 0x6000800493d7)))))) (q (q (q (q (q (w 0x158a4f6c4410b95 0xddc06c81510ade 0x27405081970242 0x8ec51e84fb09f2) (w 0x221c45e81ff125a 0x9d42d3884f0b3a 0x13ba050c4d303b2 0xf2277c0a5075e)) (q (w 0xf616882cd00be 0x1c02166c5450cb1 0x11cc27c40018002 0xc3450f456f89a6) (w 0x7224f8c495091e 0x27e609383d313d2 0x282e26983b309f5 0x287e14182850391))) (q (q (w 0x28d617f82fd09ed 0xcea51bc0eb09f5 0x9e251cc32706e6 0x13ca51fc1b50222) (w 0x69c1394a4188c6 0x291608082749487 0x291e141827f0679 0xe6e29385f10735)) (q (w 0xba619d82e90679 0xc361868387078d 0xf2a524c2e90b65 0x9d2525c2f905fa) (w 0x200a526c9550b5e 0x95c36a4a4f88c6 0x6dc1394a5184aa 0xd0252ac84314a7)))) (q (q (q (w 0x30252bc2e705ca 0x9d252cc0150026 0xdf41e44a5b8226 0xcec174839a94bb) (w 0x43c13a42e99472 0x27c418c85428737 0x18fc2e549f1892a 0x1cbc22d872a9473)) (q (w 0x293e22f8a4e94bf 0x148a3d6c4690f59 0x109c0c041df83be 0x29864318732884f) (w 0x298e012813502dd 0x1bda532c11109fd 0xbfc2464a678366 0x191c33a4a6985f2))) (q (q (w 0xa0c13f833894d7 0xe4c22284e494db 0x3b6076823a94df 0x1ca21ccc5cd0731) (w 0x1cba2e6c6e904a6 0x22da538c6ef04a6 0x13e2539c6930f4e 0x215c41a4a7588ee)) (q (w 0x114416d861e906b 0x11460ec894e85b7 0x25aa0efc1df0471 0x238441f829b026a) (w 0x187e1dc88b68537 0x25ae2e583d30a45 0xf7253bc1430415 0x6542e44a7987a2))))) (q (q (q (q (w 0x29f6073823a94f7 0x5a253fc4cd10d1 0x9d2540c197032a 0x3c41e44a7d94fa) (w 0xca419e40f181d2 0x2a160d685c69507 0x23ba539c7d914e5 0x177419c4a879086)) (q (w 0x6dc4924a898c96 0x28f2492c4cd0226 0xe2442d4a8b90fa 0x2a3643e898c90b7) (w 0x2492547c1d9123a 0x6dc44049258712 0x2a4612988829103 0x28ea549c1e103ed))) (q (q (w 0x189c2494a3b8976 0x2a5e2f68598952b 0x13a254cc3691475 0xc9e19383831512) (w 0x109406c85650ba1 0x1ac544c2390476 0x1734441406b8476 0xf7425183389537)) (q (w 0x2a7e149841d153b 0x56625c8159080d 0x23f2459c44d1165 0x4d42954aa18bc2) (w 0xca44f485d113f2 0xce4225843b094e 0x10744b28a9f064e 0x18242ee86450526)))) (q (q (q (w 0xca61c484e90c96 0x27a6061806d1169 0xabe2a68887055d 0x27e627385e103d1) (w 0x13da54fc43f0266 0x19342734aa3875e 0x22cc2268aa5908e 0x24d444d848e954f)) (q (w 0x2aa6313848c9137 0xd5a455c8ab09d5 0x166c2f6894f094e 0x52c1fe861b0c32) (w 0x253c54b83569557 0x105c55584a50946 0x6bc22189769557 0x27c2924977825e))) (q (q (w 0xedc27f40a38146 0xd7419685230b96 0xcb441d43b786b6 0x8641074aad8656) (w 0x128427c4aaf83c2 0x9403c80c29563 0x165e2e1859680f3 0x16e42e54ab387fe)) (q (w 0x2ad648781ec8b73 0x2ade2c1883f125d 0x2ae60f1824503e5 0x15241fc84830585) (w 0x23642ec85df0c22 0xa4c1e782b111da 0x70e0e581c28907 0x28320e5c0890c85))))))) (q (q (q (q (q (q (w 0x2ad2476c98d152e 0x7b2004c0070012 0x66c0c34ab5827a 0x9ec0038684830f) (w 0x2ae2003c07f0b0e 0x2164273419b8452 0x6cc223853e8d0b 0x2aee2e785ac8a7f)) (q (w 0x2afe13b8abd892a 0x192a560c10504e9 0x13343b64ac38a8a 0x18441fe4ac58eaa) (w 0x268e14389a2958f 0xaaa44ec89d07d1 0x283a178c34d05e2 0x16c424a4a0f836e))) (q (q (w 0x17b430c45b1879a 0x2aae1588aaa9593 0x16c2565c1090179 0x16c61c58313021e) (w 0x26160db898504e5 0x41c19d85db0179 0x2b3604186428bb7 0x179a29ac5350b31)) (q (w 0xc9419d8357107e 0x2a8a568c38b159f 0x17b432c8357093e 0x2a8e1fc86190c2a) (w 0xf84162816307f9 0x17ac47085490b86 0x44c13c41638bce 0x2b5641f833a95a7)))) (q (q (q (w 0x123a430c1d110c1 0x23440f54ad78886 0x43c044827b15b3 0xc4c20f849295b7) (w 0x2b7e454827895bb 0x58e20783cf02c5 0x28ae1be83871455 0x2b861ac849f1231)) (q (w 0x296c2d3854d110e 0x230e09988c295c7 0xd62572c4a307c5 0x2b9e052898d094e) (w 0x22da18cc319123d 0x26c06a491f89a2 0x27b621a89ec95d3 0xd5a575c6110b79))) (q (q (w 0x133c48f4aed864a 0x264e0e78992923f 0xc34450c8a10671 0x13f2186c387051e) (w 0x2a5623981ab152a 0x9e2577c25703e9 0x221c42184fd090e 0x352578c5f70c06)) (q (w 0x11540cf40b18162 0x26c43c84fc95e7 0x22a41e54879841e 0x17b432c8ae09153) (w 0xf1a570c5990b2a 0x22dc4f8831905da 0x454239846d09a2 0x9e427e8919020a))))) (q (q (q (q (w 0x16ac2fd862b0cb2 0x286c24e83f893e3 0x13f43138adc95eb 0x2b6656c8a5a8c4f) (w 0xf2a57bc5910c6d 0x11841544af98626 0x1186564835c8553 0x25ca57dc85d1269)) (q (w 0x11bc4c44afd8456 0x2bfe04989a29313 0xaee2ff82bb0671 0xffa055c0670155) (w 0xdac26143ff910a 0x2c0642b8934910b 0x263e21f8419131d 0x30256acad50bf1))) (q (q (w 0x7a2581c27512a6 0x221c4e74b058b1e 0x229645284e8960f 0x26a619283891351) (w 0x28260f88a0903d5 0x2c26239846d116d 0x139a585c3630985 0x192445b8b0d8992)) (q (w 0x10dc5864b0f8356 0x10542388492886f 0x11bc1588a2888e3 0x7c2249c32b076a) (w 0x4cc0b4490f921e 0x24a45524b0d8836 0x21aa588c13307ca 0x248427482d7093e)))) (q (q (q (w 0x1774472486b8106 0x21ac328864b0b1e 0x219c0f4486b8106 0x18fc03781ea90cf) (w 0x2c4e2a184ff0a42 0x7a458ac07f0c7d 0xdec1a64b1783e2 0x262c0f84b1980da)) (q (w 0x2c6e03d81071317 0x2c761d883ab116d 0x226258fc0fd0199 0x22664c2846f036e) (w 0x2c860da811504f5 0x4cc14989290651 0x20fc19c4929883a 0x13a41e189ce9647))) (q (q (w 0x165442b86590787 0xf0a592c4c70b26 0x161441b88870c96 0x2c940ff816103d2) (w 0x7a21e1c4c703a2 0x172a592c1ff02c2 0x13a427382ed06fe 0x2ca626584e8964f)) (q (w 0x16fc1614b2b86fe 0x221c50d45bf87ba 0x11a44b6862e965b 0x25b620384010286) (w 0x163c2cd8b2504e5 0xb6a592c1d11086 0x2194176847506e6 0x13a427c89cf10c2)))))) (q (q (q (q (q (w 0x194432f858309ce 0x18bc4c28b250b26 0x2cbe0a584c703a2 0x188e50d846f0c45) (w 0x269604a89a51159 0x285c1644b3184a6 0xe0c45b4a17892a 0x1c404085209667)) (q (w 0x2cd625c840680e3 0x812456c0951159 0xf2259bc4f910fa 0x197a59cc4fb1176) (w 0x44c48c80c10a6e 0x80c25283fc9677 0x17bc2f5859b0b86 0x80c2cb83fc967b))) (q (q (w 0x2cf41ad84a70946 0x20c259ec0a50562 0x8c1684831844a 0x2c6427442d1851a) (w 0x5142924b1983d6 0x11143244b3f8292 0x108c1cc46498376 0x273c27c837305da)) (q (w 0x215c32c893509d2 0x190c2c9859500f6 0x74426380a5131a 0xe2447d899a9683) (w 0x188a47dc857107e 0x10f42734b43881a 0x19e40f54b458992 0x263205cc0b70172)))) (q (q (q (w 0x4cc1f24b478942 0x2d2e09585229693 0x2d360f484a507c1 0x1484039c07303d5) (w 0x1486095813d0c7e 0x34e06b80f301a5 0x139a079c21f1209 0x11340f489058942)) (q (w 0xe145944b4f8272 0x2ca64d088fe870b 0xf1a4b5c3d112d5 0xeb41e44b518626) (w 0x128c1ee43818702 0x10ec273433d867a 0x94c2a54b538992 0x12742518a2896ab))) (q (q (w 0x2a8e15883af1546 0x67a104c2110411 0x227625c8211913a 0x13ca5abc8a1078d) (w 0x31c07944d589aa 0x2d66144887a81e7 0x22925adc4c71379 0x1740ba4b5d8722)) (q (w 0x9c061405d82e2 0x3d40574b5f80fe 0x3d60898960815f 0x8e408e81910a49) (w 0x94c3374191822a 0x2d8612981fa92c3 0x1ed25b1c38b1671 0x14543da4b658a1a))))) (q (q (q (q (w 0x2b541e44b678f0e 0xf3c20683de95ab 0xd2a5b5c43f16d3 0x112c2e84b6d850e) (w 0x14343cb4b6f8876 0x144440a4b718f26 0x1cb25b8cb710a2a 0x1fb25b9c7910366)) (q (w 0x205a5bac7f10a1a 0x1fe25bbc8150a06 0x2dee3fe8b798a1a 0xb325bec2471105) (w 0xb36269891d03b2 0x2dfe1248a2d0ee9 0x1626219843f0b11 0x7d25c0c5070f49))) (q (q (w 0x78c0fb4b83848e 0x131c21f8b42970b 0x43c1c58ad49687 0x2e1e23c84f895ab) (w 0xa341848023059d 0x2e262238934859f 0x2dae21f8aa516d5 0x127c1fe8ac906b5)) (q (w 0x14143da4ac9893a 0xf3445184ea9717 0x83a451c1090722 0xd3a5c6c01d003e) (w 0x182c27542f185e2 0xd34146837b07ba 0x215c4ee4b8f869e 0xc4c45149dd907e)))) (q (q (q (w 0x29423083f89147 0xc4c55f44618562 0x131c27b4abf8226 0xfe01f81749723) (w 0xebc48c849f06ad 0x2e5641c89349727 0x23ca5cbcb53164d 0xf2a479c40f079e)) (q (w 0x12640b84b99862a 0xfe02e803e8933 0x10160ab84990809 0xbca24cc40f1425) (w 0x11bc5514a138662 0x110c5b44b9b8826 0xebc57c4b9d8272 0x2e862ff8af8973f))) (q (q (w 0xfba5d1c4bb16b1 0x99410542a98552 0xad2132c1e502a6 0x7c46d42b58042) (w 0x2aa655484fc87df 0x21aa588c43f1621 0x14d44c64ba58712 0x2e9e5cd87c88a6b)) (q (w 0x1f025d4cb9b0e81 0x105c59e44b7896e 0xa5c09e83e09757 0x12401b80b0975b) (w 0x2c60a58baa8093 0x18ba5d5c9530179 0x104c16149b99372 0x29456542c38626))))))))) (q (q (q (q (q (q (q (q (w 0x12bc11481f69597 0x26c07e80d0975f 0x2ece2968a269763 0x1ef22edc3950bb5) (w 0x166c2544bb583b2 0x8415b4bb7931a 0xc8e0108322856f 0x1a42527ca4f14bd)) (q (w 0x12e44db4a5f812a 0x102625c84089773 0x257a49ec2311279 0x132c193495f881e) (w 0x26262068988864f 0x120a0d4c1a908e1 0xa0c55644718826 0x124e26884928907))) (q (q (w 0x27f2390c72111ad 0x22c00448d785fa 0x28e00a80a28013 0x2c724fec017167d) (w 0xbe418c4aad85fa 0xc6617f8b0885f3 0x2b8a46fc41f11bd 0xbf430f4ae3875e)) (q (w 0xba617e82e88c3f 0x2c3a501ca691405 0xebc4f84a698376 0x2c261de864493e3) (w 0x2c3e1c484c709d2 0x2d6258ec4dd0ee9 0x4bc46f4b3f897e 0x176e03e85da91bf)))) (q (q (q (w 0xba230fc2810c3d 0x7843ad42e9948e 0x22419289c2948f 0x24ac4a749c38716) (w 0xfb623283ec96b3 0x148a232c9f7022d 0x2e0a092c131024a 0x12ec44249f7811e)) (q (w 0xe541928778910b 0x2eee1d78b389707 0x2e5a5dec391021e 0x215c0f881e9162a) (w 0xdfc45b4b158b06 0x2d4c49a84e90896 0xe342754b97898e 0x2c1c2d34bbf8896))) (q (q (w 0x4cc0a04b0794b6 0x91c0f1854a9783 0x10be21786208a97 0x237a310c1e303f1) (w 0x11bc31848df8526 0x2f16042863e9787 0x7aa5e3c1e303e9 0x2f262c188571242)) (q (w 0x2f2e3878b9b0e29 0x1d8a4d5c02f1355 0x21823b7c76f0a0e 0xad25e6c27311a2) (w 0x41c2c34bcf86da 0x290c5cb4bd180f6 0x2f5621f83e497a7 0x2f5e401841d0f99))))) (q (q (q (q (w 0x2f5c20d841f0f91 0x1c3c206870c97af 0x106c4054bd98e16 0x10544014bdb8822) (w 0x2f665ec8bdb1002 0x1d2a5edc9190ec5 0x1c325eec74d1436 0x2f2e38487031796)) (q (w 0x1c2a5efc1d11319 0x2f862408bd70832 0x1fe25f1c4c71231 0x1be25f2c709036e) (w 0x1da25f3c74d036e 0x27fc3a64b2f965e 0x22e44f749ff8e1e 0xf1413c48b9928a))) (q (q (w 0x20a21e2c5ab0c56 0x2f0c4614829864a 0xa4c58848c38836 0x129430483de928b) (w 0x195c27c4be98c96 0xb561b482d497d7 0x20dc423864b128d 0x4cc3a54bed8b16)) (q (w 0x23444224bef9002 0x1b2c5d287f897e3 0x2da25f9c7ed0e9a 0x216447f4bc39786) (w 0xe244554bf584e6 0x18ac189848c97ef 0x2fe64b884190c12 0xad25fdc3690569)))) (q (q (q (w 0x10343184bfd9616 0x2122318c443173a 0x1fd2424cb9d0272 0x18c25d3c801174e) (w 0xc4c29746318366 0x216449a452f8832 0x5c2600c27317ff 0x41c1384c038442)) (q (w 0x6940d88542980b 0x23844af4c078b66 0x302e0a582049813 0xf82606c24903e9) (w 0x24ac24e81ed066e 0x7d20f6c3af1232 0x7ca19bc1e10432 0x199a607c1e10432))) (q (q (w 0x9144414c118122 0xce449184e49827 0x2b9a60ac293087e 0x2b4c2d3884f0a9a) (w 0xf1632c83c4982f 0x30660db8adf15f1 0xcda60dc4db09e5 0x2f140f84c1d811e)) (q (w 0x240608e8900978b 0x13aa188c3110929 0x46c2924c1f888a 0x308e1ba86489843) (w 0x226e0d984471135 0xe001856b027d 0x16ea09fc0a51599 0x6ec13d456b8a56)))))) (q (q (q (q (q (w 0x3072566c1150b77 0x8844494c1d84ae 0x2b861d78ae09127 0x309625c82311111) (w 0x309e26d8a4f09e5 0xf2a614c3a50ccd 0x8f2615c3c905ce 0x117440a4c2d874a)) (q (w 0x1ca2527ca4f0e66 0x215c58c4c2f919a 0x125c1f44c318b1e 0xfee1fd81e89867) (w 0x306a61ac2211615 0x18c0bb4c37849a 0x10d445b405f80be 0x10d65c68a1c80c7))) (q (q (w 0xf7261cc1e509b6 0x112c1cc4c3b908e 0x2d4c0958140987b 0x310628187c0987f) (w 0x562621c2e31439 0x185a622c6170512 0x13743e04c4782b2 0x212e42581e89893)) (q (w 0x70230ec6010c39 0x180448841c18c02 0x70e30081c29223 0x1bda26ac60109a9) (w 0x9d2300c9df0eee 0x2b4a3bbc1131152 0x141c3fe48a98366 0x260440e4c4b8a06)))) (q (q (q (w 0xd8426149819896 0x202428387f49897 0x7400f8208989b 0x13740f284b4989f) (w 0x314e0f2843498a3 0x7a262ac24f0ee9 0x79448b4c5797da 0xfb615383ec922f)) (q (w 0xa9e15382e3050d 0x14262cc24f0481 0x794109415382a6 0x1dec2794c5b84d2) (w 0x30ce61984008ef7 0x1cc262ec36b1381 0x101a62fc25911de 0xdac4494407979e))) (q (q (w 0x2b760db8adc98c3 0x5e20c8c1050321 0xe8415341798386 0x141428387f88387) (w 0x318e11889728743 0x139a632c1ab04e5 0x22456a4c679342 0x1ae076806a98d3)) (q (w 0x131c4ea84a70ef1 0x6b44e540ed8112 0x11342528c569397 0x31ae096841d154e) (w 0x10941bf838d05b5 0x31b647e89350266 0x31a2637c1e90472 0x131c5ae4c71864a))))) (q (q (q (q (w 0x160c495886498e7 0x31d62d385a9110e 0xe6c438c8711239 0x31e6619889c98ef) (w 0x1f1425f8c6b0fd2 0xd9c587869098f7 0x31d663a88ee98fb 0x136c50e4c7f875e)) (q (w 0x14640c1e5097e 0x12fc0f28b8d18fa 0x22c0c84c7d8446 0x9cc42f893900ee) (w 0x210c2c785a304ea 0x1f8c3f8891d0cbe 0x74c26987bb0d4e 0x153c055885e9907))) (q (q (w 0x1a7c3f685471262 0x294c53e81150fbe 0x168c2f68a4304ea 0x197c32e88430b1e) (w 0x74c26983af123a 0x168c42b8c6e8157 0x1f543d18c7b0b1e 0x2f8c587865f0cae)) (q (w 0x2ac240850d1906 0x31f43ba84d303a6 0x2f3c1b681fd0166 0x22745f0454f86ce) (w 0x7945c68c8098df 0x4545d94c7d897e 0x10a457c83c701ce 0x15042ff82390476)))) (q (q (q (w 0x197c32b865d0b46 0x1dd426981d3123a 0xc4c6378a9518fa 0x1c14111850d0e1e) (w 0xebc38186690dfe 0x1c4a073c707064a 0x153c38380e7161e 0x39e1b38bcf06da)) (q (w 0x24c457c80e91405 0x18242a685ff0c56 0x25c423986050c1a 0xdf426a843317f2) (w 0x4cc1498b5706f6 0x107c186889d0f1e 0x1e1428687930626 0xc941d787890cfa))) (q (q (w 0x17b415d454f8f16 0xc9432b865d107e 0x18361498b228577 0xe2415d89e31721) (w 0x1e241d7854f0f2e 0x12fc07386fd0f16 0x39e1b38bcf06da 0x135422cc459033d)) (q (w 0x237c5ab871706f6 0x227418987490526 0x1be43a8850d0e9a 0x2c3c26ac7450e82) (w 0x39c3a283af064a 0xd9c5e7836d097e 0x19f6468893881cf 0x2f5c4a2478594a6))))))) (q (q (q (q (q (q (w 0x1f1c44e87f90fea 0x30cc3fa49458fce 0x25c6384874718d6 0x195c2c788e11699) (w 0x213454049e38cbe 0x1e92501c5c91486 0x50c20540e781ce 0x171429985cf02d2)) (q (w 0x1dd449c858d0b16 0x202409982931902 0x22740db8313083e 0x1ab425f850d102e) (w 0x20220b4c7f30fa6 0x102e40e892918f2 0x1c543e987f302d2 0x1efc3f287ff0f32))) (q (q (w 0x12fc07387530d56 0x39e1b38bcf06da 0x1c2c32b88e102cd 0x1c3c44e89df123a) (w 0x93c28686f70eea 0x1c0c383871304b2 0x92c63f873282d3 0x14346414533849e)) (q (w 0x5a429987750156 0x2c3c383416983fa 0x7a4636892c8a67 0x195c2c785a310ae) (w 0x2ac48e84810cbe 0x1c9c125877503a6 0x2c3c3ea87a318f6 0x7f40b484c70a66)))) (q (q (q (w 0x1fe4096878482d3 0x93c28687290eea 0x280c27c49df84b2 0xc9c4f1843b0896) (w 0x4cc20e829318ae 0x1dd40e988630fea 0x12044b887290496 0x277c3fe84c7128a)) (q (w 0x1e9c38487c70fce 0x5a625f83f102d2 0x205c44e88df1011 0x1f4c12c850d0e6a) (w 0x1f4c3f9840b0fe6 0x1efc3f287ff0e2a 0x5a625f81690d56 0x1e4c44e88df0f1d))) (q (q (w 0x1e5c12c850d0e3a 0x1e343c58789161e 0x1d22205c7990dfa 0x1c5c3a6889d11be) (w 0x2c3c3a882590a1a 0x1d4c37c87410e8a 0x39c20581690e8e 0xd9c5e7836d0166)) (q (w 0x5a61d78c7081cf 0x314a37ec7070da6 0x1dd426d8223097e 0x7f41b386fd0156) (w 0x5a4371471d8166 0x25c60b486f2928b 0x43c60c471d8e3a 0x1f1437387ed075e))))) (q (q (q (q (w 0xd9c37e836d0e3a 0x25c64b887f08e3b 0xd9c4b8850d0e39 0x25c60878c728e3b) (w 0x1c741d78b0f0dce 0xa4c487471d86ce 0x131c5c1490f8266 0x227428687fd13bf)) (q (w 0xc94044890f0fea 0x1c243e387e70dd2 0xd9c5e7836d0e3a 0x1434274881c8e3b) (w 0x20242ee889d0c96 0x270c487833b0942 0x1bd419280890716 0x1ffc38a87d30fe6))) (q (q (w 0xd9c5e7836d0e3a 0x243e58787968e3b 0x17ec5a887930a1a 0x2241c5833b0bba) (w 0x1e2436e83af064a 0x1c743cc878d0f16 0x1c76073836706da 0x1d442868be704ed)) (q (w 0x180c443884317c6 0x43c1c583c90bee 0x1d4c3a286d7075e 0x39c38e87470e76) (w 0x101a073c7b906ce 0x1ee4203c157097e 0x23c45a40e781ce 0xebc15d89188e3b)))) (q (q (q (w 0x287433384c50716 0x86425f81e1171a 0x247443b89309387 0x234c3f849e3875e) (w 0x1254221843f0e4e 0x43c57c85fd0b9e 0xebc5eb81b70626 0x1c1c3f687e90dce)) (q (w 0x227410c81e11386 0x1e741b68bcf06ce 0x22844be45fd86da 0xc94087838b0526) (w 0x1fcc37a8809102e 0xd9c44e85fd0fa6 0x1c743d2836d179e 0xa4c1898b568bfb))) (q (q (w 0x1e4c1d783250716 0x1e2c3c486dd0f1e 0x22742fe87990f1a 0x1c741b38bcf06da) (w 0x1e3e2638bbc8bfb 0x12fc61947938fe2 0xa4c45083c8902f 0x1f44403810f0716)) (q (w 0xebc1928b0f0de6 0x1e4c37348a186da 0x14341b388171142 0x304c39a4793979e) (w 0x177c3ba88471166 0xca419c849d099a 0x205c404841d0526 0x1bd440e83250716)))))) (q (q (q (q (q (w 0x1f9438a87d30fe6 0xdb43c986ab0f7e 0xca62868367179e 0x1fd41f384970801) (w 0x177419c828d0526 0x131c1ca84e90c96 0x1f9c37487fd064a 0x12fc19487ff0f8e)) (q (w 0x14341b38bcf06da 0x1e34487878a8653 0x17f428683290f32 0x28b2194c3670e3a) (w 0x9243988775035a 0xca43dc449784aa 0x3cc557432981ce 0x12fc073832902ae))) (q (q (w 0x3ce08283c881cf 0x238441f89fb12c9 0xf4c51543298526 0xf841948a1107a2) (w 0x6460c882728653 0xca21e8c99110bd 0xa4c470883f0266 0x13cc22f851a8653)) (q (w 0xbd617a82aa88bf 0x135c26c80c9054e 0x3261d2809101ca 0x7a226bc91d0db5) (w 0x644ec44d9978a 0xa045c945fd802a 0x2862355c8870a9a 0xebc57646db85f6)))) (q (q (q (w 0x1c761268a408deb 0x13fa39ac12509b1 0x2e623c9c0ff0216 0x19c046410d821a) (w 0x1f962ff897c8f7f 0x20261c5808913cd 0x1b52299c5330e25 0x9cc13a81ad021e)) (q (w 0x6b413d4817848a 0x243e0878b5c9143 0x259637682b10dc5 0x116e279845b0a35) (w 0xa0414183af06ad 0x1c8c5cd86b89323 0xb94082891e8d73 0xf1c1e483391232))) (q (q (w 0xdec41f85f70cb2 0x27342f3854d10ea 0x26c06284791262 0x56c029820f10f2) (w 0x7945c689150c3a 0x12ec35c8325075e 0xcc426d836f0446 0x88c25d843480a7)) (q (w 0x56e0f284db101a 0x29b40b1837b184d 0x179c029883f04fe 0xac455186f505fe) (w 0x83e12784171736 0x83c3cd87c300a5 0x14e0ad8c7f049e 0x105c32c8ac91231))))) (q (q (q (q (w 0x1a6c2fe868710ea 0x14c00a8019002e 0xcc428680aa80a7 0x2cc1b780530eea) (w 0x39c370833103fa 0x1f145cd8b7480a7 0x2ae3dc83670fd6 0x39c02988c909c6)) (q (w 0x160c41f88e480a7 0xe2c044877d02b7 0x8f2107c6f1021e 0xc9463486ed1736) (w 0x83c1b68945075e 0x1bc41b386e6841f 0x83c46480aa847b 0x14e27180e700a6))) (q (q (w 0x1c441b6850d1795 0x14e3e080e700a6 0x274a055cb0f1031 0x289c4038339149e) (w 0x1eec353852d0652 0x26ac5878c7f1582 0x11e4421883f0a92 0x179c2f582ff08ea)) (q (w 0x2e6c37a8aa30bde 0x83e19282b1082e 0x1f42172cb0f101d 0xb94107836f961e) (w 0xcc429980ab06da 0xb961b38690841f 0x14c3e0820f0f72 0x2c3c3a8405381ce)))) (q (q (q (w 0x2ea43a2874d0a1a 0x1d4c3a5836d06ce 0x14e07380530e9e 0x2faa076c39501d9) (w 0x83e1ea84750a82 0x2dc2029c0530f49 0x1e243c58b9b161e 0x15061b68367086b)) (q (w 0x1e543cc878d0f22 0x225a029c0e700a6 0x125c0f945498432 0x78460e86f1021e) (w 0x2ae05580530432 0xcda0f9c0930d21 0x8f4049810f092e 0x27ca24bcc1d0fde))) (q (q (w 0x274408288b7071a 0x17142f682771356 0x195c32e884310ae 0x41648e81ad0cbe) (w 0x91c12987750e62 0x171635187b70fc2 0x11e42e2890f0479 0x2a8c158833708ea)) (q (w 0x131c3e78093082e 0x203440c88c90fde 0x39c0558497075e 0x43c5b140ab80a6) (w 0x17b437a8965047b 0x134c1d7891d0cba 0xdb460e85490eea 0x17b415886f4866f)))))))) (q (q (q (q (q (q (q (w 0x2c3c32e880f0fa2 0x7844fb8775123a 0x17a437a44978432 0x1716158810f0716) (w 0x2c3c40787d10de6 0xdb419b83af092e 0x43c0d68b7e866f 0x307412a86e70e4e)) (q (w 0x1dd40828726892f 0x8640f089f71522 0x4163d1868f0faa 0x131c082890f0dcd) (w 0x11d423c84970fe2 0xebc20b8aa30562 0xcdc60787c50fd6 0x39c055836d06ce))) (q (q (w 0x152429940ab80a6 0x21d432c891d0eea 0xebc19282b106ae 0xdb41b387030e0e) (w 0x39c055870d0e22 0x1e52055c7a500a6 0x2ac3c687910a82 0x91c0fd40ab81ce)) (q (w 0x866055881a820b 0x256435681e11439 0x50c56343378976 0x266c557849d0bb2) (w 0x22d403680c50ef2 0xac419b881d0712 0x1f4c3f98325082e 0x86425d836d06ce)))) (q (q (q (w 0x2ac3ff87151022 0x822029c0e700a6 0x2c7a055cc4f02a6 0x46406640c580da) (w 0xa2c2b44037806e 0x8661588b9282a7 0x90c12582e1030d 0x83406d88f50956)) (q (w 0xdc62782090156 0x1f42055c1e5043e 0x221c2a689cf0432 0x236007808c8433) (w 0x9cc02d81a508c9 0x2e34028424384ea 0x79447b80ab04ce 0x200a01bc21f006e))) (q (q (w 0x17b437a40ab974e 0x1e7448e82b10cba 0x1dd41b3836d0d22 0x1ee402984bb006e) (w 0x199a01bc0e70c2e 0xdc39f869102d2 0x1d3201bc7b906ce 0xebc2e241699752)) (q (w 0x99e3a087450dae 0x1e1a19bc08915a1 0x5e43da4037806e 0xdb410f879d1736) (w 0x14c06380ad003a 0x39c30b80370f72 0x31a45cd86ee806f 0x2b61d78325128a))))) (q (q (q (q (w 0x2b3c28683890009 0x1e745cd82b10f6a 0xdb41d7806d0d22 0x39c01b861706ce) (w 0x131411e40378f72 0x23c3488a1d0cce 0x12ec0f08b8d06ce 0x31e1d788b5043e)) (q (w 0xdc06384350f21 0xd9c1b6805301ce 0xde3e087a50f72 0x9d2029caeb0589) (w 0xeb452e40c78cfa 0x2b041e8893881cf 0x210c2c782751486 0x1cca0bcc91d0cbe))) (q (q (w 0x22da11ec6d516b6 0x9d2162cc2b1046 0x1ca1e8ca430f26 0xf44039c73503ae) (w 0x125e1228732886b 0x13f2255c91d0e71 0x2424477453388d2 0x163c21a4541825a)) (q (w 0x2d6c32884359086 0x1c8c5cd872e8a93 0x17160db8a228ad3 0x12ec11180370985) (w 0x2e6c37140378f72 0x7a22f3c6ed0dde 0x16a444385831256 0x1c5a2f4c2750b4e)))) (q (q (q (w 0x152437545eb849a 0x201c3ed86970f56 0x1b9c4b286f48bdf 0x19f61e78aa68c3b) (w 0x1ae6250849d1095 0x1d2a2b4c5690e59 0x2444d6416982d2 0x1c5601d88ca8dc3)) (q (w 0x1d42318c46f0c61 0x222239ac6d712e2 0x4e40f847398976 0x1ce611187388ea7) (w 0x1de6427888716b1 0x1c8a3bec1490b91 0x1b123ccc72b0526 0x29c4fe46c58286))) (q (q (w 0x30ea3e9c1ff0402 0x13f22efc5df093a 0x164c32b862f13ea 0x2f8a3f9c41d0652) (w 0x1ffe1d783890576 0x1c5c336872502f1 0x5e612782590eea 0x19b6592865f17c5)) (q (w 0x2a5c37a47258fe2 0x1e42406c2b113de 0x13043dc481182b2 0x1b1636288dc9037) (w 0xc62425c1590fed 0xaca43cc4c714de 0x95c0fd456b8ad6 0x23bc5b08726912f)))))) (q (q (q (q (q (w 0x23c08248c99086 0x23960f18c0c9197 0x180a47ac50d1139 0x202c1bd8b51164a) (w 0x2aac396850d1482 0x23de0e8830b075e 0x16540db841513e1 0x1f2c28689ef0f9a)) (q (w 0x23dc343879b0f86 0x18240f648f791ea 0x27c432b8b57106e 0xca414981b70626) (w 0xebc4008bef1016 0x1fcc2fa41ed864a 0xebc555850d03da 0x1ecc18989c683db))) (q (q (w 0x189a194c28104fe 0x189e17f87df036e 0x1fce00a8ae10c8d 0x2f5c313832903d9) (w 0x1fcc19283af0a1a 0x1dc2b541ed83a2 0x23c437a8009028a 0x20dc43a89b3161a)) (q (w 0x6dc4f888b90aea 0x143409987cd17ae 0x7b43cd87c30f92 0xc940e888f70fe6) (w 0x1d2c25c84d48013 0x197a0f6c7411556 0xca62628919164a 0xebc19281ed0012)))) (q (q (q (w 0x26440bc400989c6 0x197442185ed11de 0x93c3ba891d0cbe 0xa43e940098012) (w 0x21d40b78827005e 0x27c409985750b2a 0x1fb45eb87e9036e 0x2aac3f5850d113a)) (q (w 0x1f543e281d1075e 0x243a2868f0f46 0xa604788968013 0x1d6c5e7836d0012) (w 0x20340ac880e8013 0x1d420b7cb0f0fa2 0x5be0b787410ffe 0x5e60b787250e89))) (q (q (w 0x120f6ca870ca1 0x197a1b7c36f0ffe 0xdbc3f88be31192 0x1d6c0048179011e) (w 0x153a004cbcf06da 0x20343c841798816 0x5e63c4878b02f2 0x2f3c0bc80290e75)) (q (w 0xdc40d80090eae 0x1e5a014c7b906da 0x1e2c3c480290ffe 0xdb440d80370012) (w 0x263d287010f72 0xe7c1a882e30515 0xbdc28d84530556 0x32427980e508b6))))) (q (q (q (q (w 0xd9c065823504ae 0xa61d2809106ca 0xca463a845f0e61 0x317a064c74f075e) (w 0x324127877510e2 0x241b3875b074a 0xa444b8701006e 0xa60048091006e)) (q (w 0x1d3c1b3866d1031 0x1daa064c3670ed6 0x294c40940cb86ce 0x2444da417990c6) (w 0x9cc0da8b96846b 0x8d43ba42ab8d02 0x1cc40bc88050556 0x215c2f688ef104e))) (q (q (w 0x195c32e88430b36 0x1a8c40c8be30cbe 0x32406587e10f6e 0xdc014871106ce) (w 0x1fec3c3800906ce 0x1d6a004c00906ce 0x5c1024029806e 0x21744f940c9802a)) (q (w 0x2aac0ac86ec8197 0xdb436c86e3075e 0xa3c53d4179979e 0x9e419c82b1036e) (w 0x210c41f86f509fa 0x133c268854d110e 0x2ce42fb86030bf2 0xe2c1d783250792)))) (q (q (q (w 0x43c3ac87610eba 0xa3e1d7888c846b 0xe6c155c5af0bfe 0x2aac0ac87ea85ef) (w 0x8d417b87c5075e 0x1ee45e7836d02f2 0x23920bcc009006e 0x134c56a877500da)) (q (w 0x8ac59c8713046b 0x1be41d783250ffe 0x1c441b686fd0e06 0x1c1c369838b021e) (w 0x23920bcc00902f2 0xac440842f78456 0xca63c4878b066e 0x1dc419bc1e31129))) (q (q (w 0x1ffc15d8797123a 0x1cec11583af0716 0x2f3c3c483af0652 0x1e2c36e879506da) (w 0x5e6004803702f2 0x22645bc42bb8ff6 0x1d8c5e787091096 0xf440ed85228653)) (q (w 0x1d442788430fa6 0x3fc3228651010e 0x32c4f989df0216 0x1f6419487fd072a) (w 0x1d8c3f386930f4e 0x1e3437482bb0e12 0x26004803702f2 0x2600483670f71))))))) (q (q (q (q (q (q (w 0x172202cc0590799 0x2fc413a4179870e 0x7fa194c0890577 0x8ac08243519562) (w 0x8ac2614105811e 0x165432c84fc86cb 0x1f2a1b7c9ef08de 0x31121cfc2b5113a)) (q (w 0x1ee428687b506de 0x21dc27e436f806e 0x102e17d82ff0dea 0x15a229c08f05ed) (w 0x197c32d859b0b86 0x1cfa02bc46f09fa 0xa43dc836f08a6 0x23c11580d086df))) (q (q (w 0x13ec52a865e88a7 0x96438b445b89a6 0x8ac0fd445f84ae 0x117c368808f09ab) (w 0x210c477845b164a 0x1dd426984fb0cbe 0xdbe3dc802906de 0x11bc20a85950789)) (q (w 0x31121e2c1b713de 0xf161e287b9006e 0x2d9222dc50d0f99 0xf1601487b9078a) (w 0x146e047822b15dd 0x273a1b7c3af06dd 0x142a7cb250cbe 0x5be15a816e8ad7)))) (q (q (q (w 0x1cfa313c3650ea1 0x21f427d466d820a 0x27ca368c4d311ba 0xe244e7865710ae) (w 0xce418489e08dbb 0xe24192816f078e 0x17dc3ba81050ea2 0x1de415b86d10bb2)) (q (w 0x189a0b7c3f10296 0x1b741e3c80f0972 0x2401b856b02de 0xebc1b780290f72) (w 0x15ae1158b6082df 0x1c9c5928745011e 0x189e32f884311de 0x2f8a1b2c3650e89))) (q (q (w 0xdbc0b787f10c4e 0x5be33380290f72 0x1da40db892b15b5 0x19d421a865f0a1a) (w 0x9e21b7c75f0eb2 0x189e0db846f1462 0x14343b446dd821e 0x27043b346dd8dba)) (q (w 0xdbc39b822b0dba 0xdbc587876c86df 0x1d841d780370012 0xdbe0b787b9006e) (w 0x2b6c2f481611371 0x1ed20b0c10f03a2 0xaac13c405780ae 0x2702155c10f036e))))) (q (q (q (q (w 0x1d3440586dd8456 0x58428680570556 0x21945e6857680af 0x12e43f681b706ca) (w 0x160c49587eb0a1a 0x169c2d488870ef2 0x15e1d780570736 0xebc3bc85f7051d)) (q (w 0xe2c19480cb078e 0x27043f54161821e 0x213c42b8921129e 0x1d142d385a90456) (w 0x1fc41c8854904ea 0x58434787a30faa 0x5bc087836f00ae 0x15e38087b90012))) (q (q (w 0x247a0b0c95104f1 0x13ec239849f061a 0x18c554416f89fa 0x18e18c8419152a) (w 0xc62155c1430c5d 0xd9627e84fb09a2 0x43c59c849f0469 0x2b8431b42358716)) (q (w 0x15e02b878686df 0x15de2c9865711f1 0x14b237ec4b915e5 0x11ec2e48625061e) (w 0x24c17b42f985f2 0xebc36842f78e7e 0x146c39f430f8296 0x1b5223dc6e10966)))) (q (q (q (w 0x247463b865f150e 0x8ac12a81fa8a37 0x146c63b86d70126 0xf1417b877508f6) (w 0x1c043dc80570012 0xcbc21082a685ef 0xd341a982db0eca 0xdec1c6837f172e)) (q (w 0x294c27484e7036a 0x215c1398ac11486 0x197c32b8c751086 0x1db42638be3075e) (w 0xf1633a87590ebe 0xf0e13983c304e9 0xb6606c82d90301 0x287a210c3c30009))) (q (q (w 0x1efa23dc7bb098e 0x7440f488450262 0x18dc317814508f6 0x16a442785830192) (w 0xf140e884210b4e 0xcc400480370166 0x15c04880df05ee 0x1db42a486d8878b)) (q (w 0x108633a87590ebe 0xf0e1cd83c30de5 0x8f41f4845d0a31 0x215c43088650bde) (w 0x7441e185a90b06 0xdc17b83c50842 0x1cdc1158afe847b 0x1b443ba43c38cee)))))) (q (q (q (q (q (w 0xf1c1d781050296 0x1b7439643c58ea2 0xb62187c30f0e2e 0x22f411c823b014e) (w 0x15e42cd85a3028a 0x150c32f86d10abe 0x19c43a184ab075e 0x6d4187856b03b2)) (q (w 0x1dd452182731582 0x24406f88ef0cda 0x15c1e183c5098e 0x1ee417b823d006e) (w 0x221c5f141458012 0xf0c1e281450b4e 0x15c3dc8009006e 0x268a0a2c23d05ee))) (q (q (w 0x2f1a16cc0930cee 0x8ac3ba830f902e 0x1d443798c770126 0x22f45d88274878b) (w 0xc3c32f87750b36 0x1b5c049822b17c6 0x1de2187c3c50736 0x221c5f183c7075e)) (q (w 0x5141e1830f0b4e 0x15c0048037047a 0x2320a2c2f70f72 0x18bc422811b014e) (w 0x2360e881e90c6e 0x8f633486ff0df2 0x9d404d80fd08a5 0x8f40828775117a)))) (q (q (q (w 0x197c421858f0b36 0x2405980df17c6 0x1c4c3dc80570662 0xdc0a286fb05ee) (w 0x243c786d28013 0x1e1c0a282f70e26 0x50c23488e88013 0x4161d78b5080af)) (q (w 0x3002004c0090f49 0x8f60db8145887e 0xbde31f812903d1 0x110c0d9852f02cd) (w 0x12608c804882cf 0x4a40d881a50a49 0x21144ca82730116 0x13f2187c5850b4e))) (q (q (w 0x24e21e1c2ff05fa 0x1dc54143c58e36 0x108656f897c878f 0x24e2229c08b1569) (w 0x64626982750322 0xc3a079c3b301e5 0x169c4228ac100ee 0x1024396445d8b0a)) (q (w 0x1bd427e82b108d2 0x146e1d7854d110e 0x149628688f50ad1 0x14341ee84190e5d) (w 0xdf4279896b0866 0x114c19c837b070e 0x1c7c2c285d90c0a 0x213c155851a870f))))) (q (q (q (q (w 0x14943958799070e 0xc940e887f30e46 0xdbc05383af0816 0xe1e20486168557) (w 0x13f40a1846907ee 0x1534443862f0dea 0x114e1d78bcf109e 0x18a154c4630551)) (q (w 0x41457c837d022a 0x1ed42fa8313061a 0x17dc154827d0f3a 0xdb4155850d08a6) (w 0x136c0e887f3179e 0x2a41d7840b064a 0x4545d0406386de 0x202c410816f0b5e))) (q (q (w 0x1bd427e83f7073e 0x153444386ab0c5e 0x102c0e887f3109e 0x5be1b780a9075e) (w 0x169c18788210f65 0x1fcc28688f502de 0x29c1d7840b03a2 0x2d5a0b7c36f0152)) (q (w 0x4e4149816702f2 0x102417c87cb1002 0x1344234819707ee 0x246427e8143099e) (w 0x221c355862f0dea 0x7443f9884f0a9a 0x2a41d7840b064a 0x4e43d5417986de)))) (q (q (q (w 0x5e42c2830f132a 0x102c0e887f302de 0xdbc05480a7075e 0x2f3c1b6806302df) (w 0x217c045819080c7 0xa14421858f0b46 0x102c16680a70cbe 0xebc192836f123a)) (q (w 0x1fcc03187750323 0x1492031c73f03a2 0x5be15a88cd02de 0x13f41588469070d) (w 0xebc2a688870dea 0x3f457c87b48553 0x259c2fa42ab81a2 0x17dc155c2ab00da))) (q (q (w 0x8c428682a90bb2 0x26c0a1879d075e 0x5bc15a86370c5e 0x26c155879c8553) (w 0x20fc2ff83af06de 0x143415485930b32 0xc020b7c23102de 0x267416982ef0092)) (q (w 0xa401b816f0076 0x8c428689c1056e 0xc02024c0090f72 0x354169806105de) (w 0x2b404d803b133a 0xadc11886ed06de 0x2704014804900c3 0x243dc82310a1a)))))))))) (q (q (q (q (w 0x24c408c8ae88093 0xb4c2f682ef0602 0x24ec01d899d0cba 0x1d3415b8169075e) (w 0x2704024874b0dae 0x1ee411880630a1a 0x1d22024c0290012 0xa3c47a85f90c1a)) (q (w 0x99c3a0874b064a 0xe2c06f836d179e 0x24ec45d828e80c7 0x2704056c74d0e96) (w 0x43c19480630a1a 0x1ee400482310092 0x23c4e240498052 0x8d61d7823482df))) (q (q (w 0x8c4024816f0cce 0x642024c7b90012 0x18720b7c1d10fe6 0x11742a6817911ea) (w 0x93437286df0daa 0x1fcc0b78775049e 0xc4c3cf417983a2 0x1d340c8c4190886)) (q (w 0x1d2c47a850d0e92 0x17b42e786f50562 0x93c255865d0cb6 0x99e36b874108be) (w 0x143437581910ddd 0x17b42e7861d11ea 0x1b8c26b865d0cb6 0x99c12b824914a2)))) (q (q (w 0x5e61b68bcf02f2 0x14340b78c5500c1 0xc0408c80d480c3 0x278c169809b05de) (w 0x99c3ba803b133a 0x8c42868257049e 0x3f401d8ae881ab 0x1dd45bf86e313c6)) (q (w 0x92452881b31736 0x35436b86ef0dda 0x14344e082b700c2 0x243dc823102f2) (w 0x24c0490052 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,954865386859462780),(1,1338767792904755849467804898082820),(2,2064508),(3,2398315446752919101445),(4,9371954901325375021183),(20,1144037463540572214),(25,9740061028098951421956),(26,9740205152083120300036),(27,1144037463540818073),(30,7969898772232433631384),(31,900821091886612632),(32,2292174757820739162940198795452420),(34,14942214005766452543494),(36,345768926170824872671984977448939588952092),(40,95668115996806),(41,13245230659421577183240),(42,175926222659593),(43,136904700715047),(44,12986944727635061776393),(46,101166412513425),(47,941353488532947089),(49,23204159875852995013267817074701484649286256197661),(50,72845197015620544632070284),(53,427414925790639929659021419506189495140375),(56,118780098020886115820675078),(57,119997251088368065889673222),(60,10330361346456203501573),(70,6288309573586095055525046531588102),(80,2576145813759862172041821817110553),(81,193138595101796555179694358532),(85,72544035706095530641711204),(86,4868347811700819969222726455296029),(87,10403119255),(88,463910897484898329),(92,2398315447851960950793),(98,6789090952340601839637),(99,292766414929166368),(100,20804198407),(101,572025878327336992),(105,7969822189595405746312),(115,12987079838376621940768),(118,572025877857476637),(120,1585320401322631191),(121,12987079838376688885791),(122,84628386370172851560062996),(124,9076626847213796245656),(130,12987079847173117673545),(134,12986944728737324965905),(146,119988322805682997972582406),(159,46732935602201),(160,11419197076555677939049360733958707010131013451780),(162,4686036006804832919600),(168,10847144907794660253730),(169,120960574455942),(172,1121523314097307816),(173,1878051627853062164),(174,126456052433063),(176,7748752075101346560786525692895264),(177,103669189516137335135698985),(179,279804977834492407918379769892),(180,72544035579970546920333364),(185,96768366002185),(195,128654404575399),(200,111225344823623436009480237),(205,1121499123700572329),(207,9372054006909886062790),(208,16040960191),(212,13577312601638340780073),(222,2271823009066154195719340926566406),(224,1085464828586475654),(225,8634107672321068671133),(228,1860053722890649650),(229,382836208453263382),(239,8052894075869057111319084940705796),(246,209461327536169),(249,99516071190612),(260,855785096552431766),(263,4686022492707550281778),(264,9372054006909684719814),(268,124830888935013363277897822),(282,626453277144398057208545812509),(286,4686036006804832919593),(289,6490608781232529090569229977190406),(306,9076640358562769789097),(312,2398342472200047820825),(318,67),(323,1613958),(324,199),(325,1728646),(333,126034354072502717410082821),(334,11953868503918762827780),(335,11953940561512800755716),(336,11953940565911115702276),(339,1053968221517553861),(342,8412688191692790612104),(343,124830667713696068486807634),(345,179227241021511),(346,1638599),(347,1884359),(349,292764215905878036),(353,99136086636484343517200452),(354,3925075450783760339352238204585725071915614214),(357,2150158272584468679683760567369732),(359,905332382189002761),(360,972888033718738953),(362,9187491972986214842504),(363,1387155418031472665),(364,65289853400927774845378614),(365,2271899778577775274351287710793772),(366,1679494),(367,1794182),(368,1925254),(369,128657491853447),(370,136903761535060),(372,6896326306411387140988765131210772),(376,8412688192243150422164),(377,15369666760),(378,125357748953229),(379,983017480915911197967628943364),(384,1080987069898653840),(385,136903694803128),(386,123160269373598),(387,1080995317913796782),(389,292763116193030185),(392,111225344855152481960067089),(396,2576145827663652890332513010057222),(397,12396716465226405969936),(398,12396716473473078755344),(400,1148520721598988442),(401,16712130759),(403,68725584339012),(404,3136239256746529652765),(411,139100771778741),(414,881516070650823149021578166292),(419,125908645748885),(424,14094708658024953077798),(431,8301994210404001357972),(434,7748194939520539322846663527235590),(439,572010482681421846),(448,12987079838376621506589),(450,208915598630941),(455,12987016787980898795549),(460,2150173130585465956269840052797468),(461,175928370536477),(464,140204443566176),(475,3813571721633825630475478056451228847646490628),(477,12913288357932669026334),(478,227057674960993),(481,25636626511),(482,572010482949857316),(483,1531270607113986067),(488,119695462409371970223448070),(491,255045572327589054522597621764),(502,125908377247917),(503,1876135),(505,14093884496544030056487),(506,14093884496543895805991),(509,4686035995256739479588),(511,14130701413602044723238),(514,8892371083905927143593),(515,9187518999530573209753),(516,1121527164602728614),(528,34155733486834876093431840),(531,10994759392781251469346),(533,124826092376219787239112746),(534,7),(535,8744815141316982169778),(538,1072079650509884784176798081030),(539,208915598811243),(552,1396172513293557801),(554,16980467941),(556,628950013591942883427355246765),(557,1139547608345083976),(560,272378244514564324465945534489),(562,1947304454500553425822304321011718),(568,4169428086951019880468),(573,1860125193092489266),(574,1148548761762881719),(575,905323042246541465),(577,32039596730626463573786628),(585,572019281995980873),(587,9298010296295671955500),(588,13208332683067894841382),(596,1945622115810689074),(597,14094150240809358467124),(603,16712130686),(618,1121499673456222356),(620,119997251088368065554128902),(631,38386973823956482095521812),(632,76472528043447319526809748),(639,14610172612439680614406),(654,14351864145614343290884),(655,14352044320389790793794),(656,8053089726611606117099180201844742),(657,14647012050793696116740),(659,14794766178158820032578),(660,14351918195407746891782),(661,15089733908562725355524),(664,2892119),(665,210022760964190),(666,187470423932953),(667,3547417),(668,227052842532889),(670,3350793),(671,4612235519708696518688),(672,292763115857453076),(673,14462598659850004201478),(674,1896082519909613618),(675,14794640053176776130566),(677,117110539198621),(678,3383639),(679,38388006882157006476976169),(682,3449113),(684,3121433),(685,1711436586065731685),(686,3186971),(690,3350811),(692,72544035579966148873822252),(694,3252519),(695,1720444884227678255),(698,3449129),(699,125737362078407040367517749),(700,3219755),(702,3350827),(703,3416365),(704,3547437),(705,3416373),(707,2398315446753187594260),(708,819723859242360886),(711,3547445),(712,1400637077976170516),(714,3449143),(715,2941239),(717,3547447),(718,3383611),(719,3416379),(721,3547451),(722,79),(728,2292179711696774761222180664901661),(729,14499618272979467206722),(731,3252549),(732,12064648055249806393410),(733,1441214007527866385),(735,267426484283635819374929559620),(736,3449161),(737,3481959),(738,4685981958109330366505),(739,37783433354953237272592409),(740,277332120402588647808542720046),(741,14610298737421724516418),(742,8264992624863697272860),(743,3481969),(744,15053020595190753755202),(749,37782068178780597851987990),(750,3449173),(751,12581233460404688822340),(752,3121461),(754,1387155418031357977),(755,72544035579957352780800028),(756,4685896368824883904544),(757,9334903784443023360044),(758,3514711),(762,1867876),(766,22951927815),(767,3514721),(768,1026915284315185189),(771,15385147566807795408932),(772,3449189),(773,3121509),(776,3383655),(778,3449191),(779,1884262),(783,2576128491667399616552897576304646),(784,103366643851412),(785,38387896287284599928447024),(787,38387564200847577683664928),(790,127006882062505),(791,170427993727014),(792,38387564200851425974460461),(794,4612235511464171552818),(795,170427993726998),(796,8412471988114417819676),(797,119697676230353639839383581),(798,8855464068462991482920),(799,14647012061241271173124),(800,2548021),(801,30240126713876),(803,170427993702407),(804,20771479616322655426023469252228661254),(809,3137845),(810,12215083159),(819,1277980),(823,1409068),(828,20737171488),(829,837765198806908986),(830,37783433336942139713888297),(832,1396148323769245737),(834,176480005865580),(838,292764215704526873),(840,1736788),(853,227057674756163),(860,4538385488073688784932),(862,1245208),(866,945879890841889149390168743991),(877,30830265051100522454581254),(880,9335025395928627650713),(894,76776124719558513741570246),(896,1376296),(906,69218973125754597615673497),(910,9335178527112722604205),(912,72543814291110806080848008),(922,623976187217670478344699256884),(924,136903493345433),(927,1474612),(937,1387164214124453908),(941,1490998),(951,1121496371229884470),(953,119988322720105808019898372),(954,1523770),(955,436900846270685209),(957,9335178522162772680816),(958,18611443550928946813727391438361403431),(959,292766414929133588),(961,3136239258945552908313),(962,4169256927073287872548),(963,1572928),(967,572025878662881309),(969,119686534126683053747314694),(974,1638472),(976,107598567378293647781240873),(978,1835104),(980,959367887847833757),(982,732934860717747141224803147812),(984,2398324453951972515860),(986,1966192),(988,248),(990,2029367045683283148820),(992,2080894),(1003,954858789118541908),(1010,15827815375333176713248),(1028,1531277205324603421),(1039,135802304004277),(1040,175929444278317),(1041,1585320401255530525),(1042,1540401503171698710),(1044,1540277806502961177),(1045,846776247694729369),(1046,1121531561642467497),(1047,75264709150077596566192168),(1048,1121502422235496621),(1049,7859159753297432559773),(1050,229256563884091),(1051,3449141),(1052,1876077),(1053,2150158270771006118228631549427716),(1054,103366241173525),(1055,3416405),(1056,2793793),(1057,3547457),(1058,169328482099220),(1059,3481957),(1060,4169428086948872208429),(1062,2629929),(1063,3383607),(1064,2629943),(1065,828759099802067089),(1066,959367887847833753),(1067,3416445),(1068,3121473),(1069,4612235510913945837593),(1070,25569009696),(1071,169328750534676),(1072,1387164214258737193),(1073,16175112365),(1075,107605761626497342771732516),(1076,1711436586065502237),(1077,563000536660877337),(1078,111225861386506195044180016),(1079,1955580069388444925960),(1081,1126035161471426738),(1083,3137879),(1084,517250301749840558460161341250384785702918),(1085,1108012515215204521),(1086,3137847),(1087,1008892082800304153),(1088,11806425149668885504025),(1089,136901815623861),(1090,1121520014622908569),(1091,3383679),(1092,1121531561441165465),(1093,1121513419365089433),(1095,116010826244244),(1096,8117540287062052610196),(1097,136903694672041),(1100,4685981958109330333737),(1101,38388006967750141697073197),(1102,9372067517708566831302),(1103,228702781046816),(1104,1441187617906696224),(1105,37783101313559911037378585),(1106,4612235510914550038560),(1107,1121531561441140889),(1108,11806425167262682292249),(1109,4612172457769041264672),(1110,8302007727800892956829),(1111,15772459181),(1112,135802035544212),(1113,107599010100150317097525289),(1114,136901480063124),(1115,2150158270771006118235229424582662),(1117,3137889),(1118,170428262178838),(1119,101716973527080),(1120,116556689047636),(1121,314470926117851349310339678249),(1122,959370087072440473),(1123,125908377215085),(1125,842274297536028825),(1126,16980418733),(1127,15369674953),(1128,2629941),(1129,1139511872942653613),(1130,196267188027424),(1131,314468810017930061360973086726),(1132,186922681532436),(1133,1876102),(1134,170428262178854),(1135,34155881083312061513310249),(1136,3416421),(1137,3023205),(1139,101166412267655),(1140,136905171460262),(1141,14056905430107817787460),(1142,423385097908404249),(1143,175926222889001),(1145,1612345298226061350),(1148,945879890841889149390168711221),(1149,1878069770600488980),(1150,208915598639163),(1151,1711437685778587693),(1152,2150098839976533167856543420432388),(1153,959366238378991769),(1154,208915598770227),(1155,1085468676877262984),(1156,176475173322772),(1157,139103590449325),(1158,75263491412734719762284680),(1159,4612235510914549817373),(1160,609123930057148854766536884358),(1161,65289853292827638014066824),(1163,9408947465916891193494),(1164,210015244730465),(1165,13134590746069945851940),(1166,210015244525627),(1168,208915598639155),(1169,3121493),(1170,309519165554800374005033672729),(1171,4612100385331193708576),(1172,20771236197695339505886262748581797894),(1173,210015244501043),(1174,1414200105942532138),(1175,12545173125541533229081),(1176,188022797279254),(1177,169882936098924),(1178,208915733127276),(1179,111225344855152483302383633),(1180,169328750534692),(1181,1720444884228038753),(1182,1121506819946389657),(1183,3121463),(1184,21476155457),(1185,89464311009554755215458312),(1187,114861087508179586827198500),(1188,25569009712),(1189,563009331411771440),(1190,563012080190840877),(1193,2629913),(1194,3514649),(1195,170428262178841),(1197,11806208963692498034720),(1198,12544168821175362166809),(1199,13134568225872584286281),(1200,103915996815404),(1201,1441214007527972896),(1204,1441214007527940128),(1205,2048768509300306193827614299308036),(1206,74357461193844301452730421),(1207,27917819952),(1209,1121531560635859097),(1210,14093884496544566927454),(1211,4169428086949006385193),(1212,16980582464),(1213,175926222757913),(1214,12987016787981905764384),(1215,31434469602905265302405128),(1216,136897654390880),(1217,74357461157846844609806505),(1218,4169428067157797126185),(1219,9335011869184880951453),(1220,13208440776058035019849),(1221,1955517018993661739016),(1222,170427993702425),(1223,37783433377473435439538224),(1224,188025011970115),(1225,9076626847211916255271),(1226,169328482099236),(1227,1531291499445788692),(1228,176475307655193),(1230,9187383881097264046233),(1231,842274297536200861),(1232,14056905430107817787428),(1233,7969952807730373886086),(1234,8302007727799416561821),(1235,7969952814327913685140),(1236,563017030140862484),(1239,1396146124611698710),(1240,2398292919958219440136),(1241,89464680070535919931039752),(1242,102816485318804),(1243,1121531562246611128),(1244,292764215905927200),(1245,292764215704551449),(1246,1711436586065600541),(1247,1711436584387567645),(1248,136904701575352),(1250,1121499673456353428),(1252,188026622459974),(1253,2398315445104255696916),(1255,210015244755038),(1258,4612235504314728464413),(1259,1080989263283986477),(1260,188022193176598),(1261,905324691513983129),(1262,1878069770264944708),(1266,14094420484829312180346),(1268,84633994675830989344940040),(1269,572010483352559648),(1270,119687825596956837415600194),(1271,1396172513025105961),(1273,208915733127260),(1274,127006881472551),(1276,4612235516959112183844),(1279,8855464075062946955301),(1280,8670825501389309190301),(1282,210560436576276),(1283,1387155418434150425),(1284,119997251088368065889599494),(1285,1720444883153936415),(1286,1540282755311919129),(1287,89464679944441726964629529),(1289,15369568341),(1290,108202698242202934377373737),(1291,279807093712908632553433726984),(1293,1720444884832100455),(1294,137455463710854),(1295,227057338966066),(1296,4686022496006085025840),(1297,4685981958109330366512),(1298,13577880128860883583024),(1299,123314344747336099095494722),(1300,4686022494356213743686),(1303,4685909879624168767513),(1305,123149664657433),(1306,210015244730447),(1307,1720444884831445023),(1308,2150158270771006118239079124484100),(1309,136903694672053),(1310,1720444884228038715),(1311,1441187617638129681),(1313,175926222905385),(1314,175926222774297),(1315,12148170806),(1316,7971828805501675551770195547144212),(1317,193520556695584),(1318,18858123296),(1320,1139514621720625180),(1321,175929444278313),(1322,238051851247657),(1323,1531270607986597908),(1324,153933775577095),(1325,175928370536473),(1327,99516339626068),(1328,1135039612617457708),(1329,89464348029139843910148101),(1330,980472087565787576298069237766),(1331,6346436628220253446184),(1332,517249969199395741771411336494911381028870),(1333,170436516528135),(1335,14020088513050473832525),(1336,8855288435223476666396),(1337,554629177676250378731163729936),(1338,1720444884832051247),(1339,9076653869361651925031),(1340,13134568228071808999492),(1341,277332120402588647808542720049),(1342,96725650673923516201844767),(1343,1711436583582261277),(1346,309521886043776919736875819033),(1348,3501383072076922303766703468594704344324210706),(1349,1400689310684733499),(1350,210560168116249),(1351,572010482949873689),(1353,101167352160404),(1354,38387564205351178317865007),(1356,1121520015763759285),(1357,75263897236613932058509340),(1358,881516070650823149022048067652),(1359,37783433377473433627410473),(1360,169882935853115),(1361,4685968447862754517065),(1362,196271215165548),(1366,262472608284849956899566780422),(1367,9076622342513851834518),(1368,210015244632115),(1369,11474370266987869290534),(1370,11363649242107861958661),(1371,1878047778421514265),(1372,102816686710957),(1373,3023169),(1374,11843318661460032880688),(1375,279807093712985193746897698841),(1376,175928370536479),(1377,1715938534814793778),(1378,1135009372893569078),(1381,10330613560679719968788),(1382,1441214009675620369),(1385,1441205211434975257),(1387,111225344864159682825420845),(1388,3578961113415845879828),(1390,111225344864155832655814697),(1392,170982581739542),(1393,572010483352281110),(1394,13134568224771864559652),(1395,1540401503171698713),(1398,188022797279302),(1400,106692389562950235456020512),(1402,945894393560868001294305779782),(1403,2029380556482165260308),(1404,12987016787982039982112),(1405,572025879401078816),(1406,1121531560635834521),(1407,7969952807730373927046),(1408,229256698241132),(1409,292751569643028488),(1410,238047824592932),(1411,4686035998008270135321),(1412,209465488916577),(1413,1121531561441304760),(1414,89464680070535919931039782),(1415,69827377766485),(1416,37783101295547711215804457),(1417,419240837358325359305714266051415610802180),(1418,567611759686263561220191520715571594469382),(1419,119997251088368065554096134),(1420,7708078285741688073339318464585778),(1421,2398315440155648008200),(1422,17114816570),(1424,1441205211434917905),(1426,1950094376470749225),(1427,980563363679120083354257047618),(1428,314474552895314696800511041572),(1429,208915598680155),(1430,1860056473280585831),(1431,326701314757180570288255003461004795748393),(1432,8302007727798946734237),(1433,170158797617887948390144828080598986915846),(1434,136904701427878),(1435,4686022494353596137494),(1436,4686022487209388245024),(1437,38387896215203361088258056),(1438,3837386678229071609881),(1439,15503646889),(1440,2576175533690902563982567602036761),(1441,4686036006804967432240),(1442,208915598762029),(1443,170432557146137),(1444,107598382910851808959569961),(1445,982954919004746136508650536964),(1447,14020912673430744506413),(1449,208915598762085),(1450,959366238379024541),(1453,1711437685778554909),(1455,10330505473189352775685),(1456,828761848849604756),(1459,16711024704),(1460,13134590746619634556964),(1461,4612235519711247114276),(1462,990910679573217414),(1463,123315045777658493968957506),(1465,8486367059600433004593),(1467,1121528257067319408),(1469,1121519460839981152),(1470,1121499123834855581),(1472,17114800224),(1474,102816686710932),(1475,1720444884832018479),(1476,1711437685778685997),(1477,17114800240),(1478,1107986675685277831),(1479,4381527900319562712592897033412706),(1481,1720563082667499590),(1482,208922578247805),(1485,572019281996030025),(1486,13134590743870720876589),(1487,12987079847173117517856),(1489,136904701305001),(1490,563003285439946777),(1491,69521647352055065318662244),(1493,1445673074249875476),(1494,107598235323386771469148165),(1495,1121532109049372820),(1498,2176963516271096414228),(1499,4501446951832281038873),(1500,1121523315909402808),(1501,572024229395660832),(1503,1711436584656314445),(1504,93546062451159088094922321490890741448934485527674884),(1505,314470926117855854012699901988),(1508,1878069770264682516),(1509,76775645018635406199291944),(1510,3726535067105235435561),(1511,136903761911961),(1512,2398315446753187569689),(1513,34714232178724922839074593154772590066843644985350),(1514,107599010140684363212816420),(1515,1080989268317118505),(1516,1080990369708310633),(1517,14094321378694710378550),(1518,115461271246279345634754612),(1519,170427993727001),(1520,8412616109903590531145),(1521,210015244755041),(1522,8855446054062535483441),(1523,8855247895676850700337),(1524,14056905430107817402404),(1526,11400650846886532259876),(1527,8486529193584326156325),(1528,176475307679764),(1529,72543814273084859612110960),(1530,4686036000205347094573),(1531,37782916796572980434305056),(1533,136904298930375),(1534,1121531561441288376),(1535,176480140107884),(1536,572025879401078832),(1537,1121496924341739686),(1538,2398342472200047796249),(1539,17614096554156082120668578286408024070),(1540,15385071002865149583433),(1541,1396172513025007638),(1544,117108257234972),(1546,309521886228262389718572482633),(1547,3579091724402445123609),(1548,34155733495842075348115488),(1549,1139540462862303419),(1551,1711436585461579853),(1552,12961311711839042777250506621497425924),(1553,170159961016922620890219972395906587910150),(1554,1121523315103834265),(1556,139103053717532),(1557,1585320401457225760),(1558,9335174019114578346012),(1559,1139536614839287852),(1560,8783315865663790818708450791825458),(1562,9187586551327168585897),(1563,1139540462862295213),(1564,1139545958205817015),(1566,170159296342097312103119500359980041125916),(1567,284361177756170221796309551647464946200717684679688196),(1568,16980582526),(1569,9224480051020600803506),(1571,1121505171081592934),(1572,16845856894),(1573,1121531562246709432),(1574,1121521659997356128),(1576,1148553159004086455),(1579,37782916828106973113630756),(1580,76473782318448895560229018),(1581,9408947465916823945366),(1582,1121523315909263513),(1584,1121520014555685017),(1585,1121531560635736217),(1586,175929444278319),(1587,37783433354957087979618340),(1594,4685896368824883978281),(1595,572010483352559645)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2320383,get4 s2320383 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2320383 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xca4118823500c5 0x110c3114061821e 0x270411a80ac80c7 0x43c19480610a1a) (w 0x243dc82310092 0x17a024c7870052 0x12e180804b02ba 0x43426781970589)) (q (w 0x221c2ff891909fa 0xe6c4dc85a70b5e 0x126024869080bf 0x199a02fc10f00bd) (w 0x2b60fd8061811e 0x18242ee8ae50671 0x4360cd873e81ab 0x1260248b0f0009))) (q (q (w 0x1a4206ac0d50c95 0x148426c40498092 0x17a0aec54309fe 0x17e1b780a9075e) (w 0x267416982a30095 0x12e11883670076 0x1d9c3b48b9b0eb9 0xd9c44586e08153)) (q (w 0x30942f3416f8462 0x30ac41d41798a1a 0x21444383c30d56 0x13442f488450236) (w 0xebc48c80a7099e 0x221c2c185ff0c6e 0x16a42d78017109e 0x43c1cd89b90b4e)))) (q (q (q (w 0x12c054816f02f2 0x8c4612850d0606 0x2401b87b906ce 0x12cc27840858092) (w 0x12c0b4809310aa 0x8c4612850d0606 0xdc04287b906ce 0x1d92042c0490012)) (q (w 0x166c04640a7919e 0x1e3c5f1865f0b1e 0x1dac3db86a31032 0xdc3a783310166) (w 0x24f2046c0850092 0x3420b7c2d30936 0x26c2d380911282 0x17c1b782190de6))) (q (q (w 0x1f8c35387bb0fa2 0x5bc025405f875e 0xd9c407805f0076 0x12e61282b70462) (w 0x2f8c32f8c310cad 0x8c41b38889095a 0xa40e8804b098e 0x2340048085006e)) (q (w 0x229a014c73f0092 0x24c11387b91162 0x1e1c02480090052 0xde04484648053) (w 0x288a014c0290f49 0x29f401b40498366 0x163c2d1827503d6 0x197c0dd81ab1086))))) (q (q (q (q (w 0xde2698a3d1446 0x11bc308888715e9 0x16c07f815c8097 0x17e139827518ca) (w 0x3a451b887d0c6d 0x18ba042c2750486 0x236427888707e6 0x221c0e483f50c5d)) (q (w 0x18ba0aec1d1109e 0xf5c08d84a90b36 0x1dc1c183930282 0x21449a89f3001e) (w 0x169c3228995108a 0x2754107815d0b0a 0x23e2042c4c703a2 0x24f208dc84f110e))) (q (q (w 0xd544e7416f8346 0x213c443815d0c6e 0x113457d415d898e 0xa601487c082f3) (w 0x18bc02d81931841 0x18dc033827304ea 0x301c139400f801e 0x19e0478b6080b7)) (q (w 0x13ea02dcac100b5 0x1af2107c4d1075a 0x11dc2a342198052 0x133c27d84f90766) (w 0x83c1ce85f10a4e 0x127c26782e8841f 0x90e43f8274846b 0x221c2d585fb02c1)))) (q (q (q (w 0x24aa0b0c5510aaa 0x13ca133c5a7110e 0x7ba147c3a708ce 0xecc18c41ef8942) (w 0x169c25083bc8547 0x44c041827515b2 0x37462142a98432 0x12ec0f28a0118b2)) (q (w 0x1e92147c4db051e 0xb2a154c6910552 0x13441f083df0882 0x83c1e442ab893a) (w 0x17fc2d388871856 0x2941b7420f8b5e 0xb362e18556858b 0x2f240f583831471))) (q (q (w 0x9406142ef8b06 0x30c0a18172804b 0x16ac427855503fe 0xe5406541738b4e) (w 0xaa6154878683ff 0xa8e27c82a309f5 0x7d60f0821b03e9 0x19ba17cc2a90e7d)) (q (w 0x133c53a430190c6 0x17542e985b30a52 0x15406043038636 0xafc151830280ab) (w 0x78410b88d28547 0x295c13f82a28607 0xf0c0618341132e 0x221c41f855514b2)))))) (q (q (q (q (q (w 0x39c2d385a90b56 0x20fc4cb42a3879a 0x3cc59c85f9061b 0x16406140f38766) (w 0x16ac2d785550bfe 0xc3e441875a80b3 0x17fc08980f30545 0x55c30b40f38b5e)) (q (w 0x1b4277830e82af 0x2843ad42a38c42 0xc3e08989ea8143 0xa8e151831b8eea) (w 0x3ce1cd805901e5 0x1ee410c82a305f1 0x1f408980f28547 0x95c37880f38716))) (q (q (w 0xca617c82a30432 0xd5612484e30001 0x2cfc37780490dd9 0x294412b83550a1a) (w 0x162024c2490eea 0x148c2a38a270102 0x3642b085630aca 0x8ec0cb812102fa)) (q (w 0x22f446e809d125a 0x39c02486d903b2 0x221c2ff8a0b09f2 0x169c2d7884f0b3a) (w 0x1dd4269811304ea 0x1b7c3728a510492 0xca407982570cca 0xbe410c80290546)))) (q (q (q (w 0x2eac13c40498f4a 0x39e263885a80b3 0x1b3a06ac0d509c9 0x3ce0248029161e) (w 0x24aa012c0810049 0x65459b412190ee 0x2ae433741938326 0xcc407380f2832b)) (q (w 0x1dd2073c4f504de 0x78c4cf40f3832a 0x1240738004832f 0x12627a826f0662) (w 0x2be2073c5ff1495 0x1243d242199176 0x213c44386c48093 0xbe608885428547))) (q (q (w 0x260a194c249092d 0x110c5e14355897e 0xe0c274436f825e 0x224c5fd862c86fb) (w 0xa0414283f8870f 0x1bac033872a873f 0xece22588d6874f 0x1b8c47f80670e45)) (q (w 0x2a945ea43bd8f92 0x203a1e4c293087e 0x264c0e443d79382 0x72630883cf0932) (w 0x18a21f9c1b315ad 0xfd61f984431812 0x102e325860912bd 0x732229c8ff089a))))) (q (q (q (q (w 0x20ac169818f063e 0xc8c01d847f0332 0xbcc49e83e9095e 0x63e289836b0986) (w 0x20b401d83230559 0x148c3c9853e8333 0xcfc04380750006 0x18241ee84a307a6)) (q (w 0xe5432583c90bba 0x106421f829310d2 0x22745fd89c08007 0x1774304833c80eb) (w 0x10fc14984e70c96 0x10640fb806d010f 0xb4e0db8a20839b 0x21a201bc1d3006d))) (q (q (w 0x10541b7431f90b2 0x7fe08381fe867b 0xbbe42b843705dd 0x24d419fcb2d0c89) (w 0xf262ac80bc86df 0x20c55b829505dd 0x3a14ac86b0726 0x22643b642ef81d2)) (q (w 0xf4e3898815101e 0x185c22ec8990eb5 0x6ec0808b3288bf 0x319413a84e9086e) (w 0x119e2638a6f04e6 0x215c422833309d1 0x286c32f86570b1e 0x75416b4333810a)))) (q (q (q (w 0xf54215858f02fe 0x29a42d986450ca2 0x6ec2a185790366 0xe0c0d581010c92) (w 0x106c588417f94de 0x17d21eac27f0f56 0x24d4219843f07d2 0x6dc13985a910ae)) (q (w 0x3ac0dd84648857 0x273c139827508e6 0x1944443884309f2 0x1c0223bc4c70c8a) (w 0x153c3af442b8856 0x125e10d873e88ff 0x126e13f828507b9 0x13e44e783770b91))) (q (q (w 0x167444386810476 0x12a60ec84c7109e 0x100a215c42b0f69 0x12201c3e9144a) (w 0x1eb41f9442b8856 0x16ac2ba81b7025e 0x12be20d85ad0b9e 0x10aa25fc10114c9)) (q (w 0x135e024842b8a26 0x41c03e83c910d1 0x14e0298a148793 0x2dba26cc5130091) (w 0x10ec53d44ef8a56 0x76c0a844f18896 0x213c2b6898d040a 0x64c0d8864509fe))))))) (q (q (q (q (q (q (w 0x2942638bf511fe 0x165432c89e482a3 0xbfc17e8a288327 0xbf423f42fb85f6) (w 0x146e19282fa88ff 0x28fc52183b909fd 0x19444438843139e 0x4440de45218c8a)) (q (w 0x149613a82730202 0x7540eb813d0281 0x179449a88ff16a6 0x17742c7864b05ae) (w 0x4b453045298bc6 0x14be44c874a8a5b 0x294a29fc95312f5 0x1d322a3c8370b56))) (q (q (w 0x143c26b452f8a5e 0x166c4c644d78092 0x1b1c26381cc8a93 0xdac36786bf0d96) (w 0x155e0d98c008a9f 0x1b1c3598559887e 0xfd22afc6cf0d96 0x10fc20543f58826)) (q (w 0xfd439984c710d2 0x226c39543f588de 0x11bc20983f5100e 0x102e600880e87eb) (w 0x1bcc37584530da9 0x6cc5a143f587ea 0x1f443e487230ac3 0x10fc20543f587ea)))) (q (q (q (w 0xfd4407880116e6 0x114c39743f584de 0x20543e688031016 0x157c46589c107ea) (w 0x78c0cd82290a9e 0x1acc2b086c887eb 0x2ee436786cb0d8e 0x66c1fa83690332)) (q (w 0x1b3a1fac2290662 0x10fc002454f8ab6 0x28f432b88e112be 0x1f4453f83bc8abf) (w 0x135c114854f0abe 0x28f432b885709a6 0x2e2453f83a6877b 0x6621d3c8070d8e))) (q (q (w 0xe9c1de854f06d2 0xcc451e865710ae 0x134c26b82290092 0x1afc2b78002874f) (w 0x191423b8bb9110e 0x1aec360854f0d92 0x1241df86cf0cc2 0x135c11481e702be)) (q (w 0xc23b43bd89a6 0x10fc20589350356 0x203c3ee869b0f5e 0xdac0cc89c10f96) (w 0x1241df8331077a 0x135c11481e702be 0x2002001c3a709a6 0xe9c00186c718ba))))) (q (q (q (q (w 0xe26b82290092 0x3fc5c381bd04e5 0x32c44388430216 0x29fc1ca86450ca2) (w 0x114c39780670dde 0x6644e087cd1016 0x1f7c40186cb06d6 0x134c00188150d3e)) (q (w 0x12419883f50eea 0xe26b822902be 0x8a4002889b0329 0x1c8a065c46f081a) (w 0x131c21f81cd0aae 0x140f1819b0452 0x203c5b9814481ff 0x9bc06580ff1772))) (q (q (w 0x32e2fa819b0452 0x195c42b855b0009 0x3fe3ba84d3147a 0xa4c04380bb0591) (w 0x50c46e8766810f 0xda45dc81711126 0x12240d180870f3a 0x13e41398275090e)) (q (w 0x213c44388430b82 0x156c32286510c96 0x134c26b82290092 0x64c4c640bb8eea) (w 0x27043b68bfb03b2 0x2ec40784b9070e 0x135c114804901fe 0x32c2fa877509a6)))) (q (q (q (w 0xe00184d70092 0x8144ec83f709f1 0xda44498769014a 0x135c02484530f9a) (w 0x213c2a68887098e 0x1ed205dc8ff0c8a 0x221c27c40038006 0x10fc26389350c8a)) (q (w 0x224c3b340cb88de 0xdac23b89d503a2 0xefc364869b0e96 0x221c51a84d70092) (w 0x131c21f89350c8a 0x1ad4076847681ff 0x3fc4e0836b0bfa 0x19142a68887146a))) (q (q (w 0x131c02483bf126a 0x17a076c0cb087e 0x1202fc8430b1e 0x275423b40ed81da) (w 0x131c21f81d1126a 0x198436086b50d6e 0x3b411882210d9e 0x3b626b8049077e)) (q (w 0x18fc58984bf0b75 0x179416b813d0256 0x3fe34d87af0e96 0x1d043ae81d105ad) (w 0x21c07f8bb91746 0x11cc243848901d6 0x13e44e7827304ea 0x210c2c785c1146a)))))) (q (q (q (q (q (w 0x1914328864b110e 0x131c26b8049126a 0x3b406580ff887e 0x1cdc36d88288217) (w 0x2c4a0a2c54d0ce2 0x211409e812b0cea 0x21c0a280830bca 0x12240dd81010936)) (q (w 0x9cc13a8473090e 0x17043048a3509f2 0x192c44388430b1e 0x131c49a86450ca2) (w 0xbe2043c0cb087e 0x88404341458202 0x42e07684d70216 0x1f420c9c3691125))) (q (q (w 0x656041819308e2 0x6f60e88a8d1435 0x72c2c9883f0469 0x74404180a5131a) (w 0x23b402483bf039b 0x1db40e881bd046b 0x65626b8049032a 0x72c2c9883f05d1)) (q (w 0x11b419280a5131a 0x1241df84f909f6 0x74454681d10106 0x1db40e88235037b) (w 0x1d440ca880f1746 0x3b626b80ed0216 0x3a431b8c610ec9 0x21a40dd81ab08ca)))) (q (q (q (w 0x166c42b827304ea 0x286c32f86571086 0xdac11889c11002 0x135c02483bf0d8e) (w 0x3a626387db0d2e 0x2f24139817f04e9 0x197c32b884310ae 0x20c263846f1436)) (q (w 0x16ac32584668217 0x2e8c3b28845106e 0x3a4041810b1002 0x1a5c3d587db0e92) (w 0x135c11b80ed100e 0x8c44e040e98006 0x3b635a874b06d6 0xddc06c855d0acd))) (q (q (w 0x1dc044823b022e 0x6ec076885f03a6 0x273c139827501d6 0x167444388430b1e) (w 0x32c27386450ca2 0x135c02483bf087e 0xdc1eb40d989a6 0x1b3c3a8836b0462)) (q (w 0xefc06c86a70fc6 0x3fa06cc4d70092 0x135c06580870442 0x2e8c0de876c810f) (w 0x16144438a3d101e 0x3640438751140e 0x2002043c4d309ae 0xdc1b582311382))))) (q (q (q (q (w 0x1f6c34b83bf0d8e 0x273c1bb8878806f 0x221c325823b09f2 0x4442c288370b3a) (w 0xdc3c18a070202 0x1a5c3d5874903a6 0x1dd42698087100e 0xc26b804901d2)) (q (w 0x12463086ca806f 0xc94042408789ae 0x135c0af83bf010b 0x1243d987df0d3e) (w 0x364043876881b3 0xdac11889c11016 0x21e26b80490d96 0x257c5d68c3f07c1))) (q (q (w 0x162c41b88470c96 0xc9c294892f078e 0x2ec3e6840f0526 0x135c0af80490326) (w 0xf3c3d987df0d3e 0x36609f87688177 0x160c2bb40bb8176 0x12e45d18769108a)) (q (w 0x21c04180bb1016 0x2054401874d098e 0xe26b8003006e 0x1ebc01bc05f08ed) (w 0x221c51a86510d36 0x131c21f89350c8a 0x7440e688ec80bf 0x286c3298a06810f)))) (q (q (q (w 0x72205dc4c70216 0x3a6158854d1392 0x2bea001c4d90005 0x3ae22681510202) (w 0x13e40a184690811 0x3fe4278887040a 0x42e11882290d69 0x150a08bc229066d)) (q (w 0x156038814500aa 0x166083807d00b1 0xe024850f0005 0xfa0a8c2b91426) (w 0x64c3ce417f8452 0x195c2198b00832b 0x6f62638a1b07d2 0x9bc0c786cf0d96))) (q (q (w 0x726085873f0662 0x187a0e5c1bd0ed9 0x28341ad81110706 0x32453789f3086e) (w 0x215c2f6827518ca 0x195c32e88430b36 0xc942638a1b0cbe 0x20fc46c41cd814a)) (q (w 0x14d446c42358cae 0xa3411a8a1b0942 0x26dc5d783eb00da 0x1240e581cd0fa2) (w 0x72e26b80030452 0x1dd449a893f1179 0x1bbc1f481970866 0x20543b481ff014a)))))))) (q (q (q (q (q (q (q (w 0x135c00182290396 0x8d416880be832f 0x2fe32f8537014a 0x76c0a783b900aa) (w 0x17b44c68205141a 0x197442185370b36 0x2941b48bdd0cbe 0x1d4439b8741098e)) (q (w 0x65c39e86710e86 0x6541f882b70392 0x12426b800302a2 0x656114873e80ab) (w 0x144c024850f00a9 0x221436540558092 0x146c17741978ed2 0x265431b80c9073e))) (q (q (w 0x166c2e18275108a 0x197c32d88430b1e 0x72623784c71436 0x1d7c33a87590175) (w 0x194c42241cb8eda 0x1afa0e6c4c71436 0x9ca0ffc193110a 0x286c32f884302de)) (q (w 0x1adc3ae876d098e 0x122c49a416f83fe 0x2342d3864504e6 0x5bc00284c70392) (w 0x23602484d700aa 0x1ecc40a8085032d 0xefc046869f0fbe 0x15426b815f0092)))) (q (q (q (w 0x131c199408582a2 0x198435d86c10d6e 0x8c411086cb0d9e 0x57c02483bf010a) (w 0x2ea042c05509ae 0x1f443e186870f36 0x2fc0438a1a811b 0xda444981cb039a)) (q (w 0xadc04183bf011a 0x224c06c408387e2 0x12404187cd06d2 0x2140a8805509ae) (w 0x257202ac0490a1e 0x10cc14689351246 0x152041c3e907d6 0x1b2202ac0490a26))) (q (q (w 0x884442808580ea 0x2361188074810f 0x21e04387670d6e 0x3b4085818f0109) (w 0x2ee23b8b94810b 0xefc3ee869b1016 0x198436080ba817f 0x2fc03a82310d96)) (q (w 0x7441df84c713aa 0x154043826f010a 0x13d402484d70006 0x23440740858662) (w 0x12427a80850d9e 0x21602a800309ae 0x65427a80750c2d 0x135c024800300aa))))) (q (q (q (q (w 0x404088831880eb 0xe4c1c1827509f2 0xa5443585a90cae 0x1f7434d87af1016) (w 0x1240c98ba30f96 0x131c042805509ae 0x129c041405580ea 0x24d4328858f05ae)) (q (w 0x15409f87690b12 0x1404280750006 0x12428980490a1e 0x1263228b948007) (w 0x2e2202ac0030f71 0x9ca03ac1b31292 0x221c42184f9090e 0x16ea041c6450ca2))) (q (q (w 0x6fc02840858222 0x7aa02ec17100ba 0x1de03b808783ae 0x87c046c3550c2d) (w 0x2fe12485ea8177 0x2ff206cc2b917c1 0x12f448b40ed8646 0x54625e8c5a8217)) (q (w 0x31620b7c4bd18a1 0x6436d418f89b6 0x726127828e832b 0x6620e5c28512d5) (w 0x4fc5a0419986da 0x6be0d7833c827f 0x7fe127824d0da9 0x213c239814906a1)))) (q (q (q (w 0x317428c4235910e 0xa3e2038892846f 0xa561c5810f0841 0x213c4438ab11319) (w 0xb46421897a8593 0x41c4408a6704f5 0xba6001874e85af 0xbe600c801707f9)) (q (w 0x7da18cc0951525 0x1af40f0805503e6 0xc8e208867c83e7 0xf3c1f0860b09d1) (w 0xbb454443278822 0xcf602a86908667 0x22640db8b430ec9 0xb6644c82d886a3))) (q (q (w 0x7cc16c86a115fd 0xb6635e833d06ce 0x268a1c1c1ad17e9 0x144c16c82370d3a) (w 0x138c1b384f504de 0x2435e833d0126 0x57c35e84f504de 0x226462e880e846f)) (q (w 0x144c287876d102a 0x9bc0af82370012 0x2635e81f309ea 0x130a0f9c66b15fd) (w 0x24c1b381f3175e 0x1ee435e833d0012 0x7ce11586bc8013 0x215c5908ac117a5)))))) (q (q (q (q (q (w 0x8de32f86571086 0x2600481f30f71 0x10fc25289a11269 0x7ce263841b153e) (w 0x7ca16cc36b0051 0x88c444436b8266 0xe7e33b828a870f 0x1cfc09981f30f69)) (q (w 0x24d401b8650874f 0x19a437f870f0c7a 0xa41df83a70e0a 0x144c39f84f504de) (w 0x1af427a826f0052 0x38a01bc5f50012 0x34437782f50caa 0x3841bd83531616))) (q (q (w 0x27cc03684ad01fa 0x19144228b1904ea 0x7440ae85850b4e 0xb6406588930ed2) (w 0xa42898231098e 0x202a068c4f504de 0x30941df80d100be 0x9bc01480370a26)) (q (w 0x1af419e873f09ea 0xbbc31b405f8012 0x163c2cd8275132a 0x73450d865f1086) (w 0x200440188930eca 0x17c34b87ab0fb6 0x131c01b8c250a26 0x13d4137802905b2)))) (q (q (q (w 0x2435e833d0e7e 0x2f34287876c806f 0x23444ca405f836e 0x143c00240d19042) (w 0x1af427a826f0052 0xffc27c4037806e 0x38e41c8c0081c3 0x137c27082a70695)) (q (w 0x1ecc59741cd8962 0xbbe22e851308fe 0xbba0aec15d0091 0x13d413780290e72) (w 0x2435e833d0e7e 0x1ce40ae86fa85df 0xcf401b873f05de 0x7a2177c0090d7a))) (q (q (w 0x164c40a85830a5a 0x1db40e889ef1132 0x1cfc17787130e72 0x2435e833d006e) (w 0x13d413780290a1e 0x6dc07142ef8d7a 0x12e415a82108697 0x13d41a5880f0423)) (q (w 0x231c49a43a7919e 0x2c944b68651056a 0x20543b484b9098e 0x143c39f83a71016) (w 0x144c13784f50052 0xe9e13784f50052 0x221c317805709f1 0x1c4c2638049109e))))) (q (q (q (q (w 0xe9c37d870d0a1e 0x1cfc01482ef0e72 0x9bc27a80090d7a 0x122177c037067a) (w 0x1d0420982b10096 0x18ba1d3c74d0ea2 0x68c0b881431566 0xac402585a704e6)) (q (w 0x6f43b687d10826 0x20521dec89308de 0xe9c1de819702ba 0x68c2198c0082bb) (w 0x18bc0a1817107d2 0x1d9c4078049109e 0x143c38a815d0e96 0x3b444980290a26))) (q (q (w 0xdc1778231184a 0x9bc35e82d9067a 0x263dc800909ea 0x16ac52988ef05b5) (w 0x108c2e58073106e 0x13a41c284f905da 0x10d4328865f126a 0x136c38e4037898e)) (q (w 0x283c580857280e7 0x14fc061415d887e 0x2408388b500da 0xb244fa820482e3) (w 0x2ca20cbc0a5109e 0x113454242d9889a 0xbbe0528b3a85b7 0x13c219eca5f03f5)))) (q (q (q (w 0x2bec4bf84f9075a 0x44c2638237160e 0x2741d684ee846f 0x44c5818b0715f6) (w 0xe9e129833c813b 0x1a421d6c0030e89 0x112c1db43bd8006 0x2d4c5c380b703aa)) (q (w 0x19640f881e907be 0x163c47088570bda 0x186c30986190c2a 0xb40bb814311e6) (w 0xf3c2638023004e 0x191205bc2b1081e 0xfec4f984a701d2 0x51c3b940e9898e))) (q (q (w 0x14dc47983d10182 0x191432886111086 0x131c19389f3052e 0x273a0bbc1070062) (w 0x221c1fc847511ae 0x51c05142978c22 0x15c403c80c102d6 0x5dc1cb82970aa2)) (q (w 0x41c4bf81a7036a 0xac40188411079e 0xdcc1958356828f 0x112c17385be82d7) (w 0x11d41cc41778522 0x1534308816b07f2 0x6d60838b0282d7 0x12ec1b084970985))))))) (q (q (q (q (q (q (w 0xbe41668a58852f 0x41c20883cf028e 0xbfc55187d8859b 0x1e9c1c8832685cf) (w 0xb9c26382cd04fe 0x94c41942cd8822 0xc9e1d78b0685f3 0x17340f0821b1065)) (q (w 0xd5e19387470dd2 0xb362638323059a 0xebc48782f90dc5 0x1c8c3e381e10436) (w 0xc8c14b82cd0e82 0x256c47942cd898e 0x191432886111086 0x148c04f835a85f3))) (q (q (w 0x112c2e5848302c6 0x139c5a9838507b6 0x49c09a810705f2 0x144c3a641638562) (w 0xd84261821b06b7 0x58a1cbc4bb0196 0xbe45ad86930f4e 0xb9c00484c7020e)) (q (w 0xc8c1cb83570822 0x241de82cd098e 0x1f1c63b8774859b 0x2d5428982450dc6) (w 0x1d0439181e11106 0xc8c1de82cd0f9a 0x9d2166c0cb098e 0x51a173c943109a)))) (q (q (q (w 0xb9c3af87590cea 0x58a0a3c1070062 0x51c26380b10cea 0xbf4230875e828f) (w 0x14c3ac416385fe 0xc4208828104fe 0x1d8c1b089a480a7 0x1c6436c832704a6)) (q (w 0x14c0a380b10e6e 0xc8c20883cf02c6 0x273a029c009098e 0x51e51f8a430766) (w 0x169c32c84e716a6 0x164c427859510ae 0x1a1c3ae80a51816 0xef416680530f36))) (q (q (w 0x2202029c009098e 0x1cd2166c43f17fe 0x1d342898747075e 0xb3406f803102e2) (w 0x25445a42e78012 0x86c25d8c4a85f3 0xe0c19385cc85ff 0x199a191c0091066)) (q (w 0x1cfc45a8357812a 0x6d2173c3bd05ce 0x29458141b5814a 0x6d43b143978ed2) (w 0xb341cb85130f1e 0x3920dac031020e 0xe0c1a98a7105ea 0xe5c04a83a301fa))))) (q (q (q (q (w 0x8f4018874d0dde 0x6d60da83610a26 0x1f743d782370fed 0x57c0ac42378d36) (w 0xc420e815d046e 0x1d6417787a682bb 0x1fdc04e8766846f 0x49c0ac869b0fba)) (q (w 0x6d411b815d026a 0xc40af84c7056a 0x1d3445686ee813b 0xef4173809c826b) (w 0x1b8a04ec0530012 0x144c3e682cd05f2 0x1e3c19186e282b3 0x78400481590f8e))) (q (q (w 0x1dd20acc3bd0436 0x10ec04a84a9136a 0x2bec37185a70896 0x1f1c089878f14b6) (w 0xe0c3e687230a26 0x1e6c0ac875d047a 0x24029809d0e82 0xbfc1ad4053877a)) (q (w 0x5663c787f8813b 0x23fc32888430485 0x241c011817082bb 0x24384815d0e52) (w 0x5643c7821b01be 0x1e3c3a341598196 0xbe4374415982b2 0xc9c3a34171864e)))) (q (q (q (w 0x32c04e815902e2 0x2e8c380409d8012 0x14c1de809d0c2e 0x56619387c6813b) (w 0x53c2d3854d076d 0x9d4225843b029a 0x2941588afb167a 0x1ecc34f8027005a)) (q (w 0x103c0b183970ed2 0xb60658513079e 0x1ea20a6c5130e1d 0x144c09a86ef0966) (w 0xd6c1b0814d0452 0xb6065802d020e 0xb409ac5130f99 0xc9c3d2402d8196))) (q (q (w 0x2b8a0a7c009029b 0x1cdc3a38163814a 0x24016814e82e3 0x6d659886d2805b) (w 0x18f437b8afb020e 0x19a437d851301d6 0x8de1b086f90e0a 0x1cb40838b310dd9)) (q (w 0x1d9c21f80eb15f6 0x2704405869b0fba 0x3ae1b082290a26 0x1d34121c6450ab5) (w 0x1d2c052851301fe 0x131c11b80eb0e6e 0x3fe193870881d7 0xad401680eb029d)))))) (q (q (q (q (q (w 0x27402983bd0012 0x14e1d18b6c805b 0x594102409d8516 0x3ae1778ae1182e) (w 0x53e33983610139 0x25fa016c02d0be9 0xbd41a942cd835a 0xbbc5708b4685cf)) (q (w 0xb6016800485eb 0x1ed217fc2291381 0x242413a43238a26 0xc8a1cbc10700f6) (w 0x7ce016813303e6 0xbf400a86ab1629 0x2c1c58185a70b52 0xc43d2811314b6))) (q (q (w 0x56409984c70012 0x7ce016800903e6 0x1a6458d809d0dd5 0xf421d9c3610062) (w 0xede2aa863f0b56 0x41c03d80c310de 0xecc098809d0dd6 0x1a643ed87ab0d2e)) (q (w 0x1f241b080090062 0xf1e19387f48767 0x241de81f30766 0x144c3b441f3805a) (w 0x1d8a1e8c13f0767 0xf6e19383d7827e 0xfd63b28327027d 0x106449a8be918ad)))) (q (q (q (w 0x224c38743f7887e 0xc8a1fcc3610a26 0xc5c4c7432387ee 0x4c16341bb8376) (w 0x12241dc8b130032 0x13ec139849b08e6 0x170430483c309f2 0x192c44388430b1e)) (q (w 0x6ec49a86450ca2 0x4e263843f0832 0x2d4c1c281d70281 0x160c42b81eb126a) (w 0x41c03d82750b52 0x66095813d0272 0x4f4095801307f1 0x1c0a18bc0090646))) (q (q (w 0xef41b083171126 0x2c1218bc1f3005a 0x28d417d865f094e 0xc8e2d48a5a85f7) (w 0xb1c2eb81110639 0x16f405b8b1704ea 0x5ac0e385850b4e 0x3a416c81770e52)) (q (w 0xe5c1e782b1081e 0xfdc19387f90d26 0x2dc20287f6816f 0xc9c38487f90442) (w 0xbec1fb84bb0662 0xc9c3d340b7898e 0x39a05bc009016e 0x28d43ec865d0226))))) (q (q (q (q (w 0x210c29240e7898e 0x23cc070861b08f2 0x1fdc0a182b1081e 0x8840e384051806) (w 0x1a4c38487f90e52 0x4ac07383270026 0x2405b8139027a 0xef418b8159098e)) (q (w 0x7cc15a802d0012 0x265450f8584816f 0xbec1d981d1027e 0x3861df84c707ee) (w 0x2eda074c3bf07a1 0xa0c142875903a2 0x197c0e8854882b3 0x5640748a350ebe))) (q (q (w 0x38409e812b0026 0x4fc3ae4013898e 0xefc00987c30f36 0x39c0ac83da8027) (w 0x2dc00980e1898e 0x224a009c02d0012 0x2438583c706c2 0x4c3d587db07ea)) (q (w 0xb41de800903e6 0x1ec15d4013800a 0xd2c3f6402d820e 0x4c41db40b78006) (w 0x1ec58d886f0186 0x1bc50440e7820e 0x4a074cb17024a 0x4c614b812585e6)))) (q (q (q (w 0x1f3440580b10ed1 0x12d20acc70108be 0xfac1a18349039a 0x10020b5c1e3136a) (w 0x221c27c8469056a 0x1cbc0d682730b4e 0x12e40b584c70696 0x1d4387417786c2)) (q (w 0x12e40b581770dee 0x566289836102b2 0x8cc28989c10a5d 0x9bc0ac86f90e6e) (w 0x2409883610166 0x100a098c1250026 0x173c0acc16d0286 0x1d2c2d585ad0aea))) (q (q (w 0xc42e2841f04e6 0x1d0437c874d17ce 0x2425d85131476 0x1dd409283610026) (w 0x2c43e6416b8262 0x202a0bbc5c50ed2 0x71e28981770696 0x12e4018841f02b1)) (q (w 0x2cc43774159836e 0x169c477897b0e5e 0x144c1a587690546 0xd8426381c70972) (w 0x1bdc4bd81b4838f 0x288c32f81b31086 0x2cc437b41b59436 0x9cc4bd81b30da6))))))))) (q (q (q (q (q (q (q (q (w 0x1c3425c82a30b4e 0x1bec289870f036a 0x6d61b084c7038e 0x144c4e081770e95) (w 0x5ac0da86f90466 0x2cc13781310eea 0x4941b080130012 0x5ae263836e8263)) (q (w 0x1d9c5b987b10dd9 0x8120b5c26f02d6 0x1bbc05281070b22 0xfa4219816b0ed2) (w 0x7dc4e0806d012a 0x8a40f1819b0286 0x224c059817f0a26 0x53c36b416b86c2))) (q (q (w 0x1cfa0a7c275020e 0xfbc0bf416b82d6 0x144c5ee41778166 0x131c4ab85950cb2) (w 0xa9c1978052836b 0x1c5c1f583e908ae 0x9cc4bd81b30dae 0x144c41782a30b4e)) (q (w 0x19cc39b81b50972 0x224c0b5877502ee 0x4c004813102be 0x14e0928361098e) (w 0x286c36982d10cbd 0x1bb2098c4c705a6 0x1f743d7869b006e 0x192201bc1310e1a)))) (q (q (q (w 0x9d413989350202 0x195c42188570926 0x19a437f87030cbe 0x131c1698a1b0e0a) (w 0x4c434e809c8263 0x241b083d9006e 0x144c10885130f6a 0x494009805309ea)) (q (w 0xddc0378332806f 0x217c49a88fd01de 0x160c42b823b139e 0x169c2d4859d110e) (w 0x1dfa098c1d3098e 0x4fa0b5c10700f6 0x6f43b387dd0f5e 0x4fa0bbc3bf0012))) (q (q (w 0x6d636c86df0dca 0x6f61b088930765 0x6f40e885390091 0x224c029800902ee) (w 0x4c0928361006e 0x1d6c08d804882ef 0xd8425c8893098e 0x4c029803702ee)) (q (w 0x3a425f4013824a 0x1d8c05887f6806f 0x287c09840498f8e 0x5ac0e984c70b4e) (w 0x224c1a388b480a7 0x24009814c8237 0xda009c7b9000a 0x4bc16640379486))))) (q (q (q (q (w 0x4c62c180e8824b 0x30f20a6c019072d 0x27cc4bd89cf06ee 0x196411d8b53126a) (w 0x16542cf88570b4e 0x5ae2638593109e 0x24d4227843d0ba1 0xed403f88570a56)) (q (w 0x15042d481d503ae 0x5de477830b18ea 0x2bc21781870425 0x93c0c784f3047e) (w 0x61e0f284db074a 0x1d2420e80310249 0x7240c3418f8df2 0x1ec07a41878976))) (q (q (w 0x4cc31c85550fea 0x21fc13d897f0b56 0x6f606c81b70062 0x14344ff8b1b0ddd) (w 0x72628782a8838f 0xf820e6c5690e51 0x27c0e582c1057e 0x2f461583810796)) (q (w 0x162c4aa85ff108e 0x262c0f880270b1a 0x2f42013c3af00f6 0x272a04fc1b30272) (w 0x7243a241cb80f6 0x72600184f504de 0x44c1d78c190fd9 0x1f1428787e70a1a)))) (q (q (q (w 0x30620eac0030e0e 0x1240ebc113075e 0x2be20f9c4f51796 0xebc5708ae70a62) (w 0xbd2108c113014a 0x8443878031014a 0x39426082e68423 0x21fc1d280951066)) (q (w 0xc405289b101fa 0x1d6c108870917ca 0x75428781e31106 0xebc60b40e58492) (w 0x1c0c3e687c7036e 0x143c441875b01ca 0x2fa072c50d0492 0x9c384418f831e))) (q (q (w 0x6f4300870b0da6 0x15541e18a59031e 0x9d42d385ab110e 0x9e127824d10fe) (w 0x6f40c7cb9f0e8d 0x21fc13c85af0bfe 0x75c3a341bd836e 0x4cc55f87f483af)) (q (w 0x84601881b712fe 0xa4423988d706c9 0x18ac5a4891b091e 0x15cc2ba888711c2) (w 0x1e9c09989b30ae2 0x44408987f50d26 0x10cc0eb82110202 0xc40de83a509e6)))))) (q (q (q (q (q (w 0x28a0dec0d9036e 0x12141ef83590256 0x21424e849f0423 0x238448c84fd04f2) (w 0x17e42a688871086 0x2a545af85f70c06 0x44c189816115f2 0x1bfc37c8709075e)) (q (w 0x9c0de870b0e0a 0x1cba013c4db01b2 0x31d41d2824f0ef6 0x1fe401883af038e) (w 0x136c013870f0e9a 0x25fc015820e804f 0xebc0898ad317a2 0x1f1c5eb81b70266))) (q (q (w 0x1e6c34387c90f9a 0x9c38187410f86 0x394287833109c6 0x99c56c402783aa) (w 0xae1d7807b0736 0x1fb2013c50d004d 0xc3e240d98006 0x6f600187e681cb)) (q (w 0x6dc5f28c770ddd 0x27a40528bda838f 0x169c2d588870aaa 0x21fc0e382791362) (w 0xd320e3c03109a6 0xcf40fc84b30982 0x25412b83a50662 0x143c1de81c703ab)))) (q (q (q (w 0x24740898218838f 0x71c3878709075e 0x1f1a0e3c50d0a1e 0x7e60db850f145e) (w 0x86610d81e1130d 0x71c38181f908b5 0x24744d987f4838f 0x169c2d588870aea)) (q (w 0xc40eb81b714a6 0x27fc08980c683f3 0x1dda063c74d0ff2 0x1c24133c313075e) (w 0x71c28780c703f2 0x7e60998938818f 0x1f1a063c50d018d 0x4cc1e28785026a))) (q (q (w 0x31c38187410f92 0x240138775038e 0x2c440540278026 0x1bf402480a903e6) (w 0x143c15a84f51106 0x305c3ae40498a1a 0x1f1c1d78883036e 0x143428780490f9a)) (q (w 0x2a43b140498492 0x31e61480728153 0x30c0ac807b039a 0x16b42aa85750b9e) (w 0x25fc13c812d0b56 0x28cc0db841f0062 0x83a09ac50f03ae 0x22843bb8397062a))))) (q (q (q (q (w 0xe5c61641598226 0x138c0ac872f00e6 0x1f7c34f87b30662 0x1cc0738c2c82b3) (w 0xebc0ac812d0e5e 0x1ecc34f87df0ff2 0xc428781350e9a 0x221c29940e78a1a)) (q (w 0x2b4c3e585a70802 0x116c08981b70c4e 0xb141d7875d0976 0x143c07387410f8e) (w 0x1c0415a80490392 0x1bbc10c87688093 0x39e3fc8c77151e 0x1ca43b181ad1809))) (q (q (w 0xc3c3fc412d8dd2 0x56618787a4826b 0x9c02487750a1e 0x4a013c0130012) (w 0xc38340498a1e 0x1fac5cd87e6838f 0x14344e080d900aa 0x2405980e506e2)) (q (w 0x39601382290026 0x3920ebca5f1389 0x1ec57b40e58092 0x72400941f3820e) (w 0x2afc3fb40e581ca 0x106422181b300c6 0x18b42698ba7039a 0x282031c2b50606)))) (q (q (q (w 0x1e9463b811302be 0x1d72031c50f00c6 0x258c39140a1951e 0x197c42180a10606) (w 0x18c3e3891d0226 0x143c00481170eea 0x14343da8013004e 0x179c37440638026)) (q (w 0x237442785a712f6 0x12e40cf40a18152 0x7543ba811b0142 0x14340a18455066e) (w 0x13d415a806302fe 0x143c11480090166 0x18e009802701ca 0x28625d82211871))) (q (q (w 0x1fdc31b85971311 0xb140b441178e8e 0x1f1a08bc0a5022e 0x1d320cfc741058a) (w 0x67c08b87f9058a 0x28605580a10152 0x93c394845909e5 0x169c3748821074a)) (q (w 0x1d1c3b18197005a 0x842055c4db09ea 0x9e424e849f16be 0x13f439b8765010a) (w 0x238454a83c317b6 0x221c0cb86ab1086 0x180c2fc8af10a9a 0xebc57c81610bee))))))) (q (q (q (q (q (q (w 0x12e405581130626 0x67c3ae40ab967e 0x5861628768822f 0x45c05587f90e9a) (w 0x28615a80a1167e 0x1cdc3b1802b0db1 0xb140f986e88057 0x282015c02b014a)) (q (w 0x22ec0c740a18a1a 0x1d043a381130956 0x2840ac87748157 0x9c00980090092) (w 0x1d1a050c06301ca 0xd14039415982d2 0x104c02540739216 0x12e3e387f70562))) (q (q (w 0xebc49d8af90f95 0x221c2ff804b0226 0x12e41085a70b5e 0x169c2a688871725) (w 0x1fe44058a5b0562 0x1cc0e6804b0f9a 0xad431688930a1a 0x65c2fb818e80e7)) (q (w 0x1d1c39b81590226 0x56608b82b50e9a 0x29439481f3018d 0x1bf4054804b058a) (w 0x1fe2054c2b509ea 0x1cc0ac80a902c2 0x23340e640738a1a 0x12e15a862d0096)))) (q (q (q (w 0x213c2d38821185d 0x99c0e98763131a 0x4d4055804b022e 0x1cc3ba850d00e6) (w 0x4c00480a10092 0x1ee403180e5004e 0x26340908ae68027 0xc373402795c2)) (q (w 0x1b9a024c3ad048e 0x1fa41238179020e 0x2400187f10e8a 0x1c1c17f87ea8097) (w 0x131c3f680b71436 0x9d42d388870a26 0x41c12f80030fe2 0xda4004826f01be))) (q (q (w 0x12402581890026 0x91c12286d48093 0x1b5c12587168097 0xc39340638096) (w 0xba43a24073848a 0xeb2024c04900e6 0x156a024c0490492 0x1fb42d4807390ae)) (q (w 0xc4bd87f10fd2 0x1d439340a189a6 0x1fc437387ed04a6 0x2428980a10006) (w 0x2632050c0490eea 0x8a45dc87eb1516 0x1d840ec834b0e0e 0x2843f887ed1532))))) (q (q (q (q (w 0x144c02487750006 0x143c0048013075a 0xc2414682d48093 0x49424a83e50046) (w 0x1c4c221841b025e 0x215c4708b89100e 0x9ec2d685cf0b52 0x2002011c0130366)) (q (w 0x28626388ff1436 0x1db4407846f0591 0x8a40c98bb90142 0x16a444388570046) (w 0x4c0d9827b0b4e 0x5e440140238012 0x8e2898023102a 0x1cac397843f15f5))) (q (q (w 0x144c08380230652 0x1bba011c2450012 0x12c37586f30ab2 0x8e28982470046) (w 0x110c20d812f07c9 0x215c5c488070e26 0x6cc13985a911c2 0x200c1c1870e8097)) (q (w 0xa34416804b102a 0x254456835f095a 0xda4137818904ba 0x12e01180130a26) (w 0x6dc51d8c050ec9 0x16a442b855b0e16 0x286269800912f6 0x2a636982530ded)))) (q (q (q (w 0x156c39582530dd5 0x6dc13985a910ae 0x28626980a10152 0x215c51e855b1001) (w 0x134c2d385a9110e 0x1bac06586ec8153 0x12b445680a912f6 0x284114882d1772)) (q (w 0x28600983690012 0x1c4c3b681b71809 0x203c25c882d1476 0x25ec2d38887147a) (w 0x28439982530de6 0x1dd4004801306d2 0x77a050c04b0046 0xa741f081270302))) (q (q (w 0x2f645c383cf00f2 0x134c00982b91016 0x41c401869f0f66 0x23842d388870b3a) (w 0x25ec2d585550b52 0x1da2054c70f0012 0xda425c8a3b0546 0x255c3b440ab89a6)) (q (w 0x16d405580a90326 0x174428f85cb0afa 0x2d4c27383850896 0x169c2d4884f10ae) (w 0x1f7c538880312f6 0x12c05088150f66 0xcc4011877509a6 0x233c00480130a26)))))) (q (q (q (q (q (w 0x210c0a740238026 0x131c004855b0ca2 0x12e1ad87510e92 0x12c050c8cf0025) (w 0x8e28780490046 0xe142d481310b95 0x13ea024c4371102 0x1114024839906e6)) (q (w 0x197c49a89f3086e 0x1a3c0048a550ca2 0x2a626387a30faa 0x1c1c0c9813f0ec1) (w 0x241df80130152 0x8c00187a30faa 0x2a428987ec8153 0x1baa054c0030fe2))) (q (q (w 0x111439580490496 0x295432889351712 0xf541b586970fb6 0x92c03a86f68093) (w 0x1bfc385814d0da6 0x12602487050cd2 0xdac52987db00a5 0x13e409584268157)) (q (w 0x315c2bc80b7925a 0x6ac2a1859d110e 0x9cc04286450106 0x18f4029855b148a) (w 0x2ac38286690e16 0x1dd412d81d30312 0x79c13784c70092 0x12bc52940498012)))) (q (q (q (w 0x6bc02f880f0976 0x1dd4379824b0e66 0x4cc0db878517a2 0x8c02488070e26) (w 0x144c3da80090a26 0x12600980a9119e 0x4fa02fc0e90a41 0x62055c7190e3e)) (q (w 0xe5c3b287590cea 0x2ac12581b5005a 0x1f6c03986568033 0x62055c4c7146a) (w 0x315a00cc0ab00ea 0x20c2ce8887016e 0x131c21f855b0c8a 0x1eac09f407583a6))) (q (q (w 0x29ac02240b78eca 0x1d4322857b109e 0x2140d580b70ab6 0x14c522818904e6) (w 0x643ba825b03a6 0x79c1df826f0156 0x64c0af80090046 0x6626380130092)) (q (w 0x1da2022c5130fbd 0xefc28987b3027e 0x8c00c80450012 0x1400980490326) (w 0x6600980a9119e 0x7fc37586310dd9 0x62011c1b717a2 0x131c2ad40198a1e))))) (q (q (q (q (w 0x12600187f0808b 0x1c9c3c782530dcd 0x1fa43f3870705b6 0xeb402484c70006) (w 0x9bc15480090032 0x22f203ac01909ea 0x2163ba81d902d6 0x2941c18729048a)) (q (w 0x1e9c3ec87f50ec6 0x2407f83270012 0x1d41b183311476 0x18a054c0130032) (w 0x2418787750f1e 0x1d2437c874705b6 0x6400484c70152 0x31e0b1876c8153))) (q (q (w 0x2a43a887fd1476 0x4c00c807506c6 0x112c53940758012 0x8ec49a8b5306ea) (w 0x290c522859d0c96 0xfec2c28837147e 0x1dd40e981f900a6 0xe5c39486e90496)) (q (w 0x1f643fa813302ee 0x2438486930f4e 0x14e0048327098e 0x14a054c55514b1) (w 0xaba029c0750032 0x160c0f484a1094e 0xebc45085a70b52 0x4cc1d785e881cb)))) (q (q (q (w 0x1c4c40380090226 0x6403a80530ffa 0x1d60b1876880a7 0x14e1de80a100a5) (w 0x1c2434987a700bd 0x221c51a86510b1e 0x1ca202fc4c70c8a 0x2140cd824702ba)) (q (w 0x1f643fa8763014a 0xc9c00480190f4e 0xd8c44983310012 0x2860098053077a) (w 0x45e3d387d907ad 0x6405080e102e1 0xef41b188930012 0xef4467801300a6))) (q (q (w 0x224c06340a18026 0x2843fe804906c6 0x64009800900a6 0x9bc15483ac80a7) (w 0x92418d40a189ea 0x24070c1bd0142 0x28ea090c0530032 0x496009812106c6)) (q (w 0x2f443ba824f0dd1 0x14345bd8be50f0a 0x1c243fa87470266 0x14c27180190012) (w 0x21b416583e4824f 0x14343a6841b0886 0x17fc03c88231856 0x16bc47085550b9e)))))))) (q (q (q (q (q (q (w 0x9ec2d485ab0b5a 0x2fc36b812f035a 0xc3c1d78775049e 0x1be43a487430e7a) (w 0x44c19880530572 0x48409281270012 0x72c37740798026 0x180401180bf8e5e)) (q (w 0x44c18d824d049e 0x3940ff40238012 0x180405f81b717a2 0xc6c089824d049e) (w 0x1b4a011c0090046 0x93412786f7013e 0x1c2c387830f0eea 0x49c03c850d0046))) (q (q (w 0x14c00484bb024a 0xc3c09687088047 0x92412a82570eea 0x1e602980190012) (w 0x58c38c81cb0db1 0xc6c089824d049e 0x58c37d40bf8012 0x5c409380bf01cb)) (q (w 0x64004802300f2 0x4c09088cf00a6 0x224c1b180e08047 0x2401180530032) (w 0x6cc07340238026 0x1d8c39482710a1a 0x95401180030fce 0x95c43f82490eea)))) (q (q (q (w 0xc3c004801900a6 0x2402982490eea 0x1ca412c86e880f3 0x2654422813900f6) (w 0x2fc3208636817f 0x2fe3b187f5014a 0xc3c3ba824f0055 0x2840b888cf017e)) (q (w 0x4c004802300f2 0x220c00cc0530032 0x1c1c11e87e88047 0x3640db80e30006) (w 0xae00187070a26 0xac0de83af01d5 0xc3838761014a 0x2402484c70046))) (q (q (w 0xd4411e88008047 0x32c387402b8f6a 0xf4c015870b0e1a 0xf6152803c8057) (w 0x8c1b182b70056 0x4c00c88830a26 0x812015c0090166 0x29442782c900ae)) (q (w 0x1d6c13980498b4e 0x1df2029c1b70012 0xb2442b8205070a 0x16a4225843b109e) (w 0x41c13a8afb0b4e 0x26943774057814a 0x1ecc3b4880300ae 0x144c1b1801900a6))))) (q (q (q (q (w 0x14e1f880090026 0x13fc2e584410621 0x77429183b50772 0x11b453181db1256) (w 0x8d42ba85cf131a 0x16b442788870592 0x9cc03cc5a70b56 0x201c3b681b70836)) (q (w 0x1f8c3dd86a7102a 0x14e004851300a6 0x14c38982370e15 0x64441802303ce) (w 0xae01583f10012 0xaa029c41b00f1 0xae0098023119e 0xdec03cc28b16d9))) (q (q (w 0x44c1d780bf914a 0x243b1867701c3 0x51c49a40e3898e 0x215c2d3865916a6) (w 0x302c2c9884f0b2a 0x58c34987a70fee 0xf1c00480e3014a 0x1ff2073c00901fe)) (q (w 0x2407380c7818e 0x3ae0b28c1681cf 0x2cc15b803d01cd 0xd8c0158a3b0012) (w 0x212073c0130046 0x29402b86e90a96 0x243d387d90fea 0x2407181630662)))) (q (q (q (w 0x31c00480ff07e2 0x128417740578012 0x2b84102820101d6 0x12044678056810b) (w 0xac51d80e70a32 0x13d4137802306c6 0x3843a340238026 0x131c1b180090ce6)) (q (w 0xda015c0a10026 0x17a432f88430b1e 0x112c1cc8373139e 0x17c49a8b5313e6) (w 0xe5c34987a70fb2 0xde00483270266 0xdc3fa869901c1 0xd8c00180090056))) (q (q (w 0x8c0508013098e 0x28446787010856 0x1400980230856 0x362015c50f0047) (w 0xebc60b81b70a1a 0x28444180030ec2 0x71c0158019037a 0x1d9a001c0090046)) (q (w 0xde03a893b02c6 0x2f943fa80530ec5 0xdc34987a70ff2 0x9d42d388870786) (w 0x1434011403790fe 0xf61b1803c80a7 0x8c02981d5006d 0xf400c88830056)))))) (w 0x2cc0098003056e 0x378012 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,954865386859462780),(1,1121512866723127361),(2,2064508),(3,2398315446752919101445),(4,8523358232),(7,435612938825829275540284432597376827564038),(9,13422813249),(12,136901882273857),(17,1135044006570352705),(18,10330559509787811454981),(19,4685909895566818746390),(20,139653010686105),(21,1121520013548707905),(22,292764215905853465),(25,9740061028098951421956),(26,9740205152083120300036),(27,75264118588528472573354025),(30,75264081839173659937538200),(31,900821091886612632),(32,2292174757820739162940198795452420),(34,1711437685778686053),(36,11843931218630863675417),(37,5111783783176858778444324544192564),(40,95668115996806),(42,8523522113),(44,3136239252896628285462),(45,53171270007002193323556708665327460358),(46,6789181034780524003462),(48,99516071190556),(49,851283137400242204),(50,72845197015620544632070284),(51,828761848849604761),(53,427414925790639929659021419506189495140375),(56,118780098020886115820675078),(57,1878069772278440037),(59,169330495365139),(60,120960776315014),(65,14056991008397147840577),(66,314466089897892894654360395798),(67,169328347611155),(70,7010591510958326489190),(78,1013428677709635718),(79,34155880939179279372230681),(80,9187487471584200876097),(81,193138595101796555179694358532),(83,959377233763139638),(84,231449345335303),(85,1026890542418370639),(86,846777897163366428),(87,10403119255),(88,463910897484898329),(91,4624840038194887644275684789362713),(92,2398315447851960950793),(93,7010587004609315938406),(95,534854477215469186544275537952),(98,6789090952340601839637),(100,20804198407),(101,572025879736934501),(104,4169256924874264649764),(105,7969822189595405746312),(106,309521886043794948981476851748),(114,55012323470484877210877977),(116,119997251088368065889640454),(118,136903493476536),(120,1585320401322631191),(121,101167216934956),(122,84628386370172851560062996),(124,9076626847213796245656),(130,12987079847173117673545),(133,1148520721666203798),(134,1121499123163668532),(139,67706561085287942656008217),(141,9187509990132295311529),(159,314474552452475726196831068185),(160,11419197076555677939049360733958707010131013451780),(162,118477608307068424572575750),(166,172884213631987387314529993785947828985862),(168,1148520721598955670),(169,120960574455942),(171,100616656707686),(173,1878051627853062164),(179,279804977834492407918379769892),(183,140201826934967),(185,794810704192524402552197029908),(191,9187379368149975875736),(195,626472923369842191911171104920),(200,111225344823623436009480237),(201,1121520015763759273),(202,3763460089245669244944),(204,75264044941181911750221977),(205,1121499123700572329),(208,16040960191),(212,13577312601638340780073),(221,37783433377473434969710609),(224,1085464828586475654),(225,8634107672321068671133),(234,1139547609218064541),(235,9187325324954447355988),(246,209461327536169),(247,1387176308752285716),(250,1121499673590669460),(252,1387164214527172649),(260,855785096552431766),(289,1855551774141587557),(306,9076640358562769789097),(312,2398342472200047820825),(318,67),(323,1613958),(324,199),(325,1728646),(327,1121523313090568345),(330,34155733455309678701838365),(333,126034354072502717410082821),(334,11953868503918762827780),(335,11953940561512800755716),(336,11953940565911115702276),(341,32519827695370398645336601050457457119171851878404),(342,8412688191692790612104),(345,179227241021511),(346,1638599),(347,1884359),(353,99136086636484343517200452),(354,572010482681421849),(359,905332382189002761),(363,96720412005798554229776409),(366,1679494),(367,1794182),(368,1925254),(369,128657491853447),(370,136903761535060),(376,8412688192243150422164),(377,15369666760),(379,983017480915911197967628943364),(380,1121513417486016669),(384,16175112236),(386,123160269373598),(387,1080995317913796782),(390,1878068670753316884),(396,959367887982076061),(399,1445724208050642973),(400,1148520721598988442),(401,228704928669721),(403,572025878662881305),(414,846777897163399252),(415,1715941285204729959),(426,8523251547150365376681),(427,117110136283164),(446,1711436586065551445),(451,1121531561441157273),(455,12987016787980898795549),(461,175928370536477),(463,14161461302),(464,140204443566176),(467,828761848849604692),(473,1121520014488109110),(477,12913288357932669026334),(478,136903425777729),(481,25636626511),(484,37783433251352851240919062),(502,125908377247917),(503,1876135),(505,111225344864159682825560109),(528,34155733486834876093431840),(534,7),(539,208915598811243),(552,1396172513293557801),(573,1860125193092489266),(574,1148548761762881719),(588,13208332683067894841382),(589,1603340847951945795),(603,16712130686),(618,1121499673456222356),(639,14610172612439680614406),(654,14351864145614343290884),(655,14352044320389790793794),(657,14647012050793696116740),(659,14794766178158820032578),(667,3547417),(670,3350793),(672,292763115857453076),(674,1896082519909613618),(675,169882130325545),(677,117110539198621),(678,3383639),(682,3449113),(685,1711436586065731685),(698,3449129),(703,3416365),(704,3547437),(705,3416373),(707,2398315446753187594260),(711,3547445),(718,3383611),(719,3416379),(721,3547451),(722,79),(728,2292179711696774761222180664901661),(729,14499618272979467206722),(731,3252549),(732,12064648055249806393410),(736,3449161),(739,37783433354953237272592409),(741,14610298737421724516418),(742,8264992624863697272860),(743,3481969),(749,37782068178780597851987990),(750,3449173),(751,12581233460404688822340),(752,3121461),(758,3514711),(762,1867876),(766,22951927815),(767,3514721),(771,15385147566807795408932),(772,3449189),(773,3121509),(776,3383655),(779,1884262),(792,38387564200851425974460461),(794,4612235511464171552818),(795,170427993726998),(797,119697676230353639839383581),(799,14647012061241271173124),(801,30240126713876),(803,170427993702407),(804,20771479616322655426023469252228661254),(819,1277980),(823,1409068),(828,20737171488),(829,837765198806908986),(834,176480005865580),(838,292764215704526873),(840,1736788),(853,227057674756163),(860,4538385488073688784932),(862,1245208),(896,1376296),(912,72543814291110806080848008),(927,1474612),(937,1387164214124453908),(941,1490998),(951,1121496371229884470),(954,1523770),(962,4169256927073287872548),(963,1572928),(974,1638472),(976,107598567378293647781240873),(978,1835104),(986,1966192),(988,248),(990,2029367045683283148820),(992,2080894),(1003,954858789118541908),(1010,15827815375333176713248),(1028,1531277205324603421),(1039,135802304004277),(1040,175929444278317),(1041,1585320401255530525),(1042,1540401503171698710),(1046,1121531561642467497),(1048,1121502422235496621),(1050,229256563884091),(1051,3449141),(1052,1876077),(1054,103366241173525),(1055,3416405),(1056,2793793),(1057,3547457),(1058,169328482099220),(1060,4169428086948872208429),(1063,3383607),(1064,2629943),(1065,828759099802067089),(1066,959367887847833753),(1067,3416445),(1068,3121473),(1069,4612235510913945837593),(1070,25569009696),(1071,169328750534676),(1072,1387164214258737193),(1075,107605761626497342771732516),(1076,1711436586065502237),(1078,111225861386506195044180016),(1079,1955580069388444925960),(1081,1126035161471426738),(1083,3137879),(1085,1108012515215204521),(1087,1008892082800304153),(1089,136901815623861),(1091,3383679),(1092,1121531561441165465),(1095,116010826244244),(1096,8117540287062052610196),(1102,9372067517708566831302),(1103,228702781046816),(1105,37783101313559911037378585),(1106,4612235510914550038560),(1108,11806425167262682292249),(1109,4612172457769041264672),(1111,15772459181),(1113,107599010100150317097525289),(1114,136901480063124),(1115,2150158270771006118235229424582662),(1119,101716973527080),(1120,116556689047636),(1121,314470926117851349310339678249),(1122,959370087072440473),(1127,15369674953),(1128,2629941),(1130,196267188027424),(1133,1876102),(1135,34155881083312061513310249),(1136,3416421),(1137,3023205),(1139,101166412267655),(1140,136905171460262),(1141,14056905430107817787460),(1142,423385097908404249),(1143,175926222889001),(1149,1878069770600488980),(1150,208915598639163),(1152,2150098839976533167856543420432388),(1153,959366238378991769),(1154,208915598770227),(1158,75263491412734719762284680),(1160,609123930057148854766536884358),(1161,65289853292827638014066824),(1164,210015244730465),(1168,208915598639155),(1170,309519165554800374005033672729),(1171,4612100385331193708576),(1172,20771236197695339505886262748581797894),(1176,188022797279254),(1177,169882936098924),(1179,111225344855152483302383633),(1180,169328750534692),(1181,1720444884228038753),(1182,1121506819946389657),(1187,114861087508179586827198500),(1188,25569009712),(1189,563009331411771440),(1190,563012080190840877),(1195,170428262178841),(1200,103915996815404),(1204,1441214007527940128),(1207,27917819952),(1209,1121531560635859097),(1210,14093884496544566927454),(1211,4169428086949006385193),(1212,16980582464),(1214,12987016787981905764384),(1216,136897654390880),(1218,4169428067157797126185),(1222,170427993702425),(1224,188025011970115),(1226,169328482099236),(1228,176475307655193),(1235,7969952814327913685140),(1236,563017030140862484),(1239,1396146124611698710),(1240,2398292919958219440136),(1242,102816485318804),(1245,292764215704551449),(1246,1711436586065600541),(1247,1711436584387567645),(1248,136904701575352),(1250,1121499673456353428),(1255,210015244755038),(1259,1080989263283986477),(1261,905324691513983129),(1262,1878069770264944708),(1270,119687825596956837415600194),(1276,4612235516959112183844),(1282,210560436576276),(1291,279807093712908632553433726984),(1294,137455463710854),(1295,227057338966066),(1299,123314344747336099095494722),(1309,136903694672053),(1314,175926222774297),(1315,12148170806),(1316,7971828805501675551770195547144212),(1317,193520556695584),(1318,18858123296),(1320,1139514621720625180),(1321,175929444278313),(1324,153933775577095),(1325,175928370536473),(1327,99516339626068),(1329,89464348029139843910148101),(1332,517249969199395741771411336494911381028870),(1336,8855288435223476666396),(1339,9076653869361651925031),(1340,13134568228071808999492),(1343,1711436583582261277),(1348,3501383072076922303766703468594704344324210706),(1357,75263897236613932058509340),(1358,881516070650823149022048067652),(1360,169882935853115),(1366,262472608284849956899566780422),(1367,9076622342513851834518),(1370,11363649242107861958661),(1373,3023169),(1374,11843318661460032880688),(1376,175928370536479),(1377,1715938534814793778),(1378,1135009372893569078),(1381,10330613560679719968788),(1382,1441214009675620369),(1385,1441205211434975257),(1390,111225344864155832655814697),(1392,170982581739542),(1398,188022797279302),(1403,2029380556482165260308),(1404,12987016787982039982112),(1405,572025879401078816),(1406,1121531560635834521),(1412,209465488916577),(1413,1121531561441304760),(1414,89464680070535919931039782),(1415,69827377766485),(1417,419240837358325359305714266051415610802180),(1419,119997251088368065554096134),(1422,17114816570),(1424,1441205211434917905),(1427,980563363679120083354257047618),(1429,208915598680155),(1434,136904701427878),(1439,15503646889),(1442,208915598762029),(1445,982954919004746136508650536964),(1447,14020912673430744506413),(1449,208915598762085),(1453,1711437685778554909),(1455,10330505473189352775685),(1459,16711024704),(1460,13134590746619634556964),(1461,4612235519711247114276),(1462,990910679573217414),(1467,1121528257067319408),(1470,1121499123834855581),(1472,17114800224),(1474,102816686710932),(1477,17114800240),(1478,1107986675685277831),(1479,4381527900319562712592897033412706),(1481,1720563082667499590),(1485,572019281996030025),(1486,13134590743870720876589),(1490,563003285439946777),(1498,2176963516271096414228),(1499,4501446951832281038873),(1501,572024229395660832),(1503,1711436584656314445),(1504,93546062451159088094922321490890741448934485527674884),(1508,1878069770264682516),(1511,136903761911961),(1512,2398315446753187569689),(1516,1080990369708310633),(1519,170427993727001),(1521,210015244755041),(1522,8855446054062535483441),(1526,11400650846886532259876),(1527,8486529193584326156325),(1528,176475307679764),(1529,72543814273084859612110960),(1531,37782916796572980434305056),(1544,117108257234972),(1546,309521886228262389718572482633),(1549,1139540462862303419),(1551,1711436585461579853),(1553,170159961016922620890219972395906587910150),(1554,1121523315103834265),(1557,1585320401457225760),(1562,9187586551327168585897),(1563,1139540462862295213),(1568,16980582526),(1569,9224480051020600803506),(1571,1121505171081592934),(1572,16845856894),(1574,1121521659997356128),(1579,37782916828106973113630756),(1585,1121531560635736217),(1586,175929444278319),(1587,37783433354957087979618340)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2320383 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21fa029c0e50e11 0x1d8c024827903aa 0xdc011850d17ca 0xc441802b00a6) (w 0x16e2024c0090032 0xacc236805789a2 0x2e4c27e89191856 0x16bc2a688870bfe)) (q (w 0xebc0db8ad30b4e 0xae43af87590ed2 0x17e00481130026 0x17c1d780a50109) (w 0xdc1f8850d0092 0x64004888300a6 0x30da01bc02b0046 0x2f443ba86e9074a))) (q (q (w 0x4cc39484330f0a 0x1d1c3fa86311186 0x243fc8be50fee 0x133c53182aa8093) (w 0x24644c88bef1002 0x23842ba83c31276 0x16a42d5854d110e 0x240db8ad30b4e)) (q (w 0x1243da80130572 0xf43808bd90662 0x2401b80b3056e 0x4c01180030a1a) (w 0x233c3fa403d8056 0x1d1c3748bd10266 0x81c474404997ca 0x1dd40c38c1b0342)))) (q (q (q (w 0x1fd409983a50f0a 0x2cc3fc87470092 0x143401b80190012 0xf4585802b0046) (w 0xae00184bb0026 0x1aac61580570565 0x21b41d78b931232 0xf41f882b90836)) (q (w 0x16b42e7854d0226 0x221c1e185af0bfe 0x240db8ad30b4e 0x15a024c0130056) (w 0x246461582b3099e 0x1243d583af1726 0x153444385ff0786 0x6dc56985a70b5e))) (q (q (w 0xf41f880130572 0x1ed4004802b0226 0x19ba015c0230a1a 0xd4c036873f0a82) (w 0xa941f384ed08c6 0x8c01b83630056 0x8e38080030026 0x8c11989c10079)) (q (w 0x24059826f006e 0xe009800306c6 0x640c988830141 0xc25d82211616) (w 0x207c41640238026 0xebc013402b8452 0xc00c802a804f 0x1201bc01306c6))))) (q (q (q (q (w 0x2dc3a4403d8196 0xf4024c7db100e 0x2401183bf006e 0x1d9c09f874a807b) (w 0xf43ee880f0f5e 0x8c1df83bd006e 0x1f7c09f403d8012 0x14e40a874d0f66)) (q (w 0x2401e83b30a26 0x8c1de8037077e 0xf600983bd119e 0x44c1d784c7017d) (w 0x15e3b1876d0cee 0x17e3fe81170e8d 0x1d619382c50ea1 0xf401b805f00ae))) (q (q (w 0xef41b180230012 0xac00140378026 0x4c00c83bd06c6 0xdc28787a48033) (w 0xf6011875a8057 0x24ec57088771049 0x1d2c3a680a5075e 0xac00c8009058a)) (q (w 0x6601b850d007a 0x53436c86770139 0x19d43af800902be 0x20b401187370eb2) (w 0x12e400983bd06c6 0x8c05380030032 0x1db402b8013077a 0xef41b180230012)))) (q (q (q (w 0x12c02f402b8026 0xd8c416802b00ea 0x6425c8013077a 0xde00480230006) (w 0x315c064800f1089 0x213c23d88430b1e 0x191432880830202 0x10fc2ad80ab15f6)) (q (w 0xdc00281d1098e 0x17c28980530092 0xd8c416802b00ea 0x8c00c84b9077a) (w 0x233c00480130006 0x9a001c013077a 0xf43d2800f814a 0x1ee4001850f0012))) (q (q (w 0x2617b85228007 0x24045813703e1 0x66265837c8027 0x17d2011c393183d) (w 0x127c2ed402787ce 0x113c275402b8792 0xf641e88fa806f 0xda024c4b71439)) (q (w 0x91c33340378726 0x14e0f18a1c8097 0x9a02bc0550f81 0x2e943d240278866) (w 0x1d3c5d287fa80bf 0x20e5e485a880eb 0x18c0d984471155 0x26c057802b0482)))))) (q (q (q (q (q (w 0x12f40598221041a 0x140c3dc402b83ca 0x10c40ce8306810b 0x8c00c8a68813b) (w 0x9d425089988143 0x2922053c11310b6 0x48c1dd85f300e2 0x1c61bb80ef0852)) (q (w 0x1ee2055c85d09cd 0x25343fc40b78a0e 0x216c28280b70b9a 0x2fe1238775099a) (w 0x213c42b89051319 0x111c13985a70b52 0x29c3ad40c78366 0x1c2064c5070f4a))) (q (q (w 0x17b411c823b0bfa 0xbf4142859f107e 0x23b45db85930b32 0xc9405281d90402) (w 0x32606487b880e3 0x1ee406480bf1105 0x1c62668070817f 0x31c36a819b0eea)) (q (w 0x1bbc02a86d9014e 0x2fc3dc86d30a0a 0x1dd4134802a8193 0xe2442d84c5099a) (w 0x32428386e910fe 0x2fc36985050dde 0x16a2015c7b903ce 0x9cc0f18247007a)))) (q (q (q (w 0x1d8c49281b70eea 0x1374029403d8ed2 0x29c03886950eea 0x141401e8055096e) (w 0xf601587b9016e 0x16cc29181450049 0x7740ed81490b96 0x81421b80230032)) (q (w 0x213c42b8555131a 0x294c2d385a90b56 0x29c37485130dde 0x199437286d9014a) (w 0xac3dc803d0dbe 0x111c34288ee8047 0x133442d8a9b0ff2 0x141c2828b7d0eea))) (q (q (w 0x111c03181f4804b 0x1dd447d88ab00da 0x1bbc26685a9036e 0x14141c4885b04ea) (w 0x9428386e910fe 0x1ee40f3802b0046 0x10543d04023800a 0x10fc189829e804b)) (q (w 0x147c2da850517e6 0x13ac04082eb079a 0x215c47d89dd0bfe 0x132426585a90b5e) (w 0x44c1c4885b04ea 0x2cc3a1873d0e8e 0x2dc02f80750662 0x7da011c0050046))))) (q (q (q (q (w 0x8a015c1e1042e 0x74c3aa4023810a 0xc7c13a403d83a2 0x14c18685a880a7) (w 0x1c4c029c39504ea 0x18e041827480bf 0x2602038c5050f71 0x2934565407580aa)) (q (w 0x140c040c1070eda 0x210452d407580ea 0x2dc3d240839012 0x26c0db8058814f) (w 0x41c029807480b3 0x1d63dc802300fa 0xd0406182cf0799 0xdc441f85550bfe))) (q (q (w 0x28ec2d485ab0b5e 0x1f419880b304ea 0x8c15b838b020e 0x29c3dc8075016e) (w 0x17c02c810a817f 0x2cfc2818b770002 0xcc4059821b017e 0x14c03a87b900aa)) (q (w 0x8c083807d00e2 0x1ff404187508003 0x2dc02980010a06 0x1ee4011807d020e) (w 0x29457b400180ae 0x14e09e8b4a8047 0x9d402ac8510c6d 0x1fbc2a5874f00af)))) (q (q (q (w 0x1663b58001014a 0x15a02fc0010d21 0xe8402c4057814a 0x1f612381d680eb) (w 0x141c3fe80c70e51 0x1c22041c4f50ede 0x20c03a40bf8a0e 0x7644dd405980b2)) (q (w 0x1ca2061c76b00eb 0xe8428387fd129a 0x1dd406180c98eea 0x154410405980b2) (w 0x208405a8bf080ab 0x141c3a383a100aa 0x1ca202ac00100fa 0x13d43b780550a0e))) (q (q (w 0x1643dc80bf0192 0x1664ab877480ab 0x16203ec70700fa 0x169c427807d0a96) (w 0x166000811304ea 0x14145ef80c70e99 0x44c13a85a7109e 0x1543dc8059000a)) (q (w 0x1bc00440558cde 0x1662e5800983d6 0xe341bf84a10992 0x22ac2e380070b06) (w 0xe3402c40078b52 0x2d1427384eb0942 0x1d6a03ec4cb00b3 0x44c02b405580aa))))))) (q (q (q (q (q (q (w 0x15604280548187 0x215c0f5807f00b1 0x16a425084cb0b06 0x111c0d988a90b8e) (w 0xf2c15e803480b3 0x14dc2ff835d0182 0x1914328864f0a9a 0xd403e84e6806b)) (q (w 0x2c4c28e83b10a76 0x1fc03781290146 0x2aa01ac1eb03d2 0xd203ec1130942) (w 0x6c40d2807d0cf2 0x1c56940358226 0x2292003c113006a 0x2c5c25085cb06fe))) (q (q (w 0x2ab433c811303d2 0x44c0d881a50316 0x2201ac44f087a 0x104c24a40098c7e) (w 0x17c41ce407d8626 0x2be44be83730a4e 0x22d2051c1130002 0x1643a240ab94be)) (q (w 0x141446087ed0156 0x1e8c34787d509ea 0x1543dc80ab8002 0x2af2060c0010fe2) (w 0xc4c0d988a90826 0x31e3a0874d0e96 0x1a7c3d987df000d 0xb0c3d740c9902a)))) (q (q (q (w 0x32e140827f0f36 0x1f63e8807d101d 0x296452580cb00b2 0x15542e085cf0bfe) (w 0x22a42d585ad0b5e 0x44c06380c90366 0x88418c80c0818f 0x31a064c7b900aa)) (q (w 0x29c06482b510f6 0x88428284bd1616 0x29e02a87b90182 0x2ae00080ab0fe1) (w 0x1f442d785ff0145 0x10e422487e30f76 0x1e943da84471152 0x141c0558b0b01be))) (q (q (w 0x29c11084bd0a0a 0x1be2051c7b900aa 0x141c384805905f2 0x1bfc38285050e1e) (w 0x29e00087070cd2 0x1c4a055c5050e1d 0x1ee402a80a3014e 0x1dd441a85a880ab)) (q (w 0x19ba051c26904ea 0x1563dc850300aa 0x1c5a053cb8b0f71 0x100437640c1805a) (w 0x1244209846901da 0x2c2c3718313092a 0x1b5c2d682290b9e 0x16422381b31152))))) (q (q (q (q (w 0x1b7c33286e50daa 0x16600086e70de6 0x111c454885909d5 0x10fc1f4872a8193) (w 0x2c2c39188a30866 0x32400087270452 0xe4406480c10722 0x3061c880c90e32)) (q (w 0x80c03681cf03ed 0x5fc0a180a51596 0x1db405982291616 0x169c42780010fe2) (w 0x36645485ab0aaa 0x3643a8807b1595 0x1db445485ab0aaa 0x20c02c80c10e66))) (q (q (w 0x13d43dc84b7014e 0x1c42041c08500aa 0xe4405f40858156 0xb5c2d4885709d6) (w 0x1bdc3888085088e 0x21602a80830da6 0x21438985030e21 0x178442f40838106)) (q (w 0xd444f408591fa 0x41c1c880071792 0x2431d400780f6 0xd61c880c88013) (w 0x1fc428288c10fda 0x1b9c39387b909ea 0x1ee428180550002 0x16602c86e8814f)))) (q (q (q (w 0xd4403844300f9 0x6cc45485ad0b9e 0x27e04f874680fb 0x1c8c055c43f1145) (w 0x2fe399872b0e52 0x27e03e809f1899 0x184424c80a314ed 0x31342d389d70562)) (q (w 0x9ec4c087c70fee 0x12f427a81b300fa 0x2fc28285070a06 0x78408d8b8b00b2) (w 0x2cfc283887f0a06 0x12f402a80a71616 0x1f63dc80830442 0x1ecc3ef80070e99))) (q (q (w 0xe84377872f0d3e 0x1e2828503102a 0x1d1c2238b5f0011 0x26043e387a70fb2) (w 0x16dc150400994b2 0xac45af85cb0586 0x1f443a884391046 0x32c525838f101e)) (q (w 0x17fc0048035018e 0x160c42b85550b82 0x9ec2d485ab0b5e 0x17e2004c0010366) (w 0xe4403d897d1792 0x1ccc39487230e2e 0x27c1ec8008817f 0x1f40038059017e)))))) (q (q (q (q (q (w 0x13d41108b3f1616 0x140c0538083097a 0x1ee4283887f0a0a 0xd4387400780aa) (w 0x1b4c37b87130e12 0x140c2838505000e 0xe6a003c0550f72 0xd64df800990b2)) (q (w 0x1a41ba807f0281 0x23f4273811d084a 0x8e411d885f1272 0x16a42ce858310ae) (w 0x74c26682750b4e 0x9cc61184e680ab 0x16742d5864b0476 0x217c0428585106e))) (q (q (w 0x151202cc1d3099a 0x1924589832b023e 0x24e413984e70356 0x167441b85a70c8a) (w 0x1fc0e984cd0b42 0x434003405980b2 0x8a41d340698f72 0x76408989ba80fb)) (q (w 0x27e39b87470107 0x1da43ae80ab0ec9 0x68c0b940a78db2 0x1d8c0ec827104ea) (w 0x29c41c88a2817f 0x29e36c87690eba 0x2c2c43f80bf00ea 0x27c114850500fa)))) (q (q (q (w 0x403487750a0e 0x17c27a84b7000e 0x2043fe40758f72 0x1d4403e85070de6) (w 0x1ee400380750002 0x2064dd876280eb 0x21fc04089bb014d 0x8a403681f7039e)) (q (w 0x1db434686f28103 0x141c58581cf0102 0x8a4282807d03ee 0x1b427a84b70002) (w 0x204283809e8103 0x1c03a80690eea 0x17d2034c05f0f72 0x1e94333879d0156))) (q (q (w 0x1f408d87b5000a 0x141439f82211616 0x1c00080690a0e 0x1ee402f84f5096e) (w 0x1d8c01686e880d3 0x1b4011875a805b 0x2e443740758226 0x1f608981d115ee)) (q (w 0x2061a781c30699 0x204259832f1885 0x22bc28387a500ea 0x137427a84b707da) (w 0xbc4061839e813f 0x27c28387a500ea 0x17c03480070f72 0x6c0238720813f))))) (q (q (q (q (w 0xd3c1448287014f 0x29e14480a68157 0x1d404f80ab0516 0x1ee428285070f4a) (w 0x1e9203ac05f00d2 0x15c3ad409f86c2 0x1ee403a809f0226 0x18a03ac06900be)) (q (w 0x1f436c876d0722 0x1ec02b86d880c7 0x141c43f802d00c6 0xb603480750f72) (w 0x1ff2031c0a50c85 0x319448040758186 0x215c2d381e9086e 0x164c42782390b06))) (q (q (w 0x1a4c3fc863700b2 0x1bc05a87a70fb2 0x404088811300fe 0x1d4266805700c6) (w 0x1d8c089805480af 0x1d6433a875f0eda 0xf405b807100ae 0x1c0c4802d0eea)) (q (w 0x21cc182402d80d2 0x614183847d01f6 0x42c1aa80af0642 0x13740f2826904ca) (w 0x12dc28380070166 0xb4110850509ea 0x2c4a01ec7b900be 0x210c2c78a4518ca)))) (q (q (q (w 0x315c328813d0256 0x10fc0dd855b0832 0x1fe43e388db0fea 0x1a543d387d90d26) (w 0x74c27a84b71616 0x14142838775099a 0xfa02bc7b90442 0x12dc1108b0b07de)) (q (w 0x1f7c02a403f89ea 0x15c089869f0f66 0x6243dc85050eea 0x287c1214059800e) (w 0x1cc2fc40638f56 0x16aa038ca4b0fb6 0x1c452d80550152 0x74c01f805900c6))) (q (q (w 0x2cc02b8113099a 0x1c0c487750f72 0x1a4016803d000a 0x140c003c70100be) (w 0xc3cb402d8f72 0xf61348261103a 0x1ee450e821b1719 0x86c3dc403f83c2)) (q (w 0x15604a81e103ee 0x251a02bc01b11cd 0x2c2c1784059889a 0x1074459406386ce) (w 0x2dac5f681ee80d3 0x1ce087827a80e3 0x215203ac4b915f9 0x23ac272407b8456)))))))) (q (q (q (q (q (q (q (w 0xbc0dc816c80fb 0x1ae42528c66805f 0xb8c03c409f98ae 0x2a612a866e80f3) (w 0x2f8c32b885716b5 0xdc00c85ca8157 0x1bc0434019968a 0x23840978058806f)) (q (w 0xec069405990ae 0x1392037c36d0462 0xa2043c4cb06fe 0x23f2057c5110a06) (w 0x28413940b58712 0x2862d5864b1582 0x156a05bc39502b5 0x12ec35240b98c16))) (q (q (w 0x1e1a060c677017f 0x84c13080c38006 0x7c0a886ad03ca 0x11c33d80c1003a) (w 0x30633b804f009a 0x163c13a80c510bd 0x31600d801d1086 0x2d4333890d0fad)) (q (w 0x11c00d801d137e 0x1942063c04f009a 0x141c3d280c7018a 0xc35287c10446) (w 0x7c00e8aaf0ce6 0x31635480c10cee 0x3a4063c425164d 0x16742c188570472)))) (q (q (q (w 0x1c2d385a90146 0x1e943398a5b0226 0x82428381cf03c2 0x1a2c008801d01f2) (w 0x133433b801f0d06 0x31435e86a90182 0x139a051c0030f82 0x215c11c80e9018e)) (q (w 0x169c2d4859d0b06 0x1a0c345801114b6 0x31e06081d3099a 0x32600185070f81) (w 0x19cc35e80c70d2a 0x19dc051821b000e 0x1f0406286bd0d52 0x2e32051c6a50006))) (q (q (w 0x31633b8a47042a 0x2e34063c21d0d49 0x32e051867f0cee 0x2462063c0c70ced) (w 0x1b428b87a5140a 0x1ab40608673099a 0x7400f820904c6 0x2d9a069c67f0cee)) (q (w 0x2a24344810315f2 0xd641a6832d06c6 0xdd4176806b06f6 0x1af411d84e709d2) (w 0x168c42b85ed0bfe 0x197c32b865d121a 0x2ac48c83af0cce 0x1a0c34585170f4a))))) (q (q (q (q (w 0x3040e984cd0036 0x7c10482630d5a 0x1ae33f8677003a 0x1a4458785170d29) (w 0x1ab435280d300d6 0x12cc063820904c6 0x19dc00f801d0196 0x28c33f80c50ce6)) (q (w 0x140c352406b8d52 0x2aec56940a380d6 0xc05187c08157 0x144435240a38f0e) (w 0x19dc05f80a300d6 0x28e06e866680d7 0x19ba03fc07f1569 0x142c3e040bf936a))) (q (q (w 0x31600086bc8183 0x1a72063c69106da 0x7c59a40cb966a 0x32a069c6a50042) (w 0x1a94010801f082e 0x366418866e8197 0x1ac05281131361 0x32606486a481bb)) (q (w 0x1a9406485170cfd 0x1a9411681748193 0x31a00fc01f0036 0x8400d872106c6) (w 0x1f02063c6a5008e 0x15a016c003005a 0xb433186a50462 0x177c19c40578f0e)))) (q (q (q (w 0x3861498389182a 0xb40db803101b9 0xfc415b402d8f0e 0x38e25c861681bb) (w 0x185a072c1550c2d 0x227430b40e79382 0x3ae612861681d3 0x185a077c28f0c2d)) (q (w 0xfc404e407580ea 0x34e0698616813b 0xc3e08505018d 0x29a07cc0c90d4a) (w 0x3c35e40a78192 0x14543e080a706da 0x1ac07c87870a12 0x29e06487a50d4a))) (q (q (w 0x1e9407ccb9b01a5 0x14245b387c10192 0x108207dc6a504de 0x7406780ff81fa) (w 0x1e1c06487a50036 0xcec2ee80a0819f 0x1a0c345801100da 0x3243d283890f0e)) (q (w 0x3fc06640a1800a 0xc9405080cf0982 0x143da8389036e 0x1f0435e85030a0a) (w 0x3ec3c380030002 0x743eb80a70f3a 0x13c02680470036 0x1c0406487a50d4a)))))) (q (q (q (q (q (w 0x1af41b38912809b 0x3f408781130cce 0x1e94352801b003a 0x2ab457c401d8192) (w 0x1a0c0088421071a 0x16bc2ff80c90f4a 0x6a4017801d04f6 0x125421180d30296)) (q (w 0x16b42ba85cf15ba 0x6dc00e827b0b56 0x1c04065804d00d6 0x4606487a50626) (w 0x1e1c28480f90f81 0x1a9406487a50022 0x7600187c08023 0xbe3da8b670a0a))) (q (q (w 0xb435e404f8d4a 0x440028511015e 0x3243d286a5009e 0x141406387868023) (w 0x1e7406487c10a12 0x1c82016c6a50022 0x11c010801b0a2a 0x1a94008879d06c6)) (q (w 0xc3c380c9009a 0x57c02b4011805a 0x46008801f0022 0x38424f84a300f9) (w 0xe2420c8293087e 0x291c05287bc8037 0x1b43338097020e 0x1ee200fc6bd039e)))) (q (q (q (w 0x7c1d18b6d06c2 0x1e1c00086910516 0x7e06080110d7a 0x2c743dc80110091) (w 0x2f0200fc01f0f82 0x7a403f84cb0256 0x2d3c49084e909d6 0x1dd2010cb53006e)) (q (w 0x2943ad402d82de 0x1dd42a9816f017a 0x1e9408980851792 0x1b404b837b0746) (w 0xb7c170834f00f2 0x2cc14582dd050e 0x1f04000869103ce 0x13aa01bc0110006))) (q (q (w 0x160c42b8021004e 0x10b413e82870646 0xdc1b087a50b4a 0x443dc80010d22) (w 0x1d6c0e9802c8043 0x54c036802310de 0x44c018802106f6 0xd841b187a50f3a)) (q (w 0xc3e08007006e 0x4348828b0f72 0x1e72010c01109c6 0xd8c036853701ea) (w 0x26fc03c81530ca2 0x141c33387a50752 0xb8401f8055163a 0x1cfc27182dd05be))))) (q (q (q (q (w 0x12dc00086910042 0x4400187c10f72 0x41c5da801e8047 0x1b452f86670752) (w 0xa1c16f8b6d069e 0x8439f84e305ba 0x43488003014a 0x443ad828b0166)) (q (w 0x1e740588c46803f 0x1c0af801f06c6 0x1ee400184e30f82 0x1d6c14480010d22) (w 0xc3e080070046 0xc620400789c6 0x1e3dc8007000a 0x70200fc01100a1))) (q (q (w 0x4416f40218022 0x9e00889108047 0xa2a016c01105b9 0x4417040318022) (w 0xfe0088286806f 0x2db2023c0111439 0x440a940498022 0x13e008805c809b)) (q (w 0x276a008c01111b5 0x311a028c21f02ae 0x231202ac0e7179e 0x78c48140578456) (w 0x1ae25b8c6280bb 0x1e60e281bf003d 0x10fc20d8133013d 0x1fe003878680fb)))) (q (q (q (w 0xa601480858d7a 0x1261bd80310091 0x201c3c081f90e25 0x28628780ae812f) (w 0x140c288850f0051 0x29628b87a48053 0xea2053c3bf0609 0xefc28c40af877e)) (q (w 0x2f62d289288163 0x3063c3808f0189 0x13fa062c3af12e9 0x16942e540c78b4a) (w 0x32e2d288b68193 0x16a066c5a5144d 0x16944f6405b8b4a 0x662d28018819f))) (q (q (w 0x32614e85b70191 0x2612069ca5f0131 0x214c00f40e183b2 0x4e03b801281eb) (w 0x3e641f88e11539 0x27a07dc44d09d5 0x4e40b340ff8272 0x3fe22680fe8203)) (q (w 0x19ba081c0930d79 0x4c00c41078306 0x2943dc401390ae 0x1f0428487b88033) (w 0x43628887b88217 0x4460c888e31739 0x10fc26680b907b9 0xfca05cc40d079e))))))) (q (q (q (q (q (q (w 0x44e2218b6911c6 0x25f208bca510de5 0xd8c073411b821e 0xde407b80a681cf) (w 0x4761e0848c81ef 0x47e1c8810f1155 0x212090c38909c9 0x8c057412380ae)) (q (w 0x1f943274023805a 0x1b3c041876c805b 0x130401f89a6815f 0xcc41298095067a) (w 0xe243e840238046 0x8c33740958f8a 0x49655089388047 0x17d2093c44713f1))) (q (q (w 0x6ac06340118022 0xa6a063cac104e6 0x62412d408b8116 0x4ae128866e8253) (w 0x19ba096c24b0cdd 0x62412e4131848a 0x10e021866e826b 0x19ba010c0210cdd)) (q (w 0x13c337406780ce 0x1e603c866e809f 0x4de3e080a50185 0x4da09ec01d0f0d) (w 0x10fc4a5413f9702 0x45c53886eb036e 0x20c367414192c2 0x4fc28180ae8107)))) (q (q (q (w 0x2a40118890815f 0x24c02b822b06ce 0x48a057c0af027e 0x2bc3ba813104de) (w 0x1c081804c815f 0x40e00386bc809b 0x2bc27180230099 0x1ec0814023827e)) (q (w 0x26f2011c02303c2 0x215c228876d158a 0x1362d385a9109e 0x8e00180230f81) (w 0xe445dd407b8f0e 0x4243e0800509a6 0xcf402b86670d7a 0x1dd403d82250256))) (q (q (w 0x1e1a057c331027e 0x8c05781e301b2 0x48a057c5110047 0x8e05780230152) (w 0x8e011850900f5 0x4fc01a85050281 0x1ee0988775003a 0x1f443da81b70529)) (q (w 0x436780750a0a 0x2bc026839a815f 0x25843ba807b022e 0xf6409f81310152) (w 0x1af2026c01d03fa 0x136026800109aa 0x1ee4e284d50d61 0x1ed4057c01b0f39))))) (q (q (q (q (w 0x1e1c09f801d0a0a 0xd601a86ae8213 0x4fc3ba810915fa 0x1ec4b08003096e) (w 0x143c38001009a 0x13403d81310152 0x1d6a026c7870002 0x1a42026c04d116a)) (q (w 0x13434841098046 0x25cc179404d8046 0x8ac00184b70046 0x29fc01687c8822f) (w 0x201c4b9838b021e 0x12dc09f81170dd6 0x1dd44b080a90006 0x1f0208bc22b0262))) (q (q (w 0x45c3da81238a0a 0x403d804d0006 0x435e87870212 0x1af203dc7870212) (w 0x17e3c3802300be 0xb2084c0e10ec1 0x1d74434838b021e 0x38456286d90eda)) (q (w 0x2a418087b50212 0x7ec45a877500aa 0x4fc05f897300ce 0x1e1c00184b70046) (w 0x17c115807b02be 0x7ea016c04d0bea 0xb601682250256 0x304284800f0f81)))) (q (q (q (w 0x8c09f809914be 0x12007c0b3005a 0x1a443e084d31352 0x8c09f85090a22) (w 0x1e72026c02d00da 0x17fc333811b12e6 0x141c480b50c9e 0x1ed400184b7027e)) (q (w 0x1e1c00e85030a0a 0x1a44016808f009a 0x30401a40558046 0x140c02a86c30d9e) (w 0x4fc0268787003a 0x3cc007802d0046 0x3c52380d8801f 0x11c26289a8803b))) (q (q (w 0x1b4011813f0d22 0x1e1c00184b7005a 0x140078a47003a 0x30404c400f8052) (w 0x3c1158225005a 0x8ac069401d8046 0x8c016800f003a 0x1b3c00087f0801f)) (q (w 0x13341c48634803b 0x14543c3402383a6 0x7e2016c1230006 0x65201ac0b50bc2) (w 0x2ab4576835901e2 0xb407680e8808f 0x15626380c4809b 0x17e0e984cd024d)))))) (q (q (q (q (q (w 0x129c24f893303d5 0x103421f807080cf 0x1ee25b8c3480e3 0xdec1c88c1106a5) (w 0x23c19f84e4811f 0x23e21f84c7051a 0x18ac27b811d09c9 0x181430488870c96)) (q (w 0xf3c206808f07ba 0x23e23784c7087e 0xc401b80810be9 0x39c3e440378122) (w 0x17fc02a8105009a 0x1f04322864f110e 0x2d6c01b8666809b 0x8bc3e08049009a))) (q (q (w 0x138c01680b10f6a 0x23c0718888806f 0xb4058822f0f82 0xb43da803709c6) (w 0xb9409e80a50d22 0xc3c38511000a 0x2c2409040378f82 0x1421f8037098e)) (q (w 0x463e081370022 0x4201bc1d31091 0x1ed43e0800312f2 0xe242754003805a) (w 0xe5c080028023 0x1aec4b785830025 0x4e36781b30cc2 0x126365802d0d99)))) (q (q (q (w 0x1b43a940138026 0x7600e8796809b 0x32a02ac089016d 0x25ba040c273034e) (w 0x139a02cc1ad00b2 0x181c314408f9586 0x24622181910832 0x199a005c00b0081)) (q (w 0x26bc33a4041825a 0x20200ac015002e 0x1eca00bcbbf1656 0x5a040c7b7005a) (w 0x1a7a00bcb531582 0x1f3204cc6a3005a 0x1ee2052c7cf005a 0x9fc06440a9801e))) (q (q (w 0x2d620681128167 0x1f0201cc0390559 0x9a43e040b7897a 0x30613687c0817f) (w 0x1f02062c26b0f81 0x14043e040c99702 0x2c627a80b08197 0x199a069c0db0ccd)) (q (w 0x10c33340d98232 0x36e06f81348087 0xb463180b1096d 0x39407a40038006) (w 0x13e09c804f00f2 0x2c662480bf0195 0x8fa065c0f70481 0x27605f80b1013a))))) (q (q (q (q (w 0x8fa058c0a90e7d 0x34c12040df820e 0x31406f40d38082 0x30406940c59892) (w 0x2fc10640c19892 0x34c05340df816e 0x31240f280bf013a 0x2dc1c340a78082)) (q (w 0x38e03e870081c3 0x2e4047833500cd 0x13340e983cf087e 0x1c03e804880cf) (w 0xc60188b8e8093 0x7a047c0490e7d 0x7e02080c1018a 0x1ee205cc0c90f71))) (q (q (w 0x1c36640c1805e 0x17d40718004818b 0x2c8400b40c9805e 0x218441b85ab0c96) (w 0x1dac3db86a3002f 0x3243c388190e22 0x32639f85f50172 0x166054841b00b1)) (q (w 0x38e0d6894901f5 0x743b6897700e9 0x1ed446f80590fa2 0x1a440168701001e) (w 0xe2407180a8801f 0x1a4405c800500b3 0x2e400787110bea 0x32606487870bea)))) (q (q (q (w 0x7c010804300c9 0xe6a010cc4901a6 0x84021c0550b52 0x2fc024802f1026) (w 0xe24092877503ca 0x20405e80a50266 0xe24071807d0132 0x18fc1d580ce8043)) (q (w 0x22c49881e910ce 0x15cc2a6858311c2 0x26c0a18b0d0ae2 0xf40f280df0416) (w 0x1eec3538133016e 0xb440a841b0446 0x151c04b40499032 0xb440a81b70092))) (q (q (w 0x17d4010801d1032 0x3243c386910172 0x1cc03088b48043 0x1d4012860f1086) (w 0xb43da88df0fa2 0x6b402c801d1032 0x17d4010873f0152 0x3243c386910172)) (q (w 0xb43b440218e02 0x20404c80170ed6 0x11345fb401780fa 0x5c0584055835a) (w 0x17d434880b900aa 0x1963c3802101fa 0x20dc40a85ab12d1 0x1cfc40c8861005a))))))))) (q (q (q (q (q (q (w 0x1cc007881880e7 0x2e43c380650eda 0x3e01080fd0bea 0x79402180d9003d) (w 0x1cfc04780350eea 0x1a4402c80fd00aa 0x9ec4688096803f 0xb440a81b70092)) (q (w 0x2e42fa873f1032 0x1d446a8024806b 0xb43da88df0fa2 0xd40548819035a) (w 0x2e42fa801f003a 0x1e1c01080fd0d22 0x1cfa007c701001e 0x3843dc4017802e))) (q (q (w 0x2e42fa8017011e 0x2ca00bc787001e 0x63403483e3001a 0x16c2d4857f11c2) (w 0x139c0438bbf093a 0x113409781ad168a 0x15c3db86a303da 0x113408f83310096)) (q (w 0x252c3ba400d835a 0x2a40d6844d001a 0x1e1c00780b90bea 0x1c0400286bd002e) (w 0x3e0518240801b 0x1ee2006c07f0019 0x2fc00740179882 0x3600b800c801f)))) (q (q (q (w 0x7e3dc893d0eb9 0x31a010c06b0eb9 0xb600a802580a6 0x79400780a70175) (w 0x120401680b7017e 0x1dc04280411892 0x210c322884f013e 0x182424d86510b1e)) (q (w 0x19342e789370c96 0x2a439f86910022 0x29c046402d887e 0x8405f81e5001e) (w 0x3e25b80411892 0x5434380510cc1 0x27c03b8067004a 0x210c322884f0036))) (q (q (w 0x182424d86510b1e 0x19342e789370c96 0x26a200ac43f0022 0x7c03c806f00da) (w 0x7e3dc801b0eba 0xc9401183cf01dd 0x7e3dc84cd003e 0x1cfc01680150ee9)) (q (w 0x210c1cd86910152 0x10fc34880110ca2 0xd9c1e78030802b 0x343dc85f501d6) (w 0x5460885f5087e 0x343c385f50172 0x2427540158d7a 0x1e1c21f80150722))))) (q (q (q (q (w 0x1e6a004c5f50172 0x13c029806d00de 0x265432380c7108a 0x2b34322884f03a2) (w 0x19442c780771086 0x56118843f0022 0x54007801f0ee9 0x3e3dc84810462)) (q (w 0x5634880eb0f71 0x3e054873f001e 0x192c2ee88090029 0x10fc007839109d6) (w 0x3405c80a90e7e 0x2420684190f0e 0x263c381030bea 0x302007c39109d5))) (q (q (w 0x1e1c00380050012 0x56065809c8013 0x1ee200fc0290f71 0x7c00440218142) (w 0x4e406887868013 0x36406b40238bea 0x794013803b06da 0x1db43e8806d007a)) (q (w 0x1ee41188bf70b0e 0x35c2c7804c804b 0x4401d836d0ca2 0x404221876d0eba) (w 0x5404640298462 0x3f401481e5017e 0x110c2408c49004a 0x40425b81390366)))) (q (q (q (w 0x1db200ac7b90462 0x1dd401b805f01de 0x4c3dc8139002a 0x1a442fa8787000e) (w 0x2e4004873f0046 0xdb401c4015801a 0x103406e80ff0fa2 0x79405f808d004e)) (q (w 0x110c01280fd0052 0x40425b81390366 0x1a4400982310bea 0x8c3dc8787000e) (w 0x4a400680b90e7e 0x1252009c009002a 0x18ac265818d0016 0x11ac5b580710b02))) (q (q (w 0x1f443cd860f0c12 0x4442068b9d016a 0x6cc22180eb18c6 0x1ec35f400b8272) (w 0x2c36786b70122 0x8c3dc84b70026 0x17d439f80070272 0x1e1c004800d0172)) (q (w 0x57c45f80ac8017 0x11a009c00b001a 0x5f406a83250532 0x15342ff823902f6) (w 0x193c5b581150b3a 0x4426689270c8a 0x1f4404a86870f36 0x7640d9844302ce)))))) (q (q (q (q (q (w 0x45429e8032802b 0x3e413b8a79019a 0x18cc314884311c2 0xa4c0c88313142e) (w 0x2bc3dd87d10832 0x110c0cc80150276 0x57c00085f50366 0x4c02587750f72)) (q (w 0x1e1c00480b9001a 0x42009c6910016 0x400986cf1292 0x17d422180b90d22) (w 0x63c380090366 0x18a008c0570f71 0x4e1ab888f096e 0x340af88bf0f72))) (q (q (w 0x20a00ac00b0002 0x27140258775129a 0x400a80c506ae 0x1e1c00480b9001a) (w 0xac3ae40018016 0xac3b640158036 0xc0098691002a 0x8a405c85f500c2)) (q (w 0x2c00680010f72 0x7c06087870206 0x43c04485868003 0x3040d9873f0272) (w 0x242fa80b90002 0x1824325800e8007 0x2c2c5ce81110fa2 0x1ee425b823101d6)))) (q (q (q (w 0x30422180030d22 0x3405c85f50042 0x1af439f80010012 0x6643dc4003800e) (w 0x10642d840078662 0xc003800c8017 0x445c280da800f 0x89c00386910126)) (q (w 0xc0008009001a 0x2fdc00e4007802e 0x8a4585400f8662 0x3c34887b9096e) (w 0x1c06084430366 0x43c004800d0bea 0x5c00180010172 0x4402e80da800f))) (q (q (w 0x47c3e8400f8d22 0x3c0d984430016 0x1f4405581908017 0x2c08f81b30d9e) (w 0x1c06084430366 0x2e400685f5002e 0x1e1c00180010012 0x6406140018216)) (q (w 0xebc00040038002 0xe00089cf0006 0xc32b88570089 0x1ee4000802f0bea) (w 0x2001c10d000a 0xfc1f580030186 0x0 0x0))))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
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
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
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
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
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
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h31 h43 h44 h58 h59 h64 h66 h73 h81 h82 h113 h116 h122 h128 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u107 := (R u43 Z2170 43)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2320383 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4153,(R u1 Z6 1),(R u1 Z6 1)⟩,(R (R (R Z1364 u28 28) u31 31) u59 59),(R (R Z2641 u113 113) u116 116),Z3763⟩,⟨Z455,(R u37 (R u1 Z1672 1) 37),Z2859,Z3912⟩,⟨Z764,(R u101 (R u71 Z1988 71) 101),Z3263,Z3986⟩,⟨(R Z1046 u5 5),Z2333,Z3534,Z4063⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1429,Z2700,Z3820⟩,⟨Z499,Z1737,(R u57 Z2925 57),Z3932⟩,⟨(R u1 Z823 1),Z2056,Z3319,Z4004⟩,⟨(R u71 Z1175 71),Z2362,Z3593,Z4084⟩⟩,⟨⟨(R Z269 u5 5),Z1496,Z2765,Z3866⟩,⟨(R (R Z571 u28 28) u44 44),Z1837,(R u128 Z3097 128),Z3949⟩,⟨Z887,(R (R Z2143 u44 44) u58 58),Z3382,Z4022⟩,⟨Z1212,Z2437,Z3654,Z4102⟩⟩,⟨⟨(R u71 Z369 71),Z1580,Z2796,Z3895⟩,⟨Z665,(R u101 Z1899 101),(R u121 Z3150 121),Z3967⟩,⟨Z971,Z2261,Z3445,Z4041⟩,⟨(R u121 Z1265 121),(R Z2565 u58 58),Z3713,(R Z4126 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4157,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1388,(R Z2645 u116 116),Z3778⟩,⟨Z459,(R u101 (R u65 Z1698 65) 101),Z2869,Z3916⟩,⟨Z771,Z2011,(R u128 Z3297 128),Z3992⟩,⟨Z1076,Z2341,Z3566,Z4067⟩⟩,⟨⟨Z157,Z1435,(R u37 Z2719 37),Z3827⟩,⟨(R u43 Z512 43),(R Z1760 u66 66),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3936⟩,⟨Z869,(R u57 Z2074 57),Z3325,Z4010⟩,⟨Z1189,Z2379,Z3615,Z4090⟩⟩,⟨⟨(R u71 Z320 71),Z1533,Z2769,Z3875⟩,⟨Z588,(R Z1844 u44 44),(R u57 Z3110 57),Z3955⟩,⟨Z922,Z2161,Z3388,Z4028⟩,⟨Z1224,(R (R Z2458 u44 44) u64 64),Z3663,Z4108⟩⟩,⟨⟨(R u1 Z392 1),Z1592,Z2806,Z3899⟩,⟨(R u7 Z710 7),(R u37 Z1910 37),(R (R (R Z3181 u30 30) u58 58) u64 64),Z3973⟩,⟨(R Z992 u28 28),Z2266,Z3488,Z4046⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R (R Z2589 u82 82) u113 113) u116 116) u122 122),Z3719,Z4134⟩⟩⟩,⟨⟨⟨⟨Z88,Z4161,Z88,Z88⟩,Z1392,Z2651,Z3784⟩,⟨Z479,Z1724,(R Z2883 u64 64),Z3922⟩,⟨Z775,Z2027,(R u128 Z3303 128),(R Z3996 u60 60)⟩,⟨(R u7 Z1132 7),Z2345,Z3572,Z4074⟩⟩,⟨⟨Z161,Z1440,(R u101 Z2742 101),Z3831⟩,⟨(R (R Z545 u73 73) u107 107),(R u43 Z1773 43),(R u121 Z2940 121),Z3940⟩,⟨Z878,Z2117,Z3333,(R Z4014 u60 60)⟩,⟨Z1196,(R u43 Z2389 43),Z3619,Z4094⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1537,Z2776,Z3879⟩,⟨Z595,(R Z1868 u116 116),(R u57 Z3117 57),Z3959⟩,⟨Z940,(R Z2168 u122 122),Z3432,Z4032⟩,⟨(R u57 Z1239 57),(R u57 Z2493 57),Z3670,Z4112⟩⟩,⟨⟨Z444,(R (R (R Z1627 u28 28) u30 30) u31 31),Z2813,Z3903⟩,⟨(R u7 Z723 7),(R u101 Z1936 101),(R u128 Z3200 128),(R Z3977 u60 60)⟩,⟨(R (R Z1018 u82 82) u116 116),(R Z2271 u107 107),Z3508,Z4050⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z2594,Z3746,Z4138⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4165 u60 60),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1423,Z2659,Z3791⟩,⟨(R (R Z488 u66 66) u73 73),Z1729,(R u128 Z2894 128),Z3928⟩,⟨Z795,Z2031,(R u128 Z3314 128),Z4000⟩,⟨(R u71 Z1161 71),Z2351,Z3578,Z4078⟩⟩,⟨⟨Z185,(R (R Z1469 u30 30) u31 31),Z2757,Z3837⟩,⟨Z551,Z1818,(R u121 Z3027 121),Z3944⟩,⟨Z882,(R (R Z2138 u44 44) u58 58),Z3341,Z4018⟩,⟨Z1201,(R u43 Z2401 43),Z3645,(R Z4098 u60 60)⟩⟩,⟨⟨(R u7 Z341 7),Z1546,Z2788,Z3883⟩,⟨(R Z621 u5 5),(R u37 Z1885 37),(R u121 Z3137 121),Z3963⟩,⟨(R Z964 u81 81),(R (R (R u43 Z2193 43) u44 44) u59 59),Z3437,Z4036⟩,⟨(R u57 Z1248 57),Z2541,Z3707,Z4118⟩⟩,⟨⟨Z451,(R (R (R Z1631 u28 28) u31 31) u64 64),Z2824,Z3907⟩,⟨(R u71 Z748 71),(R u37 (R u7 Z1962 7) 37),(R (R (R Z3233 u31 31) u59 59) u64 64),Z3981⟩,⟨(R (R Z1022 u82 82) u116 116),(R u101 Z2317 101),Z3519,Z4055⟩,⟨(R (R Z1339 u82 82) u122 122),(R Z2615 u59 59),Z3759,Z4149⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4154,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R (R Z1365 u28 28) u59 59),(R (R Z2642 u113 113) u116 116),Z3764⟩,⟨Z456,(R u37 (R u1 Z1677 1) 37),Z2862,Z3913⟩,⟨Z765,(R u101 (R u71 Z1997 71) 101),(R u128 Z3291 128),Z3987⟩,⟨Z1051,Z2335,Z3545,Z4064⟩⟩,⟨⟨Z141,Z1430,(R u37 Z2703 37),Z3823⟩,⟨(R u43 Z500 43),Z1749,(R u57 Z2926 57),(R Z3933 u60 60)⟩,⟨(R u1 Z830 1),Z2061,Z3321,Z4005⟩,⟨Z1182,Z2368,Z3596,Z4085⟩⟩,⟨⟨Z287,Z1499,Z2766,Z3868⟩,⟨(R (R Z572 u28 28) u44 44),(R Z1839 u44 44),(R (R Z3102 u116 116) u122 122),Z3951⟩,⟨Z917,Z2152,Z3384,Z4023⟩,⟨Z1215,Z2439,Z3656,Z4103⟩⟩,⟨⟨(R u71 Z370 71),Z1586,Z2797,Z3896⟩,⟨Z700,(R u101 (R Z1904 u69 69) 101),Z3158,Z3968⟩,⟨Z973,Z2263,Z3446,Z4043⟩,⟨(R u121 Z1268 121),(R Z2566 u58 58),Z3715,Z4128⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4158,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1389,(R Z2646 u113 113),Z3780⟩,⟨Z460,(R u101 (R u65 Z1703 65) 101),Z2872,Z3919⟩,⟨Z772,Z2023,(R u128 Z3300 128),Z3993⟩,⟨Z1089,Z2342,Z3568,Z4070⟩⟩,⟨⟨Z158,Z1436,Z2722,Z3828⟩,⟨Z514,(R Z1761 u66 66),(R u121 Z2935 121),Z3937⟩,⟨Z873,(R u57 (R u43 Z2076 43) 57),Z3327,Z4011⟩,⟨Z1191,(R u43 Z2383 43),Z3616,Z4091⟩⟩,⟨⟨(R u71 Z321 71),Z1534,Z2770,Z3876⟩,⟨Z591,Z1846,(R u57 Z3111 57),Z3956⟩,⟨Z926,(R Z2164 u122 122),Z3390,Z4029⟩,⟨Z1227,(R (R Z2460 u44 44) u64 64),Z3665,Z4109⟩⟩,⟨⟨(R u1 Z398 1),Z1594,Z2807,Z3900⟩,⟨(R u7 Z714 7),(R u37 Z1911 37),(R (R (R Z3184 u30 30) u58 58) u64 64),Z3974⟩,⟨(R Z994 u28 28),Z2268,Z3495,(R Z4047 u60 60)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R (R Z2591 u82 82) u113 113) u116 116) u122 122),Z3721,Z4135⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4162 u60 60),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1393,Z2653,Z3786⟩,⟨Z482,Z1726,(R Z2884 u64 64),Z3925⟩,⟨Z777,Z2028,(R u128 Z3307 128),Z3997⟩,⟨(R u7 Z1135 7),Z2346,Z3574,Z4075⟩⟩,⟨⟨Z162,Z1441,Z2753,Z3832⟩,⟨Z546,Z1788,(R u121 Z2944 121),Z3941⟩,⟨Z879,Z2124,Z3335,Z4015⟩,⟨Z1197,Z2392,Z3620,Z4095⟩⟩,⟨⟨Z334,Z1543,Z2781,Z3880⟩,⟨Z596,(R Z1869 u116 116),(R u57 Z3118 57),Z3960⟩,⟨Z948,(R Z2169 u122 122),Z3433,Z4033⟩,⟨(R u57 Z1242 57),(R u57 Z2497 57),Z3689,Z4113⟩⟩,⟨⟨Z446,(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),Z2815,Z3904⟩,⟨(R u71 Z736 71),(R u101 Z1937 101),(R Z3209 u122 122),Z3978⟩,⟨(R (R Z1019 u82 82) u116 116),(R u37 Z2278 37),Z3509,Z4051⟩,⟨(R (R Z1336 u82 82) u122 122),Z2601,Z3752,Z4139⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4166 u60 60),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1424,Z2660,Z3792⟩,⟨Z493,Z1732,(R u128 Z2905 128),Z3929⟩,⟨(R u1 Z814 1),Z2034,(R u128 Z3315 128),Z4001⟩,⟨(R u71 Z1167 71),Z2353,Z3579,Z4079⟩⟩,⟨⟨Z187,(R (R Z1470 u30 30) u31 31),Z2758,Z3841⟩,⟨Z557,Z1819,(R u121 Z3029 121),Z3946⟩,⟨Z883,(R (R Z2140 u44 44) u58 58),Z3351,Z4019⟩,⟨Z1202,Z2406,Z3651,Z4099⟩⟩,⟨⟨(R u7 Z342 7),Z1548,Z2790,Z3884⟩,⟨Z628,(R u37 (R Z1888 u5 5) 37),(R u121 Z3138 121),Z3964⟩,⟨(R Z966 u81 81),(R (R (R u43 Z2194 43) u44 44) u59 59),Z3439,Z4037⟩,⟨(R u57 Z1250 57),Z2560,Z3708,Z4120⟩⟩,⟨⟨Z452,(R (R (R Z1632 u28 28) u30 30) u64 64),Z2829,Z3908⟩,⟨(R u71 Z749 71),(R u37 (R u7 Z1971 7) 37),(R (R (R Z3234 u31 31) u59 59) u64 64),Z3982⟩,⟨Z1025,Z2329,Z3524,Z4058⟩,⟨(R (R Z1340 u82 82) u122 122),(R Z2616 u59 59),Z3760,(R Z4150 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81),(R Z4155 u60 60),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81)⟩,(R (R (R Z1366 u28 28) u31 31) u59 59),(R (R Z2643 u113 113) u116 116),Z3775⟩,⟨Z457,(R u37 (R u1 Z1678 1) 37),Z2863,Z3914⟩,⟨Z768,(R u101 (R u71 Z1999 71) 101),(R u128 Z3295 128),Z3988⟩,⟨Z1058,Z2339,Z3563,Z4065⟩⟩,⟨⟨Z155,Z1433,(R u37 Z2710 37),Z3825⟩,⟨(R u43 Z503 43),Z1752,(R u57 Z2927 57),(R Z3934 u60 60)⟩,⟨Z866,(R u57 (R u43 Z2067 43) 57),Z3322,Z4006⟩,⟨Z1184,Z2374,Z3613,Z4086⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1531,Z2767,Z3873⟩,⟨Z576,(R Z1842 u44 44),Z3105,Z3953⟩,⟨Z919,Z2154,Z3385,Z4025⟩,⟨Z1220,Z2444,Z3658,Z4105⟩⟩,⟨⟨Z386,Z1590,Z2798,Z3897⟩,⟨Z704,(R u37 Z1906 37),(R (R Z3179 u58 58) u64 64),Z3969⟩,⟨Z976,Z2264,Z3449,Z4044⟩,⟨(R u121 Z1274 121),(R Z2567 u58 58),Z3716,Z4130⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z4159 u60 60),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1390,Z2648,Z3782⟩,⟨Z462,Z1712,(R Z2880 u64 64),Z3920⟩,⟨Z773,Z2025,(R u128 Z3301 128),Z3994⟩,⟨(R Z1102 u30 30),Z2343,Z3569,Z4072⟩⟩,⟨⟨Z159,Z1438,(R u101 Z2729 101),Z3829⟩,⟨Z525,(R Z1763 u66 66),(R u121 Z2937 121),Z3938⟩,⟨Z875,(R u57 (R u43 Z2080 43) 57),Z3328,Z4012⟩,⟨Z1193,Z2385,Z3617,Z4092⟩⟩,⟨⟨(R u71 Z327 71),Z1535,Z2771,Z3877⟩,⟨Z593,(R Z1865 u116 116),(R u57 Z3112 57),(R Z3957 u60 60)⟩,⟨Z932,(R Z2166 u122 122),Z3412,Z4030⟩,⟨Z1232,(R (R Z2461 u44 44) u64 64),Z3666,Z4110⟩⟩,⟨⟨Z440,Z1595,Z2808,Z3901⟩,⟨(R u7 Z716 7),(R u37 Z1913 37),(R u128 Z3198 128),Z3975⟩,⟨(R Z995 u28 28),Z2269,Z3501,Z4048⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R (R Z2592 u82 82) u113 113) u122 122),Z3722,Z4136⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4163,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1421,Z2654,Z3787⟩,⟨Z485,Z1727,(R Z2885 u64 64),Z3926⟩,⟨Z778,Z2029,(R u128 Z3308 128),Z3998⟩,⟨(R u7 Z1139 7),Z2348,Z3575,(R Z4076 u60 60)⟩⟩,⟨⟨Z164,Z1442,Z2754,Z3833⟩,⟨Z547,(R Z1813 u107 107),(R (R u121 (R Z2945 u113 113) 121) u122 122),Z3942⟩,⟨Z880,Z2126,Z3337,Z4016⟩,⟨Z1199,(R u43 Z2394 43),Z3632,Z4096⟩⟩,⟨⟨(R u7 Z339 7),Z1544,Z2784,Z3881⟩,⟨Z597,(R Z1870 u116 116),(R u121 Z3132 121),Z3961⟩,⟨Z950,(R u43 Z2183 43),Z3434,Z4034⟩,⟨(R u57 Z1244 57),(R u57 Z2499 57),Z3690,Z4114⟩⟩,⟨⟨Z447,(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),Z2817,Z3905⟩,⟨(R u71 Z742 71),(R u101 Z1938 101),Z3211,Z3979⟩,⟨(R (R Z1020 u82 82) u116 116),(R u37 Z2285 37),Z3510,Z4052⟩,⟨(R Z1337 u122 122),Z2607,Z3756,Z4147⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4167,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1427,Z2663,Z3801⟩,⟨Z496,Z1734,(R u57 Z2923 57),Z3930⟩,⟨(R u1 Z817 1),Z2035,Z3317,Z4002⟩,⟨(R u71 Z1171 71),Z2354,Z3589,Z4080⟩⟩,⟨⟨(R Z188 u66 66),(R Z1473 u31 31),Z2762,Z3854⟩,⟨(R (R Z569 u28 28) u44 44),Z1825,(R u121 Z3038 121),Z3947⟩,⟨Z884,(R (R Z2141 u44 44) u58 58),Z3359,Z4020⟩,⟨Z1205,(R Z2430 u107 107),Z3652,Z4100⟩⟩,⟨⟨(R u71 Z366 71),Z1550,Z2792,Z3885⟩,⟨Z635,(R u101 Z1890 101),(R u121 Z3144 121),Z3965⟩,⟨(R Z969 u81 81),(R (R (R u43 Z2195 43) u44 44) u59 59),Z3441,Z4038⟩,⟨(R u57 Z1251 57),(R Z2562 u58 58),Z3710,Z4122⟩⟩,⟨⟨Z453,Z1659,Z2855,Z3909⟩,⟨Z758,(R u37 (R u7 Z1973 7) 37),(R (R (R Z3236 u31 31) u59 59) u64 64),Z3984⟩,⟨Z1032,Z2330,Z3525,Z4059⟩,⟨Z1341,(R Z2618 u59 59),Z3761,Z4151⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z38 1),Z4156,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1372,(R (R Z2644 u113 113) u116 116),Z3776⟩,⟨Z458,(R u101 (R u65 Z1692 65) 101),Z2866,Z3915⟩,⟨Z770,(R u101 (R u71 Z2000 71) 101),(R u128 Z3296 128),Z3990⟩,⟨(R (R Z1072 u69 69) u81 81),Z2340,Z3564,Z4066⟩⟩,⟨⟨Z156,Z1434,(R u37 Z2716 37),Z3826⟩,⟨(R u43 Z509 43),Z1755,(R u57 Z2928 57),Z3935⟩,⟨Z868,(R u57 Z2070 57),Z3324,Z4008⟩,⟨Z1187,Z2375,Z3614,Z4089⟩⟩,⟨⟨(R u71 Z319 71),Z1532,Z2768,Z3874⟩,⟨Z581,(R Z1843 u44 44),(R u57 Z3106 57),Z3954⟩,⟨Z921,Z2158,Z3386,Z4027⟩,⟨Z1221,(R (R Z2456 u44 44) u64 64),Z3661,Z4107⟩⟩,⟨⟨(R u1 Z389 1),Z1591,Z2799,Z3898⟩,⟨(R u7 Z707 7),(R u37 Z1907 37),(R (R (R Z3180 u30 30) u58 58) u64 64),Z3971⟩,⟨(R Z991 u28 28),Z2265,Z3469,Z4045⟩,⟨Z1288,(R (R (R Z2588 u113 113) u116 116) u122 122),Z3718,Z4133⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4160,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1391,Z2650,Z3783⟩,⟨Z478,Z1723,(R Z2881 u64 64),Z3921⟩,⟨Z774,Z2026,(R u128 Z3302 128),Z3995⟩,⟨Z1117,Z2344,Z3570,Z4073⟩⟩,⟨⟨Z160,Z1439,(R u101 Z2736 101),Z3830⟩,⟨(R (R Z541 u73 73) u107 107),Z1765,(R u121 Z2938 121),Z3939⟩,⟨Z877,(R u121 Z2096 121),Z3331,Z4013⟩,⟨Z1195,(R u43 Z2388 43),Z3618,Z4093⟩⟩,⟨⟨(R u71 Z328 71),Z1536,Z2773,Z3878⟩,⟨Z594,(R Z1867 u116 116),(R u57 Z3116 57),Z3958⟩,⟨Z935,(R Z2167 u122 122),Z3427,(R Z4031 u60 60)⟩,⟨Z1235,(R u57 Z2490 57),Z3668,(R Z4111 u60 60)⟩⟩,⟨⟨Z443,Z1606,Z2811,Z3902⟩,⟨(R u7 Z720 7),(R u101 Z1932 101),(R u128 Z3199 128),Z3976⟩,⟨(R Z996 u28 28),(R Z2270 u107 107),Z3503,Z4049⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R (R Z2593 u82 82) u116 116) u122 122),Z3724,(R Z4137 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4164,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1422,Z2657,Z3789⟩,⟨(R (R Z487 u66 66) u73 73),Z1728,(R u128 Z2887 128),Z3927⟩,⟨Z780,Z2030,(R u128 Z3309 128),Z3999⟩,⟨(R u7 Z1148 7),Z2349,Z3577,Z4077⟩⟩,⟨⟨Z184,Z1447,Z2755,Z3835⟩,⟨Z548,(R Z1817 u107 107),(R u121 Z3026 121),Z3943⟩,⟨Z881,Z2135,Z3339,Z4017⟩,⟨Z1200,(R u43 Z2395 43),Z3635,(R Z4097 u60 60)⟩⟩,⟨⟨(R u7 Z340 7),Z1545,Z2786,Z3882⟩,⟨Z598,(R u37 Z1875 37),(R u121 Z3136 121),Z3962⟩,⟨Z952,(R (R (R u43 Z2191 43) u44 44) u59 59),Z3436,Z4035⟩,⟨(R u57 Z1245 57),(R u57 Z2503 57),Z3691,Z4115⟩⟩,⟨⟨Z450,(R (R (R Z1630 u30 30) u31 31) u64 64),Z2821,Z3906⟩,⟨(R u71 Z746 71),(R u101 Z1941 101),(R (R Z3232 u59 59) u64 64),Z3980⟩,⟨(R Z1021 u116 116),(R u37 Z2291 37),Z3512,Z4054⟩,⟨(R (R Z1338 u82 82) u122 122),Z2613,Z3758,Z4148⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z1428,Z2666,Z3816⟩,⟨(R u43 Z497 43),Z1735,(R u57 Z2924 57),Z3931⟩,⟨(R u1 Z821 1),Z2055,Z3318,Z4003⟩,⟨(R u71 Z1174 71),Z2361,Z3591,Z4083⟩⟩,⟨⟨(R Z189 u66 66),Z1495,Z2764,Z3861⟩,⟨(R (R Z570 u28 28) u44 44),Z1831,(R u121 Z3040 121),Z3948⟩,⟨Z885,(R Z2142 u58 58),Z3372,Z4021⟩,⟨Z1209,Z2435,Z3653,Z4101⟩⟩,⟨⟨(R u71 Z367 71),Z1552,Z2794,Z3886⟩,⟨Z652,(R u101 Z1898 101),(R u121 Z3149 121),Z3966⟩,⟨Z970,Z2260,Z3443,Z4039⟩,⟨(R u57 Z1254 57),(R Z2563 u58 58),Z3712,Z4124⟩⟩,⟨⟨Z454,(R u37 (R u1 Z1666 1) 37),Z2856,Z3910⟩,⟨Z761,(R u37 (R u7 Z1974 7) 37),(R u128 Z3246 128),Z3985⟩,⟨(R Z1044 u5 5),Z2332,Z3528,Z4061⟩,⟨(R (R (R Z1363 u28 28) u31 31) u59 59),(R Z2619 u59 59),Z3762,Z4152⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
