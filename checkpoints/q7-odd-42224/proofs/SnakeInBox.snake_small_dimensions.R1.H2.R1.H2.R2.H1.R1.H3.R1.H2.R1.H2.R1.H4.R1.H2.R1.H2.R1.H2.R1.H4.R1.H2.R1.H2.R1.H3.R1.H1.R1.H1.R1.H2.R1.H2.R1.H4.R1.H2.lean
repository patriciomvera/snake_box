import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s2296123 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 123158724870216) (lf 57349) (lf 57349)) (lf 16040452267) (lf 6241869907) (lf 8389615709)) (node (lf 13825851536) (lf 105015911211163) (lf 123710025113761) (lf 3293455)) (node (lf 990879889489084556) (lf 1630403) (lf 136905372803241) (lf 3219847)) (node (lf 1384489) (lf 13758931085) (lf 140203773485231) (lf 136350717116456))) (node (node (node (lf 11074084997) (lf 16912449615) (lf 11074084997) (lf 11074084997)) (lf 35737416572945) (lf 68725987057693) (lf 141304358756543)) (node (lf 11879587985) (lf 1024065) (lf 6644342821) (lf 3326257)) (node (lf 35736342700049) (lf 1630279) (lf 130857723322538) (lf 16643981319)) (node (lf 8560118005452542083208) (lf 62128917192781) (lf 508966138500743216) (lf 139649520484396))) (node (node (node (lf 22541666230281) (lf 136354877866086) (lf 22541666230281) (lf 22541666230281)) (lf 106114751766673) (lf 123709890863261) (lf 141304358772929)) (node (lf 5704458261) (lf 11732696719070832476190) (lf 130857454854342) (lf 3342663)) (node (lf 3615787041520735256611) (lf 8560226109437932765320) (lf 110016824881924623630434348) (lf 16107044888)) (node (lf 1417261) (lf 8265082710607389065360) (lf 974931) (lf 109964048269376))) (node (node (lf 112710479126669) (lf 303125) (lf 15101321435) (lf 3162371)) (node (lf 14631256219) (lf 35738289045536) (lf 7584161865) (lf 3211615)) (node (lf 95119098552483) (lf 1794243) (lf 69826572574823) (lf 131951865233436)) (node (lf 1062946280693858444) (lf 990910679573102740) (lf 2039929) (lf 14228676692)))) (node (node (node (node (lf 548883) (lf 138551887888456) (lf 548883) (lf 548883)) (lf 8781505959783715651750) (lf 14967070875) (lf 16980484317)) (node (lf 5435957257) (lf 104466155389082) (lf 9445746397716005191888) (lf 3178785)) (node (lf 6375612447) (lf 5704851525) (lf 1117024664621465768) (lf 11543085063)) (node (lf 26940786647049) (lf 8707854109071898083468) (lf 9372026984762365821102) (lf 105564659515436))) (node (node (node (lf 13221601413) (lf 123159530176596) (lf 13221601413) (lf 13221601413)) (lf 91880723694654925561987088) (lf 105181121531399715726917660) (lf 140754602934462)) (node (lf 1812111379) (lf 368669) (lf 59380608024644) (lf 3326269)) (node (lf 87045020344130017658339344) (lf 1035941177416278210) (lf 62129722712109) (lf 11274616856)) (node (lf 32438613270563) (lf 62128917192721) (lf 141303419347177) (lf 109963645616186))) (node (node (node (lf 79791760533807327459983364) (lf 138554572243056) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 132504104607913) (lf 139103053717661) (lf 141304224686273)) (node (lf 14228357269) (lf 12953575599) (lf 130857387475110) (lf 3260747)) (node (lf 93469629776035) (lf 630851) (lf 139104396091597) (lf 92369446043676)) (node (lf 7315234853) (lf 12470404363979179180050) (lf 1007667) (lf 123158187999296))) (node (node (lf 139271) (lf 1515687) (lf 1144037465621479630) (lf 3252619)) (node (lf 6241394717) (lf 869299194036617376) (lf 7047028777) (lf 3342687)) (node (lf 56627600613411) (lf 1679437) (lf 69826438324271) (lf 94569274638376)) (node (lf 4228259887) (lf 14899937478) (lf 1153058409375531192) (lf 15436636262)))) (node (node (node (node (lf 1597603) (lf 15033172047) (lf 1597603) (lf 1597603)) (lf 62125695688745) (lf 68725987057755) (lf 69826438225983)) (node (lf 2951695242168969035784) (lf 8389140539) (lf 9445746397715736690848) (lf 3227943)) (node (lf 35736342749209) (lf 97926090784102505085681668) (lf 1925227) (lf 1597447)) (node (lf 468400752277372936) (lf 778319) (lf 62129856946257) (lf 11543371820))) (node (node (node (lf 7231862348606289805445) (lf 138552693194836) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 106114751783085) (lf 123709890977949) (lf 141304359002353)) (node (lf 46730922074131) (lf 11658900736126495326236) (lf 59380607778852) (lf 3350935)) (node (lf 123705863938193) (lf 44535120437257) (lf 7584194637) (lf 548888)) (node (lf 129204361732267) (lf 114912724066449) (lf 9445818464107210014928) (lf 123157785346106))) (node (node (node (lf 110512261111941) (lf 139654889193596) (lf 110512261111941) (lf 110512261111941)) (lf 8855301943827497287824) (lf 9298167940976811344028) (lf 141303956119745)) (node (lf 1677885448) (lf 17114325179) (lf 7047274569) (lf 3211601)) (node (lf 303139) (lf 876635) (lf 1135039063399416012) (lf 10469531676)) (node (lf 95119232770189) (lf 51132995510293) (lf 549504032302579762) (lf 138551351017536))) (node (node (lf 253959) (lf 16711688377) (lf 53332689952801) (lf 3350935)) (node (lf 121506840682651) (lf 9445602264933327044768) (lf 66527500509225) (lf 3309933)) (node (lf 11342766243) (lf 6241755205) (lf 110621361574202983892762670) (lf 13087604776)) (node (lf 7449468967) (lf 15101272265) (lf 8389615675) (lf 16644595832)))) (node (node (node (node (lf 4630585349) (lf 16107044943) (lf 4630585349) (lf 4630585349)) (lf 62125695672361) (lf 68725987057749) (lf 572024230268092478)) (node (lf 14026940557) (lf 8389091373) (lf 811043) (lf 3178801)) (node (lf 35736342732825) (lf 117111747289221) (lf 4501501009324950700074) (lf 14227767303)) (node (lf 128105521160329) (lf 1827023) (lf 508967238281003088) (lf 126455380754476))) (node (node (node (lf 1122313) (lf 136354475212896) (lf 1122313) (lf 1122313)) (lf 132504104607919) (lf 123709890928845) (lf 141304358969569)) (node (lf 1946361877) (lf 69823350956063) (lf 4353900032388126785574) (lf 3293509)) (node (lf 123158188531868) (lf 468418346611146760) (lf 62129722466349) (lf 1695768)) (node (lf 129205167055019) (lf 132506252353737) (lf 9445818464106941382832) (lf 138550948364346))) (node (node (lf 1155085) (lf 3959840803) (lf 69825498701915) (lf 9482770506747171569856)) (node (lf 10404224882845128286226) (lf 1581121) (lf 62129454243881) (lf 3277139)) (node (lf 335909) (lf 1794253) (lf 1135039063399170220) (lf 13892812828)) (node (lf 792728653582860428) (lf 414377900465750036) (lf 16913465556) (lf 1695811))) (node (node (lf 9961593105864873607174) (lf 1531963) (lf 53332622835744) (lf 3162383)) (node (lf 121506840682637) (lf 581699) (lf 136904835915977) (lf 3285391)) (node (lf 15503532199) (lf 14832771277) (lf 140203907735783) (lf 116559507521576)) (node (lf 12819243183) (lf 136904298930377) (lf 8255266875) (lf 17047249022))))) (node (node (node (node (node (lf 286725) (lf 126457259802696) (lf 286725) (lf 286725)) (lf 12819226791) (lf 4501428942933745877018) (lf 8389501021)) (node (lf 1187857) (lf 104466155389082) (lf 141302345490593) (lf 3326223)) (node (lf 990878240020267148) (lf 1613893) (lf 132506789159081) (lf 196615)) (node (lf 26940786663461) (lf 15906611405) (lf 140203773452463) (lf 138549740404776))) (node (node (node (lf 13221568645) (lf 16913129596) (lf 13221568645) (lf 13221568645)) (lf 62126769446953) (lf 68725718556749) (lf 140203773386943)) (node (lf 14027071633) (lf 4362444829) (lf 7315726373) (lf 3244349)) (node (lf 53328528744465) (lf 12027628456416746422278) (lf 1941613) (lf 16912449543)) (node (lf 8560118009301034123400) (lf 53331750395921) (lf 132507192107241) (lf 105565599039546))) (node (node (node (lf 40133852274697) (lf 138553901154406) (lf 40133852274697) (lf 40133852274697)) (lf 132504104607917) (lf 139103322218653) (lf 141304224751857)) (node (lf 5704491029) (lf 12953575611) (lf 130857454854310) (lf 3162443)) (node (lf 11208532131) (lf 8560262142083443769480) (lf 139104396091627) (lf 16643981336)) (node (lf 3288703013) (lf 6107603027) (lf 974899) (lf 12885549120))) (node (node (lf 112711552868493) (lf 3355738132) (lf 140202833862875) (lf 3187075)) (node (lf 1286173) (lf 141300197744801) (lf 7584161833) (lf 3244383)) (node (lf 95119098552453) (lf 1925315) (lf 62129856897071) (lf 136349911810076)) (node (lf 1433647) (lf 1827033) (lf 17249018073) (lf 15033172035)))) (node (node (node (node (lf 9518817198302440767492) (lf 139651399532616) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1450033) (lf 122060556427418) (lf 140754468831452)) (node (lf 3288604689) (lf 12550750362) (lf 8302034753247350751392) (lf 3244321)) (node (lf 6375858207) (lf 4899512325) (lf 1080992019110232232) (lf 12482723847)) (node (lf 468400752277372964) (lf 1695823) (lf 9372026984762097385646) (lf 11543273516))) (node (node (node (lf 11074183301) (lf 126458065109076) (lf 11074183301) (lf 11074183301)) (lf 91882494582086001678942224) (lf 105181121517887267174711324) (lf 1153061708313116862)) (node (lf 369322658980069395) (lf 1024045) (lf 59380608024612) (lf 3244351)) (node (lf 87046200935750735069642768) (lf 1646665) (lf 8389501035) (lf 11543085080)) (node (lf 58827831877675) (lf 101553310987325458780586000) (lf 132507057856721) (lf 12482895930))) (node (node (node (lf 79791760605864921497911300) (lf 139654083887216) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 132503030800529) (lf 139103053652125) (lf 141304224555201)) (node (lf 14228299908) (lf 17114341567) (lf 1908841) (lf 3293515)) (node (lf 1351717) (lf 745549) (lf 139104396091565) (lf 94568469331996)) (node (lf 97318390292645) (lf 1744981) (lf 811091) (lf 126456722931776))) (node (node (lf 253969) (lf 1564839) (lf 1843297) (lf 3285391)) (node (lf 6241361941) (lf 1153027620231119024) (lf 66528037642313) (lf 3178861)) (node (lf 56628003282983) (lf 5436448837) (lf 69826438291503) (lf 102265856147496)) (node (lf 7449485359) (lf 15101272277) (lf 8523849851) (lf 16107044931)))) (node (node (node (node (lf 13020446852) (lf 15034081376) (lf 13020446852) (lf 13020446852)) (lf 62126769446959) (lf 68725718605909) (lf 572024230805094494)) (node (lf 9731940489) (lf 483373) (lf 9445746396616225063072) (lf 3309863)) (node (lf 53328528793625) (lf 117111747322053) (lf 7449976939) (lf 13422362631)) (node (lf 468400752277356552) (lf 909391) (lf 62129856946225) (lf 13892943916))) (node (node (node (lf 73735) (lf 139652204838996) (lf 73735) (lf 73735)) (lf 132503030849709) (lf 139103053766869) (lf 141304359002337)) (node (lf 46731190509587) (lf 1564735) (lf 1892455) (lf 3178821)) (node (lf 123708011454621) (lf 468418346611163204) (lf 7584194605) (lf 1597464)) (node (lf 102815948431523) (lf 132506252353741) (lf 9445818464107210014896) (lf 126456320278586))) (node (node (lf 110512261177481) (lf 483379) (lf 9298154428528259072156) (lf 141303419248833)) (node (lf 2147688456) (lf 140200551866543) (lf 7047274537) (lf 3244369)) (node (lf 3020234789) (lf 12175328519692063703106) (lf 1135039063399415980) (lf 13087506460)) (node (lf 130303739125925) (lf 50583239802948) (lf 2072825) (lf 139650862661696))) (node (node (lf 385031) (lf 16711622825) (lf 53332555735073) (lf 3178761)) (node (lf 86322065875085) (lf 1153027619828400288) (lf 136905372803303) (lf 3162479)) (node (lf 127004935774371) (lf 7315497029) (lf 132507192090855) (lf 109962437656616)) (node (lf 7449600047) (lf 16711950553) (lf 8523833451) (lf 16912449603)))) (node (node (node (node (lf 4630683653) (lf 16107823216) (lf 4630683653) (lf 4630683653)) (lf 35737416605713) (lf 53332555767837) (lf 572022031244836926)) (node (lf 10805715081) (lf 8389091357) (lf 7181492323) (lf 3211569)) (node (lf 53328528777241) (lf 954875284611965122) (lf 16040960235) (lf 15033171975)) (node (lf 6789194545579406164104) (lf 1958095) (lf 508967238281003056) (lf 131952938975276))) (node (node (node (lf 22541129293829) (lf 138553498501216) (lf 22541129293829) (lf 22541129293829)) (lf 106114751766697) (lf 139103322218709) (lf 141304358969537)) (node (lf 46731190542357) (lf 69823216705583) (lf 4353927054535982366758) (lf 3342661)) (node (lf 123158188531856) (lf 128107668906183) (lf 8389501005) (lf 14227767320)) (node (lf 1053937981860438178) (lf 123709085524113) (lf 9445818463007429755056) (lf 139650460008506))) (node (node (lf 86321394720901) (lf 3959840787) (lf 53332690034719) (lf 9482770506746634698944)) (node (lf 10404368998033204142098) (lf 4362592305) (lf 66527500755017) (lf 3178845)) (node (lf 2751766533) (lf 1925325) (lf 1957999) (lf 116558702215196)) (node (lf 1062946280693907620) (lf 50583239688212) (lf 8523817079) (lf 1597519))) (node (node (lf 1433745) (lf 4228341803) (lf 53332488618016) (lf 3211535)) (node (lf 121506572181645) (lf 680003) (lf 136904835915945) (lf 3342703)) (node (lf 15503515811) (lf 15906513101) (lf 132507192058031) (lf 123156577386536)) (node (lf 16040468655) (lf 1117015867454554312) (lf 8255135803) (lf 13422420040))))) (node (node (node (node (node (lf 548869) (lf 131954818023496) (lf 548869) (lf 548869)) (lf 16040452263) (lf 14967087323) (lf 68727664902236)) (node (lf 2214731785) (lf 12752216234) (lf 123709890896033) (lf 3195163)) (node (lf 990879889489035404) (lf 46734412161093) (lf 136904835670185) (lf 10469212167)) (node (lf 22542605918217) (lf 14832738445) (lf 9372026984762366017742) (lf 139649252048936))) (node (node (node (lf 10000375941) (lf 17046683727) (lf 10000375941) (lf 10000375941)) (lf 62125695639569) (lf 68725718556701) (lf 140754603065566)) (node (lf 14027202705) (lf 8389140525) (lf 7046996005) (lf 3277117)) (node (lf 53330676293657) (lf 12027736546106338197510) (lf 7584194667) (lf 17046683655)) (node (lf 8560118009301034107016) (lf 62128917192777) (lf 141303419363565) (lf 12482797626))) (node (node (node (lf 40134926016521) (lf 139653412798566) (lf 40134926016521) (lf 40134926016521)) (lf 132503030833297) (lf 139103053717709) (lf 141304224751809)) (node (lf 5704425477) (lf 106115691405487) (lf 127558852591782) (lf 3195211)) (node (lf 11476967587) (lf 8560262142083443753096) (lf 132507057873069) (lf 16912449560)) (node (lf 59926672416805) (lf 5704933395) (lf 1007715) (lf 13893107776))) (node (node (lf 95118293049477) (lf 12819308711) (lf 17114603743) (lf 3195139)) (node (lf 18143888236565) (lf 141300197695665) (lf 8121032777) (lf 3277151)) (node (lf 92370051022980) (lf 1925339) (lf 69826572574767) (lf 138548935098396)) (node (lf 3288719403) (lf 1777863) (lf 16712016057) (lf 15033983072)))) (node (node (node (node (lf 1335429) (lf 14227767375) (lf 1335429) (lf 1335429)) (lf 26941189365801) (lf 1810525) (lf 2089087)) (node (lf 5436088337) (lf 532539) (lf 9445746397716005191840) (lf 3277089)) (node (lf 1318945) (lf 5704884293) (lf 1117020816129196200) (lf 12885426183)) (node (lf 3837138962656239321096) (lf 663631) (lf 9372022478413690945710) (lf 13087637548))) (node (node (node (lf 13221666949) (lf 131955623329876) (lf 13221666949) (lf 13221666949)) (lf 91882494649641645491191824) (lf 123709890978005) (lf 140203706269886)) (node (lf 1220629) (lf 1024029) (lf 57181181870116) (lf 3277119)) (node (lf 87046201075363972919820304) (lf 44535120453701) (lf 7315742765) (lf 12482723864)) (node (lf 10994736874783114616866) (lf 101553901283135817486237712) (lf 132507057660081) (lf 13893058618))) (node (node (node (lf 92918464454789) (lf 138555109113976) (lf 92918464454789) (lf 92918464454789)) (lf 132504104607889) (lf 9298167940976811344076) (lf 141303956250849)) (node (lf 18143619751945) (lf 140200686117039) (lf 7584161895) (lf 3342667)) (node (lf 2751766563) (lf 745551) (lf 132507057627309) (lf 102265050841116)) (node (lf 97318390292621) (lf 51132995625029) (lf 811059) (lf 131954281152576))) (node (node (lf 385041) (lf 12752191654) (lf 53332690051153) (lf 3293443)) (node (lf 88521223397525) (lf 1153027620231119008) (lf 66528037642281) (lf 3195245)) (node (lf 10846892702916925472774) (lf 6241787981) (lf 110620845065368920025317422) (lf 105564391079976)) (node (lf 4228243499) (lf 14564368585) (lf 8389615723) (lf 16107724912)))) (node (node (node (node (lf 1089541) (lf 15435874383) (lf 1089541) (lf 1089541)) (lf 35737416605737) (lf 51133398294557) (lf 572024230805094462)) (node (lf 10805715085) (lf 483357) (lf 843875) (lf 3326247)) (node (lf 53330676293663) (lf 112713432342661) (lf 8255299691) (lf 647175)) (node (lf 128104447402121) (lf 1712335) (lf 62129856716849) (lf 116559775957036))) (node (node (node (lf 319495) (lf 126458870415456) (lf 319495) (lf 319495)) (lf 106114751783081) (lf 121510733455517) (lf 141304359002305)) (node (lf 5704425491) (lf 69823350956091) (lf 4353927054535982596166) (lf 3195205)) (node (lf 123708011454609) (lf 468414498119122952) (lf 68727060930637) (lf 13422362648)) (node (lf 129204227498147) (lf 123709085556881) (lf 8892402629997261095088) (lf 131953878499386))) (node (node (lf 92368641532036) (lf 417827) (lf 9298167940976408625308) (lf 9482770506747171700960)) (node (lf 17593863929864) (lf 17114325167) (lf 66528037642343) (lf 3342673)) (node (lf 3020234789) (lf 1695949) (lf 1080994218401956012) (lf 109961632350236)) (node (lf 130303739125901) (lf 50583239802900) (lf 2040021) (lf 13423370312))) (node (node (lf 385055) (lf 136902151184553) (lf 53332622934096) (lf 3211529)) (node (lf 121506572230805) (lf 1597507) (lf 132506789404873) (lf 3211631)) (node (lf 11745435815) (lf 7315628109) (lf 140203907735787) (lf 11274936360)) (node (lf 11879702699) (lf 16711885001) (lf 8523833435) (lf 16913031292)))) (node (node (node (node (lf 4630814725) (lf 16643981391) (lf 4630814725) (lf 4630814725)) (lf 62126769446957) (lf 68725987057741) (lf 141304358887647)) (node (lf 11879456905) (lf 532525) (lf 6913024035) (lf 3244337)) (node (lf 53328528777233) (lf 918844288368394372) (lf 15906726059) (lf 15435874311)) (node (lf 8560118009301034123428) (lf 1712209) (lf 4169459615997977296944) (lf 136350985551916))) (node (node (node (lf 22541666164741) (lf 139653010145376) (lf 22541666164741) (lf 22541666164741)) (lf 97318390276241) (lf 123709890928797) (lf 141304358904033)) (node (lf 1677893637) (lf 69823216705567) (lf 131407277777095) (lf 3211591)) (node (lf 1335331) (lf 8560262142083443769540) (lf 8389500973) (lf 15033171992)) (node (lf 1053944579064430763) (lf 132505178546321) (lf 1007735) (lf 12885450816))) (node (node (lf 95117487743109) (lf 417829) (lf 69825498701855) (lf 9482770504547611443392)) (node (lf 120409073885339) (lf 4362592289) (lf 66527500754985) (lf 3244381)) (node (lf 368677) (lf 1794255) (lf 62129856929895) (lf 123155772080156)) (node (lf 1062946280693907596) (lf 14832836821) (lf 8121147495) (lf 1695939))) (node (node (lf 1695889) (lf 8254873627) (lf 123710025212113) (lf 3244303)) (node (lf 720662262378037388) (lf 811075) (lf 128108608430249) (lf 3252619)) (node (lf 15503581351) (lf 14832738501) (lf 140203907735727) (lf 126455112319016)) (node (lf 11745452199) (lf 1794139) (lf 2072701) (lf 13893173320))))) (node (node (node (node (node (lf 286739) (lf 136352864600136) (lf 286739) (lf 286739)) (lf 16040583343) (lf 14832853147) (lf 17249050861)) (node (lf 3288473609) (lf 12752216218) (lf 141302345441441) (lf 3244315)) (node (lf 4228128799) (lf 5167980613) (lf 1117024664621465800) (lf 11274616839)) (node (lf 26940786663433) (lf 15906480269) (lf 8855513644349823500462) (lf 102266124582956))) (node (node (node (lf 11074117765) (lf 17047347326) (lf 11074117765) (lf 11074117765)) (lf 62126769446929) (lf 105180088500219139439820828) (lf 140754603065534)) (node (lf 7674638256168252833928) (lf 8389140509) (lf 7315431461) (lf 3309885)) (node (lf 53330676293649) (lf 15503794375) (lf 68727060930667) (lf 10469212184)) (node (lf 1400875) (lf 53331750363153) (lf 132507192107185) (lf 13087752250))) (node (node (node (lf 40134926082057) (lf 136355548954736) (lf 40134926082057) (lf 40134926082057)) (lf 106114751733905) (lf 121510330736797) (lf 141304224686305)) (node (lf 117108525670533) (lf 140200686117051) (lf 1071984270166769830) (lf 3244363)) (node (lf 11476983971) (lf 647245) (lf 139104127639725) (lf 17046683672)) (node (lf 7315267629) (lf 6107586579) (lf 1007699) (lf 116561118134336))) (node (node (lf 112711552966797) (lf 1564857) (lf 17114587355) (lf 3227907)) (node (lf 2214830101) (lf 141300197695649) (lf 8121032745) (lf 3318163)) (node (lf 1368103) (lf 1053962173398220994) (lf 69826438324327) (lf 139648446742556)) (node (lf 3288719399) (lf 1827015) (lf 16711884985) (lf 15435874371)))) (node (node (node (node (lf 1597573) (lf 14228774996) (lf 1597573) (lf 1597573)) (lf 35737416622121) (lf 53332555817045) (lf 69827243663455)) (node (lf 5436219409) (lf 4362559517) (lf 9445746397716005126304) (lf 3211559)) (node (lf 53328528793629) (lf 5704818693) (lf 1117024664621220008) (lf 548871)) (node (lf 468396903785332744) (lf 647239) (lf 1974385) (lf 109962706092076))) (node (node (node (lf 13221798021) (lf 136353669906516) (lf 13221798021) (lf 13221798021)) (lf 97318524526761) (lf 139103322218715) (lf 141304359002361)) (node (lf 1677893651) (lf 8388976669) (lf 59380205125668) (lf 3326271)) (node (lf 106113677893777) (lf 40136939708425) (lf 8389533805) (lf 12885426200)) (node (lf 102816082665643) (lf 132505178579145) (lf 132506789224625) (lf 116560715481146))) (node (node (node (lf 110510650499205) (lf 139654620758136) (lf 110510650499205) (lf 110510650499205)) (lf 8855234388183685070992) (lf 8265136760400524181660) (lf 141303956250817)) (node (lf 2147688468) (lf 12819325103) (lf 8121032807) (lf 3178833)) (node (lf 2751766563) (lf 745539) (lf 139104127393965) (lf 105563585773596)) (node (lf 130304007577771) (lf 46734814781461) (lf 679987) (lf 136352327729216))) (node (node (lf 647185) (lf 12953526441) (lf 53332690051105) (lf 3326211)) (node (lf 88521223397517) (lf 1153027620231053472) (lf 62129453998121) (lf 3244397)) (node (lf 10847144907794593103878) (lf 7315529805) (lf 110621361578709332567638062) (lf 11274838056)) (node (lf 4228243495) (lf 16711885013) (lf 8389615707) (lf 16643981379)))) (node (node (node (node (lf 2483101701) (lf 15436734566) (lf 2483101701) (lf 2483101701)) (lf 26941055115281) (lf 53332555767885) (lf 572024230804963390)) (node (lf 11879456909) (lf 1024059) (lf 876643) (lf 3309867)) (node (lf 18143888220177) (lf 117111478853765) (lf 7449960491) (lf 1695751)) (node (lf 128105521160357) (lf 1695943) (lf 62129722499121) (lf 123156845821996))) (node (node (node (lf 581639) (lf 131956428636256) (lf 581639) (lf 581639)) (lf 132503030849705) (lf 139103053766813) (lf 141304358969585)) (node (lf 15944596496389) (lf 69823350956079) (lf 4353927054535982596134) (lf 3227973)) (node (lf 123156108116112) (lf 468418346611163144) (lf 68727060930605) (lf 647192)) (node (lf 129205167038635) (lf 132505178579089) (lf 9445818464107209818288) (lf 136351925076026))) (node (node (lf 109960827576452) (lf 417811) (lf 1826911) (lf 9482770506747171700928)) (node (lf 1269787) (lf 1144019871287689390) (lf 62129454243913) (lf 3227987)) (node (lf 2751766533) (lf 1679555) (lf 1135037413930401964) (lf 10469629980)) (node (lf 130304007577765) (lf 46734747664404) (lf 2072789) (lf 647235))) (node (node (lf 647199) (lf 136352328261800) (lf 53332622934048) (lf 3326217)) (node (lf 121506572230797) (lf 565315) (lf 132506789404841) (lf 3244399)) (node (lf 127005338443943) (lf 14027432133) (lf 132507192090799) (lf 13892911144)) (node (lf 11879702695) (lf 123709622493385) (lf 8523833403) (lf 17046683715)))) (node (node (node (node (lf 10000343173) (lf 16644694136) (lf 10000343173) (lf 10000343173)) (lf 62125695672337) (lf 53332555702301) (lf 141304358887615)) (node (lf 14026940553) (lf 532509) (lf 7315677221) (lf 3309873)) (node (lf 53330676293661) (lf 954875284410613892) (lf 16040943787) (lf 16107044871)) (node (lf 8560081976655523119240) (lf 53331750395977) (lf 508967238012370992) (lf 138550008840236))) (node (node (node (lf 40133852209157) (lf 131956831289446) (lf 40133852209157) (lf 40133852209157)) (lf 132503030833321) (lf 139103322218701) (lf 141304358904001)) (node (lf 46730922074117) (lf 11732417495893935505438) (lf 131407277777063) (lf 3227975)) (node (lf 2617548835) (lf 7969930299079227113608) (lf 7315497005) (lf 15435874328)) (node (lf 1053944579064422562) (lf 132506252353681) (lf 974947) (lf 13087801408))) (node (node (lf 95118293082253) (lf 417813) (lf 12913153249393756454942) (lf 9482761497348356702400)) (node (lf 14631010459) (lf 4362477601) (lf 8121098345) (lf 3277149)) (node (lf 303109) (lf 1925327) (lf 69826572574827) (lf 126454307012636)) (node (lf 1062944631225090188) (lf 14564368533) (lf 8523800679) (lf 14227767363))) (node (node (lf 1695919) (lf 4501284809600976371738) (lf 141302345490641) (lf 3260687)) (node (lf 990879889489084564) (lf 1614019) (lf 136905372803273) (lf 3187075)) (node (lf 1035923583082487970) (lf 15906480325) (lf 140203773485287) (lf 131952670539816)) (node (lf 12819226795) (lf 6376104027) (lf 8389615725) (lf 116561655005256))))))
set_option maxRecDepth 524288 in
private def p2296123 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x275614b87b4939f09bc174810d052e1cb44e1c0c1019d11462fe83cb135e11444c649bd8bb626ce14b87ba932b03044a341458bfa0f2c4d789430bfa0f2c16189b1137a0ba413789bd089a0e141c181dd120605141bc89b3132a059207ac0f513a126ee11780fb847a020207ac0fb081a17f41e580f5135b1f4c4bac5eb01ef14bc30240f5935e25d41688285050e23244d881b311ea03c407a80f7089a004c1be8379132a072c04e8030932b26b40f040fb93a2273c3e985eb0bfa178432c87cd079626bc20686050a46270c3e089d30bb617ac2fe83cb135e25d407d89bb136211341ad8379070a26542db81dd09ea08042c649c38f9a17f41e589af1386274e12282330101270e20689cf0fa617ac2ed86050a4617f42f086590f9a0f2c4d780fb137626c422689c3120526ee15982cf0c2a02042ad805f0b6e028c4dd49cf8f9a17f41e589cf13a30a5c3d149cf935e25d416888c9050a0a1c4d8824500be06cc47a80f1089a07840098379135b00844d649cd8a36189a4e5c8df1351272615682970e99271e06f8286938b251c1ea8157029a0f141e18866933721f40db899b03b9270e0a589c1928e139418489bf879e0f4a4dec12f13651a263448078825301e409486898cf21bfc34449bb90be03f24dcc399072a1242479c35506ba114a228c5fd0796114403d812f0482017c07d80fd080e11341ad838310be21ba37cc8f300f119fe37c867e81f7103405680fb128e0f540a585c7136f0784291860490eb090c0978874936726c44d989b5870611324d9c9af136211341c288c703b90d061ce8321068126c62038286935f0d541ae844c90eb0ef443a4987930e26524d6c0a7070a017c22949ab81821c9a18fc2ff063d26a616382ee934f1e9c43e874c934b13d42bc85b89347043417749a1915e020411882ee933f00e41a1499d80ca058c0ef499b81ee0a2a1e7c5cb079e12b24ccc39b072e131a4cbc17504d926562dc85bb0706146c1b34993880a0fa2489c5db1225264639f88eb89fa23aa4c7c37d06f20cf24c6c2c90101262e161876a931311941f4498785fe0c0419e49858c820b2c45d498381861c9a4c0c247113125fe135819a92fb0b54040486586b621924bdc39b072a16e24bcc5c707a525de123808092eb0d5c1b0844c92e70d942264455874a1682228c45506b211424b8c2d10c5125be28f81ba92db05840d981d882e705840b981b3029105de0bb857b098525ae125896980a6068a4b3c5eb0c2d198637f866100151ade37e86b692cb0304061812892c705e4261861f04d925862bc84c092bf17a42e9865a92bb140432185e892b70a843e946cd8d9a0d4a4acc15909c6064a4abc3a7066d255606080d492a70b0c136495189361274433494f88320f524a6c4ff07f217a24a5c5c707a924c6184893092930e9419c494784c6173c1ea494585d2250e120823101012186114886100f119ee33d80789283125425a493f82ce09b249ec0790d9e1bfc33c493b8a9e240a49cc17904d924de05d8916926b0e9423d49338d8e0d4a498c495095124be18484e1096124b60b3818a925700e40c949298182249e09280ce924b059c48c49238186248620d891a923f12b42e583d6923b046c067491b86120f6a48cc2b304d9245e08d8915808e0352489c5dd108924460a58262921f02b4082490d81820f5a485c2490b75242628185ba920f0c540128388920b05c413646c98dbe19ae1a9866b0d91240e03381e09203011c06848ff83f2027404048fd8b8a12aa47dc1b703bd23e627783a5066d23de161828691eb0e0c28e8366858301e416088f38cfe1be435648f181420202477c5430b6123b623083e8846f08dc04048eb864e21fa474c57911cf0c9c26048e582f2130a471c579113d23861f3833e91bf093411c808091bb0ef404048db864e0fa2361c0a103f60202331c6630d860d4a46cc4950955235e14384090c59235628d8589040e080414248d3810e0214170461b881211a230cc61b0b7a1862468c5c30b92185a467c05f1191233611d88b89197148c0ee48c9810223060d788c0918f06bc04048c58ac21662461c6c506a523061678284917f0b4c04048bd8c6622ee2328628917305840cd48b783660a2a45ac2c5010122a614388a9051522ce2eb876491630a741468786915f0b3404048ad85421d12455c29d05421e7a454c1ff0101229e11f854b0b75229611f81a4914715e431348a1892a133c256489f8596189a44ec1f90101226e11a81750345226611a8080912f0c9c1a14895864e1312449c41b07b51a1638086849123224411d823f0f9922463c482490f351f863f08012911f203c040488d8f4e004a445c6330f9122263b6877f0c9e1e02443c2490b7122162b1855d110701e41a9867b11031c04362411f8836047c23b487f82f2131243ec44108620d9a43dc03901a519ce03c804b0cf21bfc339487980be0782341c6c10ce301e4338868290ef017c040487580be029a439c12f010121c609a808090df07840ee8145037d21b61df848e90d7002c334c6690ccd21a6186886780160d4c33386fd0d8d21961b2845290c70efc12585b890c319e437f869890bf0a040ee485d8262020242dc13305dd188e31185b690b313dc0bc81a290af1ea43d7885586120f4a1b1c3630025107e1d0841f08f5214e26f84cf107d) (ReplayFast.packedGroup 6 0xd5c00942ff85fe004a337c6b10cdd1abe35886ae8d531ac435446a18d621a8234ac6b10d2919de358867686a71b9c1a940798dce01e2005c6e700151ae637386b887931bf41e446918dfa1a4235fc6fd0d7d1b5e38088c28ccb1c0433246cb8e021bb235ac7010d6919e637f86788d031bfc37943c98dae0f2233ec6d907910d4e365835280f31a0403c46798cf201e2336c67d00f1002e336800a8cdf19bc005498792f6261a362c3930d89254617e895091ab0e6c46a4673806619ca4b5c50312d523ee2a388fa93bb133c46c489b84de226a0b7c03502dd05b601a816c87930bec1e4456f872615ba1d6c38d075915b61c9856c8ae30e4c2b8445f8722117a188c2f70621012e019804a809300cc0244325806e0c92191c03706450eae1c683aa82ef13dc0bb49c585a218b24a6c64d12991b0e1cd86c292df0e6447843c1872a0f022c3c39b0b0d11a61cc846886370bfc18d431d85fe0c722c2c39b0b0916261cd85888b170e6c2c5458d87361632194c3010651186e100896e839b0e6430d4145828a07344e449bd87760202440c56110db125425b428385860ba20e6c2ad039a0b0c174826f05de09e40a287270e92030414187670bb617ac39380c10eae1d44382886d138a1d82436c7270182194c4f9875c85071d5c3a887050c820a0c3ae84510ec119fe33f807888a3106422842838c7e26a20a2c283028a0a5c3d64667859618b20a2c2830e7203043ec871707160e641cd81cd04f20b0c17782e904de1ddc31688270bd6176c43688130ca6206c0a284ed0cce180c363486d91021bd2141c1cd079603d41418a0713ba0bbc32089bd039a0f2c07a8283140e0ba413789dd05de190443689b3052e17ac3d2870b0f561cb43da876b0182271627686670d8e149c30189e48d8f18542cd82111419199e06085eb0abe15942b086670dfa1b1c4fb83db0c0a0dcc4e249f7882627da333c0c10cce1a4450785cf04ae0954486800b02de00f400e818e941f05641314a0d8c26166c08582250df31be415f4a078592263402f8101020a032c070800d00560d94503486d8ca60bbc4c6805f10da0404505c40901c1277614181cd13ba0a5c39687b10ed603044f9c1590de9277613782e905960a5c4ee4283839a03d41e582c30506003c06588cf020922060a587dd129e171c44e852313e51b8622f835311021b82332c6650015277639687b1018210644ee86f51413129c1ed4a07837e0762502c04d0335280e2f5889c93ef108c1a949dd88320a5c4ef87ba918f115c316489d8832181237ac419128d07360e686f50f8a17843d380a113b91e9e050889c839b1e9c4e887bf118e278c3e280f50dea073408080dd06ce04142f083cb019600b44ee80a50712073c14249dd810208bc0fb89b784ee09b2463c7a713a21bd40fc82b30f8a03d42f085fd05a21f4c4e980810bb6195c04b80a5020a02b44b38457091e1f2420c89fb13ed1bd64e882ad0e9e1bd43e288c708321f2409888c8918f1cbc156874f136e278c37a87c50f7e26540a589f3118e07640d9828701ba03b41b3801306fe00c404d88c8936f274437a872f055a1d3c3e282d1059e1f4c040885d0bd602543e48419132a052c4db46f58f8a1efc07a83cb055a1d3c4ee89d10507278c37a8a0300ce07441b380dd05051bd64f988c70de927763e280f507962744167808100be2774501c1050056032a500c4570c2d27fe25589fd8b9a098a4fdc14b128d27e623283b907e212224fbc7c513a61f343e187bd0e1a10644a785c70c0a148c293853503be27140d780fb0ed91bd637a81050202076406e851d01960d9c00f89f586f6029a4f9c1db03c206cc0328012839b073414249ef83660a12463c1d505091bd646381d8836b06d40a4466981b6002c33486868d8b0d4c2b686c50e021bd24eec10111e70a040ec40f5855603d4479878891eb0ab43a548f391e61e4c4ee48f391e61cac06089ef11ea1da24f8c45707d127be13782e913db043406749dd91ea26043b448f5881a277439548f38586114e14b878681eb0f2c2fe80f511e623d44a1845293d709b40ba887093d3101431449a787060e140ee44539392269c2fe83cb081a26c42298383070a07840a5899513cf0ab439349ad855a1d9a4d3c2c31391266e2be85b691eb03d43d3487d82c6066a3d3c2ad0e9d03d620680f513361e9c121823b0462090443e808107360e640a286410c5521f6161829710b71eb404047a7826610343d3885b05d21904329826f028a0a5c43e414587161c5c3ec881b104e1ce43bb80c1028a277a43ec43101c610344d6887d0182251c0a588f5119e10343d2870b0f561eec3b589a70a22277c4f2c535138923d620681e103b2148c47a89df0ff121f6396873310f926b63f687b510fb278c43e47a7852e0b0c218840d0f5a1e9c4c6805f0e5a03044a3814b03c223d40ec499b81ea1f143df887d13ca266c0fc840d13ce09143e689d105a226b24f3c7c50101266e07a87c50f7e21f44cd89e5852e1e8c4f1c1b7050927862ba8626933703d4206899b0a46277c3e982d113a1277e2f5860493371f143df899b13a1273e0ac8728935f03c41774451929e171c30281458a6a149c4e240f581ea17f41e589af128603d40a28451139e0a5c3b5840d0e5a277606089db82b2251a4ecc57d0c4d275e1bc83830b6d)) (q (ReplayFast.packedGroup 6 0x2c2605883d6927b166c2d081f1127a0eaa0c4c55b0a4102464118011001e1e3202cca9303121ebc39d8059101e0a343e3825305261e540ac8263052a02b43ad8943020a2c3417740598f5e2c5c02c882d0c922c2202cc8330bb60a4c3ca8253101a1f7c38c8aad051a1f1c325882914f2056413180ad015e02f405c875b020a016403280910cda21ac09e87e0943b203c50e4b178c6a2c2614687c683132a4c0c48b1709ce1cb4584860b0bee176c29187390e6e1c0c3988253139e0a4c13184ab09621cac05a80c5079e125c186854f0a8e2b741fe8011001e1cca584c74702b2094c39c829304c60a3439580ad01861cbc393810512862c2258bc1891526139c3058523162b03045824217842e064a589ca290a921f3208bc041022e0352588c54b0a9e2c3e40d8011001e004a586c05f13192c2e10582ee9613017c45782ee96070b2c1774b018b36156c44f4af38432088c3c4418995262bcc39680c10e5a06243d186350f7619243da84ed0c961ec43d587a50e1628d45818b01042205644ca82631506105c51b88d0960f148c582c15913fd2c0e3968a350f561c2c57b8b0104221be2580c7ab0f4a1c2c53f84ed02b2256453d899504c600f420b819912652bf60a784aa95ef044c06741898e5a1eac3d2870b15ee030457c8afd0f6a191c3d8812501aa00f40c48a6915ff0664507418981aa00f457c82e1041e06241318199157619b257ec60d05b21eac3d2870b0bc2163c32e846b09da030457c81591506247c187899504c60f3414f819915ea29a44684afb90d629a257cc0410242035257bc72d0f7618cc49487b095e72a4c544828d15e61cbc325873d0bb619243a084ed14f22ab42fb87370e061cc457b80ad016a0314061872701fe035c20189cf155e2a0c332886b0cf624cc1128531148d2bde12989cf04c5047608e847a948f168452383a90cf52bd655c83d5159f2b445674af38e8e18d4578c28d0e5d2bbe0c5801703212bb6023818e95d7103c23b4ae98066034a573c0650dfd116e22d847695cb18d4325883c9117222c3e94ae3871a0e4c2cf4ae186da0dac1ed4adf84460b82353c00b0d4d2b76366866f0fdb09643f64adb871a0e4423c4ad98742105c2d08ad786e60f6a56ac8250c6a1f0a569c3a1082e11d2568c3d506e20f5a567c66b0dbe10a2372cab90dc92b36347816e9597192c3248836959303a41ea4ac785f60bdc1eb4ac595861f4c31887cc958718d4324884a958317dc55fc109019d2af6110812105c12aee08880ce8dcb19fc3724ab987860ffc1ea4ab78082048c069409182460242201c3c3081e11642014109820e042430b4ab58d1204b2559c3930722184a558c2fb05fa1742048c041044a0ea40484aaf84b22aba53cc5f708ba29e2557c14f09320f3c2e84a478b42166c1d08a46955b17dc15d85650c292aae54184b1061a1b5a554c9010f812a4e5498aa78f062a962e9878095431ddc5504aa38a6224ca550c00f00221bf2549ca9315312a7e27f83f50bd12a761f9883a95370a343e84a998f721d145448830952f00340654a958d2205ba549c5d3151b2a343db4a8f951e20ba548c5610bbe184a547c0c1141d2a364178a890e852a2e065810495130304543c253141d2a1623c85950c312a0e2928a81892e12aa53fc3c3081e0f5253ec59f08e2186253dc55f0a4a166a53cc2bd0c2d29de2338624943b003c50e4a7584e229ce4a182f294e313e424a87b294531f145144a1f801e287a537c03301a129b6023895894d706641314a69856e0ae43364a67892a134c2554a65875a198c3674a6387ea1ea2530c1550955297e05680d094bb146c2c34a5b824a04643ae4a598446295e09282e094ab11a41f44a538176106c1ea4a518bee2912527c4c1098a08142c44a4d816a03144334455843214cc22a4a4b861212b2524c40f082e1b321d3c55b0b350e7e1d3839f146d291e2af86d6948b177c2b08614948713a4520c309123d28860078a20947f0e742d04a3d89f2130a51dc54b0c1528660078a189473148c3054a3788b211744414a35808228ce09180d49463011c2778192835306a424e8140945f00f40c74a2d8f261e6c2a486f3801e1bca515c3c507a928a6008800f0ea5289e2af8866944b14cc49746978742220a0d6c00b0d2e06b2379c0110de5288e193833e944300444464a1f80221c0247cc04711f1287600887e08dcb1b9422f4a1b88ae18a250cc0110ee1285e1c78683064928560aa81929427139c3bd4a1180be0762506c57f0a41188624986210915281e01789f78aa207824f9c2410776029a470c8e10915279606e88f68333095412b886a832b06540cc826c9397176c489817b0dfd230e16882848ff3013405347f5892e17423f8c4590d9a19ac33e866f0fdb12642e847e982b21d223f2c80f036606dc00787e08fbb06bc0d986e701011f6e0ee81d90a8a004400781648fab1f140db800f03661d4a1b3c63f13950ca61cb8328864b0e3c1924323871e0c8a192c2f906490c8e17c8322802300441b3400f801e0d9a009c7ed00251efe3f280128f1b1fd400947338e66004a3b8c7f100251d4e3df80128e231fa400947018ea6004a37fc7f900251bf63b880128de71e3400946ed8faa004a373c7dd00251b663ed80128d631c44009436186c2004a180c30100250bd617a801286af) (ReplayFast.packedGroup 6 0xc425eac583059a189a5e8c4ad09560dcc1884bcf83d211ec23b808f021619b25e6c6910cd92f2e0f581e7096d2f0631888a2914f191c4534a7182a221aa43bc1590961216e2bc8bc08b4b298c3db85a50bba176c3d987bb14e21ed42bc84cb14c61edc47384c30f5205e4278876a8b4b132c53187b70b4a1ee442d84df09ca133c27387b50f521ecc3b58177053e22c43a688dd047e152c3d6887710dd2f2611f890291bb15cc473485b94c61edc5e4876b10b623725e4ca6309ce1eda42dc1790f4616943dc885b0c9229c43da485b8996298c3db8bc90f52137c3da8249179616e42bd885b04de25aa5e5c7ad077a02042bd84c7864e131a538ca6309be1eda2d2ca630f6e169426f87b48b4b169453848dd899e1eca2d2cbcb0996298c3db84cf09ce1ecc3b585a505561e1a2d2c8e704920b6453187b70ab615cc2bd85790f7617ac309861508ae0acc46e8bcf0b4a21bc1938bd1028a2f325e9c3ed07d12f463d6809501012f3e22b87bb0f5a16ec177852310e2277c3d88419064e2f361f483ed0f5d23762bd87ad11b92f2e53187b709ca1ea25e4ca6309ca1eda5e3c9a5077a22ba5e2c087011216825e1c2cb0d870bb436182ea970710144f48b830c492f06232863d0c492efe044808508f12ef6232862a977708fc2d94bb989f614141944bb784ea19442f44b5b87f219341dc833d0686008c02a809b013a2d6c2488405130d2eae295814f10cd2e8e165889f097e09b25d0c52f02b22362531c50b1745215e097898d1741142e2858a630ba61ee45d587b50a5e142c1f987b110ae171c44e4bb189f621fa42bc32b0796106442b4ba5974a12a25d5cbb10ba61ee43d682a113920aac3d1878704e2090c53a82eb025e26325d3c1990ba12e3e1848b7a96d30b2c5abc3e30c51142e2e987b90a1609c4538c2a10f45142e2e987b905422ec42f484cb0ba61ee43d687a3174e29c43dd82cb113e18a445d826d040a1ec41f384bf010210643d98bb70f6a142c2828bab0f51142e3da84cb0ba61ee43b5850b16d22d5c181809b01460cfa538cbb10bd2174c3dc8b8f09e613ec3da876b0a5e05645384b8f976217a45db8b8f0f692ede5d885e9099614043b584ff0f520c245bd872c971f1ecc2ef85d30f7217ac2b08613171e27c25d8c5d30f7217543d78bb70f46193c32887b50f6214bc20c8bb0976f174c15087b8976b088c5d9c4e302b2062a5d8c5d30f7218142f582a10f7618ec3d14baf8aca157c44144d7874a135c4624bad82c601940f081d90a3a06fa30fc61f040e0b5a5d5c52f12612ea626685df0ac22502440c4cd11012e9e060872c974b17143024ba38baa1eba5d0c94305d52e7e1d28478973b29142e284b49737165434b85f30c292e661f284c4972b17cc5ca4aa38a4a2a8a5cbc561148a18642f98a36972b17d44414b93860e0cca5c8c5f50c252e3e3d984cb0642250234bc3a90d2d2e36105859e971702e448b4a6782b2299a5c4c40f082e29325c3c5330b352e1602380d297070b342c34a5d859a29725c0c27511332dfc4c6889905d52dfe097824705e52df635382b094e3132c49784ab14e21ea25bdc0c116d12de61118a3096ef0fbc1f44b758d7a0c8a5b9c3af07112db60fe8b6c96e3057c1314b6f93de1e325b6c147037508de125823693d727ac178498987e626225b4c15913fa2da25b5c29f0fa12da60ac84ac8d0712dc25a816b0d052d9e2988b658a4a219a341c68306452d8e1dc8344937b26f424940b7807a02dc06a4b4f8a5a2d3a5b0c52f163a0c242e284a88b0316043134b5792ea2d5c3dd4b5f84860bba5aec4a90b960f4a5adc64d07720fe424948858b42166c1d483a111092d6619384c1098a295410283650b112d5e13882cb0c760bb25aac3f1064e26225a9c24110f12d461e283d6969f125c53049f380be27ca5a6c5770b6d096e12d83c50ba12d2e0f881eb03152d262b384b4968f15d4312493f927e062a5a2c933093221aa5a0c7050ea2220a599c22916662d043d74b43848605125a0c2a10f461eb415587871286051259fc933167b1afc1914b3b82f6130a581cb0305d12ce6187815b123d2cde08280650e652cd6148872e96670a5c1144b318cf601e4332869f045a04fa597c69f04592cb61a986f096570f0c1e946c98abe1852213c6c9084d2c7620c80f68a6b108c29a860495fb0e341c8847495b30bec17b83d28d9f1b3c1d54a93871a0e4c2cc469989322bf233cc3c5015508a654980590ed608a43c186790d3201643b58a9309be08a233cc783051a1db432484df0efd08a633c878304521a663bf8a3b05261da2114c7790e5219e43bb87070eea0a343b686990bb617dc55680c1163a08a4149876912860bbc1598617131a020c37249a1843e291a34cc7770f0a0a4c4d087688cf31de43c186790c920a343b646798e521e0c3bf828d0eda18d432587850ef60304114c76f0e0e1dd41498b2914fe176c53c8aad0bee19ec33c869904522b6436b855f0b3e184c23880ce9653048c0674b278aba12d2581c879131926864d0824116052c96090866c964700f40ad81928bf7171c2fc85fb15a21b32590c11b163f02ec067413f832604fc0c84b1d8bb62b0258dc11105c12c660b78190953304f43c6405980b22a62555ca83155614c436b4b178162033a586c5310a4a129c366866f078a))) (q (q (ReplayFast.packedGroup 6 0x1dfc266877c994f138c2748804994b14bc2584ca38f9a1cbc3e08a310ed9328601782fe993f1f4c31c87c892af213c41c863d108d0116022895692e70d6c4b948b781ba22da11ac0c116e208d41314c9d81820f5264dc0bf167132660588a2a992f08941088a36992b16442b2847b08ea048c51b4c938bea1164309859108e9324627680471462063c60484b10d3208441858acd8cca2b32647c2c50511323647284b4991707fc0ec4c8989ca321e1848be2990b03740804c838a86182a640c06503c131fe30b81f30c2506e616281b9050931f613a824905e531ee0d781d89807037414348ff8a3a0a1202dc12f00b60412344c2f311fe0bb2321c58f0c860a84601415782ae0534435412b8d1204aa310c43d07ee188250ac4e9142931d663a85010f0613fc4048745034231e62ea883098eb17a42ea883118ea09cc13487830e8a0684404889503422024421892b89a612540ac8a67095a148c18185bb068a082c4954c7598ea1e7c2f48271053a1f4263ac5d5106217a463a85e11046020413887d1051a23043db4c75877a09cc4048c750f0531de4048c7583421d12639c54d0a8a0242638c0dd020531be0db85450ae61482636c0dd08152f7e26f859e8fe32ac43f84b9b871a2e6a49ec0351279219603d886495eb2b1c57a42f985f231b2503c319140d2d862708b6091cb0be45ef455989f623922a9c55306b615623f8c3910fe12b7617b8adc8d8f2acc363420587e2081223fc38d08fd24f6571893c8dcb0e44372488595c6221257ac39115e931b61c88b3e979f2b6c5e74c3989de1152503c029140d2ebe17b8c3894031704500439f87220e7a5c1c365170526f61c98bae8d2f0e3434b49b9937226f251bc391146d23861f888e097bf0e445ef497784de25da44cc26f11312e8626c8ba08cc30bdc3304bad801a2eb2451c63111452d063ab8b4080b3060402c405784de015a5e4c54d17912d6e27f8b5a93e704d44f941a984b206a2624c23d189124c62688930981b18fc6064bf984e62fe24b0c4f312c1301615089d0880717d42014a17806e285a516cae514592c466098c0491bb13d446e4ae58a8e2c42445cae5111531ae3248a3a8de71e4c3794a218f5a288250cc81f14311ede53187b698d32b9c082495d904e003c4ae4b2787860f143378b2698cf051c0bf4b278d821b341918b2698cb142c41e4c63835e0a12630cc150a0217a262fc1b705153176280864d0bd1316e216843900213166185815f0959257641380110dfd11fe2cb847e8a17257428585d3135b0a5c428495d84e6209c4ae85d312ee26b4428495d84e611ac28287d307ea257c4ae8c5785422142432c58706520eec24884890262219262ac4cb0985314e2a3860a8397017401780210396074c14380a7071203c406f4c51852e314416187b698a30aac174823b0f39313e1238594940b091c5024c4d8182312e18483d69893058c502487d80a221f2623cc2b033a05843b84bdf88b22cfa44dc40d123508d60a88bde80af226c0ba823500ae00840ce405780f6015c44d4c4582ea0b3c1364c438896182a5acc4f907ea2d62620c15d187f14cc6044b818c8a2e0261ec2eb05da08d44394c3b89a212545254c39860e0c2c4334c3787ca2ec261ac5eb0c2515761688626835715740d5851898670bcc17582cd10e5306e1ad8c1a9863008c0cd4c2f85a222ea616c17505aa09b2615c19d0042068a614c23d009a058c0d24c27852e0a4c3cf461f82f2130c30f826c92ef0b0c136817512ee305a612c5610a5e13342cd4c2382ce2ffa610c5df056e15ac30a4c1f8bd6291260ec50507f22eda60dc365089d306601c81a48c8720c4321882c982f21cc1744c15980e1f4c31b87cc9827193432887cc982320fc32787ca981f0b0c1754c0d859a2762605c45d0c2d302624a84cd095522062ef8880980f18ec327884a980b1f24327883698071f1c327882c9803146c2c64bff892a133425b459580a6069223fc6970b2a146219dc4c30676132201fc0bd007e035218fc023063d081619388e707d21314527839b040a11fc1ad808106860cf4027831e97fb2dac3b282a10e9d2e3e3bd81a189d22e3a04ec19d013a06825fcc4fb02f221fc13684c3040e266404085d317f2298c1618bfd047a05cc0ce81a300420c025fecb6b0e9e0a743a54bfb81be0a2a5fcc5d317ef0a545fac2970ec92fce06180b90e7503ee0fc80fa96d70ab45b54a1f8eb2287a5f8c649110d2fbe40f85490a862862263c4fd098d28062e38a0108152fb60ff820302912fae4a5860497d318fc16582ea97cf2f94131801b0cc12f960ac8257015e098a5f1c3d717c3172c2544bdf894e2c341e183d697bb173425548a7914e1ec448b872c968b125c5a249eb8ac212da48bc0b91239229e45382ad0f71229e48b8a630f6e27ac26584e509be1ea43da83b9114e0aa43c349eb8e5a0a7c3d1864b122e1eb405c8bdd02ba1e1c11d826f13d629cc164887097bb098c2eb85cd0b9e1ebc25583d517b7148c5ebc40d0c15245e39680b90ed6056453187b709ce1c2c3d28bdb0f62046c1318917016e17342e7825504ae12ac2568a5317ad2f6e396876b02b2298c3db84e7053e1e8c15687b90c9602e42eb87af132a1034583860a978f15d444f48a39146237c5e34bd9860602b44fe84ac97af0dcc330c6610d66) (ReplayFast.packedGroup 6 0x330c105816103be283459d84f91945077e271852f074e148207dc8cf036622dc07d825113a607720c4c27112a503ee45b81df1956233c0c4896d0f06148c07d8a67108503ee45b81df195606cc467818903b2050c4b6878301f6213402288311186235426184f918ed062645b88cf03be32ac0eb8bd90416212427181b302b206220efc1b3119e077449e8849149a210c0fd81df14fb0acc4f749f197522a4419089f083bf233c0d981df03ba22dc0b08783118621442ef856101f621343f9872317fe291430c816b0be6115c14288c90a421e9c04180a500220da451b883b07e6110424541fb83f6162e461858a949b233c0d981df127a03ec4268143149a225627c8894949b24f446781b303be05843c1804518ee20c2506c1fb0b1124f60d988cf03ba250c07d8a0d127a174c3e74a238e5e06843e04a0d81f6174c423493d8366233c0ee82850f4e01140068a8b0366233c0ee81df02c20a1410588b70886112c008893d0a4126de1fa8a22927b156c15985d30f0220e4461884f09c61b3a487c0c10e851b3e53e82e084a332ac63940fb916e03ec1288cab18e62122128c0fb0366233c0ee825113a62122128c1b3119e07744a181df02c2052c02288b7027a0a145f682b30f4e07e43bf88190e3e1fac416825109ce0294461884b0bb624f400885110a42156c30a85c90b8a17d413184ab095a031405a837310cd03ee0d988c301f506260c58167029103ee45b81b3119e04f40c480fb12da07740ec85231956052c391882110a21e0c26f85db0446064c0c58cbb181221dc2d0859b0b8a109c0448565152a29a207dc189149a13b402288b70366233c1058a0d03ae05840a580fb0b1e1b3c41988310bb60a1415987a703f20b8412880a5127a0044290855b0c2a29f42e4882904c6110c48746cf949a011445b81b3119e082c50681d702c2052c07d858f027a1b3c42882850f4e07e41288083136e0044290855b0e4a1fdc276858f0bc2166c2cf853115c610344ca874695c7314c082865d015a11ac13185cd04ae12b418783090cca1b441d549b7801a112c54546cf841628340b0814301f6178436782b3136d1b3e52684ed041628340a58189032600cc571818b0bb6075c0b080fb0b1e04f417088d3021a1b3c2ad85650ac2331c3f9816f0d1e1a4c55580790bea0422663c8cf036622dc14281f904a20294290893d00211b3e5718a830bb6166c5ef861514fa14c42e285f5095a0bdc18486630d9d293602288b70366233c1058a0d03ae05840a580fb0b1e04f43ba876f0e0e1e0c3bc878509be176c14282b30f4e07e41288a83014a24f400885210ab6166c30a85310b9217d45268262941b22dc0d988cf03be148c6558a0d10a12f666638782941b137c2cd8561108605ec0a4418981f6163c45b81b3119e070413c87d10fa60a141598cc70eda32ac0ee820b0f4e07e412880a509be176c3de87c30fa2038c0ac8a83127a00440c4859b0c2a14c42fa866b0d4a0ac249ec44b07122f6408240fb808a22dc0d988cf04f204f407182d9128625b40ee8cab03b2052c0ee8523038220c439187f30f06139c65d88770b9a0c3c13182b1016a1a9a022c8b70366233c2ea85d701f605cc66489ef056633340a4814b141a07743ed8523008a213442484e7118621442ed8cbb10ee171421382c30fa1109e30b822305c22ecc0c985a1011a0424198836b08e224f2022c8b70366233c07d8173199228343ed85d513de33340a4814b03ba148c66784e7056612cc02287eb084e17ac2ed8cb512ce18545a58cbb10ee0ffc24b83710d89109e461884a808b06cc46780fb02e6332450685d513de33340a4814b03ba148c66784e7056612cc1e580e319a617ac2ed82a113be259c55986150aca157c16183ff03ba148c38687bd197621dc2e6837104c61b5c499842700361af435b8a3706220c940224cd3836627bc16188c312b5333e15082c30f9d28360d980fb199a05244f78173119e33242ea88b71286075c3d389d3199e2834668c2a10f9d28362738cd1020a10342238cd3141a0042669c2a10fa625d43e64cd18292052c6684ca38542328a668c0ad13fe14bc6614ccf93de07e446787a7010202944e981b301f633340a481d71286082c15981731992175c2ea88b7109a1f4442484e71186195c42882e1199e32b441d83eb0925333e21e8447107600440c48a7c999b05ec07d4cc98bae1e0c66485d50f02175c3c18707116e06cc3ba83cb027a07740ec87db0a46052c3bf84df05421db465a840d197612c454185cd06e2098c056801b020a04cc3bd8729082202bc665cbaf0cc133264a18cb081f703ec4f74cc7937625b265dc1dd03b2148c0a584aa81f7233c65d80fb12d932ee46785d7036632ec0a581d9128605646594cc182b21dfa65dc8cf0bae2fb40d98cbb0a4607744a18cc1198b2124661c2a10f99330645b81b3119e2fb429181dd03f202040528ca90a5e210c24a84ad0606230c2c58521002232fe2238388997b211c297884c9977175c16182b305a232a465d88491812210a65dccbb11b220fa65dccb719730a843e54cb7983e256a65ac8fd0c0932ce3c18cb185421db2657c43d09152fb60d98285119e22dc4e98bed0fb532b6170812511592fb60d9816114222fb40404cab8a9e151c00847db83ba15343ed4ca99952134c271883e9953)) (q (ReplayFast.packedGroup 6 0xe2c1ae835f072a0e641aa839b1496271441385db0e722b7c08681110242046450f844309160fc43fe8047032204fc56486150b36167c30c85f30bea0dbc3704ac980fa1c5c1c585610aca2a565e6816e81cf039c5644a4b851a1eb240dc399073618b2260c15712650a461cc839b138906f624c814082ff1ce41cb839916ee203c1f483f503421ff203ec81b00fa0e6c1ca81bd02fe1f1432785b10a021ddc2db82430f2605542798817092a13fc3fe84cb072e0e645bb8a4b101d05fe03e82a117b101f60bf839b072a06f440d807d0b6216d42608a9510460d741af839906aa0e6c12187c50522196254ac82305561e4a260c1bd10360e541cd807d0b62194c3e28a9502ff01f40de881b072a0e6c2da85b10c9218c43238813104e1f14105817f0f5a0ad452b873882ff01f40de881b072a0e6c2da85b10c92191c40987c504161ce409282e1056605fc3e2829d0f2505fe1cd8395037a206c2d886490b6a08fc4f7839700fe0e6c260827702fe09b203ec07d18ee208c65181bd1036191c1ae835f06aa32ac14f8a1e9957110c3054ca398ee01f44118c819026175c40789290e7131de150807c98330e5c1cc8a2387d60fa2506c0c10e7116a6093867085230a44506407d837a206c1ca839b0f8a16a43bb82490b6e1924411877706ba0d7c1aa82ab052e1e4c51082ad143e01f43eec163190100960b1802503c101f603e86e70fba05840ed45a98b52207a4bdc71707161be22d4c4cb0f8a1ce42d4881312f6203c3e281bd10360304511879302a61bd4411864915172f5c4ca4a2381821f140de881b072a0e6c12185b70c92208c4f6814492f71f6438b839707160e641f483ed0ffa011c2eb882312022adc0698113015e02f41558b3104c2064c4b6c1e7031d16a640d8395037a0e6c32985b704861e4c39c835d06be0e641aa85a9104624f450f860b081a10ec40780bb02a6251a2d4c65304861e4c54588270a7a288a0dec97b12da06f42d487c518ee1e4c0aa8c1898ef16a43e2881b06ba2b941508c72987b09ac2644c19903e132c2918397073608544ee88170316059c26445a9903625ec265896d103e06f4291835d06be16a4516815515c6205c27a87fd14fa2dfe2eb880e95c705544ee4a7d861212c22d4c81b12f616a44b6881f037a148c4118ae314fa205a571c4cb09ea2b8a545c39907362a2a571c7fd16fe2b8c5bf835d06be0e541cc83550c0a1034247810d02661ce450f804701d60352571c7fd0e2e0e2c40981590d3212ac2588605092e10445d78be50e7125ee4b6881f037a148c1cb839b12f629f60ac89dc92f7130440b496d837a206c1cb839b12da29f440b496d8a46299a0dec81b0eee25b411f81bd103e14044bd83970732178c1f441bd903625b41ae8ae518e61ddc0de8ae3102e08fc2918c190b5227740a5819d04de0a843e24b7f86ba0d7c1cc8355073617c42f58b7f1441306611f8bed86ba0d7c1aa8297054228843e2826f181d2a2e165862a837b206c4b6835d15ca31cc3bb823f037a0d7c1aa829705420ab451087c5143e05e413782c3102e0ba41448495099e03bc65d496d8eee25b4545881f0f26148c0ae89dd02f2205a545ca8b17b3174c4114a8b86be0d542fe855692db1e4c4b6835f06aa155a506c9c5144125b6545881a837b206c1ae807f06be28345728a2d037a2db4545877702aa148c4b6881713ba207c14e81890f892a2e545881715c713dc4cc4a8b9516174c40f4a8b8a4629360ae89dc941b0d7c1aa8a0d0aad288e2f5835d06be0e541cc83550c0a0abc2068a1f0266123a506ca2310362834411852306ba0d7c1aa81b303a6073c0ea8a8b12f62b8c31f86530c9e209c409881f0bd622744078605055a103450f8a4d021a0b9c39c89dd04c2299c06a8c190eed2dfe4e2882695c71f1454ac2a110452a2e411881b039e283451185230b520a843e28c0f04de299c3bb4a7d89e61302511c35f06aa206c40b855703aa073c50688230a460e641cd89c5104e17ac53e84f50b5213dc3fe87770c0a0a843e28a23021a2e1439c4a7d87360e5c2604a4d820a031c3734a23881a0d741af839507320d54177848f0502204c0808421143d28363d68297104525b61cb839b099111fe2cd847f0b3124f632581330886123a45bc2c70c6a18aa2c5c39b0732209c31786248b0b2dfc45a8c3c83f7311404041d792e6024c545400d83ae00320fcc77f09ce211a006c1b3119e07e40a18a7d0019050e4e9854d03b900360d988c303f20d6c07d8585001a0a840a1400d858600320a1c7cb196e1f32006c1b3119e250c0ec814303f2269c022800d041221cc54541f9916e06cc467801113de07ec0ee852113a607e40eb858a83f725b449e89ef056603ec0d983a703ae07ec3e5496d927a22dc008854513de0b0c3e6493d854203ea0fdc8c3196d077e07a87c683af24f40d981fb02f605240eb83a702e603ec0ef8cb0927b011407d85fd0bb107ee0d988c3074e05cc07d8045116e233c0ee87db127a07ec28788d5167507ee0b9817b03f632c249ec8b7036605ec0b988cf0fb60774461832711aa13221d3c2c313dd0946128800d116e06cc4a188cf008a03ec2fe83a7151511363bc84e7105d0e9e4d3844c84a321cc16289ee83f7062444a82a114461f1a0efc1b3119e03ec0ee894313a606cc461814b03ba) (ReplayFast.packedGroup 6 0x201c2e0861f109a190e2eb8c4d105d187e2ed8057028e1e041378cd0840b0a8414b87cf12a61eda04ec07d1301015e0a385df00ae1df4411807d0bbe176c15082ad052e1f2c3af89770f6d015e02b8c3700fa174c0a3878305420ab414b82ab0eda1d243b5876904e20624161817d10e6251202bc5d5028e177c2e080570efa20ac04e85d31086081460e8c4d100508162ef8cb8813b177c02b88350baa20ac06085c10ba6253c421405780ae0274102827309f62edc62e85598ba633121efc2a11091027603e80570baa176c30685d3040a09cc2ac84fb02f217a41368207010202741ef88490cb60624279c2970f6d0f7e0a585c3112a190a102c14700ae174c2ed877f0f0613cc150876d1112075e13885e880af01f40a385d50c1a163c02b82050ba6075c1398bb10ab213ec0bc8bf9176e05fc136861f040e0f9c0fd885d07be122c206880f13331f1c4afc2a11061203e2e08c9c87bf027c05281a283af17043bc8c4d0ee5015e03e858f0baa18342e983df04e6156427d817917f22d642f4895f04da260402b82e3131a068c61581d70b110f7e0a385c10ef21dec3c183978182253a0a3c3df028e176c5068159072e1f3c407881f01720a5c15587630f6e1e7421a84470586278c50c43df828e28342ed8159101e0e5c4cc83df103e02e43b182ab00fa1f3c3ce82970f6e0034460877100b60202525c193031e079c55b80d302262cc24ccc5db141a203c2ef88411332211c525880709d205642df881f015a0f8418184ac949701f41f684f5064e239c262857b02f602043b883bd062e0cf24ccc1590b7e138c4cc81478bb6203c0a38a0d8baa203a4fbc2ad05561d3c3c48435088e31bc514480f8bbe203c49ec7931055208e2e98842901f24f42c78823030218343c989f71052203c2e98ca7138a20c24fbc8230f2624f42c7860d08d62d643ff84ef0e7227160ac85bf133314bc255497b8ba61f4249ec397127a250e3c987c6927b208c1cb85df127a3044415883f04e2068454f8802927b06042e1893d105a03046608262927b01f441182710c9e13cc2f48b9902fa0204126807d02b21e4c40f80b90eb621cc17948958182098a413c1a11005205e2df8816904705642ed882f0182207e2e182629037138c25548178a66138c530481380fa250a407c80f040b13e41f98895040a09a42f4420589f21754102480f864e2d6a3fec5d7105d1f660d088068f8b2a7442647ad90621e4e06087778b86283a326c64d18e91d662e9883a8e73174c418439782b20e5a38bc5d51055162e30585d30cb91116421879f18de21221b6c47706da11e21cbc5c30542098c2ed80c1072d0f5e2e9882e873720c43b28447086a02421ccc4490866111450f439786be0e2e2e98c7886bf051c41743558b7e2f42148c07d11921dc40b1887882ff09cc61b85e8828f175c426407d80fa05fc40f83550bbe051a0bfc29100fb01f440f817f17b10d560bf858b104501f60bf88230bae203c1aa87c500fa1ce403fc0c105ba033a03ec80f00fa1f6438b838b09be283403f83d70b9e172c1e183c504c62dc4254815116cd01fe4078a0d00fa137c1af87ad0fb20e2c1cc839b06120c3418787fd072e097425081510eee174403f8817138a209c2f985f5167e2ea203fc07f07361d623bbc7fd00fe01f43ec871707160e6c59388170eb305e42634397901e0c3c186807d09be1f6438b838b07320e6c1318a830b9206644e28933104e2ae430b435f86aa0a343e2435586be0d541658826823b0ea408e435586be0acc03f807d072e0e6c3ac87ad14a20d523acc2c306bd1aa635482b086bf01f440d882700fe09bc1af88170ac2308c3ac432f865e03423acc07f0ccf09bc136435f927201fa0bfc35f104e0a840bf87c4872b02bc05e866e86bf01f42c7835f0c1a17f43338655103e0a843e2807f072a0e6429789df05560ab420687930eb208ec099848b028a0fac40746e784760512370c5eb1639199e15087c500fe0aac5f6823b0f250d7e1cb839907d20e5c1cc8b77101e051c03e83f50ffa0d762978930828f051c40b407f80fe1dda1aac81702f213220a3c07f0eee05e427d899880ff051c03f835d06be0d54333829711ee2882333c6670f890a461cb83990736176c2ee82908ccf0a8403f4291904e205c61e862c82ff0e641cd8666828f0d74070817f103e01fc03e84ed0e721f6438b86e1028e052c148882713be2f94652869913fe0dc405e80c119221982370c07f0a5e01f20a3c17f103e01fc03e84ed0522209c2f585db04f217f42c78717072e0d741af83550736051c3c982a10f8a0ab450f82c30d8e27bc2b086e7102e0194264816702b2062c10589f6828f0aac03fc73900fe1eb4411825302b22b24131407f8dc21f14411807d02fe207c27687d90e2e0e2c1ae807f06be0e541cc839b04f222dc1618827050e0a145258793037608640a9818b0326037c49e88130e7201044bd8147102e15840b5859b0a722e5a4bdc07d02fe207c27681530432062c0f781930dc2208c020897b15ee2b260608b7e949701f40bf881f0dc2208c27682790fb21c5c1c581c10bae203c0ac8a830e722dec4ca80c119360c3413181990d4624cc20a82b08dc3208c64086e10e720b740678c190182203a0a3c3970736051c26446e190463204235817f103e01f411184ed0fb2)))) (q (q (q (ReplayFast.packedGroup 6 0x51c1aa8621106d190e09e8865008a17740a38643106a284c31089c5106d190e09e8865008a17740a386b50596139c1558799138a20fc31f8c0d0c851ad6022813d10ca238c1aac355028e0b643108ca719821c7c40c87eb100a0aac3bb8047017a02bc52543558b7e0cac1f6832711d20fa42738cc108ae1ddc05e8ab706aa12ac35a853b0c061b4449ec3ad08e9238e022881f0279205e00882fe827b219402285dd028e175c41d88430c42212409e877701721d9209ec4e702b2051c16585dd10860d742df858f0eee02b440b84ad09561e7c1b9813d1012143c02388f9031e0c840b384c4827b0c0c0ac85c301c61c8c3f9832b07da0c9c5f383e907c204f422b8467081a0e6c1b1847713c6019408680e101f9236e008800f0e2122262bf889e90cb015c4198057008a20f441287f70e4a051c16c85bf0bae21444328889101613c40238159055631645f28a4a9113015c432884b008a175c42882ad0ece244c1f6832709ea295426284350eee272c0568bcc90cb015c02285d710a2207e27689c4808b1e4c02247ad96a62322022c35d028e20bc0228159103e02e43b1805706ba213c42385d7109a303431f829705561edc3ce82c70c8721cc5af46218c7e238a022c35d105e01142eb880709de163c2df8159197a12aa022c14700ae0d7442782cb105e0fb42eb884d055a0a5c15587630f6e1e7402289e513c628643b884470c85051e0a3876d0542051c3d688650eda1e0c31988bb05a22da219ac5d71011051e49e87ad10ca18840a387c701822aa423285dd11121f2a0a3c4650bba1f2c1f583e906420c9c3e0804709e2240405680b90e9e10f40a3833491130fc446d46218f260a84310485b90b60ca2310c621127a17743d68865111227dc421885b109127de2ee84650c4a175c415857910592226319863d1091188615082230f5a219431089f70c6622ec536888893ef29b44044621927a13b414f82230bba1eb443289f70c66119445d86250566156c56f8b550b3e0434415875f073a18824fbcb6b106124f61ae87cf127a196a4a1c465144524f62e1835d0f0205642eb8895105d1eb64fb87ad105203043bb877a8f5b27dc4a189f7024a1eb44e187788f5b27dc49e82a10f5924f654789f7180e177449e4c07851a21944fb835d04ee1e4c3d782d1178209b44168bb582ce2ed2547c9f706ba170c547878093ef175c4fb8cb297a30a843c149f78bae21942df8b810bba2f443e887cb02b2139c3bb80ad095a12ac14b83030a5e1e8c3e682d113ee15e431683e307c12f462eb8bd117b30a8441d4bd1824a2f441508b8510112f465b5886491d313d44744b6b87962dac5fe82a1051a22ac3dc877707da011416889e3015a1e341cd8bcd862e0f825d1c0110dd92e062eb835d0cb61f3a5b4c28d0ed52c4e3e6854316252226168828d0f51219602b878500ae30442f1c0570bae187a285c5d718ad0d761ae850b0c7609c45e1450b86ba0b6428585d50ba6015c428883304e2305c2f1880b179a14bc6038bd08bc73074632435d86ba178c4448c3316ae0b44602435d9112219460c850b0baa174c02b82a10f8e1f2c3e0835d04e631845ec488990ca17542e985c1106231344044865983214141fa8c3310ca18dc5b4486587ea30cc28585d50ba6219444485d50b820a843e383970f912da613985e8911330cc60c85050ba61f441398889115526261398c5c92c725f4313857d0101219631c88651311142e5b484fb02fe2da44b185d50ba6015c31d8b810a1621424b1cb6909f6258c2f1817e92c72e8c5b484fb0bd2258c6194ba384e62da660c8c170c762da460c8c170c76308c5d185e89867174c02b861e984709c460ccc19054217544a14c198baa174c3d687829287250c3b649b990ba26e260bc5d500ae1e14608c79310652fb60d0883097b31f343e887c706ba1f2a5e1cbc3113d2f463e98851141a0ab43b3885790ae29d25e6c845126220ca5dbc82908861d6a5d8c83d08861d9a42acb81193d142e02b85c11066142c42a880a96cf02b41818b66911322241688b6f185223225ccc23d11912e06328863b10792dfe2bc84c290cb119445d862510ca25f25bbc2710f912d9e20683e0943705740ac87688b0b286c5cf407d80fa16120fdc07d03f5003603e800c828701f40a1425180fa0942344c07d0d111f6e03e87da967f01f46194b3180fa316a581c07d160503ee03e80fa808b01f40224ac980fa305a478c07d11e12ae603e8b8092ef01f44bb489980fa226242bc07d10ad21ce03e8872914701f44514a7580fa29d211bc07d046d251603e894494e701f4539400f80fa003a4ddc07d1375004603e8010931b01f44c647a780fa1e9a4bec07d12f922fe03e88be915f01f4457436780fa0d9a4e9c07d13a5237e03e88de919f01f4467487180fa21c2454c07d1151232603e88c8916b01f445a408180fa020242ec07d10b92a7665c88429537170442ac41910a928363d082ab10a1260603381d9134e00ac082495b91561f441558788911317843db8c051535203e1508783106206844044643818e0c641f0461f92b621420a3c30307c1015e2ed80570c3e177c42081470f0205e432182051099196e150884c8047058c0cf8023003e0f82321c5db00ae051c3c085df108223ac40385c10c85187e2ed8057028e1e042ef884111d6) (ReplayFast.packedGroup 6 0x319a4c2c2dd08ed2196225895c84430b841b68479044229923bbc54f0b151b463368a69041e0b82321c0650fc10e5e1848159095a0d74521849709322e221aec309137e246a0a3c11508ed018663f86c50c250116022835d0bba1cfc554806102f21b440a3839680c301840228728828f2aa403080450e52051c432872e828f011455481470b0b0b44128c28d0e59051e02280610e520a7c14e828d0e4e1cac396817313c60a1c2c2873280c32cc4030898515510186022835d15522cc4030874505960b6414b82ad05561cb4393872b13ca09444f188c116aa1ccc464887310260514321873a80c32aa4598863517aa01141658889028e2d542eb80810eee02b45f9872710e6112c030810496ab003c0088732952b00d454a4b31808a0d740c085e104ee1cbc554828d06ee1cb41688bc104da2ed43a04ab78bae0dda554c35d0bb601143a3435d808a0d743a149a5877a269254dc24d0b751ad61f3862c897b1dc40bd826c86bb12f41ae85d3008a09c43a282970556298c39586b5181d0d7625e80450c760d7425e80450c76191432786510baa2aa439e873b16b22a6c39a4aa9808a1d12547c4f7177529b63ce854d0a8a286252ac9ad0ec5292e31b8639106d244e11b88589173312411e88b90ee122ee05285b2897b01143a185d3072f01141bbc8ad0e5d0d763a385df0e7d051e2338628808b01140a38985072d0d562eb8832852318cc3124205885a0dda02bc5471431011602b835d040a0d540a38045052217743e58a9d051a18cc61787b286ab244c4274205828e01141ae8057040a187c14889c505a22ff44ad835513321194316857f0b06217425e8297054205145cc87a2897b256c5fe87d1051a1ee45b788c9050e0194026823d01ba029c1dac3b501210d5623283eb07d205e41aa862d05aa25f4133885d047a31246578301013e22e21aac43d0b0612f4040885d047a32bc011809f060205840cf42918f9e0a841484205828e011402b82050c6611942eb88bb0c4a0b442bf857911c60b54168863306aa25f2471c9f7053e0a343a6435588862174305848f076a029404c8555020a2eb4065429185221f3a102c46b0fa60a7c14e828d0ece2ec43d087bb02e62324098823d00be040406e86ff02c61fe447d83b512b9051e0228397040a17740a388e304de26cc1aa48e391c6051a511c83113a30a5c3d74147840a17741cb8045028e20d43e4829f05420a74146875d10761e5c3d882d102e60a1c4f185850f7d051e10285dd072e01140a387cb153a0a8414f829d051a1d7c3cc87b301f60b444f182870e22161646480dd02c608f449d800e828f051c2c249c5929e27443e8494f85420a343dc45858b0a266406085c11252253c3e841478b0a0e5c4e282d1028e284e3e389cb851a1eba4e2c397008a16144e28147828e272a4fbc7a3052a1d3a4e5c5c1125231343e049c58f8e0a7c14e828d0eb61e543d788c302e60a1c3f080dd1192058c3f2823d138908161cb804506ba272c10287ce93970d741cb804505420a46426829f053a0a343b1879d0f6e0b444f180fb052127162a78878840b09bc102884d136718d45e149ad886e112c50c429191920a1c11e829101ba23b62a78a188b0b01142c288ed135a17742eb835590860d544bb82970f6526b61ae8585008a175c426820584de0ab462882050ec605d443948ed8b0a238e1cb804510cb05e4368c2cb0ccd16161cb804506ba2e042ee858510ca1f2c0bc88eb0f821b443e484e50bfa1f3432f852f074a0a5c2cc87a30ab61572432c2a10b0b161440fc5d70fa11e4e08d874e8b0b2e042ee8585074e01141cb81790da313dc5bf45858b0a178e2eb883a8b8703742df4585872e2e042e18125051a0d742c285d7109116162eb865f0f72202416885848b87051c2e1439987960e641cd45c38bba0e9e2eb8842872f015c1cb883306ba213c022891311d6202c2e08c4c872f015c1ae884f072e0114489817904de254c3dd85d713590e5e02b85c10bc620cc1cb8c4d10150e5e02b835d109e244c0a3c8eb008b015c0a380450f0a0b2c3c98057008a051c2e182ad0e920e5c3bc878505960aac14b87690ed6278c4f283a711821bf455080810c87031c223805a872f01143bd85c30b820e5a2e1c35d008a1e0402b8785028e0b2c2ee877d0b82170c3c18635111218a42338aa10bae1de40608c9d04c6286c2a78bd686ef10e41f58b31001e0c041f44045828e0ddc165804506ee1e4c0a343778c8601140a380570b8605643688377087a1d9c05c826286ef015c1bb82c313651b4602b8c1086ef015c1ae884f09ce244c1f586d106ee11844768321064e202c023881f09120e7419b481f80ae0d74427880b02b21fdc39286530eee212c057852f19210dde02b83eb12ba207c3bb80ad01720f843b383770266124a40fc05706ba213c1f581590fee1c94329884b0a5e1ddc05680af07c23244189880a8da3015c36847938c8222ea368c5fd052e28344f187ba8d6b09044644643808a051c4c280570b8621440ac85d7112a20ca2dfc00f00221efa022c79300890d5635a8842827b04345c2404590ca011409e83550eb602e43bb4355828e17744158621105a13b42df8159138a12ac41885230c6a182c621889f086e15fc50e413d808a177409e864306aa1ad6156875e86ab011409e881f10ca)) (q (ReplayFast.packedGroup 6 0x1a8c158430582a221a20f2c0750f921f1c39786e30f9e0c1420b840d018229fc2c7865d0bfa182c291893f0eda1a943d18a510f9605e40f246a584ba1f2420d84170e5e03043e78a7f0f7a1f0c13c815d09be0ac45f186a509420f3433585f30ba124fe291870d0f7a1f0c5424305818229fc38687bd0f860f542e386170c2a291422e85650abe2e6c23d8123060a0342371c0750e5e1f2437187c683cb1c343de85f714a2185c30a81e50f9611bc2ad84c701aa010c3e048d184a617f438687bd05621a8c447c30f0331079630a81e50c2d1b8e060899504c62344307c46f019d01d603a860f13311b7e5df80d28da306641e485d08d8b232412288788d4300f406a460f80ea2f6403a892906ed05fe27d817e80eb174c03a40db87860f1406d45a98a8e06dc0ed4305802e03041ea83db0b8e0f0c30a8565137a056418286728ad310344a344a5886e321218ec30d07b5086e20b83a108f5079622e89bc828f29fc4334115889610dc5aa407580ea266403a837705420304493883a80eb01d43a18941107101d603a88290e7a0a343d885fd053e0a743ae8797022a051c12e81590ef6057c0a5840d01821f8c40888c9119e020c11e88fb10f2148c2a7854b0b7e20dc1fe80dd09be04045f1810d079a0dc40f280d4828f0a343d880c10e361f8c40882630b92173c4648ad1121a020c18781990dba29a421483ff0c2d045639e828d0f62030464c8995193a0f6c2e383c3003a0a743cb871b0fc6204439e88c90106054443586e314d2185c55d845e80eb0a7c03a872712521d6a03ac115053a0a7c1078b9d028e01d439d877914261e54092880d081a17f4460888f010608f402f84a50566086c1b4836d063a115c0a58c6d11f62872252c5fd01f60a1c14280dd0fc21f940b1893a84372dfc10d431d86e2088445084e5105623ac3ff421b88561b7c33585f30c2e185422e85690cfd01d6146807512521cb203ac92900e90796626890d0096128433a85d10be61b5a03ac40d081e105c14e85fd0e6e1cac394821b056607940a5825d04c2057c0a8831d078a2d4425084a5094e174446485f3010608f443c86d70a961d0403a867b042626f42cd431d8e6e2d1443589330be618542e8855b0ace144c1e6873f17c605e462a421b8bfa03ec4f1828701ba1ccc5aa81630d89079639b840f082e086c0f285cd17aa2d445a2421b8e6e0f4418482630e6a086c46841e5895a2284272873f11d61cd20a3c28d028e1cb449487ae828f26140a38afd022a0a741078b9d0bfa0c7439d87790f2a0494460847b08ee223c1ce8457047a017c3688c6d0b520acc17081e50c1e052c1098ae510f116a6460888f0bfa03ec4f18285143a1f842a781cb10f10796092847b028e2bf435082e10c2a16a430785c90b8a17cc10981e504c62cb40a080bd015e12bc1b58cca8da3112c21b8a1d0fca151c0ee431d853a0c744948a2b130a2bf42fe87290da224fc130815f02a2246c1ea83db0cde21ac39a85cb094a0c343608933064623ac5a4873e927f03ec5158afd128e270405680c50e6a2cdc086813b08ee020c10d8a690c2223ac35f886b0e7e0c8c24c84cf0969086e10d89908da317f407d844b086e2d5439986cf8a8e06dc4ce431d92521caa08ac31d17ce060413b828d173a083c08a872d142616943d58125018225545078a35007a056413181990d9e302c3684115841e060413b893f02b2139c3678bcd022a2dfe2fa84590c2d24fe14e879116fd083e17d82f70fbe243439841158bfa04540ac84e704420a7c215820f0dbe0ae422e866b0be6185a110c37106ea12c2107c4e702b22e7414e893e822b139c0ac8b9d081a0a742fe8417081e0e5c5428523041e162c15c845d022a163c110861696ff2e740c0829d0e561e543c58a1b0182105c2078b7f04c6139c5f28a35150a095464d866f03321b3453485130c290c7618e8be78e862506494882e863b0a344c28b9d17ce2bf418e894097cf1cb44948a12973b1c644948702930b17d422c89850c2d250614e894102b2139c5ce8c07095a12c42e5836f07a62f9a603c30d06d62f9e39d812508f52e762738159028e060413b829d0bfa24fe542820f9192020c10785f30a261854367c2b305b624fa107c66311061bac10782b716961b3c2a04a8589ce05644ff84b10956006c5a28be5016a1cea4a0c72b12521e523bbc561173908ae267894080eb103c03a845d04551b165e48776828f11740a346a185c211ec0f5860e8b53079c307422b8c322f3452486c50d4216a42b082e1170208aa362c4170c322f3452486c50b522a125eac0c516e12d4605a8b50979b0e4c1c88618978308bc63d4b9b8d2e15b436286fb074619c2596c36f16592aa64de8b950c292a1654282e0945702d4515469f8a862872307c08f00f22e6c34f822a84371254267845911420c24186860f0c2a291455485671782049c10d82e08c1f17cc3078c8c976b056c5da4bc395be21225e0c9dd11420c34596cb2d0a8116a608a85a8863b2b643ef402980520c72110c5f304412eee2f5853513792e060458b80976b0c3c2564bb186122282452c50111492e6604188c897130dcc3304b81811e11e2507c5c9141d2dfe2e48a1b04c52bae22c8aea96d705844dd819a96d308f40404b5982ea066a598c6650d1e05b2554c6151842159c51b49bf83fa) (ReplayFast.packedGroup 6 0xae43b180c1050a0f641da802598062324006858b13c608f43b888ed00490f6640e87ef0e420acc16c878104ee056413689bf03fa098c25e808104aa095c00a808315f5046608c80fa876b0a743ce42f985ee0bf426f84ac824303ec5378ac701f6176c0908bcd10de11ac26683de856b163c128c045098103ee02280fa843b0c3429883d881f7094415c874309be163c260829f0e4e21bc22182b90e861cc439b85fd08d60ad437280fb043a1cac46082f90e7e05e43bb85f30bea217439887370bfa0ed23bbc7270c2a156c2c9877710bb02b442e89d68eef321c263873485f3158424a8a450eee18642f985f5076a09842558bb10a620be20e5c3590395275e0068b368a53139453e41ab8a5206aa0f2cafd03c917062e08b26938f2f3455449a78abe3252266c5eb09990e5e2748396933b0e4c5cd4991871a2cb23bbc5df0eed234e17e8b44919f003463441ab8bf206aa3e2c18116650e063278c7c8257152c6394029870200a207dc7270bfa0a7439580fb10de110c39b87310e0611ac170810d166e02b42668615021215945cc812a8dcb17f4437846b0e061cdc39387290886088c170810d053a1cac07d8b37139e02b44ac826311a6172430a81090aca04aa16dc74309da1ca215ac2b50e5a0b6c14f84c105660a74393872b180623044f789e30e662d540b1854f010208f448142db8e520acc16d82b905b209dc350c26d02ce2eca334c59b0b3e0dbc1d544c190de11ac15087230fe6208442488ad018201fc090829f099a0f7e55d83de82430484260458b801a300c14281af036e1dc442e8a1900ca2672266c5f30bea0ed21efc6150c2e159437243b58b8e162a16ec72310421fcc3a280c115f20b7453486a115fd0b5e21186688573174c16b886f057209cc1f98c5c85af0f7c15c860d076a0a8442184fb05b209cc5fc817904da130c10380810b120b5c28d851f1156233c11e81dc876b264443787c518821e7c2b082b905b22ff44e283b50566186422b84cd134d0ed6464823d118221744678b6f13c6300c1da87f8934f1ddc19083e88f8b178423587c49323307c16d8c24912f01244c883aa901f003c5d1464d887e153c305445f885e287a15cc5d310de0ae415085e108d61f1432642b985720a843c18849115a0a743cf822310de0f2c5f68809051a298c4ac80390dd2117a088c11116491ba61dd88c8827f04fc58c445f87f213e444b434b85ee0bf425442b990de11ac15087830e461fcc41088491086088c26c8561051a1d1453188ab0572203c4648083148a171425b816b16360d2c33886e90ac2117c30c480f8ac2088c52285f30bea232436b808317fe05ac58d867a85730a84424878310860b643a2828d14c62ff445583cb0566278c40786d506d20ae236acc0301210ae6195872310420a345318b9905720adc2b084d9044621bc23586710daa0eac2cf499d888204122c6c5b90b76150c2c645958a0608dc2ca81750339165628182370b2a02021eccbe107b1261629189dc92832db41b2c365138d24f60aa8c3e91ff12542698a60831b01240c648d186fe00c21a2c3f509fe0d12437c60d05b20f2c03a46a1817e1a82434c04709e2064a3c9c52b0c0919a629d86048c23269c1c289d7040221ba08cc119163d162e567894a8983089c170427b8836224c06a80190111036e21b8c6c80eb01d439787c90f8e036c260827a875f03041d744c18fa2030420c85eb141222721d7ca7f1932130213dc7c90e5e1f4406086f483cb19c451b86d51279036e0f280db00ea1f243e3872f01821c343de87c304f61e8c2fb82bb057a05440af89410cca2ca433d427b80ea1f243e3827b0f9a07940a580db05661cbc2c5876d075e106c3a7815d0f1222442a589ef127e07821d7c7c901820f6c64c801d01120ebc3c9458b82b207921d6c1ef096d09ee2e980750f92079406d87c70e5e030438687bd0f861f3c53f8159075a1e8c2fb82bb057a09ec149815102be137c5868be3148e12844308b810c2211fa1d6c58f05661f241d6840d08361d3c2c5815d050e23fc3c480dd0b6b153c51443ad8e5e1f2406083db193200741d683af84f221a20f2c0db056601d43e381e50cd21db43e687c90e5e030438687bd0f86265420d8417081e1d3c13185c90b9a173c129890d0f4623441428287034e037411b830f06122c4c0cc87c11266140c288852d145214641d7855b0b6919a603a87c90f8e1cbc37186690e9d1b8e06086878836251a334c5d301c601d43e487c70e5e030438687bd0f861f3c4ca8417081e098c5f28a8509ce173412a891f176a21ac468852d1265079603a87c703ca174c206858f0e5e03043e7865d0c16148c26f89fe83cb01d40f243ad923a1d3a0f2c7c7132a1cba06dc0750f921f1c37181e501b6106c39780c114fe1f340a5870d0f7a09740ac876d075a1e8c2fb829314f2185c3c4889108de152c0ed80d5034e005c0a889410cd209fa1d6c7c908361d3c0a5815d0f12152c36240db8e5e1f2406087cd02961c343de83d507b6326412e85c7003a185c22e81590eda022408d874f130a1e8c14987891122152c0ed81a702a209fc435868701b502261ed847b01aa02245708331075a012c4c8c6770da9261613c801d10d317f438687bd01c621a20f2c5d303c9250612d84a116a124fe032875290d305440ae8b7c8d4b))) (q (q (ReplayFast.packedGroup 6 0x1d4a57ac5d50f8d23b60e088910fb91e4e51487d50a8a23b40ee43df98261f3431b83df182917b62f687928da71adc3694ad1850a2b943134abd877a16e255bc00d0e5529c645682d9156d296e1628c62838b07142cf4a59836e204c0ee4a3f90e606bc6474a0f89be3292503c00d125127e615c89e9906626e603f874692bf030405c87c708921d3a4a7c21915a1250e309861903d22e52494c0c70ea5241e0b88b6a91f70c24272891f016a0314311835c91c70b44161885105721f4245ec4e702b22ce453540278056009c07e485b82b2064a400c10701a519361b884a8840b11944a18b47040a27e442d45a58c9a174c2d247f982c601945e083191626020236ac16300ca1f745e486cf0a8a003a367c43518e119a60328031140e06dc0ec464d8b4a1754326465b93d231c2326c07f12bd015e2a780568b4b196c03f87fc87b301fc16fc5d50eb50b762ea87948523111c21a85be80ff24a403f82dd05220b6430f829f0ece0a743d082df109e169455e80c10fee2094392883d07b2212c0ac81a109be326c56f822304c606643698111169619a22d2c2dd05220b6430f829f053a1e8414687bb0f0a2324494823d0ece017c006883d0262129437f81630fba23ec57a442982be29c216fc29105ba0b642e9861e85230b6436788e30d9e0a444e181250daa22c431984430c9a10a4629860b0a460a3416f810d0b4a28842318a3f091d1b5614687b08d9f0a44168828713861b3c36a8a5a8d9f270c092810d05a20a4460188bd053a1e5c00689e311921efc2df805f0896153c367810510020ec448346d58c66283a35ac1b70aea1482311c417081e0f444df436380720342100c3630402189a1b1c06519162eb2100c065175a08040ec4291852217841e585d8862b040c04a80fe85230c542e98291053e1d8a148c3630f020c540d08807051a1edc14e879d00fe0a4441c8a59108e18c451d86b5135a22fc5a389d3077a188a148c46507e218cc14888bd0886081c4dc4363862a174c1b146cf801a0a141ab81af16d21f721b1c315053e1d8c14687b7053a1e7400680db06c6153c464823d0fba0d5a1b1c00d14321b3c1b1431585420f2c42687f917a22fb4404829f0eca22ac4a782d1118223244f18b6f0daa013c55983148ff30a843fc43f5818208d45f1431587620c541fa47f99156253c14f876505a2232460189e316de0a1c3fc8090962701340b1803093b3020445f89d88c47119c5f7862295ff0ef44844801971e200251ec15d125d0c7620b831c84cb189c1328a3c92a316fc2a188368283254425b8517028127e631e89f895f71ecc464879895f30b441364af58a9e25724dbc4d5096d23463188a3a8d6b18c43138a3b0aea26b21fac3f5136e0cfc2c386b48ff31fe407688d095670a140d78081180604ac4e983b71565231e2cf84790ab6231a54cca990cc92b9628f82010b0d2b861e183d495a3138c0aa818a959f1d94220883a81b7119c06d47f980c626ec3ee837b0ff1162e1db82450b152aee5ab85e891a3017c02689bb02c623444814ab3839621e2554c107019d2a16601800e94d3274c2db4a2d850e283e3148a098812037a46bc8d701bd2806043895493af2acc2f58820937f234c25643d988860f620ffc1ff010116a61ed84e50c06321a260c5a911a612b45d584a888bf0374081805f11510b7614f82b90bb621bc01282d905ba253c47184299162110c14687b507b3191c51d42dd85ba0ae42ed886f08d600941e584c10bfa030414e820f14de0f6422f88190ec21e6c2668443137e10a457249bf8ec20034009856993761f7222fc3cb041e03042fe846b0bb6191c22f874b0f22110c65584cd190610a4516445f8c8e152c11f860b08be10340a5899489830b7415c85db10de11ac1e582d9098222ac5e880c105422ff41078a6f104213344df812b086210a606e856907fa0f2c10780c10c2e28044868c9d15a22bd41878429092e2e9c36e49bf801a08fc3ee878c8ad30acc60142dd83020ae42ed886f08d600941e582dd0bfa030414e820f14de26fc2b4864709ce330464d8b7b128e098c4ff830d03321b74377842906a215024dfc52309ce2c122b4ccab0c161fa42b442dd8572176c437846b054220843f984e70182056416e8b7b099a251c4ff86150c2e0f342898af491db091446448ad915a1cea1ecc77f0c8e1da41ec87488b53104c595445f8c9a16a43058cab08bd22b64568025102e1d04323829f0e4e110c51d829d0e55205e15c85db10de1cea189c313102d2176006871087bf01142ea807485730ae42eb885d008a0ae430682d9105e01d401283df108d2386306807490bb174c15cc2b90cb51dde02280748dd3059c44046e5818e04122c5c54d0b7512f6388800d0f3100a601483e08573175416c8045057226621efc647053a0a7c3ce876307b3152c65543b593c6300c5aa42b5818e1cca090c037006a12e208cc6950df503ee29d84a8804b03ec15a80c1004a0a7c0904025804a0a343db402581f6046401282b50182048215ac07f01f500960228119056a0f2c43782b90ec60f641da844311920094098805f047a04040828281019600ac50843d985720f643c0822305c20ae415a886f02321d8c22180fb0f020a743ce84e3044625645bd8303021a00e40d088070dd223821ecc0450566046415a80fb10de) (ReplayFast.packedGroup 6 0x26f43098943129611cc2cf48bd82ca20fc42e88410d6a20ac0228ad315ee11ac3068075015a29fc40a87e70e3a11dc23c841b07521d7c4de86130bee17cc3d98933117a2bea57bc0ad15ee1cfa4d0c4291265043e20d810e80db1ad44158165107e02b440a87e70e3a1e645b48b6f16d60aac4218635108a14cc39f804514fe2bdc03689a1171e15944de8a47082e2e225c7c5990b3611b45c4c1c3128d26865698b7c80db01b44d04b7d937a250c2cd4b6f90ba21040b2885296d32174420816510a61e640568b6b16d21df40a982ab1086182c29189fe96d71e6414e87ca96d31ad414987b3019209bc03e485d90461ad4415873f00fe1f2c064885d052e0aac3d9879911e61f5403280ca91e7032407680f30196204c01588f305dd03b60768a3e96670bcc17682411169215e138885695f725dc3be485d8d6a20ac39f807f0f961914421863b10b9234603f88a584e21f2a42ec8450bd6059458e883e8d6b234435a873e8e2318d444f46b58d6a1ecc12980ad052a1d7c13180c70e22217443ac1590ef921760b2825304c6052c1498799051a1f2c2f0823b02e209bc466819d0072141c06a8053021a263417446b58d6a1e642eb88038556210a371c2c311491ad635a875f055a0e9a35ac0c710b9059640a871d0d6a1f2c599877d02b21b8c32786491082210c15582ad0f321d7c12182970f66059440188fb105621d42918b25119623260068447086a1c4446d806514b121d638e86b50f961b8c327884116661df40ac881502ca200c2738649108621dc34c84ab0bde125c5d78be50e7d0596599877d02b21ad43e586e30c92210c327884109ce0a5c3d982ad0ebe0aac3cc863f108a17ac43a8263015a059429185450a9a181446d840d01ba28fc07f416596661ad43e586e30c92210c156875f05561e6414b87b3001a2bec0b28b5290eb00343be81590b9a12ac29186c5119205960b2802110e92d8e52d808096b7174c42046e38dc61ecc5ad829710852d6e599877d0dc61ecc12981590bae20ac1318b5781821cfa52fcb45025e21cc45a8a5e968b0bb45a282f28dc71ad43e58b5b03721ad43e586e316ae1b8c13c86b50f96279446d8b630a92310a5b1c84305562bea5adc6b50f961b8c0408b57849a04bc5a4c2c305dd2d1612688b48dc71d7c599877d02b21cfc15688430bae1b8c4154b338d6a1f2c124826f1666192442182ad05561d7c3cc82970f660b0c59bc8c115912cce35a87cb11321d7c35a87cb04de092414a8b2d981e1eca595c3bd00f6140c2dc8c0115fd2ca614a87b2964f01943884b2590e628fc0d780ef03b91b4602286d08b5f18fc12185ae8d6b11ac35a48d18baa210235ac2d9008a2a7414f828d053a1d7c3d987990a96175c415886f108a234421b844b0d6a236a58fc79900ca12f22f7c5ef0822181258dc021014d16be17788730afa16cc2db862b08ae0e742d789a308f12bd603d8136939b148c30289df15ea27344224b198266194c1794af58be217ac3d982c71089297e11c82ea821f043c23b4989813a0bca4b0c2eb05da08e4438493f860612c2495c84505721f2a494c84305560ab414b8a9d0f321d7c3d98133087a232e00687110dcb019437248a584de24123eaca3f02011b564ad89c5047e1b520e4c1c7039221a23c9c04714bd0fd6091804108f6023c0c940f982b2139c3e882ab138a1e24006872f0d721f1c49480f907ea103422384350faa1d4c65a80650a4614bc0ee89d30f9903e627382ab0f1200340ac86b90f8e24a43c9840d01f203c422384350faa0a2465a87a711951e4e1558789001a1d4c08684e702b20aac3c4818100ca040c45284ab0b8a1e4c30248a581ba0194291852f0f9a274c3ed81e110be06bc3ea8081076e072a3c9c15909ce005435c8be50e1a0884301869909622e1433046b98182265430189fe87eb003449f8104828f137c060899502be05441fa830d1456051a32dc4e509c2179e01687ce862f011412985f70ba10c4e18b831289ff13fc3c445e58baa213a2b1c16f0a030c4435c86928977158c0b584ba87bf08940c8402d87be00b202ac5790ab900b601685e70bca0152132c2650f990d1629187dc805b1f341a285010bd200b42ea83f30f82174c3e3872f0f921f442dac0c10832246a1a2c76d0baa1f1c1a2872e89ff151c2da41a58296057444881a4805b00b43e643ef971212b21a2c1a10f9a1f04016c4ff00aa00b41ef87cd0ba627145fe88a507e60fbc47089d90b16017c168865b0f2501561ef85e90e5e01543e085d50f8e0684139876c80ab1f3402a83df0bd209cc5ad83450f9a274c452434587be17a4139876d0f9a0ee42dd852314ce0c9c3e540558baa0152132c78911221b5202ac0550e5e0f7c2f487c711c209943e582730eda134c5bd8303068909963e6832712c101561ef85e90f9a01542ea88e10af2099202ac3df0f9a1f2c02a83bd00a624ac3b6405587be17a44c4827300a926261ef87cd009e17544b188e0805b00b42ea80ca914b174c4ad402d8f9a007c01688a50f922c643e0898915e92c661fc8b18931322943e483f30f9a26243b681a10e5d2c6627f8b62914b25ec57a88a50bfa256a470c7770fa522963e6802b005a11ac00f88a50eda0d163e683df0e5e01141e581a10f820d141de88e112c61f4a452c27311491b560068a070daa)) (q (ReplayFast.packedGroup 6 0x251c5ed89fe8407175c4944201874e016441a85fd1251021e02c8835010e24a42eb80879056021c0b2c73f00fe1f2c01088410182016441a80450c96194c3208843107e214c422852f0d72277c2f58be304ba12841e685d0810f1cfc03f87cb004221040608165107e214c043823b0f3214cc45240878e7e01fc3e580c100b220d404382f305d6098c08688710296255410180390335059602c8835049225841798b1910e21d7c1628b28810f094c59640218e7e17842e98843010e00843be85a50f9609d415682970ebe01f43d94021810e174c421873f00b220d449482ad052e0aac54e882b0ebe1ecc3cc813308be051c220843111b612f40db881305de076445a802113e6209a0a3c10511e61f52043c5e100b220d43288639125501d616586350c51016639f807500b210340b2883f102a1f9c38e86a3010e191442082011056265412e84330ebe10dc22588db0a22051a219c059010e11cc48e420180b2021c2398449116d021e02c86a3081a059442182ad052e0aac3af87b30f32117c043852307060804415843511b612f428e881303b2052c0b18ca91969080602c80870706059423583cb12e61542043c0590d46210c14b87b305561e64156875f05b201d4464882b01ea210431d884500b210340b28975107d01d602c8075108210cc35182d9010e210c1568297055603d43af87b30f322324415408780b21a8c20685d7105626540a5808708960e143af82a90f32078411d8874810f016420685d71056265412e86a302ca20fc40a87e70e3a214c0a38511010e236c3af8b8304022112351c7cb0d462a72219c0590706208c46d88cb0f962a7403f84331055232e02c83831046236c03a884105b2232c42182ad01ea1d7c21a882a919701641c1882311b611cc21b88b7923a1d7a411c52300ea210402c840d02ca208c4e6884308e6151c3cc8853114b05744ff48238f962a7414e85470f311ad613b847f85860a1203ac07500b211fc3af86b5089209c454e4717875208942d046b580ea2344415447f80ea0a7c45244738172030423f407580ea210c02c84730f961a8e03f829f08ff20ac224875e88e701d44218059081a059423584730ebe0aa414a811b0f321ecc5998af508fe2104429847708ae175c4158c1b0402161c45b884488ff01d4411447380ea210c043c059089610dc46d8511089220ac2068165107e20543f3871d0ba621044ca825d028d01d602c85fd153a0ab414b82ab0ebe1ecc3cc8b3301e228fa02cc08700ea210c02c8841153a0ab4155875f10ae1e62043c165107e01d442180591082021c31d88450baa1b84415445f801a2c9a043c05910821cfc3e5807f0e2d01d65ad805980b220ac1d3807504c20594429883f00ea14bc2f788150e3a329465a84ab0036107446980af0e7d01d602c882b02ca20fc42980870ebe01d42978cb905560a5c4ff87990f66052c0ac88cb0efa21cc51f80ef178101d602c83a7105501660b2883f10a62d5c02c8417043901660b28853107e269c35a8b570d4605440af8a7f102a1f9c38e805917c62d445b24059810e1d7c42183cb008a11ac3068075029605743cc81590efa08ec49d815102be05944298059107e20543f3871d094e128423f854711b6117c3d984730e7d11fe043875f07960114235860d00ea0594429883f102a1f9c38e8b5303b62d8c0d387b30bee2ab453c825b144e11fa239c0450bee2ab453c825b08e6291c0918a008d47059441f8a7f123e0c3435149a7883214bc437826119691ad635a873e917b058c5e046b582ca20fc42980c110de1ad4421486f883221762978bea8d6b211403f87cb018218d4305852313fe05743cc8c530a9e236c2338a7714ba18a2239c66d134e220a100c165107e20543f3871d0e7e030c20d804507aa173c4a58a2b023626540a3842914f6157c5e78614810f245c39f406d813a0ba202cc85d10820594429806d0d6a217442080ad00b22114043877d04021d7c2398a870f6511ce0e0882b163e1cfc03f87cb01da1f544798635102605144214201810e1df435a882b015a032620d89da810f1ad40648059108a1ad442e8841105601b439f807f0f9608ec04380ed0dce26a431a8842810f20ac39f807f0f9608ec42280ad0f66094c14b82631086052c31a82010195016635a882b015a01140b2883f14fe01b40e0846b0c1a01d457b8059043611cc23d841b0ebe1a8c0ac877d008a11ac43780ad14fe059441f88150fce1c744bb87b304a62ab439f80d5046a291c04388608d4720543f3871d1506247c499830f14d511ce35a804508d601b442e8165107e20ac57b88bd08e621bc0568a7f102a1f9c38e83a908da28ac35187b3155a1a5c33689a788522a0a351c1c104f220ac3f3871d0e7e03244ca80e30d4522f60b2804508d6183403a85fd052e19543d988f311ed01662398af7008a1ad4415846b10de217442080ad02ca20fc53f806d0fce1c7408684710e7e048c02c814517762e3202cc6b510560114239846f0e7e265408d8a2b08d621bc03681c10fce1c7402c82790d470ac421486a280b31cfc09186b5105601140b2883f015a11cc23783db08e2043457b846b10de29fc03681c1102a1f9c38e87b300b22ab44308a470b3e0dcc4d3447395ee1ad4022882b015a059441f8a7f102a1f9c38e8ad3117a11cc091873e88e7) (ReplayFast.packedGroup 6 0xa343dc800d1046019457481b70222278c62f840d07ba0acc0e6847b08ee32b4132820b019e0fa440481dd04c2261419342658a220a343dc87f3008a24d41cf8445056e308426d8cad0b8a2f2a088c1b700ca1b9409d80a1142207740b185450f0621244f182b315bd0426045807f06aa175c3bb408b809a1d143a385d7102d0136150808b0bfa03e43e988e10eda0aac3c489c50daa00341328a070ea601940b18bc10a5e277c20686e511e204ec0268668811717f45fe402781161a74088822c804b20443e480250f2e042415682970eba1ec400680270f7e04b63728a5b10e5009e3cb8109052e1ec4156875d10221f24012836305210096414812d021220a4012875d084a1c6c41b885d01761cf2012c8890f621e5c01387ad11121ec43cb8025107a0b1c4f787bf00ca009c42981af036e0a0c08485fd039e16fc4f289b4850721cc4098c7a804f22243d88025107a1e5c16389ef0f7e009c0e988c2804f1e5c015881300ca2c940828027107e170a012c109116e22243d888290e3620dc01287c90f2e0a0c1618813166d0a0e141883910521c6c41b802516ed16fe3cb8065020a1f5400f80dd010227d42df428390521c6c41b80250f92042430687970bfa178432a88c90eba204c141877b0e3620dc27688890f621e5c414873d01820b0c1778b0716491c6e3cb88c910521cf403f87c90eba163c45188390e36215a451c8290e7a01fc08488a3052e1ec2451c79711921f24121875d105204244518b428b871e5c07e8a590b85232615681088f332bfc4c28798917b30b4040428382120a0c45bc2ad0eb90a0e3cb88110f9208ec44487b1117a22dc41c8275050522f63cb800d10e628fc07788bd0f7d22de0848797001a1f2411d814510521efc0b180650dca07640db829091471e5c5928a3f0a9a15142e1488b84de0ba2444c29702110c5618a88a890230a8408446d38c7e30344088a2c87570dac18886d3075518b602a862c9077250423f481190e60d9a3cbc10905561e5a3f1c17904de25ac3acc98d0f651c6e2f08b1114960ae441e418584de06122f1c4f70c9209242a185070b650d8e0db847e8213178c4148109025b22243e4410986c61dec3ac88390e7a20a40608109107604b441b84ed0e362c1c2e3471b86c605643bd45c797ae251a096c77b105203042c78159025a251c3ae8263081a094c30587b10a9227944a843638212171c124889904de1d7460782950f610c161b183048d1722d414345c7906e20a416c81090b8e0b2c04e868a8b8f171c41e468b84de0baa0c2c2c3050a262460781f511e104b60ac80c30552251c3cb840d18d5042639e88290eb220e445187c91076222c45b8acb0182011438d87e31022033c0688041030a00f44ca8263033203a42e4868b021204b2408c1590182034402080cf09da011438d8811132a062c13180e9042217240848ab4916f20ec45187c91596222c414877b0b8f1f24137873d008a030406780d10b8e021408488b70f620b0c374c26d0dd21eca45bc0450e36204414a8aad1569171e3f188110b8e039c26648a39052222603f873c90ff2d4406288d290eb0b644488b3e90b30b0c60781f785da07dc4784845852e21643da4553831e070c0c8451d8f9a1ed4422851d0bae004c2a9855106b221c60d9800d17f5216615682ab0ec200343cd451d8a3a11fa422c84508fe1f32429c81303b121162eb87cd0a3a21241618845055a0aac3b0879b035e21cc3724845870626c4587484385562122420c52f105920fe1bc838300ca03c4409898103c2217c0d781cb010120d618c8cbe905711740848476904f1ccc411c07f0fc2175c150878c902b08642cd480391be0bba3f3c4f70ae518ae2be82cd0c5512ce2598b2a80ab12cc572402180aa00823e5c4b315a11636259858c8f6724e40104799934a00823beca8f00411d7e48980208e7f2224010471d91d20082310c621004105fe0bf80208dbf12cc65446a391d600822eccc6f004105ce0b98020898f131c010433b867600822d4cbf90041161e47380208b07293c010457f91ba00822bdc8a3004115e659d802082ef05dc010457390fe00820bec17d004105ee0bd8020864f0c9c01045718af6008225fc4bf004114362c180208a1315fc01045078ae600820bcc179004113de27b802089f713ec01044fd89fa008227cc4b30a1913d627c8020899313d401044c58966161a261c4c9004112f6261802088e71314010445f8af20082220c4b30a1110ce2598506865312cc194430590b20082172c2c70c4d080e2098ae0837f048c36f401d93ba00742544165817a2dc20a3c63f0c51046603f88ac810f00440df4059823215c2010c059106a0084101882a80430594421873f00fe1f2c0108841010e016441a82ad0ebe04cc1828799028e0b940a2430582ca200a0a3c73f00fe1f2c02c8835004221040b28843055a1d7c09982970f6603d41e5845f028d080606083090b5105961008059106a1cfc03f87cb0c96008442080c1010e0594635879902ba09bc305877d0a46139c4ff416580b220d439f807f0f96192c01088410182021c429860b0a4627fc0ac81648403016441a873f018220543f3871d081a10fc21788db0a22251c1ed8ae11456057c182416584de1df2043c73f00422104100882b0182021c3be815902ca17641d3c4e7058b))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a8a3d6c05b12851eae02d8a648283016c0a0462380b6188a260c05b09811e5e02d88668f23016c4df44cd80b613321d7c05b075d1dee02d88d28df3016c37c412980b604a22e0c05b0b8108d602d82348eef016c430477580b62eba3aec05b14911d5e02d8b968d07016c34145fb80b617ea39ec05b16191c7602d8a468daf016c55a46cd80b6220a33fc05b15b919ee02d8aaa86a7016c1a9466380b6198a335c05b0cd519ce02d86d68ce3016c366466d80b619c22e1c05b0cfd16f602d867a80f3016c03c442780b624ca1eec05b0cd90b0602d82c0873f016c339439384a6098a1c7c90f105d0e361d98492863313d418c437d826a263218dc3a50ac2135c0e3859e856f28a4102c011001e209a0e9c3bb067d0736395807f0f1101be1dd81350049016e0e682b7103a016c1c9881880b70adc40e839f101a0e3c1c6805b07ba1fea02dc06f073e203402d88210b860ee2037c06f040a1c743fd406f8b7a074c264806e83a70e7c0e9831b063e0fc4193834283a7074c15b881d073e20341be837f0b6216ec2b884270ff60fc4249896f09111c762de87158772132436cc32707e20cf2148c46507d1074e02d81d30b7a0a4431c86d88b7b016c1cf880d0b8620820e9c2b7103a016c410839f101a16f42ed882503a6106430282910c7e14bc40c4291873e0a420e9c2b7103a176c412839f101a18e40e946d993ae20921cfc39f008a01bc1c98819039a1b6438e88248db3016c4eb439380b620841c9838d0a5e137c2cc45e589921792317c2370b7117961dc83f708c20c9c2bf8313067916fe1df88ae873f175440e4391864e2f4a1a6c48d0146122202dc1cd00b50d1e2328b46863310fc3054265877216ea03bc98d05d5016e02d806f840a1fea02dc62f05b21f5c1a6834700ee01bc38a839107260e3402282b704ca16fc40e87750632192456a84f510322bf420d84ed081a1d5c309859f0e6e17dc10582190a461eac3c8800d16c61b6443c802b00b50c66022839f103215ec41283190e7a237c2f2473d89920ee41f88493088b04d404088df0ae216e218cc4c9081a2bf421f83b9085e111418c439f856e207413287750b7e0e4c1c684ed0b32148c305840d02b20e7a39bca9316f9050600381408e370b645a146e7840a23ea36ac2d90dcd1b4e16888d6872f08141cb469d806a2cc232fc2c70da512ee26c84ba8cbb14cc51e465984de2622315c63f0c55195621d8bb6809b1924026446b88d61952329c46b0cb10fee23583fa826f11ac09b444f88d6113a328c46b0cb91246235865e878311ac1e0413988d604e2234c46b08d1009624880248917122c012448f891e0092246c48d0049122624480248927124c0124135826a0092230c461004910c62188024885f10bc012442d885a00921f5c3eb0049121e243802487e30fc40124485890a00921dfc3bf00491206240802487770eec01243b98772009223ec47d0049120e241802488c7118c012446588ca00921d9c3b3004910e621c8024887f10fc012463d8c7a009221ec43d004904c609880248887110c012464b8ca6009221dc43b0049191e32380248c6718cc01246418ca2009231cc641004904ce099802489eb192c01243f787ee00921b3c367181a21ca222c50711dd0136318864700990e7e4ca87368633004400786d885070c9c2394265840a1fec0e686a2840b0adc40e820509d62a4c13284f5101909961c7838d063108161418025073e1dd40e6881909ee1114412845f0c7a218c31c88af0f8618f410282648c7318f422f8bbc8c5f1f0c39b807f0b7d111602282b7103a275c1c7838d09ca11122dfc5d710190a0e1cf8775056e2074022846b0506183402685bf103209242f2c9d7179a2b6c32482b3134516fe1c7838d09d6275c222c3330bae0c244064283888a203415b881d07260e3427282831032166427ac52f0bae2082141cadb021a2094222880d09ea1f0c141873689eb175c1b38821052e1eaa222c2b7103a109e1c7838d07bb139418c439f856e20741c7838d0e6e13c419b42b78e6e0e7c13884270bc20f7415b84451041109e39b84270eea13d42f485d50ba6203441081a10b861fec1fcc3f9004913d62138775039a1cdc27a87fb034216fa213c42704e6073427d84450bd2175440685c307e70fcc01244458baa20342f083dd0b8600921cfc7c300fe16fa19bc047066d0736222839f004a073440e85bf0b870e441c6841908e916fe2ea880c873f1cdc22281cd103a1754406807f0f8616fc3ba8c1d073e1fea2dfc07f0f86073440e81a114ce1fec297881904e225321eec81d0c7219441ee8824888b073440e84278ba620821eec2b90f850e7e1c7838d09a20c66184833283a7074c3e142b78c8a18bc02642918e6e1f0c03f880c839b125402284cf03990a0e0928ada84cb20340e9c07f0e6d07361c78393096904ee02588008223174c427408b8baa27e2026c04d011627e415c85e4811701343e785d511c1013604588e1009a207a084caa91815022e012808b021204443b380b9124d044608487770bae2ff2084c29d009a0424022808b10a20a343dc807f1062038c3cf800d1046019406386cf02220e6404886e50ff20c643c1813b02b2139c04d80a3006220d40e985230a9a0a1443b88fd10920acc2134111809a0424045807f106221443cf8025024a) (ReplayFast.packedGroup 6 0x23ce46f85b690db18fc5e343678bae1e7c0e688f506ce309c3c3479d82ce21b40bc47898bae1e520e6c1cd0f2a1dd415087888eeb175c3cf4283864607c625a84b903e205b20bdc17b09920a0a3acc3ed07c118de31e88108b1b1e5416c82dd01ea1e7c206858d0e9610dc22584430de618dc395412988b217d45758c7f011a20ac0944637945614443c587090182265453f831d00b516363ca858d122e1caa2c6c2d905ba03d43cf840d01860dec50d89468aa30c9c3ac42dd8eea15443cd858d0f3e0b743ce86370f2a073420c863b12ea1e8245ccbe509c613bc40d84b10d3219842e681648eeb16343cf872b0f3a1dd445c807f039a23cc3b4889104ea0a5c60787b691e722e40e6879d04e21cac45c87750f361e740d08a9f0f1d1dd62c6879f05ba1cac3ce85d511a61e52277c52f09de2f9434c8877150617bc3ba48b98f2a18de2ea879c8b1b174c3ce42dd8f3a0b742e9879e85bb1e7416e86410b1a0a5c3db885912a516363ce827105bb1e740e682dc8307060c2cd45518f3a18dc32787a105721e221afc72b05561d120ddc6490b1905c613788c881271e042a883e5012605d40b8835f04de13cc16181ba86cb0ba4175846b10710bc614b82e905861eda0b8c26b02e221340ba826f03770ab417488730ec505c63a180c102e205d413788b90f6e0b0c0c28ac905e20ba4040847f0ec6025420d8365037627ec477c60703c10d961618364917305c40ba877104f20a4c3ce8bad11711d6623483e885e30bc404040938f020f9404986670eb20acc16582c30f6e23bc4238a51109d23be16187b7009a226445cc2950ec51d6616187b7052e2132344c5110f2d0bc609a84f505e115463c0809d07cb1f3c2d2874281271d0c04985a50f9d00be0178c30836b09bc4c6809d12d1024e3c088f1012623bc3ce409384de1d642c7823b04de05e403d8c4904da0b2c3b888b902c206d404d8093013e162426183e707ca078434486070aa211ac1c1848a91e31e040bc8743108e13dc478823f0b4a1f3c1378c4691e31e743c087430b4a1f3c477c28111d70a4c3db48e988c610bc24748e7829624fa470cb510c4518b61688285050e2824316422f845e2d6246ec64b108d219e150884910ce236e2eb882c85230fac14848d787fa1e5a467c97d0c51219e03f874090c70fdc1dc84928fab0a5c3a246a98d5219c22a9c8130f350ad63968727156e0ad207cc0f90e9d08b612482e8811b11dc0468474832306442a9822c8ebf156c041826f0e0a1d4432486590146026c2db8bf10ebe148c28184950ad6159c3aa84a9060e28da345c5f70bb6185c22c86150ab629e43828751148a05e4556855f138e285c4ce84c717261d521bdc26f09ea219c431436384de09241b1864b05d50d8e3258866810b033c04280d0850309bc0bc895283a317f414b82ad141a1eec076876682871904140412d861a1e5a076c36303a2204c09680ed0286257406e87d500be1a2a0a1c00d00ce1bfc0158981003e07840d7837b014e0202096c1d1102600344678a3f02662c9443980ef0e8e03740d786ff12ba050c2a7884b10a204b4469883283a307441c189e512b907460e8881311ad074616188dd0512074446d48dd81ba23744ae48db90262c9446d48dd801a20fc37f48db801a03f401586fe91af003457381e090cb1064060886491a71064060852f10cb252c44e415b82b628ba1efc04107bd1fee02687fb10ca1f4a3fdc7fb11321e123fdc5d30b1e1fec3a3486590ca11244f4486599062192468c5d713d21f4a432c86511a21e12432c86514761e8446982930f75234e43285d30c16213c291854909ce257418a80ad1609234646888990fa523464dc835490cb10dc43248cb809a19420bbc177010123264c68997010122de26f852f17c5220e27b8882875712c41d585a08077089401d81929147115c1ce8488911304c4040406f87e201ba441c50702f212f243cc42f087e2872037c46500de21e2259c24b096521fe46f8be890f318ac0404867931a04d432c486189be2182431c09d05d5218629981550432064c25885a1178a006419883aa90a708fc48441ff83c2076c04a81fe907b0fc42444839826a020234fc52f0c0a171440d45158a921a7a1b6c0dd18060db414e879486db272c15982d1059e317c040805f1066178416c82a113320db450e854f0896182c080804d0ca204c21b6c5db01c61f7c1fe8437094a31b4086813108ae185c30c847706da145436dc42b0cc61b6a41bc1b9010120d6291854b11fe1e52414c13305dd207632785d310620ab43ad82ab1039209646f82ea9047156c4c683bf0b6d20863278a9e903b215c3ca4819858e204240bc54d0a8a2872132c50304c920462328628833f014c0cf437f8ba62662140cb3305d604d445a41cb835e1f9414080810146026c0e5803106fe0782406c09b01011e9e3d38c6311e1190e006864302091bde37b856c8db31b64305431581ba0c5236cc42f087e0ada222c3b908890c7e1dc84c907e20c9c22286d909260d0c4c7831e888b192c22245e5864e17945e947fb909e0d543fcc84b00fe2b143fc87a10a9603040ac85c68ff3139c0608153112a171c2e6852314c11f5e22b83908f930c4436bc6b7084d021604286d680b7016c4d0402780b6009a3e1c05b10fd114602d84508f7f016c54a47b180b6)) (q (ReplayFast.packedGroup 6 0x94c3fb87250e8e0dec0c08ab90126135424a8165030a098c0a885d7106629fc229831d0b8217442fd85f90d2a109c59e81f0830b03041aa409584de0b0c47b826d02ea06144bb86e30102091c17480df107602541b0816311dd1636296853f0ce5158e2eb873a87ff0ffc23d416d800e05b2278c45917210ffe1ff84788387071c0e189dc88ab103c1e943ad87a60f141e18796866307cc1d6431b83de05b2126c8bb0781064e26f858c82a7175c3e38153105a01b42d9864911ee279416188df0a2a0bbc078860a82a71f1c0a9806d049a310444c806d0ef2064c41984e3043214cc580419380da0f5c27182190a66064c430424d8f8e3104322882f0c6a20cc27a84df0a6609343bc8219032705544a786990b3616840c984b10aca0e8400c8562849b0a4c4bb87ae82a701b42eb87c70636054c3bc882f09e2093432484f508aa20b2185c2190a661682126c779105e13c414987af066220b412688350c1623dc16188df135d093614987af0616148c621860b086e28740dcc1b9106e21cc1268b48861720bc3bc815509e21c643ef858d0d320c2c39d886917ca05341068acc86630554195858f043214cc620850f0661054e0a985d704e21f1a0a9c5d700da0c6c3e385d30ef2054c195882f09e219e4416850f043214cc57183318316059c25e89590b1a156c198859c8cf3192452f85b385261eba18dc7c70b6620bc1bd889904de26cc3248833105a13ac149831b05021eba2d9cab90f8d16360ae84b088b7226c3054453846a1112228ca7f0f2d11160608c88872b0544344436984c202bc65a84ab083a1dea1afc58f1122140c2d943478c9210ec222886285bb18f41a3422789aa2212093c083044e049c1d488bf118d093e221860a84370c4400d801901a907f627a860a83ef044c22d41cd8bda181429d867081d703ac074c0e9019d03ee07d84c0811f166c047859880db1e2c38481cd06be01b413787690e5603040fb81fd0f3e080c10d8157049e109c293879b0c96286c37a424f88462b5a0abc603132a32640ab421b85ba0d7c0e6806d0e5603040fe879f04de1da40fb8beb0832192c3cd84ed160907f60e6806d06be09bc3b482dd03ee1cac06086490f3613b458281cd00da09bc3b482dd03ee19243cd84ed06be1cac06084f514fe1e2c3848b390f62066411a41f785ba0d7c03681cd0796163439580c104de1da40ac84e713fe265429186030c161e7a0fac5230b8d05362788aec814b094c44a409d8c962092036c06d013a07344c68135025e1cac48b874a813b073403682cb0f420b0c3c385f705ba176c4c6808305660d7c1e5878b0e12027405282f30cb2082c46f87690f3613b430b8615155a29e422c871d1776148c3cf858d0c1502960e6806d05960b0c3c3898d01060acc0528649184d02963d085f705ba176c1af81cd05b21e2c384879b0c2e18545568a7908b226f42e1821b0d1a259418e409d839a01b41618787013a13d4613409d839a01b416587a105861e1c2fb82dd0bb62634159835f07960bcc052861708ae1634247409783ee0baa036c06d0e96073414a87871076254a036c1cd06be0f2c3c5870900da1e1c47b847f01ae0da40fe82e9041602740fa8769072a237c127879f0b1a1e6c04b8909020a02b410184510c721e842f5853504da059c5b6818b15de14440a684270f2e066433c439580da1e1c0e6847f06d207f4174809d0ed2082c02686a10f3507f623f887303fa254a1b4c2eb05da07d4439406d839a0a5c13c835f0796163439580c1019e0434036822886bf1e541af81cd05861bca0dac17909fa06d21afc7950eea0d7c0e682ad0e9625dc229435f872a0d7c3d083690f3607343ca87690d8e286c15682970e961e1c4f2873f11721e3c3c4855187da154245cc52b0a7617ac16e81cd008a0b643c587091172180c415872b008e21a41fa818f03ce28dc37c89669173073416e864b1052082c434872a8e7f0da41ca8a1b0ed20ab43a586c711721cfc3c748b9892a0734295853b0f2a1e6c363835f0f4217ac022878b0e120cac30187890e560fd441581e50ad61a0a3c4c64b026610f4431473f85ba1e2c384872b008e21a40c7816902d6240406980bd015e21ac01346c789ce0b721cac39508a6073416e84e7099e23fa1cac5fd06d2309c15687870e960e540e6897714ce1da21cac35f0f4217ac0e686050bfa011461387870f161c24140876914361b1c34c82210956184c2e6849707fe098c1ca86708d8f1da43c5870914361a642558b4b0b9a125c2b682630df60e561ca872a86d30d7c3d081cd05ba01143ca87890f3e137c297829713be1e1c20686c705021da450d881b10ee08842e6830304c602b41f0836907d51b1e2f581cd05b21c2460f85611522042c363859b0b3207a4047c08f0eed199e2f58045052e1b1a1b3c1790ccd0d7e3ca835f06ce1bce3c382970ee90d9e0e689770bae1d2c156879e86bf0d7c0e68795121e1e1c2eb879f06ce1bcc4f288f486cf0d9c0e68a1b0f360b743b484ed174214bc43b869f0e7e0dc431c836991721caa1afc795039a244c3c385d70f3e0d7c4bb88f486bf1e542eb879f06ce1e6c47d836906be22e63b48709143614bc45c49138f2a243e2eb8c269213073416e84ed09aa23fe140876891f7073431c82cb10210d9e1b387948c5718fc3158839091d) (ReplayFast.packedGroup 6 0x254396826f032e047c3a085d70e7601143818731022a13540968aad14f2158452884f105662414399818d03730b240cdc2950e4d063626a81ab0d2e0714346412d8e76061408ac19709be05e40a5826f02ba01b411d819d033613f401c873506122522024c9cf00421cbc2eb811f0e82178416d873b0e52045416188f700921d1c31a889f00ea156c395840916aa04a4036854f0b8e04b44c1412984322e1a024c0210e5e065c2eb811f0e82178416d811511ee035c39d87290e62100c33d86750d1e0124036893d0616086451285330752166c25886990aca0c3c0b7818c8093045401085d7023e1d042f082db0e761ca4024810f818a2ce2024c1970bc20b6c39487310e060e5c0e0872f11ee035c201867b04f22a0c2fe810f173219d402485bd12da2562087c45d15a6043c35441158e5a175c39d811f0e8201140cb85e105b62a0c010872f0bfa1c0c1298293052a098c5ea806d0e4e02d41e7862307a60c34094874700ea115c23b8635113e0434096851b022a08a2096c0210e5e0b2c30581150b0221cc40982ee82530f4c2fb81290cfd047e2eb8021023e273c39484e70e761c0c398812d0a46150c2a484b109561a645828b55061e0c3424b80b511ad04b60cb872f06761c0c39d86e70e6a15ec3a380450e52139c32487310c16171c20681b9018602d406283cf0932125c094812d07a50cee324873b06761d1c43689dd0a46182c2e3811513050cee24a864913ba148c30581b9881a1ca427386490e76251c06183cf0e4e0c5c08a81b90e59047e010872f0c92175c39d819704de092444c8727083619644d982eb131a047c04d87351382052c4bf42378c1a154208fc64909661f8a010c28d0e5a00843a0829d00da29c43a382d113de0a7c39383b50e66153c2b484df14e21d1c16c85e10e5209dc4e78223125a2be2010ca710e8e0a34396863114e21d1c16886270ab6008416c80450bc2047c26784950e6a12dc0b38af904ee08dc4ec85030f32052c0cf4197832e18cc27a8747049f29c4397424588c212320cbc1970e5e29c42c28746832f065c3888746832f174c3a182450e82137c2eb837b0e52273c127873506761c9c5f982950552098c396806d0b9a0b0c4f184ab032e28e219dc60d0bfa04cc22182290c1623541618b0b0a4616846048bb3073a059c19d8492849f175c39d82450e8224bc52185230186093c393432d836a1eca147c34d040e0202122c647048a182c2e98743032a1d1c538872f18d601b4291828f06f62b8c394428f8c8e091430585d30e86175c39d81950e8e29c43978c6b00da05742918529063e1cd2122c245032e150c0ca874714e21cbc32388df0b6e15dc41c826785de099c179424587721cd421d873b08861c9c2068bf3123506563238465032a18a20cbc42f0b89065616582d115e21cb209cc5d30e85047e08f82d1032e1cb208fc1390e8a1d7c310874b0e5e0a74036854b0c52115c4b18245032a175c393811f0e75065e09c87450c421d2c397829d00da152c4be8245032a0a3c39341958bae017c0f0873b029630ea09cc4d90ebe188419685230a7a01b409c872d05361c9c2d78b3482731d7c022862109b60cac24a85e10aba18a42ad857d0aea12dc0b3826d0102119c4e98b55076e162c03184f904de06540cb80a70d8a04e2196c4db092a24c4254873b06060a5c396855d0c52156c22b822b065a11d41f1840d08420f8415582b48ebf1d7c408476988ca18aa3afc75f09b21d123afc74b0e5e16162c288108e9701d4436874b08ce2d523a5c5490bae310c3938bf30e762484388c46500e91886010872d0e221d143108b348e230084396845f0e222bc22e2c43f16a91366168872d05962cd216bc30d12f20b5a25dc5a103d61662115c5dd0455126e26c8561074a0e84278849b0c2617142f984b50ce62dd224dc4d90ac20e941d483a108ba1a0c24d8a3711ca12ea39fc89d1026148c59281448e57147c142471d88621a82384c81d10591bce121854b03fe0baa371c2431206019c0068771194200ac5b9883f01f91b1e217843f14311abe008800f06011a86350843f159d1a860488443143d14de29b859a8d1b1a5c2cc41ab893606aa30cc6710d5e0afa083c5310a4a13b42ed83a5008e0ce425388690b26325c1128b9f0c32041c3d6468b87d627c2344cc7f011a16f233cc49d02d227aa2fdca7300d902fe42b806c816302fc058877a8bbf090c03645b38bd618142cc8613081a228a2cec9d30fb507960468c7f03c904de09b8763052e10ce2e98764868b1254184830d0b8104de09b8bf6837713f40cf413784de0a4c036823b13660dec3b3843305d204dc0dd8344826f09bc0bc89050e0204dc0b18a048867137c159898d01061a2a1a2c88102ce067461581610e010b2616c818100da023c11d8344837717840dd84330656132c129837b030a177c2fb8ab1012a0b640c0829300da16743b0823b04de16cc164898d175a014c48380128b6708ec13782e9120a21cc009817510f916762ef8495024229e42b08aad175213c404783230d7e1ec20ddc1850bbe02541bd826f13661924124865911320bac15982c9131a028c0dd84cb06c21d342fb86170ebe18521b0c295114d061604a826f13661eec0c287fb06c1061604a826f13661eec0c28361852a1d9a0c2c26f1366212c02280950f76))) (q (q (ReplayFast.packedGroup 6 0x1c1425b84b502d219bc3608397064507d624a81430ec6133c2ee87510e0a07d431a84f50ece158427882e50e9a04dc2fb874904b6126c33c8bb510d61ec446242e582861d8c0fa84f50c6a1d9c3a8870505ca061c39342e5812a1d220fac1f50e9204dc04a874c83eb1c9c0c087e9018207d45334187899e17742b08881093613c40b58bdf118a08940c385250a621d5c40086cc8287050c21942df8c461d3a0a1c5fd07b2050c3a4808b0ec22ff416f863b05962e844e48af905ca12fc55d42df81161d843b389c90bd614bc2fe8bfd07b2062442c8641113a0b7a1ecc72704e20f643a743c784c621dc5b38604828717840a18275078d050e2f083c701161d8409b874d08e2050c2e982ab0ec9050e11d814288e316a404584330ec204dc3a685d50eb610644ba87670c760b1c3e543c78e9e1694393407983ce01e2025c2ad0a7614ac2ff86030e0a1d4414b804510561cfc12b80af17ca098c24f84a3094e17441e381cd0ce6033c06886770d7a1a24091847100962d0419983250ad60cc430a473f808a20ac39f8b7f08b213c40f9808d0df11cfe2138199008a20ac339868900b626543f8473384de0a0417489dd021a1cc613080ce8e37139c1b48b048e232dfc22c8c7f0df11bce5c080788c9f04e442845b585861b521c0c24904de0c120ffc461091d05fe09c88510ff61d9c14a87bb053e1f4c2c7808b109e175c41987f9012a1e1209ac8df1051045603281dc817f1574413409d8966300c102408b813a1bcc2f0858f04e2022c016409d813a163c08a802d0c9e05fc14b8a6314be279a04ec17f013a02fc2c78115005a17542da8708813b05fc2c78115005a193c14b809d14c622d409a8b44817f163c08a802d104205fc2c78115005a193c1568755055602fa0bfc58f022a00b4388858f022a00b4327871b0ba61e0c410880904920e04175817f126230ec291814b02ba07fa38dc0d90b1e0454016871b10421cae2e988088e37163c08a802d03421c462ea881c822b0454379c5e10b1e1bcc01685a50ba60dda381c07f00911bd63a2807f10611bce138887e8dcb01f43bf40b3878a02cc1ea462380fe1c9a1a2c30f06890eb654184b1123e12b4298862309320eb208ac5e1011501b608a806c8dc71cfc03646d596be01b2364c6f300d91676371806c8383167403641538382054a117c22f00d91b163d3806c81db03b403646978382309a346ca6900d91a1640b806c8397072c0364143828601b2321c64300d919ee429806c83ff07fc036467590e201b2334c9bb00d905ce0b9806c8c432d8c036461f964a01b22ecc5d900d9186e38d806c8c231df403646078dca01b22e2c93b00d916be52c806c8b17296c0364585920e01b22c1cab300d91606334806c8af72c4c0364577978201b202bc05700d915a651d806c8abb1f740364559838222c22abc1c1115515560e0895a801b00340364023804601b2095c12b00d91546629806c8a9f27bc036454d989201b22a5cc2900d9151e53a806c8a8b2514036453983822bca27cc7e500d9136e409806c89b331ac0364145828a01b226ac1c10c3512ce4f1806c88bb23040364403919a01b202fc05f00d9017602e806c836306c403641d583aa01b20e7c1cf00d908ce119806c846308c403641b7836e01b21f1c54700d90f4e0e08556876b07042aa406580ca01b20d9c1b300d908ee11d806c83bb0774036406780ce01b2031c06300d90ea62a7806c83b7076c03641e183c201b219dc85f00d90c562a2806c85b7153403642418a9601b20b1c16300d905860b0806c847b08f4036423f847e01b210bc24100d906e621b83148113010410b407d80fa1d8404481b8859318e440c42998296313c46440898112219c04a87cc811302243da4243861e1e5a0ecc207098906be01c8954811301f414a876080fb087c03e8849011202543da408984a61d0403e88490112098c06088da81130b643a0807d10920a4c448806d11320b240a5826113da181c581407d80fa20b4155806d0486275203ec1af108e02242fe82c9052e1ed403e846b02660762044c2c90e820b6c044882d00fe1f3414c807d10ea0a4c3da4299835e211c3068ac303b22122044c21f011225dc3da40898bae212414c82d905b60b2444882cb05d1005e06086f50832255400b808885b7219c3e6812f117a0b26137821e84870b6413c851d001a23b4009421f90ce1f320ecc2ab03a31b5403641af835e15620e2c5d3109106be0d785d303730ab442441af8ec206bc55c8848835f17844bb84f2835706bc03640e583b201b206cc0490e8902a61e184590bea176c3098565080620ac3448a7f08aa023423b83dd0d0a006c07280a910d61fb406c419b8bb61584309418d8be61b2209cc5fd03a2187a096c845002501e603c8b2e823f0c9c2c141158a9e1924121861118d5012609c8021832e1c0c398804500421cbc2eb873b023e1d0402480950e5a045409684df031a1d1c5568a7903360acc4c68b7f010619ec2de419b84de1c0c48286a30e6a1ccc18489c1002a238448f418d80421cbc02480950e5a18d444c819a825b00843978049030a047c3a0819709aa00843978049012a1cb413780450e061cc42fb8aad14f215845288a9109e20acc4828733025a06ac34b868d0b3e14e410f8a36825b0254396870303710456010872f0092) (ReplayFast.packedGroup 6 0x22c13382510996191c3c084d309d2201c1a3831e84cf0944267826704a210cc32384e709ca0c7c3b944338996133c1a384e709ca1dca133c25104ce178c21985490022003c17f84e50e2a1bb2219c2670bc6092412884cb0c8e09942dd83b309ca203a133c4cf04a3094446f86470a86182c1338839090a2d3216ec30d061e19fa132c24904c9094616e82510c8e10cc26c831902b20e7a219c2510c8e17f415486a10c150e7e5458196863310ec43c42dd85ba094418c42dd954209440cb86470492099440785fd0c161034350843b10f202ec48d4251832e09442a4800f00220c0412085230fce2a840aa819597ba0652128c2410a46057446c406f88ca01ba0cac895026d01be037839f0c8e18ac2df862880df18241cf819500de1da211cc2950ed501be0ca8647073e08e441c88e900de0b742fe843f0d422a84124829504a2229a0cac195073d01be1cf806f032b0efc457863680df01bc0ca839f0bae0b743238239107223a43b4843f10f20684407406f873e191c03742398472266a1d1c76d00fe1de21cfc4650c8e0e7c1df88ce873f18dc32382dd12fa01ec1d1839f091e222416889f687b30a543d143a3874601fc0cb43a385a2175c509439f885e10fc514436590ce0d920efc1df0fa10dc6071871c826b192c09a4365909203d44164215842a14e43e643558cd2058c07243318f9e03e607c876c865b058c2bb42f185721f3a16fc7810593022c3724291852201b20d4cc7f0ded0676198810b011d05fe17882ab09b5054e0638580828f2f141cf414382462f144aa4139885e091209bc29d0552054c00d406d8c9e01b43c2813911a209bc09b832c827301b4088880b00da1e143fb872511a202543a387bb02fe094c372845306a904de03681850f0904462e9809281db10f400d406d80da1d1c03f850b106501b6036801b0fa604e442885d710661d1c08880ed15121eea088c06d022204e4428801b109e1fec02c884a8223174c327406d80da0444156885080db01b41568851053e0a5415487d30f760b0c3a384b30a9e1bfc00a80b909da1fdc392815917ca098c2e68255033212ac256866f0a461ec429886bb07fa257418c81371716046c10d4137818629fa03ac133003501b6425817f0e8d01660aa84e70a6608644ee859b009714cc0aa894f16962d3c34c805902dd006e03a875b116601b43f4874902861d8c025876109be01d43a88705174214bc507869f0d32206c1b885cd04c6006c3938be50cca1984347814d10d201e6108816e80db012c3b081a9026e1d34161804b0ec206a409b874d02860a041378095188209b411d81750c5a0d92025c1430ec606a416c806d0ece051c3a6819d0592177c2c582df05ca1c9c03c87490746012c39943a3828e1d3416482df0a9e0054380407982861d8c0d481470e9a0b242c582df05ca0674393806d0ece17ac2ed858f05b21c1427383a3017a056c5918a35021201e21d1c19d0e4e06a40a3874d0592162c16f82e502861d8c036876705b21c1402585ef0e350b9632588390da90b7e0a3874d058606a2164c2ab0339051e14b819c80db06a431f82c913c2051c2338a1f00da1d3432f81a880db0a4c03642c9859606a20a3c147035101b613c81a900da2fd212cc5031579094631c89a883531d3c150819d80ea22cc3ad41578bb62ab203ac15703521d940ce82590ece163c128874f00ea0a5c140874c82af06a43b281430ec6067412c87670bd6163c12885350ea21c143a484ed0e4e030410182c9084e055c58242c98a4e157c333425983521d940ce8727018221bc39381a90eca0a5c3a6807f05921d3a0cec19d05bd005e00b810d0289067612c87490ec2092403a84f702f21f8c1378755033a0d8c0a581430ec606a43b284191381096e0d5808084b3050c3b184e7030206a43b287e90e4e07d60608b050c06251a0d4c07502861d8c0d486230e9e0a043a481f50ec2192439380c10fd20e9a0fac1a902861d8c03a86230e9e0a043a484ed0e4e030413c85fd0ea21c143f48c9b112a2c140cc85330d4906a616f874d00ea06a43a481370ec21c9c06083808353094c0ac88950e4d053e2fc87f480eb01d416f4141847e099203ac0750eca0aac0a081430ec601d43b281d10e4e03044f641418e4e01d43b281410bd6050c3b1874909ba0b643a887050182080c0a787610ac2199c293853502ae109a0a7c0c102861d8c03a876513da186a0a0c1410e9a0b0c3b3847f11ee1b4c504814700a905065fb807580ea02540fa87610c92050c3b187e913ba148c305840d1356251a03ac1f50ec21d3403a87490e4e09bc3248253112a052c0ae86c90bf501d60fa876102821d9c3a6829310da01d426c806d080a287a0a0c1430ec61d340ac85f703ea125426785fd0bba1d44382825b176a0b940a0866f029e0f0c18b414f83ea1d8424a81430ec6133c3a884ad13ba0c3433885110a5a01b450f842f09b1050624a8bb50fda2abc34c825902d2053c1e1891f06e606a40a083238a820d4c37842e582861d8c26785dd092a17dc12d87510e0a29e4172856706461fb45578169029e0f0c521891f063a12e41e688e50ce61a22191c5f702861d8c26785dd092a096c172856b0ace29e45da87510e0a19bc43586650eba0f7434484590f2e0e8c23d812300910b9624a81430ec6133c5da85dd0ea2)) (q (ReplayFast.packedGroup 6 0x17c053405181ba19a433a875300a20194196808102620eec05344b580ce07820ecc06d03b21232252c43514510d361a68080891f04c4218848e889f0c5434640fd88aa1212071c0e3089d037e07180de803703f400d41018202006a07fc0ff003504c6098801a8887110c00d44318862006a02fc05f00350196032801a818f031c00d412f825e006a224c4490035019e033801a888f111c00d444b8896006a06ec0dd003503c6078801a81e703cc00d40ef81de006a251c60d0ca111ae306846a893f1834329449d8c1a195a234c60d08d1126e306858880db1894036448d8c5201b2242c62700d9119e31c806c88c7142403642d385a601b2166c2cd00d90b5616a806c88bf143403642c7858e01b2165c2cb00d911562be806c887b15d4036443788be01b21f6c61d00d90f1e31f806c878718c403643ab8c6a01b21bfc63b00d90dde0ac83c686df20ac344436d8b961702042ca6f01090dae0908682803b125400e43558bb6184a19dc4ed10290b5e21182d6863f13ac4a4430b85ee1f22170c4e3061504a6271812885a30f0c22a41938a66064a160c5df0aa509662f586148497092c12c42a1801a257a14fc05d0af50a760458a6c83f301f40fc428d80fa330213cc08b17dd04663848276813b046404e4277813a1f1a126c80701162012109c889003507062ea884c8373118c03641538e86022c3a040a1814201b2006c00d024b175c0dc41038c6601b2006c29f00360b644e282a1053a1bd41bb8125001a09343c680650206181c36786c502a604ac19d821282a70034126878d00ca181c42481c101ca054c0d5880c83831e340a58ca102c60f845e883ed16f22022092c29f00360b644e282a1053a003437a824d0f1a019436783cb06ee10f41cd8125036e12cc159835503822f0c5e8424d818e1e32109c58309662a120f9ca7f04c6247c44784268373027415081b8839712744db41b98e061bd2031c0630712239c0f041278cd201740b181e081b7119c036409d853a027205fc9dd0095027604e873a81430b44259409d85b202741bf882e813b02fc03682a1106202740378631048204944e5860b081a11dc22b8970813b20c405f806d1396027431980a1117e0a7c00d865506de1544098805f094a2872050c0bf00da18cc408409d90620b6410f89cb024a02fc036809d053e2b7c170801b0ef2082c00687e100ca058c07285c501b613e204ec0bf00da137c09382b30a9e027413b821303de07cc14f8bb30b36006c3bc8523049a1f8204ec0bf00da0acc2a7812504f2042c5548477015a02e4461845d081a006c143809d0372020418f806706ae02840e5427784f202fc38c82c0822b0b4403640bf85420a7413b8831022a1de41b580bf0cd2171205fc28d0f5e20c416c836d001a04543bc82b707c602fa1b6c28d0f5e0db415c436f8752310a1b5c16102c6209a13bc29f003502fe14f8669017e006a111c1b70a41047e1b5836f0961045630682b90bc222b40c0828d0f5e20c416c827702b20a7c00d83ab11960a74006811f0416088c10f8569048210dc22584f9022a1f8208fc60d023e062c4928a568757183408f8be502b21c64037886704462de44ac8bb3164601040b383ab0a62246417080cd04c6173412a84658cc212b2207c63d00d9102e02285f104a62ac21dec3ed09920e44193845708f2034c1ce899e868700cc01a818e863f190c3d7424d8cd215720ffc2d90bd60ab40ff40a9881e02a20ffc6e30035075e12685b082f7300c00d4105820a006a08fc4e7023e1d0c0c0811f09ce138c0fc84d302f6102c3e7846503ae192c18f413585860ab409a801a83af139c08f840b0f9e12141618181023e139c27181f90996119420587cf02f620bc26981d7109a0ef4242848d17de0d0c60181fe891b0d0c324860b135a07fa1a1c64904820d0c3104485823e139c0bd8a8c87f30e4c3db43bd8302047c27384e303f21194269857e83af0a5c15581d70bb21eda0ebc29705560ab443287b70bbe006c291861f0b3a279450c411f82f6022c1de84e30e121214273846503021b7c0eb84cb0ba6212414b82ab055a21943db801b0a46188402f85af023d075e265864107f2075a242c4e30e810ef620584e30f9900961f8846100490d0e1de8a9a82f7134c24285d508e2139c265832707da161c2b88081077a0d0c027817b0ee11226156801b13ca13ca242c5d509ce138c423447189ce1196653808b09d2201a21fc4db028910ee3558297057d10d621b801a86e30dc400d443380de2022217c4350035102e03684e705710ece37a87d0873f06c4290434788ca01b2133c08b0b1e192c178895684a3279400d41ff8552006a037c06f04cd04ce230883c80df191c128842f00de04cc30581ff077e16b44c682ee84db046422287c080df065c128842f08c2102c037806d01160bc432382670ad2037413683eb07e2284c2ac860b0f82148c222426d84a210bc2308647091a12241f4888907720ca42b8817d0c1616ac25e42678c8e0944217801b055215a2132c26d02fa0202128c2510c8e099c2a185d704ca099c2a1864704a2175c3058443068e06dc5fd434780de01b4509811913ed099e128826684cb099414e87c684cf0adc2a486470db109960ae839e84a3191c04582510996099c5f78347049209942dd88070766286426885e2868f) (ReplayFast.packedGroup 6 0x110c10a8129068e014c3e0848d07e20a3a05fc3c507a602fc29e85fd02aa0f9205fc2150f9a139c0aa85370a7a02fa202c1970e890f4e00683c509ce1cbc1e981030886182c2eb8523162a09da1e9c7d107a61cbc1e284e702b21ae413b80ed052e1e8c202813104cd10161f5840f09260efc169808087cb103c4ee89c5086e12f21e9c72f078a1f3429784e702b21a7c30081f5095609dc1bbc5cd07d60dda1e2c00d078300b43e743b38612139464487c3095103ee2e583c5176a03ea169c2d301f909ae1e384e904d50ec613782c306fa311441c42ed88ce0bb2123c081025e091c1744397858e0a121c2c27100ed0e0e097862084cf099c040437d8476222a0dac2b314a206d20eac3a90969040606e84d3020222d40ea828886f30b2c008801b04de19640c2845f06e325bc175435d858e12121adc58b08fe0b0c41c81cf05dd0d6620484db09a6038417741b18bbe076c0f081b100be020217ac4430c150bb61a3801a846317ec1be8230858b01d440142a7810204bc17742a5888e019c0824085957e021203bc5fb025e136c03b42a3825e0202118c2eb05da08c441c426785a6099a0ebc57f001a141c1ad870d0f7a1f0415187d100de150c02681d709ee1db41cb84a485470a5c15585d90f45079641581e48523046c23b426b81c209a2094c0471429017602e838306f22c6c0f040a780be085c165874509660a2c47b80dd0f1a0244027880917da031c1cc8104809f013c1d880a68097012c0944269886e0f1c242426783560a12124c9170e89028e02f8065116a028a103c0ed00ea041414580650f1908160a585e108d6077e2ca8808834b0a043dc40f581da0fac03a802980520412071c5cd18b1028e2a7878c80f701bc3a28783055203b44188bed10120f2c03d83b9004a01bc1d983cb0146192c47940a380de147c21e809d0fa20a4c23f87b880f70aa41b8402580de01ec01280970256028c3e8809d054603b2051c06f012e1d1404b806f01c603b4418802502560e0c048851b01ea028c3c18155034a139c291817797ba2252071c025012e038a07ac06f081a148c0d28025012e081c07680e3855204aa04bc07b0a4610344ef402580f6148c206806f085a009432580e304ed009621681a500f6148c206806f004a277c1034025885a01ec291840d00de00944ef8830804b01ec216809d034a01bc01280f50e89009621880bb077227b4012407b80de01ec216843102ee103c03d8405085a0694037801b03bd01ee03d85a70a36168c04b83b9081e06941c1806f0122261c1fb8a1d040a03d204dc2d50909025e20781a5012e133c27284e7086e026c3b94097881e014c04b826700de103429181a5040e0e0c28d8249101d099e037840d0a46069404b820704d20c24155826684d3148c2068b5d09620574133c68504930ab42184207901220c4272830916b9025e2168383012e0c543578290812f01bc1c1809707a50696037808b109a081c14e81a5054a1f3a103c08b040e06941784207880a099c045801b07c90696037808b109a0694203829711ee1eda0d2c08b00de2134155829c81c7093c03f80e282ef0a9c37a40e393be1f42070c2cd0101028e28183b90c96221a04dc4f700da11f43174097881e146c029407b881e014a00dc2cb091900461658484801f003c193800f099211cc324826b04d2025a007c5d7003601ec04d800f0a46090409b84e502ba29f2007c01b001e01ec324809905522fcc26c840d00de1924490877900220e7423d811b0e75026e045858f11e101ee00d800f08e2192403d80990136028c324806f030224dc4e785c68147026414a87af058626c4305409b80f619240ac809b026e13645f9843481372f5c1ae4099886a182a03dc5230482057403d80990a5204da04cc08b071d01ee12085231149006e32487ff003601ec3b9847102b20b1203dc649001e1ffc137824909ee01bc2c783590cb20bac04c841b013601ec10383c117e1026e16c80810e6a026c0d28994813304bc0bb401b8ffe030439a400f8c92003c2f1854300361ffc3b98bd702b20bd200dc00f0bc6022c00d882f0f0206843a1401b8c92003c2a1806f06b6141c2f183850ef2056427680ad026e136411185df01c616dc1e080990146038400d44ed84c604dc12982230f5d0e16324800f0a862f5c4e082611235004627b890a801f1924007880f0ffe15245eb801102ba0bd64ca8734802319242a484eb018613642ef838503c2052c2e3400f8c92003c50e851509d6022c417806f122e0082007c06f09da1abc008800f0d620bd41cb87e7154113b603786490a92248c275c44b0c1513a62648abc89bb1f3403787d089a7017c08044d180be041225fc0c70ea512f608a8484851706cc33a80dd051512962eb8276805b00b42ea827687e7112c25243af81820ebc4a343bb83661d4a016c02d0e5d014e1a3806c805b00b4029852f12f5014e029876d005a03040ac832d93fa206a139c347022a1232029c273005a014c19682b30ba61f4415585eb148a05e44e281fb02e60eea196c05304e61ba4016405380a61f04016832d16c225ea1ddc54d0ea50cb613983f3068e21542f48bb907d1014e28280530ba609cc4e28555022a31142a780810a961d4a029c97b00a61b8401640538ba61f441398297055a1e8c2aa8c450cd2020409880530776)))) (q (q (q (ReplayFast.packedGroup 6 0x148c305840d0596006c22b847709b6268a008c02d075600c400880870596006c139838d012e10d42258aa0812f0eac305819500fd021e1d583788023014c01683ab0bc200c424a84cf030a1dbc38387790e5203040a7814b02be054453f80870dca110439e893109520b2c008801b0ee60c0c101855b08ae255423c822b00720d02043c3ab0482177c04b809b036213ac04c808703b5044621a8a1c80ab00c40168125022206e4018802d00aa0e14165801b04e60e3452a860b00ae0656151835880ab056401685d3071e06542c7801100aa11fc1fc4111805a00c408881250f06213411d827501c104961bf83ab109903f6426808b1091012e10582a680630aa409280fd006200b40dd84e705560a4c3dc82c704d2012c42441bb824a00b415587830d2e088c3dc412581fa00c4016800f05da0eac2eb81250096058e3a083e5105904960ae8031005a003c17686e50a6612ac2e68137112a012207ec2a9005a04940dd837f05261edc13880fc824b174c01683ab024a00b41d587fd0796058c018800f03020b2c0088273071a295430583b5070e0a4c3db86b5010213540978a970209067e49e884881c30bac179812f01c100c6016819f038200c2111c2c704de31141234203821a044c177820b044d00c601882ab05261ee4154884911be026a059c41b017602cc228420187ca04da0e0c02d033e0eac0ae8049029e04da0cfc19f03763104045884283770aac426419f855200b42e983ab032a163c14987b7002201541cb41958756211c04b82cb002210f452a860b0b4e0a9a0b1c163032a0aac3c14195954a058e016809306fe09d4092c8eb01fb0b1c361835c81370f1c16382d3054d025e1d58059859a03f2018c533149900b60928053012e1cbc018802d00b2057404d87cd05da14cc0ca409b894a0f0c397815d0e1a1b9c3e0814f086e092c04d8080829f27742918a8a824b0f0404bc125006300b42ab8097005b00c4092802c80fb0c241688b5d082e0eca018c02d00b2014c018807d158a09041e9872f122e1cbc1e087bd0e1a058c2eb860b0f4609dc20682a107e6094c44a814114fe0c7464c8394806300b42528053005a0164018872e8157137c18483a505a20c7c1998043064a285c35f87b1097500c648b870d0f7a0f04060831d14fe011426f8031092a05040b187a304a62254229815106da053c2e8879704fa02aa0b1c28b022a02840b140318e1a1ef41e084df00621e8c1298895046a114c0a587c109fa05e4263855b08be166c105819f010100c614581150062058e13384ff02c60ada0a0c30f02be2282031c30d16b900c61f18222805b003402c87d10e5e00c4016807d07821f4415689c500c6133c32d85d90f820504223842f056d018e448806300f90506050811504ce28a4189805f05b62dca031c2ad0282103430180a1022a099c51482db076e018a0bdc36913fd0506156828b0282148c050811504ce28a40b1c12706ad00b6029802d0b1e12441e084df0fa2016402282ad138a058c3e080a1097a1174100855b04ce13143ce823d0375058e02983c10a5e137c1d281c10b3100c6029805904ee00c40c083c104ee224400b40318782137c4d3402f80ca058c017803080b3080c02c817b0bae0e8a03fc3a9074d0166101817b078a0f6c02c807f094a2b141f2c0c102a90f6e0bd820307b601fc3e68ac50482056454584a487b705ec10183db00ff01fc25243db8406175c029817b078a1c343de827707b3139c0ac899501822a0c20b81f282f701241014115822a05ea111c4630445030e06186868407080c157c00d0fa1080e0068202843717bc65a84b10956107424b86d70435080e01682ad0661045e210811b08f617b405d8937055e0b5c10181170f550f3606e8a18871b117c242434781960412176c5e109be07e216aca0b09a50abe21283cc853f01d4177427388c612120ecc439071901e60238a3100f2063a029c2ed00a506e61c2884c82070e143ec878080db17540494053801a01b402981b902060abc3e841b980a60d1c246811507b1014e03680530206025e15587d080a7014c076834707d60d3416a848c80a71cbc03683c100a609dc04b806f00fa14cc26f815d02ed025e3e882ab00db025c3e885d7012e1f44081805304ee1cbc036827306c101b608180c107820114037807d09be110c305852309fe0f8c22289ff037207643e0814b00da13f422f855b0cd202043ce819e812f0ab404b82970f460a2c076845d0102017c0988753018e0412100c28b02c61d4a0a0c2970f460a2c65a8ba502960c0c3a980c700ca0a7c2bb8080812f09dc100842500a6025c20783e500f9025e13b820100a6101c3e683db0f820ee40a08097062a0b6c51481b910790f6e21283090e5e02ec1ed440784ee080421283e58e5e0f3605d885c8403014c100840f079a01f2058c4df0a5e22dc05884a887a710dc308420180a60f3444887cd04ee0f0439782010f82140c1dc81410b720c5416d8455145206e42478080879b0f0426f852f04ee1cbc06086b917d62f8c12ec4a1079a011412e86010ba1014e02980be874f0f8c5504053801a014a147c5170add07062ad84bc832f175c0e04053832e014a10ac2db056d065e1e082ad0fa2040c0cb80b9094a05560ac83a680a7014c05fc00d0ed9014e00683d30e5e02fc3e8810300de) (ReplayFast.packedGroup 6 0x336270872a816f0aac0cb80b680f70aac0cb80b70716004c06c815d0a66030419680b700f6024205bc01302ba14cc1c7832d012502462e980898d461e0a03dcc410025018e325807501da218a02ec7d70ee5014e3f18808809702ec08d827a80270aa40094031882e14fc03140138556004c006805d00621374025884909ea175c0b1404b880a01d40c0815d00de01ec325804b1062218c404829302521ee41058b488097192c0378405112a094c3dc82c3058900c6273815d169e00c4424871f0fd61d0402988da8063012c01880010bb60a4c273800d02ba003c39187f30e8a02240488869029a2e1410681130f7e1be42de869916fe1632048c15d09ce00042ed8b4f009600c400787230fe61d140298be50112024405e825f019a08340e3869911fa02dc3328221105616f2066c7230e8a05742738b4f0fe6014c04888091062216c06683bc816f000427385db14c223f4017409182ba139c5f28b0504c614fc0e385cd04aa2c8c232405381820c74029404b800200343e687d1049e04dc02683e48063139c00085db169e057424a8a671142048429f82f70062012c0cf874100a604da025c15d000222842ed8a67009602443a281c917ca299c29f84e7092a04840ae81c303162c8c0b486608123192410085628063003401887cc80bb017437280130122003c3c1828105261ee2048c001001a1f443b681d7049e013427b83f30c16175c29182770ae60c9c136405d8dca003402e806f0fa2021e1b1878280bb004c372800102ba176c018804b026e1e0c13786970f720b0c62282a30459012e267849502ba0f2c4ee853f0a5a0484107804b0e8a014e06081f2809719240a780488063000400687d1049e01340a784a4805f000424b84990ef61fc443581a909e100b615e83dc80270aa415580130ba603f2009c0010572179c07e884711d60b0c46f80128037046441740138c920bbc14380f101ba09e430540118b8619f2000c001055a0042000c02f002200c40168053010e004c02e82ed003605640fa8297009614bc34f8a0f1506029c2f7841d006e000447c830a8097017402587b48037017437282cb0036099c097854480370a5c3b5870b06fa029c086812f0296020443d822e8027014c008802f010e00c4016801309be14bc4d385ef0036056443b8b050d3e2a0c05380bd083a0c2c01a814c803700440168031052e0244137801b0ed5028607782888123014c008802d006200bc043801309be269c14b826f0ed61de4145811501422a8404886fc814f14bc2f784df13fe016605e817a8027029c0ac84e7052e1ae4009812f05ce020402c801b0f69004e05b82cb05de0f1c3da882d051604540508b0f0122004a05bc2170bbe099c3da40a78dca0f1c14b80a7025e020422a826f097a1daa053c5df078e0b2c1774087806200b40088087052e1edc025c4db0095025e0638770810f00bc0088031005a014c04388d3052e1edc138828b105e028408a8267143204bc3b88091818e0a92043c02d04e200c4016884705960f1c2ef82ef025e0164040405d878e177c070402f810e0044018802d05b20ab416582970e5a0a2c133802f042e017c0978357028a017439d82b50209021e0088031005a0ab43a1837f0709012e163801b05d100be143828501ba06dc5aa401b825e099a008c0110bae025c00d85e10022175c018802d00a61d14017818102b22f94053816504c6037c02583c71092021c195814d11f2143c0b3832108e5021e0ac84e71506098c0b28be50fe61c8c1e580870316063c06680b70122126434c84ad0b2e0ffc18540b78742088423d409182b22a0c330879710ee165c1ff40879012059c05b404b815a0b2c139804b029a21a40f380db1709012e1658273073202b42738809010e21241c6804b093212b418187588097139c3f987230cca21ac347809102de012c0c5409187321fcc1088b4b0b3e166c1ce85230f620ff4189809100ce0e2206fc745008a029c0b28be502b2139c3f9872307962774450837301be0f1c4248a83024a19843328797029a21a41d2816b044a0ffc08985bc824b05a40e585930315029e12987b904ce04bc05340df8e8a056416583cb01be21a4105813d05dd037e0ac874513ba01144508373092a2f94273872301be02f412f83110cc21acc0b48681031612dc0de81eb0b260a3a06fc26301a2095401e8660805f00442eb8745006200b43c1823b059609bc482837d021a04bc0408175019e034c3c680ad007200ba06dc3990fe61c8c0868123022604142de8065153102de1c8832707da130a00dc1970023004400d80978492014a02ac1590185006e008805300aa025c273801b0e761c645f9815902362f945828263016e2e2c2e6825507dd006e0088053005a0eac20d80490036115c1484097805a0eac00d8379059608e414380db01bd0156018802d002201541eb815917e61a1c029405580aa0eac16580930a8e006c1c6827106e101560c28aa4802300c4016805300aa004439187f31062025c1e388490e8a03041ec8783059627b41be409790621fcc39182d90e8a025c273815916f6225404dc30f0133094c0cc86a4812f1e0c11d826f01c1021e21b85df04d50046018802d0756004404382cb003609cc1c6809700420f9450e83a909d5025e1d584350329021e0298011005a0eac018815913ba)) (q (ReplayFast.packedGroup 6 0x192c4028027015a0a9407f80dd161d00b601184e7000217ac0ac852f06ee206a014c029005a175c42480630052004c2eb884906c20b0c2c582e4805b00a4202802302b2004c01688690416009c05680b901da01d408285d700be21244c6864b053d009e0ac814d006a009c131402d88662012013c4e702b2173425682f7002621a40a6891518b2079c0cc802680531014011815909ce004c0008be505f22a0c01483f70076175c07680750e4601343dc85f704a6055c1318165015a0f8407f830301ae12b44508499159a06b443583df005a09fa026c5d7040e0a2c05b403b8656008c0008be502b2139c2ed82d9079602e414a85d704c61c8c2e485cd04aa206c25685310cc200ec59182110b261854309810b0df100a6011815905f2101427382d9002600a402680bf015a03d205fc01314de098c2e6809904a631643d4404d80ea03b42eb88090f260332014c0230172240419a4023809a02fc01183f7009a004c2eb8783052e0ab43b580ed00ea0a2c03680c70df9008e02680230002175c3c1852f13be10341568075052e1dac1f5802881bf069c2af85188053004c01480c705161bf206cc2b90781027e006881e80db04141f0806505fd0136006804d103e027c03640cd8146041205bc0c70f19027e00983b080db008c1b080ed00ea0004009826f06f60df43dc82b3131a17dc1298a4509a605e406b854d04fe1e340d38161029101360368023000214bc4ef840d009a1c3403d83eb013d029608280650ea5027e0bc85fd138a1784000858f093a137c2ed852f002616cc2ad845d09860f9c1a6404d80260ec4026407b8002176c26f852f0bd6004c24a8561183e0674548404d87d6008c000852f13be103414b804d055a004c03a826f06fa05e44c6854d05aa122c04f84031119013600085eb0d15008e01180bf0dca192c00985df009a008c156829713160a7a011c6e5014a000403d82c905e2013400685e5099e125428183f7077200042ed8013047e0ab407682970f4602dc15984b3019a0c8425c816700460a2c18040b78002176c2f5801304b2185c2ad84570916084c0ba80b6819b0fdc5e9833d08c20c4a052c00100f60b24178804d0dca02940668179002613dc11f83eb001a3014156817301da008c3a940cd819a00042ed824f065217ac00983eb07d2115c230896718fe0acc602800d055a021425980ad054a0ada066c329090e120c1f440a5800201ec16482f1009a1b940528883019a0fac0ec82b7085a0912066c6e5009a01ec164800105e202940bc8013047e004c60282ad042615c405bc2cf016d029600085eb06520294000801307d607641f4845708c20d5415b855b062a113c1df839f010102960008329002608fc2f580a4816f06ac10440a5802600041f583e908ae120423083550ab616dc227821480f70d8c372404d8dca01bc006808709b9005e000804b0dca010c04e8013009a177c03d80170e5101ee026804b0086000404e86e50026177c0e8801704de0ab414b812f03f61cb202dc1ff0e590136025804300020274009876d1122005c127404b8dca000402185e10026012c41882770ef21364007804d06520fec4c9846907d1013613b86490026136420682410cf60e7423d810d0cb1012e0008043013a01343c1876d0dca003c324801309b20904394804b029e112c21a814b03622a82026c0430dca00042f0809d0026224403d832b09ca0c2449182d116a20fec10780a504de01dc02687230e8a03041828a41063a0244194805b0ace0fa422b8354814b004c00087d1049e090402680c108b501ee0098001013a010c372807b01b20304025826f070229bc107814100ee013404c820504c5024600980010be617dc354407b8026224437280010fa21f041278241009a0304025835f0b8e182c1f9814b0a3e076a021c001003217ac02182df163a1de2021c0190bfa000404e83c101260b24021807b01220a0451140918a5e135c000407b80861ffc35180430ffe14bc282827505323022021c52f1406000200ccaa7000202741e080130476024c1648275003213ec2e98831008620240668309074a0ce401c81790345010e04980910033024c00082c9013a174c4188745018224740098745018200043f987230ac20f0413a807b126214c42928043014a01140008a79155a0062021c043146501ee009827500f602963db88e301133114151837c80f720240008013036a0df409781708063112c088401989e21b32009c2ab0032004c03d815d144a00c461c88608063004c03d815d144a029200cc031002601ec2c782ed0a660574044821910c205dc170811f12b2064c5e28019112d0226044815d002601ec052c533014a27741498137034a1e0a052c00d026e1f42044c03102ba004c2c7807b05da14cc0bb8404806300c403d8013000224f410c858f05da14cc19d82e10aca0e845d989590d320d2c0c9803500322c14566816f016a1402018c031011220243b9815d012a04dc3d480a50e690226009807b0a6605744ee80b7026e022205bc07b002614cc0ae858f05da12ac2e6889501b100c6000800d002601ec2c782ed0bc214cc3e884a30f7a1c343e080b70eda086409b8031021e02a40aa8a7b0d3202d43cb40b780f6004c299815d13ba1a8a03dc2ab016e175403d80e101be2022070c5d3016d037e009865d1061) (ReplayFast.packedGroup 6 0xbe40548a83002e0f2c04e8013075a0c343544019802e008c04581c500160f2c00b801902b2030c014402580920092014c00b00520f2c00b801909c6004c0118b7b061e0c340608001013a0f041c286450fe61c8c0ac802d150629ac213402d801600a40608a7e805300041e5809d0782008c00983850c8a009600b87448047002c3a180230796005c00c80bb0191008e0058743002600041e5809d0782005c00c8159071e068440383f908ba0a2c1618251010212cc3b884db00be04bc0278a18803f020c4e340178016106400b8159132a007c2f0800b083200042f580f702a5007e00b81810bfa00041e5809d0016007c19887bd022e093a00fc01f00161064000801715b2139c4ef853b0a5617ac58e83cb013a008c0128033006a01a4039818f0322129c34d82d10ce5009600b800b0832000456c89df0a7614ac1d7402380160004009829700b5007e005801708320f2c0ac838f128d005e00085eb0796002c58e80168017008c00f800b105e0004009809d00520f0200fc0010046027400583c100260094028802d0002008c04e800b0782009403a801300da0b0c00f802b00761b54423402b92ea000200fc00b012601b40008023013a0f040ac802d0bfa04d44238cbd10361254005801300da00940008023013a0f0403a840d00ae1d0c049802d026a211c2718b7b0606136c0d0880701960194015801f07e20c9c07281d304b501b600587b7052e00b202bc10501fe019406e86750ee100b600980010046027400583c1004a101401680518c820e12016c01300160004011809d078201d4049884d030213d417a810300ae0fc409c4025855a0004011809d00160f040098361004a00a632082710461009642684f508ba0b0c23f883905de12cc0e786c703f9002e02884e7005a008c01282770fbe1c6400080130e7601b40378831010e20b442089df00521a640ac8be510ee206c11085cd02ca002c330869300f101be27a844306b607f2036c051005a008c01287af00da0a5c418406d84ee01d422187c480a30094011877900a2004c1d8827680a3008c01287791446008c012837b04ed0096000805100da01bc00080510046027401287bd0e1a093c273806d05ae021425381f4810b139c64d80fb16121302036c0250002008c04e8051049e1ef40168062804b0094042805109ce01b4043828d03ea1d02043c02d00ea004c32585b4804b0214036800100a217f401680750026176c01187c506ca00942ef864b053e0acc4118258810b01b400080510a5e01be4ef84e710ee0f44582406d80a2101403684f507c901b6028840500460004016809d0fe6018e0ac84e70026326c060889514de0262028c00100a2008c04e80630eda004c0368891028a04344e1824e80db00040288023013a018c38684df0a5e277c2098423049e1ae412e80b080a31014031800100460274009802d0fa2110c26e876d0e1a1ef4036806f0f46117403f826d00a2134c040407f802608d42e7809b121901be0008023013a018c060802d0f7a13342ed8aad010901b60008023013a018c06084dd09be004c016870d0f7a176c086821312aa078c22e87a304a62b045ea823508a6051a031c00100c600b403a80130046027421f4063805a01d403186e500de192c32c878280c700b403a80130046018c3c1844303fa01fc080822880c70004016807500260dec1be83b1080a1c8c3f987b9036a094c2298808805b008c5f9806d00c6008c156883106c2004c016815909ce098c2e682c3095612cc291831903f901b6031802300da20c401680130ef20a6c1d887ae80db00b4011806306f61de2031c2ad080a02ec03189db080a02ec0744063805a004c04380630dca01bc32583b90f0619ec01281330255018e04f802d080a02ec00084df00c629bc64c83d5158e252c570821d0b960dec11c8995085201b423f80df084d027e04f8063805a004c0318782813f1034016801309ea07f41bd835b0471021e016809f0dca01bc043409f880a02ec563809f1896173c5378452813f00b4009877300c70ec41b0402d8002008c04e870d0f7a09dc009824f01760ab426e858f09be0a543d1802d0eda01b413689ff17c6057c0a8830d08ba018c0bc809f01731c343de8a2b15c21e5c288849b098d027e00080eb049d018e0118277000202743de870d049e0ab426e806d04da0fc4031406d8a62149411a85cf04aa095c64e890d082a090a031c001005a137c05d856111022ea40a0832100c6225411a815117c616641a28303073a039c0d7833e80c7172412a8257148a07bc34e402d89be02ec64d8b0502b22f942988525046a265412a84150f2d009e5548b17031a1e5a011c001004e036400683eb00da004c013806300460a5c3d1802d0f9a03b4273828b097e0f840528303042604c443b8233035622a429180ef03b900b6016806280db0ab4031c027013d00ee32088dc804f018c01d8027052e1edc00982c3096601d407685d500da0a941e680fe80db004c161854f012d018e156803b804e065a014c4e7000215844ee81831101009e0098029005a0ab40768075004e018c1fb884500da031c096402780520ab414b8013005a0b0401387410e5a192c161829e804f03b400982c100ea008c01d87a90f6a009c32580ad053e0414026c05f131900ee03a801301da008c16184b3053e))) (q (q (ReplayFast.packedGroup 6 0x1c27380190006004c00b88310002056400a83f517ca1c8c2ed82d9012220ac01a8511092e0e6c25585230a26185401487b9062e0aec00840358ce6002c273800107ea1c8c00b88310bb620ac1b786cd08ae2d2c30a839103d221a440440158006004c003815909ce000400580190e46176c16c8221002a0d442fa845916fe100401a819b18fe12545338541007217440cc86ee802b0004005815909ce08845f2801708561b6c36e84970be612ac289835508de005436840358002002c00c80030026005c418800702b2139c110840d17ca1c8c2ed83fd0bea11645bf840118fe0acc01787b9096600a4291812b0d322c1443b8849015a02f433080db173d00be5f280170016000453c82530fda0c5c0b28665005a00ba014c0a3004a041426d80b703660772003c0010016006400180130bb617843c1826f006601dc3dc846b0bee00f401b80070ace18543ce8918800f00640018783006e125400585e10002004c137807708d600f401485db006a163c003803f13ba12a40a5830703bd00fe009823b0016148c4c8837308f62284086814b06fa01340f0403780161784000801304de01dc2358017106200dc4418398807b133c2728052800f004c00085db001600640018783002e00a401a80330f72094c0b285e104de01dc235858f0bee08ec391866306a619cc375869306de15043f88007015e0c141318495099e0814254832f03e100a600c80030026005c000878300661ee412981650bee1c8c2ed840d006e12542678317080200a421586db0dba159c34884b70c2a0c6c00386d080530dd432640038032002c00085db0bc20b6400b85eb00061c6401f8779089a05645f2803d052e00a201fc0170006004c01989d0800700042f580190016176c16c800309ce05645f28297068600f4014c6050bda20ac1fa80290a761c443668b2303ce056a01ec4e7001605641a184110c06016458240398016139c009803d164620043794015807a034a001c0010bd6006400585db05b2005424a84cf02420a5c00e882b0072000c22c808d0e21000e0008019092a176c2678121052e1dac2f582d9003a181429d85230bda004c03d86e50bbe073421386950d7e000c0148199015e098c0a580548073000400c85eb05b20074302853b0a4617b400984950bb6133c090807b0dca177c14b826f006600d40e684270d2a1afc0018029033202bc131814b01a2078401c80650b0a2232001c49500063164141401d8002002c24a85db099e048414b85eb08221074301801d06d20424020835512ce31fc2b38618802b004c00a870700660a5c3854015800200642f585db00260b6414b8015005618142f686e50a4614ec2ef803f0ed601242728051005202bc02a8257122101560f081db00ca06cc37e405181c60592024c00b000201740f2403f802600cc01b8883088e10bc51040158002002c00c82970bd6176c16c840d006e0054301803f092e12ac13081090082259c63f86f902462efc06a40418c1e002a01fc0010016107420882970bd6176c33586ad007e259c63f8061057e029c1308aa8807f002c301841108de1f5c3b9803b807e0da406740158002002c00c8297083a10442f585db05b2005c26584df09ca1dcc30187d7186a259c63f80610ab6125c2bc801500760c442578261021206fc37c403b8d761adc33b843b00d604ea00ac0150df900de000800b0bc2004c137807708d60d9c1c0898d05c602b426840358016004c000845916fe11dc159810d06f900ce13782c3011100a6000800b052e17ac4ef85ed0a761cfa013c057054a10bc50c4025825e136c45a8081035602840ee4019809200943a2801300321f5415a401980260a5c39682c309660e0c00c4025802e1cea011c5fd002e0e2c417401980320a9407f80dd16a90066223842f16a9005e0058001004e005c590824e802f00041e5809d004e005c3de800b0046012c0128018804f005c0118013004e1fcc3f58ad9081a1362013c00b0796005c011804b0052000400c800b0796005c011804b013a0096012806300420062012c0010032002c1e580170046012c04e80630e89008e0058025122e000400c85db0016137c01280130796005c011820f006602743b680c1063a1c34054858f00fe050c0bb826d17c600d40a8815f09421e8c013845d137a1cdc2cc808f0f3a166c2368bcb017100ce0118025000200640058033006e01c43838ba90d4602ac3894033804a000400c85db0016137c1e5809d015200cc20d811b0176294c449811d1296107c2e7830f105600d44de86150df207bc0f481ed14f6166c05984a7037900d600080190bb6002c26f8a79155a02a401183cb013a004c3bb8a7b0d9900ce019800b0032137c00080a9004600942ed80170796027400980c100fe0c740a1817717c6052c0a8815f094200d401389bd00762ab40474027800200642ed800b063a02a40128113004d00ee0058013003200042ed84df004601f43d4876b01520f2c04e89bd011e166c5e586a2806b0b0c04a84b304a2136c0ea8aa08067004c011858f0032178400b800b000211ac3c1826f00ed00b634785bd0082089409f4023804600a602a800a8047006426f8159021e00a417c834300460e4c005801909be000405485f70bb602d4062826115060f3c16e83ac8053095c05a82628047002c00c800109be) (ReplayFast.packedGroup 5 0xa043b784e702b21e42001c0030bfa001c0cb8022800f000c2fe801905b2005c00580130002176c0138719000e139c0078187105a1364206803102b2299c1fa851111420dcc01a8028801f00042ed80190016001c2738017004e1c64001800f105a005434c8717002229e40ab87bf07ba056c5f2886a8023005400384e7002e009c38c80030bfa006416c8010802b005c0138003001e20b400384e700321c64009800b0002148c00f81070f5e1ffc161845d04a211fc2598025010213e401884db00be013c1a34007802e009c38c800b0002176c00182d90026001c3bc84df012a1ebc53c8157002a12544408561062e13c404787b10d2205b41e440158006001c0008017004e1de404a87af0bb6002c0ab8a790e32005401380170ef205e40018007000202543d785db0032002c26f815714f2004c38c82d9011e006c2ad87770b420e9426387fe802b14c400a8366804f175c001401f8a4a14c400085db0016055c53c85f7005a19cc6498401005d006e0918bc501a5005600580010bb60acc4c68b7f003d00460ac801317ba27fc2558165056202bc24c86a6800f17f4005801300961b9422484d88007000c003884d002e31e2003c003000e004400a80171742006a00ac00700222e84001801305b20a5c01387b68023000c00a801100060a5c01587b700260b64013c0270a3a122414e402780260b0c25985d5004a211c01385df012e06cc14480f303b900460018011002b005c4178271052e1edc0c4817d054605fa008c011000e056400a8a830006001c00c800b0002004414b87b70586011420e84110bd60b6433586ad006e00e44b38c7f057e01c401f880704e200f40bf403f82b213bc005403980161074001800700320a5c3db82c302b200e4138818902ce2ecc10582e9007b04bc1324039801600043908807192e28c201bc00b0002122411b4011800e000c0ac8019002a002c20e8411000217ac3018a81008a000421386bf00c2002c2368011064a0cdc1264015881a001c00180170026138c00d85d503f200542ec84f2802b005c271801b08e2004c0fc8489053a2864189806716e5004600b87d70035001e001809300161754021400380320b6400580130002176c0018723000e139c0ac801507ea00440c38a6711420dcc0148351006b17d422c85410d960dba014ca67092a2f9400580130002024441583230ace12dc0b5816906d60f74028886a8023002c00384e70032000c0008159002a0fd439185db05b200a400883510bea116427881f718fe11d4388866d005e1bec2e5856d0b2212aa014c4e7002e20c4005811f08ea115c1c88809008e0c1c19c40118016)) (q (ReplayFast.packedGroup 3 0xec00580170e62086a003c00b00060004127801704ee139417683bd0f810016006852300060abc297821f000e133c24a8013001603e411f853b0a5600042f585e1093e0a5c4e280050c063164127801300061c34291800b00021cfc12b80af04c6052c0f081db00ca0eea003c0130006002c07c85e10002127c3088571000603e400989c502e602040938752800b14ec29585230002176c00580130f820d7c2ad822b11ca30d2001c003000a1fbc00b85d50fbd001600b80030fbe175c00182f70fe60014003876f02b22282003c003002600cc20587a4800b000c1a7834905fa0bdc00480050e1e0bec00083170f4a) (q (ReplayFast.packedGroup 2 0xc002882f0e720ab400040058006000415681968007000c010800b122e0002001c00100160ab412440018002000c06c8005001a1ef2002c017000609dc2eb800d000a000c15780070002093c00e89de800f000c00580f90e1a001400082af002e09dc009824f13be2714206841102e612fc052810d000e) (ReplayFast.packedGroup 0 0x2e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2296123 : (runProg 6 (evenMask 217) (s2296123,get4 s2296123 0) p2296123).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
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
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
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
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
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
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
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
  intro h26 h28 h30 h44 h50 h58 h64 h75 h90 h91 h107 h122 h188
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u76 := (R u107 (R u91 (R u75 Z529 75) 91) 107)
  have u73 := (R u107 (R u91 (R u75 Z535 75) 91) 107)
  have u79 := (R u107 (R u91 (R u75 Z538 75) 91) 107)
  have u27 := (R u91 Z1341 91)
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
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
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2296123 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4107,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u71 Z1171 71),(R u37 Z2281 37),(R u30 Z3168 30)⟩,⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),Z1487,Z2470,Z3388⟩,⟨(R Z702 u94 94),(R u101 (R u65 Z1698 65) 101),Z2691,Z3868⟩,⟨Z970,(R u101 Z1938 101),Z2847,Z3996⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4128,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1199,Z2345,Z3247⟩,⟨(R u71 Z368 71),(R u30 (R u26 Z1513 26) 30),(R u50 Z2551 50),Z3551⟩,⟨Z775,Z1765,(R (R Z2748 u113 113) u125 125),Z3933⟩,⟨Z1020,Z2025,(R (R Z2885 u64 64) u184 184),Z4016⟩⟩,⟨⟨⟨Z158,Z4159,Z158,Z158⟩,Z1222,Z2370,Z3300⟩,⟨(R u26 Z456 26),(R Z1579 u27 27),(R (R Z2641 u113 113) u123 123),Z3651⟩,⟨(R Z833 u145 145),Z1867,Z2777,(R Z3956 u76 76)⟩,⟨Z1076,Z2059,(R u57 Z2921 57),Z4067⟩⟩,⟨⟨Z288,(R u30 (R u26 Z1305 26) 30),(R u107 Z2409 107),Z3317⟩,⟨(R (R (R Z651 u69 69) u73 73) u79 79),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u50 Z2659 50),Z3752⟩,⟨Z891,(R u101 Z1898 101),Z2811,Z3976⟩,⟨(R Z1128 u94 94),(R Z2165 u105 105),Z3052,Z4086⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4112,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1177,(R u101 Z2317 101),(R u122 Z3201 122)⟩,⟨(R u7 Z341 7),(R (R Z1497 u94 94) u125 125),Z2482,Z3469⟩,⟨(R u7 Z714 7),(R u50 Z1726 50),(R Z2695 u114 114),Z3901⟩,⟨Z982,Z1957,Z2856,Z4002⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4133,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1203,Z2353,(R (R Z3260 u123 123) u125 125)⟩,⟨(R u1 Z392 1),(R u30 (R u26 Z1517 26) 30),(R (R (R u50 Z2562 50) u58 58) u178 178),Z3604⟩,⟨Z779,(R Z1814 u67 67),Z2757,(R Z3940 u76 76)⟩,⟨Z1028,Z2031,Z2896,Z4053⟩⟩,⟨⟨⟨Z163,Z4163,Z163,Z163⟩,Z1226,Z2374,Z3305⟩,⟨(R (R (R Z489 u73 73) u76 76) u90 90),(R u91 Z1584 91),(R (R Z2646 u113 113) u123 123),Z3666⟩,⟨(R (R Z859 u89 89) u113 113),(R u37 Z1874 37),Z2793,Z3960⟩,⟨(R u30 Z1094 30),(R Z2086 u43 43),(R u57 Z2925 57),Z4072⟩⟩,⟨⟨(R u7 Z303 7),(R u91 (R u75 Z1375 75) 91),(R Z2432 u79 79),Z3322⟩,⟨(R u30 Z668 30),(R Z1653 u94 94),(R u50 Z2663 50),Z3757⟩,⟨Z921,Z1905,Z2821,Z3980⟩,⟨(R u7 Z1137 7),(R (R u107 (R Z2217 u105 105) 107) u123 123),(R Z3103 u123 123),Z4094⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4118,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1189,Z2332,Z3231⟩,⟨(R Z360 u136 136),(R u30 Z1504 30),Z2486,Z3501⟩,⟨Z764,Z1734,Z2700,Z3912⟩,⟨(R (R Z995 u28 28) u148 148),(R u37 (R u7 Z1973 7) 37),Z2862,Z4006⟩⟩,⟨⟨⟨Z87,Z4138,Z87,Z87⟩,Z1210,Z2359,Z3292⟩,⟨Z444,(R u30 Z1524 30),(R (R (R u50 Z2567 50) u58 58) u178 178),Z3613⟩,⟨Z799,Z1831,(R u50 Z2765 50),(R Z3946 u76 76)⟩,⟨Z1053,Z2050,Z2906,Z4058⟩⟩,⟨⟨⟨Z183,Z4167,Z183,Z183⟩,Z1233,Z2378,Z3309⟩,⟨(R (R (R (R Z570 u11 11) u28 28) u44 44) u140 140),(R u91 Z1592 91),(R u50 Z2650 50),Z3690⟩,⟨(R u50 (R u26 Z873 26) 50),(R u37 Z1885 37),(R Z2800 u114 114),Z3966⟩,⟨Z1108,Z2135,(R (R (R u57 Z2929 57) u58 58) u185 185),Z4077⟩⟩,⟨⟨(R u7 Z311 7),(R u91 Z1427 91),Z2444,Z3328⟩,⟨Z682,Z1657,Z2667,Z3816⟩,⟨(R u91 Z945 91),(R u37 Z1910 37),Z2832,Z3986⟩,⟨(R u7 Z1148 7),(R u107 Z2254 107),(R u57 Z3112 57),Z4098⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4124,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1195,Z2341,(R (R Z3235 u64 64) u191 191)⟩,⟨(R u71 Z364 71),(R u30 Z1509 30),(R u57 (R u50 Z2497 50) 57),Z3545⟩,⟨Z770,Z1756,(R Z2722 u181 181),Z3921⟩,⟨Z1016,(R u101 (R u71 Z1999 71) 101),(R (R Z2880 u64 64) u184 184),Z4012⟩⟩,⟨⟨⟨Z141,Z4150,Z141,Z141⟩,Z1217,Z2366,Z3296⟩,⟨(R u26 Z452 26),Z1563,(R Z2618 u179 179),Z3639⟩,⟨(R (R Z807 u76 76) u79 79),(R (R Z1844 u44 44) u164 164),Z2769,(R Z3950 u76 76)⟩,⟨Z1064,Z2054,Z2910,Z4063⟩⟩,⟨⟨Z247,(R u57 Z1253 57),Z2385,Z3313⟩,⟨(R Z620 u5 5),Z1606,Z2654,Z3703⟩,⟨(R u50 (R u26 Z879 26) 50),(R u101 Z1891 101),(R Z2805 u114 114),Z3970⟩,⟨(R Z1123 u94 94),(R (R Z2142 u58 58) u170 170),(R u122 (R (R Z2998 u90 90) u114 114) 122),Z4082⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1447,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3382⟩,⟨Z693,(R u37 (R u1 Z1672 1) 37),Z2681,Z3823⟩,⟨(R u91 Z952 91),(R u101 Z1933 101),Z2837,Z3990⟩,⟨(R u71 Z1163 71),Z2266,(R u57 Z3123 57),Z4102⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4109,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u71 Z1172 71),(R Z2299 u173 173),(R u30 Z3178 30)⟩,⟨Z334,(R (R Z1494 u89 89) u94 94),Z2471,Z3390⟩,⟨(R Z703 u94 94),Z1712,Z2692,(R Z3895 u76 76)⟩,⟨Z971,(R u101 Z1939 101),Z2850,Z3997⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4129,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1200,Z2346,Z3257⟩,⟨(R u71 Z369 71),(R u30 Z1514 30),(R u50 Z2554 50),Z3601⟩,⟨Z776,(R Z1787 u43 43),Z2753,Z3935⟩,⟨Z1021,Z2026,Z2886,Z4050⟩⟩,⟨⟨⟨Z159,Z4160,Z159,Z159⟩,Z1223,Z2371,Z3301⟩,⟨(R u26 Z459 26),(R u91 Z1580 91),(R (R Z2642 u113 113) u123 123),Z3661⟩,⟨(R u65 Z840 65),Z1869,Z2781,(R Z3957 u76 76)⟩,⟨(R u30 Z1087 30),(R u57 Z2070 57),(R u57 Z2922 57),Z4068⟩⟩,⟨⟨Z289,(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),Z2411,Z3318⟩,⟨Z652,Z1642,(R u50 Z2660 50),Z3753⟩,⟨Z902,(R u101 Z1899 101),Z2813,Z3977⟩,⟨Z1129,(R u107 (R u75 Z2203 75) 107),(R u122 Z3090 122),Z4089⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4113,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1182,(R (R Z2325 u105 105) u125 125),(R (R Z3208 u94 94) u125 125)⟩,⟨(R u7 Z342 7),(R (R (R Z1498 u89 89) u94 94) u125 125),Z2483,Z3471⟩,⟨(R u7 Z725 7),(R u50 Z1728 50),(R Z2696 u114 114),Z3907⟩,⟨(R (R Z992 u28 28) u148 148),Z1958,Z2857,Z4003⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4135,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1205,Z2354,(R Z3262 u123 123)⟩,⟨(R (R Z410 u11 11) u137 137),(R u30 (R u26 Z1518 26) 30),(R (R (R u50 Z2563 50) u58 58) u178 178),Z3609⟩,⟨Z780,Z1818,(R u50 Z2758 50),(R Z3941 u76 76)⟩,⟨Z1032,Z2033,Z2897,Z4054⟩⟩,⟨⟨⟨Z164,Z4164,Z164,Z164⟩,Z1227,Z2375,Z3306⟩,⟨(R (R (R Z490 u73 73) u76 76) u90 90),(R u91 Z1586 91),Z2647,Z3668⟩,⟨Z864,(R u37 Z1875 37),Z2794,Z3961⟩,⟨Z1103,Z2117,(R u57 Z2926 57),Z4074⟩⟩,⟨⟨(R u7 Z304 7),(R u91 (R u75 Z1384 75) 91),Z2435,Z3324⟩,⟨(R u30 Z671 30),(R Z1654 u94 94),Z2664,Z3810⟩,⟨Z924,(R u37 Z1906 37),Z2824,Z3983⟩,⟨(R u7 Z1139 7),(R u107 Z2250 107),(R u57 Z3106 57),Z4095⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),Z4119,(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73)⟩,Z1191,Z2335,(R (R Z3232 u64 64) u191 191)⟩,⟨(R u71 Z361 71),(R u30 (R u26 Z1505 26) 30),Z2487,Z3505⟩,⟨Z765,Z1749,(R u37 Z2703 37),Z3915⟩,⟨(R (R Z996 u28 28) u148 148),(R u37 (R u7 Z1974 7) 37),Z2863,Z4007⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4139,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1212,Z2361,Z3293⟩,⟨Z447,Z1553,Z2594,Z3632⟩,⟨Z800,(R (R Z1839 u44 44) u164 164),(R u50 Z2766 50),(R Z3947 u76 76)⟩,⟨Z1054,Z2051,Z2907,Z4060⟩⟩,⟨⟨Z186,(R u57 (R u26 Z1242 26) 57),Z2380,Z3310⟩,⟨(R (R (R (R Z571 u11 11) u28 28) u44 44) u140 140),Z1594,(R u50 Z2651 50),Z3691⟩,⟨(R u26 Z875 26),(R u37 (R Z1888 u5 5) 37),(R Z2801 u114 114),Z3967⟩,⟨Z1109,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u122 (R u121 Z2973 121) 122),Z4078⟩⟩,⟨⟨(R u7 Z312 7),(R u91 Z1429 91),Z2450,Z3351⟩,⟨Z683,(R Z1658 u94 94),Z2678,Z3818⟩,⟨Z947,(R u37 Z1911 37),Z2833,Z3987⟩,⟨(R u7 Z1149 7),(R u107 Z2255 107),(R u57 Z3116 57),Z4099⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4125,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1196,Z2342,(R (R Z3236 u64 64) u191 191)⟩,⟨(R u71 Z365 71),(R u30 Z1510 30),(R u57 Z2499 57),Z3546⟩,⟨Z771,(R Z1759 u114 114),(R u101 Z2729 101),Z3925⟩,⟨Z1017,(R u101 (R u71 Z2000 71) 101),(R (R Z2881 u64 64) u184 184),Z4013⟩⟩,⟨⟨⟨Z153,Z4151,Z153,Z153⟩,Z1219,Z2367,Z3297⟩,⟨Z453,Z1568,(R Z2619 u179 179),Z3641⟩,⟨(R (R Z809 u76 76) u79 79),Z1852,(R u50 Z2770 50),(R Z3951 u76 76)⟩,⟨(R Z1072 u69 69),Z2055,Z2911,Z4064⟩⟩,⟨⟨Z284,(R u57 Z1254 57),Z2386,Z3314⟩,⟨(R Z621 u5 5),(R u30 Z1608 30),Z2655,Z3742⟩,⟨(R u50 Z880 50),(R u101 Z1892 101),Z2806,Z3971⟩,⟨(R Z1124 u94 94),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u57 Z3000 57),Z4083⟩⟩,⟨⟨(R u71 Z321 71),(R u30 Z1449 30),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3384⟩,⟨Z696,(R u37 (R u1 Z1677 1) 37),Z2682,Z3825⟩,⟨(R u91 Z958 91),(R u101 Z1934 101),Z2839,Z3992⟩,⟨(R u71 Z1165 71),(R Z2275 u76 76),(R u57 Z3124 57),Z4103⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4110,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u71 Z1174 71),(R u101 Z2304 101),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u7 Z339 7),(R (R (R Z1495 u89 89) u94 94) u125 125),Z2476,Z3443⟩,⟨(R Z704 u94 94),Z1723,Z2693,Z3897⟩,⟨Z973,(R u101 Z1940 101),Z2853,Z3998⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4130,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1201,Z2348,(R (R Z3258 u123 123) u125 125)⟩,⟨(R u71 Z370 71),(R u30 Z1515 30),(R u50 Z2557 50),Z3602⟩,⟨Z777,(R Z1791 u43 43),(R u50 Z2754 50),Z3937⟩,⟨Z1022,Z2028,Z2887,Z4051⟩⟩,⟨⟨⟨Z160,Z4161,Z160,Z160⟩,Z1224,Z2372,Z3303⟩,⟨(R u26 Z460 26),Z1581,(R (R Z2644 u113 113) u123 123),Z3663⟩,⟨(R u65 Z843 65),Z1870,Z2783,(R Z3958 u76 76)⟩,⟨Z1089,(R u57 Z2074 57),(R u57 Z2923 57),Z4069⟩⟩,⟨⟨Z290,(R u91 Z1372 91),(R u107 Z2414 107),Z3319⟩,⟨Z653,Z1650,(R u50 Z2661 50),Z3754⟩,⟨(R (R Z914 u90 90) u114 114),(R u101 Z1901 101),Z2815,Z3978⟩,⟨(R u7 Z1132 7),(R u107 (R u75 Z2205 75) 107),(R u122 Z3093 122),Z4090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4114,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1183,Z2329,Z3211⟩,⟨(R u7 Z343 7),(R u30 (R u26 Z1501 26) 30),Z2484,Z3472⟩,⟨Z758,(R u50 Z1729 50),(R Z2697 u114 114),Z3909⟩,⟨(R Z993 u148 148),(R u37 (R u7 Z1962 7) 37),Z2858,Z4004⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4136,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1206,Z2356,(R (R Z3263 u123 123) u125 125)⟩,⟨Z440,(R u30 (R u26 Z1519 26) 30),(R (R (R u50 Z2565 50) u58 58) u178 178),Z3610⟩,⟨Z782,Z1819,(R u50 Z2760 50),(R Z3944 u76 76)⟩,⟨(R Z1046 u5 5),Z2034,Z2901,Z4055⟩⟩,⟨⟨⟨Z179,Z4165,Z179,Z179⟩,Z1228,Z2376,Z3307⟩,⟨Z557,Z1588,(R u50 Z2648 50),Z3670⟩,⟨(R u26 Z866 26),(R u37 Z1879 37),Z2795,Z3964⟩,⟨Z1105,Z2122,(R u57 Z2927 57),Z4075⟩⟩,⟨⟨(R u7 Z305 7),(R (R u91 (R Z1389 u89 89) 91) u123 123),Z2437,Z3325⟩,⟨Z679,(R Z1655 u94 94),Z2665,Z3811⟩,⟨(R Z938 u27 27),(R u37 Z1907 37),Z2829,Z3984⟩,⟨(R u7 Z1143 7),(R u107 Z2251 107),(R u57 Z3110 57),Z4096⟩⟩⟩,⟨⟨⟨⟨Z35,Z4122,Z35,Z35⟩,Z1193,Z2336,(R (R Z3233 u64 64) u191 191)⟩,⟨(R u71 Z362 71),(R u30 (R u26 Z1506 26) 30),(R u57 (R u50 Z2490 50) 57),Z3506⟩,⟨Z768,Z1751,(R u37 Z2714 37),Z3917⟩,⟨Z1006,(R u101 (R u71 Z1988 71) 101),Z2869,Z4008⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4148,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1213,Z2362,Z3294⟩,⟨(R u26 Z450 26),Z1557,(R Z2615 u179 179),Z3633⟩,⟨Z804,(R (R Z1842 u44 44) u164 164),Z2767,(R Z3948 u76 76)⟩,⟨Z1056,Z2052,Z2908,Z4061⟩⟩,⟨⟨(R (R Z188 u67 67) u76 76),(R u57 (R u26 Z1244 26) 57),Z2381,Z3311⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R u91 Z1597 91),Z2652,Z3696⟩,⟨(R u50 Z877 50),(R u101 Z1889 101),(R Z2802 u114 114),Z3968⟩,⟨Z1112,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u122 (R u121 Z2975 121) 122),Z4080⟩⟩,⟨⟨(R u7 Z314 7),Z1438,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3352⟩,⟨Z685,Z1659,Z2679,Z3820⟩,⟨(R u91 Z948 91),(R u37 Z1913 37),Z2834,Z3988⟩,⟨(R u71 Z1158 71),(R u107 Z2257 107),(R u57 Z3117 57),Z4100⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4126,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1197,Z2343,Z3245⟩,⟨(R u71 Z366 71),(R u30 (R u26 Z1511 26) 30),(R u57 Z2503 57),Z3547⟩,⟨Z773,(R Z1761 u114 114),(R u101 Z2736 101),Z3929⟩,⟨Z1018,Z2011,(R Z2882 u184 184),Z4014⟩⟩,⟨⟨⟨Z155,Z4152,Z155,Z155⟩,Z1220,Z2368,Z3298⟩,⟨(R u26 Z454 26),Z1569,Z2626,Z3644⟩,⟨Z811,Z1865,(R u50 Z2771 50),(R Z3953 u76 76)⟩,⟨(R Z1073 u69 69),Z2056,(R u57 Z2919 57),Z4065⟩⟩,⟨⟨Z285,(R u30 (R u26 Z1293 26) 30),Z2392,Z3315⟩,⟨Z635,(R u30 Z1609 30),Z2656,Z3745⟩,⟨(R u50 (R u26 Z882 26) 50),(R u101 Z1895 101),Z2807,Z3973⟩,⟨(R Z1126 u94 94),(R u122 Z2155 122),(R u57 Z3001 57),Z4084⟩⟩,⟨⟨(R u71 Z322 71),(R u30 Z1457 30),Z2463,Z3385⟩,⟨(R Z699 u94 94),(R u37 (R u1 Z1678 1) 37),Z2683,Z3854⟩,⟨(R u91 Z961 91),(R u101 Z1936 101),Z2841,Z3994⟩,⟨(R u71 Z1167 71),Z2276,Z3158,Z4104⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4111,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u71 Z1175 71),(R u101 Z2311 101),(R u122 Z3195 122)⟩,⟨(R u7 Z340 7),(R (R (R Z1496 u89 89) u94 94) u125 125),Z2480,Z3445⟩,⟨(R u7 Z713 7),(R u50 Z1724 50),(R Z2694 u114 114),Z3899⟩,⟨Z976,(R u101 Z1941 101),Z2855,Z4001⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4131,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1202,Z2351,(R (R Z3259 u123 123) u125 125)⟩,⟨Z386,(R u30 Z1516 30),(R u50 Z2560 50),Z3603⟩,⟨Z778,(R u107 Z1799 107),Z2755,(R Z3939 u76 76)⟩,⟨Z1023,Z2029,Z2889,Z4052⟩⟩,⟨⟨⟨Z161,Z4162,Z161,Z161⟩,Z1225,Z2373,Z3304⟩,⟨Z484,Z1583,(R Z2645 u123 123),Z3665⟩,⟨(R u65 Z849 65),(R u37 Z1873 37),Z2788,(R Z3959 u76 76)⟩,⟨(R u30 Z1091 30),(R u57 Z2083 57),(R u57 Z2924 57),Z4070⟩⟩,⟨⟨Z293,(R u91 (R u75 Z1373 75) 91),(R u107 Z2420 107),Z3321⟩,⟨(R u30 Z664 30),Z1651,(R u50 Z2662 50),Z3756⟩,⟨Z917,(R u101 (R Z1904 u69 69) 101),Z2817,Z3979⟩,⟨(R u7 Z1135 7),(R u107 (R u75 Z2214 75) 107),(R u122 Z3094 122),Z4093⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4115,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1187,Z2330,Z3225⟩,⟨(R u7 Z344 7),(R u30 Z1503 30),Z2485,Z3500⟩,⟨Z762,(R u50 Z1732 50),(R Z2699 u114 114),Z3911⟩,⟨(R (R Z994 u28 28) u148 148),(R u37 (R u7 Z1971 7) 37),Z2859,Z4005⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4137,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1209,Z2358,Z3291⟩,⟨(R u26 Z443 26),(R u30 Z1520 30),(R (R (R u50 Z2566 50) u58 58) u178 178),Z3612⟩,⟨Z798,Z1822,(R u50 Z2764 50),(R Z3945 u76 76)⟩,⟨Z1051,Z2049,Z2904,Z4056⟩⟩,⟨⟨⟨Z180,Z4166,Z180,Z180⟩,Z1231,Z2377,Z3308⟩,⟨(R (R (R (R Z569 u11 11) u28 28) u44 44) u140 140),(R u91 Z1590 91),(R u50 Z2649 50),Z3689⟩,⟨(R u50 Z868 50),(R u37 Z1882 37),Z2799,Z3965⟩,⟨Z1106,Z2126,(R u57 Z2928 57),Z4076⟩⟩,⟨⟨(R u7 Z306 7),(R u91 Z1425 91),Z2439,Z3327⟩,⟨Z680,(R Z1656 u94 94),Z2666,Z3813⟩,⟨(R Z943 u27 27),(R u37 Z1908 37),Z2830,Z3985⟩,⟨(R u7 Z1146 7),(R u107 Z2252 107),(R u57 Z3111 57),Z4097⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4123,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1194,Z2340,(R (R Z3234 u64 64) u191 191)⟩,⟨(R u71 Z363 71),(R u30 (R u26 Z1507 26) 30),(R u57 (R u50 Z2493 50) 57),Z3524⟩,⟨Z769,Z1753,(R u37 Z2716 37),Z3918⟩,⟨Z1011,(R u101 (R u71 Z1997 71) 101),Z2875,Z4010⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4149,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1215,Z2365,Z3295⟩,⟨Z451,Z1562,(R Z2616 u179 179),Z3635⟩,⟨(R (R Z806 u76 76) u79 79),(R (R Z1843 u44 44) u164 164),Z2768,(R Z3949 u76 76)⟩,⟨Z1058,Z2053,Z2909,Z4062⟩⟩,⟨⟨(R (R Z189 u67 67) u76 76),(R u57 (R u26 Z1245 26) 57),Z2382,Z3312⟩,⟨Z599,(R Z1603 u79 79),Z2653,Z3701⟩,⟨(R u26 Z878 26),(R u101 Z1890 101),(R Z2804 u114 114),Z3969⟩,⟨Z1115,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u122 (R u121 Z2978 121) 122),Z4081⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z1446 u76 76) u90 90),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3359⟩,⟨Z687,(R u37 (R u1 Z1666 1) 37),Z2680,Z3821⟩,⟨Z950,(R u101 Z1932 101),Z2836,Z3989⟩,⟨(R u71 Z1161 71),Z2260,(R u57 Z3118 57),Z4101⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4127,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1198,Z2344,Z3246⟩,⟨(R u71 Z367 71),(R u30 (R u26 Z1512 26) 30),(R u50 Z2548 50),Z3550⟩,⟨Z774,(R Z1763 u114 114),(R u101 Z2742 101),Z3931⟩,⟨Z1019,Z2022,(R (R Z2884 u64 64) u184 184),Z4015⟩⟩,⟨⟨⟨Z156,Z4158,Z156,Z156⟩,Z1221,Z2369,Z3299⟩,⟨Z455,(R Z1574 u27 27),Z2627,Z3645⟩,⟨(R u1 Z814 1),Z1866,(R u50 Z2772 50),(R Z3955 u76 76)⟩,⟨(R Z1075 u69 69),Z2057,(R u57 Z2920 57),Z4066⟩⟩,⟨⟨Z287,(R u30 (R u26 Z1294 26) 30),(R Z2404 u43 43),Z3316⟩,⟨(R (R (R Z647 u69 69) u73 73) u79 79),(R u30 Z1620 30),(R u50 Z2658 50),Z3746⟩,⟨(R u50 (R u26 Z884 26) 50),(R u101 Z1896 101),Z2808,Z3975⟩,⟨(R Z1127 u94 94),(R u122 Z2159 122),(R u57 Z3010 57),Z4085⟩⟩,⟨⟨(R u71 Z332 71),(R Z1473 u157 157),Z2469,Z3386⟩,⟨(R Z701 u94 94),(R u101 (R u65 Z1692 65) 101),Z2690,Z3866⟩,⟨(R Z966 u67 67),(R u101 Z1937 101),Z2843,Z3995⟩,⟨(R u71 Z1169 71),(R u37 Z2278 37),(R u30 Z3167 30),Z4105⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2296123 ok2296123)
