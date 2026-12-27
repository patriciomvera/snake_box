import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2478501 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 4228259887) (lf 53332555767837) (lf 3522861)) (node (lf 10537312403) (lf 105015777091735) (lf 15839568068) (lf 3219847)) (node (lf 8117288054694580748428) (lf 9371810785588751483038) (lf 132507192090855) (lf 8117288054694580748428)) (node (lf 55528357437477) (lf 6510223437) (lf 1153061709118554302) (lf 55528357437477))) (node (node (lf 24740957921293) (lf 35737416622125) (lf 123709890863261) (lf 3211591)) (node (lf 118209782161559) (lf 34638710399003) (lf 7047258153) (lf 105563585773596)) (node (lf 14966579355) (lf 1153027620231119024) (lf 132507192107217) (lf 14966579355)) (node (lf 127005875364007) (lf 14430134419) (lf 3187075) (lf 127005875364007))) (node (node (lf 1140957193) (lf 132503030849705) (lf 140202833862875) (lf 3359063)) (node (lf 1261025489527668744) (lf 35738221912093) (lf 68727060930661) (lf 1523770)) (node (lf 53330676293657) (lf 1753287) (lf 843831) (lf 53330676293657)) (node (lf 32438747504683) (lf 990910679573102740) (lf 3244303) (lf 32438747504683))) (node (node (lf 10134659219) (lf 1466531) (lf 123710025179345) (lf 3457381)) (node (lf 120409073868947) (lf 106115691405487) (lf 139104396091597) (lf 120409073868947)) (node (lf 123705863905425) (lf 6241755205) (lf 1711436585126035516) (lf 123705863905425)) (node (lf 59926672416811) (lf 14967087323) (lf 3326235) (lf 59926672416811)))) (node (node (node (lf 2483101701) (lf 7449600047) (lf 68725718556701) (lf 3391803)) (node (lf 14295441557) (lf 855784546461073558) (lf 61029808136231) (lf 3441021)) (node (lf 1302559) (lf 35738356260913) (lf 140203907735727) (lf 1302559)) (node (lf 30239321546787) (lf 7583965201) (lf 141304359002353) (lf 30239321546787))) (node (node (lf 9887797121270329483268) (lf 35737416605737) (lf 139103053717661) (lf 3457353)) (node (lf 819742003801809042) (lf 855786745484361882) (lf 1630363545496281130) (lf 123156577386536)) (node (lf 1318945) (lf 1153027619828400288) (lf 1153054011731837104) (lf 1318945)) (node (lf 1384489) (lf 51132995510293) (lf 3293443) (lf 1384489))) (node (node (lf 5436219409) (lf 132503030833321) (lf 140202699612319) (lf 3162463)) (node (lf 7969822190145161576596) (lf 1564735) (lf 68726792429645) (lf 1736788)) (node (lf 106113677910173) (lf 5436383241) (lf 16980599003) (lf 106113677910173)) (node (lf 10994736874783114616866) (lf 999917878962176198) (lf 3358995) (lf 10994736874783114616866))) (node (node (lf 14161240211) (lf 12282388627) (lf 9445746397716005191888) (lf 3457387)) (node (lf 1286173) (lf 106115691372703) (lf 139104127590573) (lf 1286173)) (node (lf 8264866511433774596240) (lf 14027432133) (lf 140754468946156) (lf 8264866511433774596240)) (node (lf 90673421184014633310388236) (lf 16846151899) (lf 3359011) (lf 90673421184014633310388236)))) (node (node (node (lf 1122313) (lf 16040468655) (lf 123709890977949) (lf 3350935)) (node (lf 17044108140563) (lf 106115288719513) (lf 15503769766) (lf 3383707)) (node (lf 4228112411) (lf 1441187619047702576) (lf 1144046262788374702) (lf 4228112411)) (node (lf 10847144912193109418018) (lf 132505178579089) (lf 141304358904001) (lf 10847144912193109418018))) (node (node (lf 253969) (lf 62126769446957) (lf 9298154428528259072156) (lf 3244363)) (node (lf 1253401) (lf 1126002723126591642) (lf 16040943787) (lf 139649252048936)) (node (lf 53330676293663) (lf 55531042086981) (lf 2056403) (lf 53330676293663)) (node (lf 10920940888539839889416) (lf 1531274456545656852) (lf 3514795) (lf 10920940888539839889416))) (node (node (lf 14026940553) (lf 106114751733905) (lf 1843297) (lf 3408225)) (node (lf 32437539397651) (lf 69823350956091) (lf 139104396091627) (lf 138552827412566)) (node (lf 123708011454623) (lf 181426532859980) (lf 17114816699) (lf 123708011454623)) (node (lf 102815948431523) (lf 123709622509781) (lf 3277079) (lf 102815948431523))) (node (node (lf 46730922074131) (lf 1507506) (lf 9445746396616225063072) (lf 3441009)) (node (lf 85837127663781805736280084) (lf 105015911309487) (lf 8855504637150434525356) (lf 85837127663781805736280084)) (node (lf 1306066984232058915) (lf 14832738501) (lf 2089087) (lf 1306066984232058915)) (node (lf 130303739125901) (lf 9224371956933029675162) (lf 3424553) (lf 130303739125901)))) (node (node (node (lf 2751668233) (lf 12819226791) (lf 123709890928845) (lf 3473729)) (node (lf 47830836387863) (lf 106115288604825) (lf 62129454243881) (lf 1245208)) (node (lf 12819112095) (lf 1441187618913386528) (lf 13577312605488510795824) (lf 12819112095)) (node (lf 127005338443943) (lf 14430150867) (lf 141304224555201) (lf 127005338443943))) (node (node (lf 1433745) (lf 62126769446929) (lf 12913288357932669026334) (lf 3424597)) (node (lf 10330320810210796666888) (lf 68723839311931) (lf 62129722712109) (lf 131953610063926)) (node (lf 53328528777233) (lf 14228750533) (lf 1040487) (lf 53328528777233)) (node (lf 101166412513416) (lf 990910679573217476) (lf 3195149) (lf 101166412513416))) (node (node (lf 7674638256168252833928) (lf 8855234388183685070992) (lf 1585320401323032608) (lf 3539297)) (node (lf 120407194837147) (lf 69823350956079) (lf 139104127639725) (lf 1966192)) (node (lf 106113677893777) (lf 15705260236) (lf 2072701) (lf 106113677893777)) (node (lf 129205167022243) (lf 119311374647448) (lf 3473689) (lf 129205167022243))) (node (node (lf 46731190509573) (lf 1507476) (lf 1603338648727093284) (lf 3539313)) (node (lf 121506572230805) (lf 140200551866527) (lf 62129856929895) (lf 121506572230805)) (node (lf 24741763391523) (lf 14832738445) (lf 140204578824383) (lf 24741763391523)) (node (lf 129753983303820) (lf 68725718605909) (lf 3195179) (lf 129753983303820))))) (node (node (node (node (lf 1335443) (lf 3154468903) (lf 68725987057741) (lf 3359031)) (node (lf 14295408787) (lf 855785096552530086) (lf 1876164) (lf 3375485)) (node (lf 990879889489084564) (lf 9371810785588483047582) (lf 140203907735787) (lf 990879889489084564)) (node (lf 55528088969221) (lf 62128917192781) (lf 1153061709118423230) (lf 55528088969221))) (node (node (lf 24740957888517) (lf 35737416622121) (lf 139103322218653) (lf 3342663)) (node (lf 100615985488019) (lf 1414164371881812010) (lf 7584161833) (lf 117658213859356)) (node (lf 12819095703) (lf 1153027620231119008) (lf 141303419363505) (lf 12819095703)) (node (lf 819750800968704162) (lf 14698569875) (lf 3195139) (lf 819750800968704162))) (node (node (lf 3288473609) (lf 132504104607919) (lf 140202833862871) (lf 3408215)) (node (lf 88520954929301) (lf 68723839311917) (lf 62129722662957) (lf 138550948364346)) (node (lf 53330676293649) (lf 1884359) (lf 712759) (lf 53330676293649)) (node (lf 32438613270563) (lf 1761367) (lf 3260687) (lf 32438613270563))) (node (node (lf 10403094675) (lf 1466515) (lf 123709890961617) (lf 3506533)) (node (lf 837756402579759250) (lf 106115691405471) (lf 139104396091565) (lf 837756402579759250)) (node (lf 123708011454617) (lf 5167947789) (lf 1711436585126035516) (lf 123708011454617)) (node (lf 59926672416781) (lf 16846135515) (lf 3391773) (lf 59926672416781)))) (node (node (node (lf 2483134469) (lf 11879702699) (lf 68725718491165) (lf 3440955)) (node (lf 14295474325) (lf 12953526455) (lf 15973802182) (lf 3473789)) (node (lf 2214846487) (lf 35738356260897) (lf 140203773485287) (lf 2214846487)) (node (lf 56627600613411) (lf 62128917192721) (lf 141304359002337) (lf 56627600613411))) (node (node (lf 95118293082253) (lf 26941055115281) (lf 139103053652125) (lf 3490121)) (node (lf 963857191877664914) (lf 1126004372998078634) (lf 16040960235) (lf 126455112319016)) (node (lf 35736342749213) (lf 1613893) (lf 9445818464107209818288) (lf 35736342749213)) (node (lf 10920688686960707141640) (lf 186923151433796) (lf 3326211) (lf 10920688686960707141640))) (node (node (lf 11879456909) (lf 106114751766673) (lf 140202699579551) (lf 3277151)) (node (lf 7969822190145161560200) (lf 35738356244535) (lf 68726792429613) (lf 139652204838996)) (node (lf 123705863954589) (lf 1477237857080344584) (lf 16980598971) (lf 123705863954589)) (node (lf 10994736881380318601250) (lf 999917878962176150) (lf 3391763) (lf 10994736881380318601250))) (node (node (lf 7748434236364146507923) (lf 12550824099) (lf 9445746397716005191840) (lf 3285391)) (node (lf 51129237069845) (lf 140200686117047) (lf 130307497500845) (lf 51129237069845)) (node (lf 1335331) (lf 14832771277) (lf 140754468946140) (lf 1335331)) (node (lf 90673421238059478307651596) (lf 14967070875) (lf 3211559) (lf 90673421238059478307651596)))) (node (node (node (lf 22541666164741) (lf 11745452199) (lf 139103053766869) (lf 3375425)) (node (lf 30238247673875) (lf 12953526441) (lf 130857387475110) (lf 100065759117336)) (node (lf 4228112407) (lf 1441187619047702560) (lf 1974385) (lf 4228112407)) (node (lf 100616656707747) (lf 132506252353681) (lf 141304358772929) (lf 100616656707747))) (node (node (lf 385041) (lf 62125695672337) (lf 1826911) (lf 3342667)) (node (lf 18143619768341) (lf 9224227823600260169882) (lf 1126030764565946538) (lf 1409068)) (node (lf 35736342732825) (lf 46734412128261) (lf 2056371) (lf 35736342732825)) (node (lf 10920940892388331929608) (lf 121510330785941) (lf 3522821) (lf 10920940892388331929608))) (node (node (lf 11879587985) (lf 132504104607913) (lf 12986944728738600452128) (lf 3440993)) (node (lf 50031738724379) (lf 35738356211759) (lf 132507057873069) (lf 1835104)) (node (lf 88521223381137) (lf 1794253) (lf 16846250171) (lf 88521223381137)) (node (lf 129204227498147) (lf 119311441764505) (lf 3375385) (lf 129204227498147))) (node (node (lf 15944596496389) (lf 12349489300) (lf 1876069) (lf 3457393)) (node (lf 85837127663781805736230924) (lf 105015911309471) (lf 9298240007368015970476) (lf 85837127663781805736230924)) (node (lf 11476983971) (lf 15906480325) (lf 141304358985919) (lf 11476983971)) (node (lf 96768634470540) (lf 1810525) (lf 3457321) (lf 96768634470540)))) (node (node (node (lf 10201727113) (lf 16040452263) (lf 139103322218709) (lf 3506497)) (node (lf 47832447000599) (lf 864792845495894168) (lf 7047274537) (lf 138548666662936)) (node (lf 14966595743) (lf 106115691389105) (lf 13577312605488242360368) (lf 14966595743)) (node (lf 127005875314855) (lf 14698586323) (lf 141303419248833) (lf 127005875314855))) (node (node (lf 1433759) (lf 97318524526761) (lf 12913288357932668993566) (lf 3473749)) (node (lf 1261025489527685140) (lf 33539064438813) (lf 68726792478821) (lf 1490998)) (node (lf 53330676293661) (lf 15302492357) (lf 1040471) (lf 53330676293661)) (node (lf 828759099802173576) (lf 990910679573217428) (lf 3326221) (lf 828759099802173576))) (node (node (lf 1543675923) (lf 8855301943827497287824) (lf 123710025212121) (lf 3375461)) (node (lf 102814874558611) (lf 69823350956063) (lf 139104396091621) (lf 138554572243056)) (node (lf 123705863938193) (lf 1679437) (lf 208915598770268) (lf 123705863938193)) (node (lf 1053937981860438178) (lf 123159866687640) (lf 3490073) (lf 1053937981860438178))) (node (node (lf 86321931657363) (lf 1499191) (lf 13134568226422339960868) (lf 3252619)) (node (lf 88521223348365) (lf 140200551833775) (lf 62129856929839) (lf 88521223348365)) (node (lf 55528088969251) (lf 15906480269) (lf 140204578693311) (lf 55528088969251)) (node (lf 129754184654988) (lf 68725718605853) (lf 3309867) (lf 129754184654988))))) (node (node (node (node (lf 1327250) (lf 4228243499) (lf 68725987057693) (lf 3408183)) (node (lf 10537345173) (lf 855785096552530070) (lf 15839568068) (lf 3391869)) (node (lf 990879889489084556) (lf 9371806279240076607646) (lf 140203907735783) (lf 990879889489084556)) (node (lf 55528357404677) (lf 7584096337) (lf 1153061708313116862) (lf 55528357404677))) (node (node (lf 42334217805837) (lf 62125695688745) (lf 139103053717709) (lf 3375433)) (node (lf 118209782145171) (lf 1414164371881811994) (lf 1925227) (lf 1277980)) (node (lf 14966579351) (lf 1153027620231053472) (lf 132507057660081) (lf 14966579351)) (node (lf 1035923583082487970) (lf 981902380739747986) (lf 3227907) (lf 1035923583082487970))) (node (node (lf 3288604689) (lf 106114751766697) (lf 140202833862815) (lf 3539287)) (node (lf 88520954912905) (lf 68723839311901) (lf 68727060930637) (lf 125357211287616)) (node (lf 87046200935750735069642768) (lf 7047094343) (lf 17114833147) (lf 87046200935750735069642768)) (node (lf 58827831877675) (lf 1540282755446259734) (lf 3293455) (lf 58827831877675))) (node (node (lf 14161191059) (lf 12550856883) (lf 141302345474265) (lf 3539301)) (node (lf 981871590655615122) (lf 140200686117051) (lf 132507057627309) (lf 981871590655615122)) (node (lf 123708011454609) (lf 7315628109) (lf 141304224768237) (lf 123708011454609)) (node (lf 90671650296583557193433100) (lf 14832853147) (lf 3522845) (lf 90671650296583557193433100)))) (node (node (node (lf 4630618117) (lf 11879702695) (lf 123709890978005) (lf 3277119)) (node (lf 954848893111279762) (lf 12416639145) (lf 15973802150) (lf 3506557)) (node (lf 4228128799) (lf 35738356162593) (lf 140203773452463) (lf 4228128799)) (node (lf 30239724216359) (lf 132506252353741) (lf 141304359002305) (lf 30239724216359))) (node (node (lf 112710479126669) (lf 62125695672361) (lf 9298167940976811344076) (lf 3162443)) (node (lf 963870386419859607) (lf 1126004372998078618) (lf 16846266603) (lf 131952670539816)) (node (lf 35736342749209) (lf 6778691653) (lf 1153054011731607728) (lf 35736342749209)) (node (lf 10920940892388331929636) (lf 186923151433748) (lf 3350935) (lf 10920940892388331929636))) (node (node (lf 10805715081) (lf 132504104607917) (lf 1008928926708973726) (lf 3318163)) (node (lf 1269787) (lf 35738356244527) (lf 68726792233005) (lf 131955757547606)) (node (lf 106113677910169) (lf 1477237857751449608) (lf 17114816747) (lf 106113677910169)) (node (lf 96218878664867) (lf 972895731106496662) (lf 3211543) (lf 96218878664867))) (node (node (lf 1220629) (lf 12550824083) (lf 9445746397716005126304) (lf 3342703)) (node (lf 51129505521685) (lf 140200686117039) (lf 139104127393965) (lf 51129505521685)) (node (lf 2617548835) (lf 15906513101) (lf 139105000063196) (lf 2617548835)) (node (lf 90673421238057828838834188) (lf 14698569883) (lf 3227943) (lf 90673421238057828838834188)))) (node (node (node (lf 1677795333) (lf 12819226795) (lf 121510733455517) (lf 3408193)) (node (lf 47830433718291) (lf 12953526425) (lf 7047274597) (lf 105563317338136)) (node (lf 6375858207) (lf 11806208975238779502624) (lf 13577312605488510992432) (lf 6375858207)) (node (lf 127004935774371) (lf 123159329734800) (lf 141304224686305) (lf 127004935774371))) (node (node (lf 148437157003280) (lf 35737416572945) (lf 53332690034775) (lf 3375445)) (node (lf 18143619768329) (lf 35738222026797) (lf 1941613) (lf 116560447045686)) (node (lf 53328528777241) (lf 55531042021381) (lf 1728691) (lf 53328528777241)) (node (lf 10920940892388331913224) (lf 119311307415701) (lf 3547567) (lf 10920940892388331913224))) (node (node (lf 14027071633) (lf 132503030800529) (lf 1585320401457348640) (lf 3490145)) (node (lf 10404368998033204142098) (lf 35738356211743) (lf 139104127639781) (lf 1867876)) (node (lf 106113677893785) (lf 1925325) (lf 16846119099) (lf 106113677893785)) (node (lf 129205167038635) (lf 123709622509721) (lf 3408153) (lf 129205167038635))) (node (node (lf 46731190542357) (lf 12349489300) (lf 1603340847951945796) (lf 3482023)) (node (lf 88521223397525) (lf 140200551866551) (lf 9298226494919463764140) (lf 88521223397525)) (node (lf 12013854883) (lf 13758931085) (lf 141304358887615) (lf 12013854883)) (node (lf 129754184655018) (lf 53332555817045) (lf 3506473) (lf 129754184655018)))) (node (node (node (lf 11275534473) (lf 16040583343) (lf 123709890928797) (lf 3522881)) (node (lf 10256777044239291965458) (lf 1531963) (lf 7584161893) (lf 139648178307096)) (node (lf 10671579287) (lf 106115691389089) (lf 13577312604388730732592) (lf 10671579287)) (node (lf 127005338427555) (lf 14295916691) (lf 1157564758318907584) (lf 127005338427555))) (node (node (lf 11678236816) (lf 106114751783085) (lf 12913288357382577635358) (lf 3490133)) (node (lf 1261021641035644936) (lf 68723570860077) (lf 59930565189677) (lf 139650191573046)) (node (lf 35736342700049) (lf 1630279) (lf 1040439) (lf 35736342700049)) (node (lf 101166882300040) (lf 972894631594852500) (lf 3162383) (lf 101166882300040))) (node (node (lf 1812127763) (lf 1499315) (lf 123710025212113) (lf 3391845)) (node (lf 120407060603027) (lf 69823216705591) (lf 132507057823949) (lf 2064508)) (node (lf 123708011454621) (lf 6241787981) (lf 208915598770236) (lf 123708011454621)) (node (lf 1053944579064422562) (lf 1794139) (lf 3522841) (lf 1053944579064422562))) (node (node (lf 10268876947) (lf 4228309015) (lf 15839568068) (lf 3449251)) (node (lf 121506572181645) (lf 140200551833759) (lf 62129856897071) (lf 121506572181645)) (node (lf 55528357404707) (lf 8707854109071898083468) (lf 140203773386943) (lf 55528357404707)) (node (lf 1433647) (lf 53332555767885) (lf 3391789) (lf 1433647))))) (node (node (node (node (lf 872488965) (lf 4228243495) (lf 68725718556749) (lf 3359035)) (node (lf 117108525703317) (lf 828762948696850582) (lf 1892455) (lf 3416479)) (node (lf 990879889489035404) (lf 1581121) (lf 132507192058031) (lf 990879889489035404)) (node (lf 1368103) (lf 6510223377) (lf 1148555359906676926) (lf 1368103))) (node (node (lf 9887797112474236461060) (lf 62126769446959) (lf 121510330736797) (lf 3424585)) (node (lf 118209782210711) (lf 1414164371814563866) (lf 7315742763) (lf 105564391079976)) (node (lf 14966841503) (lf 9445602264933327044768) (lf 1153054011731837136) (lf 14966841503)) (node (lf 1035927981531660455) (lf 1744981) (lf 3252619) (lf 1035927981531660455))) (node (node (lf 5436088337) (lf 97318390276241) (lf 140202699612375) (lf 3490139)) (node (lf 7969714099905612644488) (lf 68723570745373) (lf 68727060930605) (lf 1572928)) (node (lf 88521357631641) (lf 7047094341) (lf 16980599019) (lf 88521357631641)) (node (lf 58827831894059) (lf 122609976631447) (lf 3326223) (lf 58827831894059))) (node (node (lf 10403111059) (lf 12282388643) (lf 123709890896033) (lf 3359083)) (node (lf 981886983952621714) (lf 106115691372719) (lf 139104127590605) (lf 981886983952621714)) (node (lf 7084274890716363292816) (lf 7315496973) (lf 1153060609606910172) (lf 7084274890716363292816)) (node (lf 90673421238059478307651620) (lf 14967070931) (lf 3178785) (lf 90673421238059478307651620)))) (node (node (node (lf 78582687194285503361908741) (lf 12819243183) (lf 139103322218715) (lf 3326271)) (node (lf 1237015) (lf 12416639129) (lf 130857387475110) (lf 3539325)) (node (lf 2080595991) (lf 11806208975238779502624) (lf 1080995317913796782) (lf 2080595991)) (node (lf 56628540153895) (lf 123709085556881) (lf 141304358904033) (lf 56628540153895))) (node (node (lf 112711552966797) (lf 35737416605713) (lf 8265136760400524181660) (lf 3195211)) (node (lf 963870386419851410) (lf 1126004372998013082) (lf 15906726059) (lf 1376296)) (node (lf 53328528793625) (lf 6778560517) (lf 1153054011597390000) (lf 53328528793625)) (node (lf 89464347790445215167578120) (lf 186922681532436) (lf 3416479) (lf 89464347790445215167578120))) (node (node (lf 11879456905) (lf 132503030833297) (lf 1144037465621479582) (lf 3342687)) (node (lf 32437673631771) (lf 35738356244511) (lf 132507057873125) (lf 1753174)) (node (lf 123705863954585) (lf 1477237857751433224) (lf 17114816731) (lf 123705863954585)) (node (lf 102816082665643) (lf 999917328870719638) (lf 3227927) (lf 102816082665643))) (node (node (lf 15944596496403) (lf 12416606357) (lf 9445746397715736690848) (lf 3408241)) (node (lf 51129237020685) (lf 140200686117023) (lf 9298240007368016167116) (lf 51129237020685)) (node (lf 2886000675) (lf 14027432077) (lf 140754468831452) (lf 2886000675)) (node (lf 90673421238059478307602444) (lf 16846119067) (lf 3408169) (lf 90673421238059478307602444)))) (node (node (node (lf 22541666230281) (lf 16040452267) (lf 139103053766813) (lf 3440961)) (node (lf 30238650343447) (lf 12416524441) (lf 57731273498665) (lf 125354526933016)) (node (lf 10805829783) (lf 1441187619047604256) (lf 111225344864161882050265136) (lf 10805829783)) (node (lf 100617059377319) (lf 131955422757008) (lf 141304224686273) (lf 100617059377319))) (node (node (lf 1302673) (lf 62126769446953) (lf 53332690001951) (lf 3391829)) (node (lf 10330320810210796666888) (lf 35738222026781) (lf 68727060930667) (lf 123157516910646)) (node (lf 35736342732817) (lf 125908377247941) (lf 16778936498) (lf 35736342732817)) (node (lf 101166882300070) (lf 121510330671253) (lf 3178765) (lf 101166882300070))) (node (node (lf 14027202705) (lf 132504104607889) (lf 12986944728738600452128) (lf 3514795)) (node (lf 102815008792731) (lf 69823350956087) (lf 130307900350637) (lf 1884262)) (node (lf 123705863938201) (lf 1925339) (lf 9372081034554964132026) (lf 123705863938201)) (node (lf 102816082649251) (lf 123709622493337) (lf 3424537) (lf 102816082649251))) (node (node (lf 46730922074117) (lf 1458324) (lf 1603340847951945764) (lf 3506545)) (node (lf 86322065875085) (lf 140200551866543) (lf 1957999) (lf 86322065875085)) (node (lf 97867944738979) (lf 15906611405) (lf 140204578824415) (lf 97867944738979)) (node (lf 1062946280693907596) (lf 68725987057755) (lf 3522857) (lf 1062946280693907596)))) (node (node (node (lf 1155085) (lf 1450033) (lf 139103322218701) (lf 3547567)) (node (lf 100615985504407) (lf 34638710399019) (lf 62129454227497) (lf 100066027552796)) (node (lf 12819095707) (lf 141300197695649) (lf 141303419363565) (lf 12819095707)) (node (lf 127005875298467) (lf 14698602707) (lf 1157563658807279808) (lf 127005875298467))) (node (node (lf 1187857) (lf 132503030849709) (lf 123710025195735) (lf 3539285)) (node (lf 1261025489527685128) (lf 68723570860061) (lf 68726792478765) (lf 117660227125306)) (node (lf 53328528744465) (lf 179227241136199) (lf 843863) (lf 53328528744465)) (node (lf 1400875) (lf 990909030104334484) (lf 3211535) (lf 1400875))) (node (node (lf 1234000593027235859) (lf 1532083) (lf 123710025212065) (lf 3424613)) (node (lf 120409073885339) (lf 96114251522628260181950494) (lf 132507057823917) (lf 2080894)) (node (lf 106113677861009) (lf 5436448781) (lf 208915598639164) (lf 106113677861009)) (node (lf 1417261) (lf 1558297154291458074) (lf 3195163) (lf 1417261))) (node (node (lf 117108257235091) (lf 1396149973036613654) (lf 1933541) (lf 3187075)) (node (lf 720662262378037388) (lf 7084410014100092207262) (lf 13503584177088541540398) (lf 720662262378037388)) (node (lf 24741763391493) (lf 1712209) (lf 1153061709118554334) (lf 24741763391493)) (node (lf 3288719403) (lf 68725987057749) (lf 3440941) (lf 3288719403))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf2370c32d0755 0x16aa0a5c15b0296 0x11fa0adc0010b5a 0x19ec31845ab896a) (w 0x1b8e00083510b4a 0xeb4372c06d04ed 0x1ba626d847e8dcf 0x1854375c6870c6d)) (q (w 0x104c21283588ddb 0x18762da861c884b 0x1982377c39f079d 0x169c2d246f18cea) (w 0x1a042df45a58002 0x169e00080350b46 0x180a379c67d0c2d 0x97429b46038d22))) (q (q (w 0x1bde02681bc8deb 0x9d237cc2930641 0x1bee12e828f0112 0x1a1237ec39308d9) (w 0x1c0630a86ff8d0e 0x1852381c3130abe 0x1c0418947058d0e 0x1c260a087028e0f)) (q (w 0x18f2385c21f0a5d 0x50418945b18b62 0x1c3626f847e8c7b 0xeba376c6ed0759) (w 0x784188470f8656 0x11520f0c2a30aba 0x16b42e34711880a 0x171e31185ad806a)))) (q (q (q (w 0x157a311c08b04ed 0xe741dd47138812 0x1a1c2ea407f80fe 0x1c5e1cc83c88e2b) (w 0x2a238cc1330631 0x14da38dc11d00ce 0x974138471d8a96 0x98c04182728e3f)) (q (w 0x1c8e37f866e8e43 0x1a14392c6870ca1 0x1952393c4550d0b 0x1ca630d86558cae) (w 0x15a2395c7010631 0x10741dd472d8a8a 0x1cc626b847e8e5f 0xa0c14381230155))) (q (q (w 0x16fc340862e8e67 0x9c239ac03506a2 0x151c29b473784c2 0x1cee13082768e73) (w 0x1a9a39ec2970d5d 0x197a39fc295052e 0x97c138465f8cfa 0x1c1638285e28e83)) (q (w 0x15a22fcc6810bf1 0x1c9431b474389d2 0x19f42ff472588b2 0x1d1e03e82728e8b) (w 0x1a1c2fe474984c6 0x173434085de8bfb 0x177e22183ca8b9b 0x15a23a5c5470849))))) (q (q (q (q (w 0x1a1c32e474d89c6 0x147423d866f0e9f 0x17962da85e48ea3 0x83e10781190079) (w 0x18ea3a9c6570d19 0xf23aac6610cea 0x19d434542e385c6 0x1d66265855c8eaf)) (q (w 0x159a3adc5050b01 0xdc42b3475d8a8a 0xbf4142475f86e6 0x178e34385e28ec3) (w 0x11fa382c70501e5 0x9040dd476389d2 0x1d960e881f48377 0x1d9e2a3854906b1))) (q (q (w 0xf23a2c7450c71 0xb84171423b8476 0xb8e0e882b085c3 0x162c3b4c4430b05) (w 0xbdc17c803c8ed7 0x16bc31b83ae8edb 0x1dbe17882aa8b5f 0x1dba317c62f06a1)) (q (w 0xbcc156476f839e 0x1dbe3b7803d01ae 0x1a2431cc67d0c71 0x4841f5844e8ee3) (w 0x113e1c5851c8243 0x18b41a847738472 0x84401e462d8b42 0x90c01e477580a6)))) (q (q (q (w 0x15143ad424384ae 0x906120803c8eb7 0x18323bbc5010915 0xd416f85c30cd6) (w 0x179c00c81448c1b 0x81c01a85bd0b42 0x11e02381ad036a 0x51603183e501c9)) (q (w 0x15722d0c6910c81 0x19060a085e78e56 0xaa42aa811d01c9 0x63c0d647798556) (w 0x197423b477b892e 0x1df638083108cbb 0x131c3bfc2cb0aba 0x1bcc2eb47818462))) (q (q (w 0x1e1632b85da8f07 0x7723c3c11d01cd 0x7ea3c4c21302e6 0xad4188478b805e) (w 0x1e3e0bf81b48f1b 0x11fa3c8c1930505 0x94c297479389ce 0x33409481048f2b)) (q (w 0x1e6600c80c08f2f 0x284142479b826a 0x1e7619683b08143 0x1e723cfc32d075d) (w 0x19c3c347a18802 0x1e8e0a080ba8f0f 0x1e96196849d08f5 0x17ba1bcc37903f5)))))) (q (q (q (q (q (w 0x1c5431b47a78e9e 0x17cc33a85d88c6f 0x1c5609983128be7 0x1c52318c63106a1) (w 0x2941434715856e 0x1eae1c284588f53 0x17c23d6c5450dbd 0x1ebe18b86f38de6)) (q (w 0x1e4c3b347b1836a 0x1e6e03a879a8f27 0x17c23d9c3750909 0x1bcc0da45f18cfa) (w 0xdb41b5856e8de7 0x1ede0cd82828f6b 0xd23dcc02f03f1 0x16d42ee45bf8b7e))) (q (q (w 0x175e33e85d68b6b 0x176a2eec4c10ab9 0x1d5c33045db8ea6 0x1d4e1da84828cc3) (w 0x1d5e125823d0079 0x1472399c1930e65 0xeb23ddc55d0e46 0x1efe2b087bd8ee2)) (q (w 0x1dfa3e0c32d08e9 0x24c2d3477f8572 0xffc1d64097812e 0x1f1632984588f87) (w 0xfc23e3c53504ed 0x12d42b647c98826 0x1976343865c8f97 0x125c3bd87a708ed)))) (q (q (q (w 0x2fc3c183188ef7 0x1f3e12f82768f9b 0x9e21a8c63306a1 0x10142af46338526) (w 0xf041cc83da8fa3 0x31400d43db877e 0x1414245404d809a 0x1f4e04d80bc818b)) (q (w 0x7ca3eac1d102ed 0x12c40ed47d783a2 0x1f66282848c83b7 0xf23edc3850a39) (w 0x14aa3eec2fb05fa 0x10c23efc50309a6 0xac07f443181d2 0xf8c1f282ac8fc3))) (q (q (w 0x1f961bb842c8fc7 0xaa615785330551 0x14da157c66b0b85 0xddc295417582ea) (w 0x140c2c0436b86d6 0x154c0ea82aa8b87 0x1ef42af466b84ca 0x1fa622185868fcf)) (q (w 0x1fae1f183e10b05 0xaaa3f6c1d302ed 0x74415547ef8aa6 0x93c11f803c8fe3) (w 0x93e0528284847f 0x181a107c053041d 0x63c0d846078d22 0x1fd6196834a8fe7))))) (q (q (q (q (w 0xd22d1c5a30001 0x3e40a242af855e 0x76e10b81da828b 0x1e023e4c39b0f91) (w 0x9943b747818586 0x62d480008edf 0xd2007c5b3001d 0x16f401a45a98b82)) (q (w 0xd62e280348b67 0x17a2dec5cb00bd 0x17a40b8405f8b92 0xf7e32383de82e3) (w 0x12a22e0c6690951 0x1a4402f44a98cce 0x5c6348817080bf 0x18a2254c6910951))) (q (q (w 0x19d433945c58cea 0x170633a85c08b93 0xf7a2e5c6570c55 0x1a1c30443df8cae) (w 0x16f634385bc8bd3 0x1802304c67d0c4d 0x187c2fb46018c3e 0x3e30f800e8bef)) (q (w 0x16ca30fc67f0c91 0x1a042dc45b38cfe 0x168e34085a28b73 0x173a313c6810c5d) (w 0x19ec2f645cf8cf6 0x632680008bdb 0x16ea01ac64d0069 0x18442f045bb8c22)))) (q (q (q (w 0x183e308860e8bc3 0x11a308c5490f91 0x3840024047821a 0x38413682b081c3) (w 0xefa086c555000a 0x9ac15845358a6a 0xf942aa810d0c53 0xf406b82a8821b)) (q (w 0x18ae11e824b05c2 0x99417a85510555 0xddc1b983be8c5f 0x9b413580048c8f) (w 0x19362aa83f08c93 0x195e0e887ef06b1 0x199e11384b70e69 0xa8a334c5310775))) (q (q (w 0x6040da46738382 0x19ee0e182a28ceb 0x120c23f83730671 0x19fe29e86de8cfb) (w 0xcfa340c2310a39 0x17c433845c78b8e 0x1472348c51d0d0f 0x175c3e247c9845a)) (q (w 0x14f43d647c5870a 0x60423b47f78ad6 0x1fee0e085a68ff3 0x19fa3fec7ad0ad5) (w 0x14f4365467f8b1a 0x185c2eb87988d97 0x1d409987150fff 0x1b0435282cb1003))))))) (q (q (q (q (q (q (w 0xd62401c6c90d32 0x15bc2a3854909da 0x1f143cd48058ad6 0x1e323e2c1350802) (w 0x17a430a478d8452 0x20261308536900f 0x1e641a783a908b1 0x50400c84a3070a)) (q (w 0x41404080e68753 0x17ec0e4480b820e 0x12843fa40018002 0x203619e80190feb) (w 0x1e92407c2610009 0x20400248118986 0x205639b82791027 0x9ec183829b1006))) (q (q (w 0x13b426c83589007 0x20662998276902f 0x86115802103dd 0x1202fc09300bd) (w 0x1cec081835901ba 0x14da06ec4ed09b2 0x1e2c1ac422b873e 0x6425181b49037)) (q (w 0x5c09f80c0903b 0x19fe33f86c6827f 0x15aa40fc4e30add 0x134427083590a92) (w 0x19fc3fb48218ade 0x11b233fc6dd1006 0x13dc28a47f786fe 0xfd41fe83509007)))) (q (q (q (w 0x208e108850e87eb 0x8b426183850ea1 0x200e2e488028ea3 0x185c30485d70751) (w 0x19da1d4c61b0caa 0xea418b46778caa 0x2aa412c2370282 0x1bac3ce482780c2)) (q (w 0x199423c48298baa 0x1004414879a9057 0xb6c2d4482980ea 0x23c144482d85b2) (w 0xb4438a482f830e 0x39c082808c9063 0x77412d8003006e 0xdd40fc81fb0416))) (q (q (w 0x151c2a4848506b2 0x77627482770ada 0x1b7c419c58b0da5 0xc641688141106b) (w 0x207241bc2b50f1a 0x8dc41b86170be2 0x5dc0df81ea9073 0x234082819f003e)) (q (w 0xd6403283ed000a 0x12d42b284d50a6e 0x9dc241847f06e6 0x2440ad406584ba) (w 0x13e41ee83510b5a 0x14541ac838309fa 0x13543b987a30a3a 0x15b436984b509ce))))) (q (q (q (q (w 0x14e436f87ad0b16 0x1b403286d70932 0x18542fe825d04ee 0x18642e486170bae) (w 0x5e411b82b5106e 0x19634c883902fe 0x2462a384d50ad9 0x1b040ee80650d65)) (q (w 0x196289830704ba 0x14dc0f883ed0209 0xd64409819f02ee 0x15b426c84ed01ba) (w 0x47c14440dd84ba 0x2043c380e7033e 0xbc08381051026 0x3742a3854906b2))) (q (q (w 0x122428a40dd84ba 0x172c33781b30696 0x1994331874f0bee 0x127c00c832d08ea) (w 0x8dc34c856d096a 0x5fe36a86d70d92 0xee01d803704b5 0x41404080e71036)) (q (w 0x15941ac802f020e 0x5fa0eec5470a92 0x144c0ee806501ba 0x14ec36740dd860e) (w 0x1d43ff831882ff 0x37435282b70266 0x8dc34c86c10d92 0x77632e861481bb)))) (q (q (q (w 0x1acc41b84c30302 0x19436a849f01ba 0x1a6435d86c1046e 0x47c0b9828880cb) (w 0x2043c380e70f72 0xbc08381051026 0x151c2a4835904ba 0xdfc1be40dd8ada)) (q (w 0xec422c801f0656 0x178c375865501e6 0x100438a86150c36 0x37435282b700ea) (w 0x15b42a3854906b2 0x3760a086c109c6 0x1344270822b06b1 0x204c13b41f18ada))) (q (q (w 0x67c40684908697 0x13f629c86d68913 0x11fc36a834b0912 0x1e6c35281f10aca) (w 0x175c304853b0d9e 0x1acc11488370c2e 0x1b4c36f82d101ba 0x19436c85950b12)) (q (w 0x97436086990d92 0xa2c13840658d76 0x1940f8c6c701bb 0x1e32032c6bb04ba) (w 0x60424f82d103ba 0x139c35986d503e2 0x9742b78805096a 0x15241ac87ad0d76)))))) (q (q (q (q (q (w 0x1b04032856b0a8e 0x7c6168880083bb 0x208436c434b8d4a 0x19633f806503ba) (w 0xc620eec4a30fb5 0xea611b81410752 0x1b72174c2e90485 0x14e4355406580ca)) (q (w 0x14ee13182768913 0x168a032c0650d5d 0x15b22b2c3af066a 0xb34188465d89d2) (w 0xb3c189467f8446 0x97406e46ab825a 0xeb41b083ae81bb 0x9e412e829a86c3))) (q (q (w 0xa2c139479b84ee 0x1e32400c25d0fff 0x13ec318478d85a2 0x13ee2d185a50b7e) (w 0xc4a406c06d0f35 0x64240dc2b70276 0x4f4060483782da 0x5ec23b4839802e)) (q (w 0x20f61c6846c9077 0x203a41fc4db0acd 0x210613b880f84c6 0x6ca417c82f0365) (w 0x5b40d948438322 0x20bc05f416d836a 0x211e09e85a8908b 0xc8a3c7c0130f1d)))) (q (q (q (w 0x1c3a174c32905d2 0x212e242884980da 0xa920e6c1cd02ed 0x4f418c484d821e) (w 0x60c23c484f846a 0xc4223cc74f066a 0xc62428c22305b2 0x215611488538282)) (q (w 0x215e281854d0afd 0xd3242cc2bf0e25 0xac083433f867e 0x216e1958482869b) (w 0xeaa320c2290c81 0x157242ec6890c72 0x218637f885f8b56 0x218e34486390761))) (q (q (w 0x1d420487bd10b1 0x216637f855e8f7b 0xe8c432c2630a6d 0x1c261ff87088747) (w 0x1c62433c65f08e9 0x171431d4719846e 0x21a612e82748b8b 0x157a435c08104ed)) (q (w 0x21b61fc885d90ba 0x21be03a81330f31 0x129c06a85e106a1 0x1742f0c2a3054a) (w 0x128423a4871854a 0x18dc05e4873865a 0x132c3fc4875875e 0x21e6126832890ef))))) (q (q (q (q (w 0x157c34486390dc1 0x1a2c2ae46e187fe 0x21ee43b84cb0de2 0x145243ec5d70ca5) (w 0x202a43fc55d0e46 0x1cac2b148818096 0x163c17a85c28e57 0x110c38b45c38aa6)) (q (w 0x8b4261877a9107 0x2542d348858302 0x9a400245a78132 0x12f43fc488784ce) (w 0x4c03980c0897b 0x222e19d83b89113 0x16fa054c1170151 0x3cc08880290b72))) (q (q (w 0x954120411181e2 0x9b406d82ac8483 0x1fc613587f084ab 0x12843ce875508f5) (w 0x86c2c0479d865a 0x1c042ae488d8432 0x22462e48618911f 0xc62449c1310625)) (q (w 0xdc419d46f38de6 0x8dc40e48958776 0x116433b851c912f 0x98414687328cef) (w 0x22661cc85368e67 0x10041c2813b0ced 0xeb431b80ba8cef 0x17dc40e46378266)))) (q (q (q (w 0xe9c33e489b8cca 0x227e2a38568913b 0xc5a450c2510651 0xe2c22c48a38282) (w 0x229e2618514914b 0xee2446c88d05fd 0x16dc01348a98732 0x139c19c48ab8b66)) (q (w 0x124a456c48308fe 0xb0c18844938a0a 0x1a163428562915f 0x1c422e2c5c5069d) (w 0x1e0c05f4711826a 0x1c9c2af48b18626 0x199e333855c8e4f 0x1cd2459c4b70ab9))) (q (q (w 0xc6221ac437086a 0xeaa21bc2350286 0x1dc2d148b58dd6 0x22e605e88b780e2) (w 0x1cba45dc74f08e9 0x8640d1472f8116 0x22fe1ff8454917b 0x1f0a460c5c90bb1)) (q (w 0xffc2af48c38dd6 0x1572463c6ff118b 0xdfc29648c9897e 0x15fc09385809197) (w 0x163c2bf48cd8a0a 0x13842b648cf8886 0x16243ad48d18856 0xf2622183c88eb7)))))))) (q (q (q (q (q (q (q (w 0x115402481150b51 0x157a469c20108b2 0x12ec2ae43fb87f6 0x235e15d82a491ab) (w 0x1d1e13182950e8d 0x8aa1bdc37b0f65 0x8640bb47b38a9e 0x13441ac4219842a)) (q (w 0xd6246dc4e111b3 0x222a46ec4d509ce 0x222e1cc83d10836 0x1ea246fc25f0559) (w 0x13c0dc47a984d2 0x153c2c148e1836e 0x71c2d448e38882 0x47405541c78c62))) (q (q (w 0x18c60a087988157 0x1205cc5db0171 0x239e1dd88e58106 0x15aa474c2c30eb1) (w 0x205434f48eb87e6 0x237e2a588de91db 0x1efa424c8490905 0x2aa477c0750812)) (q (w 0x131c2ae406780ce 0x23c60cd82868157 0x11623c8c2670f21 0x4d420286858d0a) (w 0xef644a83bc91e7 0x1a1244ac6610ac5 0x1f02342c4050276 0x10441f848f5912a)))) (q (q (q (w 0x23ce1c288f291ef 0x6da028c0510379 0x48c14141b78436 0x6c0dc421b850e) (w 0xe1c0a184588373 0xe8405283ce850f 0x6e647081b8870f 0x1bfc2b148f98326)) (q (w 0x23f603a87a091f7 0x1c9609a84010e4a 0xa0a2e2c5c50755 0x65e132819705e2) (w 0x11da47fc6ff0ab5 0xe643674901892a 0xda41cb49038d92 0x241626c856886d3))) (q (q (w 0x18da483c4cf08fd 0x8dc0d646378812 0x36c00249098932 0x70c153490b8206) (w 0x243e2cb881e921b 0x21aa488c4db08f9 0x12543e0486b84c6 0x245615f87d09227)) (q (w 0x19232bc26b0cad 0xc39949178352 0x1a1616286848e67 0x199a3a8c4a30ea1) (w 0x1c402f46678472 0x1d460c0875080bf 0x193231bc0750c6d 0x1404259464d81be))))) (q (q (q (q (w 0xeba48cc1d509a6 0x6ca48dc63f0dca 0x128433a47af8f5e 0x1f5613587d48ceb) (w 0x160c48ec5510d81 0x1e9248fc2c90596 0xe2419f49218f4e 0x22dc04d80970c42)) (q (w 0x182406080bf00ee 0x63c0c681890bae 0x6418b87af0c2e 0xc020c4c4a3046e) (w 0x86c1418177042a 0x13241fb8734842b 0xc0646a855d0abe 0x27219fc49710f5))) (q (q (w 0x2722e8c2af0ba2 0x97c311462180b6 0x248e13082728f5f 0x2362492c4d10ad1) (w 0x15ac2b488d1082e 0x1fbe25787ee924f 0x24a62aa80df0559 0x156c34486390f85)) (q (w 0x18a62a986288f87 0x23d2495c4b50f7d 0x14d413b48f58996 0x7600e80588a6b) (w 0xf3e2988343079d 0xdb6296836d0a51 0x1d420fbc02f03ed 0x108c3fe4751865a)))) (q (q (q (w 0x24b603883ac8ffb 0x37c2aa864905c5 0x13a42a4856c85c7 0x24be12f82728c93) (w 0x1b7c369858f0db1 0x15a41bb856a9263 0x24d6260847a9267 0xc0a49bc4eb06b1)) (q (w 0x154c08f876f0432 0xd64170876d0c52 0xb8c135802f0056 0x135c49b476f83a2) (w 0x1ac249bc1f909af 0x130436e44898912 0x8ea49cc6d50db2 0x1f5211dc7d7048e))) (q (q (w 0x1dbc32b4247832a 0x188a3b7c2e3005e 0x18ac0f947d584d6 0x7e249dc1d10ede) (w 0x144249ec1d10ede 0xddc08242118422 0x24f440b86dc8a23 0x67c0bb493d85c6)) (q (w 0x1b5249fc26b03a2 0xb8c0e8876f126e 0x246c2fb81b2926f 0x21434e832d0032) (w 0x1b2c11b849f0a7a 0x6cc2f980bc8d3b 0x16bc2f745f38032 0x1a4c00c832d0366)))))) (q (q (q (q (q (w 0x1b434e86b5010a 0x14c0bb8107030e 0xddc0f98237093e 0xe401b83030cae) (w 0x24dc49f893b04d6 0xb8c0e8876f0faa 0x5dc106825a8073 0x9ac01c825b83e6)) (q (w 0x24ec123876f03a2 0xc0e49f86ba8073 0x127c0c183351269 0x145423c84fa8307) (w 0x42c04986710bde 0x17cc0c488670366 0x127c04286990032 0x41c036832d046e))) (q (q (w 0x5ac1f9840707f2 0x24e0c3803f0982 0x1a6445188ff0c29 0x1b4c3f28107010a) (w 0x2d40d9410b8ab2 0x18142f7831704fe 0x21434c88ff0c2a 0x116c232857e816b)) (q (w 0x18143a787c08313 0x624063808f04fe 0xa6c1bb83590956 0x42c05a8279020e) (w 0x154418186c90126 0x14c0278039030e 0x7cc0fc817704b6 0xb8c0e8876f04d6)))) (q (q (q (w 0x24fc49d82470faa 0x130411b849f0a26 0x195c164893d126e 0x13f436f403985c6) (w 0x8640d3804f8c5e 0x195c0e8826b02ee 0x74431480d70476 0xe417183590ede)) (q (w 0x18a406b823b0d5e 0xb8c1ac876f03a2 0xb8c1ac84d30db2 0x7440f9862b0d8e) (w 0x7443b781f90ede 0x5dc10681a68073 0x7443b7826b03e6 0x122205ac1a90127))) (q (q (w 0xaa42a880d70476 0x2d40e8876f0fe2 0x7e406b8510816b 0x1f5c10780930476) (w 0xe40e8876f016a 0x9c2027c1d1009e 0x14c08380850536 0x7e41bb84e504b6)) (q (w 0x7443b7826b03e6 0x24fc49d82470072 0x1c043ac4039809e 0x1caa027c2c3115e) (w 0xf2049c2c307fe 0x1cda05ac21b032e 0x105c1ac410b8526 0x101439541898856))))) (q (q (q (q (w 0xa3413841a78276 0x86e146871e8433 0x1d0211dc22f0e69 0xa3c13c4247851a) (w 0x11b2135c08504b7 0xa3c13842a98252 0xb0c43d42e384ba 0x116e0b981a28607)) (q (w 0x13041d587710ab5 0x152c2b64465865a 0x14461f987ca8913 0x17ce26382c30ab9) (w 0x1cd2314c2c50e31 0xb243f8435d86ba 0x18be14a82788c57 0x102c2b14657810a))) (q (q (w 0x8dc188440b898a 0x1a7626285628d27 0x1ad60a182390631 0x1b2435284290db9) (w 0x3542e6809c8d97 0x151c482409d80ba 0x201420f840f06b2 0x11de24f847681ab)) (q (w 0x19322e6c37b0671 0x154c48c464d873e 0xfa61f485368e3f 0xd6206ac0d50d65) (w 0x14dc2a9876f8aaa 0xf940734771866e 0x11923eac0ff020e 0x8c4429446587fe)))) (q (q (q (w 0x2016284803c8fcb 0x1f742c185810896 0x1f0e1ff87c290f7 0x14da451c39b06b1) (w 0xd6248cc55104ca 0x163c36d47df8fbe 0x141446746db8b16 0x24cc2098358919f)) (q (w 0x13ac24049358ad6 0xcdc1ac4937866e 0x24f61cc86f49277 0x120a49fc39f07e1) (w 0x250e2a789419276 0x251617a82650511 0x1b5a4a3c5890ad5 0x2724a4c6cf0a7e))) (q (q (w 0x454306409d821e 0x15142c5857e822b 0x253647183589297 0x93e443824f0009) (w 0xc624a7c93b08f9 0x129421a49518e52 0x25560cf849092a7 0xd624abc3410189)) (q (w 0x15c29449598832 0x71a4aec52712b7 0x34406980cf0b4a 0x120e3c2a50546) (w 0x54c01e495f80f6 0xb4c113831092c3 0x258e0c486a4844f 0x25962a784470afd))))))) (q (q (q (q (q (q (w 0x259e26e84cf06b1 0x1acc27284d306b1 0x57c0a6803c89a7 0x25ae2a8825492d3) (w 0x25b62a784470b0d 0xd6204fc09f0ec1 0x1aa3b0c54d0a9e 0x5fc36f496f81b6)) (q (w 0x66c12e821492e3 0x21344384215851a 0x1ac0908386909b 0x15b2035c3a1014a) (w 0x198423d487191b6 0x25d62a5856892e7 0x244203ec07d0009 0xcb445a49778672))) (q (q (w 0x15b4271859c916b 0xdd61ba833a92f3 0x25da4bcc9790ad5 0x88c18b437186e2) (w 0x1f42111c5a9105a 0x5cc1554977858a 0x1f8401e497b8512 0x136c2ce40db81b6)) (q (w 0x1aa3f0c56d0ad6 0x51c4b0406b84d2 0x9a624b8876828f 0x6221d2c3ed0749) (w 0x25862b585690fde 0x124b7c3a112dd 0x97c38e497d8072 0x25fe11488ae8e3b)))) (q (q (q (w 0x25ba4c0c49b0dad 0x24ec1df426d84da 0x1f8404885310a92 0x1c3638686b292df) (w 0x1b02381c2c50e05 0x261615c89838f9e 0x1f424c3c97d0d65 0x47c07247d18e02)) (q (w 0xb143e88312823f 0x2626209893a8fa3 0xc4a3e8c13b0fa1 0xac24c5c13b058a) (w 0xc5208fc2ab023e 0x9e218ac7ab0e52 0x1a024c6c73700fa 0x1a0624e84c3070a))) (q (q (w 0x9e24c7c2971319 0x63c48449918112 0x10ac276856c9213 0xff41c184589327) (w 0x1f8e3f1842e87fb 0x24424cac56b1266 0x3021b8c83f06e2 0x102438140138026)) (q (w 0x8ee464823a8e07 0x15b24cbc54b0ad5 0x97413b44e789ce 0xd8c11481109333) (w 0xc4c428884f001a 0x185c07983b10632 0x17542eb85e30dd6 0x105c326400d80ea))))) (q (q (q (q (w 0x266e03688408c9b 0x21c24cec2290ce9 0xaaa438c54b0c9a 0x1c455499f84be) (w 0xa9e0df82a69157 0x139a4d0c0630119 0x204c3e744e78856 0x1acc36086a50072)) (q (w 0x26962f185d49347 0x93a4d3c0391025 0x1dc009424f8f22 0x1acc4d386a48027) (w 0x26a640986a4934f 0x26ae12f89a704ed 0x62440b81d303f1 0x16fa07ec0fd082e))) (q (q (w 0x20ec0e541d3827a 0x125c3fc41cb897a 0x26be1fc855e935b 0x1c4a4d8c4070c4d) (w 0x6044b94713858a 0x244a4b9c8e90996 0x23a426586890cbe 0xd6446d889e9367)) (q (w 0x26d6410841f081e 0x159a4dbc0ef0755 0x236c1ac89b9883e 0x26f637f87129377) (w 0x1a2431c885b0761 0x204c35287130812 0x1b405881b90326 0x20aa0c9c25d04ea)))) (q (q (q (w 0x8c0c28015001e 0x20ae3808712801f 0x1c0a42dc2c50e32 0x176c05d47038266) (w 0x26fe00c81b28bb7 0x26fa44bc921112d 0x21ba490c68f0bee 0x360998409001a)) (q (w 0x211a421c16d1085 0x23541ae4847825a 0x1aac428834f0abe 0x184c3128683109e) (w 0x169c45c435d8032 0x17dc427816d0b7e 0x74a312c61d0b6a 0x12d429341d3825a))) (q (q (w 0x1fde1f987f690a3 0xae445cc2c51345 0x269c4c249c18586 0x640b68190930b) (w 0x128c34785f71242 0x1874427882d0bda 0x268c16185f30d1e 0x8dc16882d705b2)) (q (w 0x1df42f9416d90b6 0x17ce16181918462 0x2ea3bec9a704f1 0xc62416c13300ea) (w 0x8e611c8137826e 0x1a924e1c0a70079 0x84c22d426b84d6 0x116e20b86488427)))))) (q (q (q (q (q (w 0x26d2324c545128d 0x99c4bd49478b2a 0x22ae02088aa92f7 0x3a4b0c54b12c1) (w 0xb0c11d400f865e 0x2d613280b48477 0x8ea007c073001d 0x263c34c40738442)) (q (w 0x1f413b423b8d5e 0xcce19983b0865f 0xadc200813b0629 0x1aec1718698862b) (w 0x14e40b649b58a7a 0x9b20b6c9b50dba 0x269c01c8005014a 0x25c40b685f30d66))) (q (q (w 0x1b7442d86a50ae2 0x1ee419c416d936a 0x6fc25a8939090a 0x181c37f82a30aba) (w 0xc4435986130c2a 0x1b0416882b90be6 0x8dc42d86a502da 0x144c36e89b5074e)) (q (w 0x66c47080b482db 0x85400240b5851a 0x66c14687a9016a 0x25c436b816d0d5e) (w 0x1aec29c8571060e 0x2441ac40b58a7a 0x152c211892909ce 0x1a603483a482db)))) (q (q (q (w 0xcb443785af0ba9 0x225a10ac6d500ea 0x264c359826d8302 0x15b425a87ef06b2) (w 0x85435284231252 0x85612e854b0daa 0x1c7413b83a10119 0x2c41d3821502da)) (q (w 0x17b4423416d84ba 0x85613d88451086 0x1a9435989a70699 0x237421f864c869b) (w 0x185c2eb886e8743 0x1b521d2c133062e 0xd3425a826d0742 0x1a94211814b0ada))) (q (q (w 0xbcc178803d074a 0x17ac421426d82da 0x6410a42f1916e 0xbce4068798842b) (w 0x5b42ce89611329 0xb2416886c10a96 0x26d428983a7060e 0x15c44b8825d016a)) (q (w 0x8dc2a5826c82db 0x9b41a586c084db 0x26d405a897102da 0x734409434b8ae2) (w 0x52c0d0825d04ee 0x6417887988343 0xad415181c30946 0x175c2f881a10d66))))) (q (q (q (q (w 0x7f430986170c0e 0x245c094814b062e 0x9b4360834b0846 0x2d42ac80b1074e) (w 0x25c413d89b5046e 0x5b429c86d70ae2 0x2d441286d2816b 0x1aea05ac9b502da)) (q (w 0x2d605a816d8a7a 0x2d40d0c21b0d5d 0x1a438e40b582da 0x7f614688f0839b) (w 0xa9a136c28d0f6d 0x1742e842a7819a 0x22c434405d821e 0xbc624b8302821f))) (q (q (w 0x1472027c229009d 0x172423d81b50692 0x185c30c874f0be2 0xc0e26181810c2a) (w 0xee21a5c07f0009 0x154c2aa834d9276 0x10344ac43a18a62 0x108e4478718874b)) (q (w 0x139e16184cb0c81 0x108a138c80f04e1 0x7440fc44238982 0x1bca2f5c3730b5f) (w 0x137423e45f38452 0x19063a9827488fb 0x26aa1d0c3a11131 0x188c352464d92e6)))) (q (q (q (w 0x261238cc1330de7 0x1d4e161871d858a 0x1ea64da84230de5 0x1bca3dbc7191369) (w 0x1df2406c265058a 0x7443bc4843858a 0xe941e688e7014a 0x34364890307a2)) (q (w 0x1acc33589ab01d2 0x26d424382f10686 0x1b743a982650786 0xcb4006864c814b) (w 0x363a984a1136a 0xcea178c1810be5 0x22a447383750bd6 0xbc4359871f074a))) (q (q (w 0xf443d487b70db2 0x1b5c00686c91206 0x128436e8753014a 0x26d435780190daa) (w 0xb24132817f0786 0x239c1ba85ae814b 0x157c25a83f31152 0xc4c30a86ff0aba)) (q (w 0xf4438c880d079b 0xf0c00686c91206 0x13c359826502fe 0x1b5436e89b5014a) (w 0x1c0c3be400d8d5e 0x16be4da804f014b 0x240c1e887190799 0x5fc1e185af0d92))))))))) (q (q (q (q (q (q (q (q (w 0x1acc05883070536 0x3435d82d7009e 0x1abc36a86dd136a 0xc1c14d884304be) (w 0x1aec16b804f0162 0x1b5436e89b5001a 0x9b427e400d8d5e 0x270a027c2650592)) (q (w 0xa340fe819b11c2 0x1b5c4d980a48337 0x65c13289b50336 0x23e400240a5851a) (w 0x1b240cbc2750106 0xa34027817f014a 0x99436e89b50162 0x5b4006804f8daa))) (q (q (w 0x22c404e82a4801b 0x1b443a40a58572 0x33404e83f30206 0x29409482a510ba) (w 0xd74303817f0786 0x7c419686a510da 0x26d400c84a10572 0x1b0416886d50dba)) (q (w 0x155c29b40a5801a 0x22a419d835306aa 0xfcc0bf839907a2 0xc4c30a86ff0abe) (w 0x97405286c90e32 0x1b744da82b90ae2 0x9ec00686c105a2 0x2964078718801b)))) (q (q (q (w 0x86c357800d02d9 0x188405f400d82da 0x173c34785b50c62 0x50421b82230602) (w 0x66e16c82db0032 0x17c418082351089 0x185430b86ff0bae 0x6425081410336)) (q (w 0xb6416d82c904f6 0x26d435784e70e3a 0x1b220cdc3c304ca 0x1a9413286e10c46) (w 0x66c3e889850fa2 0x1b4c35784e702fe 0x26d436e86d5001a 0x13241fb884c8337))) (q (q (w 0x181c37f855d0abe 0x18f445886130c2a 0x1b0416882b90fa2 0x50436e86d50336) (w 0x1abc00c800d0da6 0x93a0cdc16d136a 0x13c0cd4223851a 0x8d638489b4809f)) (q (w 0x1a94087c28d021d 0xae411a86c90fa2 0x1b7402786c105a2 0x5b40cd800d0da6) (w 0x1f9a027c67d001b 0x20bc05e419b87f2 0x79205ec5b50bee 0x56c0bc81ab02de))))) (q (q (q (q (w 0xfec26680ef06a2 0x22242ae855f1192 0x1bfc2eb85f10182 0x25430a86170bfa) (w 0x1b7409987cd0632 0x8a44da86cf0032 0x24dc3b787f0812b 0x1f3c041866b000a)) (q (w 0x93e1e883a0846b 0xe94136c5530a6d 0x254127c399049e 0x1b743a986230d4a) (w 0xb2411a86b304ca 0x1dc41ed4095801a 0xe642e8828707e6 0x1b402d817f0786))) (q (q (w 0x186c2eb86550c62 0x50442987cd0c2e 0x8a404a82c30da6 0x1b7405882350d66) (w 0x9944da801904f6 0x3416c82db0592 0x1852027c6af009e 0xb0c4bf809590c2)) (q (w 0x1abc381829d1346 0x13c364800d136a 0x12fc1a842358dba 0xb0c45c4287899a) (w 0x175c036863085b3 0x1b4c31e86170f9e 0x1b7416c817f049e 0x99414e89b5001a)))) (q (q (q (w 0x13e357804f046a 0x1e64009807102b5 0x56c04e890c82b7 0x27615c80191162) (w 0x189c04e867303a5 0x23241b283f906a2 0x1bfc2eb855d0abe 0x184c30a86170c0e)) (q (w 0xb4415c81f10f1a 0x1b640bf83c30e1a 0x9ec00686c9016a 0x13c36089b50d5e) (w 0x5ac002409d8dba 0x1a9412e862283e3 0x3442f86dc846b 0x26d438a86150dfe))) (q (q (w 0x8d436e82b905a2 0x13e02786c1013a 0x26d436e828d0325 0xa3412e8196813b) (w 0x27436489b50162 0x188a006c00d009e 0x276352804f901e 0xd32006c00d02d9)) (q (w 0x64e29885470a92 0x65e11481810f61 0x71a11ac08b12dd 0x147423d8389030a) (w 0x239c0b584c30462 0xd6c36a849d0656 0x1d3c3098607056e 0x1c5430c85c90c2a)))))) (q (q (q (q (q (w 0x152c36082d1136a 0xee444583730ada 0xf4439786a50836 0x1b6405a89030d92) (w 0x5fc1e1800d128e 0x5cc108848c838f 0x71c35981f903f6 0xd541b985390dae)) (q (w 0x239c2b8888b06ea 0x240c1e8841b0772 0x2d4364817f0786 0x71e00689470db2) (w 0x10fc308871b0795 0x2440c9893b127a 0x106c1e883b9038e 0x1b6405a86c91206))) (q (q (w 0xf0c4da80b1128e 0xbca048c00d02fe 0xc1c196891b0b6a 0x1abc36981410162) (w 0x1ba436a419384ba 0x1b6429e86bb0326 0x344da86c9016a 0x21c42ce40b58122)) (q (w 0x237c12f89610242 0xb2436086a50d96 0xbc40cb82b50582 0x1aa090c559060e) (w 0x1c8438f829b0686 0xac408f859d00c6 0x10a426c81d512ea 0x97c4bc8413084a)))) (q (q (q (w 0x175c179406b8a96 0x1b0441881938c2e 0x128409086b300d6 0x5043578019074e) (w 0x5fc04880b50da6 0x15c44da80b1001a 0x22c3cd406b860e 0x1b5403581218d4a)) (q (w 0x2d44da80b1060e 0x1f84136842480d7 0x65e1cc854b04be 0x156435286cb0469) (w 0x64c38a41c7874e 0x65c36082d1038e 0xc1c35780b500d6 0x5fc00680b10ae2))) (q (q (w 0x24436989b50282 0x3410d816c801b 0x1ae4278734801b 0x282048c2370341) (w 0x1a72050c25d051e 0x25ac4be40b5880e 0x5fe36f86b30d4a 0x64e41c8783109d)) (q (w 0x65e00682c902fd 0x71e0cd83610e69 0x158a0eac3f907bd 0x235439a84070992) (w 0x20ac18c4211935e 0x1c1b18110846b 0x30407983b10086 0x1a242da85e50c72))))) (q (q (q (q (w 0x102403a87130d1e 0x93e0cb8111846a 0x185412782010631 0x16020cbc197137a) (w 0x91c35c424f8b1e 0x93c12386b684cb 0x93c356426584ca 0x1af2127c2650d52)) (q (w 0x91e2a886b1048e 0x9962e0854109fd 0x5ac136c9a904ed 0x7b4004809705a3) (w 0x6fc05d80c11156 0xa1c0df82648013 0x97c16482ab06a2 0x16b4336840707f2))) (q (q (w 0x9962a886de83db 0x1cc34581ed83da 0x8c400683f9080e 0xb540cb8201045e) (w 0x16d4372800885b3 0xb442d140098c02 0xab4066805f0b7e 0x1a0c12f82c904ca)) (q (w 0xb6c03b833285b7 0x1a2431c868f0012 0x97c16482650556 0x33421d81d5050e) (w 0x9942d682ad0c9e 0x26346825f0592 0x21b41a4827d017d 0x11642d6864f087a)))) (q (q (q (w 0x1a342da8655117e 0x13342b1427d8d1e 0x1ce4d7807305b7 0x1cc2a1827d0011) (w 0x8bc00682d505b2 0x9b2004c1970402 0x1b42ed427d84be 0x1c3c1be42d98f9e)) (q (w 0x24a407b8359071e 0x85c258803d011a 0x1bac2ae84b5049e 0xe9c05880bb0baa) (w 0xab4031806d0556 0x1f3c16c86d304be 0x1b7c30681090226 0xb241f983ff04ca))) (q (q (w 0x1752127c201053a 0x16400880b710b2 0x3dc07a8359071e 0x764046803d01be) (w 0x1b403189a903ae 0x18343e781090226 0x99436982ad0556 0xa7416483a70162)) (q (w 0x45445f405984be 0x164462868d0caa 0x87c14e800d049e 0x8a4100822f0462) (w 0x1aea004c009032e 0x1f3c4d48173128a 0xab415580670dbe 0x1a9202cc25f04ca))))))) (q (q (q (q (q (q (w 0xfc01e806381ae 0x9f40eb82ad03da 0x97c16482650556 0x185437f86190abe) (w 0x340cb80090632 0x1da2033c2d505a6 0x1b7c36980591262 0x19c12388c700b3)) (q (w 0x1854164800d0162 0x56a033c0090632 0x4c01381e502f2 0x1da436740df8b76) (w 0x1b7c08ac93101ef 0xb2400682650da6 0x2418c8615118e 0x37e06f835082b7))) (q (q (w 0x183c019803105bd 0xaac0df835101be 0xc612f829d0592 0xce20384cd0e55) (w 0x342a182650061 0x26bc30b85d70bfa 0xc6430a86ff1192 0x19c0cb80090066)) (q (w 0x1fa4367403182b6 0x2ac01840338da6 0x2418c86150dfe 0x78c4774009832e) (w 0x1d434785e501e6 0x44c31b40318812 0x24204803100e6 0x260048235032e)))) (q (q (q (w 0x82428c83470a29 0x7ac00581e68063 0x1a3c02f86010b4a 0x26c42b140678d06) (w 0x19e03389af1192 0xa1c4d781d50d19 0x3340df816b00ce 0x99415682ab04fa)) (q (w 0xabc325843b04be 0x4b442381d30b5a 0x340998141027a 0xc3416482d30a86) (w 0x12a431640678012 0x16dc30f843b03aa 0x1464005835f004e 0x18042e481eb03ce))) (q (q (w 0x1a0c347868b0d1a 0x1ce1028209098e 0x7ac0f3800b004d 0x334039855c81bf) (w 0x97c14e860d055a 0xb241328059098e 0x2cc1e240738162 0x21b41d783450872)) (q (w 0x9c2db861f0062 0x146428a800b06be 0x18e42e481eb03ce 0x1a2434585a10c02) (w 0x82426386830d1e 0x1cc306855d040a 0x9940338059098e 0xa74164800d0162))))) (q (q (q (q (w 0x50409e812d0266 0x4cc4d58009061a 0x101c16d40098012 0xc63f880048017) (w 0x2462004c7530011 0xb4405405980d2 0x52c01e83590842 0x1aba016c5090a06)) (q (w 0x145425180678446 0x1a61e1803309ee 0xa34039c9a904f1 0x71a059c6af0e66) (w 0x44e0e281c3116e 0x1a2096c3d908e1 0x24e2034c55d0e46 0x8dc03484b508fe))) (q (q (w 0x1da403381150b1e 0x11442ac800d0786 0x238c222802c80d3 0x24c436c85830b02) (w 0x3a4059402d88a2 0x1b5426b847e8167 0x66c39a4115893e 0x9dc036815b8326)) (q (w 0x18920b9c4c5096e 0x1a3c00c80bd00ee 0x9da03bc2370aba 0x1dc24f86d51092) (w 0x5cc2ae86890c72 0x1b3c01680b300ef 0xae400680b100d2 0x1a635d825d0d82)))) (q (q (q (w 0xf2059c2231291 0xac14480050146 0x16940b581fb034a 0x4c42a85a90d66) (w 0x142405986af086e 0x24b428f85230a0a 0x18742da86390b3e 0x1a3c34485830b0e)) (q (w 0xffc393855f0866 0xc1c03486d30282 0x97436082b90ab2 0x1ef435240698d76) (w 0xb3416486c100d2 0x2436082cb059e 0x28e00686de80d3 0x1114402406980d2))) (q (q (w 0x2ce2c785830b02 0x248427c8837008d 0x17dc25b887f0f76 0xb2c35d40478d1e) (w 0x5e600480bd8d82 0xa343de89a904e9 0xa343c880090d82 0xb240bc80690a66)) (q (w 0x65e22183ce8327 0x66e0a584210df9 0x270c0cd86370d49 0x14142848197011e) (w 0xd6436c89310b0a 0x1144006854d0a9e 0x22cc03541a58886 0x17c437f8617135e)))))) (q (q (q (q (q (w 0x128c4df406b8bde 0x70e2998289030e 0x11c0c588b702b5 0xb2c16784991242) (w 0x211c2f681d310b6 0x1574347861d0632 0x11e16682b9046e 0x8dc29984a30429)) (q (w 0x157434785b5008e 0x1ac228853302e6 0x153c2a6835906b6 0x64c35782c9034a) (w 0xb34167806902f2 0x11e00486c10572 0x8a435984e503ed 0xfc2d6406b843e))) (q (q (w 0x834359803d050e 0x11142bb852b047e 0x153c2a68359071a 0x14240a5415b896a) (w 0x4b20b9c58508da 0x1a3c30e83190252 0xe3415c83a70162 0xd643de86a50842)) (q (w 0x1572096c54f0a9a 0x1ac09689af02b6 0x15341ac82b90f12 0x1b043de86a50a9e) (w 0x14ac27286b280d7 0x124a096c21f0452 0x56e1e28949067a 0x4a436a837b0201)))) (q (q (q (w 0x1bfc42783190422 0x56c32286430c3a 0x23c3c38827025a 0x11142bb806b0512) (w 0x1a9421081730866 0x1b64498838d0f7a 0x2c41ac86cf0d5e 0x1b0415c854d0a9e)) (q (w 0x1ae2288533001a 0x1aba080c4d70d65 0xae429986cf00ee 0x5e40c9804700d6) (w 0x1a436082cd059e 0x1692023c2c90012 0x24b4469811105a2 0x195442988550026))) (q (q (w 0x1a3430e85b50c72 0xffc2af868f0d12 0x14cc36986af0282 0x1b0416682b900d2) (w 0x2602381930012 0x11e1c6842102e5 0x65a034c58f0886 0x11a2035c637011e)) (q (w 0x21442ae407787b2 0x3400486de8223 0x1a9403483588013 0x15342a786d90d9e) (w 0x15142a886c280d3 0x5ce207835882b7 0x24cc2b4864909a2 0x1b6c3b486d10d9a))))) (q (q (q (q (w 0x140c1ac417982b6 0x160449984470317 0x24ca0c9c5890b06 0x1f8a0cbc6dd0b12) (w 0x1b742c4882112c2 0xb241d3825f032e 0x5e40ad86c10012 0x5e636c82c90012)) (q (w 0x3c20cbc0090db9 0x162c36e41a58802 0xb24004815b0ed2 0xaac2578172838f) (w 0x162c49985690ad6 0x71c0b9c25f0da2 0x71e004815b0592 0xd6c0f588ab0181))) (q (q (w 0xd643e585fd0bae 0x51430a861703b2 0x1f94118806d1352 0x5fc49487cf01ae) (w 0xaac0df88df0d4a 0x19443d5414584be 0x1d420081a50bc6 0x1aec16982d5028a)) (q (w 0x237c066800d0da6 0x240ad81c70592 0x1b4a0a2c179032e 0x5160e381450282) (w 0x1b4c0adc3a90d5d 0x5140e3825f0432 0x1b620a2c6c102f2 0x5e600687ad0326)))) (q (q (q (w 0x160c21988eb08a9 0x127c0c081ac8327 0x1b4c10d815a838f 0x1aec00687ad0ed6) (w 0x1fac0c5417982f2 0x162446886490b02 0xb24165817883ab 0x1ff20a2c197028a)) (q (w 0x51436741798b16 0xf0c3ad8948828b 0xd620f2c2c90db2 0x7b615589330962) (w 0x7b20fbc09b0d75 0x1b0412f88df07d6 0x160416486bb0596 0x343d682c90b06))) (q (q (w 0x20b44d281a483db 0x7aa0d2c14100ea 0x18543e685fd1156 0x12d435987e50462) (w 0xd64244835b1326 0x80635281410312 0x24a410081d904d9 0x3340df81a50d4a)) (q (w 0x1b0412f88df0556 0x1b4c16582d305aa 0x7dc0f6858b0d76 0x79400687ad0592) (w 0x15a42558188834b 0x12ac1ac41ed8ad6 0x145a0fbc9330ad2 0x238c0fb42018ce2)))))))) (q (q (q (q (q (q (q (w 0x82600687ad0b02 0x4cc42987290325 0x1eb42c081ed0d4a 0x8243694193801a) (w 0x69416480910326 0xa340ad419383ca 0x1b4c12e808f050a 0x7940d281930b16)) (q (w 0x254c22a415b8592 0x2ea0f6c3f30312 0x185c2eb815b0dca 0x162c369814110a6) (w 0x69412e80910326 0x148403b415b83ca 0x64e0e688de80ef 0x16042b587eb03ed))) (q (q (w 0x5140ad8196834b 0x25ec1e38536828b 0x16602c82ac82b7 0x5cc35182b70d7d) (w 0x1eb42c5876b0ffa 0x7a43a283ae82e7 0x22ac04b8185066a 0x15920c2c0c10176)) (q (w 0x174c2ea805f0dd6 0xd6c36a85bf030a 0xf41ac88dd007e 0x75c0ec856d0f96) (w 0x1b400280f902d6 0x24a4074817f0f9e 0x6fc46f80d7019a 0xb543d6825f0556)))) (q (q (q (w 0xb2400686bb05a6 0x65c185830912d6 0x116202fc2c9028a 0x5fe1c587730a22) (w 0x25ea02fc05f0d81 0x200c2c34185811e 0x2ec0ad87cb0bb2 0x237c036800501f2)) (q (w 0x75436c80670946 0x140c2825d12d6 0xb2412e827712d6 0x65c3d6830b0612) (w 0x64c0a2805f001a 0x1b041648197074e 0x127c22d86d480bf 0x111c49f40f9822a))) (q (q (w 0x15b4032881701ea 0x86413b881301fa 0xe9c05886cf0d66 0x343d680090d76) (w 0xa7415a82cb101e 0x17e0a2819700be 0x1b0446f89a104ed 0x65c032c3a70162)) (q (w 0x1a7a07ac05f0592 0x3d408ac2b70596 0x1aba07ac05f028a 0x1a9436c82190f8a) (w 0x162400481730da6 0xb2400687ad034a 0x5140cb805f01ea 0x97408a86c08013))))) (q (q (q (q (w 0x51402f800904be 0x17e2c489268013 0x241e183a70325 0x7b207ac2c9032e) (w 0x196a08ac3f3114a 0x20ec0bd818702e2 0x56e04785a70512 0x16f2009c0130f46)) (q (w 0x12a423c84fb02b6 0x1cd400985d30baa 0x5fc460813e82b7 0x1b4409816b02b6) (w 0x1b541ac83dd04ee 0x15b432e84b509b2 0x1eb44c983fd022a 0x45610d86af001a))) (q (q (w 0x4fe25283f50dcd 0x12d413b806d0025 0x62422d856d0daa 0x5c2d6813f06b2) (w 0x16d42fb86eb108a 0x3e408a86590ca2 0x1aec10d89930d5e 0xb3416782cb0d66)) (q (w 0x1b04150829f056a 0x1b4c02f86d901ea 0x1eb4004830b0612 0x65c0a281790592) (w 0x162c06a4009801a 0x4e35286d30582 0x2435282b700c9 0x260cb81450592)))) (q (q (q (w 0x2412e825f0179 0x3cc020805c8013 0x16d42f2882d01e2 0x15a200bc0750266) (w 0x2405140418f5a 0x16d400b80c08013 0x230c369401780ea 0x10cc45f405d8dba)) (q (w 0x1b3c3b485830da6 0xc4c30d86550dba 0x1b3c3b486d280cb 0x19600480650282) (w 0x131c01e803f01bd 0xcc49882170462 0xd442dd88c5037e 0x1acc00589af1192))) (q (q (w 0x18542fe86ff0dba 0x8c4498400b801a 0x26bc33340338d66 0x504019403f816a) (w 0x19400583130622 0xaac0188009001a 0x97c15680d704aa 0x66c0c5400b8d4a)) (q (w 0xc60a586fd0822 0x17242b187f70a31 0xc4430a86190dfe 0x1b644d58231098e) (w 0x52c2bf84f70062 0xc636786a50886 0x2401887090da5 0xc617b86dd0eda)))))) (q (q (q (q (q (w 0xd64019c4211079 0x26aa032c57f0a06 0x2400689310322 0x2438440b588a2) (w 0xc436e80b50da6 0xddc236400b8016 0x247400586c08063 0x213403880ba8017)) (q (w 0x15742af83650bc2 0x181c37f85d7135e 0xc4c30986150c2e 0x7d435940718012) (w 0x6fc0ff85bf0226 0x1a2430386390546 0xd6205ac21f0d06 0x140c01983430dde))) (q (q (w 0x2d401f86d9119e 0x110c2bf86a50012 0x2134101827e816b 0x157c25384070e6a) (w 0x181c37f82a3135e 0x1dfc30986150c06 0x150436b40bb8622 0x5da06ac8cf017b)) (q (w 0x21ac4078005032a 0x143c36c82370d5e 0x181c15181bf01aa 0x12d4255855d0d06) (w 0x1c409e80bb016a 0x52c221857f0012 0xbfc08481230d4a 0x1b3c221857f043a)))) (q (q (q (w 0x23da038c29d060e 0x1c435d40b5873e 0xc4a038c00b01ee 0x181c30e82a50f2e) (w 0x24e205dc6830d1e 0x2ec2ae80d58cfa 0x1e0421086b3005e 0x1a9403483590a26)) (q (w 0x242a6854f074e 0x1c435d80d78016 0xdbc154831281eb 0x108434780bb0c3a) (w 0xe34107852a81ef 0x157425a80d50066 0xe9c352835901ee 0x3d42bc857b0012))) (q (q (w 0x2c038854f0a9a 0x1b7400487090da6 0x1c640382a28067 0x1ee410f81bf0622) (w 0x2ec2ae84b50f16 0x2f205dc421005e 0x1aac01f40bd8a16 0x2430986830622)) (q (w 0x2d405e8358807f 0x1b3c22180d70b0e 0x1b4c3c086b30176 0x181c15280cd0d4a) (w 0x343848931007e 0x2c35d80090066 0x72443581f0817b 0xc4c11381d30bf2))))) (q (q (q (q (w 0x157425a84b281ab 0x129406a86150dfe 0x15cc2ba80b506b2 0xa8c06681bf017a) (w 0x2ec01f8607054a 0x24c422187810d66 0x1a9435d86cf0da6 0x2c3848033001a)) (q (w 0x160a005c6dd0012 0x150c35d40338aa2 0xbd4019400b8016 0x1e2c3ba81048067) (w 0x29c3c386b3005e 0x15740e184b5098e 0x185430b86ff0be2 0x8dc1ac83110842))) (q (q (w 0x161447180670a9a 0x110c019876900d2 0x192019c6a50d9e 0x66c20883590a9a) (w 0x205201fc14b0dfa 0x7ea032c6af051a 0x1acc236802b00ae 0x157c25a84c707e6)) (q (w 0xc4430a86ff0aba 0x52c01f86d9046e 0x19401982fb0fba 0xce36784430d4a) (w 0x2411b80950621 0x185437f855d1272 0x24c42c782370622 0x2400684510066)))) (q (q (q (w 0xce00586a500ca 0xc4c30a86e500b9 0x97400486d30282 0x154417a805880af) (w 0x1bfc088405984ba 0x15dc09683110c2a 0x15341ac8047071a 0xb64718513005a)) (q (w 0x12d449c884b04ed 0x185437586ff0aba 0x2436c82370622 0x4b43ef86b2808f) (w 0x19e188897f043e 0x12d41f988810a55 0x185437f855d0abe 0xe4c220857d00ce))) (q (q (w 0xbec3ee814b007e 0x163c032802d05fa 0xcc1e18059008e 0x2400683a700ae) (w 0x2c352806504ba 0x1c1c2ae400b8dba 0xce0ff82a2805b 0xd643ee854d0165)) (q (w 0x162c3fe86a4807f 0x1f02023c00d0016 0x1eac24e83f30f96 0x1b540a0800d0f5a) (w 0x1eb402f86d9113a 0x195430a874f001a 0x1b4c0a083130c36 0x1a9400480470016))))))) (q (q (q (q (q (q (w 0x11e41583128017 0x1614293820f0061 0xc61c6850506da 0x26e202bc5430d9d) (w 0x103c2b5405989c2 0x2402386dc80cb 0x1940fb40478266 0x110c4a5800d0f5a)) (q (w 0x1aea032c00b008e 0x196032806780ae 0x1a620480750dd9 0xfc41a1838701c5) (w 0x2561cf88cf0886 0x1a3c3038033002d 0x1c2c25a85610d06 0x4cc0048069061e))) (q (q (w 0x1b041e1840904f6 0x1da417a800b0dba 0x5e032887b0726 0xc4005806b0db9) (w 0x110c42b854f06b2 0xbd44a64017802e 0x5c4a440338b86 0x24ac29540698db2)) (q (w 0x14142c087dd0726 0xc3c10f806500d2 0x1b641d6863f0c3a 0x4cc36e840900ea) (w 0x16ca034c0090016 0xa42db82a303fe 0x1efc36081e306ce 0x10c00380690aa2)))) (q (q (q (w 0x179418780c101e6 0x264303861d0b6a 0xeb431b86350c7e 0x1b7420480170d9e) (w 0x2c03a81330012 0x103c04a40078db2 0x1dac42b82fd1376 0x5e02c80330886)) (q (w 0x11043ae80770afd 0x5c1d380b1081e 0xa6376830e802f 0xfcc2958033843e) (w 0xfc2b385030726 0x4cc00488db1376 0x343d6805900ea 0x1eb400b800b00ca))) (q (q (w 0x3a400686d9000e 0x7f2003c0650016 0xd5c0fb401784ba 0x1dac2bf82fb0a1e) (w 0x11c3d685130886 0x340058065000e 0x21bc357403f9292 0x175c416808f002e)) (q (w 0xfc048830f0c2e 0x2c0998065000e 0x18544c540078012 0x1d400486dd00ba) (w 0x150435d40178da6 0x1c0208016807f 0x244a020c00d0016 0x1b541d6863b0de2))))) (q (q (q (q (w 0x1d402084b509b6 0x2c00b86d30802 0x10600386d70db2 0x18e432988cb08a5) (w 0xe9c1b886d511fa 0x10cc01985050802 0x1b6402085050afe 0x100403a81330012)) (q (w 0x1c00b87ad0da6 0x1eaa00bc00d0016 0x5c189861b0caa 0x4cc00486d30802) (w 0x172003c00b000e 0x1b7200bc5890b1e 0xc4c30a858b137a 0x1eaa019c0090266))) (q (q (w 0x1b6401986d30802 0x185430d80170caa 0x1d409980090626 0x158a003c0070016) (w 0x1c36f400b8e02 0x1b744e08007801a 0x1a0445686d4802f 0x50418b86190b92)) (q (w 0x26ac36986d90462 0xe9c074817900be 0x5c00687ad0012 0x1062c4874c8067) (w 0xe1439287630da9 0xb0435980410db2 0x1c01986a50026 0xce00b800d0f5a)))) (q (q (q (w 0x3f42b6822b102d 0x15c4358277000a 0x1a9410d86bb101e 0x1b0415a82b70d66) (w 0x5c3d680070066 0x209436c4033801a 0x5e402f86d30087 0x3400b87ad0012)) (q (w 0x4a023c0330d5e 0xb0435980410086 0x2435780470d4a 0x3400b87ad000e) (w 0x1e00686df0066 0x2600387af0d91 0x1b3c48183d10bbd 0x4e364808f0136))) (q (q (w 0x1b3c48183d10775 0x1b4c20e808b0a86 0x5e00386c90d76 0x153c23f864706b1) (w 0xf4444140338a62 0x1bfc30981e08087 0xb0c30286030bd2 0x1663ec86d6808f)) (q (w 0x11c13f8541030e 0x1c00987810db2 0x1acc00486c10596 0x2635d86d30dba) (w 0xcc023c80f0a6d 0x1b62019c08b120e 0x1bfc36480330156 0x150c00389030c2a)))))) (q (w 0xb2c16181410626 0xcc3ac86d48067 0xb2c18986150dfe 0x1b240a087af0d82) (w 0x1aec36e82c3000e 0x4c0090d66 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,32038231518424479794610180),(3,5704785945),(4,77078318979195460219576345),(5,1445724207111176252),(6,1040449),(7,3837377655634909143045),(9,9408852833691209244695),(11,819741450287194137),(14,62870636630567371377090700),(16,742796666782169733297973993489),(20,227806659300532767199110365204),(22,4612172442925433061408),(24,77380661380308377943130317),(26,222654191878160),(28,102815948365981),(29,1080969475564830879),(31,1491047),(32,1148557009979580589),(33,1148541614467752134),(35,2048210),(38,10805747849),(39,1745053),(40,941353489002733713),(43,1753143),(44,140203907137638),(49,102815008776220),(51,1753270),(56,1445689569273405482),(57,12349358108),(62,10872889493),(63,990910679572750483),(73,309517654397525855717827125280),(75,16624427273292065200537604),(78,1744924),(79,9408668240540568117401),(80,118210252169369),(81,2080833),(82,117102350704665),(84,819743653069250706),(85,1711436585461317677),(92,14056563113100126093320),(98,140203907670214),(109,463042169349179571497212215443),(110,1581239),(111,49851485795126144171606686325478227984),(112,120409073926299),(128,130307497607212),(133,12953395363),(134,121510733242538),(135,117110270664861),(143,75565907348601459046580370),(144,959372285021716508),(155,11806208974138462412817),(163,95668317429913),(182,1491071),(186,137453047701667),(193,107599010140682712871411717),(196,139103926198429),(208,1499176),(211,37782916796561984982482973),(219,1076461477823897769),(220,101166412513432),(221,8892159402078050238600),(227,89464680070533170950643750),(229,59156690237917128825461407159616364585),(237,131403183644834),(238,13577312604388260708393),(256,126941380519152061321445424),(265,100067035119783),(269,1499305),(284,11806425149670160572433),(285,327704),(287,132503030833310),(288,132503030800542),(289,132504104607902),(298,1126004372997906579),(301,12282175636),(306,16845856894),(308,13134644787066249257001),(309,12282175516),(312,184),(339,1414224301640892475),(368,106115691405456),(369,1499289),(372,9445818439364708327584),(385,97020466456664539434164265),(394,279803768465860857479911833629),(407,11946705049),(415,4612149944718371168297),(421,990910679572824217),(424,224307486343244),(436,131955422699664),(437,9445818464106203160752),(438,1153054011731583152),(440,9445872513900143747284),(442,15302434957),(444,1062971021853065389),(465,16779010195),(478,1026939476592181396),(484,9408852906269715611846),(500,122610245058738),(509,1711436583984922653),(517,14020088508100255383581),(529,309519165702284251852175548441),(530,139103926198485),(536,9298154428528259072029),(538,32040113316027771239383056),(539,11806353092076122742801),(551,111225344855152483302244369),(562,563012082607071317),(571,13134590746619499847716),(574,132506520756420),(606,13134563722822712401961),(617,132507057733676),(619,130307497607341),(666,120960574849172),(669,1212563),(721,216056316706820),(722,218255339962372),(724,217706389553168),(725,1876077),(728,3514709),(730,3547417),(732,3219725),(733,3350797),(735,215507366297616),(738,3837337145231918268424),(739,3763523139640452431888),(740,3481969),(741,3514697),(742,125908310073485),(744,25993897577256564964868112),(747,3449113),(750,1711436585461653564),(754,3547421),(755,4612172442925298745376),(763,3547433),(766,3416365),(768,3547437),(769,3383607),(771,3383611),(772,3449161),(782,3547457),(785,14295646365),(787,216061149134924),(788,96718677764131256136867865),(789,1126002722790989887),(791,12953264276),(793,12953395348),(796,3449173),(800,1031443625975152818),(810,3514721),(811,12953297049),(815,3449189),(816,3121509),(819,7707625168552931266524532009476126),(820,1130524467246309524),(826,10920927381589718278152),(827,279807093712985200343967465501),(829,11584834534455804010531),(830,1876180),(831,11806208974139200757801),(832,13577312600539970150445),(834,4612172460518827106333),(835,3023145),(840,10957874945921974403120),(841,11806425149670295044137),(858,11806425167262682415121),(869,121504357056540),(880,563005485268770876),(881,3911115109376611991556),(886,176477790969876),(888,3481957),(889,14295646236),(890,16778936503),(891,828759099802132625),(892,1153027620231053481),(893,14295687321),(895,3416445),(896,3121473),(898,97019691495217125602263052),(902,16175112236),(904,12987070831177568067609),(907,999917878962200774),(912,14295695507),(913,3121521),(917,37782916774043986845630496),(918,140754603188460),(920,15772459181),(922,3911115109377417396240),(923,1507491),(924,139103993217202),(925,1335444),(926,12416393256),(927,101715093749800),(928,1532088),(929,1153060609606852781),(931,12953264275),(932,12349284499),(933,139105067049173),(935,3416421),(936,4169419077552741654569),(938,2924885),(939,106114751766686),(942,1153061709319864540),(943,1153060609606656197),(944,17114816716),(946,1062952328209211555),(947,16980598988),(950,140200551866512),(954,131403519107230),(955,132506923622598),(957,32644797613767974040444964),(959,4612172442925231693872),(962,3514649),(967,89464347790447414392070149),(969,16980599013),(970,9445818463005819019433),(972,1261030437799796756),(973,105564391800980),(974,32644723786275774760517652),(975,186923755413524),(976,12544240887016877957140),(978,13134590746619500208164),(979,2924841),(981,1585329197751697440),(982,16980598910),(983,14295720093),(985,140202431144114),(986,140754468610253),(993,563009333559468052),(995,1728660),(996,111225344855152482161369129),(999,1532052),(1001,10330568524683177787400),(1002,56220954281838906400981132),(1003,842269898952695948),(1005,13577312604388730871856),(1010,96718234970215894344900633),(1014,1058443780578132131),(1015,1067482317055287474),(1016,1126004372998037667),(1017,89464348038150891455676424),(1018,12101519022649772417032),(1020,13134568226422339772457),(1021,146090526637718666236546646020),(1023,106115154460820),(1024,12953510036),(1028,16778936483),(1031,179),(1032,13134590742770135441444),(1035,139104127500461),(1036,2056340),(1037,11806353092076257107997),(1038,10920981424784978247705),(1039,1153060609002799277),(1040,140754468872412),(1041,1080995317913796785),(1044,3726679198785180246041),(1049,141304359002208),(1050,141304223744096),(1053,13134568226422339739683),(1055,9445872513900143747292),(1056,148),(1063,11806208974137992618001),(1065,11806353092076122800153),(1067,1153061708514549982),(1073,1715922041267847188),(1074,16778936467),(1075,1896074823731028036),(1077,1286291),(1081,1603340847750488105),(1083,13134644787616005070889),(1084,9445818439364708245664),(1086,2892057),(1090,4169428086949006385193),(1091,1499315),(1092,10330361346456203501573),(1094,5192928283519811308399118393860254),(1096,3023169),(1097,11806353092076257116191),(1098,1607853793696514108),(1100,137453383622834),(1101,13171484201777543544857),(1103,140754468831467),(1104,9445602261633785397393),(1105,128657156366540),(1107,111225344864159682825420845),(1109,2804112281281264459785),(1111,11806479192865823391789),(1113,1711436585461702716),(1114,229254953140309),(1117,1878060425221546052),(1118,860287595661549730),(1126,9445881521099398504607),(1127,9408965510005369086167),(1131,11584834533905108541466),(1132,1139543212782469324),(1133,139104396091610),(1134,139104127590618),(1138,14295515285),(1139,990910679573217442),(1140,1711436584656052269),(1142,101167284011036),(1143,4612172453920414867481),(1145,37783101313559910164963353),(1146,37782769240638638900346925),(1149,1878069771338743868),(1151,229256563884124),(1152,1603340847884836900),(1153,14160674900),(1154,1153060609606901933),(1155,16175161573),(1156,89464680079549716725309476),(1157,8117409654633701548180),(1159,1139543211641413805),(1160,139104396026052),(1162,1711436584387567645),(1167,9445881505694423179319),(1169,12349366420),(1170,1153060609606951147),(1174,1531274456545304595),(1175,12550865044),(1176,141295700803680),(1177,140754468946125),(1178,1153060609606893781),(1179,125908377247917),(1180,138554573095021),(1181,1053968221517553861),(1184,128658230165717),(1185,1148555909394112725),(1188,1884374),(1191,1062978170289602773),(1192,1589806406616612896),(1194,127006882062499),(1195,140203907670230),(1197,9445818464107209826449),(1198,1153054011731837073),(1199,89070979195029),(1201,139103926198300),(1202,1153061708313092311),(1203,132507057823962),(1204,106114550341785),(1206,1148548761561784510),(1210,140754468831419),(1211,1711436584387616797),(1215,11806479192865823367209),(1216,15435898921),(1217,1212474),(1219,102814874484780),(1220,9335106469518751998149),(1221,11806479210458210877469),(1222,1507481),(1223,1384601),(1224,14295695513),(1227,140754468700347),(1228,1499284),(1229,21),(1230,10920927390935567114248),(1231,137451705688234),(1235,102814336778268),(1238,13134568225872583958569),(1243,12544168813476163264525),(1248,8389140541)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478501,get4 s2478501 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478501 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b2c2a2858b0ad5 0xce00380e90ab2 0x1b5446e880f0f65 0x17242a186cf0d02) (w 0x15b436c87e50c32 0x1aec2a2856b0b12 0x1c07485590d96 0x1b02019c0330da6)) (q (w 0x1acc01982b50f5e 0x2600480070d92 0x24003810f0d91 0x228c29b40098d5e) (w 0xce130847f09ba 0x121c1a1804300ad 0x10e00386bb0d92 0x17606288cf0681))) (q (q (w 0x1b4c02e80430dad 0x1b2436c89071286 0x38449d4043800e 0x76c28f82b30902) (w 0x241c4a180330b0e 0x1154219891f04be 0x262c16482cb0d82 0x1a3c346861d0caa)) (q (w 0x1b6402184050ac6 0x4cc35d80070d92 0x179a019c6b30582 0x4cc01980438462) (w 0x1b742d586b30582 0xf22019c0090d4a 0x1b24367890307a2 0x215c018835880bb)))) (q (q (q (w 0xc6282844312ca 0x24c42a086d712ae 0x1b6435d85710da6 0xd2404b80be80bf) (w 0x3c342847502fa 0x88411784951202 0x1a3c2da81330e56 0xb042b186890cbe)) (q (w 0x17c35284cb080a 0x1acc36e80330daa 0x1c42007c6bb0012 0x1b5c28285870866) (w 0xb2c3608551001e 0x187432a898b0592 0x10142b1868f0d1a 0xb0435d86d900be))) (q (q (w 0x1acc26580090d4a 0x3e36e80330daa 0x132c16081330085 0x1b7401986d5001e) (w 0x2600486b30d4a 0x1544007c25f0a6d 0x131c00587e48067 0x10e49289348017)) (q (w 0x1c3648399008d 0x2435d80570a8a 0x17401883428013 0x68400440318786) (w 0x17649d847c8013 0x262a02fc4c111e5 0x19616589150e02 0x27403280330d81))))) (q (q (q (q (w 0xe6435d80310da6 0x27436440318d92 0x247c2d5802c8067 0x1d9447240698886) (w 0x87c16586c10f9e 0x196430e88531316 0x270447984b50f56 0x101409980070d92)) (q (w 0xcc09980690da6 0xb2019c0071382 0x262a016c443123e 0x1f3c30e88e50c56) (w 0x158c360868f0aa2 0xb4369840500ca 0xcc49c809d0266 0x1b244e080310db2))) (q (q (w 0xb636e86bb000e 0x153c2a684d7129d 0x19c01680088063 0x5e00b86a4805b) (w 0x1b043e787f111c9 0x24d2019c2c90596 0xb42a28069920a 0x68400386c90012)) (q (w 0x1b240198008805b 0x2019c6bb000e 0x5bc10188b3002a 0x9fc15282a301a2) (w 0x2dc075855e8003 0x3c3608001054a 0x15c35d81df0732 0x11440098931002e)))) (q (q (q (w 0x181c30186bb0ae2 0x175c30a86ff0c26 0x1b244e083130c2e 0x25dc3524001800e) (w 0x1b4c00386c9009e 0xc4c30a86ff0002 0x2401986dd1382 0x2943644001805a)) (q (w 0x194498400f800e 0xc435286d50bba 0xc4c30a86230dfe 0x154436082b90596) (w 0x1aec00780010a66 0x1c36480090ae2 0x1abc10d86dd005a 0x150c48180468003))) (q (q (w 0x1abc10d86bb0a8a 0xa0a000c0070002 0x1f3a004c25d0516 0x8b40e3400f8106) (w 0x563aa879e8027 0x5e1a9835709e9 0xb61a9835709e1 0xc609d82c10631)) (q (w 0xce26382c70ac5 0x1b7a027c66104d1 0x18405440018002 0x199c09b40618186) (w 0x22cc1fd840b0e6a 0x1de265889480d7 0x1fea048c15f0651 0xa9415180cf01a2)))))) (q (q (q (q (q (w 0xc840af82e0812b 0x1d2c02140978652 0x1dc13440439042 0xce202803280ef) (w 0x9ca04cc74f10ed 0x2962998085052a 0x2aa00ac0151021 0x8b43c740a7857a)) (q (w 0x2ae26387c88153 0x1d72059c3f70ab5 0xf4c1dd40b58b12 0x95c17040bb8732) (w 0x3061918329017b 0x1fca061c9510f55 0x22431740d58032 0x38607680be81af))) (q (q (w 0xf02071c4cf0a4d 0x121c1a140eb8112 0x3d628286d681db 0x1b5a07bc48b0dad) (w 0x123436b40f98922 0x43e24786d681fb 0x1b5a088c4870a1d 0x142c36b41138a02)) (q (w 0x48e28686d6822b 0x1b5a096c5070dad 0x65436b4137833e 0x4fe0cc86d6827b) (w 0x1b5a0a2c19d0dad 0x233436b40c5818a 0x56e4aa86d68297 0x26020afc4871291)))) (q (q (q (w 0x1ddc36b416f890e 0x5ce243882282e3 0x2520bcc2930651 0xe408f40958576) (w 0xf2001c00303a2 0xc8c106811700a6 0x2ee04480ba80a7 0xba208fc3890b8d)) (q (w 0xb9c4b4417b8522 0xc4a0bec17b0642 0x14da0bfc2cf0256 0x19ec04a418584ce) (w 0x62e07a857e812b 0x646131839d0a6d 0x5f40a6c14d0485 0x64e44d87a482fb))) (q (q (w 0x17ba0cac1811021 0x17dc48441978132 0x66e07a85808333 0x14ba0cec2450df1) (w 0x100c22c419f86fe 0x12421a41a58702 0x1b4a024c45908aa 0x57436941c38b32)) (q (w 0x71e2c986d282bb 0x1b4a0e4c5950da5 0xf5c36941cd8836 0x7562cd86d283a7) (w 0x1b4a0abc1570da5 0x163c36941d7883a 0x76e20f86d283b3 0x1b4a0f0c4210da5))))) (q (q (q (q (w 0xe3436941e38832 0x7b622186d283cb 0x1b4a0f8c4410da5 0x117436941f5888a) (w 0x7f622f86d283ef 0x1b4a0ffc3930da5 0x119c369420388c6 0x83623086d28413)) (q (w 0x1b4a107c3d50da5 0x58c369421187a2 0x85620686d282c7 0x1b4a10bc40f0da5) (w 0x54436942198822 0x53e0a786d282a3 0x1b4a0b2c1650da5 0x11a4369416182c2))) (q (q (w 0x88623586d28437 0x1b4a111c46d0da5 0x1144226422788de 0x8be22883948457) (w 0x10ba11ac4510859 0x11440b4424588a2 0x5fe15b817e82d3 0x2a0bec29102f9)) (q (w 0xd4c02e400b8586 0x35624d80d480bb 0x252123c49d0605 0x4b429640958576) (w 0x15aa127c03d0486 0x76c2b74257839a 0x88402a821a84c7 0x7940f1821a80ab)))) (q (q (q (w 0xfb41f785368437 0x9b61f383e884cf 0x98a0bdc17d02f5 0x8541ac417d8386) (w 0x1cea131c1e30387 0x44c071427d8112 0x9fe483894081c7 0x5441274287842a)) (q (w 0x322127c1d502ca 0xd62064c089052a 0x14b20edc21703b6 0x7fc11342418482) (w 0xa363c9883e8513 0xa460a881650079 0x15aa14fc23f0a55 0xd5c2774217842e))) (q (q (w 0x7fc29742a186a6 0xabe2e684848553 0x3da15ac2cf1125 0x34c37142d18682) (w 0x9140b140d181a2 0x27e12e809e85a7 0x62a16ac79306e1 0x7342b3418b83e2)) (q (w 0xb6e14b874885b3 0x6ea16fc1d30779 0x75443c41bb827e 0xba6265856285cf) (w 0x60413487a701a9 0x74c0e6807e81ab 0x93e127822280ff 0xbdc17c815301b5))))))) (q (q (q (q (q (q (w 0x154403d82550eda 0x36e00687ac80f7 0x3f20a9c39d0009 0xf8411542558956) (w 0x34c06787348457 0xa3c04f80a2819f 0x34e1a0810e813f 0xfc2100c37f0401)) (q (w 0x132c477411d823a 0x1cdc472863285e3 0x66a179c6af0526 0x544121419b83b2) (w 0x14e029832083b3 0x75419181d90641 0xe6410883ba83b3 0xbfe0d086ba85eb))) (q (q (w 0x113a180c6911039 0x4dc06942338466 0x8be4ad822e8607 0x50e09881430b7d) (w 0xb7e1cc808905bd 0xd3a184c2110e2d 0x6424e87f5023e 0xc2e12686b2823f)) (q (w 0x64250832d0b89 0xc4e1ff855a861b 0xc5e0a082370185 0x131c05587230ac5) (w 0xcce3c987428157 0x1b6219ac0070d2d 0x128436a433b8946 0xa344c482d4867b)))) (q (q (q (w 0x137c359428d9222 0xd1640f86b28687 0x1a52029c0530509 0x8b44534285801a) (w 0x9341bc890e868f 0xb9c359424d89da 0x146c022845685cf 0x7cc35940458716)) (q (w 0x73e0e786b283e7 0x1582199c3330d65 0x1d94359434990c6 0xd4e149892e869b) (w 0x1aca125c24b0d65 0x13a435942498492 0xd7e27186b286bb 0x1aca0fdc1fb0d65))) (q (q (w 0xbc359436189d6 0x7e60fc86b2805f 0x1aca12cc1df04b1 0x77c27841d183a2) (w 0xd960ef84f486c7 0x1aca1b3c1df09e5 0xac359423d847a 0x8fe11f86b28057)) (q (w 0x1aca1b7c7d70d65 0x21e435943718eae 0xdee49b86b286e7 0x1aca1bec7f10d65) (w 0x1cc435940398072 0x10602086b28703 0x1aca1c3c8170d65 0x1fb4359406980d2))))) (q (q (q (q (w 0x5e0ef80168713 0x1aca1c5c9050d65 0xc359419d833a 0x1ee03d86b28007) (w 0x1aca14fc29f0d65 0x77c016437986f2 0x77e12686b2805b 0xe2a08fc32d023d)) (q (w 0xcd4362424d8a8e 0xcb445d85ee866b 0xe36041853a8717 0x4ec20287051315) (w 0x14c40018152871f 0x1eac43e87988007 0x169409785a882a7 0xc8c0a68096825f))) (q (q (w 0xe4c05e80968727 0x2f616382f0812f 0x30617081650181 0x16fc01281c50c4d) (w 0x7bc0f382cf059a 0x1874300830f0042 0x132c16388fa804b 0xb860ef8358859f)) (q (w 0x1a9c1ac824906f1 0x151c2a4834505c2 0x9261af856901b6 0x62419a88290d41) (w 0x1d9a0c4c0b103b6 0x151c1a2818903be 0xccc02186c901b6 0x626124835f0ad2)))) (q (q (q (w 0xa5405282d306e5 0x15241a281df0d32 0x624021835f0ad2 0xd7c2b480db0d8e) (w 0x36e03286ba814b 0x198423b41898dba 0xe44af890a83bf 0xe1cd80028073)) (q (w 0x2002124c2c305d1 0x3040ec42d38112 0x195c35240c183aa 0xba644887da85c3) (w 0x23920aec15d0d49 0xa6e13b829b0e6e 0x77611684c703b9 0x1a92178c1d70d49))) (q (q (w 0x1e843524087810e 0x12199c06d010a 0x22c35243359012 0xd7e00686c6868b) (w 0x4b6096813f01f9 0x13440e481f70a4d 0x2d628184d1016a 0x72405a85030afd)) (q (w 0xe6c37a40b58a8a 0x15ac05a81da827f 0x33a05ac1c90a8a 0x33e15188d70382) (w 0x5f646d817d06b1 0x7240be84d1113d 0x2d41af86de82fb 0xbd405640b582fa)))))) (q (q (q (q (q (w 0x85a030c11700c2 0x2b605a85490392 0x24c205ac54f0315 0x45e28981d506be) (w 0x1a9201cc1570071 0xb143524157882a 0x62e20b86a482fb 0xcdc089822f01c5)) (q (w 0x2b448884db051a 0x1b1c0b786dd0b2e 0x1ffa071c33b0146 0x221c0ad80050106) (w 0xa42041c6df02da 0x239c11080fd028a 0x51612782110a42 0x101409a80b90ac5))) (q (q (w 0x1b4045808f0d4a 0x5b2045c3bb0796 0x22c32080b98516 0x2ec34c8019028a) (w 0x15541f186c1057a 0xd04407853704da 0x1b1c36f80e30106 0xd0c25a816f0146)) (q (w 0x20e19e89670736 0x28e24183b504ed 0x2ec34c80190115 0xe6c44c826d07c6) (w 0x51615e86c08117 0xb4444c808b0aaa 0x45c28f880f0146 0x12d41a189670106)))) (q (q (q (w 0x11fc19e816f01c6 0x20e33e833b067a 0x25a045c0dd0d75 0x20c19e4097852a) (w 0x28e06d86c08107 0x16206dc1070d49 0x38e0cd814b111a 0x3436f8117060e)) (q (w 0x1ee03d86a4820f 0x53c113820f00ad 0x134c0f2829f03ea 0x3d407180b50ec2) (w 0x1b040c481170a82 0xc1c00686df0d76 0x1b7c162807a81c7 0x1a4a03dc35f0d8e))) (q (q (w 0x1b640fc81bf00e2 0x1c636386bb0596 0x2140a3886b0fa9 0x7ec352803b0416) (w 0xa7403882b703f2 0x1b1c14b873d05c6 0xabc4c682950e1a 0x74403e403b874e)) (q (w 0x1b02038c7cf03f2 0xe9c15780710076 0x1f40e882b08077 0x1b0412f87cf04ce) (w 0x40436e854f0efe 0x8dc01d84b506ba 0xb8c35d870d0db2 0xd7c36f86c70e7a))))) (q (q (q (q (w 0x1dfa01dc98d052a 0x1a92038c6dd1272 0x20cc4208085062a 0x1b6411b80710e5a) (w 0xec1af86df0e7a 0xb8c35d86c10596 0x4064c682950d8e 0x1a9407187ad0081)) (q (w 0x1b7c36382e3010a 0x21044c6829506be 0x12c3b640e38202 0x7441be834d03f2) (w 0xe4352404b8aa2 0xe61ff83f30812 0x38c025807d0f9d 0x263414a835f0dbe))) (q (q (w 0x1b6449882a88097 0x144c11b807081c7 0x153c370810680e3 0xae42a086d909a6) (w 0xb8c35d829d00e2 0xd7c36f86c70e7a 0xec36a898d052a 0x21ca038c6dd0096)) (q (w 0x12d42b186890cbe 0x1a9201cc6dd0072 0xe403d82c5130e 0xec36a86c70e7a) (w 0x1c436086dd0096 0x134a01cc98d052a 0x1b7c36c8931016a 0x265c33b883280e3)))) (q (q (q (w 0x1f44d381d1021a 0x12c1c384b50f9e 0x1b6424f86c7046e 0xd7c36f87ad0082) (w 0x263439e8039052a 0x1bb201dc03b0daa 0x214352881b0802 0xb2c197873b00da)) (q (w 0xb8c35d803b0d82 0x203c4c682950d8e 0xec41982168077 0x12c01c87ad070e) (w 0x263414a835f0dbe 0x74c10a83ba8073 0xe34002403b8736 0xe4364804184fa))) (q (q (w 0x8a412380308073 0x1ee11785268097 0x8a404c8615115d 0x640cb899c816b) (w 0x1dfc35d41018d8e 0xcf447a41078d8e 0xffc15e8473021b 0x52e0f686de828f)) (q (w 0x1e6405f805b0ba1 0x71406f405b8032 0x19fc0a187350b72 0x12e418c8131086e) (w 0xc435a82b50e6a 0xc61188311059a 0x22f202ec35500b9 0x153c4b688090dea)))))))) (q (q (q (q (q (q (q (w 0x3141a0839904fe 0xcec0b7805901ea 0x1b7202cc0830352 0x20e25a84cb0ad2) (w 0xa2c12e80530011 0x3cc01180d080a7 0x22641a0402381e2 0x3160f886de817f)) (q (w 0x158a068c1d301d5 0x37e1f981d702fa 0xa075c5310779 0x34000400384be) (w 0x3c624f83468003 0x69a079c2c5071d 0xb140354143858a 0x33e15d80ce80d7))) (q (q (w 0x1b7a0a7c54d0dbd 0x163436f415b8a9e 0x5f62c486de82df 0x1b7a0c4c5910dbd) (w 0x140c36f40f581ea 0x69e28486de8337 0x1b7a0e0c2eb0dbd 0x48c36f41c585ca)) (q (w 0x72622586de8247 0x1b7a0e8c4470dbd 0xbec36f41d785fa 0x7b617686de83cb) (w 0x1b7a0f8c2ef0dbd 0xbdc36f41f985f2 0x83e22486de8417 0x1b7a08ac1150dbd)))) (q (q (q (w 0x7d436f41c7838e 0x85e2c286de83eb 0x1b7a117c5810dbd 0x15fc36f42478b06) (w 0x99e2c386de849f 0x1a9213ec5710609 0x10ac35240d981b2 0xa7621386a4851b)) (q (w 0x1a92017c02f0d49 0x2043524085810a 0xa8e21486a48103 0x1a920aac1550d49) (w 0x3ec352415982b2 0xae01586a481f7 0x1a920a4c1490d49 0x78435242198432))) (q (q (w 0x40e08186a483c3 0x1a92082c1050d49 0x3a407240ff81fe 0x236074808c81cb) (w 0x9120b3c0e902cd 0x3a40b4424581d2 0x5a6106852e81d3 0x13dc009868701e1)) (q (w 0x83607c80f7030e 0x93c087814b0681 0xb3c17842a9822a 0xbc41e042af87e6) (w 0x3941594087810e 0xac601580da81cb 0xf2a082c02b0209 0xace1cc82110296))))) (q (q (q (q (w 0x15ba087c0f5021d 0xa342b742b587e6 0x8c09c80ce851b 0x5ac19e84bd05ba) (w 0x5ec03e823b0d76 0xaec36a80ad0162 0x1bc40368597014a 0x18fc31d86070bca)) (q (w 0xa5413983330c6a 0x1a62011c6d5015a 0x1e5435780231052 0x25d429986d50d82) (w 0x1ed449982b5051a 0xb54056835b09c2 0x8e1ac85970d92 0xd5408984d100f5))) (q (q (w 0x8e2cb80ad0046 0xc84096811904f9 0x2004149835302f2 0x1e7203dc2530b2e) (w 0x1b5405281810106 0x2b436484010b2e 0x165c0c5856a80fb 0x8404a40cf8a92)) (q (w 0x182c2ff82bb05ba 0x20c0c088670d82 0x29419686bb012e 0x1d436a80dd0d32) (w 0x1b24067807d00f2 0x15242cb82d5067a 0x1d0413e40218046 0x13419081190376)))) (q (q (q (w 0x94c03d829302f2 0x842cb86af0342 0x842cb80428043 0x8e092811c8043) (w 0x13627083910a55 0x15ac2b483e111b1 0x7b4121803d009a 0x3d4117824f03e2)) (q (w 0x862cb80210f5a 0x9840ba83b304ed 0x1e60a286dc809b 0x85c07b81c90681) (w 0x3d40c4824303e2 0x56c0a7835880f7 0x68c026823480fb 0x93c0f683e103ee))) (q (q (w 0xdac296807d045e 0x840c480f500f6 0x1abc1868698809b 0x5b4026407b8daa) (w 0x20e0ba81a2809b 0x2ba00bc67d002d 0x7fc00d409585be 0xb9a00dc52d037a)) (q (w 0x49c12040a58522 0x33e127822f03ee 0x44e0f881ed0079 0xce208cc15d0651) (w 0x4761b284831322 0xd7a092c9910cf9 0x49e10e81a703b2 0x4b634c80070d8d)))))) (q (q (q (q (q (w 0x1b2209cc54101e9 0x5161ac8215025a 0x12ac1bb8127014a 0x2b408e80a5931a) (w 0xd9208ec3770956 0x2b41bb80a5050e 0x248c00240a58956 0xe8a046c08d024f)) (q (w 0xddc255835907c6 0x2941ac8219011a 0x2362558377023a 0x29625583770289) (w 0xa3c1af81390d75 0xfa052c08d014a 0x47604680a50516 0x29408e80b901e9))) (q (q (w 0xddc0e1408d811a 0x1205cc171014b 0x3f41a0839902ea 0x294256808d0172) (w 0x29605284ad0322 0xdcc1b281250035 0x14b4218820906ae 0x2b414982530232)) (q (w 0x2940ea808d06ee 0xdcc00b84308037 0x2b429282090232 0x5e0ea80a506ee) (w 0x43205cc0a50cf9 0x1b7435786d500f2 0x5c296830b0172 0x2341f980ad0182)))) (q (q (q (w 0x6c0ea80a50d92 0xa2c02680fc802f 0x5e00d808d002e 0x68401f401b8a72) (w 0x5c1f98077009b 0x93a00bc0ad0dba 0xf8c1f08117011a 0x6e00d835e811b)) (q (w 0x5c269408d811a 0x5e04689670daa 0x29612f81c50fdd 0x2b40528079002d) (w 0x2341bb835909a6 0x61c15440178036 0xcf40c08229035a 0x1aba052c2c300ee))) (q (q (w 0x12b408b80a5019e 0x6c1bb83590956 0xb0c2b0868f0bee 0x1b5426980170d8e) (w 0x2b436e808d12ce 0x15a00bc4b507e6 0x236127801b8296 0xc22052c14b049d)) (q (w 0x1c36440b98296 0x33e1ba80da8183 0x3f63e7837d11c9 0x8ba086c1cf0555) (w 0x96208bc0f50312 0x45c11783270246 0x47607a822e8233 0x49611882e90fc9))))) (q (q (q (q (w 0x2e36e800b0db1 0x45a07ec26501f9 0xab209cc11300fa 0x33c29a406380c6) (w 0x994105810c819f 0x9940fc8062821b 0xb2416b80fc80c7 0x5161c2830081fb)) (q (w 0x2282016c02d0489 0x704029416b82ca 0xa7401780da80a7 0xf40ac8324805f) (w 0x97c086806306e2 0xd1417880ce80c7 0x43612f810c819f 0x14aa0b8c265048d))) (q (q (w 0x90a0bac223002e 0x554191832903e2 0x2420aac189052a 0x44c19240918486) (w 0x6460e2822e82f7 0x21020d1c1f506e1 0x1c34c41bb810a 0x4b409086c8837b)) (q (w 0xcf4080412d8376 0x95a080c6990daa 0x5a20ddc7ad106a 0x7d4062823f09a6) (w 0x53c0cd80a4818b 0x88402a816682d3 0xd640ad82150046 0xe64108821b02d2)))) (q (q (q (w 0x1a62011c14b0566 0x102447a40558326 0xb1419e86d50072 0x59e36486c7025a) (w 0x7bc19689b70029 0x199433186010b62 0x1b642618181032a 0x1b7411482c1015a)) (q (w 0x1b24363812d0072 0x1c34c81670daa 0x79a00ac6c70d92 0x180432f81070396) (w 0x17ec3478689051e 0x4401a806b0196 0x6d4094812b040e 0x17bc11c83190026))) (q (q (w 0x60405a80990c2a 0x8dc26080890072 0x4e16281d3093e 0xd60c081970359) (w 0x3d401a818701a5 0xe426581810ef6 0x2ec0b48262806b 0x8a437d86bb006a)) (q (w 0xe419e86d91262 0x1b1c09686d50026 0xa040574013802a 0xc3c09480c70196) (w 0x6d40fa82c90022 0x18742fb824f045e 0x11ec1ac86650956 0x2ec068832b0ebe))))))) (q (q (q (q (q (q (w 0x20d40e6807f05b2 0x60416084c30f5a 0x22401c86dd0076 0x4b436a849f046e) (w 0x5400981d30d8e 0x1b7405686d8806b 0xa6a009c013006a 0x108c34c403584be)) (q (w 0x8c02b406b858a 0x1b5400a806b0db2 0x1fe09686c70026 0xe13280030a6d) (w 0x8bc10b80c501d5 0x38c01e4099802a 0x2640eb81e5047e 0x1c407a830311ca))) (q (q (w 0x5449886d90046 0x57a038c12d0026 0x1c449886d90046 0x4b400980150d76) (w 0x1ac498807f0202 0x4b436386d50026 0x540dd86dc8027 0x9e2009c6af0026)) (q (w 0xa2200ac0850e7e 0x6f4364402382c2 0x6a40d0806680d7 0x1fe4c7801280e3) (w 0x60d480010d31 0x4e03f86c70026 0x18a01cc0390d31 0xfcc1864063838a)))) (q (q (q (w 0x1fe113822106fe 0x7605882030039 0x20407382a103f5 0xac00e80db020a) (w 0x5740f8811306e2 0x144c00981c700c6 0x88c3048200803b 0xd640c681e1023e)) (q (w 0x13dc08881b30212 0xdc411e815b029e 0xc941238217043e 0x641c5807f003a) (w 0x15c0a583c302ba 0xe400981c70d92 0x127c36e84c10a26 0x88a00ec6af0daa))) (q (q (w 0x44c0ff80e3002e 0x7436c830b064a 0x5740e380570296 0x14c35d40178026) (w 0x4c0e38017003b 0x5e009815d019e 0x3d41bf801b02e9 0x8b42e586d9069e)) (q (w 0x11ec0da8663043e 0x6419680d50716 0x60400981c7067a 0x1a6436a86dd0996) (w 0x57436486af05c2 0x71c00e80170026 0x4c0ae80cf0026 0x197c196847a802f))))) (q (q (q (q (w 0xb1c19e85610d12 0x1b5401c81810996 0x68c0b8401b8812 0x7140868291064a) (w 0x21cc364407f838e 0x10242b086890cbe 0x1ea040c2bf0d92 0x4c18581c7033e)) (q (w 0x1b0404084b51272 0x102400986d500fe 0x1b74364801b0162 0x1e7203fc0170d5e) (w 0x1d403f81810996 0x1b7436484090036 0x6e00b86d50d5e 0x52c15980610441))) (q (q (w 0x26c07087d280c3 0x53c08a80a480ff 0x1840f1821506b2 0x21602b80818422) (w 0x4c0e380b104f6 0x7401c801b0a82 0x34200ec013038e 0x1d3c157847b0656)) (q (w 0x8a04cc4cb0302 0x7c408980af0296 0x87c11683270db2 0x19a2011c163038e) (w 0x2240e9814f04c6 0x2be08981188137 0x74c06480370129 0x63c057403782c6)))) (q (q (q (w 0x8c0d7809b006e 0x32c00880990bde 0x3240448747067a 0x6040e3827b052a) (w 0x4c0b186d50d5e 0x1aea008c69903a6 0x4c34c801105a6 0x4600e86dd0036)) (q (w 0x17d4167878500fd 0x1b62011c0190bde 0x19d40c3822d021e 0xd0400c80230362) (w 0x1b3c36a8181067a 0x71c058827b0102 0x9944cf40238026 0x1abc2a08022806f))) (q (q (w 0x4dc47288008047 0xcfc00981c10012 0xb1c00880230d76 0x6c35786dd003a) (w 0x8ba004c6d5002e 0x22008c14f022a 0x5aa00bc14b00e2 0x40a00dc1c70526)) (q (w 0x6c089401d819a 0xc8a00dc0090026 0x71c34c829902c6 0x8e00d80090026) (w 0x1c600982930011 0x4c0e3815d0645 0x1dd203fc0710036 0x206191832102a2)))))) (q (q (q (q (q (w 0x1d4204832d0691 0x8440f1806080eb 0x18403a86c880c3 0xd6415f819d0996) (w 0x9940ad814f0d82 0x5c0d081c7048e 0x240d486d50026 0x1fc01180b10036)) (q (w 0xd6429f801080c3 0x1d61cb8223042a 0x3e404ac13d11c9 0xda41238531077e) (w 0xd540f181730446 0xc9c129825100ea 0x6da03ac1c7042e 0x1d40a882910eea))) (q (q (w 0x71c36782170682 0x67405e86c90026 0x8c038807f00c2 0x71c36a80170036) (w 0x2636e80090026 0x1aec0ed84ab0119 0x4c0e385690ad6 0xd8a00bc0090f5a)) (q (w 0x6e2b489330956 0x5e009828b002d 0x20410b81fd0ad5 0x8e3d681c70646) (w 0x6c05281c100cd 0x44c0b283290496 0x1eb405680170046 0x2600981c70012)))) (q (q (q (w 0x1b02009c123045d 0x79c16481bf006e 0x1a3c30e8601115e 0x132c12482c30efe) (w 0xffc01c82290302 0x1b2400486dd0d76 0x5e36386af0daa 0xeac0d583311155)) (q (w 0xb241028283030e 0x18e445781ef03ce 0x4c430e86010bee 0x24c3478689051e) (w 0xb0c12486990286 0x8a412e83ff0996 0x1b5436e80390302 0x5c36386c90012))) (q (q (w 0xda00bc0170342 0x25fc0f382c9037e 0x23a4347861d0c02 0x8a426582c30302) (w 0x8c08386c08047 0x1b5401c82290996 0x1bec00b40238d8e 0x1abc36e86990046)) (q (w 0xd14058879a802f 0x5c36380070d92 0xd601a80a28047 0x1242d184bb1075) (w 0x1e6402d888900de 0x16fc20284a1034a 0x214c427817f0cfe 0x18742da865f0caa))))) (q (q (q (q (w 0x245434786890d1a 0xd413d80030d82 0x1b54162880f0162 0x1c36480090282) (w 0x8a426581428007 0x1b5436380230006 0x1abc36e80170012 0x5e0be86d88007)) (q (w 0x1b22011c8e50f35 0x2401c86d50ea2 0x19e40cc820c806b 0x1b540c083410d02) (w 0x1a6413586bb0176 0x1b1c00480350546 0x1b6201ac0030072 0x15ac2b4818b11b6))) (q (q (w 0xc01a87ad002e 0x15a4016856a806b 0x12c36a402d9266 0x1b1c01c80350012) (w 0xc3c45a86148093 0x150408e804b8592 0x16e11487ad0d76 0x96c164806d0051)) (q (w 0x100409d822b048e 0xc0c00240298012 0x94332406181ea 0x236c1ee8061135a) (w 0x265c2b386c1096a 0x60411487ad0052 0x2436a82c10276 0x9402580a0804b)))) (q (q (q (w 0x16c04f828f0e92 0x8a436486d90802 0xb04004813b0daa 0x1a643638039006a) (w 0x960018049002e 0x94014c0430db1 0x960018049002e 0x109439c83b30f8d)) (q (w 0xe6c0c28022806b 0x1eb401a856d070e 0x1b2440780b10536 0x9400186c7000e) (w 0x8dc0c081448047 0x8c36384c3093e 0x8e01280090daa 0x1b2401180170051))) (q (q (w 0x9400186c7000e 0x7c07940038d5e 0x1f3c002806d06de 0x19436080fd001e) (w 0x203c0d482ff0de6 0xa003c0070d92 0x1b1c0018001131e 0xb439080048003)) (q (w 0x3e151856a8007 0x5e0f880910225 0x7e15d840500ed 0x5c190814d0645) (w 0x544c8802c802f 0x5c3d683070012 0x56000829502de 0x23b2011c0d70001))))))))) (q (q (q (q (q (q (q (w 0x8c01686d9110a 0x1eb40298017002a 0xa5400486d502de 0x7c36040158002) (w 0x1b640c48155012e 0x9a432f867103ba 0x2400a804d0dba 0x1ca00ac6d50002)) (q (w 0x44a00bc2930216 0x94c0bc83210dee 0xc000816f0526 0x1abc149810b002e) (w 0x1eb4000816f0012 0x5e029803e8007 0x44a00fc00102de 0x96190832902b2))) (q (q (w 0x400bc189002d 0x44c0a483228053 0xfe0278032806b 0x16ec0f480a9004d) (w 0x71401b8351037e 0x147436084f90706 0x29c05980f10466 0x18042fb86890ce2)) (q (w 0xfc11686650cbe 0x1b7449c86d904d2 0x1340c084970d32 0x400486d50052) (w 0x64200ac01f002a 0x14409c401f84ca 0x3d4129836d0a5a 0x1abc14980150312)))) (q (q (q (w 0x119436440278002 0x1b5436e82f30053 0x1b6400080030012 0x197c3fc4003804e) (w 0xde2b08689004f 0x436e80210db1 0x51c3604021802a 0xfe0c480f5003e)) (q (w 0xa92021c33d0005 0x76164831d003a 0xfcc00e8819022d 0x132c30586890ac2) (w 0xd1400080150daa 0x132c1a2802704f2 0x1b24021855900f2 0x1b540048003007e))) (q (q (w 0x62407a801f0d82 0x760108001002a 0x10c00e8405006d 0x62407a801f00f2) (w 0xc00a80010012 0x1b5401084cb0ab2 0x20c12a401d8db2 0x8c016401f8732)) (q (w 0xb8436e816f0f5a 0x7428980010012 0x8e0b786dc8043 0x1b54261818100a9) (w 0x84001801d045a 0x1b743d6800e8043 0x401180210d92 0x243d6802c801f))))) (q (q (q (q (w 0x8c36e801d0a26 0x8aa007c00f0002 0x93c0f881ed003e 0x15ac0298363045e) (w 0x1eb42b489330036 0x6a400a80010012 0x1b7400e85130006 0x3e0008023001e)) (q (w 0x417081450d31 0x8b424f84c30302 0x7400486d50006 0x540ef8032802b) (w 0x130c0c08009001e 0xe001801d0daa 0x3e12689630ad5 0x24b4022812f08a9))) (q (q (w 0x1abc1498270802b 0x20a4364401b8002 0x1b540348039001e 0x40b780030012) (w 0x3e36e801b0f5a 0x760c4830b0049 0x94125803506e1 0x860018038803f)) (q (w 0x7ec01580fb02f5 0x7ea011c30b0312 0xac2012c1130056 0x92013c113063a) (w 0xb600080030616 0x150407a826d049d 0x9bc01184d302b6 0x134a011c189003a)))) (q (q (q (w 0x9401380ff07ca 0x44c18e802b0046 0x8ba011c01d0616 0x1ea012c4d302b6) (w 0x69c012852b06fe 0xc940a48159007a 0x3c00483ff0046 0xc2c0d480210162)) (q (w 0x62402986bb0036 0x8e00186d90002 0xb4013815709a5 0xd140008003003a) (w 0x69c0128528803b 0xc940a48159007a 0xc2c01186c9003a 0x400186d90312))) (q (q (w 0x93c0e88056803b 0x3d44ae84d302b6 0x14c35d81130a82 0x1b62011c6d90312) (w 0xa7a00bc001002e 0x134c1ac80e90722 0x4410b815b0236 0xc9400b80f5023a)) (q (w 0x624185801d0046 0x400180090db2 0x3fa00bc0210162 0x1f0c03681f3054e) (w 0x130418986830c0e 0x39c0a78864803b 0xbc07f815706b2 0x1b241a287c7004e)))))) (q (q (q (q (q (w 0xc6c18e802b003a 0x7c16481f10226 0x5200ec0630d82 0x13dc2198515044a) (w 0x1b440c822f048e 0x197c0c1883b0f86 0x1a24328866f0c72 0x13041ff831311fe)) (q (w 0x20640094015893e 0xd140a48159007a 0x7400a85410d92 0x6c00b80530d76) (w 0xc00780010042 0xfc2009c6d50012 0x3640ad8157041e 0xc94017837106b2))) (q (q (w 0x1f1c2a080110026 0x7400a86c9068a 0x2436a80530d76 0x6c0108001001e) (w 0x11a008c0170006 0xbc03e83450f8e 0x40088279063e 0x1b540148003068a)) (q (w 0x600b800f0012 0x4d4202806d02a5 0x260c15f805e8007 0x5c36a801b0006) (w 0x240108001001e 0x1b1c045853d0003 0x1c34000c001001a 0x9d404a81b88007)))) (q (q (q (w 0x2c43578293101e 0xd040e8827e8013 0x62403e80f7049e 0x36000805d01ea) (w 0x3e12f82651131 0x54a008c47f0001 0x4e20281351336 0x2c400981c70109)) (q (w 0x5b400686d90d76 0x2262004c009013a 0x4541b3400d80fa 0x120c07b833701ea) (w 0xcd2009c00108fe 0x56c00ac39b0746 0xdec1c08359002f 0x761af801b8002))) (q (q (w 0x120c1a083370019 0x3da006c0010026 0x3d402e807d017e 0x36407800c8027) (w 0x26004801d06be 0x200ec9070001 0x2436e40138026 0x2406b86988013)) (q (w 0x34142801a803f 0xb6c093400d850a 0xd7a00dc089052e 0x2401c4021803e) (w 0x9640780128047 0x187430080311305 0x2ac33c840307ee 0x3da013c38503ba))))) (q (q (q (q (w 0x24ec1a08029822a 0x74c17880870176 0xae00080890076 0x34c0fa821301c9) (w 0x145416484f704ce 0x1a2c30e85c912fe 0x3c26382290d1e 0xb612f8537073a)) (q (w 0x37c06880291275 0x6c0078341005a 0x22401d809b098e 0x37a007c0010056) (w 0x1a4c1a586150dfe 0x3c36082cb0e76 0x2704263802703a6 0x1aec35780590db2))) (q (q (w 0x8401180250d8e 0x7c00680890036 0x1a6a006c0010012 0x26004800d0082) (w 0x2006c4810001 0x120c000400f86c2 0x7e26a80008037 0x2010c93b0001)) (q (w 0x1e4c00040238cfa 0x9e1ae8000804b 0x2014c9670001 0x374004400180b2) (w 0xd64007800c8057 0x23944cc400f8042 0xbe2028316805b 0x3a018c15b027d)))) (q (q (q (w 0xd1439d400f8712 0x34c04782b28067 0x145407784f7016e 0x175c2e481eb0ac6) (w 0x185c30c85fd0dfe 0xcc09986290c2a 0x8dc2638019024a 0x1a6400086d91382)) (q (w 0x6fc00786c705fe 0x9ec016813702ee 0xd7c018825d0026 0x2401586dd0df6) (w 0x141db873a8003 0x9c012838d0ada 0x82002c027001a 0x4400d801f002a))) (q (q (w 0x60118001004a 0x14e400040098a82 0xa4010800c801f 0x37400486ba801b) (w 0x3b405c815e8013 0x4e00486c68023 0x1a001c0030db1 0x101400180c3043e)) (q (w 0x4cc00286dd1382 0x4c40780c10de6 0x2e402b40078072 0x30417f800f01da) (w 0x401c81a90026 0xbc0014007800e 0x48400286dd1382 0x1abc00980390182))))))) (q (q (w 0x3040088009000e 0x4009800f0072 0x7400b800c8007 0x3c2ac84050016) (w 0xe04e80030026 0x9429f89030a6d 0x203c1d380030dba 0x4c03586990002)) (w 0x1ac000800f0022 0x1180410026 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h44 h58 h59 h60 h64 h66 h82 h90 h94 h100 h113 h116 h122 h124
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u36 := (R (R (R Z4111 u60 60) u100 100) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have good : Claims4 f s2478501 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R u7 Z1137 7),Z2342,Z3534⟩,⟨(R u90 Z472 90),Z1373,(R (R (R Z2590 u82 82) u113 113) u116 116),Z3868⟩,⟨Z700,Z1603,Z2833,Z700⟩,⟨Z877,(R u36 Z2022 36),(R Z3259 u123 123),Z877⟩⟩,⟨⟨Z261,Z1184,Z2370,Z3644⟩,⟨Z529,Z1450,(R u36 Z2663 36),Z3965⟩,⟨(R u71 Z746 71),(R Z1654 u94 94),Z2888,(R u71 Z746 71)⟩,⟨Z961,(R u121 Z2106 121),Z3318,Z961⟩⟩,⟨⟨(R u7 Z335 7),Z1215,Z2411,Z3716⟩,⟨(R (R Z572 u28 28) u44 44),Z1514,Z2764,(R (R Z4062 u60 60) u124 124)⟩,⟨Z777,(R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103),(R u59 (R u57 Z3014 57) 59),Z777⟩,⟨Z1025,(R Z2169 u122 122),Z3385,Z1025⟩⟩,⟨⟨(R u65 Z415 65),(R u121 (R u90 Z1270 90) 121),Z2466,Z3780⟩,⟨Z644,Z1581,Z2793,Z644⟩,⟨Z802,(R u37 Z1910 37),(R (R Z3183 u58 58) u61 61),Z802⟩,⟨Z1080,(R u101 Z2304 101),Z3449,Z1080⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u7 Z1149 7),Z2348,Z3591⟩,⟨(R u90 Z482 90),(R Z1393 u123 123),Z2613,Z3876⟩,⟨Z705,Z1608,Z2841,Z705⟩,⟨Z919,(R u36 Z2030 36),Z3292,Z919⟩⟩,⟨⟨(R Z270 u5 5),Z1193,Z2374,Z3656⟩,⟨(R Z540 u67 67),(R Z1494 u94 94),(R (R Z2722 u49 49) u61 61),Z3992⟩,⟨Z758,(R Z1658 u94 94),(R Z2907 u116 116),Z758⟩,⟨Z970,Z2135,Z3325,Z970⟩⟩,⟨⟨(R u7 Z344 7),Z1221,Z2424,Z3750⟩,⟨Z595,Z1553,Z2770,(R (R Z4137 u60 60) u124 124)⟩,⟨Z787,(R u36 Z1831 36),(R u121 Z3137 121),Z787⟩,⟨(R Z1046 u5 5),(R Z2217 u123 123),Z3401,(R Z1046 u5 5)⟩⟩,⟨⟨(R u65 Z431 65),(R u121 Z1277 121),Z2482,Z3806⟩,⟨Z652,Z1585,Z2797,Z652⟩,⟨Z806,(R u101 Z1932 101),(R (R Z3206 u94 94) u122 122),Z806⟩,⟨Z1099,(R u101 Z2316 101),Z3477,Z1099⟩⟩⟩,⟨⟨⟨Z141,(R u71 Z1165 71),Z2359,Z3613⟩,⟨Z494,Z1426,(R (R (R Z2644 u113 113) u116 116) u123 123),Z3881⟩,⟨(R u7 Z719 7),(R (R Z1628 u28 28) u64 64),(R Z2856 u103 103),(R u7 Z719 7)⟩,⟨(R Z943 u3 3),Z2053,Z3299,(R Z943 u3 3)⟩⟩,⟨⟨(R u7 Z304 7),Z1197,Z2380,Z3665⟩,⟨Z546,(R Z1498 u94 94),(R u101 Z2742 101),Z3998⟩,⟨Z768,Z1729,(R u121 Z2940 121),Z768⟩,⟨(R Z994 u28 28),(R (R Z2143 u44 44) u58 58),Z3337,(R Z994 u28 28)⟩⟩,⟨⟨(R u71 Z367 71),Z1225,Z2435,Z3759⟩,⟨Z605,Z1557,Z2781,Z4145⟩,⟨Z794,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u121 Z3144 121),Z794⟩,⟨Z1054,Z2250,Z3427,Z1054⟩⟩,⟨⟨Z444,(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),Z2487,Z3828⟩,⟨Z675,Z1590,Z2802,Z675⟩,⟨(R (R Z833 u25 25) u49 49),(R u101 Z1936 101),Z3211,(R (R Z833 u25 25) u49 49)⟩,⟨Z1112,Z2325,Z3510,Z1112⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),(R u71 Z1172 71),Z2366,Z3617⟩,⟨Z500,Z1437,Z2654,(R (R Z3957 u60 60) u124 124)⟩,⟨(R u71 Z739 71),(R (R Z1632 u28 28) u64 64),(R Z2883 u64 64),(R u71 Z739 71)⟩,⟨Z950,(R u121 Z2093 121),Z3306,Z950⟩⟩,⟨⟨(R u71 Z321 71),Z1202,(R Z2406 u39 39),Z3710⟩,⟨(R Z568 u44 44),Z1504,Z2757,Z4046⟩,⟨Z773,(R (R (R Z1760 u66 66) u97 97) u100 100),(R u59 (R u57 Z3010 57) 59),Z773⟩,⟨(R (R Z1020 u82 82) u116 116),(R Z2164 u122 122),Z3373,(R (R Z1020 u82 82) u116 116)⟩⟩,⟨⟨Z386,Z1231,(R (R Z2461 u44 44) u64 64),Z3764⟩,⟨Z629,Z1562,Z2788,(R (R Z4162 u60 60) u124 124)⟩,⟨Z798,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3158,Z798⟩,⟨Z1067,(R (R Z2273 u100 100) u124 124),Z3436,Z1067⟩⟩,⟨⟨Z458,(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),(R (R Z2565 u49 49) u58 58),Z3832⟩,⟨Z685,Z1595,Z2807,Z685⟩,⟨Z865,(R u101 Z1940 101),Z3252,Z865⟩,⟨(R (R Z1127 u82 82) u94 94),Z2335,Z3519,(R (R Z1127 u82 82) u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u7 Z1141 7),Z2343,Z3572⟩,⟨(R u90 Z476 90),(R Z1389 u123 123),(R (R (R (R Z2591 u82 82) u113 113) u116 116) u122 122),Z3873⟩,⟨(R Z701 u94 94),Z1604,Z2834,(R Z701 u94 94)⟩,⟨Z880,Z2025,(R Z3260 u123 123),Z880⟩⟩,⟨⟨Z264,Z1187,Z2371,Z3651⟩,⟨Z531,(R (R Z1469 u25 25) u61 61),(R u36 Z2666 36),Z3972⟩,⟨(R u71 Z748 71),(R Z1655 u94 94),Z2894,(R u71 Z748 71)⟩,⟨(R Z964 u67 67),(R u121 Z2109 121),Z3319,(R Z964 u67 67)⟩⟩,⟨⟨(R u7 Z340 7),Z1217,Z2414,Z3718⟩,⟨Z573,Z1515,Z2766,Z4063⟩,⟨Z778,(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103),(R u59 (R u57 Z3015 57) 59),Z778⟩,⟨Z1028,Z2170,Z3386,Z1028⟩⟩,⟨⟨(R u65 Z418 65),(R u121 (R u90 Z1271 90) 121),Z2472,Z3782⟩,⟨(R Z646 u69 69),Z1582,Z2794,(R Z646 u69 69)⟩,⟨Z803,(R u37 Z1912 37),(R (R Z3184 u58 58) u64 64),Z803⟩,⟨Z1092,(R u101 Z2310 101),Z3452,Z1092⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u71 Z1158 71),Z2349,Z3593⟩,⟨(R u90 Z485 90),(R u90 Z1421 90),(R (R (R Z2641 u113 113) u116 116) u123 123),Z3877⟩,⟨(R u7 Z710 7),Z1609,Z2843,(R u7 Z710 7)⟩,⟨Z921,Z2031,Z3293,Z921⟩⟩,⟨⟨Z287,Z1194,Z2375,Z3658⟩,⟨(R Z541 u67 67),(R Z1495 u94 94),(R u101 Z2729 101),Z3994⟩,⟨Z761,Z1712,Z2909,Z761⟩,⟨(R Z991 u28 28),(R (R (R Z2138 u41 41) u44 44) u58 58),Z3327,(R Z991 u28 28)⟩⟩,⟨⟨(R u71 Z363 71),Z1222,Z2427,Z3754⟩,⟨Z598,Z1554,Z2771,Z4139⟩,⟨Z788,(R (R u36 Z1842 36) u44 44),(R u121 Z3138 121),Z788⟩,⟨(R Z1049 u5 5),(R Z2219 u123 123),Z3403,(R Z1049 u5 5)⟩⟩,⟨⟨Z436,(R u121 Z1279 121),Z2484,Z3823⟩,⟨Z659,Z1586,Z2798,Z659⟩,⟨Z811,(R u101 Z1933 101),(R (R Z3207 u94 94) u122 122),Z811⟩,⟨Z1100,(R u101 Z2317 101),Z3500,Z1100⟩⟩⟩,⟨⟨⟨Z155,(R u71 Z1167 71),Z2361,Z3614⟩,⟨Z496,(R u90 Z1431 90),(R (R Z2646 u113 113) u123 123),Z3943⟩,⟨(R u7 Z722 7),(R (R Z1629 u28 28) u64 64),Z2859,(R u7 Z722 7)⟩,⟨Z945,Z2057,Z3300,Z945⟩⟩,⟨⟨(R u7 Z305 7),Z1198,Z2382,Z3670⟩,⟨Z547,Z1499,(R Z2748 u113 113),(R (R Z4014 u60 60) u124 124)⟩,⟨Z770,Z1730,(R u121 Z2941 121),Z770⟩,⟨(R Z995 u28 28),Z2150,Z3338,(R Z995 u28 28)⟩⟩,⟨⟨(R u71 Z368 71),Z1226,(R Z2457 u44 44),Z3760⟩,⟨Z609,Z1558,Z2783,(R (R Z4150 u60 60) u124 124)⟩,⟨Z795,(R u101 Z1891 101),(R u121 Z3149 121),Z795⟩,⟨Z1056,Z2253,Z3432,Z1056⟩⟩,⟨⟨Z451,(R (R (R u90 Z1337 90) u94 94) u122 122),Z2541,Z3829⟩,⟨Z678,Z1591,Z2803,Z678⟩,⟨(R u65 Z849 65),(R u101 Z1937 101),Z3241,(R u65 Z849 65)⟩,⟨(R (R Z1123 u82 82) u94 94),Z2329,Z3512,(R (R Z1123 u82 82) u94 94)⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u100 100),(R u71 Z1174 71),Z2367,Z3618⟩,⟨Z503,(R Z1445 u124 124),(R u36 Z2657 36),Z3958⟩,⟨(R u71 Z740 71),Z1637,(R Z2884 u64 64),(R u71 Z740 71)⟩,⟨Z952,(R u121 Z2096 121),Z3310,Z952⟩⟩,⟨⟨(R u71 Z330 71),Z1209,(R Z2407 u39 39),Z3712⟩,⟨(R (R Z569 u28 28) u44 44),Z1508,Z2758,(R (R Z4047 u60 60) u124 124)⟩,⟨Z774,(R (R (R Z1761 u66 66) u97 97) u100 100),(R u59 (R u57 Z3011 57) 59),Z774⟩,⟨(R Z1021 u116 116),(R Z2166 u122 122),Z3380,(R Z1021 u116 116)⟩⟩,⟨⟨(R u1 Z389 1),Z1233,Z2462,Z3775⟩,⟨Z631,Z1563,Z2790,Z4163⟩,⟨Z799,Z1905,(R (R (R Z3179 u58 58) u61 61) u64 64),Z799⟩,⟨(R Z1072 u69 69),(R (R Z2274 u100 100) u124 124),Z3437,(R Z1072 u69 69)⟩⟩,⟨⟨Z467,Z1341,(R Z2567 u58 58),Z3854⟩,⟨Z689,Z1597,Z2810,Z689⟩,⟨Z868,(R u101 Z1941 101),Z3253,Z868⟩,⟨(R (R Z1128 u82 82) u94 94),Z2339,Z3524,(R (R Z1128 u82 82) u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97),(R u7 Z1143 7),Z2345,Z3574⟩,⟨(R u90 Z478 90),(R Z1390 u123 123),(R (R (R Z2592 u82 82) u113 113) u122 122),Z3874⟩,⟨(R Z702 u94 94),Z1605,Z2837,(R Z702 u94 94)⟩,⟨Z883,(R u36 Z2028 36),(R Z3262 u123 123),Z883⟩⟩,⟨⟨Z267,Z1189,Z2372,Z3652⟩,⟨Z535,(R (R Z1470 u25 25) u61 61),Z2700,(R (R Z3977 u60 60) u124 124)⟩,⟨(R u71 Z749 71),(R Z1656 u94 94),Z2901,(R u71 Z749 71)⟩,⟨(R Z966 u67 67),(R Z2112 u97 97),Z3321,(R Z966 u67 67)⟩⟩,⟨⟨(R u7 Z342 7),Z1219,Z2418,Z3724⟩,⟨Z583,Z1516,Z2767,Z4073⟩,⟨Z780,(R u36 Z1824 36),(R u121 Z3132 121),Z780⟩,⟨Z1032,(R (R Z2192 u41 41) u44 44),Z3388,Z1032⟩⟩,⟨⟨(R u65 Z422 65),(R u121 Z1274 121),Z2473,Z3783⟩,⟨(R Z647 u69 69),Z1583,Z2795,(R Z647 u69 69)⟩,⟨Z804,(R u37 Z1913 37),Z3186,Z804⟩,⟨Z1097,(R u101 Z2311 101),Z3458,Z1097⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u71 Z1161 71),Z2356,Z3610⟩,⟨(R Z488 u66 66),(R u90 Z1422 90),(R (R (R Z2642 u113 113) u116 116) u123 123),Z3878⟩,⟨(R u7 Z713 7),Z1614,Z2850,(R u7 Z713 7)⟩,⟨Z922,Z2051,Z3294,Z922⟩⟩,⟨⟨Z288,Z1195,Z2376,Z3661⟩,⟨(R Z544 u67 67),(R Z1496 u94 94),(R u101 Z2734 101),Z3995⟩,⟨Z764,(R u36 Z1726 36),(R Z2910 u116 116),Z764⟩,⟨(R Z992 u28 28),(R (R (R Z2140 u41 41) u44 44) u58 58),Z3328,(R Z992 u28 28)⟩⟩,⟨⟨(R u71 Z365 71),Z1223,(R Z2430 u103 103),Z3756⟩,⟨Z599,Z1555,Z2773,Z4143⟩,⟨Z790,(R (R u36 Z1843 36) u44 44),(R u121 Z3142 121),Z790⟩,⟨Z1050,(R Z2220 u123 123),Z3424,Z1050⟩⟩,⟨⟨Z440,(R u121 Z1280 121),Z2485,Z3825⟩,⟨Z665,Z1588,Z2799,Z665⟩,⟨(R u1 Z814 1),(R u101 Z1934 101),(R (R Z3209 u94 94) u122 122),(R u1 Z814 1)⟩,⟨Z1101,(R u101 Z2320 101),Z3501,Z1101⟩⟩⟩,⟨⟨⟨(R u36 Z156 36),(R u71 Z1169 71),Z2362,Z3615⟩,⟨Z497,(R u90 Z1432 90),(R u36 Z2650 36),Z3945⟩,⟨(R u7 Z725 7),(R Z1630 u64 64),(R Z2881 u64 64),(R u7 Z725 7)⟩,⟨Z947,(R (R Z2059 u100 100) u103 103),Z3304,Z947⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1199,Z2383,Z3707⟩,⟨Z551,Z1502,Z2753,Z4041⟩,⟨Z771,Z1732,(R u121 Z2944 121),Z771⟩,⟨(R Z996 u28 28),Z2158,Z3339,(R Z996 u28 28)⟩⟩,⟨⟨(R u71 Z369 71),Z1227,(R (R Z2458 u44 44) u64 64),Z3762⟩,⟨(R Z621 u5 5),Z1559,Z2784,(R (R Z4155 u60 60) u124 124)⟩,⟨Z796,(R u101 Z1892 101),(R u121 Z3150 121),Z796⟩,⟨Z1058,Z2256,Z3433,Z1058⟩⟩,⟨⟨Z453,(R (R u90 (R Z1338 u82 82) 90) u122 122),(R (R Z2562 u49 49) u58 58),Z3830⟩,⟨Z679,Z1592,Z2804,Z679⟩,⟨(R u65 Z851 65),(R u101 Z1938 101),Z3246,(R u65 Z851 65)⟩,⟨(R (R Z1124 u82 82) u94 94),Z2330,Z3514,(R (R Z1124 u82 82) u94 94)⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u100 100),(R u71 Z1175 71),Z2368,Z3619⟩,⟨(R Z519 u3 3),Z1447,(R u36 Z2659 36),Z3959⟩,⟨(R u71 Z742 71),Z1638,(R Z2885 u64 64),(R u71 Z742 71)⟩,⟨Z956,(R u121 Z2100 121),(R Z3315 u124 124),Z956⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1210,(R Z2408 u39 39),Z3713⟩,⟨(R (R Z570 u28 28) u44 44),Z1509,Z2760,Z4049⟩,⟨Z775,Z1765,(R u59 (R u57 Z3012 57) 59),Z775⟩,⟨(R (R Z1022 u82 82) u116 116),(R Z2167 u122 122),Z3382,(R (R Z1022 u82 82) u116 116)⟩⟩,⟨⟨(R u1 Z398 1),(R u121 (R u90 Z1265 90) 121),Z2463,Z3776⟩,⟨Z632,Z1566,Z2791,(R (R Z4165 u60 60) u124 124)⟩,⟨Z800,(R u37 Z1907 37),(R (R (R Z3180 u58 58) u61 61) u64 64),Z800⟩,⟨(R Z1075 u69 69),Z2276,Z3439,(R Z1075 u69 69)⟩⟩,⟨⟨(R u90 Z469 90),(R u59 Z1360 59),(R (R (R Z2588 u113 113) u116 116) u122 122),Z3861⟩,⟨Z696,Z1598,Z2813,Z696⟩,⟨Z871,Z1957,Z3257,Z871⟩,⟨Z1129,Z2340,Z3528,Z1129⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R u7 Z1146 7),Z2346,Z3589⟩,⟨Z479,(R Z1391 u123 123),Z2594,Z3875⟩,⟨(R Z704 u94 94),Z1606,Z2839,(R Z704 u94 94)⟩,⟨Z917,(R u36 Z2029 36),(R Z3263 u123 123),Z917⟩⟩,⟨⟨(R Z269 u5 5),Z1191,Z2373,Z3654⟩,⟨Z538,(R (R Z1473 u25 25) u61 61),(R u37 Z2710 37),Z3984⟩,⟨(R u71 Z751 71),Z1657,(R Z2906 u116 116),(R u71 Z751 71)⟩,⟨(R Z968 u67 67),Z2117,Z3322,(R Z968 u67 67)⟩⟩,⟨⟨(R u7 Z343 7),Z1220,Z2420,Z3739⟩,⟨Z594,Z1520,Z2768,(R (R Z4076 u60 60) u124 124)⟩,⟨Z785,(R u36 Z1830 36),(R u121 Z3136 121),Z785⟩,⟨Z1038,Z2209,Z3390,Z1038⟩⟩,⟨⟨(R u65 Z424 65),(R u121 Z1276 121),Z2476,Z3801⟩,⟨(R Z651 u69 69),Z1584,Z2796,(R Z651 u69 69)⟩,⟨Z805,(R u37 Z1915 37),(R Z3205 u122 122),Z805⟩,⟨Z1098,(R u101 Z2313 101),Z3469,Z1098⟩⟩⟩,⟨⟨⟨Z61,(R u71 Z1163 71),Z2358,Z3612⟩,⟨Z493,(R u90 Z1423 90),(R (R Z2643 u113 113) u116 116),Z3879⟩,⟨(R u7 Z716 7),(R Z1627 u28 28),(R Z2855 u103 103),(R u7 Z716 7)⟩,⟨Z926,Z2052,Z3298,Z926⟩⟩,⟨⟨Z293,Z1196,Z2377,Z3663⟩,⟨(R Z545 u67 67),(R Z1497 u94 94),(R u101 Z2736 101),(R (R Z3996 u60 60) u124 124)⟩,⟨Z765,(R u36 Z1728 36),(R Z2911 u116 116),Z765⟩,⟨Z993,(R (R (R Z2141 u41 41) u44 44) u58 58),Z3331,Z993⟩⟩,⟨⟨(R u71 Z366 71),Z1224,(R Z2432 u103 103),Z3757⟩,⟨Z602,Z1556,Z2780,(R (R Z4144 u60 60) u124 124)⟩,⟨Z791,(R (R u36 Z1844 36) u44 44),(R u121 Z3143 121),Z791⟩,⟨Z1051,(R Z2222 u123 123),Z3425,Z1051⟩⟩,⟨⟨Z441,(R u90 Z1317 90),Z2486,Z3827⟩,⟨Z670,Z1589,Z2800,Z670⟩,⟨(R u1 Z823 1),(R u101 Z1935 101),(R (R Z3210 u94 94) u122 122),(R u1 Z823 1)⟩,⟨Z1102,(R u101 Z2322 101),Z3509,Z1102⟩⟩⟩,⟨⟨⟨Z158,(R u71 Z1171 71),Z2365,Z3616⟩,⟨Z499,(R u90 Z1434 90),Z2651,Z3954⟩,⟨(R u71 Z736 71),(R (R Z1631 u28 28) u64 64),Z2882,(R u71 Z736 71)⟩,⟨Z948,(R (R Z2060 u100 100) u103 103),Z3305,Z948⟩⟩,⟨⟨(R u71 Z320 71),Z1200,Z2389,Z3708⟩,⟨(R Z567 u28 28),Z1503,Z2755,Z4043⟩,⟨Z772,Z1755,(R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123),Z772⟩,⟨(R (R Z1018 u82 82) u116 116),Z2161,Z3372,(R (R Z1018 u82 82) u116 116)⟩⟩,⟨⟨(R u71 Z370 71),Z1228,(R Z2459 u64 64),Z3763⟩,⟨Z628,Z1560,Z2786,(R (R Z4159 u60 60) u124 124)⟩,⟨Z797,(R u101 Z1901 101),Z3155,Z797⟩,⟨Z1060,Z2262,Z3434,Z1060⟩⟩,⟨⟨Z455,(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),(R (R Z2563 u49 49) u58 58),Z3831⟩,⟨Z683,Z1594,Z2806,Z683⟩,⟨(R (R Z859 u82 82) u113 113),(R u101 Z1939 101),Z3251,(R (R Z859 u82 82) u113 113)⟩,⟨(R Z1126 u94 94),Z2332,Z3515,(R Z1126 u94 94)⟩⟩⟩,⟨⟨⟨Z247,Z1182,Z2369,Z3620⟩,⟨Z525,Z1449,Z2660,Z3963⟩,⟨(R u71 Z745 71),Z1651,Z2887,(R u71 Z745 71)⟩,⟨Z958,(R u121 Z2102 121),(R Z3316 u124 124),Z958⟩⟩,⟨⟨Z334,Z1212,Z2409,Z3715⟩,⟨(R (R Z571 u28 28) u44 44),Z1510,Z2762,Z4057⟩,⟨Z776,(R (R (R Z1791 u3 3) u33 33) u39 39),(R u59 (R u57 Z3013 57) 59),Z776⟩,⟨Z1023,(R Z2168 u122 122),Z3384,Z1023⟩⟩,⟨⟨(R (R Z410 u25 25) u41 41),(R u121 (R u90 Z1268 90) 121),Z2465,Z3778⟩,⟨Z635,Z1579,Z2792,(R (R Z4166 u60 60) u124 124)⟩,⟨Z801,(R u37 Z1909 37),(R (R (R Z3181 u58 58) u61 61) u64 64),Z801⟩,⟨Z1076,(R (R Z2299 u41 41) u61 61),Z3443,Z1076⟩⟩,⟨⟨Z470,(R (R Z1362 u25 25) u28 28),(R (R (R (R Z2589 u82 82) u113 113) u116 116) u122 122),Z3866⟩,⟨(R Z699 u94 94),Z1600,(R Z2831 u39 39),(R Z699 u94 94)⟩,⟨Z876,Z2011,(R Z3258 u123 123),Z876⟩,⟨(R u7 Z1132 7),Z2341,Z3530,(R u7 Z1132 7)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
