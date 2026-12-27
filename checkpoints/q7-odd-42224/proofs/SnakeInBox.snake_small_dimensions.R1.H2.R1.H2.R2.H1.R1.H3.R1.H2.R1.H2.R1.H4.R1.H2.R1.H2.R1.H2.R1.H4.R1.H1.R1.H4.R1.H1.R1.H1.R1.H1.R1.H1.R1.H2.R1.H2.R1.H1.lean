import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2458862 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3178765) (lf 155653) (lf 155653)) (lf 125905692565667) (lf 35738356211743) (lf 1144037465621446814)) (node (node (lf 2214731785) (lf 3244363) (lf 2214731785) (lf 2214731785)) (lf 8560118005452542083208) (lf 11953940561512800755716) (lf 9076870068535266394278)) (node (node (lf 819742003801809042) (lf 116559775957036) (lf 819742003801809042) (lf 819742003801809042)) (lf 16040583343) (lf 8707854109071898083468) (lf 69826438324271)) (node (node (lf 35736342749209) (lf 125358687682646) (lf 35736342749209) (lf 35736342749209)) (lf 105015777091735) (lf 977398781112287384) (lf 16980598971))) (node (node (node (lf 13221568645) (lf 3326235) (lf 13221568645) (lf 13221568645)) (lf 30239321546787) (lf 106115691405487) (lf 9445746397715736690848)) (node (node (lf 1812127763) (lf 3277151) (lf 1812127763) (lf 1812127763)) (lf 129205167022243) (lf 127008023060679) (lf 128108608659657)) (node (node (lf 12416458905) (lf 126455917625396) (lf 12416458905) (lf 12416458905)) (lf 97318390276241) (lf 6107619411) (lf 1007715)) (node (node (lf 12953329817) (lf 139653412798566) (lf 12953329817) (lf 12953329817)) (lf 106115288719513) (lf 9224371956933029675162) (lf 140754468946156))) (node (node (node (lf 9740205143287027277828) (lf 3195179) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 127005875298467) (lf 9371810785588483047582) (lf 1053968771944571042)) (node (node (lf 1253509) (lf 3219847) (lf 1253509) (lf 1253509)) (lf 3984766962290204688396) (lf 128106595147913) (lf 16040960235)) (node (node (lf 10805797005) (lf 109963645616186) (lf 10805797005) (lf 10805797005)) (lf 3959840787) (lf 14564368595) (lf 1728691)) (node (lf 11208532131) (lf 4501284810151336230938) (lf 16980353243) (lf 141304358887615))) (node (node (node (lf 11611021453) (lf 3277119) (lf 11611021453) (lf 11611021453)) (lf 468396903785332744) (lf 869299194036617376) (lf 1062975421309026468)) (node (node (lf 47830836387863) (lf 102265856147496) (lf 47830836387863) (lf 47830836387863)) (lf 4228259887) (lf 5436448781) (lf 13429788191944845590604)) (node (node (lf 4228112407) (lf 138551351017536) (lf 4228112407) (lf 4228112407)) (lf 32988906012708) (lf 8191327264458147414166) (lf 16577781975)) (node (lf 29140078370853) (lf 68723570860077) (lf 69825498701911) (lf 141304291655872)))) (node (node (node (node (lf 1204357) (lf 3244303) (lf 1204357) (lf 1204357)) (lf 125905692598437) (lf 34638576148527) (lf 53332690051105)) (node (node (lf 5436088337) (lf 3178833) (lf 5436088337) (lf 5436088337)) (lf 32438747504683) (lf 125908377215173) (lf 9076870067985174806694)) (node (node (lf 2147688470) (lf 126455380754476) (lf 2147688470) (lf 2147688470)) (lf 35737416622125) (lf 53331750363153) (lf 1648386740300070958)) (node (node (lf 53328528744465) (lf 139652339056726) (lf 53328528744465) (lf 53328528744465)) (lf 135802505322663) (lf 6376104027) (lf 16846250171))) (node (node (node (lf 1351813) (lf 3277089) (lf 1351813) (lf 1351813)) (lf 56628540153895) (lf 106115691372703) (lf 7181475939)) (node (node (lf 1269907) (lf 3162467) (lf 1269907) (lf 1269907)) (lf 1417261) (lf 1646665) (lf 128108541542600)) (node (node (lf 119309428072601) (lf 102266795671606) (lf 119309428072601) (lf 119309428072601)) (lf 797232803100295312) (lf 14698586323) (lf 811059)) (node (lf 15101075617) (lf 101716973658265) (lf 68725718605909) (lf 2089087))) (node (node (node (lf 110512261111941) (lf 3211569) (lf 110512261111941) (lf 110512261111941)) (lf 1035927981128999074) (lf 35738356260897) (lf 59930162274341)) (node (node (lf 14295441541) (lf 100065759117336) (lf 14295441541) (lf 14295441541)) (lf 130304007577771) (lf 745549) (lf 16040943843)) (node (node (lf 1319053) (lf 125356808634426) (lf 1319053) (lf 1319053)) (lf 12148170899) (lf 47834326425623) (lf 974951)) (node (lf 11476983971) (lf 105015911211163) (lf 139103322218701) (lf 9445881521099734106334))) (node (node (node (lf 253969) (lf 3195205) (lf 253969) (lf 253969)) (lf 92919941079177) (lf 9445602264933327044768) (lf 61029808365639)) (node (node (lf 47832447049751) (lf 117659019165736) (lf 47832447049751) (lf 47832447049751)) (lf 7449468967) (lf 7315628109) (lf 130307900350637)) (node (node (lf 10805829787) (lf 125357748158536) (lf 10805829787) (lf 10805829787)) (lf 101167217918116) (lf 9076798001593970114710) (lf 8523849851)) (node (lf 55528894308389) (lf 68723570810925) (lf 12913153249393756520478) (lf 3195139)))) (node (node (node (node (lf 1089541) (lf 3211543) (lf 1089541) (lf 1089541)) (lf 99517413499013) (lf 69823216705567) (lf 53332622835744)) (node (node (lf 10805715081) (lf 3227987) (lf 10805715081) (lf 10805715081)) (lf 10994736874783114616866) (lf 954875284611965060) (lf 57731273498665)) (node (node (lf 10805780631) (lf 100067638165556) (lf 10805780631) (lf 10805780631)) (lf 35737416605713) (lf 114912724066449) (lf 139654017663206)) (node (node (lf 10625756950164884619280) (lf 138553498501216) (lf 10625756950164884619280) (lf 10625756950164884619280)) (lf 9076653869361651925142) (lf 14967087323) (lf 68726792364093))) (node (node (node (lf 22541666164741) (lf 3227941) (lf 22541666164741) (lf 22541666164741)) (lf 10846928735012546469922) (lf 105015911309487) (lf 7181459491)) (node (node (lf 14161207443) (lf 3309933) (lf 14161207443) (lf 14161207443)) (lf 59926403964965) (lf 44535120437257) (lf 7449976939)) (node (node (lf 1270064576834289691) (lf 117659958689846) (lf 1270064576834289691) (lf 1270064576834289691)) (lf 3691421747) (lf 14698569875) (lf 2023651)) (node (lf 123708011454609) (lf 864792845495894168) (lf 68725718556749) (lf 69826438225983))) (node (node (node (lf 110512261243017) (lf 3326257) (lf 110512261243017) (lf 110512261243017)) (lf 26940786663461) (lf 35738289045536) (lf 486445941139210276)) (node (node (lf 1745077) (lf 117657945423896) (lf 1745077) (lf 1745077)) (lf 130303739076749) (lf 1794253) (lf 1941613)) (node (node (lf 120957017735308) (lf 139650460008506) (lf 120957017735308) (lf 120957017735308)) (lf 12550824099) (lf 531472590289027094) (lf 8523800663)) (node (lf 8338730055520019054755) (lf 1126004372998078618) (lf 14832804045) (lf 9445881518900173848766))) (node (node (node (lf 1302673) (lf 3342661) (lf 1302673) (lf 1302673)) (lf 101716168335497) (lf 55530505183301) (lf 4353927054535982596166)) (node (node (lf 100615582834835) (lf 1376296) (lf 100615582834835) (lf 100615582834835)) (lf 11879702695) (lf 14832771277) (lf 130307497500845)) (node (node (lf 10671579287) (lf 139651399532616) (lf 10671579287) (lf 10671579287)) (lf 30239992635415) (lf 123709622509769) (lf 8523833451)) (node (lf 55528357404677) (lf 11658900734477227950124) (lf 140202833862875) (lf 3260675)))) (node (node (node (node (lf 2483134469) (lf 3162395) (lf 2483134469) (lf 2483134469)) (lf 6641602578041397330052) (lf 96114251527134608856825886) (lf 9445746397716005191888)) (node (node (lf 14027071633) (lf 3244381) (lf 14027071633) (lf 14027071633)) (lf 102815948431523) (lf 56630687899719) (lf 7047258185)) (node (node (lf 88520954929289) (lf 116560312827956) (lf 88520954929289) (lf 88520954929289)) (lf 97318524526761) (lf 1728595) (lf 1007735)) (node (node (lf 106113677910169) (lf 138553766936676) (lf 106113677910169) (lf 106113677910169)) (lf 106115288719541) (lf 14967070931) (lf 68726725247036))) (node (node (node (lf 40133852274697) (lf 3227943) (lf 40133852274697) (lf 40133852274697)) (lf 127004935774371) (lf 140200551866527) (lf 15369789603)) (node (node (lf 14295441555) (lf 3309935) (lf 14295441555) (lf 14295441555)) (lf 59927477755949) (lf 468418346611163144) (lf 8255299691)) (node (node (lf 120409073901723) (lf 1490998) (lf 120409073901723) (lf 120409073901723)) (lf 3959873587) (lf 50583239802948) (lf 2056403)) (node (lf 6644080675) (lf 67624193466427) (lf 139103322218715) (lf 572024230268092478))) (node (node (node (lf 1155085) (lf 3277117) (lf 1155085) (lf 1155085)) (lf 26940786647049) (lf 141300197744817) (lf 1062977070778040516)) (node (node (lf 17044108140563) (lf 138548666662936) (lf 17044108140563) (lf 17044108140563)) (lf 1062944631225090188) (lf 1679437) (lf 68726792429645)) (node (node (lf 4228128799) (lf 123158187999296) (lf 4228128799) (lf 4228128799)) (lf 33538661834789) (lf 122610110881943) (lf 7986667575)) (node (lf 55528088969251) (lf 35738222026797) (lf 1826911) (lf 141304358772929))) (node (node (node (lf 1187857) (lf 3260743) (lf 1187857) (lf 1187857)) (lf 128105521225897) (lf 55531042086981) (lf 131407277777095)) (node (node (lf 118209782161559) (lf 100067101294636) (lf 118209782161559) (lf 118209782161559)) (lf 12819226795) (lf 13758931085) (lf 1135037413930401964)) (node (node (lf 14966579351) (lf 126458065109076) (lf 14966579351) (lf 14966579351)) (lf 531458844581576726) (lf 123709622493337) (lf 8255135803)) (node (lf 95119098552483) (lf 35738356244527) (lf 122610245099679) (lf 3350935))))) (node (node (node (node (node (lf 286725) (lf 3326221) (lf 286725) (lf 286725)) (lf 125906229436579) (lf 69823350956087) (lf 1144036915530088606)) (node (node (lf 3288473609) (lf 3260747) (lf 3288473609) (lf 3288473609)) (lf 8560118009301034123400) (lf 117111747322053) (lf 8781695141208057757862)) (node (node (lf 963857191877664914) (lf 117659287601196) (lf 963857191877664914) (lf 963857191877664914)) (lf 8781505959783715651750) (lf 1712209) (lf 69826438291503)) (node (node (lf 53328528793625) (lf 126458199326806) (lf 53328528793625) (lf 53328528793625)) (lf 135802505339063) (lf 1008925627905540248) (lf 17114816747))) (node (node (node (lf 1155205) (lf 3178785) (lf 1155205) (lf 1155205)) (lf 56627600613411) (lf 106115691405471) (lf 9445746396616225063072)) (node (node (lf 3422740499) (lf 3293535) (lf 3422740499) (lf 3422740499)) (lf 1053937981860438178) (lf 14362935495) (lf 128108608659625)) (node (node (lf 12416393353) (lf 1474612) (lf 12416393353) (lf 12416393353)) (lf 106114751766673) (lf 5839151123) (lf 1007699)) (node (node (lf 15100813465) (lf 2064508) (lf 15100813465) (lf 15100813465)) (lf 101717107875993) (lf 1810525) (lf 140754468946140))) (node (node (node (lf 9740205152083120300036) (lf 3260715) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 127005875364007) (lf 9371806279240076607646) (lf 1876069)) (node (node (lf 1482905) (lf 92369177608216) (lf 1482905) (lf 1482905)) (lf 3984766960640735870988) (lf 128107668971721) (lf 15906726115)) (node (node (lf 14832378011) (lf 116560715481146) (lf 14832378011) (lf 14832378011)) (lf 12282405043) (lf 14832804037) (lf 1126035161941164210)) (node (lf 11476967587) (lf 4501284810151336165402) (lf 123709890928845) (lf 141304358756543))) (node (node (node (lf 13758505101) (lf 3309887) (lf 13758505101) (lf 13758505101)) (lf 468400752277372936) (lf 1153027620231119024) (lf 1062977070777794724)) (node (node (lf 47832447000599) (lf 105564391079976) (lf 47832447000599) (lf 47832447000599)) (lf 7449485359) (lf 6241755205) (lf 13429720636300764741676)) (node (node (lf 6375596055) (lf 139650862661696) (lf 6375596055) (lf 6375596055)) (lf 4026966052) (lf 9076798002144061571222) (lf 16577781943)) (node (lf 24741763391493) (lf 35738221977645) (lf 53332690001951) (lf 141304157438144)))) (node (node (node (node (lf 1335429) (lf 3260687) (lf 1335429) (lf 1335429)) (lf 99517145063557) (lf 34638576148511) (lf 53332555735073)) (node (node (lf 5436219409) (lf 3211601) (lf 5436219409) (lf 5436219409)) (lf 32438613270563) (lf 125907571875973) (lf 1908841)) (node (node (lf 1677901832) (lf 1409068) (lf 1677901832) (lf 1677901832)) (lf 35737416622121) (lf 1513254010118275088) (lf 140203773485287)) (node (node (lf 53330676293657) (lf 125359358771296) (lf 53330676293657) (lf 53330676293657)) (lf 135802505322647) (lf 6241869907) (lf 16846119099))) (node (node (node (lf 1613957) (lf 3326241) (lf 1613957) (lf 1613957)) (lf 30239724199971) (lf 140200686117047) (lf 6778806307)) (node (node (lf 1466515) (lf 3195235) (lf 1466515) (lf 1466515)) (lf 26941055131685) (lf 44535120453701) (lf 128108541313192)) (node (node (lf 7969822190145161576584) (lf 105565330604086) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 864788446912512144) (lf 14295916691) (lf 679987)) (node (lf 106113677861009) (lf 106115288604825) (lf 53332555767885) (lf 69827243663455))) (node (node (node (lf 92919001391241) (lf 3244337) (lf 92919001391241) (lf 92919001391241)) (lf 1035927981531660455) (lf 35738356162593) (lf 486445941139456068)) (node (node (lf 14295670937) (lf 102264782405656) (lf 14295670937) (lf 14295670937)) (lf 95119232770189) (lf 876621) (lf 16846282987)) (node (node (lf 1810593) (lf 126456320278586) (lf 1810593) (lf 1810593)) (lf 12550856883) (lf 52232641372183) (lf 974935)) (node (lf 12013854883) (lf 138001528610971) (lf 15101305037) (lf 9445881521099734106302))) (node (node (node (lf 385041) (lf 3227973) (lf 385041) (lf 385041)) (lf 101716705222823) (lf 1153027619828400288) (lf 61029808365607)) (node (node (lf 10256632915856673923090) (lf 123156577386536) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 7449600047) (lf 6241755149) (lf 139104127639725)) (node (node (lf 10805829783) (lf 126457259802696) (lf 10805829783) (lf 10805829783)) (lf 1499191) (lf 123709622509781) (lf 8389615723)) (node (lf 55528088969221) (lf 11658630518499585720364) (lf 12913288357932669026334) (lf 3219847)))) (node (node (node (node (lf 872488965) (lf 3227927) (lf 872488965) (lf 872488965)) (lf 125906229502117) (lf 69823216672815) (lf 53332488618016)) (node (node (lf 11879456905) (lf 3277139) (lf 11879456905) (lf 11879456905)) (lf 10994736881380318609451) (lf 1026932878649892996) (lf 7047274569)) (node (node (lf 10268893321) (lf 102266661453876) (lf 10268893321) (lf 10268893321)) (lf 35737416572945) (lf 123709085556881) (lf 131407344877742)) (node (node (lf 10625756967207516225552) (lf 139653010145376) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 9076626847213796245654) (lf 14832853203) (lf 68727664902236))) (node (node (node (lf 40133852209157) (lf 3309861) (lf 40133852209157) (lf 40133852209157)) (lf 10847144907794660253730) (lf 105015911309471) (lf 13060772241828668530722)) (node (node (lf 14161240211) (lf 3211631) (lf 14161240211) (lf 14161240211)) (lf 33538393350181) (lf 57729796874249) (lf 7315742819)) (node (node (lf 12550660251) (lf 123157516910646) (lf 12550660251) (lf 12550660251)) (lf 3959857203) (lf 981902380739747986) (lf 2023635)) (node (lf 1335331) (lf 864792845361676440) (lf 12839492374438441861196) (lf 572024230805094494))) (node (node (node (lf 900803498022609028) (lf 3178813) (lf 900803498022609028) (lf 900803498022609028)) (lf 22542605918217) (lf 35738154827808) (lf 130307766132963)) (node (node (lf 14295670917) (lf 123155503644696) (lf 14295670917) (lf 14295670917)) (lf 792728653582860428) (lf 1925325) (lf 68726792478821)) (node (node (lf 1302559) (lf 109964048269376) (lf 1302559) (lf 1302559)) (lf 12550824083) (lf 531476438915268630) (lf 8523800631)) (node (lf 1351717) (lf 1126004372998013082) (lf 16980353237) (lf 9408965512754617893054))) (node (node (node (lf 1433745) (lf 3162439) (lf 1433745) (lf 1433745)) (lf 128105521160359) (lf 55531042054213) (lf 4353927054535982596134)) (node (node (lf 118207768879251) (lf 138549740404776) (lf 118207768879251) (lf 118207768879251)) (lf 12819243183) (lf 15906513101) (lf 139104127393965)) (node (node (lf 12819095707) (lf 117661971955796) (lf 12819095707) (lf 12819095707)) (lf 34638307581975) (lf 123709622509721) (lf 8523833435)) (node (lf 55528894275589) (lf 11658900736126696718380) (lf 140202833862871) (lf 3285391)))) (node (node (node (node (lf 4630814725) (lf 3195163) (lf 4630814725) (lf 4630814725)) (lf 8412490009117514285188) (lf 96114251527134608588390430) (lf 8302034753247350751392)) (node (node (lf 14027202705) (lf 3277149) (lf 14027202705) (lf 14027202705)) (lf 129204227498147) (lf 179226167279687) (lf 7047258153)) (node (node (lf 119307817394327) (lf 117659824472116) (lf 119307817394327) (lf 119307817394327)) (lf 106114751783085) (lf 5839167571) (lf 974947)) (node (node (lf 123705863954585) (lf 139653278580836) (lf 123705863954585) (lf 123705863954585)) (lf 101717107974313) (lf 14967070875) (lf 141304224768237))) (node (node (node (lf 40134926016521) (lf 3260711) (lf 40134926016521) (lf 40134926016521)) (lf 100617059377319) (lf 140200551833775) (lf 15772475619)) (node (node (lf 1482899) (lf 3342703) (lf 1482899) (lf 1482899)) (lf 59927477723173) (lf 468418346611146760) (lf 7449960491)) (node (node (lf 120409073868947) (lf 138550679928886) (lf 120409073868947) (lf 120409073868947)) (lf 3691405347) (lf 6174711890) (lf 2056371)) (node (lf 2886000675) (lf 33539064487979) (lf 15101305051) (lf 572022031244836926))) (node (node (node (lf 1207006482650996740) (lf 3326269) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 57727649128457) (lf 141300197695665) (lf 1062977070778040484)) (node (node (lf 30238247673875) (lf 94569274638376) (lf 30238247673875) (lf 30238247673875)) (lf 1062946280693858444) (lf 5436448837) (lf 68726792429613)) (node (node (lf 6375612447) (lf 125357211287616) (lf 6375612447) (lf 6375612447)) (lf 32988906012708) (lf 122609976631495) (lf 17114783975)) (node (lf 29140078338083) (lf 68723839311931) (lf 53332690034775) (lf 141304224555201))) (node (node (node (lf 1140957193) (lf 3342663) (lf 1140957193) (lf 1140957193)) (lf 6789194545579406164104) (lf 46734412128261) (lf 131407277777063)) (node (node (lf 100615985488019) (lf 102266124582956) (lf 100615985488019) (lf 100615985488019)) (lf 16040452267) (lf 15906611405) (lf 1135037413527748780)) (node (node (lf 14966841503) (lf 1736788) (lf 14966841503) (lf 14966841503)) (lf 531454995955236886) (lf 119311307448473) (lf 17114833147)) (node (lf 99517145063587) (lf 35738356244511) (lf 140202699579551) (lf 3178761))))) (node (node (node (node (node (lf 286739) (lf 3162383) (lf 286739) (lf 286739)) (lf 99517413531813) (lf 69823350956079) (lf 1843297)) (node (node (lf 5435957257) (lf 3293515) (lf 5435957257) (lf 5435957257)) (lf 8560118009301034107016) (lf 125907840344261) (lf 9076843046387410583718)) (node (node (lf 1253401) (lf 123156845821996) (lf 1253401) (lf 1253401)) (lf 1450033) (lf 53331750395977) (lf 1648378493627318318)) (node (node (lf 53330676293663) (lf 1753174) (lf 53330676293663) (lf 53330676293663)) (lf 105015642841255) (lf 1008925627771322520) (lf 17114816731))) (node (node (node (lf 11074117765) (lf 3211553) (lf 11074117765) (lf 11074117765)) (lf 30239724216359) (lf 140200686117051) (lf 1859683)) (node (node (lf 369322658980085779) (lf 3318163) (lf 369322658980085779) (lf 369322658980085779)) (lf 1053944579064430763) (lf 15436677319) (lf 128108608430249)) (node (node (lf 14563877001) (lf 138550545711156) (lf 14563877001) (lf 14563877001)) (lf 106114751733905) (lf 12470404365078758055954) (lf 1007667)) (node (node (lf 12953329809) (lf 2080894) (lf 12953329809) (lf 12953329809)) (lf 106115288703145) (lf 53332555817045) (lf 139105000063196))) (node (node (node (lf 92918464454789) (lf 3309867) (lf 92918464454789) (lf 92918464454789)) (lf 819750800968704162) (lf 1581121) (lf 59930162520101)) (node (node (lf 1745049) (lf 94568200896536) (lf 1745049) (lf 1745049)) (lf 97318390292645) (lf 8560262138234951729288) (lf 16846266603)) (node (node (lf 1269901) (lf 117660227125306) (lf 1269901) (lf 1269901)) (lf 12550840499) (lf 990910679573217476) (lf 2023543)) (node (lf 12013838499) (lf 4501275802401721630746) (lf 139103322218709) (lf 140204578693311))) (node (node (node (lf 11610988677) (lf 3350935) (lf 11610988677) (lf 11610988677)) (lf 468400752277356552) (lf 1153027620231119008) (lf 1892455)) (node (node (lf 30238650327059) (lf 109962437656616) (lf 30238650327059) (lf 30238650327059)) (lf 7449468971) (lf 7315497029) (lf 13429788191944845393964)) (node (node (lf 6375858207) (lf 116561655005256) (lf 6375858207) (lf 6375858207)) (lf 12416622771) (lf 9076770979996205891734) (lf 16577650871)) (node (lf 55528357437477) (lf 68723839311925) (lf 69825498701855) (lf 3162371)))) (node (node (node (node (lf 1335443) (lf 3293455) (lf 1335443) (lf 1335443)) (lf 125906229469349) (lf 69823216705591) (lf 53332622934096)) (node (node (lf 9731940489) (lf 3244369) (lf 9731940489) (lf 9731940489)) (lf 32438747488291) (lf 125908377247941) (lf 7047274597)) (node (node (lf 17593863946248) (lf 138550008840236) (lf 17593863946248) (lf 17593863946248)) (lf 35737416605737) (lf 1513262256791060496) (lf 140203773485231)) (node (node (lf 53330676293649) (lf 126458870415456) (lf 53330676293649) (lf 53330676293649)) (lf 7010591510958326464662) (lf 6241869851) (lf 2072701))) (node (node (node (lf 13221798021) (lf 3178789) (lf 13221798021) (lf 13221798021)) (lf 56628540137507) (lf 140200686117039) (lf 7181492323)) (node (node (lf 1728659) (lf 3260771) (lf 1728659) (lf 1728659)) (lf 33538393350187) (lf 40136939708425) (lf 128108407095464)) (node (node (lf 1269787) (lf 109963377180726) (lf 1269787) (lf 1269787)) (lf 864788446778294416) (lf 14698602707) (lf 549504032302579762)) (node (lf 123705863905425) (lf 864792845495992472) (lf 68725987057749) (lf 69827243663423))) (node (node (node (lf 110511187435657) (lf 3260721) (lf 110511187435657) (lf 110511187435657)) (lf 1035927981531652258) (lf 35738289143856) (lf 486445941139456036)) (node (node (lf 1482885) (lf 105563317338136) (lf 1482885) (lf 1482885)) (lf 130303739125925) (lf 876635) (lf 16040943787)) (node (node (lf 14832377997) (lf 1523770) (lf 14832377997) (lf 14832377997)) (lf 12282388643) (lf 531476438915366982) (lf 974903)) (node (lf 15235080355) (lf 855786745484361882) (lf 16980386013) (lf 9445881521099733975230))) (node (node (node (lf 385055) (lf 3260741) (lf 385055) (lf 385055)) (lf 97318121824393) (lf 1613893) (lf 56631493189671)) (node (node (lf 10256777031044749778962) (lf 125355600674856) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 4058562945784431853606) (lf 3984911095072614285324) (lf 139104127590605)) (node (node (lf 12819112095) (lf 1638472) (lf 12819112095) (lf 12819112095)) (lf 34638307680295) (lf 119311441764553) (lf 8389615707)) (node (lf 29140078338053) (lf 11658900736126696767540) (lf 12913288357382577635358) (lf 3227907)))) (node (node (node (node (lf 2483101701) (lf 3277079) (lf 2483101701) (lf 2483101701)) (lf 125905692565637) (lf 69823216672799) (lf 123710025212065)) (node (node (lf 14026940553) (lf 3178845) (lf 14026940553) (lf 14026940553)) (lf 10994736881380318601250) (lf 1026937276696404100) (lf 7047274537)) (node (node (lf 12416393367) (lf 105565196386356) (lf 12416393367) (lf 12416393367)) (lf 11215841098488869093392) (lf 123709085524113) (lf 139654017663150)) (node (node (lf 12953329823) (lf 126459138850916) (lf 12953329823) (lf 12953329823)) (lf 9076653869361651826838) (lf 16846135515) (lf 68727664902204))) (node (node (node (lf 40134925950981) (lf 3162407) (lf 40134925950981) (lf 40134925950981)) (lf 10847144912193109418018) (lf 140200551866551) (lf 15504023779)) (node (node (lf 1253523) (lf 3244399) (lf 1253523) (lf 1253523)) (lf 59926672416805) (lf 468418346611163204) (lf 7315742763)) (node (node (lf 12550627475) (lf 125356540198966) (lf 12550627475) (lf 12550627475)) (lf 3557187619) (lf 1744981) (lf 2023603)) (node (lf 2617548835) (lf 1531963) (lf 12839492372788973043788) (lf 572024230805094462))) (node (node (node (lf 900812294115631236) (lf 3195197) (lf 900812294115631236) (lf 900812294115631236)) (lf 26940786663433) (lf 106115691389105) (lf 128108474425541)) (node (node (lf 954862087250788484) (lf 125354526933016) (lf 954862087250788484) (lf 954862087250788484)) (lf 1062946280693907620) (lf 1925339) (lf 59930565189677)) (node (node (lf 2214846491) (lf 116561118134336) (lf 2214846491) (lf 2214846491)) (lf 6863008549520194945170) (lf 119311441748167) (lf 7986798679)) (node (lf 24741763391523) (lf 1126002723126591642) (lf 16980353229) (lf 141304359002337))) (node (node (node (lf 1433759) (lf 3211591) (lf 1433759) (lf 1433759)) (lf 97318121808009) (lf 46734143692805) (lf 4353900032388126785574)) (node (node (lf 100615985504407) (lf 139649252048936) (lf 100615985504407) (lf 100615985504407)) (lf 16040468655) (lf 14832738501) (lf 1135037413930598572)) (node (node (lf 14966579355) (lf 123159530176596) (lf 14966579355) (lf 14966579355)) (lf 279253416822489110) (lf 119311441666201) (lf 8523833403)) (node (lf 88255274378863047984037892) (lf 1564735) (lf 140202833862815) (lf 3293443)))) (node (node (node (node (lf 1122437) (lf 3244315) (lf 1122437) (lf 1122437)) (lf 1368103) (lf 96114251522628260181950494) (lf 9445746397716005191840)) (node (node (lf 7674638256168252833928) (lf 3342685) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 129205167038635) (lf 179227241021511) (lf 57731139051561)) (node (node (lf 119307280507017) (lf 123157382692916) (lf 119307280507017) (lf 119307280507017)) (lf 106114751783081) (lf 6107603027) (lf 974931)) (node (node (lf 123708011454623) (lf 1884262) (lf 123708011454623) (lf 123708011454623)) (lf 101717107974297) (lf 14698569883) (lf 141304224653533))) (node (node (node (lf 40134926082057) (lf 3309863) (lf 40134926082057) (lf 40134926082057)) (lf 127005875314855) (lf 140200551833759) (lf 15504007331)) (node (node (lf 1745043) (lf 3252619) (lf 1745043) (lf 1745043)) (lf 3984766962290204688420) (lf 119310502125765) (lf 7181459499)) (node (node (lf 981886983952621714) (lf 139650191573046) (lf 981886983952621714) (lf 981886983952621714)) (lf 3691405331) (lf 5704925252) (lf 1859795)) (node (lf 3422871587) (lf 67624059232283) (lf 139103053766869) (lf 4686022498755334094910))) (node (node (node (lf 9731940485) (lf 3162431) (lf 9731940485) (lf 9731940485)) (lf 216195324652584968) (lf 141300197695649) (lf 8707908163813707907236)) (node (node (lf 47830433718291) (lf 98967321215016) (lf 47830433718291) (lf 47830433718291)) (lf 1433647) (lf 6241787981) (lf 59930162339885)) (node (node (lf 2080595991) (lf 126456722931776) (lf 2080595991) (lf 2080595991)) (lf 4026966066) (lf 118211661586583) (lf 17114783959)) (node (lf 55528357404707) (lf 33539064504365) (lf 69825498701915) (lf 141304291885280))) (node (node (node (lf 2214731789) (lf 3162443) (lf 2214731789) (lf 2214731789)) (lf 8560118009301034123428) (lf 55531042021381) (lf 131407143297191)) (node (node (lf 118209782145171) (lf 105564659515436) (lf 118209782145171) (lf 118209782145171)) (lf 12819226791) (lf 14832738445) (lf 1957999)) (node (node (lf 8191210140627843104918) (lf 138552693194836) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 531458844581478422) (lf 123709622395033) (lf 16980599019)) (node (lf 125905424130211) (lf 69823350956091) (lf 1008928926708973726) (lf 3211529))))) (node (node (node (node (node (lf 141839281831940) (lf 3211535) (lf 141839281831940) (lf 141839281831940)) (lf 95119098552453) (lf 69823350956063) (lf 53332690051153)) (node (node (lf 3288604689) (lf 3342667) (lf 3288604689) (lf 3288604689)) (lf 1400875) (lf 112713432342661) (lf 9076870068535266164902)) (node (node (lf 18143619768329) (lf 125355869110316) (lf 18143619768329) (lf 18143619768329)) (lf 26941189365801) (lf 53331750395921) (lf 1648386740300103726)) (node (node (lf 35736342700049) (lf 138552827412566) (lf 35736342700049) (lf 35736342700049)) (lf 105015642742935) (lf 1794139) (lf 17114816699))) (node (node (node (lf 13221601413) (lf 3244321) (lf 13221601413) (lf 13221601413)) (lf 56628003282983) (lf 106115691372719) (lf 6913040483)) (node (node (lf 1237139) (lf 3342687) (lf 1237139) (lf 1237139)) (lf 1053944579064422562) (lf 15436792007) (lf 128108474212521)) (node (node (lf 14564139161) (lf 139650057355316) (lf 14564139161) (lf 14564139161)) (lf 864788446912544936) (lf 14430150867) (lf 811091)) (node (node (lf 15100813457) (lf 139654889193596) (lf 15100813457) (lf 15100813457)) (lf 106115288703129) (lf 68725987057755) (lf 140754468831452))) (node (node (node (lf 92919001325701) (lf 3178801) (lf 92919001325701) (lf 92919001325701)) (lf 1035923583082487970) (lf 35738356260913) (lf 55531981545509)) (node (node (lf 12147957893) (lf 98966247473176) (lf 12147957893) (lf 12147957893)) (lf 97318390292621) (lf 8560262142083443753096) (lf 15906726059)) (node (node (lf 1810587) (lf 123157785346106) (lf 1810587) (lf 1810587)) (lf 12148170915) (lf 1761367) (lf 1040503)) (node (lf 15235063971) (lf 4501284809600976371738) (lf 15101305045) (lf 140203773386943))) (node (node (node (lf 13758734477) (lf 3178821) (lf 13758734477) (lf 13758734477)) (lf 101716168335525) (lf 1153027620231053472) (lf 61029942616135)) (node (node (lf 47832446984211) (lf 116559507521576) (lf 47832446984211) (lf 47832446984211)) (lf 4228243495) (lf 5167947789) (lf 139104127639781)) (node (node (lf 3468267126628559306774) (lf 117661166649416) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 12148170917) (lf 9076798002144061472918) (lf 2056315)) (node (lf 29139809902597) (lf 68723839311917) (lf 69825364418591) (lf 3187075)))) (node (node (node (node (lf 10872832132) (lf 3326223) (lf 10872832132) (lf 10872832132)) (lf 125905424130181) (lf 69823216705583) (lf 53332622934048)) (node (node (lf 14026940557) (lf 3342673) (lf 14026940557) (lf 14026940557)) (lf 58827831861283) (lf 125908377182341) (lf 57731273498697)) (node (node (lf 2147688456) (lf 139649520484396) (lf 2147688456) (lf 2147688456)) (lf 26941055115281) (lf 123709085556937) (lf 140203773452463)) (node (node (lf 10625612834976808763408) (lf 1835104) (lf 10625612834976808763408) (lf 10625612834976808763408)) (lf 9076653869361651925158) (lf 6376087579) (lf 68727732019293))) (node (node (node (lf 1122313) (lf 3195173) (lf 1122313) (lf 1122313)) (lf 56628540203047) (lf 140200686117023) (lf 6913024035)) (node (node (lf 10403111059) (lf 3178861) (lf 10403111059) (lf 10403111059)) (lf 59926672416811) (lf 44535120453641) (lf 1925227)) (node (node (lf 1270064574955216914) (lf 116560447045686) (lf 1270064574955216914) (lf 1270064574955216914)) (lf 1466419) (lf 14430134419) (lf 2056439)) (node (lf 123708011454617) (lf 833265998702641304) (lf 68725987057741) (lf 69827243532351))) (node (node (node (lf 110512261177481) (lf 3309873) (lf 110512261177481) (lf 110512261177481)) (lf 1384489) (lf 35738289143840) (lf 468429893160960036)) (node (node (lf 1745029) (lf 116558433779736) (lf 1745029) (lf 1745029)) (lf 130303739125901) (lf 181426532859980) (lf 9224444023324234498218)) (node (node (lf 1810573) (lf 138550948364346) (lf 1810573) (lf 1810573)) (lf 12282388627) (lf 531476438915366934) (lf 8523800679)) (node (lf 15235113123) (lf 1126004372998078634) (lf 139103053717709) (lf 9445881521099197104318))) (node (node (node (lf 148437157003280) (lf 3293509) (lf 148437157003280) (lf 148437157003280)) (lf 128104984289447) (lf 46734412161093) (lf 61029808136231)) (node (node (lf 10256777044239291965458) (lf 126455112319016) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 11879702699) (lf 14027432133) (lf 139104127590573)) (node (node (lf 14966595743) (lf 138551887888456) (lf 14966595743) (lf 14966595743)) (lf 34638307680279) (lf 119311441764505) (lf 8389615675)) (node (lf 55528894341157) (lf 11658900736126696767532) (lf 123710025195735) (lf 3252619)))) (node (node (node (node (lf 4630585349) (lf 3326231) (lf 4630585349) (lf 4630585349)) (lf 125906229436549) (lf 96111964126363120197550110) (lf 141302345490649)) (node (node (lf 11879587985) (lf 3195229) (lf 11879587985) (lf 11879587985)) (lf 102816082665643) (lf 1630279) (lf 57731273269289)) (node (node (lf 14563877015) (lf 109963242962996) (lf 14563877015) (lf 14563877015)) (lf 11215908654132681342992) (lf 123159329734856) (lf 139654017630382)) (node (node (lf 15100813471) (lf 1867876) (lf 15100813471) (lf 15100813471)) (lf 9076653868811560468630) (lf 14832853147) (lf 68727664771132))) (node (node (node (lf 22541666230281) (lf 3211559) (lf 22541666230281) (lf 22541666230281)) (lf 100616656707747) (lf 140200551866543) (lf 15772459235)) (node (node (lf 12147957907) (lf 3285391) (lf 12147957907) (lf 12147957907)) (lf 33538393350157) (lf 468414498119122952) (lf 7449960547)) (node (node (lf 14698373275) (lf 126456051843126) (lf 14698373275) (lf 14698373275)) (lf 3557187603) (lf 51132995625029) (lf 2056419)) (node (lf 2885984291) (lf 34638710399027) (lf 123709890978005) (lf 572024230804963390))) (node (node (node (lf 900812294652502148) (lf 3244349) (lf 900812294652502148) (lf 900812294652502148)) (lf 57727112241161) (lf 141300197744825) (lf 130307497681093)) (node (node (lf 1237015) (lf 1245208) (lf 1237015) (lf 1237015)) (lf 1062946280693907596) (lf 15705260236) (lf 68726792478765)) (node (node (lf 2214846487) (lf 117660629778496) (lf 2214846487) (lf 2214846487)) (lf 1482805) (lf 122610110881991) (lf 7986798647)) (node (lf 29139809902627) (lf 35738222026805) (lf 9298167940976811344076) (lf 141304359002305))) (node (node (node (lf 11678236816) (lf 3227975) (lf 11678236816) (lf 11678236816)) (lf 128105521160357) (lf 55530236715013) (lf 4353927054535982366758)) (node (node (lf 118208171548823) (lf 98967589650476) (lf 118208171548823) (lf 118208171548823)) (lf 11745452199) (lf 15906480325) (lf 1067481769849749676)) (node (node (lf 12819095703) (lf 125358553464916) (lf 12819095703) (lf 12819095703)) (lf 531458844581576742) (lf 123709622493385) (lf 8255266875)) (node (lf 88255274414894044026257412) (lf 35738356244535) (lf 140202699612375) (lf 3326211)))) (node (node (node (node (lf 11074084997) (lf 3277083) (lf 11074084997) (lf 11074084997)) (lf 25841275035683) (lf 106115691405495) (lf 9445746397716005126304)) (node (node (lf 1204243) (lf 3211615) (lf 1204243) (lf 1204243)) (lf 102816082649251) (lf 179227241136199) (lf 7047028777)) (node (node (lf 10805780617) (lf 125356405981236) (lf 10805780617) (lf 10805780617)) (lf 106114751766697) (lf 5704933395) (lf 974899)) (node (node (lf 10805780625) (lf 138553901154406) (lf 10805780625) (lf 10805780625)) (lf 106115288719529) (lf 16846119067) (lf 1153060609606910172))) (node (node (node (lf 9740061028098951421956) (lf 3326247) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 100617059360931) (lf 9371810785588751483038) (lf 15772442787)) (node (node (lf 14295670931) (lf 3187075) (lf 14295670931) (lf 14295670931)) (lf 3984712917445207425036) (lf 128107668906183) (lf 4501501009324950700074)) (node (node (lf 1319067) (lf 105565599039546) (lf 1319067) (lf 1319067)) (lf 3959840803) (lf 6174711876) (lf 1859763)) (node (lf 3615787041520735256611) (lf 4501284810151336230954) (lf 14832853205) (lf 141304358953151))) (node (node (node (lf 95117487743109) (lf 3211583) (lf 95117487743109) (lf 95117487743109)) (lf 468400752277372964) (lf 141300197630113) (lf 1044961022799544484)) (node (node (lf 30238650343447) (lf 100066832859176) (lf 30238650343447) (lf 30238650343447)) (lf 3288719399) (lf 7315529805) (lf 68726792233005)) (node (node (lf 6375596059) (lf 1572928) (lf 6375596059) (lf 6375596059)) (lf 3557179428) (lf 9076798002144061571270) (lf 17114783927)) (node (lf 55528894275619) (lf 68723570860085) (lf 53332690034719) (lf 141304291885248))) (node (node (node (lf 5435957261) (lf 3195211) (lf 5435957261) (lf 5435957261)) (lf 8560081976655523119240) (lf 11953868503918762827780) (lf 9076870068535266394310)) (node (node (lf 118209782210711) (lf 109962706092076) (lf 118209782210711) (lf 118209782210711)) (lf 16040452263) (lf 15906480269) (lf 69826438324327)) (node (node (lf 1318945) (lf 139652204838996) (lf 1318945) (lf 1318945)) (lf 105015777091751) (lf 1008925627905638600) (lf 16980599003)) (node (lf 99517413499043) (lf 35738356211759) (lf 1144037465621479582) (lf 3326217))))))
set_option maxRecDepth 524288 in
private def p2458862 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16f62de85a09753142425c4a4387260e4417e8a42974f1e2458e4ba587be297a5d1c0c1174302d40074b9f8e6a0da25cec05109892e6e2d6853a973300bc5c44b978e4614ea5cac33116352e4e06f80db13912e460f48a54971f0f7c4ec4b6188e62d825c6c35f17171cac29d4b89843a098a5c3c7890f16135a5c2c0e30eb20de25c1c42302660f325c0c1a514992dfe191831b00ed2df60718108900f201c0374b7b8c4e19c25bcc30d08a52dde39c862309de15125bac17502792dce3798b3896e308f41c749cd8e761cbc00680a7139a0e4c17e83908fd7043c08480370fd52dbe17a871496db146c29d49cb8732272a5b5c73b041a2da61d2836896cf13e43304b6581fa0e4a5b1c74d1279220644084ce96c3189c3254b5f81f215925aec60902112d6e0c5810896b3193c393853c96af11cc5164b5588e614fa5a9c3f5071d2d46236853e969f00f40874b4d8e9226825a5c0f907460e425a4c6a30cb52d1e16c812d050e0f125a2c11904f52d0e3bd89a4968303c40074483951a1df439c8482967f08dc1c74b3d891a198259dc1e304c9220e1ec844c8fe7133c3f988829673019c16d47eb8672036c06f874d000e1fa43f5880700de2cde112840906ed2cd617b81c9054d2cce01e810a96631bf424b8688965b0f745964b2f853a0b62596c33313c12bf631a86a315f90086583820f0502196c32f84f700421242595c12b003a2aa2594c0f907252c9e31a876109421a843424b258eae08a41bb4b238d4609f2590c64d0e421e5258fc6910452097a58ec34b083e0f4258dc3e906b52c6627d86c709ad2c5e1d38b15868a0da2589c06f083a218640588b710c12c461078280961f025c03b4b0d842a08040074b0b8c6a1224350865e9613123426b4b07841e123c32f4b058bde14b42af4b0381ea01da580c17f089d2bfe0e9835a95fb07f432d4afb8c6e1962241c9c50906151257cc09705ea01da3f3c7e710fa133a57bc0f90942159257ac33307ae0d6a579c6270c992bc61bc837701ce08bc11689c895df23043f44aed894e1a942514aeb8ed21e521b0c33307be0d82574c6c10e2a0c0417d83ce95cf020c040845095cb1ac435b864a95c705d42cd85fe95c3146c2a74adf86ba1eee395853c8f731eec38c87b895bb1c7c39287b695b71c843274ad98ea610341bc4a99879e0f440e18a9895af1c943cb4ad58efa26d2569cabb00ee2b46099843307a12aee14b8aba959f0a5c5524acd89121962565c5d109ad2b2639b87a4958f1d941c84a0f8fae283a562c4a10ad12b0e31c865a95830a641e64abf8de6135a55ec87f099d2aee21883ce95731a944ae4ab793220f9c4824ab58ebe0e4235ec6bd078d2ace21b843900ed2ac63c087870fb92abe3ea8aad8be61d743e64aab881a258a554c34d13ed2a9e1e88aa5826601da551c1f904f52a8639c8562953f1f843d14a9d85320f5254dc43713492a6609a800e952f1e043c389a68ff3205c26787f9110d29362108a4c94eb17843db416d82d20f441ea816d14e92a5618c8076952710d41c84a91847610c41c64a8f86d202ec1054a8d8efa2a2e3bf84d695130d4c0074a8787c60f5c47d4a85885a10bc03b4a83883e0e42540c237072529fe11d807694fb0f9446c4a7b87c60f944864a798afa068c0954a7786a60d440074a7585f201da539c1fd050129c631a865894df084c536c6ef0cb529ae0ff83688f3f13dc27a879e94d308f41404a67902a21e645b887894cb1f2c4d24a6389421d842b24a618ed21b6c3ca4a5f8ede1e5a52ec67d0fa5296e39783d094b3122432f4a57846e0d341c94a5586620d7a529c42b0ebe1f2a528c74d149f0cc41bb4a4d884601da525c23b148329042138a498e6a0e52523c237069a0e32522c2f3148705b403b4a41884e0e3251fc57b12f528f618e8076947707f400749a9875226a251cc1fb06d128de21283d0946b04ac519c57d131d28c61a38368945f1e843d3877d138928b628d853c94571d742b1481b9182206a514c90b063e257a513c6ef0f4121064608840944b189c346864e944702e40074a21835e263a50fc7d512b1210e40f88b7108508c61188815107722dc41d4a1d8dce27ca50dc40d0f6d286603784cf100e285e460887e942b0e3c1c981770205284e37589c49423174c3d14a0f8ef61e82506c5270ac9282e05f800e9413181422287a90fc1281e3c08742940b14ac0074a038c6a1a8c3404a0186920d1c00749ff8bc2183a4fec203042e003a4fdc0bf13f3034c00749f7869e003a4fac5d30f4927ce37684d693e308a433949ef8b9616ec26b49ed8a4e157a4f5c65f0cb613dc24849e980de010c40288bf0ff5279e3ab86730e520dea4f2c06105b5278e43d880f80de1fe44074199833206ac03b49e183c20d6a126c1c90499277e0ce81b100ed2776236853c93b707a41ad49d986660d724ebc2db05ae070c15349d58b86135a4e9c18b089d274631389cf83ca19324e6c00f048e272e05383929393001c03787e91182201a3f7c0070fdb1fbc3f649c786620d724e2c5bd1387173c26b49c188f226fe00384cf0fda22f444049bd8f0626ee3c284d69373069c0cb8076841707ec105800e936f070c00749b58b8226ce2ea84d6936303a42f18401135f153c3958378935b12242a249ab932e1a344ce49a986d202dc06381fb001d) (ReplayFast.packedGroup 6 0x204a43bc8bd10ed2036460880c9127230455e47e991821fa2448c8c1112d21a6460886890ab230442a4633917e18ca402c8bf1009217645f885c906b22fc41a4819917e2062439c8bf10e518ce4548632910b22b4319480d915618ca292c8910a4920264498524899f2214267406f901a01ba402c80500dd1fd6404806e800f1fd400347f18fe2001a3fbc7f7000d2bc63aa8af094ff0e8c53f4ad386962b4a4d8c7591361274634889d096ef170c5bb465d8d4619722dec5290b792cbe3758b2e98ef1a345794abb86962aea548c34b15212b6619c8ad894d70d1c535424d85ee09325e5c2fb179531d6313867298e7252c349894098e32e5c3cb4c6f8fb217cc30e4c678ec2128433f4c0d8a36038c2a74b9d89422e725f2c8151017202c0374aef800e2bbc4084acf8fb2263a50bc74713490b2e16589d7971e2532430c337066a079c3f743cd90c2105a165c2cb13ae257c4f7853506ae107c1e642cb8596285c5c78928942f0b2c60648af899e285c44f47e98fd2001a165c9d712be27bc29a835717ca11841d78acf115e081c0fc82cb001e04d41e94c3f808a09ea5f2cbe514992ffe23984b693af257c4f78bff0742118420f842708522fc40308151016a04f426a89d70da2319a5ffc95f13de30fc2308bff181a24e2636c22904c1303662a894c97ff2ffc6064c6b91e2313e34d899697ff2ffc49c8c3d189d2ffe0308c6b02a213cc09b8bff189531ae0308123013931a62d68792987f257c4f78b8f187e2532633c94d18cb1dbc1ef87948fbb18143ee4c6387be253261fca4d187e24e2522c5ad1719025e04b8a44968f2d1c0a84c618152054262fc63903a1315e394864c989b1da43c943cd8696307456788af00ce0b2c26b813707992b3e62b8c4d159d2f960308be5115f0544014813501a91f9600381f50fca22fc416487d899e21f445f88af0dc5297652e839698bb17643db4c5b8e520d7a62cc32100ed31360338c4c959f2b3c0a882d3026e04d436380d509ae0074279809c98af0b5459c82db05320a74032800f09ae29dc09a878b07a131561ef89c698a71b4416c4c51825e0f12625c0b50182311e0078a77184b0a641e74c0d988e3094606806700ca0b2c6254c0d981a0542612c061184a0b5a627cacf00ce311c5678c4d80ca0b3c625ca7707a60f3c09b8bfe959f054456782d298931e241e74c4785b60b5403282991741311614d81d098871bc437484d68fdb04bc00387ed1039310628a861a90ff133c382887f118222ca61fc06117ca30f60e98a5497cb05441e482d2909b213445b882893df2f944f7890a98770c9418e8465032a01da61cc76501fe0e425c1c73b0f9916562ca85910f992b0639d838e93df2b045c189ef12bd2fde2d18ba493df168c5fb8ba5129a30744f74bf78856168c61c83df17ed30e620f894c983b0d2c3c4829d079d305e46181e911a92e0e4af8ac10b4630743c68535083e0d2c60585d709f613d42d18c17063e0c6c19188f100ee2b4c5c18737058a19845c68c3783d2265a60bc78d0a6a107c1a58c0b0bae13ec2d18c17167130d63c486c10d8e1f2c619c735079d30c61ef89da985f10944d24c2d974a2502615c6890d553016602806e98531834255854c984318d43b08688983f081c0074c158dfa1a220c7c06f031e301640288bf10452b065f2895f1582242c60a8c2106460c6c03b8a4d02660f4c14e89ee888701cc03884428acf1f6460245618ac21ccc2b3482f918220ba60dc7610942159a560cbe512be2b04485814b183e306c2d18ba506ae305418f831b075e11944a68ab100ee04cc1e983d1058a0b2439f8a77005619845c6853b0a7e1c8c3c98649132d309e3f3886695832f94560890a984b0a645d14c2388322186430806e901722dc4054ac192be307c5608c218b46307260fcc1b0b46293460ecba51299306e1918c1498330ebc2304c1783a62e321e9c3d30e760f3260ac5a3029e2e3429d81d30e460b6c368879296c71d1c5b14c1383a609fa608c1e9120d2b0605a81470182003c53b8ac0981f0cc45924c0d959e0b5a605c5950b2e0f42604c74b0e9a24c2603c94712a217844a24c05884a119a601c3ab08d5276e19889da95431d742f9857115421f32600c51b0a712ffe3c484d697fb019410382d88cbb082431a865c97f703e42b14a7f87220e3c07a8a7e97f308ec1c74bf797a226925fac3f517e71bf43da45938b2616442af4b4d8e8e2d325f8c429084e01da5f7c33107d22782476c1ef03c223b25f6c33113c12fae5f5869f0d2623ba5f5c8e50d2a25aa51ec325147910f621d843d00ed2fa607c812a97cf2a143e647d18a3612642a847cf8fa21cbc3e74be58b462f8e1f48bce97c31d3449c4bdf8f2e2f76391853897b707bc4cb4bd98a3615425ebc6db132d2f561f48ad713c12c460248b1097a71c7c1ae4bd18ed21e5a5e7cad706b92f3606b85d90ac52f2e36682a29793083c32d4bc7853a135a5e2c1f905320b4a5e1c29903a12f0602782828bb714842ed854c977f1da43db4bbd917e1f94003486b917a21aa5ddc0e302152ee606d810a976f1d6c31e874296331ce43d187a10b262c62525c39f1495047e2b285670a5a17fa048c091003a047c0294bb597160d725d9c3e512c5221e44384ce976308741cb4baf86660f5c1ae4bad86620dea5d5c7330a89)) (q (ReplayFast.packedGroup 6 0x138c2d941b7836e330c172447b8fd220da1f9c837113e343c11a41b7836e0b964af82578fb6263a0dbc7471a421dd467f81b7169e042408780311952095c20787b519be0b9438083f3078e1cac19f83410a761fdc66a43f399fe028407788110517206c09742578eea201c69887f510ee202c40a8cff04ae03bc28d85e10a9a1cb43d986690939095e40380050a3e20a429e872d08f218a444941b78e8e33fc690877506ae06dc20787b70f6a182438182e50e020b8c29f853b0e56147c65a83bf025e207440f88190fe6214c23d84e709ca0fcc3f781d5057d06de3a38cff1a421dd440387f510ee06dc3958339067e0d0429d853d0fd216ac304847508fa224c69687b30dfe33ba0dbc7471a421dd44058815100e206c4028853108e33fc1ab8d330e4e146c28f812f1a6e03bc599810b00621fa40db8d3512a6255c69c868b0d36095c4ad81bf18c20a2c47e4d39836e34e41e281bf07e60874111895d164e256c5ac84790c9a1b544494d39851606ec18b825e9a6f10345928cb49a6b32a43f4893903660d0c1cc8369005232ba699ccff0a761cb42d5860911261adc3d94d31867e0d043f44d0f8eea10345c287b715de17a266dc7610d42336a319c6331a1e34a2697c18107f6113a696c8051016219c40a8481000200c4077810a9a570c2c1fc844c9a53257c692c7d71349347e37787a48c6718cc3a387751a42347c01b8cc30216043c0c38d25081a036c3db8aef1a5224543ed891c9a530ccc1af81d703ce2e143f48d27913e17a2692c92b0fb624ca691c12f196934863ba8d1b0822042268fc92306660d7c0f38ca9127118ce68786329a3b0c4c0c384509a3306040b181089a1f2ebc4914aef8a3a162429d48858f52209e30287e08cdb178407746338c66248a0dbc33f03aa06dc1f983c48c670dac3a3877506660d7c0eb81e703d2343c413806b00d200dc085810f010e0224335872d0a7614f431984e30d3e12e4131866d046a20dc448880d099a16ca335c51b0a3e2bbc07746338e8e1cb429d853d09c61204433886b113216cc26685890c661ecc34a866b04c5209e3ba8827169e04242088829081e1edc3da8703196a163c68c44118eea058c2084829900a201c43387e90a3e14ec29e84e30901209e3ba8d1b032634444138829081e1fbc3da851f0e061c04442872c9a3705640ad87b69a2330140c94d0f8e8e1dd4199835f03d2079c0eb8d1719fe330c6878b4f0212344420787b50e0632d468cc0a10fd9343e3a38cc31a2e0ccc1af81e903ce075c0e98b2d06d61dd46878cff100a01bc4038d11108e20f43f4869f007a0c5c28f82630e5a14ec11a85ab0c5a224a68bc7750bca104268ac1d903d61fa428f8d138e5a191c29e4d0f881e343a688c80710d21fa428f853b0a7a16ac2404d0f8f6e182429f846d132e2b24686c6ef12152b2656486609a171bf43404c15843a3052684c3fd0f6d341e28586109a0b0fd43da4d03907208d2680c0d7021133fe28e85a50a75104620887b699fb1214350865899f71df437387a499f3309c23f4cf788d611942148b7e99eb0874679c0d7072d2a2e37586f315161e8a608c1e1182133c624b86fd0cfd318637787a50e6e1df43bf86590cb600b4100800f09ae019c6304cef893a1532676c5e501dd33ae20284070fe933a631386910c99339e28587e7111133963ba83fd14e9338e360871299c30bf41234cdf8eea29d266ec21306d1336e2508635164e19fc17f8715048a1b040e0865a85eb0bd43894cd988e6193a66bc5a519ab16ac4434cd38a1214146624a758ea229d2668c7f510ee1272667c75704521a44666c6270ce9332e34e847316b13326304853e998f04bc1e34cc58bba179450c4cc3806e06240874cc1821e042401b8b92997f00c413040a58a3e036c0524cbd8efa1dfc4f94cbb8a3e14ea65cc6f3196f1bac26b4843825e210c1484cb58eea1ed41e382e50d7632ce03788b90e0932c62ec861c995f02ec0074bff8d3a2ffa656c007108a0a42655c73d0abd220e1868882995310343a9833915b2329e6518376994b1e8c3d3877d0efe2afa651c22504422e4a650c4750a7d327e11081d504c132764f1849e99371d4c1bb4c998eb61c2c33f4c978ed22efc227844d0f2e056c2c485e9010e203c4534c958e1618ec3674c938c461f0c30d4a9586422a52648c34b053207e411b81d10e620e4c1c780f5086201dc025832104f5323e20f83a1191a118418d8b7f01ea322a646c31f07561182645c34b071a0e443978763079e0a641234c898532312426b4c878f161682642c3c908b20b5a641c5610ac61d842524c818c6e1d0a63fc1370f162c7263ec335066e1fba09cc78b02722c7263dc78b11460f4263cc13308660f4a55ec34b086a296e3c383ce9183011404e48bf8f0e28da45ec31b064622aa45bc73514b520262ee85e1110e1fcc40487f7115b18ac39648ab949a01dc09983d291530d441ea48a586620de2341c6830e621a1a451c13b001d21963ac8c0c8b7b1dfc2de47f790ca1fda42dc86510b521464328850907f219441f482b90ca20aa410c8651041205e43288169007219440147ff90ca1ffa267c8a5099d01be452806e800f2294003486f914a21ba44bc8a51145221645b88848fe322dc3f8486d916e21b2292c8bd0a4920e645e8838906322f44184813917a) (ReplayFast.packedGroup 6 0x1fd4405881f18a214f4396833f06821fbc097803110320f0c225810e98a31cac28f8c509b7f361c3b787951b7b0f6c4af4dbb892e15a26c2c5f31b0936e62d68bd09b6f0dcc1314db594320604203844e9b670c2c202844c9b4336846a343f387e625326d8c36906920d1c6a24daf88e62ccc5a7853d02ae19aa1f9c3f311ad34de69b84609b5b11f40f58b589b5703fc03b43f39b0e0fcc6d34da9900e075c3f44da79ad236961ef89229b27201c03787e9109e0c5c69049bb87b60f7c48a43f39b0e0fcc4bd46e386722c921f9c76f13760fcc37187970b5a13a42d48d93088a263c3ec8d9f1349364e3b786b10da6263c4cb87d91b22269449c8d931b4710343da4d8d881a0f1a371c76f07e60f843c88d8d0dc52a2e037884f062d20ae26788b08dc714ec29f872b0e3a147428f84e51056330c44384cf104222c43718a8b08fa345c3fb8a19025e103c14683c69b1b0fcc3c883e10da21ac435986d31b19368631c8d8a9b1b14ec29f871d08da242c4cb8d91042624e4330863513e226721f9c76f0f2a1e4c2d685a90b620fcc415c445131e1f644d2889311021d1c68a85e9113e01ac01b810f010e3484131882b132e36446c6893887e711144c787d9134a1d1c68a828b1b0600dc087810b010e348413183bb132e364449c8339081a036c11487b507e6331e35d881b198d26ee4dd895e9b3f133c45888811126221c3a38d150bd201ac01b810f0216021c690826304ca20ac37182b103c61fdc6b8c3411ae13676043810e9b37147429c4d998c7e1b3a545ccff16da330c5aa88931116227c28586130c1a060c2f6482b9aea1fbc1a0851f0e5a189c1f945e99126227c443882b1a2a1d1c50c8193081e2d3c084810f0f6e00c42f4851b145a037467743bb8c5235d432585370e5a0ce41a083bb0fd21afc41b86ff04690a2e68a87471b060a2c5454d83881e2d1e38087b49517344440387f5169e04240878869102600c45458829090200146c14a8b8c522a2c32649bb8ede0f6c69587950f2e13a42d489bb1a5e28644eec313030e114a4ddc6d107b61dbc35786d70d621b4c6cc8997134a242c10980bb019a003c1a3863906d2277433083b10a321cac3af8b470e8613e44dd4d2d9aa21c7c38e874b0e9a1d241df853d07f620146968c9d111200f428684b89b331d1c1fe87b49b2f060c06f810c956b10ac55a4d958062221c3f3881710ce120429e8a2d0e561c7428f8d9501de05840ae83c09b2b00dc0188d810816102450c4d938e9a2d8c3ec89329b230e641a1821786d2085c6c7c203195d35ae3a68c0916c624cc6b5892c9b1b0ce46874d578c56355a6c5c6d10f222d443304d898c6a1a8432d49dd93ba19826c3c1b711e136162b8861c958b1d845624d4f95ce353a6c1ca2d01dd34de4f28bf085170ce42068377044a1dd43db8aef15b2036c69b828b100d2cee6c187ef00622cea6c1c1d50442097a6c0c37719460de26bfc82d03ed35f6215839908c935ee0c387f499eb33d40864d798be6187a6bbc6390cc135d601881eb04c91de639187770ef222544434d2184ca06d413141b7836e268a68ac7471a412a2e0ec8a8b1a2933d667a82629ae7102c1bc4d7181420f1206cc0d9021135be1a1839908560e3a545c3410fdd06de4bd88d7036e25346b28a8b0d361e9c3d1877d0efe27ce4f989969adb0c3c1324a8b8f4e1e8c3be877f13e6265c3688a8b12161d1c690877503ca2d6463b864d08f211f4393862b0c5214ec6b68d4b0f661edc206840f0e0a22d445d8839101e08d4187825e9adb16946618893110e201c40183070512016c15f4d6b8ae231ba6b4c9d91245359e3a58ae09acb2d0c3d14d6388a60c344854d61910623da6afcca511f935762a780d7072106de0db894c9ab7105420988069ab331f44404d5783b219326aac34307320da26a9c335066e079c6a94bb184be0fd45d84d538fde33aa6a8c0371a9f061c08741b7836e235a6a6c1ff1672135a6a5caef0a76139e44a84e69a93097c00a82629a8f02ec6a2c0cd001d220e1fe88829a870b8c3da4d41807a098269fc5a50c1d18ce31786748bbf177c307425b8a16184a0dbc633036e096c6618d3c84b7096c69e47db8fae1f6c4c94a1f943e258a69ec9a51a771f544c74cd589ba329e26d853e84b7329c38d871d0a7a225466a8d29030634c412d4d398f4a34d64858d338dde265a12dc3fb1686060c2288b4f021e346412c825b0c221e9428586d1111a1934435848099ab329c38e88950e9633fc66a8d289a6300c40874cd583162d3c66a880510162224450850b0bda1842653ccff194e060c5a78109021e05840b180d902ba00c4308860f0b56142c446888b0fde224c691c33f0eee0a3c1e346bd8d7a1cb2677c8870fce1fdc43388ad867e22b42404ca79a52062c6538cd586160fe42284ca78316043c0188b4f16b6062c67f8805100e202c3fa88671112228440a8ca7112a33543bb8892994f1cac28d851f01de0fdc6534cd599fe14f444a88930a16120430886290bda1cb406e833f0fdd31862408a2c9413139429f48198062006c13241b78e8e1dd469081b707fa1edc3da8d1d15de282417287030e0220642f4889f1036224c44a872b0a3e348a44ac53b09c614f240cc51b145a14ec27184e78fe6226c2d942e595de20144058895114217a428d8a2d0a76))) (q (q (ReplayFast.packedGroup 6 0x38463fa8c7d06b9383e62b835a970705ac0b78b829bf706940ca8bf11bf5383663e872c9ae311cc6b84e0b880a101c50c486186c621841ae4e09803a00a41404e07840e019416d82a785a61b1c1534e0598fa33aa701c81301d53806390879297072e0c1c84dff87ce11326fec34d0ec609041cb4dfb96fe118a6fcc7a50e6e196a6fbc6390cbe196c37684909beb11cc4a44df383c209926f8c0c7001d37be2b08565023e1d040bd8c389bdb08141b44deb900a200402d4ddf8ee2377a6f4c51b0a99379e56e83769bcb11dc63e4de384c600bc0954de1814603aa6efc7731431377606b85609bb700bc182827a9bb31dcc3d94dd781c62e14395854e99d307a46744dd584b2043a6e9c54f0e4629d26e8c4970aa5373e395871d1b01373624088718fee21c26e5cca511f5371e0c584509b8b0694192846a945f03245114a13945e284c6524dc38c6a1a126dec0d70bb2320a6d8c4011b5f06142274da987ca0f6c4894b3787b62cda6d3c19f025536963f488750935365617b8d949b4307cc1af4c479b3e311a612c3511849367e1a9813507a136560e482a29b1f0cc4201837895070d2c5414d8383ce36a26b8c1e918b635c26bec49b1af321dc4404d7183d2193a4f1c6730ce2089c4f14d6b82122f3430749e393c6126a6b4c2271431345601584929a2716dc2f8861c9a1f1c943da4b0387422fc41c7839104862c0a147c6d5051d341615081d081bb038406e89c899df0cec19e87e8998f038c1be4caf8e72157a628c22904c52cde1f283e7122623ec593cdb1042207fc6574b058ea217843d949cf8ea2153467887b2913f1b6c4e742ff85fe0912437c4730d3a192c3938538906b16a43cb482581fa14bc53148198d6e1cb23f3c7d91af11af628d8b9a8813102c20487f480d701ac4a646b38a620d243a1406b9b0e01ac6d344cf8ede106a035c97b1b0e01ac34a869f0d361a2c267463187c22f42267c96d133a18c448583e1132e18d43b787950da2133a318c997133a18d44b6876f04260f0c32f86d10dd21bc42368c69131e28b44c284d70ae21d842508b04899f19646c4848b1b1d106e2d687968787265c4b683c313390fce31a899c8787084c6c4433f86462792158c51f0a790a3e31489ce80d725340358d691b0e3694035c06b11ad058e0ab81630c1d0a2e1fd87e7089d087e42088b30e09064e018810a80d725ec6c383f30786087c14584450ede064c3cb853b0a7e0f8438e851d0a3e139443e86b1067e0a3c158806b00d201e401b8cc30216043c044808704c6106c1b987b485630ac401888190036042c13080df05be2a2a19fc3991afa341423242b18c62371c6c9880f007a21c4240428f926a23e41098da08327087c14584450ede1e442d685a90b62064c36b88811b2a133c04380371a42099408582b103c635c43f74193851e227c1ab887d0d621acc35a8341032601ac03c80370216043c04480870836368c35e4193888a0cfc018810f032634444128d831036370c097833907890cfe2228835067e201c40d8c5086830d0428f872c851b0ba4171825e843f0a2c36c86d310de14ec28e871d051a220410f8a19113f34546de486f85161b64369876f0f2216b42d48dad088a367c4408d7d113e21bc6e187ef006e2ee244fc00503b22d6466585371ad633ba41dc1f704c1133e4498d95099e209429e81930e5605643f3c1550781133e44988251b2a133c018819302ae042a267c8930fce3654412886703261c24240428b8ede1e543c983e10b5a16a42d8828b099d17a6171887e899f0d5c41d85e900d601a401b8893099e1fcc085810f10222114419881f010e34841328263052207dc0008819025e14f4516872b01de0dcc1e345e9888a17a41478dbd1b860ce459b8a189077355c6d6883b10de00dc440810f0fde021c1a0851f1a260992437cdad107611142f48dbd1b86371c50c483b8e361c743a3874d1b5e371241acd831b8e370a1ddc6290c950a2e1ab83bb051601ac0348079006e042c0878089010e098c147841b0d7a0ce4687837301b6227c66387b48d7b098c1328d210d7a12ec29b881903ee20b441a8bbd046a0d04316872c8d7b1af400088190a7a28b439380ef102a21e441d849b046a1bfc33846bd83ee19ac419853d10de120220dc28f04c608741328d2101ae11141ab841b103228b425d8dc30452269435e8aa192da261442ecb2713391af64c5896913022a14550441b83ee20b442e8bbd0682147c06d80a108361af2147c7471afa2f82145c445051635f45f08dbd051e370c6e4c339166d371e19c84091b0136f66e18d738672037c6b947099666055c5a74631867236f2147cd7d088a3444407810f169e21ec43888bb006212046e18d6b105228b41108631051e126c33a87090d7d0eee2228d570c52192c29b84731b8a1d1c1458d83006e043c04383bb04c537166be8d6b0e5a0ce46e1c9391afb35f44d24dc18e4e19d26bfcbbd1afd36f62058d80867f201c037881b0fd2218c097833f0c620a3c39683c70e8e1d3420d43c39b0e1dbc1e18dbd0f2d0a3601b853f021e19240438264843f14ec29f8dad0e561c9c28f86490fde087c14681be9b2b043c0848b4f1b2936fe12f821d071d0f0e6c38dbf0786257a696c8810c561fba1e1c79113ba34ac69785b10b5216b43c8876f14321acc35a86d31a5a) (ReplayFast.packedGroup 6 0xb447888ef7159605cc7908c5917893c8606882d100162a7414c8f091e4230de4788c3712453c8606882d11e22002c54e82991e120fd478c86d105ae0c1445e89a31e3f248c4af83e508993c764918f1b94aa24e278ccf0115e7265c579899c93371e4c39087690c9a266a77bc29905a2034404b82d303a62e0477b4f1792463c564af8f1392720f947324f118f022842787c9231d973b2c4af4f0d8b8e186a712c9a5124638944af4f0b932a24845c889369c4b267471289389e13080462182d8967b08043788b3c9e0f1da453a430186021142565c29900162a740a888a9159539a61988b848603062c2268a7d118d0b4614c800b153a0d44033806109ae2934559863f11521e240b98ad3088239a418082d10d9d3c160b980769e07002c54e87810ba632e43d24efd85e63bf2780c8f1132e1a444ce4eff85320d4473482d31dfb22f42204efb828e151277bc95f1dee268a77cc9970d3a25b277bcecb12453bd63d084fb0f453bce01d8ba89937103464d4ef18dde1dfc3d24a9d826e1e2c53b8a9c9ddf1cf429486610cb61a9c2484eed98ae0d7a41bc45d00d508d63f488370469296e2128a5a884310841e94d658b9a3592775c5190a753ba66be86709dcf07b463e42718c7207f413881d09dcb0a844544e5788e6395a771c13702a13b862d6853e9dbf019416d4edd8f6e0bac3d94edb831200dc0864ed980de22e2454c78911513b5e14b82d29dab1e2c769c13707a131263638c489da3202c40a80ee9d9f1da472e8aeb0f2e1b642d38a189d9b00f40864ecb87ca0d8a764c1e703ae1fba763c3a10721301660281909d67019c0a84ea595ba2c925e1c3510c7a07e45e14d8f86621d5c114837a9a171d4c6c74d05843a342a643c137190d2bde01c8ba88df71d9457b46f58c7e3412196c6f509a61bea193c32700e60cb2735c71d1cd538ee3a88ea4935f1d644d74dd78eb2375a703c7571c75331e3ac8cc682e30e7c0b84df7873e3aca648c00b1bed32260058e06987f0e8c6484b1186a23222010cb1100412bde2ba8af6906b1db441a40a5867a02924e6c009139904ee3c5813a96c30c8461f468f8d1e2d8274bc75f1d2d2d7e3b28b5e9a0b0d446824cfd8c6a33f2756ccb9121505b6038816c96cb1d945b24a1f8eca3ab23edc7db143d32563c18c94993318ec64c4a998e5e1cd454c4ec5889a114c1fc818d0fe93b0e0e482469c5b00dc0188e2c9d0f168c29c4c33853a0f5223bc72f18650b1623b81f30c9d050e2d683e5179d007e02f802d003e0b1416683d1013a050c2804c7b82f616642ff413b82760d4c006800909aa31ec74383d49d8310841514ebf847a1d8c6e14e7d864a39f275ec6ef05b53aee20f834b071d30fe1038c3e9d731d9405744bf8ad212fc2b14d7d8bc217746be4b118d4e2c4257dc6a715f53ade0678eb5817a003a759cc3b1b8a2fc26e1c6a31b8530e637387a085032fc461c80768127024c02982809d630d2c11d8431071d3abe2ea87a6987730ec2314ccd8d1e3332756c52f01fa15a2755c509031a184a754c5090c213a9e28484ba88e311c423b89be9d4b178453a87230a993a8e1c98177071d3a8601584909d3f1da43d94e9d88d6118c2168c029d3714cc3a14103869e040a74cc46d0c953a5e11d843b071d39e61908045040e0a1259fc34d167d37066e08550974f2e9c49283dd12192e9e1ef83e111ed02be0578e7882e30d2c20f8391071e08ec11b8e8d063e0c9403b88ab02e22e9c1514e958e9e101438187b494730d1c51c4a498f022922749c5a30f453a46444850a9d1f1bf43414e8d98061182745c4a109893a26230830318053a1e17c82a29d0b107c2314e838d8e0a8a740c7531ab6201c73fc5e50f6d03ee1a78bf100ee03ec1c84e7d809e0a1273dc18b169d39e60b881029cef17c43c287cc9ceb0d34120839280ab01540954e73803a04aa738c34d001d35c634e8d70812709f4049828098b30bcc62c4b65869e2d9251dc20f147529261a283d0871b29241c64e6f89321d442f086710e421eca736c74708061eda0b4c169161d1a1e3b086a509421a1a6c5c5ad1736398c3918d8b083539ae28c872318ba1682734c2f905fa0742733c6ef141d2d9e27f8b669463080c5184e6586620d6a718ce3106f5398e5cb87929cc307a472fc33706bd39763b586d30f29396e36d81ef1cb3315c58d4e578a7a1c9c3254d2d8c5234b21cac3ab064a0c745f8807701ea0e5272ac0f90eca15bc5064e5383de1b6c58d87250f2939462d187a696071d8c5814c5b88da316c3274e4f89ca2ef4433847e94d30e8c5344e4d81062c4a725c2e10c26183c04581650fe939261a68047001d391e1ad87290c9d39160ef87ee9c8707a43284c03832a069403b4b838342300a57cc42b0ebe11942318b8315f139060bf81089c7f021404086109c7b37042a64e3b964a08a439486729c730c5471bc76b0dae1e5271ac6ff143138ce24c85529393089411089c89c63094c0854e2f82f20402716ccef100d38ae39585509c531b4c0ec89be8fa31d5c07187d09b6f36dc0864e2799de0dea712c2291c47100c3a98a4e84a30cc4128844c9c43169c3b687969c3f1e5c3ca84e91c3b169c440425186ee09441ad4e1b8b1221fa56dc69d03d211cc56d841a9c3311342298db107fe385e0c68a189c2b0c4c709c18d08a5)) (q (ReplayFast.packedGroup 6 0x2e3262dcceb0622384a629ccab0d1130ee0c6880e978b08a41ba4b1f840e3b7a588c7e91ab6373a54ec5490ce922a623986508e23091c1cb460387ca2baa2a0c3111431134e1cd836886fb0cf406d837a86570ce464d42d18b82135a125cdc5149a30ea0b9c09b1d96340c2a08ab10c7a0a64168835104961e1c1e783f5065623c449c895f124607fc16981d1060a08740b9432b85320b4404d8ab100162a747848c6a8497026c7658d030a822ac40058a9d05320b44784835104960df40ff832a86fb247c34d88dc8657030c1d883688497026c7658d030a822ac431e829905a20d4449181ff05a60744182821d127223c44d2895f080605ce1be81238186235a04dc00b153a0a641688f0902e60f2c04d84d909a60d441258abd18f2314c78087110c06048c1fa8c250e6e22a40ff82d9065607443688079043a265c4bd899d134a257c31384050e9e101c62685a91c6a19ca579c161021122a61e5829904962af404d84d30e22048c787829900162a741688f09049631e46298c368e2f25ec4918143131d180e1688299049631e46298abd0136134c1e5878d02e6002c54e8f090e22048c38b81ff05a60b6418286d109f613cc3ef895f132e25ec4ce89a50e9e1da4634898f0c0605fc22847179e421b4416b83051e3d048e20f81228497002c54e829905a23c2412588bd178a0b4c0ff893911e2265c5c8892282470a6416888bd05a607fc0e0809b05ae13cc0b9800b001a3a2418188ab1806027409180d48497026c14c82d104961c5c454809715e607e462982d90266316a579c24b11e122a65e288f08e2f092c14c82d107a604cc579424b85320d4412788a904961c5c61287370f0e07440ff8e2491530f2c14c82d105a6074c0ff8f168e2f093c0058a9d05320b4478483050e2e265c4ce8939018630dc58f471780162a7414c82d11e120c141fa824f1e02257c4ce893911ae08a41be424b85e2092a04dc00b153a0a641688f0909ae2c4431f878901360b6416b86cf03a60c141798e4311521c5c55e899d12722c7c4cb48a981360a640058a9d09ae22a40998d0319d1390e14c800b153a135c454813305a22bce62988f08137390c0058a9d09ae1b441688299115204cc629863f1e120d44478809b189e2bcc0ff82d303a23176182821d04bd2bce0058a9d05320b447848c4f12463b2c579409b80162a74588829905a2074c169809706a2135c31f88a90266314c222832b01360f2c0b9897b0da20fd43c68eff157a26943ef87690e8e051c77d898f18ba187a77fc35105320b440058a9d09ae18fc454813318a6074c0e8821d16220b4c1828f09186e265c47883f51272030c46b869b06f93bf64ca81e91241180e30f86230bb2180c5df857112fe2684347897086fb11441ba810704c50dd61be871f06e93bee2d68e6286570b4c0e882f106553b2e558800b153a0a641688f0906ae30dc1e58d031e26390e2a0895e9a07340c14c83510c7a09040e881d30a823b2c1e54d0385320d4431e824103a207fc4914a458ec609046fe8115071d15060b982d10532002c00688bd05a607fc5228541191e03522a0c299117a0b4416981ff0a81291614c88bd05a20b4c0ff81d302e60f2c0d4897b124629144c74ce985320b4416b800b153a135c5888c951df9316e27d8150979b146c071855095971ca438d837693372f343db43cb80162a741e58cb913450f2e4cd89a305320b4416b88bd05b207e40ff81c703a6002c54e8f0906a21e041e783f505e623c4491832b189e026c78e8abd134a1d1c1e584d70d9e1bf43da872506bd266e0058a9d05320b447848996927b340c67543cb8baa316c28041739e06268c0058a9d05320b447848173156223c41a880d11df60f2c31e8ce903a2074c16b86d1189e0fd43328923132e24f43d487690e8e266c5df87b5051a2b2c72185890c523bde271887e927b248c1fa89a5127a2af44af893907ca3bda49eca5b083e295449e4efb85320f2c0688305117a3bec1fa8f1e9df73c0c4d14ce982e62ac416888f101a2002c54e82991e1208740e082d3060a248c67489969def1d341284ce98d3607a412f43cb82e62ac416888f11e0603440058a9d05323c2461287670796070412082d305b222f43688ce912463c543ca81e907ca256a674c92513322e4449d43cb9e06268c068892306a2034414c81730c7a07440e98c250e5e0f4c55880c5027e0f2c1d9838f1e2931661f2892a85a3002c54e806705a22c42558c239178505ce0058a9d02e62c44033829907a604cc6298ab111e1314e54a8bc4983307a41b14ab181a205cc612873700162a745888b3d1e06019c14c83d3018a093c09f83cb156230dc7874acb85ae0b4c36881d30c992ac6612872f05320d444cc8ab1133d0f2e14c83d3026603445bf83cb18312ac649281e9049e0ecc52a893b071e33a40e08c5287970a641e9813300162a745888067184a1cbc39c835116fe119c16b82d3156213dc0e08efb072e15ac05741739e0603441688c591dee2b2c0b983cb0f7e1cc43ef841f1dfe15060e98f1c87970b44782800b153a0a6478483cb05ae0b4c36881d31e310f2e7828c5900162a7414c82d11e123c0c1a880d1012e0bcc45e8acb079605cc03b809b0fc61f7c2e38c930a821d0c0e382d90da23c8661b8f189e0b0b445e28321012e0bcc7828aca98b3) (ReplayFast.packedGroup 6 0x173c11e8a170e8a18d46e1894d1eae15747914d6b8b9e08f43a286a509421a1439f839718c723b44af4bf78e962fdc4ab42cd92aa0f8c1eb890112860d2c55e8ab11b3e0f44007813715a6081c5e383210de62792053c52f06a604d41ea80a7059a2b143e187a68ab315646b549c38dce19823cfc7490e96260a2acc74d1cee156449c85cf0e3e1d1411e839f1d76318c1ae45598e9a24e43a285cf142e39dc7a3874d1eb2268c1cf823d08560e341c7873b0092149c3eb8f5f0f9a17dc2ac89c30f3d3d663518635160e3d6449d8f5d8ef63d727acc23d08560e7c554838e9cef39dc4af4c818f06320273bcf591ced012611e85270ada209425086a50abe1a1464c85f70c7a003c02484d69cef39dc4af4f138d4618d45838f1297ef1d2c3a487451812260c4c3823d17ed39de73b8bd29e272aa43a14f03932e1a644b64e779e8e149c3a68749142e1d141f183d71cee3c0c7898991120a251c3bd85d3086a0d2c3d283d1183a1bcc78cc13709ad3c0e4cf890912961dec2e98f03086a3c8c68f8c1d0c813c4e50b8f470e9a0f8c1eb8e770b9e1d1478c4e778a4e14d449d89291e2623e43bd87a50de61bac73b84d69e33062c11e8f189eaf10d41a583969e332534679c435069633cc0844bf78ef60f5c4a2843506962fdc1e84e778bee321a5fbc0af072d2dde2e087a291db035c5ad47e78a5e1d0a2e7c8f10b9e11143a28bf711da285c3ec87e70e921d344f78b770856302449b892f0be616dc4eac9d50f061c2c3e44b77888a27bc3ec87451cee3d1c55687831ecd1f9e2e78a170fce10ac5f047e78b9e2fdc4768a170e921f647a38aad0f0e3d5c5fb85cf142e1f643f38b771e8e17cc3e7870f1e32277c6c24b778fb21d1473b8f470be62ab43e7878309ae1ce42f987d90ad62ddc7b1870f13bd3d7e3c18f5e8fcf23b45fb85cf088a285c3ec874d1eca1e0c3c287e70f8a10ac217842d1812135c03b89df16ee144c49789ef0c3d1f9e50b8f650f0a1e0c4768bf70b9e11143f389ef1ecf27544bd47e78b9e2fdc50b8f471eca1e143c187870e761d343a488ed0e8a3d5c3f389389eaf2e3c4a547e78fb217cc3e7870f13be1f9c7ab84d69ecb1d342e78a171eca10ac49c4f658b9e2fdc50b87d9155a3d1a7b1c55f0c32143c2524b778ad62dda7abc51309e613bc03b8a7101fe19ec1cb4a5394a61f3438585f71dea135a5fbc98f17ee23b438e8b9a91db285c7b38f631eae268c7b18a170b9e1f5c5fb874d0e961c7438f87451e8a260449a842b14a61f3438585f706be14ec47685a3157e1e9a7b1ca171ece285c2e789a30fae283c7a5c7a31dea1b9c1684bf78b9e041450b8f4b0ef61e1c3c187851ec625f426b894307be1c6438f8b2d06b62fdc3ca890103a606543688b7f16713d8e7b28f629ecf1dec4d14f65942e3d2c3c187850f0e1dec39b8f650f0e275a7b2c94f09ae033c05e800f167a2cb44864f4b9e9625ea5fbc94317ee01aa7a5cf4b1ec73d144cb4f618a1618327a5c749133a1d343a587450c6a261429387431e9624e27afc70b14a53d763eb8a108b9f173c4af4a9386962a4a2e7c71f1e9e173c50b874b130a3cdc3a6893913461dec5568f5b886a25341eb8bd29eb30f945e94f378faa268a645c2411429173e4c7895f11e2322c2e78f369eab0f944d14c8b8316173c50b871f1eaa322c1ae4f578e923d144ca4c8b87ae0f8c50b877b0e9a04141ab83b31e8a24d44838949086a2aec6808c8a9eab1c7c1ae877b0e9a1c741f183d71e9a168c29d892f1202250c7a8c4350baa17047944f4d8c8634e22e7c8f112be3d342e78f509ea7035c0864f519e6a0f947a289989e9b173c7a64f4f87ca0d727a6cf4d12bd3c8e3c38f229e9b1d247a68e8b17a53d363a3874d0e961d1431a89850a4e3c945e94f4b869a0d3c7a4c0cf001d3c961f283d718b2253c54b8f2386961d0a2e7c5cf11e13bf61eb88e09ad71d244ce45cf931e173c4af8e7b12d9263634f896c8b9f23c41ab8f470e92173c4ae898d1ad63bf47924d6b831615b429387451e46168c6b545cf942e3d1c2b685270e8a128453189ed01ae17dc2e78f4916b63d144c54f499e8a256a2e7c4a10a4e3c8c35085cf1932135a7a3c74b13093d1638f81e906bd2be657c8a529e872d0c5084f418b9a264a79fc16102193cf61908ad29c230b847084f3b843a0fd41c64c1192721d5c4ce48ed91da304446d4e2f9c5e157a79cc6130b1217b279bc3570e2e268a79ac3570e3e30dc1ad4f3383da3842798c5271e453a2e4cf83e512b9012602484871d15316662c893a996f170465b4f2f8f0e0d445db4f2d94f625841f488fc97672ecc4d34f2b9816135a794cc1d09ad0076103801d04fd024e35180929e4f00ac2a24d15947a116407f838c8f3f15143cf8d14812718d451d802101253c9638f835e9e4715b44d64f218b763c7e2968c869e33265c78c896c9e3b122c0074f199ae225ea78bcd3513453c563f087a69e2724ec2e9892e89bb183c26e86109dff0ff477f4f0f86960e4a782c4730a793bfe1eb844e96971d941a58b4a991b06846464eed863e0b2a76fc4990a993b2e4e4837a9d730e3c75c838c9d130e840d084609c871b4415f4e258bc22b82709c1e91dd9373e3c087a49b8b168c5e84ce98c5606fa122c1c9048932ae06b8552993707841b14c7983d2)))) (q (q (q (ReplayFast.packedGroup 6 0x763a4899d0e9a24e47a38a17003a017411e80c908560e7c1c680f911ad0326064895f1eb6285a010c73f047a0084554405d80ba23c2064c55d1e8e03e402e8c9511e1017650b874b003a1d1402e80c90fb2040c21588d707420b344c241038206017450b80c90fb211143a6801d0e8a3024464893b0be615cc0d78c6f13de24bc68989d4859b03e4556857313d903263a6893917a6285c02e842b0aba040c3a58745059a03e4763873b0aba1d2c02e8103142e10ac1d082cd0e8a03e476387410df62a0c520855902861184182838d043a1c744c680c904be07a44c58b9b1331156607c856f1655032602e8a170aba1d2c081842b07420b343a280f91d8e1d0437d898d14821184182838d043a1cfc541871d0192050c12f81d303c214f4236865f0cf61f4c2fd851196fe242a064c56f01910b364c3855907d2240c0d08c8e8207285c02e87d70ef61d3408182cd0a22121e7a587a0859b0e8457c41039e8e285c02e87d70ef61d3400e8745119210ac529405d92be2f4c50b874d0e8e1d14166855d00ba01147968cf318b101767a3805d0aba15d4243856f0e9a158449a892f020624b22b0cf4700ba157424383d7142e1d1407c856103d225240938a928ac33d1c02e855d0aea121c2b7871a890f0f5c1f187450e8e1d3450b82cd0c862a8c69a8a2280bb257c2ae805d17c21d1450b8f470be603e451585610e821ce47ad8a5c80bb257c3a68cb700ba121c4998c5914e624ea243c05d0f8a157450b874d0e8e1d1424382cd1a29017665b8f470f8a15743a6805d0a233d1449a405d80ba121e1278f3480bb0f5c1f18a1700ba121c0f48686890f1e344838949086a0f2c5fb89ba80bb0f5c1f180f9142e1bec4128c1b0a5a17ec7a2877b0f1a241c4a4843515760f2c03b800f1e52017424386f30a2217542804cb78f8a15740628f4512ed1f164af874d0f8a24e2551c2cd07c60f5c62c88f912521bbc68f8aa313691f163e28cb7131e359453989a29acb285c3bd878d0c6a190c38e871f06b627840e98f170cc2242c2368e871a3d32de2ae8a170e9a1d1c3a282cd196e34560228f2d19e710d46254cb787ae0f8c1f28643142e3c5c511c7a512163d444a647c59e8e25ec2ae874d0e8a285c49c80c98a4e032431a80f90ac62aa43a187c51bfa288a520c3a10332090c5204c95874608f41c64c11847a0e525fbc7871b3d2d8e2478b4d842a1982081c1e902052a0e07c8a8294db08245364aed890a197a560c52f001d2ac60cf807695470a7464a4a7d996e241a539c719083527b639d873907221f142b149bb8182003a49bc2410d091e7e11b8a728e3725ec4cb8687820625b22f4c04d00ed173e2fe87d28abb007446b40218d46008204bc0471ce6025c1c0c02904f507e635885e882071c6c08141a7843a125c74741038d3a3362048ca7d119900763a285cf012200743a4874d142e1f64081879f126e17cc215839f0f9a1f3c39d878303f1040e3a687450b9e007450b80910fb2041408185f3034e24e2081c7d90e8a040c60441f99d2e1c4a081c23d08560e7c0d3838d071e17d408141a7847a10ac1cf8ac10f9903fe3448aed0d010256556898480931c2c31d8688803b2f4c00e8c110e8e00745a6879f01221d141b582cd0e92257474583d70faa252c21a8aac803b0074024874d18b101263a3801d16c62a5c048401d8122173c3a381050e8a0dac0d38bb3059a2ac40228435003901161ab804513760f9449f40458aba258200ecf2d003a029c2f983570fa61c2c38789b9008a26ec1f282cb1e7a24fa022cf2d12c20f5c4a7834b188e2b4c1e88065008a0c8409b8687013900762f9856b13da149c024823d190603f407f801d0fa610ec21e838113720c845b08f0d001e0254551401d8e1e19e403b89b906423c3400e8095001e07e413f4ab18e96255c1f28bf6834f02442e78747034e2a5e3ea8d64834f1e34302896307c60f5c7a0890f12a22a5c5588ad3034e0c840308151026e04d4007820711822cbc343c51309ad02462e78745142e1d243a680910d0e24dc5e9839f15f2267c1ef817112952be63eb877b15f11a1e3438bd298c716b44d146878e8a173c50b874b01222f8411e842b073e3aec1c6838f01ae1cec57c87d70ab2345472084608ab3261c1ef8944828725f41ef89428123263c5e9874d0e92156450b85cf0e8e1d14166809112f2257449b8e8b02860f8c1eb890912960f2c21a834b183a367c1e8800f15a604dc103832116e6135a166c3570e6e1ce43bd87871e4a1a1a048c74d0b9e024462c823d05991a1e4b089bb127d15761eb894e859b1564053874d18b2285c38e8745059a2e6c4b042cd8316050c1eb8cf3129d029e4aa83e512f902463a68559142e173c08283570e3a1e345fb82cd0aba0eb4495892f07c60f5c47c892915622acc053892d01221a8c7828934812324b403083211cf2003c1a9813507aa0a744da8d1f02a224d4048869908e60a140e98b58814f2acc1908ab10d4a12840278c991cf20a144da80a7001d15762ac8a17059a10d46b585cf020a1e345fb855d142e173c11e87450d4a128434386850f8e1cf463185689ad725541eb8942859b1d3449c8a17020a173c3c68bf70ab20b346b5855d820a173c50b878d17ee257c2e7823d142e1c743a2818b07ae157408480d71eae14f46fa89408abb) (ReplayFast.packedGroup 6 0x25644b185e111c6257428d8d671aca035c5b685a30e3a23f47948c1f127e1dd41998eb3960a19a43964c1f8b46238c1a587810136347c60f895b07ea07a456e835e8e3b168c596893f02f71e0454f412991c624543b280f90ade15d44aa84a512a635c44ad817b11fa1f1439d87390efa1dfc094856909ae2b8c2ea8eb282f715d407c88e3122a2cb449f834b0f022b4454f817b0b8217fa0bdc781153e175425287650ad214b438e84d6822f045c0bd4f419ace25ea0bdc17b131d3bfe1f1830d1ad607845bc8db3080e09940408c0485171dd419983d71dfe34ac1458c0507fa021c2264f3d9dfa307a791c1611c6505ee0bd89a49e1b072460f417b82f63c341a58f229e4b146c2f08a750f721dc43b987031e4a3cd2786c0c51e193cd622884dd19ce0c2c24c887e9e1b05ec7868f229e531cbc54f4f239e4633944a64f25830a06347474f239bea246a786c17b0afe12a408e836b020a2e8c04d8efd07ea3c3447788dd11ce23a446d85e10a36316c2a74f0d9a2639e277ec781079e0a844da8a9e9a271c6c53a85e10a361dc43b987b919ce06140c68e8f1b661c0c68989209d1f22546ef4e79887e246262dc3e31c0a03ac40a881318b639e2743c31108a539e670287b9089e1c0c0c6880a9cef10c41c682f7079d339e22884dd0c220c4c673471b923635ac481443f94f6240217ec81319d505ee08e87650ade15d4252812705fa1cec3a0834d069615a4155817b071a091c03a85ff0b822a7a0bdc5d907ea05ec3db85ff0eea170448989431a3e297217ec765024e0e4c08e839105fa091c0e68ec30aea129473b82ab087e05ec2b487390e3539de3c083d5028e2a7a73ac3fd12991c6e3a1852d19721c6a712c6ef1aed07261cb81c9079d37c638e89b48557262c1554d6b87c60c342264c1f872e0f3c17b8246823b045c08e4a17930e38944be411d823a0e7450b8bc3816e37c25a9c0d71acd29063b48bbf1e0e301c4b983db0835284e1ed84ce823b257c4c7811d124525462f08d6719ca035c7878912823b29044a889a50746284c08e8df51c8229a62f0823d0ec629d43d983f50dfa0e3c39f80fe823b1d8c11e83a306963c3c1c7811d07ea1134182827b03a60d8a511c3a3047a1d8c02886a514d20a0c0e9830506b611341978b5294270e8c11e876301f20e4c197835c92a329041d1823d0ec60f5c1f18a131766254448787811e1e2f0c56980f116c2003a509ca4114460f8c73a8c1f1ad6284c33d4d6b87c6288c60f8a531ea9307e1d1823d0ec635ac2bf890117863c3c02886a501e2307c5344e75874608f43b1866506d6041429a857f095201443528d1314d20a0c103831906422aa4751807694470e8c11e80f916ca288a720c72506b932ce395835c913b227445d85b5099a1c12520c95f1482263a5f0c33706b9299e3b88cb2948319941b58105148212a42ba857b14ce249c46e891b1232178428d8d651ace127443a887b10ee205c6b08de1030a06345f08db319a1378630784dd0b4a224a6b0c771160a29d435b84071bc21cb2679c5ad179d299e5208cf3134a15ec4bd8e050aea12a4332836b020a358447485e11aca359c24e8a6701d538162038dae81d703ac051835c9ac315d425486651b6635847028453089e3bfc1898407128a33446b24e05830a06346688d651beb2ebc4a24d619b6615d425486651bea114c2278313080e33441668d651ac137d66d984a9030a063466889851acb17846f44d619936240a679ca41134a15ec4bd83d70aea12a4332836b020a35844a28c0719e53586082836b0cca12a42ba82cd1a2534562f08a751c76300430687710ee6127426d8d789a270f8c48185e119e7146c6b3854d093a21d443d8877102e2f8430784dd0b4a224c3b88b0514ea1adc203872d19b30cdc0754be18a36112453a8cff112a1dc44404bd38d6221fa56dc7f519d60c2c2284a738b462a7a520ca4114e62b6c33d8be117a6249a5f0c665134a2a042b78cb70ed22f4457585a70b5e33646038be11d3d33661fe8eff0c122efa65bc98719ca253a56dca4115b6322e062891898df31bc5754adb94e629043328adb11ea239c47989d50ade1da45e88603191623a256dcadb018a25fa56dc6651eaa031456d4c8b8bc22c14637c5a70b5e2f86358855895b725f43b48bd10b4e16bc16689011c6e2de4304855894e72904539897f0fc23d0a539ca4114e62b6c5e9c913123215bc595cce512352b6e5398a4115470314540cbaf1285284e4c587e1142529ce5208a7294f70f8c64d4a7392f6294e3f08f1088df25c44d38adb0b5a2f7c3cc846f0f2d0aae15588dd1ac2244a155ca5311c2236c199877507fa2bd41df82ab0899294e5298baf11f60c345bc89e1089a0634702446f8ed61db45ea846f10f929762fd8937175e2382529c1e706c517ee2fd83d7128235c44a44a438bfe15a2520c5350afe03e409380b5144703040078a178ec639d24f6ca7b124a0f9c47b49d591ba0f94479498b950e244c1ec88f6926f3be41ae8729066625044a481e919b1209631a87430a5a287438d47c58fc2289a38ec6e70e371f843d046fb88ea14e2343c1850c1d19ee6d48045124917ee77e88dc8ac328744cb455d8f021e822accedd10fe1eca166c173174506be2948c86825304a40cf8a42820718f449b40c9801a322a02eca81001d)) (q (ReplayFast.packedGroup 6 0x17642b185191ea1322e4908d6b1211301e2f08a73128b146c6148c0081d724dc1b58b531c0a36cc70a8baf180e25144058ae1102a03aa63dcd611bc12ec66dc894f175e249249bca8112312096412893692972ebc4a545fb931617ec412877d0fc226d4652446f88de24024d3c0d71e8110fe63d83d0822b263c4af80c5022908fe3138691113d045608a80c31d15045621f811500ba0dac082823f17623c340618c8a847f0d2c332823e887f269c786843f11cd269e061805d0cca04544d3834b06d632dc48d88dd1aca3c941fa80c1016a3bf40074cb78cca041465b88e9018202d42f08ae1001e316c04d88da996f1994082811d1746026c53d8902934f0d2c11fc76501f237bc4d38f0f0722129411f843300ee17a46d34a41996e045c70b8a409e1b030c48c4c8b92361af44924bb18cca2ec41ab82ab1ece0474479411592be04541ce8f0d15472a8c6454f6983d22bd2786c39d12463c344784f4b8ed217845e885af0b4e3a5474f8e050dfe28640c684531e77022c3084f0d822a10fe33280c51746026c21f411592be0e7408a8e8b9a26248a6b4c8fb1316326a689cbaf129904a639287670e460d7c29d81e90b46347c4a44115873a19941a5811511ba0aac4798781018202d4007809b1dfa047e46d8f5507ea0f8c3db8bb317690456094839d06960454332805d06d6041406080b5001e026c47b830d18c23bf408f83f51236307c6894c61924a27b46dc411f8eca1a541a58cff0f023bf456883f5023e114424b8185031a318439087230ee219d444a8d68825304141b5839d023a0aac1a581150cca017474581291746026c77e8e8f87ea1c6a745cba3013638e648689ed193504a63b2866502521e041fa8433086201dc03c8f5518c31edc2ec8ec30ac6146444a497186963c3208ecd650bc2359c28d8f25080e10145b689710b5616946308e3f1d1e047450c4c618b4a16ac34a84990bc2099413181e903ce19bc3d98771110221ac6304e338c22022c2284971880e0c4c223897119d5385e1fe89449a7f177469f4d09975e25225a9c3d7129925fe44988b30e0d017602e89a4822f17844bf405d931e017408b8a7f8746294e51c8bc2947f153439187270f6e3cec33a405d80ba257a08ec6ff160901765a98117049e04745298a3f00ba035c07c8f65069631bc2f089871306246c3b483e50f2a2f44274860908a6113c74a83f51a1201e41888a7f1c2e240a684c5e500de33144278e3898df31bc49089171c66246a637cd09133e3a2c3b48bd118de3a7a684cd090a9e154c39584991e9e25ba684c98712ce1da41f28bd11d3e3a5470285af0b4e1bfc50c818d1d511fe633d8f4b19662cac65b8e0515d62f4474f80eb09d2169c37f87f894a72d4c08e8d0901ae03e451f857f14a63d967a58c070bc22ebc48d4f4b99663d2c3db83fd128238cc4a24f4b8e461dd42a789449a132d4c51f805d822e0174062857e96a73d2c68485751ece17845a98f649ecf246c15589869ecb045c1d18ba3148e0fd45df89a29e9734247a585751eb7035c7a34f598f423bd462484d69e8f3d1c6b389849e973d2c08b8d090aea3d641fa83fd1eb625147b1c51b1e523d7e2d1853a9eb70e8c7ad838c96572cac4894f599a123d2c2ba8f471eb13d6e397873507120f440a38f289eb31cbc3db8f558e463d46539853a9e97045c79ecf3d069a0d3c4dd4f459e8a3d1e2f089849e8b1edc3ba894c9e7b0e8c1c98f23846e2e8a684cd09022d3b0e3da8e950dfe3312701c7210f5619ca684c5350afe338607c805d874602d40608e710eca0172659c94b0eea342260fc4991ac92ece304844e822f030c08b497f9b7216b44bf49a786963c3c670839092c7267c7458db88af70d2c1e7838f082f0bdc76141298f020d2c79e4117823a045c094891512c625644ae8961082e36e44aa856f0af6255c60f8952882f25843b4895d06d6041402283df1e5a2ecc4ab85e11e0e2c1476e89a70dfe16bc2d685a71126255442f857b082e3c8c4a94bb381361da4082856f0aea255425285ad134e176450f89ba934f3b74307860d1a362686044818e825304a44c74927889a113c1898c048253045c08e836b020a04a4493892111ba249434a89a11236178478384070d7a24642bd89170932153477985530a46380c67549a1924a1d9407c856f0aea24642528db90b5a25fc2ec8569131314645cd497f977e23d6224860e8253045c08e836b020a04a447a88ef13aa23cc70287691b72239c2b7857b11d223942f08b0509321bfc2a98e1f12e3204c0754129822e04741b581050252269c7a28bb3134226244bf8695196615ec4b884990a9a154477985e301d62054405830b044e113417586769e8b045c094810506d604744d380c51761385e3978ad299e738fc1324c1f8bc232cc76f4bb192f225f44b980a70ed22f442f08cb31c0a2c142d785a70a9e1bfc449881101d5269e5d88bb319e6269a5d8c53506d60414155899f130e32dc50b85e118b61c744864129822e15bc094897f12fa029c5e88a811b6638142d785a708de2de6166890088df38dc70b8b78825315d408b8129176611ba094c117055604742ba8beb02521c74471cbaf129d1c7604d8ba285570f946dc412981f21d944f682ab1b720d2c486830d1ad607845d84117822e245408e812912ae1c7406289548e3b) (ReplayFast.packedGroup 6 0x1d844ca886f123e2d542d186ad153e1cdc3b38e6d0f6a33c4303486f9ad629743c087e10aba3bd43d186d114fa168c4374995924625e612887e113161f143778a448297244449682ab175e35ac6b8893b125223e42fd893481d7017407584a90aea052c260879f12f1252e26d853889831e7c534414b8982260a075c05d020a15fc2a3893917d603ac0a5897881d72fac02e89390afe151c082896b1296052c075892092d7052c490896b1ae226524a5c1050296252c490896b1916229452787811a3e089411085a315633aac0b188070fea27dc409800101d92a461868dfe85ff1a1433f81c105fd29fe1a28a0694db021c79d48398bc229d456e87b90ee20ddc11287048b4b11cc3288b550c9e13a42d287210c5218ac56588810f6a0ba441c8232902f2b846b2849d19a221d443d818d102e31ea534cd6514ea12743b887731a2a21d42d5889294cf39b453387b8948f11f4327460788e612d43038b5493ef32ec3f449ed920e11cc47f49a78e4a1dc43b985ab0f720ddc4a8c22510fd1eb639687ad0ce5237e3c08a728ff3178446f88e7080639b439283771aca19bc3dc479f8bc238ec56e8b251e4a24ba260c105098215d449888e90e3b1a54201814a898324b4472840317d6052a219c92f1b7224ea1c5c40307fa24a20cfc4731449052e1148b25178a381c19e8add0e0617940768811102a33bc40583131a91044e26084a4813707bc1b1405d80ba269204bcd2b1b05017604d8a7f131e257c089809b00ba0e2c0a580c50746129c04b80d7033d025e11e87630746025a1c5c0c502260e2c04d83a306d6041425385e10e3a012c02887f90f3e035c5488077086620965238ba28e3b044c1c584a70bc21c7406b88251ace2462412c5e101d6359c50b80a71e951e7e25385e118dd1c761c5871d01360e8c02e8ba3148e0fd44a88f448e3b044c1c5809b018a1e7c48c89251b7236a438e89ec8f3f129c0758f3d01ae285c1f28f4a8e6325bc1558964894f3d9c4b9438b99c2026a089c11312bd067e2f0854f0e4629a2089c05d0136044c0a5823d0ec60e8c4c285e114d21c8c2a780d7012f325452b8393012e27da0a5c23d0ec60e8c07c8b65192a295c04b800e8227067c062814b02260e2c67284a71ec6250a262c5a316d9129e2f0809b00a2269c56a438b8eca2612089c765022625e44c18b5712d5044e04d83a30d1a0e2c2f08ab119ca258c06b84991282044c56a438b8eca026c1d18c7312ce37d44b984730e3a32920a5c19f0eca129c04d83a300ba052c02880b50e620e2c262891e871703143b2872f07162092398c995098b1a9c262879f1e390e2e67285e10e62026c1b581050716250c4a48d670d4e316c53688fa8717178404d83a300a202d43988ad501ae0e2c6b388b712ee04dc3538a1d17921e7c007414b833e03143b2809b0746052c49089171762246a0a5c19f0eca1cbc0a589791306301c4b5414b8eca026c0a581131bea33944a18c1f1281044e025872f0e6a0e8c568807702262a420a5c7650e5e026c1d1805d104a178455880d70256052c54f4ad581360e8c02e89509563359c2a9849912c92546397873515a204ac73b8ab0904b2604243cdf1153d067e04d848700ba02d465b80c5074602d40cf891b1232254411b89ba833f0e8c05a88250bc233940cf89431ace035c655419f874601441a58eb10f022b4403b819f134e04aa412c3a300a225cc6fa834b1d621e045688077033e3d6c095448781360e8c243805d094a20940628ad4994b260c48181ef14492b561d18ad518e7248448b891b0d1a12642f0896295ab0e8c6528df50bc23394659894118e62b52652c3a306963ac43c08ad100ee012c0cf80b50256030406b867b001e2cfc1fa8ca50bc2374a652c967130625cc481869308e607bc5ac448781360e8c02e848700a202d4652891f196e2ebc4a4834b1d621e045688077033e03140958f5b12ed32de1d180f91957295c4dd4ca58746014405a86a70f3e26ea243c09b074601742528825090e26044ca8969176317845ccc69315ab12644b14487890e2a8e37787e11545121e02e809b0746129441281050fc20dac2438b2b1bea17846598df50bc2339447d8c5b1ec92a8e5138a4595aa1e9a4c5c98b090f1e042434a3f8e4a0d6a4b1ccab147d23be5cc812a904b03e46f7467b82e6003a04dc98f0136257a2fdc7810f8911be0b0854e823f38fc13141158b3a14ca04dc0c30136237408a88f30556047a08ac09b022a047e06288e6822b026c46e811511de2ebc47080c1016a0d2c3c0800f02e6047c522409b8186026c237867b17622a8a237c0c50253030405a81291232003c0b98c60825304a44be8ba3014e2bac5e881731b66381427485a708dd04a61558ba3079638e2075c96312f1026e04d8129020a2cac06280ea813703140948115018202d404d85fb1cf2340c5d145fb8f1a030405a809b0bf617843b1834b1aca125c0078a450c7a09041fa86890dfa1ee22fdc34b17460f2c7478a4481370d2c007809b19160fd477e4129818a03e43b2811500ba329449b80c1016a2aa4007894b1bfa0fd409489130eea1edc2ec85630a321ce47a84129926e2ebc6b481290f6e17642b18c1b0e7217ec412494b92962482652c78d194a2e8c1e58e78994b1e041a580f90eca017406080b5001e3bf41fa8f550f6e))) (q (q (ReplayFast.packedGroup 6 0x129e201810506f20cbc4d4840306ea0de439287b505d22b742f285dd06761ca447b8917123e129c34c812908e6192c57285ab05760ad470c44a7922e247c34c84a68c0f0ea45294487820a121c30385a3153e32f478a46078806058c347860717160dda347c18d1d56114418888fe8c0f14ec39189690f6a2054174880a890f100c0758ad906f20cbc39584870c0e244c1d483688c0f1e047a84487841e07f45d041a78f1a121c0d38955175e29744a141a7890e25643c680eb0c0e1a3c2bf89571aca069c2068a5d127d1a3e15483310f1a03ac12781050a8e15d44a9835f03a62a8c4ad847303be07cc15880070fe220f44528ad906f6104c49f8233079602d4347800f0da201944fbca2905b51fc63fb87f10fd22054076806d00d2058c740877119ad181e4fb857f095225642018331090e04143038a550022299c3c68a5d1be9299e4c18a6913620634578460792ba178430349f78aea151c4ac84870f1a03ac082895d14aa00444fb8baf128229761e58ba293ef388c68582a9049e04144fb809f0a3e14f42398d09079626ea008c78d002207cc6848a4f87962e824fbc1b510a2001c34c883303e9214620189f700da01a42f2818502c639b42288771062a214466b49f781da204440a88130fd221e4115822d093e1fd45738ba892bb388c68586ef14aa06d478a85a31976058c29f80ed003627dc408448792b20cc4243895512020f8c1ae448792b2242c52e8486834f178452787b9034e19bc55c41a78bc2293c3dc81a70cde2572243c48712b6298e0f78a54890f0cc41ae83dd090e24fa52ec4031481291e1f189c68d471a8c4ce4a458806388c2268e65043a0c1460948fd91fa2ebc24388fa823b1a6408e40c7875237b40638a0086330c6476b4a4187c63814226844f06120c445da85ab0c12377c3db40eb81d6263a512c697093238f24cdc99b114926de6de87b6934f18f44d0c351140d265626b87891209260e2f084031cda1c9439187710ee60ddc4d8854d0f721844174866f0a0f1c1443f88bb0a0e203a016c02d001d095653184a104a92606065892292d71da42018bd1176639b2128c40304a103ae06280ea92d3146c28f80ec928f0cc43968e23045e377a4a2c0c7136d069e5278d65034e1ee2482c353026a30cc26b48eb8f02347c2e085d500ca085459784d690df08a434a867713ce125c6ee40eb81d6257a415c22918e91fe6114832a8f3f022c38ec06f109e0c5237dc31108a1182e3b887ab1dd1181e20187b715ba1ee43b387230ee21dcc1bb8a9f05d2168c306860f0a72136c4758886898307ac52344a78e4a1ca419d833d18ae1ed432786b108e103ae06180ea8517098c6a4804084ab035c30341299d562ac4403837919de1cac37d40eb92b2100c02e80eb0252239c47488dd0bc21fe45348e6d0ee21dcc52789450f720ba412a412981d6256402e828b094e04a4520428b880625cc48c85e1136238ec53a879f149e1ee43b887730515129e4ac840301d60174253882b12d2130448d891f16aa178453a879f134d13062018c0f149e2e4411289810bc226c43058946894f100c02e81050952129c260871d130520ae201882b1236245c59585e10f0229cc482482b880625e212ac5ab10fd03ae075825511ce237415588f284ab03ac4ac840314ba2464128897c81d723c44ac882b0a8e017420180eb020a1c7412a8f0b0ec2128430380d71836298c2ec873d15ba1ee460a83768c0f1d841ba8379043a1c9456e87b50bb21bf4629443f9836298c5718741087d09564ac882b04aa24645c8897684ab25644158ef9080604142a3896b0ec225a44378995123e1cdc39c876708e62d5430387b504aa0874598496992d2245a4cac40310de247c5398b549057100c4ca46e590561b924acc05d127125461748a66928f17842018e6d0e461dc43b9854d1e6a1ee2496c6a10c6a29ba48ecb8d0a76147c76449058f6e3a9456e87b90c1a1dc43b983770a0a2542475c18518751c6e66a850a8b4b02dc0638a31001d03ae06280ea85170894533818d1e6909461f2825081d703ac47580c3123a04144ac805d1266100c1458d6b128e0b34482411d944a1692075c8f1023a03ac38d80c312291c6e02e892b081a24fc209841512aa041438d857512ae178441c85a30b5a05ec4b048398c1e2684306471b92aa1c6c4b08db9102f0b34796471b92aa254c6b8895b090f1e04243411d80ba03ac201811d096b030c488411d80ba100c4978405080e041425a84a90aea24c42f0851b023a205a25ac38b080624bc155893b0f0224b46b88487126903ae061805d020a03ac495891512aa303c25a84a90aea255c6b2849d10ee22d441c44b5949e089410e8c0f12ba22944aa857f12a61a7c6b8895b096a25843b485ad18d22efc3da81630d621bf46698c210c26125c779818e896b25544a98d7112b6052c55188fc8297078452a40eb80ba03ac332814b095215d425a892f123225cc2f08e6d0ee21dcc52789b119ce0894305c18d14cd12d62ba84a78952199402e8a69123624c42538df50e3617ec5c889808297052c48c8d6b16f22a0212ac4b7096a09543058450829701740a58a451df21a7c48b89790e61181e1bb837515ba035c2ec8dbb0c0d29165228a5d92460aac4d14a4580ba052c522891712f225a65c88968948b0174075814b0afe) (ReplayFast.packedGroup 6 0x4ba1acc35d1dce0d8a155c6eb053a0b520dcc5c11dc504a623c853e814f18dc32d40918baa1bcc3d240698f021e341e58d1f11d6181a00fc011003e01a44678975014e25f40c5896b08a62ebc219830512860d2c30183630da20ad40e9890105aa2ce44f28297178e01dc3c58ad080d3007c00880690122234c4c8835d0ed22f3c3958335066e16a42d883630a7a180c00d864918fa2ef4440882d1c6e1ac40fa87b513ba33aa048c0910c8e16ac5da409185562362034c01f06ae004404883e51e5a01144c8818b16b6043c0348359002a04a4201837706022b9c25341298316043c1f28069002a0d640e98cff16b60f8c1ab893b096a101c202866d0b561a1c4ea8129133206e403c803915a61cc439b8b870d4e2bb20dcc405080e33ac6ef8813106207d400281b901de146c3964687802a07a401b803d03ae20a2336c0150a7614fc309866b096202140eb89e8896b0f9449d81d319fe062c08783e306ae0c041828259096a16ac09489990cda2e1c3788b388cdb2b4c78b89e4896b062c158c53b04561c8c0bd406999fe062c0878b5b14aa2e341af85ab0e4a0ac4034879f006e00c463e8ceb096917ee3f487fd008505ee0d387b4803f007c4c740c7821e376c228401f818e007c2d185fb175e05ec4a145fb8b5617ec323c18b021e274c1ae836316b6114c201825900d20ac22fdc011175e237c465401f80222ebc0638e050bf6233c4a1818b13a61e04229861307ea100c20283050116140c497834b07a204dc00f89011e660d8a2fdc0c71769129e0da82df1725031e37280c685631cac19a83370a7a005c3f48bbd1022219c24084b1095a18446b28cec8253062c5ad810f00d236841af81df0562101c335853d0252191c71f87af0e590ac61af81df1b42062c5ad810f15ce04a43918e7f0cd504a6782853d0086191c3fe872d0ee2224a034c72b066a0cdc782853d08fa1fa43fe8811008601a43368e3e81cb004446b40c7894e0f5c1f18011045617ec2018e231a160474094818b119e32ec06380e50562232a094c22b0251039619888d51b4203922fdc3d7129a004411585fb119224bc0c5810f16b62e3429d82b1002a19ac0ef89348bf71e0425383e306962b442fd88e712022aec03b832100c21a1c54f401f86961e045688abb00ee1e341e58c1d1b3e0f3c26b800f0de6007c4f246878baa170426b8bc70dd60b5a2fdc22b07c6004465d82b10bf61a1c0c5810f16b62e3429d8613002a2db429f866b19aa03bc25881df102221a424046878f0200444618a9f0f1a0f2c3c085d50b82241426b800f0dd60a745fe45fb918a241c0c5810f16b62e3429d801503be19aa158c7810f8a0d5c15844b58f6a1ac444044a780220d5c25a84a70b4617ec2018e23044a08844bc8b9111aa062c0878031198117ee1eb817b1251129e1eb83570456129c465838b126e062c65d811d171a3b2456d44a784560f8c25384031c46047411287f50d0e17ec5c8897719763b2452a4687923a2402253c3e3094e17ec3438c79125d12d61b584b50dcb0f5c46f894c89b71dcc2ee87b6896b0f5c00886e509b608ac1ab88cb096a24da372c7730bba23d43db44db80220f8c253822b0bf61a1c0f4869b0dca136c32786510e4e137c29c87f089b711e426d87f1919e062c30946e58d3607a40088357049e0ecc1f1878d0f3e1fc479485d50b821b9435784d68fe30d2c37287710d621ed41fa84471b7d1e7e34d8e128d0f235425a89768c0f17542e08905001d12d65c68b5b0a76079c0eb866a894f23144808b8d03ce075c5ad853b045619aa243c03b139100464d28011131d017631b89c28023031402e8011090e24bc4aa897d12d60f947864487802201744af8487094e12d434344a7894e181a243c92b090e24ea347c065040e27da343c0c3124a36e41668da88c171da41f3841a8c0f030c63044b5859a0aac47144a788060aac520890c890f0aac25a401192f600444af443f8d1a2dea075c1b504650046008860701d500460088922825311440948612818f100c2f080c71bcd0ac63f0898a8457179434341a788a2184c171879e82530b7c3cf40e58fe203b41158be480232564201878d1c46004452080c71bea297448140c7880617844c184a7136235943dc818d09322542008c54712b2100c063810501ca257400881290b463ca454f87390ece266a094c4031c46342c65d816301da1fc440a822b101604760c684510116184a008c01114a903962a389591a16035c2018e230662031c075824f020a047425480510252291c4838baf11f61e0421f89090d1a189c1168da10fe2147c0728895128e1cb40c6860b1c6504a63538a45150e1e044c58a9f0f3a168c2e085d509ae2d4457d411d8806388c6858129148e241c4f688ff0d320ac408e81f310a104a62018a4111f9031e07581a7018e181c48c40c792be121c4ac81a701d604a42bf84a9094e031c48d4129890e03ac0638575034e245c2a389590806121c075824f020a2a8c48f8473023a04a448980c10d1d04a634c847308061dd41958d171cda1ed40da82e915ca04a46698cd709762b9c407468f8f1a293a243c959034e121c2bf84a9094e030c48d44a7880617845348d650f722b743378376890f25640d3857501d6121c2a38403049e041425380c311ee245c48f8473023a07740f882b10fe1)) (q (ReplayFast.packedGroup 6 0xf943b480050c0a235c0d188eb0d1631ac34a898d0d3e26742be86350ec623ec28d8bd10b4632c44e748fb933a2a8405a8241137523ae46b8eff11a70b34485473193461cc43b488f11246048c46d89dd17a236cc57585b10b52234c5e987b491a70ff4705894d0dae230e17e890a8f3f1e7c3db47318e62230c4d186430ed223c449188db0f2a234c36b86b112161ed446fc2fd1ce9236e1f383db11b6242a469c7690f2a27745e884e90b52382c548887c8e63230c4d186650ed223c44cb87311246242c74a88d307b6236e17e894c91ab16c446a48d38ed21e545e889dd1cba1b642d48db491931d9459448c38246248a077c18101dd223e2278db310c2216a435c15b1809216e0c08d7a906326e40a8481f807a098a409cb871da6135a408c01b18f91f164ee835d1aa60d8a3d5c5bb0b96265210bc345042d1e7e6d9844f02b6249a398cf01132e189c44f42318c4e126428d836b0e5a1cc46668e95066a08c226fc72109be258a398c51b06d6258c3968bd90bce336238bc1e5057919c675f899c89bf1eac33842b18a363b7a0d3c029001d045e3b18b7081df061c4034005800a263a072c32b1a0a1ed200fc2031585001622287a90a6a007c49187a9088a14d400f80ef022e001407281a70316113c158818b13a60acc22842b1831611440878ae7056216ac40887b70bca207a0d3c0ef000a03940c58dd51b8d039622287a901c905ee00d853e829f053c2e089b519720a6c16c400587fa25343d480ef022e05ec20183f5034e00141618781031603bc3d48445021e0054539818b09610b0e49d839b11e500163d480ef022e0fd42018445034e14d400f818b1a62101c202840307fa2d3c5ad8cc3021e33ac403825910d6204c42a8453000a07941f841a7868a111400888d911921e041e78a730e6105ee1fe894d03a62c5208bc535022e1c5a013c0270921045e2d687690586062c08b88eb02f616b43b4818b0f6e31343da8dc7023a184c358830b09be331208bc1a7058636e41f3840307fa045c3cf88e107360e2a3cfc79f0736182e17e88f8822f101c20284030b5a045c6618b5b19763b42161c78d0f52111400887c5118a284c44741a781de074c2d68bd1162a2cda077c7a9088a14d4077414982920b6a077c011003e0b0c49180ef034e0fd420183fd10621f14305893b129e0d0c1cd885b142e035c1c88b9f00522a6242dc39b06861d94476839090630ff446188d30b5a045c0c5861310b620c2469c3fd121a0bf44a748c3918a223e17e88ca834f069c3e288eb13451f1630588d8834f093c46b818b11be062c12781a7089e16ac46d87b708a2179440f8083021d03be008801f0586248c3e288c3111e03bc30588f281df182c186840307ea24ec1a184e101de00dc76d825d04ca035c10e8695072e1d8c4cf40ef880624ec1a183fd129e10142038ceb101e21ac40980ef19ae234c34d828e91a7062c5ad88d3021d138601e869f04c903be186818b07ea32ec309860f0bc203bc26c84df09c22e1c15f8287079d223e1fe888f0f3e2382447c88f134523de369879291ab1b643c9488f8b5a1da40c58c690d7a32ec30984df198603be2028407080633ac4078813111e03bc766850a91870ff446188d88f8b004400f82c3124623543e288eb11e60c346e348eb87ce274a3e2c18b0f8a23cc46fc7690b5a05ea3e2c9d31b8e0c4c18588df0f8a238e1ed894c8f8b236c3db85e5101621640d383f10b561f1246fc3b51b8e0c2c18989d311b61edc2f2880b10b20fc42d687b70f6a371c1858313031631a43588cc509be184a46dc769034e16ac40848d591b2284c461cdb911960f9c17e88c482f708ac0bd466d8baa19b23f8c7b709cf1c8c3b8877309ce2e5a161c2c3131d1f8616f871c8f3f236c17ec1731a8d0b0e3f880e50f3e1f8417e85ab0b46101420383fd07ea062c461844706220c3408780130586237a468c34311a90b0e3c08345079e1e9414386d10585230e2d183fd07ea062c4688cc3021e01ec46188df8716351c470839b147123460c585ab0b46101420383fd07ea043c00988d091ab0e6c54748d380620012009c0131bd523464a688c38f020d141e787a5050e390a42dc085021d1f863f883fd05fa168c3f087a30f02372a051c0a30e590bf607282fd0fe121461a1839b1bd90bf62038403031632ec30786130bc2042408780ef010a0bf2418ccbb080e100c675881301de2d6a3f8c0e5003e1f840c5844f0fe2168c3d186070f4e1dfc75683d912991fc60c58451089e1e3430786130bb217840d383d906122614418894d19a62d543c087af0d5e27cc3d041a78316184c115811d1a7e113c42887b5034e2d3c65387f090a31c8c4a58810906304740c58613045634fc66a87f0903f20446a1871c90231dd43b8877307e21ffe42d88868fe3142c4458889112620143b88b468f8b1ed40c585e51016207c3fa88130bc234fc6628ec30d6e0d040978cb5067203bc08447af8b823c7a3cfc01f12451cc629d85190a3623443b28a7f039e351a379c80f198a223c7b046e585ce19ca336c6ed0f49007e00f895e896314fc309810f010a3354258850b00861ffc447464790ae0fba303c7810f45150623e8c7c896b38dc2a044a79c7e0432219ce3708650016414800501de178451684dd090110ce5e7835d0b5235621e5c51d0a3e) (q (ReplayFast.packedGroup 6 0x21440518938837b1d1c002895b0b9a1e3402c8535020a361c0bf8109086218144788d51129a237c27384110f6e114418582e481470cac174886c80b310c44ad878d068a01643a380050c0a11142e68dcf132e0bf448580a311e208c4099813504162c541cd893909ce100c7368d19037a1d1c57789390f52110403b8c4900f21bdc17284d90e0108c62e68dcf0f020d1452483d510d60be437b84ff106106f616e82e5030e1bea051c747000a181434d830d03ca099401b80a308a2139c0c087f10f6a0a3417240a3861a1d1c34d81e504ca00dc12f828f1b5a101c20284490462028c3158d57037a1b74396851d1431028e67584030e8e137c3f781090c4e147c051486d9a9e0b92380c7b50e060ba4380837501c61562435c789135106460c88d2d0c9e38a432548238f1230ca218c37f00b21d1c002860512b61e343c0892307c6265c48584e70b9a085c65c813708620fd42018901069624e23cfc173026604d40078a95163d10c62c387b71cd614f429d88951a9611f42d986291c1a22621bfcb53124501663a3805904a108163da87b705d20b9208ac475096d01663a380050c860dfc491805911e21e3430285cd040a0f644a6811509a6261449c851b145a100c4328969128e038c68c8d4b0212042c38086ff030e12b466842058c8634d448587a50e76351c1028dec86ff0f8c1eb8d35129a085e2e68dce80b31d1c002878d0c86181429a81050b9a085c254837f0f020d1417e81151b9e242c4c286d1143a0c3428d8587026e3b541ea83f5050e11440bf81b900b228b45b68895057e006c2d9848110da226a1bfccfb0f1a190c4a681b707fa0f640bf8d351216114447e83051a9a351a10bc747000a173467d824f0f5214d4222810512da263401e879f0f020d1417e8115042e373c48584a307622874574830d026e3b5413283d508620dfc1c181d30546324431c8c2a8f3f1e3429a8105036e13e60bf8b4e804f13e40134011904601b44ad87470c86004430285cd10d634d44858dcf1a3e25343b3879e90d70c342e6844d11060fd4201894d12721e041a589b6822b17343c087a5022a2872411c86b12b601b4008860513ee208c3ba890b129a173449e486b8e8e256c03680110c0a27dc226830910d6139c3db49f787ea0ff42018939129a1e041a585cd136f19b467d881291f305cc47c4921909a234e0f68362909b1fbc63e81db1635208e3a3884c80db25ec46b806d1046242c061892307ae0b344a6482387c6068a036c06d11ae030c18a47319242128448d4315938e248a118c7211bbe11e436e864a80db01b449c41a38186248a0c8c5a91b3501b64cb87310022256c46b878d0c0a030c49188d311e2068c4ce819117c2288c781896d08e601b20c8c3d707c625344858c3f174501b6226844f1c8e021c0ef81f303de2ef44118847032201b418a41a38022068c47883a30c0a1d1c118805114f2035c07c89850a36359c27389b71a9508c6346866511e20e8c008896d094a08c44c287650ae603e45af8a571ce62b02469cf691ad6234c4a6484d8f6a113422782e3010e346c18a884d03211cc6201893907fa25344cb83f507fa27dc46b873112461e041fa8a0714270f8c04d4a079896242a398c731129900463a387a9088a004400288ce93ef256c4bd45599126349c2ac49e986ee0de4117822d172527762d8887c938717846eb49b78dfe1ed24d8c00f03fe242a4d3c4dd1d221842050c0a10211266e4d3899a93531b1c1ea499b9512281a4c5cd95072d07e65758bd109d216240fc44d386960834269443395be11d4219498380ce20c24bcc78b0e8525de3c58b0892d3038c4b440e58ea603924bac3e711f125ae3ba89b715b125a67158b8492c73c9c75a495d8a42153a49ec7811a3d137e202893c8463126400e84df0461121e01a848692b71d1c128479f87fa1e7a4acc6d90c95254e3b1823d072d05760ae80a11da12546468838a81fb0e6c13c8369147203f40d3494b8152003a13cc39b158d08161028cfb0dde23f46fc82791a99251e3a98d0f170904562f787ae816702cc08a415782ae346c392837882bf057c0ae8add06f121ae227844d010e21aa25ac309096910ce1f4843290df1d5c43748a98d3222a24a2c3e91ca51a463ab869081931d8c06449278d4a249a49fc2011c4923fe3b288fe896b0f9c25a4937803a266a273c76909cd20de3aa8a2480f7093c41b401380f6004a0e4c34d039120ae3b18f1280d7093c03547198e32380a348c691105524d63a88d6492571d8c60840c9869a0322493c5751739242600e8bac920f134477742b18eaa0ac2482c34b15a124063c083d091ff0e8454148fd8b823bc247dc639167923ae00e88a4911f1d7c7ab47df8ebe2a4a024c75b0091040e3b181028f8b190c78b424585ee0912398c34b0f020e741e780b7128a2c52301ccef06f109464d18251049e1cc449183e50c062f442d8835d0e560cd419b83630a7a192400d84330fc91cc6128824f0e62236c3b487b5000a18143e2844d05c6325a3e2cbd10b5216c43b48bbf0f6a113422785e705c612d4043871c8e6309441fe8403129a24e41cd88df12160f9c5308217132d15f63b1838e84a3268c39883e511e2094444782510e6223c41f28769000a18143cf42518e6223c41f283fd129a1f143d484450fbe1cc447882511272) (ReplayFast.packedGroup 6 0xfe41fd83f701fa0fc61a1893881fb0fd44c2800512722d0c07e875f083a23c448582a31a6233d401b803d100a203c44488a71a8e042467f81b30cd60f0e2f688951a0d0a8e34f86950d3634cc1e1401380262532128c2a30b9d004e1fa8059002600141738b4308922fdc3af81c91a89004e009875d1309004e4a6800505ce2a5c49c82e707ea00145a18345149204cc09680591daa0f3c2248447000e0ffc20080a504a21f4c2fe84331a760d141e78ed5149204cc09680a50026094636682fb0e26135c0488bcb03662edc03b851900f209444034013868a0f3c1438ed517ee1f4c2ec860f0b461e943688c4909ae19b40488d9503ba004c71f810e80272014009885307e107760e78d448027201c2ec84dd14fe156c34489ab132e3784314864d03ba043c0848013172607c415f416f8b3205ba128c7e9021e005c29e405980b20b9c1288922886710cc3e54251800a2a5c1fa851d131e062c22982e116b6001454b875f0686263c0c580d707220e6c4788d311c2a094406e451d8daa1472151c34514920f3c76a80b30d9a0bec53f81cf05461b7604884d68dab34ec49c85eb83162df228ec00516860fd428e85eb0e6a17dc1fb862b929a1e8c3d08c49136917de0028b431266062c749860f0bb210cc3e745eb800a2d0c1fa87cb000a2d0c21945a18d9a0bec389451d8a3a00145a189390b4216e43d145a187ee1cd40028b4307ea3d644a6451d800a2d0c1fa87cd0bb2219449c416f8bb217f4307816f120a11062d181b688671e8c3d086c11369053e0e6800d1d3501664c282e700b2053c49142798a3a14ea0a7c3f5000a2d0c0a7818b0839053e1fa83f7127209e40028b43076a001c29a8105029e17042fb852d1b0e04fc2d0414f91e2114c186890b197203343d280bb1216003c4d8814e883b2abc4c742798686340413c42e7800e268a04ac5f70f5d01661fa8007012a016417389a3124626144a6834501fa263c0c58345083a204c4788c1d1ac5107647880911ac50c561e787cb1dea1e8c3668f2a85cf0fd400380951346248c49c894d07fe1004524898f0316114c002810f19fe020c4058805100e228444485ed09ba183c3088de10b46142c35781371b9e00f44f982e7025316ac09442e783160014229810f19fe020c405880514321c7445088890daa17b4308850b0966395a04ac0591e6e025202cc77b0f0e253a003c05907ca0c541b5800506ba2f3c3928333066a0cdc2d8836309be2b7c3ca801b0c921fa40038bbd10be20cc433841d09020b9c1708433088207d2286c34b12a60ecc3ef44df82b22bca18ac31507ca016602c8922862b24e402c831489a7319c4ce44b589be253202cc00500b226920dec0051349016602c83f50a1a134c1fc83fb029305240bf876f07b604143af85350f2e168c03585eb11e105261ed84530ede0f6c3af81050f2e1e542d185b10da220d41828535096a242c2f588f1062601ac0de8997042605222f5c39b167e351a286c4d309bf0fdc49c44d380b22532172c74b1bd10166002805907ce0b943c382fd121d072668081c888631f8c3e542e587ea01646cf83e709a6242a02bc61b013a15c402b405985ca01641fa800502fe062c48584311b3e134e6128d4485cb001410b82e488831a7c40f42e580b2062c1fa8441106a38dc14982e5000a26941a283d11b3e04142a380af09be24e2220c005134a110402c844b0316061c0bf834507ea0f440828d9f09a624c405784df8ebe07246a244d387ea263c16ec75d068a0f440998ed5079e0a1c15485350be61f4c17d86cd1796002c0e181cf09ae01dc26c85cb00c6144c30d857109a620d471b8893110e222c40180190da20b74280850d12da23c4236803d0975134e34589eb1e05110602c818703020ffc41a8e3714320a4e2d8829288631e1c3c4878b1326243c26b81730b96019c0a880a91a890af63c38ed51b3e1f2c1e785331796016e0e7874280330b0415e801900b510463668d9485cb00142008865115e17aa149c6df0f310166149805908a5085e3c389a480b3085c002831100b20ed45798b1285bb2f5c269893880b3100441a8e3700b22f7c3cc84e5096901661888058842f085c149c2e108a506f641a8e5d037a286210bcaf3076a001410b8d511626085c2298313021234c45c982518366351a118c29319d1085e22982dd021d06f62d8847917bd028e408836280b316c450c40058e8e09440de8e8b00b21d1c0de80a312a21134002844f0302181404387470f1a25343ba87b505c608c20dec059037a085c172844d089e021c0c080591246242c1ac82f986121fd2172c217037a101402c892312160d64675885b1d0d085e0de878d00b21d1c002860512460d8c1ae8bb515be006c63e84e3113216cc2c38cb9042d0b76041871c837b028c3c680590e8e0014302810505fa242c2e68dcf037a11342278309010e0604118c74709ce0b943db41bd868a1e041fa840314920f3c62489391b2a0e6c75c40a380b21d1c002853501461e34082894d07fa113c0bf85cd1b0d028e02c80a3037a248c4858c9b11e106f60518059124623c45da8c190b4624f44cb40a380b21d1c00282fd068a1e0448588f1061a17342268dcf07ea1b446248ed5079e27cc143871680b31d1c002843100b2256c4a683d912161dd41fe87b70f6a1e3430281bd1a32)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1464395874306ee073c16f83cf07aa203c5598145027e229c04e85030c22038c2f6406392ea24ea02bc0a3156e062c003845116b6043c5cd853d002e24341848b928087010c17e8345014614d4222810500ae1d143ae875f05da0ec41e080bb06d20334606800f0bb2070c23b83d50f7e051c047405780c60d1429a8445020a033405d800f00ae02c421a83b106d2070c0e382dd07a902c61e78ed5039e3a6a02bc0cd068a02ec0078445020a17cc13889b900ae10d455983b1030e0da451881c70e8614641df80a280af17cc13889b91e420f3c1e882a10266051419384d700ee144c02b404380860bf403180a30ebe0f0412780a30eba0bb40718745068a001c29a8105019a02ec606800f0bb206cc04787bf116e0f3c0968133053e02c40528077021628b403c8017095a17ea047c75d011e10dc55989b901dd023e3ad83cf0f9e0a8414f871280870bf402180638b9616ec26b80cd0176051c772800e808714d4105826b068a033405d800f03f6010c26a814f0de9010e05180bb068a033400781fb041614d413582ed145a07745598437137204143e187c1011e1454031824f09ae1be409b8c8707aa1cf44838d9501fe236c3a581bb1332267c23e804280c714d40318151019a02ec0598a2d001e1d0c2368639065a1402047c58103a2186c047815104ce3c620eec3451b3e0f3c76a853303ba1d0a135c3450be609ac13889b9030e2acc5534271886e0f3c17d87d284d717cc7908345057a10dc3e08ab31372074426b8267819a02ec248800f03f628e4150863f0dea1b3c139865f065907461a2851300c6054406680bb0792003c0fd8a3904ce18e413881d104d602721e5c5190e850af62f98f21079e0f443e982fb082204cc3668bcb137201dc26b87130016144c0318f2f0c3615546e18267865a1254280420b868a082c2e585bb09ae099c0a3882284cf028c10582670b462db417642678b760d142e584d70be61f24366814707a9082e051820b05fa0d140518535020a0af421b843513722acc13385810a2a187c2ec82ed10ca0f0630583e712750bb64c383e71205099e559843713720d1430e8c930be21f1c289808f09ae054417680cd01760f246cc800e84170bf455684370be61f2479083450a6a26e455982670c3e361428984d70d92033405d8743092214641058661077f14f44f683e712de11cc4cc42ed8d8621ac16ec0b30e850b0e700864c85131e1c09a87ab1b3e265421b8982845f1b4473140a3814606f2077c61f0c3a14542c0404381c6001c5c28375178a180c3e88339045e1ff44a780ef1566010c08641f58ad212fc25241878ae231020c0c331066624a20a4c28905d9028e051800713a6263a058c75912d1028e0028a9713460524003892306ba11343928335066e113c0c0818706c62b7c3ca80b10036028c3248bbd105a07d4185885a84a320d439086270c5a1e5c4ee8794808701e402141498292268a0ddc2c3151e23ca0a4c1bb0292001c2278187030205fc226810505ce2a4418588c3106a14d403585a318021e5c3cc84e50ed628620a4c2510292263a128c00713a5052629a8105130a0b9c12883bf029109460038535020a1e1c128414985ce0b744a68d2f1a56052216ec75f0be61f4c173860506d6241455e88c305f60c344dc807700f20b721dfc435087626e403585a314be2532173c8d111e109461288b0100d50abe387899c84a3172c4de41bb84a206ec49d83390e9a001c1bc83771ae6113c22680db05be061c077880f10361de41e0812f0796163429d41bb84a224e419c876f000e1d346b9837906ee0f041df844d106a1e5406d82df03761ad4157884284a309444a642678eba26e42f987c91e421b0426b84f309f6187a128c9a3000e113422781870302230c058c835052638dc1848a18802704246618ed0800f06f400282e71686004c1ab800707ea09442a3851b0162062c22483f906ba0ccc5da8adf112a028c44c85b30b12359c06b894d088a099a1fcc0b10892004c1dcc35d076f0cc449c40b18026094400282e706ae0fd422280b107ae042406b80e3127225342a38b4304cf041455e87df0766223c11d834b0ebe241476a826708221f4c3e587d50bf9094600282e716860fd41288aaf1309094612882a38316263a128c985000a0b9c5a18013088a02c41f183d704a225343ae8095020a0fd41ab829d8212035c1514267879e0a741e881330a1a1f7c447897104ce09ac03b8abf13c90a8e49c890b0a1a25c41a58cb90f3e0f42128c2a3002602c41eb83e305ce0ffc2008a55021e1a1c00a894d012a242c2588cb90b46373a058c2510162004a151c3f5000a0b9c5a1841c816300141ae80b108a509464e3801282df17cc3e985690ac615c425286790cfa382207ec3b3072102c619982e109be393408740598a260c8446040139246004c1a183450969004e02c82e7002614743a58005152e146c224844707ea09441dc83d9076e0fdc396862501621d7c36a85f6816309441fc8005152e151c5a1800707ea14d408284330e861b544858851012223c41518cf502de00dc3e980b10b8223f43d289970da203f2058c4d70a661c2c386800d01621c42128c005152e151c5a183f50a6a18ac36a894d0ebe241476a82508a3b001454b898e81fb34c45ad8d5701b9004e491805905ce1124223801307b2) (ReplayFast.packedGroup 6 0x19ae3b1899c8c831a844ce424d8cca0932123c665048d18ee344899c8c6b1a0c4ce462b8d022672309c6851339182e33f899c8bfb19944d545fb8cca19022fbc63b1339092633282488bd7199435444a58cca12922e7c6650d5516ce1a288be8b1b119c232831f075d162e2d482788b131c94634408384be020c130457d807a31b2253c189094d156e63b801b0c95155e0c486128aab1f5c3d1455190ca038c5ae41bb87d206ea28ec0a9065906ae1d581ab08ca0c9452645138ebe1dec21587d70f9914363c08c8f15760662280c41f06960f3a08dc1990236292a275c05107560a1225fc007110112d62ba8be8896704fc0f9449588d611941918a4c88fb033c23bc0bd0cf511461d581aa8877107c7444359980607cc14b814105ad06ee1ac81ba812f385404b443788da0172219c36303160424087844f08a6058404180151c2110c63b685a70f2510863ba8a1a883b1c1445d85dd0bca141c43f85af0c2606244074401868a296a1fec345026e28da0adc0df0212137c0ad89ae87f310943c387d915590f6e65d89be87b336b4132825f006e088458843cb817e28e44fc43c788d611942148a3c867f32ec14489be854f035c599429196fe01dc03082a7067d087e206875306721da41958221078e1ed435d821f0521028e0f981508023028c00843c98a1218321e1cc431aed0aee15c82bb09c1022e0c480370c26022c13243c1993a08a476843218d3e1d2c1148499106e053c2ed86770bc61ca4317862d15960dec17580e70641011640b8044877f0f7c1ae43b38b161cb21d8c63516910eb671b8293106a2202196c59b16e90c9e00e83330eea1cb2079c52f01e61592190cef31432201c28287e9006a12e20d5c46b08c606ac52640559ce60152076c37b06ee058407640eb84a603aa18cca3f0f290c263ba8da2807300e40c4810c85db155c25142e781c6146c2a8886506f62e14114822502ca334401b810a85bb0ce46b98eca85831a5c40f42bd84522f14348837b05d638b2151c2a90d1d0a763c4897685131dac47b41f987fa0f6c0fc427382e623120fcc7690e8e2efc3da81f9089909c62f0855284d70d2c2be42679c6e1e642d7888084ab0ccc105c1ef07ba0d6a103ca4d189107ce601829708410776006863d09423a6a0e8cd291e85072626884d50ded06f62a7854d01d233420ddce371c3d061e1fb86e282df1a6c0f286db164105b64fe8b0a82bb07040e2838e829f1d2c24c86930ce905161a18399071d03be0f4826481bb056479f40d98a4e15b412a40cd89d60b02063c4e30c9502c676c8706814f038c4c3409d82da01da04ac52909ad023e37480a680e701cc1908c8880c713ec37c40438ef60d2c21a89b6805f22043b68e1e802707bc732400783e63912002c1bd01460014031804312990016002802f152e001c1b58043131e253400982e680c70f5c4914007800a00bc54b82a3000a00bc0518a970086001c49c898f0e9a11444a683d9067235cc1bc837705be018c38e8d311945015e4a683d91215010e0518043069610d476a809d0316023c0178d3b012a015c60e89b30f4d02760518043069610d476a808f000a00bc5a1875f06d61114082829d05520252047c005005e2d0c02184350ebe10cc3ea82a3000e00bc0028b4300860d2c21a8ed505ce1144186890b1d5a024460e8f2b1b9d010e021818b131e001454b802e80af32e404a4043811e001c2288043055224e449188eb021e294402b80df15ce1f8204ac92307c6242a047c2fd0087001c49c8451000a00bc0518a97000e043c0848ae701be038c4858985131e0ae4184809519fe201c4058805114222242f6860f0c2213746f085a30a161abc6e784b31cae27ca017c9a3005e1e1c02140138316001c228830b1a6234745a781090026146c3a58a2d01c2037444a8805101e219c3bc88ac8027062c0848b4f000e11441858d311a3a00140ae801301b2058c68c85ab0c22142c446888b0fde348c6f0401399fe2d3c009880b100a147c45088890785018e0c5800715ce043a017c02f1346010e47180a2805f028c2228105005e0d5c1f2804313aa0ecc031899100ae316447687de80c700bc1ab8445020a010c1d980a313aa0f947968063069610d455d8c1d15a61f7c76a83d11372135c06b80af0b9617cc0c38b3312dd018e01783570146010c4ea844518b2015e198801d00ae01660f38a5480af001c68e8d808087028c01783e5088a3cb41ab8007020a010c4c8818b06022d6c18280d700ae1d7c1a584351576254c6238b1f19c610c202bc3570146001c222810518b20eb45288a55043a074c0634043814600bc2228f2d00860d2c21a8abb183a2b4c76a8c471372135c03080588087028c01783e5088a3cb41ab80070a6a041462c83ad00862acc1ab81051cd229444c3821d0be63c845b0828901a9010e0178357088a04141d680a318b23cb41f28007188e081c032831911d639a452880d7130e08743ae816f16c21d04553402f9246010c17e80a3156e00bc3ae875f05da17ac031402f805e028c55b818b068a111408280cd0176003c0d9808f086a2acc1d8806300f20da402b81c70795023e05d80cd001e0d142228105079e070c1b481c9076100be0518ab703160d140038005019a02ec00781b314720e6c031874d08a22d6c0878cff060a020c06f802f00ae)) (q (ReplayFast.packedGroup 6 0x82416a82f704fa09ec35380528c0319ac75d45fb9676098c01b87f48b7b19fc1208d6e8b430fcc3a140a3917a2dfc1638133014505b605f816c81e712840794169873e1e04742841f163a119418e81688b37066409545978c7a165a23dc32b15b208cc06d847a8b2f19ac1a687428b2b1e044fa45839ca22e322b3ca4d07a11436122863a89ff0eac22c8a3d09ef03d41c6449388c20f440998a3c88e30e8c08b443d81f209bc21e838c871f2fd41c742f1888a28a474e429f8da22f5c50789a282d71194178816b161d09ae1ef81391299081e1ab8643186e29520e7c49709422f344c2417584c20acc13140c780c6253406380cf02ea15520e6c61f131d05d64d180bd001e04e40ba41af8da22baa09cc3e901b305cc48540c7929a257c03180cf040e27143038a770f022ba44d28139035e031c2b3863d1415031e0d786430c4a27143a3860709fe1e0453b86d11246073400785fb013e252c1ea8b1d07a224e41fa80c7130a0364528896d1e06192c76087471972161c2de85d90f6e29540da877108e1073632181c7039a073c31e83cf18ee293422c8457186e09f413d804f0bd506be4cb8d330ac218e409d800e8273018c4d2894d12be033c10389c50e8e13fc53b878115d209ac69a8d330ac204ec294800f0e86034449181af06d6140409c87650f560a7c4c280770bc20d7403c87250e561edc76e854f02c20f320d7c9a50e8e13fc30284931daa06bc2118600892724e419887810b2e29540f68ed507ea293403c80c513d2235a135c9c50e8e181c27f878114ee190c13588d70a1a248c2b38597130a17842ca89391386038c2c18413082a154c25384f7092612a466845958f0214044fd81c31aa9160e2f086051386038c20984150aa6153c2538cd10a3212a42c185448acf29dc3688c7703a60da422b83a50b2a2744478450d91ae1d1c3c08a770a1a0aa42ca83f5149a107c03c8939066239a46d0898513d2165a286c7810da2242c0f78c770b2e295449c841f163a140433580af131509ae4e284ff0f0229dc36880cb1246159c4c2859b1272107c28083a10a1a16546ca81ef18ee09aa2cdc6d1018e0fd4531859594ee1e041e8890b1d5a309445145678a4e159c3a140c78e8e178445280e914a229d43dc821d0e421c8c3b9877105d2153424b866f0c6a141c43f868b018e18322b3c6430ade19ec5d585fd0c4e3a62103ca77134a1b4426a86c50d861b1c28089391892081c1fa80790ace158475684ff0b2a235c4c0875303de31dc2cb89850bc2294453a87b90e421c8c174864d0d3206f22cac4ff0a0224e42ca892303de270c4c28c770b2f149c33d87428b2b140449c89c3130a149c3a1867b13a231dc47881d316d1159e4d28a7710d602a44d186d1001e05cc48583150aab034449144ff931e095c2e2860689f713ec2cb84d6862b0fa457541758da22bac4d2406392be253421283151272018c0ba87d7134610945fb80cf001e05cc48580d112460fe619882ef87d20d720bac06312be05d452d835106a63d220bac95f084a1e1c0ba87cf0f9a0b262d0867e82eb257c212831500c60b240ba80d1027e0314232859b08cd0b262128c350f0e22dc1e887cb05920d445e582cf01450b2627d859509ad018e4af8425062a1e1c27f8923068a3124031855509f63caa031c425068a3124200897b1272159c3ec83f9130a0b2403186f909e6188c17781a908cd188e3ec89df08ca187c1d385d910ca235a164c2c9052e1f1a2b3c97b131e268c2d6822e89ff25ec4af8425062a1e1c3688bf70fa2268c4f784ff184a003c03280a302662dfc2b38efb131d159e0d4856689ff268c1ab84250da2242c1f48799131e1f640d48c3508ca119c37c84ff09e60544311861f02ea049c2cd47998b5a1e623e8c4250fae30d430387c389f60b422cdca3d075d144e2d18606862b1e1c4af8b1d062a0aa43e189a30a26166c75647c392be2af418a82c90f0e2aec3e1892307323a323e3c9df0acd1f0e55e895f062a0b243c38c2515762fdc601800f0596033c4bd4315957a0d2c624875f0da2242c6ca8ebb028a0e7c49188f103c20c544d183e906310c563c3834b0ebe1f5c18a47bf83ca22a23decaa901f20e8473943f1803a1d341f889228c67126c31947ab87c631fc4af479f934a17c62f8898e8f170ccc3c4c3dd06b90f6e6d6858b07b51de647c89288ec7179468d860e8ec315b42af475b8eca2d7c07c857314851d1671785648e2f1bf42ec87bc8ccb1da40dd42f58cca0bd22d0c6650b4109ae135899c81b303644ce43b1876226720eec1dd133905b60b6899c83eb19940fa471393362672072c0e513391c464a9899c822f045c4ce41138cca044a2bdc6650af51c3e332897085ff0bfc4ce470d925a2672385c92b13390326064899c8e0f280c4ce402180422672024c04913391c06415899c8207040c4ce46fb924e267207fc0ff1339105e33284168127024c4ce46e9958a2672371ca7113391b564e7899c8d9f2c0c4ce46c999fa267235acd8913391aae64c899c8d53336c4ce46a58cca2faa32ec65d13391a865db899c8d1f19944e6468995fa2672342cb0b13391a0e591899c8487090c4ce467d8cfa267211cc23913390906120899c894312844ce46818e16267231ec63d133908f611e899c8cff1d6c4ce467b8ec2267233cc6a51339) (ReplayFast.packedGroup 6 0x1d34243806f11721ff4074878d06e6359c2a785530e46148c2908b0519a21c142658264890f17843f38cf284cb000c20984150806178424382650fce356c4488813831e20462da860e8ffb03a40018413082a17843a680e30aa6129c6688b330bc2038c3a68553092e000c1b7837b043a03a42a78723160a1bf431a8413082a129c03788b9107a1c9c3d6c233036a1a2c38286b10c9a265c3b9c6a311e103a600185e10e9a03a4071836f0a9e154c1bd87230cde2c12074c0030bc21d3407482290d2a19a4283836f8e560dbc2a745078a0e0dea334c5e10e4e0e2c2a64507953a1eb2074c0e90a36000c206840307ea17843a68d67126a0dbc1c5872d0ece25344af88f111ae0eac0d084610182138e53b87ca87171c843348b0481d3000c2068403129a1e0403fc97b007f031c4fa4003938617843a689af14ea1ee456e80e901ce1c8c3b987710dfa0ddc2a6821d05d2125c33786350a0e1a2c306807f100a01bc0de8ddf0ff620f427184bb090e00fc001823280ff17843a68a750ee61ee43b889af01d22b741bb82e90e46153433785070c1a087437e84970c6a1a2c1c58e3f0ff901f603e807f0c21200e044860c8717178453a87b90e461dc42a6849d10ee0e2a3fecef709751fc61318175062d047e2f0811f0fcf1784536431986263142017c3190da60d6c7238de5005d1f8e1cf823d0c010d261a487e68c67038c06f87f5172621dc319460399de180c1bb80db04421fa2260c2891aae1e4c390864b0982270202fc32300be0b6a117c53f08da0fcc11786608fc307ac65f47418e820d243a247df9c821e523ecc41f163a3a2475c47d58d4e2962140c76517e22fe414047cb947a0c9409985668f8f0e9451c8d468eaf006c1b1470797c224822c7c775067232b43f78d8d103a163c09745a5874e169230dc0551871185e52683ce8b7301543d045938ed21d1c1bb87b5177e089470d45918eca16e42c8852d0b2615a407c85848b93178434b43fb87f636ba277c3990f8d0b263c387cd079e0b243e741b18e8e2efa0cec19d036201da22dc229007a15f41608c9f03c60c1c1878b92878306a4233427f8eba17cc3e6404f809e09fa1cecbe1000d04b6335812c871722d438242ed8b72172426b42d98a5216dc4d6429b868619ac3a1428790f22282046c08d04f5086633d85270c2d02de14d86eb05a9015e434847e80ab02dc4af821900aa084c3ea8b430f0225ec02b801084332d0c3ea838a841b0ccc1af40098012003410c417d8ce208f45b284a2825b08f438340b7816e248c3c087cb00aa04860e9835e822b2fc476340b780aa083405b88f081ef095c3ab40b78f02253402a821312161f6409080f700aa074c08a89fd016e138446b4115822a0154101803d1786235a08ac30f060e01545a181150d1601540e98261043a27f449c872f0e76272a08ac7470d16074c19c840d04c227f404f80b706f2235c07180df19460f0408a412181ee015410688f100aa2d0c3c0820d13fa25b44a686410ff224e41cc868e81ef01541018cbd0e6e196405d802c80ab0484491839d0faa2d0c3bd877d0f021cdc3c684ef151a1bb45b386610cb6121427a87a700aa25341ee890a80ab1d9c397873b0e6e0b6c16c831f16fe0c8c22f845b08b22dbc1438b350b9e361c751863b0302128c07b805505da05f409689391b1a2532277c77f0efa135c39b86ed0cc211b43ea878106ba1cac199853d12850e764af87d502422d0c1c5c78112f60dfe1bf801082432a3439b86ed0cc213d43ea87810f1a0e2c3d3812116d60e9c22e8d8682432d0c1c58737151a1bb433084f50f4e1f64277877b0f021d9c090895e87171cec1b441218e8e001446b839d024e04841c587b70bb2209c30d47d992f61f563bf877d0e6e190c58487d513e619823eac0290faa080c50547d592461df43bf864313e62c2439b866100521e044a680bd0f16003c49f890a8fa3031446b47cb8666253215ec72906e219d20adc0e302b60af408543db8d3616b45cb828911aa0f6a3e3cdfb19ed167e01b810b021e035c0438b89072516762ce859f0e851eae061800511ad1d862d68c708a2b14540d8861c8b3316442cc85448c2f12843b040998c32026430b47578b921e9a241c4830eab15dc3d142bd8eae0af23a8c75312d51a5e3a78b98837b1d640de4159888a3bb20abc15902ad15f634b857c82bf1d4c0af46238756188a310c7551dbd09c63a8827081e715d407943098ea60c22210c75308410f1e1cf83c68c0b0f8c009448380ea120a2bfc6050afd161630285848baf18142eb45178c0a145a2ffc6050bfd1876310898e8c37186c4c746198c3a263a30bc619131d06b60d6898e836306c44c74197832e263a0cdc19b131d06760ce898e8bdf17bc4c745bb8b76263a2dcc5b9131d16de2db898e8ad715ac4c745738ae6263a2b8c571131d145628a898e8c2b18544c745f58bea263a2f9c5f3131d170e2e1898e8b97172c4c745c98b92263a287c50f131d171e2e3898e8b9b17344c745c58c2e263a2bcc579131d15de2e2898e835306a44c740758aee263a038c07500e222aa3ccc6ed0d911be633d84a10c2512e634f803d09711b1e72585af1c39039620680e48d8b3b741e644df89be39fa25fc4bf10f91b0e043884b10b60c5a311c19904762d14525409d86961e1c74b809c8c3f))) (q (q (ReplayFast.packedGroup 6 0xe4c1fa842b009603c44d2827b0eea1ed437e80ff038e069a023c70b047a0e8c1a7834d001e011c1c0425d847a0e8c4648b65069a26ea04dc3a30e921d2c1f8823d11922612008cbaf129a04344d1878104a60f8c008897b13ea097404d856084bb06b408689a3002225ec7888d3d0f0227d412983e3055215dc26884d50a52321c37b85d90b8a17bc2cc82d91e4e258c4c2865712da29dc4d083b91daa19ac1c1869684a72ebc4a6890b002211f44bd4251818a25ea0d6c01112f61f44219810d134600444bd844507c60f5c129894d12723c443c089f506963ab41888826805f1e5c34c85af0f2a1b4c017839d1c3d066e1e1890a821b0434008897b14f6242c06780bd175e003c0b9894c821b0f943ef88f1002204341f28be106ba25ec1f2833106660cd456b8939129a13a436883e5019e02f41b1800f03a608dc0b98d770dea242c24684d703da1b5c2c389be821b00444bd8997128a025e4858b8f08fa2532021c1ad033601da008c01113460f9402180918e0e0eb2021c043129a242c00282cd11ad010e0088043134501b6128872c80870ccc7a74011800a235c008890b059a344a008c0111426265a008c2f9021a004469e89a5000a235c03683e311a62f84048894d0cda010c1ad8e65065e24e41888435157a135c5fb82a11375010e1f181db03c21fbc47880971b62061449c844f08a6010c2d18e4a812f0be4336800511ae14d4139844d08a60fd40c68bf70fea0ffc49c875f00860d2c5a585c109ae14cc640409187c60a2a036c2f9021a004469e89a50f1a001446b85351216094c3e288fd1a3e01a404889390b46253426b8cbb07ae2bd41fd863703a6025c32d866111e21a9c2368491074630040398b1f087a2612008c0050a6a11141ab87a900da0dfc00888270c860f8c2e6825c85f3001429a8b4300aa01b2145caf507f6076c3f782731d89043617c89a507160f8c3d087a30da217043e18a1d021a158449c81ef0516383a1c5cb771d5a1e82188c4351da90be6002853500da004432183e31a6a1e82172c25512990afe2e687a285171d7c34585fd18d63c0c35585f70d0208f425080fe84e70c4417c425384e62534485817308fa25ec002825284e70f5c4e342539746235a11cc681134906f631e82390df104362b086051d59042e086810b1c6238b4129841306e90436270803d060e0c3c688810c808b1dc440c4003806601140d080030806257a022c07d066203a4019835d008a17840018403082a104c03e8331006604142da883901d20d741f485a3081a0fd43d487dd08ce03ae48580a3129900ce03e874d0006104c20a85e101d63a7c37e8033037a233c07184a70bb624242a7855300de132c10e8727092e19bc41e88b9049e1eb431a41bd81d603a42f0854d095606f2019c07d01d61d342f08e9f0006103452a89c707d208cc0718033036a2422119c8cb04e63ada019c5e10a9e148c25385db0216356c01987e881d701f43a680e90006104c20a85e111b2038c25389090a9e154c0378723107a2c143378a5501d6042a03ec5e10466219449180e905ca01f406188d884670f24491407d8e9a178474f800306de1da4491828b082610342018507037e01f43f385af0b4e08cc2a4872d07161adc6bc849c8467153c1bd85230cde127443a887b10aa224c41f86bb0d621e541f582bf036a08cc0f187e88bb7178407184a70aa6141e2f0836f0826105466886690cce19bc28345b581d2268a255c2e5180212ac306454d90ca16b446c44cb91ce233c01e8bba851703a42f0828b0e9a3a7c4d1428b81d2268c14585ad079303444bd428b8006104c20a84030bc21d34626860f037e1834358818f0a0a038c4ae8a1884e30c740cc41bd8ed2000c20984150bc21d3428d85ad06de24d475982e5037e3342074c03511e2000c201895f00060fd4201840d01d21ff43a688d7082610544a685e10f0209c430681bf00de22e4145897b018e1e944e286af0e0a2c143918ddf0a0a06f2145c1bf0a3614e461481bc84e31e042d183ab0342118451e87cb0266099653b802302a109763c08d38837f200c30740358ffa03a43c680030826105420185e10e9a00d434f81bf1ab601bc66881bd112222e42ed41bf806a1d343fe80e90006103420185e10fce38fc1328b050e46153c1b981bf04b9099601a87fd0bc238fc3f3874d000603a434586fd04ca09742068403037d099610e83731ba218d20dfc1d3037e07844a6895f12462c5c46b41bf8d361a2c69a8c4f01130fcc32d4035811200d208fc6b10e0902262f0874d0ffa03a43c68003082606fc08f8e3f06e608846b3854f0aa61c8c2918521160a022443a88b3093a1c141e48ea70996227400d87f6811338fc44887e900363a9c24e8877116a1c14265826501122042132c5b50c1906fe2f08413082a100c6ad8805108e09940df854f0a9a039c1b98259102e098a0dfc06f117222442f087230a3614840df4265882a104c40288470ff6356c20185e119a206f4138852306e60a2c12cc259062e078c64f87e8806b1d342f0800306de1ff4074878d0826105420184871ab601bc44888b904ca0dec13080e7006a33440de85db9bd2176c39181bf960a1c142658812806b178403788b9006a1fa440e854d0e461c9c58281bf0d761c1240ec5e1102f12bc0c7861084cb000c20984150bc2) (ReplayFast.packedGroup 6 0x71a0afc749087d055e353820909d5028e4f78c6901461b441ac82ca8157179420a816302be055c0b34043989e1a2c11480ab131a05b44bd804300221eac491404387660874114868b015626340b6897b0a360fcc34d869f0e9a0884112895f038a19fc309862b17360abc340867f12be2b3c0e788d7008628cc1c784d6838b146c3a6821d134a1da40228ad917b2359c4a68497093a179c31a861310ea334437e87350e5e01e43da836d0e5a2034357871505f6185a0b6c3f3159a07140b6892306620e141ef80c6838b00440b68922808b1da43a6837306e21ed439680450e0a203445940ab931a08a41d9868b134602ac4bd844d11ae071400180c3124600444af8443054b16e437382ed04dd0716114879900aa0fcc345821d134a19fc3158681055e135c0e289230e1a1acc4fe865f0916003c1a38c5f054a1a842ce8b190f8229220e2c9a50022257c6948e670b72242c5968062815701541f9836b159a296450e852905b200a407489a50cfe168438981c506ce02ac1aa444d800a257c22184c504dd110e692800304ad0ece627821d04521a7c55040439466010c242850f0766131a100c20112150ece30e85f50bd10e3e56787850be20eca11ec9650b5a25ba08bc209121500860108116825b04b4335823d00420e3a21eca21159e11a221dc5e308dd10d63a385e70f6d10ce38d860c87f73b740df880687e32d34485417d99ee242a049c17d047a024a1f2c753082a356c4e48e2687af1a742398dad051614e21e1c50303990ef60df8edd0de50ece28a8be6874716b465d8431098106661d583a303320bce216831d08c505de232846b088605dc1798076875b0e9c510825708c90e8e232846b085e28f20a6c333029a1e24485439b81ae129a0a6c055073e0c7c10486ef1a3e3af40a68d3682d305a43c0815481c3126431085530a42038450c43958bba37620c2c185031a201a1c9c0c51e190de617586e484cf01542e68d1e83db099c3ca884d0e4a07b41ad431186861cf439985270a5614a44fe865b0cc22c24244848f001e128c2e782410622317a172c0031309083e3c58922807f00fc4bd4155873e083c20f834b092501f6488807d123500fe2aa890b02aa1e2c01f82b38f0201544a4427994aa0acc4e3415585ca0ed43c0803e81cb1dd4072413184ae0f02052c40d06f102864df8887014a20841de80a102aa04c20efcda106be077c13c8cbb025226fa138c50f09ad06ae13881aa86f30cc43a683791b420d7c0948cff01b6077c00389bf10ae1dc41f787b705ee1ed2192c5710be609fc28a8a848307060c20a832486df331c1b7837a87131a6c3a682290d22333c1be849b10ea180c3f48cef05d607641bd80830c650e1e12b848281a7034c50042818fd20a021c2caff0d090e0e3b48aeb0da61b641ad8bd1073a19141d9888085b301d416c4381843a365452883f507a50dfe35c881882f732ec3f4817b14a908c6198890914a2058440387f510821fa40038230864b037c0af85e502cd005e23f8017021d0c46366863a85f3060c2ef42f786560ba456c80db067236843a68d73172229540da858f0dfe11ea166c5d90c410a863b5876d11010a2e393851f12b20642142c30504c50a0e3a6869513e10a066ad8d8084eb16c4504427390c21e4448e426f80aa1e8a12ec69f1a8108de02a85a082d705ac231420f8a020d2c22f8c0305ee1f62105c17f021d026e11e8679013507f61ad8e471c1e0cd419b87571c9d07ee3818227080a3a5438c87b8837b19e40de41c78c721f520d3c39b0795046e1828e8c8233146c088c5e10da90236104808d1d7903fe75c88b681370e7c2148bf1147a2f02023cce1130900ae008891a804b0e8c0128237005609d408c81c6804b00ac1d18f23004a03e43b28b6514ae069a012cf23074609a451e8251008e009412e80d7022211842158f471349011e07f809b008e261204dca21078d011e128851b1e460e8c1348a3d005607ec21d81fd008e074c12b8acf0136189c4d28923064e253207fc02b004a00a45a0825c804b03fc05a802481ff00ac0fe811b1e460e8c1348a3d0506011c2f58a3308c20fd4215841f130a082c4d2402582363c8c1d18269147a0a0c023802b001e03fc1078025098617aa012c025118109b621589a484d310a427b425d8746292c2cd423780560e8c134804b17e20e32095c051146900ae01583c704e2188a078c7491b8100ae078823b00560e8c07a8a3d03320e1c230402b81e208ec0cc83a3005604ac13681c7809603fe5f8846081e30e8c27f827b00962fc431184608173176450f402b82360e8c015846117e2012c12e402b8056095c519857301e20e8c51e845901ea03fc4b681c7130900ae07883a304de00ac19284ff050208dc517857e8057011c13784a5023603c41d1846117e210a4215804b0fba09ec1428237071217ac02a802b001e02b43a186530caa2b2405c857f0b221d6a015c02b0046230428b84f309e22b22137c26f1e4613fa137c05107460976791827a8417337c4a641c7808e1d241d1849917b2035c41240ff956a1f742bc897a81e30e8c07880ff04f6188c1c2846081ff1cd41ca826f0e7e2aa4015865f0686248c1a5832f088a2534514820b132d03c61a78e488137247c4cc83611291011e04d83a30cd608f43f1870b129a097402384710d9e)) (q (ReplayFast.packedGroup 6 0xcac3db830901ae08742ec86fd030e27d439b872f0efa1dfc49b856909ae15b42528b7304ee18aa0c3c2a905ee34d2097c1871d5a04ba095c94d020e0e9449189a307be049608383a512460e7c1dc410792be012c46b80ed800a25ec00885548097012c1d483ab016f248c028c01112bd012e0618923018a25ec008895f0342009449c8331020e063c4d180c1016a003c07689a501d20d744c2835f03a604ac1fa8a51043a066413d804b024a0144526894d07ba1d4448587390a5a02dc36e41998022257c51e8a29084605de3c5894c8257030c491801112be009449c80c5066225ec0d0818f13460d7c0608c8d08c2242c3c581ef129a0acc27141078186248c008895f004a24e419881a1018a25ec083818f1345041e06189230022257c01281a1018a25ec12b85cd01da041c5c1826f0f4e05dc51489970da204ac0f788a912d9063e1778159121506360d68922830f1dfc5bb4185888a242c51484b308c104e602a8a26825f3abc54687a0821b0a5c485410783561142076c7d70331039e17482eb14a10336135800e814f0ce43a681871b922c941fa840b014e02c4073810d01da0334061892318c62e944d140ed820a01b437e877b0fae1f3c2ec8e931071033605880c3018a25f45c78918816308a419589a50162235a040c18f0102021c13140b18e9a1a5411480a706722c9420583f506f60cac6e4818700da1bf41be80ed0f9e1764066822908160ce430884dd027201bc40288070162213c444881b099a1ddc35d850b025e00f43f883c481db1d34114833906f6038c34a80d7164a0fd46e4806d0dfa03b42ec89850eba1f4c39b8739145615a40fa8497094a12f466784a9020e00dc0188632820f09840e9865f132d03b6053874d04520df419c8b2508160dec1958dc9030e34a4076860f18c61a5419c8b25014e04e426e860f0e9a08a41bd80e306fa372403689a30b4e041a09cc03714da36da083c40b0672102450c852506fd03b61148695019b0624083806f100e098c130884f04b1029e19c8b2508160fd43a6822906f60cac0c3806d0dfa1a5409c80ed019a26943a6833906f60cac0c287cf0be6029c2f8874d1b92235c3bd837d141e1e8c77a861509ae119c37583050bf6242a066c3f5119a03344b080e3030a1dec13f8956814f029c46c40ed84520cac4d2806d0dfa061c114832b06722c9409c81a314420fd40c2818d0f9e2cb42fa80ed1215068e0668961030a17343bd87a2831b0ce459283f500da1bf40c38229065604e40c287cf0be61d341bd80d70726176434a8a21031a261c49282b1074e25bc21e8a33060a378a0c6c339164a0fd41d68922830b1f6c5678960827304e40c28b8f0725061609c874d04520cac0368695134a08a419c837b01ae2c9420583f5065637240c386fd11ae0df4071818d030a242c1f08e370bf60c3c058418d92aa255c293856b0eba17cc2b141398e9a0ce45928229065637240c3806d07ea04e448589a50dfa257c0c2cacf0f9e17d45bf83c082730f841498e37106a25fa086c18712bd03b65bf846681cf08a419589a4819b0fdc555406d85f6000403685730e9a0a0c43787210bb217cc3d989a480db01b40d182fa80db03344c2874d0662000417d810d12be2884073897b0a3627bc1418bef0e42242c03682cb07be03aa073c0c505f503364d180cd12460d644af800105061ca43138997164a061c1fa8403129a34f452486070b72186c27d40cd8002093c008895f04ae081c1528996810b186c17640418eba269201dc98712de3cc44be401980aa15843d2400184521a543a689e7050619dc70381610c5e04e41ff80010642039c2a580190626112c40289a68033352413187ef1c7e1fd2000c6951c0e04e41ff83f708060a0c316862f0e421ca411489e702c21d3433b869105f6041401d800100320f9c1aa403b87fe100c0b082290d2a010401d880b101e228443d81c7093612bc4e3844704c50106224835c80030ffc20182290002112c0c2825f1a9220bc0fb4001845200ec405806f101e228440a883310f6071c076849b000212bc41d403b80760c6200cc30d1a92098c00c818d0077021401d81c7050e126a00cc80b00de2014450884511621fec4008295008212bc0e38449003213242f6860d09d2033200cc6e10031071e79c861082730a0c31687210d2a381c11489e702c21d3433b8371027205d40e3825f01060b8415c82b71016203c42c887b06ce000c1ca87f90f66126c4438cd3095a09e427685af07d90d9e34a8e070452071c12f82e1010604e44f3816118462cb41b341c785f6030c09c81e1124504e634a8e070452279c0b0813903a60e1209cc371038e0a0c393862505f6242c1278139129a1fe44d2836d07be068a09cc95f162e248c1c789a302722e8a1c7c0550dde347c32d86610b46173c29d848912f50e1612f808305c22a2a1b8c9c706cd0db64d18e6712bd0d9e4af8359838e0bec2d2892286ab1e5471087971c2a13a450c42fb84521a544f388d70e9a0d5433b837d05f60a0a1aac2290d2a038c4f342fb9c0e18bc34a8229038a0b8406f82fb093621d443d87e9101e00c46ce42fb85c2037c34a845b04122a2c2258b4e8413021c5a741c78d22265a0e2c2c11a92369204dcbf108c5008604d802082db084c485416788f22f7446a41638a4e14ac50284a31476) (ReplayFast.packedGroup 6 0x31340248bd08067010c4d2876912f631a4019806312d900ce4d28105006626143a685ad000e1da43b1836b0a761cac354808c80e33b6c4e483e506e9018e00388f112f626946dc85ad00930f5c15d89971216084c117404392f6001c478804312da00f40248bbb130901264bd800711e2010c4b6803d17722634002895f06ae01240d48acf0be6018c23a8ca10976168c1e14063800a257c56785f300c6001c478803d0e9a01c403c8a850f9e09fc23382af137a0c1419484d909c234841548d7f08e60642038cd8107ea037423389c90509018e197833900e22532024c00711e225ec021896d007a263433f80050e9a04142d685851b2e32ec1eb8ca1132e0fcc0248497096e2bdc23689c904ba098c0e986610da216246c0837b05c22e4c0ea8a8a80930dac082800711e21d044c4855f0e8615942ec878701ae129c16e894c808719fc002895f0e9a0dac00388f10952073c04889850092018c02180df011a0fcc32082ff1b1502362d68cbb0e9a001c4788005132e313c6d68167074606445eb8649011627241c28d80808716b465d800711e20dec10e804304422a844cb8dad1db6059c14489bf05f22722031cacf011901264af836b000e23c43948339129a018c3c384250b6610041fe8d9f026609145508049132e313c26b889f121605cc5bf800f04222ce2048c0e305ce2f6419d833d093a21d45dd80310fd1023633f85f30ae21284657832480e31094164405b959e2692029c6df109a0a82025cb851309008e3d087a70efa0bb200ac75f1349004e31f8c44800f012c46b800712be00440028070800f001c3e38922800f111400980911346001c0d482570b9a092c137846b129a265c12a8a28800f02444d18053129a05a449c833106be074c04889a3002a2694029894d02d224e4074898506621e0402588d7088a1d1c009835d000e242c01f81ef03b614d467f80a1132e19b402d801900461ebc2fc8a3c80b7168c2e0853f086e135a011ccfb003204ec09b87af0a5a0e042ec85f904f609f434187b702021a9c08983f50b0a22dc2b2400783a6253404889a3088a0aa418f806916e60aac1f7899709ae215c09b800703e6027c01140538096235c00a89a50122268c222801300b624e419583090842087452a81d313b20f744858a2905ee09ec13e89971a661a9c04682a300a5016e199835f088a012c46b8015134a02444d1814d132e0954514890b1bee0ed400981d3012e118469b83f517e210a4213879b1972337c0308291130a0b4c1a687650a5a016a04bc17f1806042406b8a4a8123004c048824b13ad0246048897b012e0fa41dc817702aa1cbc0b84091802a1e340098b8f129a092c3ee81a900e70564485801b87d2024200ac0130096235c00a801b12f600144af8073124602a4125817705e102a63d48d25159e268c2d68b8b031d01ce02588d7003625ec0028072814b0f84267401b8a6a006c4af801100e301c4491401b80263d744d1801b129a092c06884250f0e05544918185013b0fe449c401b9eba14d44d1801b00e2083a00dc3b5088a00540098a2908c201c4215892303020efa00ac0151346006c491801112be300c0d481a5085a02744a6876f0376029204ec01b124600444af8c03085a004c0c2801b124600444af81a9002a268c0d2801307f206ec49c876f013a2532052c04b0022257c18e8013121606144a683df06c22e946328e2117c216bc36884bf0546397430f89968037006c039c7c712bd01c600983cb12f5006e02588d7000a0f2200ac04b11ae03b43d4801312be34a41798c028027012c46b8107074a0e7c4918939066204944bd8071129a04ac4d1801308ba06a400a877b01521e8a00ac9a3066211144d2835d0f16242c0528139132d004e09589a300e2253408383a51246012c46b812512f60e7c49c8331049e1e2c485835f0026269456c832b0612108406d81b505ee1f944cb80150036099c664810e802701c44a68107074a248c025878b121604ac4d1839f0fae1634083812b134601c44a683a51246012c092897b073e24e41988a85085e02a41378073132e018448583dd002502a62d185cd0baa170426b86af0c36077c4cb40738f4e09bc0a880a901aa04f403981c8825701c44a68107074a248c1cf8c55127101c608383a5124604944bd839f12720cc4222807105de063c48581a901461c8c5cd4071820e268c0988071025504c63c08107074a248c092897b073e24e4198835f03a6111422b8d9f0262168c3ce85d50b8214fc0c384d708da242c02e8bda8263041c3c084571b3e11741d28923073e24e4198835f088a008c48581ef132e33ec33684d7026e099476a402382e6061c65c800f004606e2095c9a3020e0e94491804b11ae04944bd839f12720cc41af83b9049e04ac098846702fe043c00a8513096104ae4d1833106be00741fa8425149a39a44758377134a01e44c280df036a04ac67f80a10f6a066417487a71d02168c0bd40a18e461dc429e8895003602820ccc1b50f6e1ed42ec82e90f5e2e4c75681f10ac104ae273820480e31e0418f8a3d063a1f2c03883511d061572092c12b020e0e944918445076a031c2ca89a3019e11dc48583e90249061e0b982a3001d04ae29a8107074a248c00e839f1272111402588d7129a04ac01f81d105520c7c3ba840d025e110c4c2852715b2)))) (q (q (q (ReplayFast.packedGroup 6 0x4e009890a811f023c48541019046242a07bc2a9082103b6621890a81d3309448540df91f6242a06ecf0912150326586890a8177321448540b1991e242a054c2cb1215028660e890a813f2aec485406180c2242a04bc2cf12150246163890a811b0c6c485408785521bda032c0651215021614c890a80e30c7c485406985ae242a033c06712150126378890a808b0b54485404385b6242a01ac215121500ce191890a8053048c4bd800512be00cc4d18035005201144cb80431b2224e2021c997000e23c40828043121602c4034894c808b001c47887490d2a00143138dad008a24e4021808703b20124031cd29025d012600388f10e9208a41be87ef199e01b434a870302b6330436181c4808b189c00388f10e921a54002895f0732355457c81d3134a1934327819f0da213943d087a504ae168c0458cff16da2e5c26f89e3051a38d2014c00711e225ec01a87490d2a00144af803313461cec39787670f022d0c02a877d0efe25344cb84d70ff2189c6d6893906820e646aa81d30d1e00a46a3864d0b3e26c40d986d1011a1fbc07b84df0fe900d601989a3000e23c44bd804512721d3401a8997189e36b402487370e721cbc3b387811686253419c8ca90656103456c8037043a180c5c280d710ea261424f8bff12da073c37487170c7501264bd803313460124031800711e225ec01989a3008a24e4002895f00921e8412b874d006a313c50789a5132e36b40c187a50b4632ec03880d70886261408285190e461c9c04381d90fd20fec2ec86e90b0a320a024c00711e225ec01989a3008a24e43a68035189e265c6d686d11aae012428c872b0e4e146c28f864d0c9626143f784730a6e19ec446896d1c62073c06b85650ad215c42ec8cc30865012600388f10066268c01a8997009202140f2890b025e268c4bd800512be041400388f108ba1e7417e81b6810b1b4400388f112f600cc4d1804512721d3401a8c4f132e0124002895f020a021c454862512da02440e789850cf6025c22e84570f3a06dc1a28084812f3d7c3d14087800e23c46d6800512be193c326847308f21b4450787a10f4a018c4d282570b461cac28f818301160f646c082e115160a3c37940859346001c47887d708ba1e740db83cf15d21432031cf5f0f4900d64bd80331346011449c800512be0fcc02a803500c627f41a486b3130a287422187a080c725ec002895f0066268c0228939006a01541f9804906ca1d0c03185190c8614f423686610a7615842a8852d1309018e12b82be8093018c024403580aa001c478867f0cf626944c28035088602143d140499a8e001c4788c4f12f6265c01989a3008a24e43a68dad000a06cc1a3863d14d60da448581d30382070c1478b5908f201240438097129a37246b987eb1a2233fc50c40978f020f3a043c00711e2313c02289390e9a01244cb8ccb0122261433d8dad000a257c1fa8d810e4a315c14f8086809300dc6b64045800a257c08283990686355457c866b03a626943a38045009218f410181c1019205744cb860107ea25343ba8087934a001c4788ccb12da12845f9863a809300a4003800f043602b411b4045800a257c1cc8b268067001c478897b000a257c019893907320d0c02280871216337462789971b5a1e342778097134a1f743b488d51a8e01242c581b3067d025e2de8d46810f00144af8399000e23c404b83e1010e25344cb8c4f083e18040f2821d0486046c12f4097800e23c4043816f132d01164bd80331272001c4788045047e021c4cb408d851a0c1c11383790291021e0028d9112bd018e5188d46808b001c478897b0d2a00cc49c8343000a257c1cc890b19ba265c3138dad008a31dc36986d9010e07fc108800f013e162c3a48695112626fc42482230ce6020c031408792f600144af80331aaa24e2031c25f051a0c5a022c00711e21a544bd800512be00cc49c8399068633744cb8dad03b20f6c02286491cc601264bd800512be041400388f10b46351c0d4817300d50116145853c806725ec002800711e200cc114806d0086011401e82c105c6082454580df01ba2f12022c00711e2010c3a682290d2a0df40368045164a2b2c1ba833b0cea038c06f849b038a21d417180490fd1011600388f100861d34114869500da0bac02280df009218cc01b8d9d04c501260028d311a92021c545404584520df41bd833b008a064c3f440438e9a08a434a837d00da010c024826101060a340188633178a0dec6778044809308a41be81e303aa1fa443a804915960dd433a80e3093501260ea822906fa078c3f482eb008a0dec06f8b93061e17ea022c2eb10be21d40028729067219d424d88650f62059420c4043845200f42be845b0582327c0f18bc5061e0c1c3f780dd0fe900ce3a6897b000a257c00388f1020a010c4d28769006606a402485a300d60bf4485806312da2634046864307e6028404b80450cf6261407184350215028601e825d04c605d415a8794808b00f464f87690e9a001410e8225012e1ed437e863b092e12dc29b80451665025e3a6841506e6042a046c00711e2265c5eb87be80c716c42d4800711e226943b4874d06d612a404889850d52265c627889f051e1ca42c984150ab10126019800711e225ec3a6836b020a01244b68091039e261433d857101763bac3a24049800e23c402189a512f6) (ReplayFast.packedGroup 6 0x676696864c83370b443d14087810e05160688028810f248c0438145132d030e12a897a810f001406181c91a4a2d0c0988b2d129a021c111416b84120654232416388c611ac0d28208826730bc10b8015073e3ac458e834b026606fc51e81da828b04c40e189a2818700144cb813103ca030c11f89a2818734945a187a10da231da017c7910f1e00ba025c73f01fd0016061895f000a06ac02580d10319049e21882c30ca219342d78629184e005a061c13111ae030c06581808187257c0c08997018a231c0cd8c188097012c125805b16860afa043c7a11dea021a04cc04102c5012e003804a80f314740ff404b934604c44cb80790186092c04c812700b6081410b804b03c61b6c4a683e1002a079434d805b13a2383c0e78923033a0e640a28c5d08d1049e0618079013200544cb824b009617640c981e50d361b6c4c2874b18ae2c6c44f89230e4e0d0c1cc8d5c8133092c4cb805b009602640f1822f033a1b6c49c89d1024d02664cb85d90326302434d8939130a038c2a78727113d012e02d83f504da082402581e50d361b6c62b89391cb62e144918985005215ac2e38098809709b40c983f503ca1a6c36d8c57009624e203cc1310186092c02d807902d607441028217124606b41b0894c83a3092c061807900b609b40e84079932e092c02d807903aa078c37e822f033a24e40368127839207b439b8217129a0ce411c89230052049c03a856b0d5a128c4c28613043a05f211cc1e30dfa01b40e481ed042e30c44a6422f8dfa073c036893883ab016c0e8c1df0a220f0203cc997049624e41048079185e0fd434d84450e9a253419c8d731b922a2c6ba8d808187235c12580c302ea24e20e1c1e50d361b6c72c410981ea06d4123834d1d8d030e4d181310212235c061899712460fa44ed41098212268a0cbc1c9038608e4532412783c6186437e85c30b6e01b411c84d682130dac084802904960dac0848997026206a402d812708ce248c0558c3101d5049e0d4836b00b630bc0ea820903a2144423583af015607fc05a8127065a065a0bac05b14420e8413684648213092c0d480d100b603141d78109045e11aa04dc3a1013503fe0ba80ff00ed07c639c81f084ab07a434d85830da2384a09fc13f00ed05561b1835f02aa315a125c24b0356094e06880b6849714d40c0413f821a04fc1e9424583421184288813307a602145d1423188ca08be0ea8510845b01c41cf8460812304cc048422788aa02a2112c1ed08ce077c288415186be2e340fb8335066e16ac6e6410f8a6a041466181e703ae1a1c3fa810f0fde05fc2208cba812f04dc0ff8151149a025c1e94223985e299210dc79f040908564148b931665076e0d28460837f2a942b3417d8e9a038c1bd416b84da00540b5409b82fa06540d28511013505d610b81db02e903fe10b8a9b01fd05d609983d0823f1d8c1de406f8ec6149c50685630bb21ecc76e81bf00de1bcc45c84a9094a047a0b1c19303d9034e22280050356034c0ba40878d82021a015c02b12ad017e01a804900bd03fe08683ce81e7058c07940e9869608ec07f8eb080cb01840328a4d01d2003c1a981350acd03f622283f5080603f4488421382ea03440c242118a863a820f8c193008207c2107c8f300da24ea104c1d503a201da103c3f30535081600a826d03d9080e09b8b1c83ff01840a841f78f760d7a048c15101220f4a0fac0cf140905e62b2817903e9040609a810081671d0c05983d0832f186404c819700ed07d63d485fe83e71ea438a41f18f9226920f6c7cd1349078e3e789a483bf17d44d241db887226920eac42f1349074621689a4839f0abc4d241c98cfe26920e2c7851349070e3c189a483831d8c1fd41bd8c4e156a0d1c7590345024e3a387b2808f011c04941bb8e9e19a2022c20100890066321801883731da43da41b78e3e0af2010c39f004106d61d082688367001c63541ad800e30da0d5c18512a9068e071836e833f00a44914047808e19c42a384a283370f8c129416b87320d0c0a2816b0721066667f835f16b2150444040fd869603f20c9c5f31349028e2228769014506465c780ea831f261c001893a830f14a43bf829a830b11140c0c029016d05ee1a5897882e71da4582416f89160fc207ec66b0e2203f2055c029124600440b94001815600040b787b1181d05d6008892282e7248c4d189ef12f505c64928df311e505be41c8edd0e061c841bc87b882db0b9449c416989120b6409d416780aa3d320b2c1d714a900fe1f1803e82c7122c37d40f38cf603ca0aec6710d460fcc3808b0702c5056e69e875482b31d1c1ef8333070501166bb808506a20a7430b80330089014e5f088d300a5055e0fd8cc4824701c409140f3837a03cc00741558f222e320a6c3f300aa355414d80ad13f9052621d8806827b1ea43ee401d803a1d8c09e84db0bba0e5417583fb037e01bc3f483cd117208c41168704827b220463e801d0ec6224c1fd84bf171a2022041c4db0bba1b12018c69504521d3414682610106097c01883170c66389c424413b8402066a09cc69b071208a43f0405383da38dc42680531c3d04c600388f0825705b46868660824b14d4014412382ae242a051c0a3121500fe154803e82370aa45d3411396c6242a02fc05f1215002615480088217197448541098b1a242a083c4951215)) (q (ReplayFast.packedGroup 6 0x1206ec0dd000907661008004807700ec002416782ce001200cc019000904b60968004838b08dc00241c38c3600120e0c3110009015602a8004837b1dcc0024089811200120d9c799000906c63518004835b0ec400241ab87e600120d3c6e300090676344800483331ad4002418b8c8200120bdc85d000904ee09d800482bf1b2400240ed81da00120accd770009023e0478004803f007c002415793fa001202ec05d00090506798800481bf037c002413994620012093ca1d0009047e5e48004823b1b9c002410d8cbe001207ec48b0009036e00b84808093012400240d98dda0012065c48f000902de32c80048127196c002408b8cc20012041c663000901be31c800480cf18dc0024057890a0012023c489000900e63538004805f016c0e2821a805714a40bd4023800a00841cf8046803b169400240178c860016033801d035606cc01180050272005c008810c802f007403381ab018a265c02b868d0c4e0434017801d011606cc00288d7031631342d385af037a192c00b8e7b00ae007404580050106043446b81b3031600bc62685a70b5e265c34681bd0c4e192c00b84a9094a1da474a80670356034401c802b0126184437f85091c1500ae25484a5132e00140d98067035617642f087b10056057c29387650ad212b47a94039800a235c045876900ce06ac0d9802314ea0c040d8802b0bb2179429387650ad200e438e4017932e00140d9806719f2005c37f886702be05cc439849a80af007402b8067018a06aa02bc10d005e00740458067035602dc06888d70366062c5a7800511ae265c0d981f912261a6c0c58c4d0b5e169c033812700de07ac203840501fa036c1cd8056816f00740418067035623c40d380b680df00143b481b314ea06c42ec80d8805f0074028801d011604340178131036600144cb868d02821e440fd86d90da61da40378eab02ae23d40d8406f8366001411589970e8e1bcc08f8d7d023a1ec40af402f821a007404589970db21b4c0028769010606cc3a38067035619ac098802f11ae032c0a0879102b211240cc891b0ade03e40374199836627fc0024159800a1da40d98a750362246c2ec85270ade2fea017c0050366062c0a087910c1e177401784050616371a0a0c005132e06cc6d98e151c0a3b3a01cc0d7007104e62e98213110a357a086c01d12bd022e1098960803b019c4bd801d01a206b4491408380ce265c0988083125e2e4403381c2810704c40cc8554803b111400e80778ba6031c6e7894c803b268c00e81ec805f265c002874703661da43c986d90ec60a246618a18803b00143b4820d03661d1c4cb807706d61114098869b0aaa07a47308361005e1e4c14487630116007436c8083143235d416f87e0805f265c34d802f1c25036e00281b30bb217843048b4f01b3246c10c8916805f06cc2d785a700ce265c369802f0f2222041ce81fc80ef07b44d18077026100764cb8005036605643b48023189a0a2436c801c80ef24e403b80050e8e08344cb81b30d36111400180d90ff208a434881390fc20df412e86ff038207642d385af137d036610680770046036c0688eb701b2244a06dc0050e8e265c0d981830d36008c206830906562b642108dc909b6088406d841d043e1b4c31487ed03d6193203bc005041a265c0d9869b03d2398449c89db00b2021c04585a70b5e1e440ce4069832a06942888a4d00ee04340a08068844704f404d420d841a235a0e0c0050ed206cc3a38023132e1e5c626828907d61b6442c885503821fca106c0c503db25ec033c53503da04c40c28066835b06b410641ef8a6a067a033c067033d07b60d985ad0a6a067c01481ad171907062ee81c0839306a41e08091812214420e1c029123106ce0d9897b038606a40d98185004607243c680ab033e07960c880a88393265c09881b31346095c12a819e80cf265c0f4869b004636b41af81c906c501960338064838706040d9c1b304a506e63a3840f0e0606e20d9c0c50aaa04c44cb869b0a6a07a40e181b3095207f4067c0cf017a03320e1c1b3070e268a0d9c8d7026225b44cb81e906be265c34d81e90e52008c270825d169e0b1416f8c7d0d8506664cb81e90046033c05e8b9106be003c199877880cb2e1c0324179821a0c0a0aac1790abd054e03b810d07a5008e0a280228253032c01440ff814e253a061c46b1702118a011c023124501fe37f86be8047265c4a28997042604c403f895f1346095c01180c301df2cb4063407f932e1a6c10981ef165a0a3c4d1894d0f0201fc0948198810f1d1c198816500b20a02002c145000a248a02bca19100e015c1dd400583ca265c0e18087000a05540d9813103d239841b081e9129a04fc182851101fe097c0778d7502a624e401b89c882ab070c0f28997010e0554002414182820f4a0aac1050262093c0f4869b075e0d840aa816b929a25ec10b80d9163a04d47a440ff806625341a580fe82c7058c019816b0a2107960e18087000a265c09881e51246235c0f48361129a30bc12241e58262070c1278087000a11140f288c7182e0ebc1b088cb069603fc01981a5015208cc46741e59246265c0988005074207a478d413f985e11846178195034a04fa0edc1a501fd07560d081d1815227bc5d280ea839f058c0d082308387070c4d141c9866631f432341c3800a2d0c69280870715) (ReplayFast.packedGroup 6 0x2f8a010c0210006248c4d1800b005e006c4bd402f801625ec0d080c10742111433580a9011a00cc36780fb1ce100860a689a300060084136802f1246017c02d819702a201140d4805b000609b4335800b078200fc046803301ba01e42c0820503c636ac39d8739072e19f42b4405f9246014c491811d00af16b45d280e4805f000c010826d088a19ac08e8057005e016c0cb892313de01140d4805b007e01e413881cc80af16b44918ba500a60392013c4450696076c0864021829a009c00181a90042015c49189a30016017c039801280bf1da43a3800b02862f442d1806b013a239a02bc66b00160d2c20f87e318fe25ec49180650352002c0c280568043009c0d480030042017c04189230016268c009c18513de01ac0094083801625f448c814311ce3714035405f823a268c0d4800b030a248c02bc01b0219009e0a680570106009c041805e813b0e7c09640838106053402b80030cd60d2c20f87e3023a0274492806591b225bc479869f007a2ccc06b8397043a097413181d303c20c140768065008502763b4841b02b603ba041c14d00ae000c63f8083004f268c3b485ad00160614085841b004e03bc4f783df12822384465803d041601aa041c003029a31fc02fc00b0121015e3a3800b00060534010809d031612a40c2866b0356015c04880bb0b5a1da4634810b02321b4402f808313de2e9447088cb04e601ac446817f198609d412d4083831606ac48d873109a6040c37e800f01721eca02fc0fd006a020a02bc14d0042062c33581ab083e015c087892511e605740f0835f0e4a04644c384d302f6128407b805f0a01057607680a102be135a087c18b0e8e19ac0d58769083631a408c86d1021e056e1f480a2821f062c0d5891b0e62134c08186fd0f66176450f800f01fa02da02bc18b001606ac4be891900a6028426b8057009202da04ec14d0016000c0108c7f0122027405d410b8ed216b420d863107d2244a05dc18b0e8e000c33581ab124a2364479894f06661dd408c8d17130e0d7c08784d3081e2fca04ec00b000631fc04887690b5a062c63486d101de2e340e9810b1dc1024648c894302862762030c107012211845268061017607fa001c00b0302000c04e815384ae015415f409d825e0272013cc4d0da2009a0a8c5bb0b96135a06ec1a900b6186403cc1a900b6077c03c851104120f0204ec00b03020374491809d13450376001892302a2268a042c06501823b8c05a800f010a03720a8c4450352002c4bd80a9088a27bc0c8410d93de02a4048c033149a0242001c14d025e000a075c10d012611b436885ad17ba31a2001c00301d6048669280551dea047e02a81c3033503ae49c80eb134503ce02b808281d7248c198811d0b5a2e9417780e5888a27bc4a680eb015201a404b80ec817b0cc43a3818300b2295466181d703d6104c6c04003801600a405e800301ca24e204ac09503d103960f480d992460256198808781b204c2001c0bd010e24e4001898501e6248c61e80550f4a06ac04584f50421021e49c8003130a02f4072811d00aa06ac04a808912460cc43d2808708da048404540878b4632ec04340e5823a06c40ce81a70356047c00781ad03a611b407281f7122103960728a5500f903960d5867b0a5e03940e2835314aa244a05ec0bd029b002c0c040f381e6025205ec0bd025f002c014411d801625ea085c46d010502f605e89a3001603bc1f48db912f502f605e89a30016248c051897a804f002c08b8071004e042a089c3e91b7102f605e892281df002c0cf40df8b4627bc5d28942812f04dc04b81a5032a29340a940d983c20d7a069c07d00a6063a013c027008502f64eb89a2812b19ec0d5818b09420bfc0cc405182ee248a01fc05b042e30bc112400b818a002a015c0531345004e5c788e0802309040ec801309ad002e005803f00a20254008805502ba02f408e80d90cd606ac07784d700561e2c47040bd80aa27d204ac00b007e19ac46b81ab012a036408e806309ae14a40c381c501a6245204ac92300aa05740e0815080c70534491405180aa014406f834d0482076400980950b2d01460d581e9022619ac502800f069e071201fc555007e268c022c3e9193604c201fc9a30aaa00444af801103da06ac08980bd171e003c022894c8017002c028805502b6018c29a89390aaa0d5c01f40cd80aa3494508406383560334031412b9a4a04ba031c18d00c50336066812a80a301444d1400b801603440de403f8262248c01f8bec837b033c29a892302c700fc1dc40cf8ba6059a066c1e900aa150c3d240cb80b6058a028c0511271014e1f48e2100a501462aa80cf138d002e2aa800b00a102264c681308017268c00585550112074c5ca89388113002c2aa83e9062a1b4404481bd001b0edc4f0400b9346002c0ec80351d69002e2aa87690196002c02289d680171b44005800d019a1e52065c555019607ca043c131127225b446b803d1d4e021a0f9c4450356022c0f6c6d118ca031a065c0cb1d69017e33581ab0c26182c12186cb03e5001602f800481e703cc0024151840e001200bc01702a107ae00b821482df05bc0024045808a00120aec15d000905360a6800482d305a4002412b8256001201ac0350009045e08b800480430084002412382460012064c0c9000907a668680048217042c00241138226))) (q (q (ReplayFast.packedGroup 6 0x135c26c80050e721cbc0aa8973093205cc2f08af70e0600ea01fc007006a00fc111800300120e842528e550086011c004804512dd011e0018009094a39541d085c91309011600183e900121a943a788e512ce07845e88aeb02e6169c2d786d70e060d6c449872b1e0e121c0a440438006245c2e4891a807f248c01f8003000e1d3c00486a5006e010c33288d911e6261c0f084990bc239bc24384b90e061bfc28280e08087000c01a8765000e002435280371d6e0d3433288d911e62cb401e81e1129e098420f821d054e0e5a01fc003000e248c00489a30073173c75b826b035e00e201dc6ff01c100e603781d9012500de029896e806b25ec01a8923000e058c001800902ce27142e78939187a023a01ac00300220414003874f001211143528923018a25f44b2892f11ce303c114806d00021ec420a84130dfe169c2d780811d522862016c5a30001004600380030012248c008896f1276236410788f302ca01643818c0f1b1e08a45c987b114da0b02008c3af1246014c008808d180604f408389d680232e3c4a6813d018500260088153001100460088129002200d40048121018a248c00183a1004a002402a81a112f600b44c285e10a36359c0dd80d7064e253420f8501082e0e3201ac0110012048401a80d9127100d60018749020a002422281671246168c49c81310d2a0002008c00902a600d40088029019a0022008c035005200d400480370732004201bc04702da05044e280bf02ae017201ac009006a048200cc003130a248c4bd851b16da06ec2d18327003231fc4a64035806a00dc0048055124600e44bd813102ee07841018b8d0b46006201cc97b001707a40b385a30b8217545c6853f03a611b4005808a806f00d44bd813111ae248c05e8938806b002400ec923019e04c42228b2d00ed006e10b857a802304e44fd4009802200744d180110012094400d89228013000c004801102621a5451981a9088a031401a83a112f6248c05483050a2206d407a88ee806b24e40048011018a04c4519803500b6073c128805b0352111449180ab01ba089c0e4403580061fe449180e512f500460a289a3001204c400880339246009e1f48c9a802306a40088923004e00c622289ef021a01aa013c97b0023011c03a85c702d207d42a240098012007400482510022009c4d1402d87421d9407c84b50aea01343de8114804f16b40988bd51245004600480270022268a013c0030012048c0d083a1013604f400a826d08c202340848510802309442d681230342111401381d10021009e0d08251088a0434491402192322cb44a14009801204944d18009004e00bc00480270042244c08d84ce804f009c0108009134600b425485ad03de32ec5d288e1171a398c770827503ce075c43880da805b00e40388117073e09f473e823b17e2300c1164027800600840048445000e009c49d80ff11e5009e2d68011174a24a4465801711c100860108009134614d4017819e8047107c099839f01d2300c09e83c68043002401089a31246028c01340219346002401083af005a11144f7810d004603b4034402d8006002401083af0952111448888c711ba01b437e802d0066074c018402d80060694034802d149a03b404b82490396302a019c535020e00d407680610bae13f427a8043011604f4019804a806b16b41da84450b0e1d8473183eb04ea1ac43ff402d834a06546018a4d0a2205e2011c09700d20182010c071022e0084001803901d61cdc39f800b026e008a004c00912f5008e1ea8567049a013a010c11700720124079401780061d2434a805902ca08a40368c0f1b1e0df4073816117261fa43f780370312217c13186c70dfe1062004c0d10012268c75b892300a6011c09d8c7f13ad003e10b8003163a02bc38740098006001c02384a900122364492893b11e60cc4114817d007616fc75b814b02750026003844500123adc00781410b4617442df814709ae3b945f180118006244446e80a71225003e06980530006244446388dd1236029c114806d01c6068c76d8bc50bc60bac6114009800e0ebc023844500122e3c75b81d9018e0562005c06709ad002600180471222231c46e8229014e244c00481410b7e04ec75b4009922201f448d8217027e05f40468033065e06fa002c34b013e2c740df8135000a0352001c12f001606040108003001200440288003001200840078167006a175406481e9001606ac750808a801f0044028800e80230154335800b03560d2c47f841f0165003e0c581e9034e06640ec80b5005900260a6802100060024007800b02a6235c1b5897b0022018c0f0801703ee11d44b6401783c2397c00b835f09c2097419a830704690046011866b11ba1e2c470834b18fe071400c85191ebd003e00581670b4617042ea8035001e0d3400840358cd60d3c05681c4801f25ec007803509ae2d4402e4009804206cc0048d25023d002600180210046002c3358153007e00240c58055023a01141a68241020605ec50a849703ba24d463f85c111d201ec3d140098cd60d3c00481c5033214c409340458006008401f818b0356248c098800f165a03f44a680b718fe049a01fc1b30316054c335800b035607a40958167034e06640b785a30b8211b40ec802d1552135c0e281010a3214bc29c897312861dd40884021825e00840a6402f8b5a) (ReplayFast.packedGroup 4 0x248c4d1813111ae000c053801680030074000800503de002c0038003074200244b685c902ee23fc4c24007800604140f780550e9e00242228939000e02543528131005a1e92005c003003a000400281ef00aa14d40058007006a04c40bb88d70032107c599876501ae1c3a005c01d000a07bc1db8086800b0074000800b1245000600e81ef0002044c4d14001803a0014111800303de002400386a5002223cc001893b014e253c082874f088a068400085a30109004622285ad03a900160018011003a00240028013006e1a4c08988d9004233fc479803d03c21c24661817106c60d7c5c6830705760ab439287290b5601fc50c4021805e008c3c5894e8027001400e80070042268c29a85ad01462e9400988cb09f22382010c535001225bc11e80a318590016008801d0012249448b88c70b5a2f446268005014a0aec489802311b90016001801d0012245c46389250b5a1d3c34980210d7a246c6508cbb0ed21d8c00885350b0a111400388dd000a00f448981b91b2500862848556800b000c3b28009094a107c63f80a102aa135c39c8004803b25ec00e8020806b00244b64021800600d40048007007e2594473803b074217244b988ff0042088a01dc003000e00fc4be89190012259435280350e9e12942c288cf00a6024420f8c7f0142)) (q (ReplayFast.packedGroup 3 0x13840ef81d303c6023c17a400d80020014098824f075e248c06583e90019002e00a826d001d0016003800502620004019878d1442111449180c512f602ac0f24005800a001e0008153134500160988923004e000c49180090262093c0008039035200c44bd4001800a000409040058002001400389230006005413683a1004a268c005801b02ed002e0d083a1088a02c4062846101be0642003c0050002248c00181050012111449c813112da02240538d8f00da08a460782eb02c2020420c8c2310c63bcc28488970932071a002c0050056248a002c0051246015c4d140058002001449189a3171e05aa002c4451272) (q (ReplayFast.packedGroup 2 0x1400381750002001c002800300b60024252896d026224e4001822900da1bf40058985032601042b981f10abd002e00186930e92126407881b706ee053c1fa8727059a078a003c0070006248c002800d04da00240008131049e016c4b688d70b9e003c0bb82170132002a007c00304da016c1e083050a22) (ReplayFast.packedGroup 1 0x109895f0002000c1cc81391a8d000e49c80030262093c0008009088a029c01485cf018e007c4fd40018002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458862 : (runProg 6 (evenMask 217) (s2458862,get4 s2458862 0) p2458862).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h28 h44 h56 h58 h60 h64 h74 h94 h120 h122 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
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
  have u3 := (R (R Z3931 u56 56) u120 120)
  have u67 := (R (R Z3932 u56 56) u120 120)
  have u78 := (R (R (R Z3976 u14 14) u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u39 := (R (R Z4124 u56 56) u120 120)
  have u103 := (R (R Z4125 u56 56) u120 120)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2458862 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3372,(R u1 Z5 1),(R u1 Z5 1)⟩,Z897,Z1559,(R Z2433 u103 103)⟩,⟨⟨(R u7 Z339 7),Z3665,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1020,(R Z1735 u33 33),Z2642⟩,⟨⟨(R Z540 u67 67),Z4008,(R Z540 u67 67),(R Z540 u67 67)⟩,(R u71 Z1175 71),Z1957,Z2821⟩,⟨⟨Z764,Z4141,Z764,Z764⟩,Z1373,(R Z2273 u124 124),(R u121 Z3138 121)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3449,(R u65 Z65 65),(R u65 Z65 65)⟩,Z919,Z1581,Z2486⟩,⟨⟨(R u1 Z398 1),Z3754,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1067,Z1799,Z2676⟩,⟨⟨(R u74 Z584 74),Z4029,(R u74 Z584 74),(R u74 Z584 74)⟩,Z1220,(R u57 Z2076 57),(R u57 Z2923 57)⟩,⟨⟨(R u78 Z796 78),Z4161,(R u78 Z796 78),(R u78 Z796 78)⟩,Z1426,Z2325,(R (R Z3206 u94 94) u122 122)⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3519,(R Z163 u3 3),(R Z163 u3 3)⟩,Z958,Z1604,(R Z2537 u97 97)⟩,⟨⟨(R u78 (R u74 Z477 74) 78),Z3868,(R u78 (R u74 Z477 74) 78),(R u78 (R u74 Z477 74) 78)⟩,(R Z1100 u150 150),Z1854,(R u101 Z2729 101)⟩,⟨⟨(R u78 Z680 78),Z4053,(R u78 Z680 78),(R u78 Z680 78)⟩,(R u57 Z1254 57),(R u74 Z2147 74),(R u121 Z2944 121)⟩,⟨(R u65 Z840 65),(R Z1470 u157 157),(R u78 Z2365 78),Z3246⟩⟩,⟨⟨⟨(R u78 Z287 78),Z3610,(R u78 Z287 78),(R u78 Z287 78)⟩,(R (R Z994 u28 28) u148 148),(R Z1653 u94 94),(R Z2592 u122 122)⟩,⟨⟨Z500,Z3983,Z500,Z500⟩,(R u7 Z1137 7),(R u37 Z1909 37),(R Z2774 u56 56)⟩,⟨⟨(R u7 Z722 7),Z4077,(R u7 Z722 7),(R u7 Z722 7)⟩,(R (R (R Z1313 u10 10) u58 58) u154 154),Z2218,(R u121 Z3039 121)⟩,⟨Z875,Z1509,Z2388,(R (R Z3315 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3385,(R u65 Z21 65),(R u65 Z21 65)⟩,Z903,Z1564,Z2439⟩,⟨⟨(R u7 Z343 7),Z3689,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1025,Z1752,Z2646⟩,⟨⟨(R (R (R (R Z569 u10 10) u28 28) u44 44) u140 140),Z4012,(R (R (R (R Z569 u10 10) u28 28) u44 44) u140 140),(R (R (R (R Z569 u10 10) u28 28) u44 44) u140 140)⟩,Z1184,Z2029,(R (R Z2831 u39 39) u56 56)⟩,⟨⟨Z776,Z4146,Z776,Z776⟩,Z1385,(R u37 Z2278 37),(R u121 Z3149 121)⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3472,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,Z926,Z1585,(R u57 Z2493 57)⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z3765,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,Z1076,Z1818,(R (R Z2694 u120 120) u124 124)⟩,⟨⟨Z591,Z4034,Z591,Z591⟩,(R Z1231 u120 120),(R u121 Z2096 121),(R u57 Z2927 57)⟩,⟨(R u78 Z800 78),Z1434,Z2335,Z3211⟩⟩,⟨⟨⟨Z183,Z3546,Z183,Z183⟩,(R Z967 u67 67),Z1609,Z2560⟩,⟨⟨(R u74 Z481 74),Z3943,(R u74 Z481 74),(R u74 Z481 74)⟩,Z1106,(R u37 Z1875 37),(R u101 Z2738 101)⟩,⟨⟨(R u78 (R u74 Z689 74) 78),Z4059,(R u78 (R u74 Z689 74) 78),(R u78 (R u74 Z689 74) 78)⟩,(R u121 Z1271 121),Z2185,(R u60 (R u57 Z3001 57) 60)⟩,⟨(R u65 Z849 65),Z1487,Z2369,Z3258⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3633,(R u7 Z304 7),(R u7 Z304 7)⟩,Z999,Z1657,Z2606⟩,⟨⟨Z512,Z3991,Z512,Z512⟩,(R u7 Z1148 7),(R u37 Z1913 37),Z2786⟩,⟨⟨(R u71 Z733 71),Z4108,(R u71 Z733 71),(R u71 Z733 71)⟩,(R (R Z1336 u94 94) u122 122),Z2222,(R u57 Z3106 57)⟩,⟨Z879,Z1518,(R Z2404 u39 39),Z3319⟩⟩⟩,⟨⟨⟨⟨Z35,Z3424,Z35,Z35⟩,Z907,Z1569,(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨(R u71 Z365 71),Z3701,(R u71 Z365 71),(R u71 Z365 71)⟩,(R Z1046 u5 5),(R Z1760 u97 97),Z2651⟩,⟨⟨(R u74 Z573 74),Z4017,(R u74 Z573 74),(R u74 Z573 74)⟩,Z1196,Z2050,(R (R Z2853 u103 103) u120 120)⟩,⟨⟨(R Z780 u14 14),Z4151,(R Z780 u14 14),(R Z780 u14 14)⟩,Z1390,(R u101 Z2304 101),Z3178⟩⟩,⟨⟨⟨Z155,Z3491,Z155,Z155⟩,(R Z938 u3 3),Z1590,(R u57 Z2506 57)⟩,⟨⟨(R u65 Z428 65),Z3816,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1083,Z1831,(R u37 Z2703 37)⟩,⟨⟨(R (R Z623 u5 5) u14 14),Z4042,(R (R Z623 u5 5) u14 14),(R (R Z623 u5 5) u14 14)⟩,(R u57 Z1239 57),(R u121 Z2109 121),(R u121 Z2936 121)⟩,⟨Z804,(R Z1445 u124 124),Z2346,Z3231⟩⟩,⟨⟨⟨Z187,Z3551,Z187,Z187⟩,Z971,(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R u78 (R u74 Z485 74) 78),Z3952,(R u78 (R u74 Z485 74) 78),(R u78 (R u74 Z485 74) 78)⟩,Z1121,(R u101 Z1891 101),Z2753⟩,⟨⟨(R (R u78 Z702 78) u94 94),Z4064,(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,(R u121 Z1279 121),(R (R Z2194 u44 44) u171 171),(R u57 Z3011 57)⟩,⟨Z859,(R Z1496 u94 94),(R u78 Z2373 78),Z3262⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3641,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1004,Z1724,(R Z2615 u179 179)⟩,⟨⟨Z522,(R (R Z3995 u56 56) u120 120),Z522,Z522⟩,(R u71 Z1161 71),(R u101 Z1933 101),Z2798⟩,⟨⟨(R u71 Z742 71),Z4113,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1355,Z2254,(R u57 Z3116 57)⟩,⟨Z883,(R Z1525 u14 14),Z2411,Z3323⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3441,(R u1 Z41 1),(R u1 Z41 1)⟩,Z911,Z1577,Z2482⟩,⟨⟨(R u71 Z369 71),Z3745,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1054,Z1773,(R u60 Z2661 60)⟩,⟨⟨Z577,Z4025,Z577,Z577⟩,Z1209,Z2064,(R u57 Z2919 57)⟩,⟨⟨Z790,Z4156,Z790,Z790⟩,Z1421,(R u101 Z2313 101),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩⟩,⟨⟨⟨Z159,Z3501,Z159,Z159⟩,Z947,Z1595,(R u121 Z2523 121)⟩,⟨⟨(R u74 Z470 74),Z3824,(R u74 Z470 74),(R u74 Z470 74)⟩,Z1091,(R (R Z1843 u44 44) u164 164),(R u37 Z2714 37)⟩,⟨⟨Z641,(R (R Z4046 u56 56) u120 120),Z641,Z641⟩,(R u57 Z1248 57),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z2940 121)⟩,⟨(R u1 Z821 1),Z1451,Z2358,(R (R Z3235 u64 64) u191 191)⟩⟩,⟨⟨⟨Z247,Z3602,Z247,Z247⟩,Z982,Z1641,(R Z2588 u122 122)⟩,⟨⟨Z494,Z3958,Z494,Z494⟩,(R Z1127 u94 94),Z1905,Z2770⟩,⟨⟨(R u7 Z713 7),Z4072,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1293,Z2203,(R u57 Z3015 57)⟩,⟨Z868,Z1502,Z2382,Z3300⟩⟩,⟨⟨⟨Z334,Z3647,Z334,Z334⟩,Z1014,Z1729,Z2626⟩,⟨⟨Z529,Z4000,Z529,Z529⟩,(R u71 Z1169 71),(R u101 Z1938 101),(R Z2803 u120 120)⟩,⟨⟨(R u71 Z749 71),Z4135,(R u71 Z749 71),(R u71 Z749 71)⟩,(R (R Z1364 u28 28) u155 155),Z2262,(R u57 Z3124 57)⟩,⟨Z891,Z1555,Z2421,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3380,(R u1 Z6 1),(R u1 Z6 1)⟩,Z899,Z1560,(R Z2434 u103 103)⟩,⟨⟨(R u7 Z340 7),Z3666,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1021,Z1749,Z2643⟩,⟨⟨(R Z541 u67 67),Z4009,(R Z541 u67 67),(R Z541 u67 67)⟩,Z1177,Z2011,Z2824⟩,⟨⟨Z765,Z4142,Z765,Z765⟩,Z1374,(R Z2274 u124 124),(R u121 Z3142 121)⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3469,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,Z921,Z1582,Z2487⟩,⟨⟨(R u1 Z401 1),Z3755,(R u1 Z401 1),(R u1 Z401 1)⟩,(R Z1072 u69 69),(R (R (R Z1813 u67 67) u97 97) u103 103),Z2677⟩,⟨⟨(R u74 Z586 74),(R (R Z4030 u56 56) u120 120),(R u74 Z586 74),(R u74 Z586 74)⟩,Z1222,(R u57 Z2080 57),(R u57 Z2924 57)⟩,⟨⟨(R u78 Z797 78),(R (R Z4163 u56 56) u120 120),(R u78 Z797 78),(R u78 Z797 78)⟩,Z1428,Z2329,(R (R Z3207 u94 94) u122 122)⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3522,(R Z164 u3 3),(R Z164 u3 3)⟩,Z961,Z1605,Z2541⟩,⟨⟨(R u78 (R u74 Z478 74) 78),Z3940,(R u78 (R u74 Z478 74) 78),(R u78 (R u74 Z478 74) 78)⟩,(R Z1101 u150 150),Z1861,(R u101 Z2732 101)⟩,⟨⟨(R u78 Z682 78),Z4056,(R u78 Z682 78),(R u78 Z682 78)⟩,(R u121 Z1265 121),(R u74 Z2161 74),(R (R u121 Z2945 121) u122 122)⟩,⟨(R u65 Z843 65),(R Z1471 u157 157),Z2366,Z3247⟩⟩,⟨⟨⟨(R u78 Z288 78),Z3611,(R u78 Z288 78),(R u78 Z288 78)⟩,(R (R Z995 u28 28) u148 148),(R Z1654 u94 94),(R Z2593 u122 122)⟩,⟨⟨Z503,Z3984,Z503,Z503⟩,(R u7 Z1139 7),(R u37 Z1910 37),(R Z2776 u56 56)⟩,⟨⟨(R u7 Z723 7),Z4078,(R u7 Z723 7),(R u7 Z723 7)⟩,(R (R (R (R Z1314 u10 10) u28 28) u58 58) u154 154),Z2219,(R u121 Z3040 121)⟩,⟨Z876,Z1511,Z2389,(R (R Z3316 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3386,(R u65 Z22 65),(R u65 Z22 65)⟩,Z904,Z1565,Z2450⟩,⟨⟨(R u7 Z344 7),Z3690,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1028,Z1754,Z2647⟩,⟨⟨(R (R (R (R Z570 u10 10) u28 28) u44 44) u140 140),(R (R Z4013 u56 56) u120 120),(R (R (R (R Z570 u10 10) u28 28) u44 44) u140 140),(R (R (R (R Z570 u10 10) u28 28) u44 44) u140 140)⟩,Z1187,(R (R Z2034 u39 39) u56 56),Z2843⟩,⟨⟨Z777,Z4147,Z777,Z777⟩,Z1386,(R u37 Z2281 37),(R u121 Z3150 121)⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3475,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,Z928,Z1586,(R u57 Z2497 57)⟩,⟨⟨(R u74 (R u65 Z421 65) 74),Z3767,(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,Z1077,Z1819,(R (R Z2698 u120 120) u124 124)⟩,⟨⟨Z597,Z4035,Z597,Z597⟩,(R Z1233 u120 120),(R u121 Z2100 121),(R u57 Z2928 57)⟩,⟨Z801,Z1437,Z2340,Z3225⟩⟩,⟨⟨⟨Z184,Z3547,Z184,Z184⟩,(R Z968 u67 67),Z1614,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨(R u74 Z482 74),Z3944,(R u74 Z482 74),(R u74 Z482 74)⟩,Z1108,(R u37 Z1876 37),(R u101 Z2740 101)⟩,⟨⟨(R u78 (R u74 Z691 74) 78),Z4060,(R u78 (R u74 Z691 74) 78),(R u78 (R u74 Z691 74) 78)⟩,(R u121 Z1274 121),Z2188,(R u60 (R u57 Z3002 57) 60)⟩,⟨(R u65 Z851 65),Z1489,(R u78 Z2370 78),Z3259⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3635,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1001,(R Z1658 u94 94),Z2607⟩,⟨⟨(R Z514 u3 3),Z3992,(R Z514 u3 3),(R Z514 u3 3)⟩,(R u7 Z1149 7),(R u37 Z1914 37),Z2788⟩,⟨⟨(R u71 Z736 71),Z4109,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1341,Z2250,(R u57 Z3110 57)⟩,⟨Z880,(R Z1521 u14 14),(R Z2406 u39 39),Z3320⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3425,(R u1 Z36 1),(R u1 Z36 1)⟩,Z908,Z1571,(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨(R u71 Z366 71),Z3703,(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1047 u5 5),(R Z1761 u97 97),(R u60 Z2655 60)⟩,⟨⟨(R u74 Z574 74),Z4018,(R u74 Z574 74),(R u74 Z574 74)⟩,Z1199,Z2052,(R (R Z2855 u103 103) u120 120)⟩,⟨⟨(R Z782 u14 14),Z4152,(R Z782 u14 14),(R Z782 u14 14)⟩,Z1391,(R u101 Z2307 101),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩⟩,⟨⟨⟨Z156,Z3495,Z156,Z156⟩,(R Z940 u3 3),Z1591,(R Z2511 u33 33)⟩,⟨⟨(R u65 Z431 65),Z3820,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1087,Z1837,(R u37 Z2706 37)⟩,⟨⟨(R u78 Z628 78),Z4043,(R u78 Z628 78),(R u78 Z628 78)⟩,(R u57 Z1242 57),(R Z2112 u97 97),(R u121 Z2937 121)⟩,⟨Z811,(R Z1446 u124 124),(R Z2353 u14 14),(R (R Z3232 u64 64) u191 191)⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3598,(R Z189 u67 67),(R Z189 u67 67)⟩,Z973,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2568⟩,⟨⟨(R u74 Z486 74),Z3953,(R u74 Z486 74),(R u74 Z486 74)⟩,(R Z1123 u94 94),(R u101 Z1892 101),Z2758⟩,⟨⟨Z705,Z4067,Z705,Z705⟩,(R u121 Z1280 121),(R (R Z2195 u44 44) u171 171),(R u57 Z3012 57)⟩,⟨Z864,(R Z1497 u94 94),(R u78 Z2374 78),Z3263⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3642,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1005,Z1726,(R Z2616 u179 179)⟩,⟨⟨Z523,Z3997,Z523,Z523⟩,(R u71 Z1163 71),(R u101 Z1934 101),Z2799⟩,⟨⟨(R u71 Z745 71),Z4132,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1358,Z2256,(R u57 Z3117 57)⟩,⟨Z884,(R Z1526 u14 14),Z2414,Z3324⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3443,(R u1 Z45 1),(R u1 Z45 1)⟩,Z913,Z1578,Z2483⟩,⟨⟨(R u71 Z370 71),Z3746,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1056,(R (R (R Z1787 u3 3) u33 33) u39 39),(R u60 Z2662 60)⟩,⟨⟨Z579,Z4026,Z579,Z579⟩,Z1210,(R u57 Z2067 57),(R u57 Z2920 57)⟩,⟨⟨Z791,Z4157,Z791,Z791⟩,Z1422,(R u101 Z2317 101),Z3186⟩⟩,⟨⟨⟨Z160,Z3503,Z160,Z160⟩,Z948,Z1597,(R u121 Z2525 121)⟩,⟨⟨(R u78 (R u74 Z472 74) 78),Z3825,(R u78 (R u74 Z472 74) 78),(R u78 (R u74 Z472 74) 78)⟩,Z1094,(R (R Z1844 u44 44) u164 164),(R u37 Z2716 37)⟩,⟨⟨Z644,Z4048,Z644,Z644⟩,(R u57 Z1250 57),(R (R (R (R Z2140 u10 10) u44 44) u58 58) u170 170),(R u121 Z2941 121)⟩,⟨(R u1 Z823 1),Z1452,(R u78 Z2359 78),(R (R Z3236 u64 64) u191 191)⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u14 14),Z3604,(R (R Z269 u5 5) u14 14),(R (R Z269 u5 5) u14 14)⟩,Z989,Z1650,(R Z2589 u122 122)⟩,⟨⟨Z496,Z3980,Z496,Z496⟩,(R Z1128 u94 94),(R u37 Z1906 37),Z2771⟩,⟨⟨(R u7 Z714 7),Z4073,(R u7 Z714 7),(R u7 Z714 7)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2207,(R u121 Z3036 121)⟩,⟨Z869,Z1504,Z2383,Z3306⟩⟩,⟨⟨⟨(R u7 Z335 7),Z3651,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1017,Z1730,Z2627⟩,⟨⟨Z531,Z4001,Z531,Z531⟩,(R u71 Z1171 71),(R u101 Z1939 101),(R Z2805 u120 120)⟩,⟨⟨(R u71 Z751 71),(R (R Z4136 u56 56) u120 120),(R u71 Z751 71),(R u71 Z751 71)⟩,(R (R Z1365 u28 28) u155 155),Z2264,(R u121 Z3132 121)⟩,⟨Z892,Z1556,Z2427,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3382,(R u1 Z15 1),(R u1 Z15 1)⟩,Z901,Z1562,Z2435⟩,⟨⟨(R u7 Z341 7),Z3668,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1022,Z1750,Z2644⟩,⟨⟨Z546,Z4010,Z546,Z546⟩,Z1182,Z2022,(R (R Z2829 u39 39) u56 56)⟩,⟨⟨Z768,(R (R Z4143 u56 56) u120 120),Z768,Z768⟩,Z1378,(R Z2275 u124 124),(R u121 Z3143 121)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3470,(R u65 Z67 65),(R u65 Z67 65)⟩,Z922,Z1583,Z2488⟩,⟨⟨(R (R Z410 u10 10) u137 137),Z3756,(R (R Z410 u10 10) u137 137),(R (R Z410 u10 10) u137 137)⟩,(R Z1073 u69 69),(R (R (R Z1814 u67 67) u97 97) u103 103),Z2683⟩,⟨⟨(R u74 Z587 74),Z4032,(R u74 Z587 74),(R u74 Z587 74)⟩,Z1225,(R Z2086 u33 33),(R u57 Z2925 57)⟩,⟨⟨(R u78 Z798 78),(R (R Z4164 u56 56) u120 120),(R u78 Z798 78),(R u78 Z798 78)⟩,Z1431,Z2330,(R (R Z3209 u94 94) u122 122)⟩⟩,⟨⟨⟨Z179,Z3524,Z179,Z179⟩,(R Z964 u67 67),Z1606,Z2548⟩,⟨⟨(R u78 (R u74 Z479 74) 78),Z3941,(R u78 (R u74 Z479 74) 78),(R u78 (R u74 Z479 74) 78)⟩,Z1103,Z1868,(R u101 Z2734 101)⟩,⟨⟨(R u78 (R u74 Z683 74) 78),Z4057,(R u78 (R u74 Z683 74) 78),(R u78 (R u74 Z683 74) 78)⟩,(R u121 Z1268 121),(R Z2164 u122 122),Z2999⟩,⟨(R u65 Z845 65),(R Z1472 u157 157),Z2367,Z3253⟩⟩,⟨⟨⟨(R u78 Z290 78),Z3613,(R u78 Z290 78),(R u78 Z290 78)⟩,(R (R Z996 u28 28) u148 148),(R Z1655 u94 94),Z2594⟩,⟨⟨Z505,Z3987,Z505,Z505⟩,(R u7 Z1145 7),(R u37 Z1911 37),(R Z2777 u56 56)⟩,⟨⟨(R u7 Z725 7),Z4105,(R u7 Z725 7),(R u7 Z725 7)⟩,(R u74 Z1317 74),Z2220,(R u121 Z3041 121)⟩,⟨Z877,Z1513,Z2392,Z3317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3388,(R u65 Z31 65),(R u65 Z31 65)⟩,Z905,Z1566,(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨(R u71 Z361 71),Z3691,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1034,Z1755,(R u60 Z2649 60)⟩,⟨⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z4015,(R (R (R Z571 u28 28) u44 44) u140 140),(R (R (R Z571 u28 28) u44 44) u140 140)⟩,Z1193,(R (R Z2035 u39 39) u56 56),Z2847⟩,⟨⟨Z778,Z4148,Z778,Z778⟩,Z1388,(R u37 Z2285 37),Z3158⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3488,(R u65 Z71 65),(R u65 Z71 65)⟩,Z932,Z1588,(R u57 Z2499 57)⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z3771,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,Z1078,Z1822,(R (R Z2699 u120 120) u124 124)⟩,⟨⟨Z599,Z4038,Z599,Z599⟩,(R Z1234 u120 120),(R u121 Z2102 121),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨Z802,(R Z1443 u124 124),Z2341,Z3226⟩⟩,⟨⟨⟨Z185,Z3548,Z185,Z185⟩,(R Z969 u67 67),(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R Z2563 u58 58) u178 178)⟩,⟨⟨(R u78 (R u74 Z483 74) 78),Z3945,(R u78 (R u74 Z483 74) 78),(R u78 (R u74 Z483 74) 78)⟩,Z1109,(R u37 Z1885 37),(R u101 Z2742 101)⟩,⟨⟨(R u78 Z693 78),(R (R Z4061 u56 56) u120 120),(R u78 Z693 78),(R u78 Z693 78)⟩,(R u121 Z1276 121),(R (R Z2191 u44 44) u171 171),(R u60 (R u57 Z3003 57) 60)⟩,⟨(R u65 Z853 65),(R Z1494 u94 94),(R u78 Z2371 78),Z3260⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3637,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1002,Z1712,Z2610⟩,⟨⟨(R Z515 u3 3),Z3993,(R Z515 u3 3),(R Z515 u3 3)⟩,(R Z1151 u151 151),(R Z1931 u166 166),Z2796⟩,⟨⟨(R u71 Z739 71),(R (R Z4110 u56 56) u120 120),(R u71 Z739 71),(R u71 Z739 71)⟩,Z1352,Z2251,(R u57 Z3111 57)⟩,⟨Z881,(R Z1523 u14 14),(R Z2408 u39 39),Z3321⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3427,(R u1 Z38 1),(R u1 Z38 1)⟩,Z909,Z1572,Z2465⟩,⟨⟨(R u71 Z367 71),Z3742,(R u71 Z367 71),(R u71 Z367 71)⟩,(R Z1049 u5 5),(R Z1762 u97 97),(R u60 Z2656 60)⟩,⟨⟨(R u74 Z575 74),Z4019,(R u74 Z575 74),(R u74 Z575 74)⟩,(R Z1205 u56 56),Z2055,(R (R Z2856 u103 103) u120 120)⟩,⟨⟨(R u78 Z787 78),Z4153,(R u78 Z787 78),(R u78 Z787 78)⟩,Z1392,(R u101 Z2310 101),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩⟩,⟨⟨⟨Z157,Z3498,Z157,Z157⟩,(R Z943 u3 3),Z1592,(R u121 Z2516 121)⟩,⟨⟨(R u78 (R u74 Z467 74) 78),Z3821,(R u78 (R u74 Z467 74) 78),(R u78 (R u74 Z467 74) 78)⟩,Z1089,(R (R Z1839 u44 44) u164 164),(R u37 Z2710 37)⟩,⟨⟨(R u78 Z631 78),Z4044,(R u78 Z631 78),(R u78 Z631 78)⟩,(R u57 Z1244 57),Z2117,(R u121 Z2938 121)⟩,⟨(R u1 Z814 1),Z1447,(R Z2354 u14 14),(R (R Z3233 u64 64) u191 191)⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3599,(R Z190 u67 67),(R Z190 u67 67)⟩,Z976,Z1637,Z2570⟩,⟨⟨(R u74 Z490 74),Z3954,(R u74 Z490 74),(R u74 Z490 74)⟩,(R Z1124 u94 94),(R u101 Z1901 101),Z2760⟩,⟨⟨(R u7 Z707 7),Z4070,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1282,Z2198,(R u57 Z3013 57)⟩,⟨Z865,(R Z1498 u94 94),(R u78 Z2375 78),Z3293⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3644,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1008,Z1727,(R Z2618 u179 179)⟩,⟨⟨Z525,Z3998,Z525,Z525⟩,(R u71 Z1165 71),(R u101 Z1936 101),(R Z2801 u120 120)⟩,⟨⟨(R u71 Z746 71),Z4133,(R u71 Z746 71),(R u71 Z746 71)⟩,(R (R Z1362 u28 28) u155 155),Z2258,(R u57 Z3118 57)⟩,⟨Z887,Z1553,Z2418,Z3325⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3445,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,Z917,Z1579,Z2484⟩,⟨⟨Z386,Z3749,Z386,Z386⟩,Z1058,(R (R (R Z1788 u3 3) u33 33) u39 39),Z2663⟩,⟨⟨Z581,Z4027,Z581,Z581⟩,Z1213,(R u57 Z2070 57),(R u57 Z2921 57)⟩,⟨⟨Z794,(R (R Z4158 u56 56) u120 120),Z794,Z794⟩,Z1423,(R u101 Z2320 101),Z3198⟩⟩,⟨⟨⟨Z161,Z3505,Z161,Z161⟩,Z952,Z1598,(R u121 Z2529 121)⟩,⟨⟨(R u78 (R u74 Z473 74) 78),Z3854,(R u78 (R u74 Z473 74) 78),(R u78 (R u74 Z473 74) 78)⟩,(R Z1098 u150 150),Z1846,(R u37 Z2719 37)⟩,⟨⟨(R Z651 u69 69),Z4049,(R Z651 u69 69),(R Z651 u69 69)⟩,(R u57 Z1251 57),(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170),(R u121 Z2942 121)⟩,⟨(R u1 Z825 1),Z1457,Z2361,(R Z3237 u191 191)⟩⟩,⟨⟨⟨(R u78 Z284 78),Z3606,(R u78 Z284 78),(R u78 Z284 78)⟩,(R (R Z991 u28 28) u148 148),Z1651,Z2590⟩,⟨⟨Z497,Z3981,Z497,Z497⟩,Z1129,(R u37 Z1907 37),Z2772⟩,⟨⟨(R u7 Z716 7),Z4074,(R u7 Z716 7),(R u7 Z716 7)⟩,(R (R (R (R Z1311 u10 10) u28 28) u58 58) u154 154),Z2211,(R u121 Z3037 121)⟩,⟨Z871,Z1505,Z2385,(R (R Z3311 u120 120) u124 124)⟩⟩,⟨⟨⟨(R u7 Z336 7),Z3661,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1018,Z1732,Z2639⟩,⟨⟨Z535,Z4002,Z535,Z535⟩,(R u71 Z1172 71),(R u101 Z1940 101),Z2806⟩,⟨⟨Z754,Z4138,Z754,Z754⟩,(R (R Z1366 u28 28) u155 155),Z2267,(R u121 Z3136 121)⟩,⟨Z894,Z1557,(R Z2430 u103 103),Z3352⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3384,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z902,Z1563,Z2437⟩,⟨⟨(R u7 Z342 7),Z3670,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1023,Z1751,Z2645⟩,⟨⟨Z551,Z4011,Z551,Z551⟩,Z1183,Z2026,(R (R Z2830 u39 39) u56 56)⟩,⟨⟨Z775,Z4145,Z775,Z775⟩,Z1384,Z2276,(R u121 Z3144 121)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3471,(R u65 Z68 65),(R u65 Z68 65)⟩,Z924,Z1584,(R u57 Z2490 57)⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z3757,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,(R Z1075 u69 69),(R (R (R Z1817 u67 67) u97 97) u103 103),Z2689⟩,⟨⟨(R u74 Z588 74),Z4033,(R u74 Z588 74),(R u74 Z588 74)⟩,(R Z1230 u120 120),(R u121 Z2093 121),(R u57 Z2926 57)⟩,⟨⟨(R u78 Z799 78),Z4167,(R u78 Z799 78),(R u78 Z799 78)⟩,Z1432,Z2332,(R (R Z3210 u94 94) u122 122)⟩⟩,⟨⟨⟨Z181,Z3545,Z181,Z181⟩,(R Z966 u67 67),Z1608,Z2551⟩,⟨⟨(R u74 Z480 74),Z3942,(R u74 Z480 74),(R u74 Z480 74)⟩,Z1105,Z1870,(R u101 Z2736 101)⟩,⟨⟨(R u78 (R u74 Z685 74) 78),Z4058,(R u78 (R u74 Z685 74) 78),(R u78 (R u74 Z685 74) 78)⟩,(R u121 Z1270 121),Z2170,(R u60 (R u57 Z3000 57) 60)⟩,⟨(R u65 Z847 65),(R Z1473 u157 157),(R u78 Z2368 78),Z3257⟩⟩,⟨⟨⟨(R u78 Z293 78),Z3632,(R u78 Z293 78),(R u78 Z293 78)⟩,Z998,(R Z1656 u94 94),Z2600⟩,⟨⟨Z509,Z3990,Z509,Z509⟩,(R u7 Z1146 7),(R u37 Z1912 37),Z2784⟩,⟨⟨(R Z728 u143 143),Z4106,(R Z728 u143 143),(R Z728 u143 143)⟩,(R u74 Z1322 74),Z2221,Z3105⟩,⟨Z878,Z1515,Z2401,Z3318⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3390,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z906,Z1568,(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨(R u71 Z364 71),Z3696,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1041,Z1758,Z2650⟩,⟨⟨(R (R (R (R Z572 u10 10) u28 28) u44 44) u140 140),Z4016,(R (R (R (R Z572 u10 10) u28 28) u44 44) u140 140),(R (R (R (R Z572 u10 10) u28 28) u44 44) u140 140)⟩,Z1194,Z2048,Z2850⟩,⟨⟨(R Z779 u14 14),(R (R Z4149 u56 56) u120 120),(R Z779 u14 14),(R Z779 u14 14)⟩,Z1389,(R u37 Z2291 37),Z3166⟩⟩,⟨⟨⟨Z141,Z3489,Z141,Z141⟩,Z935,Z1589,(R u57 Z2503 57)⟩,⟨⟨(R u65 Z424 65),Z3810,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1080,Z1825,Z2700⟩,⟨⟨(R (R Z621 u5 5) u14 14),Z4041,(R (R Z621 u5 5) u14 14),(R (R Z621 u5 5) u14 14)⟩,Z1235,(R u121 Z2106 121),(R u121 Z2935 121)⟩,⟨Z803,(R Z1444 u124 124),Z2343,Z3227⟩⟩,⟨⟨⟨Z186,Z3550,Z186,Z186⟩,Z970,(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R u78 (R u74 Z484 74) 78),Z3951,(R u78 (R u74 Z484 74) 78),(R u78 (R u74 Z484 74) 78)⟩,Z1112,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2748⟩,⟨⟨(R u78 (R u74 Z696 74) 78),Z4063,(R u78 (R u74 Z696 74) 78),(R u78 (R u74 Z696 74) 78)⟩,(R u121 Z1277 121),(R (R Z2193 u44 44) u171 171),(R u57 Z3010 57)⟩,⟨(R u65 Z856 65),(R Z1495 u94 94),Z2372,Z3261⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z3639,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,Z1003,Z1723,Z2613⟩,⟨⟨(R Z519 u3 3),Z3994,(R Z519 u3 3),(R Z519 u3 3)⟩,(R u71 Z1158 71),(R u101 Z1932 101),Z2797⟩,⟨⟨(R u71 Z740 71),Z4112,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1353,Z2253,(R u57 Z3112 57)⟩,⟨Z882,(R Z1524 u14 14),Z2409,Z3322⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3430,(R u1 Z39 1),(R u1 Z39 1)⟩,Z910,Z1574,Z2467⟩,⟨⟨(R u71 Z368 71),Z3743,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1051,Z1765,Z2657⟩,⟨⟨(R u74 Z576 74),Z4022,(R u74 Z576 74),(R u74 Z576 74)⟩,(R Z1206 u56 56),(R (R Z2058 u103 103) u120 120),(R (R Z2857 u103 103) u120 120)⟩,⟨⟨(R u78 Z788 78),(R (R Z4154 u56 56) u120 120),(R u78 Z788 78),(R u78 Z788 78)⟩,Z1393,(R u101 Z2311 101),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩⟩,⟨⟨⟨Z158,Z3500,Z158,Z158⟩,Z945,Z1594,(R u121 Z2519 121)⟩,⟨⟨(R u74 Z469 74),Z3823,(R u74 Z469 74),(R u74 Z469 74)⟩,Z1090,(R (R Z1842 u44 44) u164 164),(R u37 Z2712 37)⟩,⟨⟨(R u78 Z635 78),Z4045,(R u78 Z635 78),(R u78 Z635 78)⟩,(R u57 Z1245 57),Z2122,(R u121 Z2939 121)⟩,⟨(R u1 Z817 1),Z1448,Z2356,(R (R Z3234 u64 64) u191 191)⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3601,(R Z191 u67 67),(R Z191 u67 67)⟩,Z980,Z1639,Z2573⟩,⟨⟨Z493,(R (R Z3956 u56 56) u120 120),Z493,Z493⟩,(R Z1126 u94 94),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2762⟩,⟨⟨(R u7 Z710 7),Z4071,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1288,Z2201,(R u57 Z3014 57)⟩,⟨Z866,Z1501,Z2376,Z3294⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z3645,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,Z1011,Z1728,(R Z2619 u179 179)⟩,⟨⟨Z526,Z3999,Z526,Z526⟩,(R u71 Z1167 71),(R u101 Z1937 101),(R Z2802 u120 120)⟩,⟨⟨(R u71 Z748 71),Z4134,(R u71 Z748 71),(R u71 Z748 71)⟩,(R (R Z1363 u28 28) u155 155),Z2260,(R u57 Z3123 57)⟩,⟨Z889,Z1554,Z2420,Z3327⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3446,(R u65 Z64 65),(R u65 Z64 65)⟩,Z918,Z1580,Z2485⟩,⟨⟨Z387,Z3752,Z387,Z387⟩,Z1060,(R (R (R Z1791 u3 3) u33 33) u39 39),(R u60 Z2667 60)⟩,⟨⟨(R u74 Z583 74),Z4028,(R u74 Z583 74),(R u74 Z583 74)⟩,Z1219,(R u57 Z2074 57),(R u57 Z2922 57)⟩,⟨⟨(R u78 Z795 78),Z4160,(R u78 Z795 78),(R u78 Z795 78)⟩,Z1425,(R u101 Z2322 101),(R Z3205 u122 122)⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3506,(R Z162 u3 3),(R Z162 u3 3)⟩,Z954,Z1603,(R u121 Z2532 121)⟩,⟨⟨(R u74 Z476 74),Z3866,(R u74 Z476 74),(R u74 Z476 74)⟩,(R Z1099 u150 150),Z1852,(R Z2722 u181 181)⟩,⟨⟨(R u78 (R u74 Z679 74) 78),Z4050,(R u78 (R u74 Z679 74) 78),(R u78 (R u74 Z679 74) 78)⟩,(R u57 Z1253 57),(R (R (R (R Z2143 u10 10) u44 44) u58 58) u170 170),(R u121 Z2943 121)⟩,⟨(R Z833 u145 145),(R Z1469 u157 157),(R u78 Z2362 78),Z3244⟩⟩,⟨⟨⟨Z285,Z3608,Z285,Z285⟩,(R (R Z992 u28 28) u148 148),Z1652,(R Z2591 u122 122)⟩,⟨⟨Z499,Z3982,Z499,Z499⟩,(R u7 Z1135 7),(R u37 Z1908 37),Z2773⟩,⟨⟨(R u7 Z720 7),(R (R Z4075 u56 56) u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),Z2217,(R u121 Z3038 121)⟩,⟨Z873,Z1507,Z2386,(R (R Z3312 u120 120) u124 124)⟩⟩,⟨⟨⟨(R u7 Z338 7),Z3663,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1019,(R Z1734 u33 33),Z2641⟩,⟨⟨Z538,Z4005,Z538,Z538⟩,(R u71 Z1174 71),(R u101 Z1941 101),Z2817⟩,⟨⟨Z758,Z4139,Z758,Z758⟩,Z1372,(R Z2270 u124 124),(R u121 Z3137 121)⟩,⟨Z895,Z1558,(R Z2432 u103 103),Z3359⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458862 ok2458862)
