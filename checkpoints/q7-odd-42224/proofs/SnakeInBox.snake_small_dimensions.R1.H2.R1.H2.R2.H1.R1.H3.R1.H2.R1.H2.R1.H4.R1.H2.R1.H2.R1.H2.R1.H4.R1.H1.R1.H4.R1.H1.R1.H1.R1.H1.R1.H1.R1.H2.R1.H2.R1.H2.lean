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
private def s2478454 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3244397) (lf 155653) (lf 155653)) (lf 10847144907794660253730) (lf 141300197695649) (lf 1062975421309026468)) (node (node (lf 9731940489) (lf 1490998) (lf 9731940489) (lf 9731940489)) (lf 1062946280693907620) (lf 5436448837) (lf 59930162339885)) (node (lf 119309428007063) (lf 4026966066) (lf 9076798002144061571270) (lf 16577781975)) (node (lf 123708011454617) (lf 4362575925) (lf 69825498701855) (lf 3162371))) (node (node (node (lf 13221568645) (lf 109961363914776) (lf 13221568645) (lf 13221568645)) (lf 22542605918217) (lf 11953940561512800755716) (lf 131407143526567)) (node (node (lf 10403111059) (lf 125357211287616) (lf 10403111059) (lf 10403111059)) (lf 16040468655) (lf 15906480269) (lf 1957999)) (node (lf 6241624097) (lf 531458844581478422) (lf 1008925627905638600) (lf 16980599003)) (node (lf 15235080355) (lf 35738356211743) (lf 1144036915530088606) (lf 3260687))) (node (node (node (lf 9740205152083120300036) (lf 1376296) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 6789194545579406164104) (lf 179227241021511) (lf 7047258185)) (node (node (lf 47830433718291) (lf 1736788) (lf 47830433718291) (lf 47830433718291)) (lf 11215841098488869093392) (lf 6107619411) (lf 1007715)) (node (lf 10805829783) (lf 106115288719513) (lf 16846119067) (lf 140754468946156)) (node (lf 29140078338053) (lf 106115691405471) (lf 9445746397716005191840) (lf 3178801))) (node (node (node (lf 112159850864772) (lf 116560312827956) (lf 112159850864772) (lf 112159850864772)) (lf 102816082649251) (lf 128107132035269) (lf 8255299691)) (node (node (lf 118209782210711) (lf 138553766936676) (lf 118209782210711) (lf 118209782210711)) (lf 3959873587) (lf 121510330785989) (lf 1728691)) (node (lf 53330676293663) (lf 102816351084699) (lf 6241820749) (lf 140204578693311)) (node (lf 125906229469349) (lf 9371806279240076607646) (lf 1053968771944571042) (lf 3162443)))) (node (node (node (node (lf 1204357) (lf 3244399) (lf 1204357) (lf 1204357)) (lf 100617059377319) (lf 1153027620231119008) (lf 61029808365639)) (node (node (lf 11879587985) (lf 116560715481146) (lf 11879587985) (lf 11879587985)) (lf 1433647) (lf 7315497029) (lf 139104127639781)) (node (lf 1269787) (lf 12416622771) (lf 9076798002144061472918) (lf 2056315)) (node (lf 1335331) (lf 8389140541) (lf 12913153249393756520478) (lf 3252619))) (node (node (node (lf 1351813) (lf 138548666662936) (lf 1351813) (lf 1351813)) (lf 216195324652584968) (lf 112713432342661) (lf 9076870068535266394278)) (node (node (lf 14295441555) (lf 139650862661696) (lf 14295441555) (lf 14295441555)) (lf 12819226791) (lf 53331750363153) (lf 1648378493627318318)) (node (lf 50581561622540) (lf 135802505322663) (lf 6376104027) (lf 17114816699)) (node (lf 24741763391523) (lf 34638576148527) (lf 53332555735073) (lf 3227927))) (node (node (node (lf 92919001391241) (lf 100067101294636) (lf 92919001391241) (lf 92919001391241)) (lf 8560118009301034123400) (lf 15436677319) (lf 128108608659657)) (node (node (lf 30238650327059) (lf 125358687682646) (lf 30238650327059) (lf 30238650327059)) (lf 106114751783081) (lf 14295916691) (lf 811059)) (node (lf 12819095707) (lf 101716973658265) (lf 68725987057755) (lf 2089087)) (node (lf 88255274378863047984037892) (lf 140200686117047) (lf 1859683) (lf 3195197))) (node (node (node (lf 1433745) (lf 126455917625396) (lf 1433745) (lf 1433745)) (lf 1053944579064422562) (lf 7969930299079227113608) (lf 15906726059)) (node (node (lf 1253401) (lf 2064508) (lf 1253401) (lf 1253401)) (lf 3959840787) (lf 14832804037) (lf 974951)) (node (lf 4362346513) (lf 1126004372998013082) (lf 139103322218715) (lf 9445881521099733975230)) (node (lf 125905692565637) (lf 35738356162593) (lf 486445941139456068) (lf 3342667)))) (node (node (node (node (lf 1089541) (lf 3252619) (lf 1089541) (lf 1089541)) (lf 127005875298467) (lf 1613893) (lf 4353927054535982596134)) (node (node (lf 1204243) (lf 126456320278586) (lf 1204243) (lf 1204243)) (lf 7449485359) (lf 14027432133) (lf 139104127590573)) (node (lf 102815008776339) (lf 1499191) (lf 119311441764505) (lf 8389615675)) (node (lf 3422904355) (lf 8389107757) (lf 140202833862875) (lf 3350935))) (node (node (node (lf 22541666164741) (lf 102265856147496) (lf 22541666164741) (lf 22541666164741)) (lf 468400752277356552) (lf 125908377247941) (lf 9076870067985174806694)) (node (node (lf 14295670937) (lf 126457259802696) (lf 14295670937) (lf 14295670937)) (lf 1450033) (lf 123709085556881) (lf 139654017663206)) (node (lf 6375612447) (lf 9076653869361651925142) (lf 14967087323) (lf 68727664902236)) (node (lf 55528357404707) (lf 69823216705567) (lf 53332488618016) (lf 3244315))) (node (node (node (lf 756688309946753156) (lf 117659287601196) (lf 756688309946753156) (lf 756688309946753156)) (lf 58827831861283) (lf 40136939708425) (lf 128108541542600)) (node (node (lf 10256777031044749778962) (lf 139652339056726) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 106114751733905) (lf 981902380739747986) (lf 2023651)) (node (lf 14966841503) (lf 864792845361676440) (lf 8389369947) (lf 572024230805094462)) (node (lf 125905424130211) (lf 105015911309471) (lf 7181492323) (lf 3178821))) (node (node (node (lf 1140957193) (lf 102266795671606) (lf 1140957193) (lf 1140957193)) (lf 59926672416805) (lf 8560262142083443753096) (lf 15772442795)) (node (lf 17593863946248) (lf 12148170899) (lf 52232641372183) (lf 8523800663)) (node (lf 53328528744465) (lf 68723839311931) (lf 139103322218701) (lf 141304359002337)) (node (lf 30239321546787) (lf 292768064666468384) (lf 130307766132963) (lf 3342673)))) (node (node (node (node (lf 2483134469) (lf 98966247473176) (lf 2483134469) (lf 2483134469)) (lf 1035927981531660455) (lf 55530236715013) (lf 128108608643239)) (node (node (lf 1237139) (lf 109964048269376) (lf 1237139) (lf 1237139)) (lf 7449600047) (lf 15906480325) (lf 1135037413930598572)) (node (lf 119857371898002) (lf 279253416822489110) (lf 123709622493385) (lf 8255266875)) (node (lf 12013838499) (lf 35738356244527) (lf 140202699612375) (lf 3195149))) (node (node (node (lf 40134926016521) (lf 117659019165736) (lf 40134926016521) (lf 40134926016521)) (lf 97318121824393) (lf 1026937276964839556) (lf 57731273498665)) (node (node (lf 116560313335940) (lf 117661971955796) (lf 116560313335940) (lf 116560313335940)) (lf 35737416605737) (lf 1728595) (lf 1007735)) (node (lf 6375596055) (lf 106115288719541) (lf 14967070931) (lf 68726725247036)) (node (lf 55528357437477) (lf 96114251527134608856825886) (lf 141302345474265) (lf 3211559))) (node (node (node (lf 3020005381) (lf 100067638165556) (lf 3020005381) (lf 3020005381)) (lf 102816082665643) (lf 468414498119122952) (lf 1925227)) (node (node (lf 100615985504407) (lf 138553498501216) (lf 100615985504407) (lf 100615985504407)) (lf 3691421747) (lf 6174711890) (lf 2056403)) (node (lf 4362346527) (lf 4501284810151336230938) (lf 68725987057741) (lf 4686022498755334094910)) (node (lf 99517413531813) (lf 140200551833775) (lf 15369789603) (lf 3211591))) (node (node (node (lf 5435957257) (lf 117659958689846) (lf 5435957257) (lf 5435957257)) (lf 3984766962290204639244) (lf 1794253) (lf 59930565189677)) (node (lf 14563877015) (lf 12550824099) (lf 531476438915268630) (lf 7986667575)) (node (lf 123705863954585) (lf 4094124077) (lf 53332690034775) (lf 141304291885280)) (node (lf 56628540153895) (lf 141300197744825) (lf 125909316706469) (lf 3277151))))) (node (node (node (node (node (lf 286725) (lf 3309933) (lf 286725) (lf 286725)) (lf 96218610196643) (lf 141300197630113) (lf 1062977070777794724)) (node (node (lf 14026940557) (lf 138550679928886) (lf 14026940557) (lf 14026940557)) (lf 1062946280693907596) (lf 6241787981) (lf 68726792233005)) (node (lf 12416458905) (lf 3557179428) (lf 8191327264458147414166) (lf 16577781943)) (node (lf 123708011454609) (lf 68723839311925) (lf 69825364451415) (lf 3187075))) (node (node (node (lf 1155205) (lf 116558433779736) (lf 1155205) (lf 1155205)) (lf 26940786663433) (lf 11953940565911115702276) (lf 127008828350631)) (node (node (lf 12013756563) (lf 126456722931776) (lf 12013756563) (lf 12013756563)) (lf 11745452199) (lf 1712209) (lf 69826438324327)) (node (lf 32987496529932) (lf 105015642841255) (lf 1008925627905540248) (lf 16980598971)) (node (lf 15235113123) (lf 69823350956087) (lf 1843297) (lf 3293455))) (node (node (node (lf 92918464454789) (lf 138549740404776) (lf 92918464454789) (lf 92918464454789)) (lf 8560118009301034123428) (lf 179227241136199) (lf 7047258153)) (node (node (lf 30238650343447) (lf 138552693194836) (lf 30238650343447) (lf 30238650343447)) (lf 11215908654132681342992) (lf 5839151123) (lf 1007699)) (node (lf 12819112095) (lf 101717107875993) (lf 9224371956933029675162) (lf 140754468946140)) (node (lf 55528894341157) (lf 140200686117051) (lf 9445746397716005126304) (lf 3211569))) (node (node (node (lf 112161729912964) (lf 117659824472116) (lf 112161729912964) (lf 112161729912964)) (lf 129205167022243) (lf 128107668906181) (lf 7449960491)) (node (node (lf 819742003801809042) (lf 139653278580836) (lf 819742003801809042) (lf 819742003801809042)) (lf 3691405347) (lf 14832804051) (lf 1126035161941164210)) (node (lf 2214797329) (lf 855786745484361882) (lf 8389369941) (lf 140203773386943)) (node (lf 125905424130181) (lf 1581121) (lf 1876069) (lf 3195211)))) (node (node (node (node (lf 1335429) (lf 3285391) (lf 1335429) (lf 1335429)) (lf 127005338443943) (lf 1153027620231053472) (lf 61029808365607)) (node (node (lf 14027071633) (lf 117660227125306) (lf 14027071633) (lf 14027071633)) (lf 3288719403) (lf 7315628109) (lf 130307900350637)) (node (lf 3959644179) (lf 12148170917) (lf 9076798001593970114710) (lf 8523849851)) (node (lf 2617548835) (lf 4094074925) (lf 12913288357932669026334) (lf 3260675))) (node (node (node (lf 1613957) (lf 94569274638376) (lf 1613957) (lf 1613957)) (lf 468400752277372964) (lf 125908377215173) (lf 8781695141208057757862)) (node (node (lf 14295670931) (lf 117661166649416) (lf 14295670931) (lf 14295670931)) (lf 16040452263) (lf 1513254010118275088) (lf 1648386740300103726)) (node (lf 2214846491) (lf 135801968320663) (lf 6241869907) (lf 16846250171)) (node (lf 29139809902627) (lf 34638576148511) (lf 53332622934096) (lf 3277079))) (node (node (node (lf 110511187435657) (lf 102266124582956) (lf 110511187435657) (lf 110511187435657)) (lf 8560118009301034107016) (lf 15436792007) (lf 128108608659625)) (node (node (lf 47832446984211) (lf 126458199326806) (lf 47832446984211) (lf 47832446984211)) (lf 106114751766697) (lf 14698602707) (lf 679987)) (node (lf 14966579355) (lf 106115288604825) (lf 6510321755) (lf 69827243663423)) (node (lf 88255274414894044026257412) (lf 140200686117039) (lf 6913040483) (lf 3211583))) (node (node (node (lf 1433759) (lf 1474612) (lf 1433759) (lf 1433759)) (lf 1417261) (lf 8560226109437932765320) (lf 16040943843)) (node (node (lf 17593863946248) (lf 2080894) (lf 17593863946248) (lf 17593863946248)) (lf 12282405043) (lf 990910679573217476) (lf 974935)) (node (lf 6509830161) (lf 1126002723126591642) (lf 139103053766869) (lf 9445881521099197104318)) (node (lf 125906229436549) (lf 292768064666468384) (lf 486445941139456036) (lf 3178833)))) (node (node (node (node (lf 872488965) (lf 3187075) (lf 872488965) (lf 872488965)) (lf 127005875364007) (lf 55530505183301) (lf 4353900032388126785574)) (node (node (lf 1812127763) (lf 1523770) (lf 1812127763) (lf 1812127763)) (lf 4228243499) (lf 14832771277) (lf 130307497500845)) (node (lf 120409073901723) (lf 34638307680279) (lf 123709622509769) (lf 8523833451)) (node (lf 3615787041520735256611) (lf 95509714830349899919687724) (lf 140202833862871) (lf 3178761))) (node (node (node (lf 40134925950981) (lf 105564391079976) (lf 40134925950981) (lf 40134925950981)) (lf 97318121824421) (lf 125908377182341) (lf 1908841)) (node (node (lf 14295670917) (lf 1638472) (lf 14295670917) (lf 14295670917)) (lf 26941189365801) (lf 123709085524113) (lf 131407344877742)) (node (lf 2080595991) (lf 9076626847213796245654) (lf 14832853203) (lf 68727664902204)) (node (lf 55528894275619) (lf 69823216672815) (lf 141302345490653) (lf 3178789))) (node (node (node (lf 900812294115631236) (lf 123156845821996) (lf 900812294115631236) (lf 900812294115631236)) (lf 10994736874783114616866) (lf 44535120453641) (lf 128108541542568)) (node (node (lf 10256777044239291965458) (lf 125359358771296) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 797232803100295312) (lf 1744981) (lf 2023635)) (node (lf 8191210140627843104918) (lf 1531963) (lf 53332555767885) (lf 572024230804963390)) (node (lf 99517413499043) (lf 140200551866551) (lf 6913024035) (lf 3195205))) (node (node (node (lf 5435957261) (lf 105565330604086) (lf 5435957261) (lf 5435957261)) (lf 33538393350157) (lf 876621) (lf 9224444023324234498218)) (node (lf 2147688456) (lf 12550856883) (lf 531476438915366982) (lf 8523800631)) (node (lf 53330676293657) (lf 33539064504365) (lf 139103053717709) (lf 141304359002305)) (node (lf 56627600613411) (lf 35738289045536) (lf 128108474425541) (lf 3162463)))) (node (node (node (node (lf 4630814725) (lf 100065759117336) (lf 4630814725) (lf 4630814725)) (lf 1035927981531652258) (lf 55531042086981) (lf 131407277777063)) (node (node (lf 1269907) (lf 116561118134336) (lf 1269907) (lf 1269907)) (lf 11879702699) (lf 13758931085) (lf 1067481769849749676)) (node (lf 4093911067) (lf 531458844581576742) (lf 123709622493337) (lf 8255135803)) (node (lf 15235063971) (lf 35738356244511) (lf 140202699579551) (lf 3162383))) (node (node (node (lf 40134926082057) (lf 123156577386536) (lf 40134926082057) (lf 40134926082057)) (lf 128104984289447) (lf 1630279) (lf 7047274569)) (node (node (lf 1237015) (lf 123159530176596) (lf 1237015) (lf 1237015)) (lf 26941055115281) (lf 5839167571) (lf 974947)) (node (lf 6375858207) (lf 101717107974313) (lf 16846151899) (lf 139105067180253)) (node (lf 29139809902597) (lf 96114251522628260181950494) (lf 141302345474257) (lf 3309863))) (node (node (node (lf 5167751181) (lf 102266661453876) (lf 5167751181) (lf 5167751181)) (lf 102815948431523) (lf 468418346611163144) (lf 7449976939)) (node (node (lf 118208171548823) (lf 139653010145376) (lf 118208171548823) (lf 118208171548823)) (lf 3959857203) (lf 5704925252) (lf 2056371)) (node (lf 6509830175) (lf 4501284810151336165402) (lf 6510321741) (lf 141304358985967)) (node (lf 95119098552453) (lf 140200551833759) (lf 15772475619) (lf 3227975))) (node (node (node (lf 3288604689) (lf 123157516910646) (lf 3288604689) (lf 3288604689)) (lf 130304007577771) (lf 1925325) (lf 68726792478765)) (node (lf 88520954929289) (lf 12550824083) (lf 122610110881991) (lf 17114783975)) (node (lf 123708011454623) (lf 68723570860077) (lf 69825498701915) (lf 141304291885248)) (node (lf 56628540137507) (lf 141300197744817) (lf 1062977070778040516) (lf 3318163))))) (node (node (node (node (node (lf 286739) (lf 3342701) (lf 286739) (lf 286739)) (lf 100616656707747) (lf 869299194036617376) (lf 1892455)) (node (node (lf 10805715081) (lf 105565599039546) (lf 10805715081) (lf 10805715081)) (lf 1062944631225090188) (lf 7315529805) (lf 13429720636300764741676)) (node (lf 14564139161) (lf 32988906012708) (lf 9076798002144061571222) (lf 16577650871)) (node (lf 864779649745617040) (lf 4362575917) (lf 69825364451359) (lf 3195139))) (node (node (node (lf 11074117765) (lf 117657945423896) (lf 11074117765) (lf 11074117765)) (lf 26940786647049) (lf 117111747322053) (lf 131407143297191)) (node (node (lf 14161240211) (lf 1572928) (lf 14161240211) (lf 14161240211)) (lf 12819226795) (lf 53331750395977) (lf 69826438324271)) (node (lf 50579682574348) (lf 100617327796375) (lf 1008925627771322520) (lf 17114816747)) (node (lf 8338730055520019054755) (lf 69823350956079) (lf 53332690051153) (lf 3326223))) (node (node (node (lf 92919001325701) (lf 139649252048936) (lf 92919001325701) (lf 92919001325701)) (lf 8560081976655523119240) (lf 127008023060679) (lf 57731139051561)) (node (node (lf 47830836387863) (lf 139652204838996) (lf 47830836387863) (lf 47830836387863)) (lf 97318524526761) (lf 14430150867) (lf 1007667)) (node (lf 14966595743) (lf 106115288703145) (lf 1810525) (lf 139105000063196)) (node (lf 55528894275589) (lf 106115691372719) (lf 9445746397715736690848) (lf 3244337))) (node (node (node (lf 148437157003280) (lf 123157382692916) (lf 148437157003280) (lf 148437157003280)) (lf 837765199746654370) (lf 128107668971721) (lf 16040960235)) (node (node (lf 963857191877664914) (lf 1884262) (lf 963857191877664914) (lf 963857191877664914)) (lf 3691405331) (lf 14295916741) (lf 2023543)) (node (lf 4362346521) (lf 1126004372998078634) (lf 8389369933) (lf 9445881521099734106334)) (node (lf 99517413499013) (lf 35738356260913) (lf 59930162520101) (lf 3244363)))) (node (node (node (node (lf 1335443) (lf 3309935) (lf 1335443) (lf 1335443)) (lf 127005875314855) (lf 9445602264933327044768) (lf 61029808136231)) (node (node (lf 14027202705) (lf 123157785346106) (lf 14027202705) (lf 14027202705)) (lf 3288719399) (lf 6241755149) (lf 139104127639725)) (node (lf 6107389979) (lf 12416622757) (lf 123709622509781) (lf 8389615723)) (node (lf 3422855203) (lf 68723570810925) (lf 12913288357382577635358) (lf 3293443))) (node (node (node (lf 13221798021) (lf 98967321215016) (lf 13221798021) (lf 13221798021)) (lf 468396903785332744) (lf 117111478853765) (lf 9076843046387410583718)) (node (node (lf 12147957893) (lf 123158724870216) (lf 12147957893) (lf 12147957893)) (lf 16040583343) (lf 1513262256791060496) (lf 140203773485287)) (node (lf 2214846487) (lf 7010591510958326464662) (lf 6376087579) (lf 16846119099)) (node (lf 55528088969251) (lf 69823216705591) (lf 53332622934048) (lf 3326231))) (node (node (node (lf 110512261177481) (lf 105564659515436) (lf 110512261177481) (lf 110512261177481)) (lf 1400875) (lf 1646665) (lf 128108608430249)) (node (node (lf 47832447049751) (lf 1753174) (lf 47832447049751) (lf 47832447049751)) (lf 97318390276241) (lf 14430134419) (lf 549504032302579762)) (node (lf 12819095703) (lf 833265998702641304) (lf 68725718605909) (lf 69826438225983)) (node (lf 95119098552483) (lf 140200686117023) (lf 7181475939) (lf 3277119))) (node (node (node (lf 11678236816) (lf 138550545711156) (lf 11678236816) (lf 11678236816)) (lf 59926672416811) (lf 8560262138234951729288) (lf 16846282987)) (node (node (lf 2147688470) (lf 139654889193596) (lf 2147688470) (lf 2147688470)) (lf 12550840499) (lf 1761367) (lf 974903)) (node (lf 6510092321) (lf 35738222026805) (lf 123709890928845) (lf 9445881518900173848766)) (node (lf 8412490009117514285188) (lf 35738289143856) (lf 468429893160960036) (lf 3211601)))) (node (node (node (node (lf 2483101701) (lf 3219847) (lf 2483101701) (lf 2483101701)) (lf 819750800968704162) (lf 55531042054213) (lf 4353927054535982366758)) (node (node (lf 3422740499) (lf 138550948364346) (lf 3422740499) (lf 3422740499)) (lf 7449468971) (lf 15906513101) (lf 139104127393965)) (node (lf 120409073868947) (lf 30239992635415) (lf 123709622509721) (lf 8523833435)) (node (lf 11208532131) (lf 1564735) (lf 123710025162911) (lf 3211529))) (node (node (node (lf 22541666230281) (lf 109962437656616) (lf 22541666230281) (lf 22541666230281)) (lf 92919941079177) (lf 954875284611965060) (lf 7047274597)) (node (node (lf 98966248243332) (lf 138551887888456) (lf 98966248243332) (lf 98966248243332)) (lf 35737416622125) (lf 123159329734856) (lf 139654017663150)) (node (lf 6375596059) (lf 9076653869361651826838) (lf 16846135515) (lf 68727664771132)) (node (lf 29140078370853) (lf 69823216672799) (lf 123710025212065) (lf 3195173))) (node (node (node (lf 900812294652502148) (lf 1409068) (lf 900812294652502148) (lf 900812294652502148)) (lf 10994736881380318609451) (lf 44535120437257) (lf 128108541313192)) (node (node (lf 100615582834835) (lf 126458870415456) (lf 100615582834835) (lf 100615582834835)) (lf 864788446912512144) (lf 51132995625029) (lf 2023603)) (node (lf 1318945) (lf 67624193450011) (lf 68725987057749) (lf 572024230268092478)) (node (lf 125905692565667) (lf 140200551866543) (lf 15504023779) (lf 3227973))) (node (node (node (lf 2214731785) (lf 109963377180726) (lf 2214731785) (lf 2214731785)) (lf 59927477755949) (lf 876635) (lf 1941613)) (node (lf 10805780631) (lf 12282388643) (lf 531476438915366934) (lf 7986798679)) (node (lf 53330676293649) (lf 4094124085) (lf 1008927827197329612) (lf 141304358772929)) (node (lf 30239724216359) (lf 35738154827808) (lf 130307497681093) (lf 3211615)))) (node (node (node (node (lf 306264566675865605) (lf 102264782405656) (lf 306264566675865605) (lf 306264566675865605)) (lf 1384489) (lf 55531042021381) (lf 128108608413863)) (node (node (lf 1466515) (lf 117660629778496) (lf 1466515) (lf 1466515)) (lf 11879702695) (lf 15906611405) (lf 1135037413930401964)) (node (lf 6241394715) (lf 531458844581576726) (lf 119311307448473) (lf 17114833147)) (node (lf 11476983971) (lf 69823350956091) (lf 1008928926708973726) (lf 3211535))) (node (node (node (lf 9740061028098951421956) (lf 125355600674856) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 97318121808009) (lf 56630687899719) (lf 7047274537)) (node (node (lf 17044108140563) (lf 125358553464916) (lf 17044108140563) (lf 17044108140563)) (lf 35737416605713) (lf 6107603027) (lf 974931)) (node (lf 3468267126628559306774) (lf 101717107974297) (lf 14967070875) (lf 141304224653533)) (node (lf 55528894308389) (lf 106115691405495) (lf 9445746397716005191888) (lf 3195179))) (node (node (node (lf 9887797121270329483268) (lf 105565196386356) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 129204227498147) (lf 468418346611146760) (lf 7315742819)) (node (node (lf 118209782161559) (lf 126459138850916) (lf 118209782161559) (lf 118209782161559)) (lf 3557187619) (lf 6174711876) (lf 1859795)) (node (lf 35736342749209) (lf 4501275802401721630746) (lf 8389402717) (lf 141304358953151)) (node (lf 125905692598437) (lf 7084410014100092207262) (lf 15504007331) (lf 3260743))) (node (node (node (lf 5436088337) (lf 125356540198966) (lf 5436088337) (lf 5436088337)) (lf 130303739125925) (lf 1925339) (lf 68726792429645)) (node (lf 119307817394327) (lf 1482805) (lf 122610110881943) (lf 17114783959)) (node (lf 106113677861009) (lf 8389107771) (lf 69825498701911) (lf 141304291655872)) (node (lf 56628540203047) (lf 106115288670369) (lf 1062977070778040484) (lf 3342687))))) (node (node (node (node (node (lf 141839281831940) (lf 3211631) (lf 141839281831940) (lf 141839281831940)) (lf 127004935774371) (lf 1153027620231119024) (lf 61029942616135)) (node (node (lf 11879456905) (lf 109963645616186) (lf 11879456905) (lf 11879456905)) (lf 1062946280693858444) (lf 6241755205) (lf 13429788191944845393964)) (node (lf 7969822190145161576584) (lf 4026966052) (lf 9076770979996205891734) (lf 1144050110474928310)) (node (lf 1008911880453079184) (lf 68723839311917) (lf 69825364418591) (lf 3227907))) (node (node (node (lf 13221601413) (lf 1245208) (lf 13221601413) (lf 13221601413)) (lf 57727649128457) (lf 125907840344261) (lf 9076870068535266394310)) (node (node (lf 12147957907) (lf 138551351017536) (lf 12147957907) (lf 12147957907)) (lf 16040452267) (lf 53331750395921) (lf 69826438291503)) (node (lf 50581561671706) (lf 105015642742935) (lf 1794139) (lf 17114816731)) (node (lf 1351717) (lf 69823350956063) (lf 53332690051105) (lf 3211543))) (node (node (node (lf 110512261111941) (lf 98967589650476) (lf 110512261111941) (lf 110512261111941)) (lf 8560118005452542083208) (lf 14362935495) (lf 7047028777)) (node (node (lf 47832447000599) (lf 123159664394326) (lf 47832447000599) (lf 47832447000599)) (lf 106114751783085) (lf 14698586323) (lf 811091)) (node (lf 10671579287) (lf 106115288703129) (lf 53332555817045) (lf 140754468831452)) (node (lf 88253503491431971867082756) (lf 106115691372703) (lf 9445746396616225063072) (lf 3309873))) (node (node (node (lf 1302673) (lf 125356405981236) (lf 1302673) (lf 1302673)) (lf 1053937981860438178) (lf 8560262142083443769540) (lf 16846266603)) (node (node (lf 963870386419851410) (lf 138553901154406) (lf 963870386419851410) (lf 963870386419851410)) (lf 3959840803) (lf 121510599237829) (lf 1040503)) (node (lf 6509830169) (lf 1126004372998078618) (lf 123709890978005) (lf 9445881521099734106302)) (node (lf 125906229502117) (lf 35738356260897) (lf 59930162274341) (lf 3293515)))) (node (node (node (node (lf 10872832132) (lf 3342703) (lf 10872832132) (lf 10872832132)) (lf 100617059360931) (lf 1153027619828400288) (lf 4353927054535982596166)) (node (node (lf 7674638256168252833928) (lf 125356808634426) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 4228259887) (lf 3984911095072614285324) (lf 139104127590605)) (node (lf 10404369013426501148690) (lf 101167217918116) (lf 119311441764553) (lf 8389615707)) (node (lf 6644080675) (lf 8389107765) (lf 123710025195735) (lf 3326211))) (node (node (node (lf 1122313) (lf 100066832859176) (lf 1122313) (lf 1122313)) (lf 468400752277372936) (lf 125907571875973) (lf 9076870068535266164902)) (node (node (lf 14295441541) (lf 125357748158536) (lf 14295441541) (lf 14295441541)) (lf 8781505959783715651750) (lf 123709085556937) (lf 140203773452463)) (node (lf 4228128799) (lf 9076653869361651925158) (lf 4501428942933745877018) (lf 2072701)) (node (lf 29140078338083) (lf 69823216705583) (lf 53332622835744) (lf 3195163))) (node (node (node (lf 110512261243017) (lf 116559775957036) (lf 110512261243017) (lf 110512261243017)) (lf 32438613270563) (lf 44535120453701) (lf 128108474212521)) (node (node (lf 10256632915856673923090) (lf 138552827412566) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 106114751766673) (lf 14698569875) (lf 2056439)) (node (lf 14966579351) (lf 864792845495894168) (lf 6241869909) (lf 572024230805094494)) (node (lf 99517145063587) (lf 105015911309487) (lf 6778806307) (lf 3350935))) (node (node (node (lf 1187857) (lf 139650057355316) (lf 1187857) (lf 1187857)) (lf 33538393350181) (lf 8560262142083443769480) (lf 16040943787)) (node (lf 1677901832) (lf 12148170915) (lf 47834326425623) (lf 8523800679)) (node (lf 35736342700049) (lf 4362575931) (lf 139103322218709) (lf 9408965512754617893054)) (node (lf 1368103) (lf 35738289143840) (lf 486445941139210276) (lf 3244369)))) (node (node (node (node (lf 4630585349) (lf 92369177608216) (lf 4630585349) (lf 4630585349)) (lf 1035923583082487970) (lf 46734143692805) (lf 131407277777123)) (node (node (lf 369322658980085779) (lf 139650460008506) (lf 369322658980085779) (lf 369322658980085779)) (lf 7449468967) (lf 14832738501) (lf 1135037413930598604)) (node (lf 102265185853586) (lf 34638307581975) (lf 119311441666201) (lf 8523833403)) (node (lf 11476967587) (lf 35738356244535) (lf 140202833862815) (lf 3326217))) (node (node (node (lf 40133852274697) (lf 116559507521576) (lf 40133852274697) (lf 40133852274697)) (lf 128104447402149) (lf 1026932878649892996) (lf 57731273498697)) (node (node (lf 116558434287748) (lf 139651399532616) (lf 116558434287748) (lf 116558434287748)) (lf 35737416622121) (lf 123159329734800) (lf 139654017630382)) (node (lf 4228112407) (lf 9076653868811560468630) (lf 14832853147) (lf 563017030879117372)) (node (lf 24741763391493) (lf 96111964126363120197550110) (lf 123710025179297) (lf 3309861))) (node (node (node (lf 3020038157) (lf 138550008840236) (lf 3020038157) (lf 3020038157)) (lf 96218878664867) (lf 468418346611163204) (lf 128108407095464)) (node (node (lf 118207768879251) (lf 1835104) (lf 118207768879251) (lf 118207768879251)) (lf 1466419) (lf 50583239802948) (lf 2056419)) (node (lf 2214846489) (lf 4501284810151336230954) (lf 6510321749) (lf 572022031244836926)) (node (lf 125906229436579) (lf 140200551866527) (lf 15772459235) (lf 3342661))) (node (node (node (lf 3288473609) (lf 116560447045686) (lf 3288473609) (lf 3288473609)) (lf 3984766960640735870988) (lf 181426532859980) (lf 68726792478821)) (node (lf 12416393367) (lf 12282388627) (lf 531472590289027094) (lf 7986798647)) (node (lf 106113677910169) (lf 68723570860085) (lf 1826911) (lf 141304224555201)) (node (lf 56628003282983) (lf 106115691389105) (lf 130307497681061) (lf 3244383)))) (node (node (node (node (lf 1122437) (lf 105563317338136) (lf 1122437) (lf 1122437)) (lf 26940786663461) (lf 11953868503918762827780) (lf 131407143526599)) (node (node (lf 1728659) (lf 123158187999296) (lf 1728659) (lf 1728659)) (lf 12819243183) (lf 14832738445) (lf 1135037413527748780)) (node (lf 6241394701) (lf 531454995955236886) (lf 123709622395033) (lf 16980599019)) (node (lf 12013854883) (lf 35738356211759) (lf 1144037465621479582) (lf 3244303))) (node (node (node (lf 9740205143287027277828) (lf 126455112319016) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 128104984289445) (lf 179226167279687) (lf 57731273269289)) (node (node (lf 30238247673875) (lf 126458065109076) (lf 30238247673875) (lf 30238247673875)) (lf 35737416572945) (lf 5704933395) (lf 974899)) (node (lf 10805829787) (lf 106115288719529) (lf 14698569883) (lf 1153060609606910172)) (node (lf 55528088969221) (lf 106115691405487) (lf 8302034753247350751392) (lf 3309867))) (node (node (node (lf 112711552868493) (lf 109963242962996) (lf 112711552868493) (lf 112711552868493)) (lf 129205167038635) (lf 128106595147973) (lf 7449960547)) (node (node (lf 118209782145171) (lf 1867876) (lf 118209782145171) (lf 118209782145171)) (lf 3557187603) (lf 121510599237843) (lf 1859763)) (node (lf 53328528793625) (lf 4501284809600976371738) (lf 68725718556749) (lf 141304358887615)) (node (lf 99517145063557) (lf 9371810785588751483038) (lf 15772442787) (lf 3342663))) (node (node (node (lf 5436219409) (lf 126456051843126) (lf 5436219409) (lf 5436219409)) (lf 792728653582860428) (lf 15705260236) (lf 68726792429613)) (node (lf 119307280507017) (lf 32988906012708) (lf 118211661586583) (lf 17114783927)) (node (lf 123705863905425) (lf 35738221977645) (lf 53332690001951) (lf 141304157438144)) (node (lf 10846928735012546469922) (lf 141300197695665) (lf 1044961022799544484) (lf 3178861))))))
set_option maxRecDepth 524288 in
private def p2478454 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2bc625d84f695df19fc46f4a3b808e28ea576c6bf06012bae385873495d328041804ae7817615dc2824ae58cde099a571c1e30bf92b8612d81a495bf01341244579898215e42794add8e161d4a56dc8130f02001a3eac8110fa92b6606380ee95af1bec2ee86e2948b1b643a187410a6629124cec33f13392b5628385090996167a558cab106012b4e3888ad18aba1cd23f4c7e908ed2b3e16d836d06012b3616c831e95971b4c2754ac98ad6150a563c4a908b5264e19983310552264a482c37112092b16027846c958717442e989069583155426c4abf872e0faa55ec6c309b12aee06180bf0f112ae60de89a2956f0ddc4914ab5882a2a2a559c30315631b2c26c4aaf840a257a556c0c70df20c72555c43d0c252aa616782c700d92a9e0b385b0954b031c076479d8f3a0192551c2b907e92a8636c85c7092213aa54fc4ab00ca1fac409879a953b08341974a9b82da0fd248bc6db0d9e003404c891706660aa419842a185421ad254cc4bb09b1245619c8914952f1b6c54ac1e1068a0c3a549c49b0c012a4606f8332951f0dbc54647e58fca11da546c16507dd2a2e2e585e8951303742834a8782e603b2542c55714fd2a0e2f686c709b52a0620a897a94ff105426e4a7d81ba0cc253dc395065d29e60b38a77807603ca53ac0dd06860cc2539c64b0bf929c6316862705561ad2537c0fb048129b638e88ea94d703540074a2593ae1c7c36c8a2494d308141974a6788621802532c1b70461298e0fa83a9063509a6151819d04d1298601d80ee94bf10bc2ff4a5d8e6e296e36085ea94b30dcc5144a5784be0a12514c2db125924de2ea864b1451008613281e3048e17f42ff8499004210d20bcc179126d2956083801f13c5294e06e833294a31bdc0fc831a949f17ac3608732949b18e40fc822a949707e431f822c94930bcc1de8366948f0e3417f4a45893a19a423f4a438136290629b8118947f0d1c51ec2ed061d0eee03283bb0f9b1e8440587cc9477078c1234a39828a28de044806c946b07a40ea800e946710c42754a318baa10ac32485fe945f10c423f426583c610cc2ff420b8e3a175435686890c521d9c33985fd040e082c1e181dd04c928b606c806c9457131c2754a2983a217f2513c5d70bf52896487842509d5288e04482a100d91e0e3c187e108ed288606e84450a0d287e16d836d05fd28762e585ea943720543c24a19889619342234a1786ce14f43b74a158e161cca509c6650d6a0ab41538364942301dc03a83f2941f196c32f85e8941b052c29e859e941712ec27a475786021d5636584da8d731d5c35c875494131c5c1ab4a078d7e1b143a94a058de60eb418e4a038d461d3a500c6c50e6927be12c89ee93ff10ac2fd49fd8dae1d124fdc705066127e63b9895893ef111428549f58bb217f24f9c69508fd27c63f1847693df0f3c1b249ed8dfe0cc24f5c3d507ae01b24f4c77113cf164c37e876893cb0eb445449e385ea250a4f0c77d0e85277e1ca83a306ce2776391872911d90f061df83c093b715f43a949c5827e0d9c1b5814313890b16162806c93b30f4c19849d78e3e1c8423f49d585f6003a4e9c3cb079a01b24e8c249032a092a4e7c3bd0661273610283329397082403649c984b60a0242bc37f0706215a4e3c2fb05f2003a4e2c2a500d9270e0e88246938317542fd49bf83ce26f634885fc9377074c18749b98cea151439f49b78932125c39f49b5841a091a4d9c71d0e7d26c638285048fbb202c3ee49af8ece23aa4d6c4450e02141a4d5c7110e691896312876e93531b3c1b349a7885617fa4d2c20505ea0cca4d1c2d9060526861e486ff0ecd267e37682d906350f061e0806c933b08244c8c991078a266e36a8334933302a44cbc00f040a0bd41964995853e264e0a1806c93230f14196498f8a3a23024c6c2c900d9262e0e8800e9313073c187498787860d9a4c2c1071307147c46b498185de0c3a4bfc3c30ed125f62ec896c92f712ec26d49798dfa14123d7c8150f5d25de16581d9068a09024bac855059622924b9c6910e8125c62ab84dc8f7b20543de496f8b9618d42f6496d8152003a4b5c18111ad25a63b8889e92cf0d1c1a4883292cb1a2449f4963829604624b0c06508ee1e7440a87e292bf0cbc199814d01c925763a0895b8e861a3448749598e3a1d024abc4c50a0d2556055800e92a7155c0b685ac92a31c8c371494f8992003a4a6c2f105de003a4a5c57d0b5925260eb81eb001d251e05589458166003a4a1c2f7001d25062628504927f1a3c23f493d83f2184249dc4c50a0124e62b18734926f05fc036493580ca01043cd88130f2524ce37b86110d920c7a3d2c7df0f2301943c887a4926305dc0be806c925f15742d6492d836a0bfa495c1c305fd24a60ce821a924f05ec0c1806c924b06f417f492385b60c02490c567123f15b423f491d82e60fba48dc5cb123306e42f54917801e085c48ac09906651e2600380650f0a20543ce4787800e1e243c349138996142a488c2d90601243e2b5890d8ae611fa485c5690ae211fa1eec06700d20f72484c41b120f001c23b878710221f92482c7110e65240e392872708fd24060e781df001d23fe0cb800e91fb029c00748fb819a15fc1d088f989ea1b2c18e48f78a9615e42d648f5885613aa479c8df0c6a2392478c30f11df029c05681cf001d) (q (ReplayFast.packedGroup 6 0x2f7c3cd879d0f421e343e887eb0ff21eac5c98bb918221c643e94b938d9612ec25f80d3072e2e4a608cbdf09b62ee43e984ab084216bc2e6858d0d9a03041738786981f10844bd4bef89121372002cbd700092ee626c848709b500160028bab177100160028bb9914a0ba63bb88d6800b1b9c1d8871717be059c53b80ed01e600c45ca8005075e1d445df82950d4a2fbc1af86cb05ce0ba426c878f17712fbe5ef809301a61e9c3e9855312e212042d840058e2e1e74607878d0fb61e843d58bdf000a034c25d857d09e61b343a78609088100163ce8005097e2fbc26d86cd083617343e94c0f85ce0ba43c24c0d82421362086c4bd021a153c5fe852e981705741cd83ee98130adc1cc83ec980f2294602c77311d5300e34887448feb1fd42c443b18e2e2fb41d880ec9803057409c80ec97ff2b3c4354bfd897a14a426c4bfb8e922fe62d1877c97ef21ac5fac2db17e70dd41804bf1897612fc50dca1b01a50ec638b813907612fbe3cd879d0fa21e1425f84d909b6121c2104bed825e04c43a94beb8d2221524fec9fd0c012fa6350862897cf19d439f4be5873a1d4a5f1c21f0bd92f8605d80ec97bf12f42a384d897bb0ccc1fc833687630ec43a94bdb884e19242fd42d580d6019c16a4bd98e3e1a243a24bd7873a2a3a590cb21083d2f560f78bd381760cda5e8c3a5074e1e325e7c4ab0f061faa5e6c717073a2ed25e5c2eb045e07bc1998bc9817603ba5e3c6650d652f161548195042d2f0e2ab84d897830aa410b4bbf8e2e2ed25dec00d001602da5ddc1e7061d2ee62a987e8976f12a42528bac976b1bc44ed4bb38f1a1f6c2204bb18dee07e431c85cb0c252ebe322841515052eb62bd858112c12eae01a817101e52ea607980ed006a2aea5d3c24f0ba6064a5d2c031045909e625f80bf012d015e15d805704f12e8e38f8721127d2e8625f84d8973f1a54346847e973b1c5c3a8835f052a198c032880d0d512d763228b5c9737069c1874b998dba14025cbc05108d12e561d686f305c228145c9cb8f06352e463a187470e3e1c844f94b8f83ea07c455d4b8d957607d4159822e971707c40d4822c97131e942214b8786de0e144254b858de60c6a5c1c6fb0d5a189a5c0c8d30c8620ea3fec7910ff90b1616682c4879f0bcc12d81cd040a06943688333065e03641e7806d00920b3412042c7877a0d045c18405058e2aa406c8b8097070b2c1a5840497030bcc19683310d9e1c0c1b2825b042d2cd617d8b3508fd2dfe26484ea96fb140c282870108912dee2eb86e296f30b7416f878696ef1cb40898a4896cb08440074ac98e5a1fcc1b349f185e60f4c4d4c72906c9261e021808e902b1ca44c348138daa26a2408c5cf0d99202e39c87330aa2159438687e48ff70b6418e462b8c561b4431747f3822a003a105c64b04151f9e37c8b648f9f1c84564478f8f9e1e3a3d6c7cf0f591e5e3e7879688ef1fec23b40658ff60192003c7fb000d1e2e405878a8f5320443d447db90221f6a3e9c81513e11e1640a87848f9320543e947a3902a1f223ccc8150f311e6e409879a8f3f204c3f944778fce11da032c7a300c91e6e3cd80648f1b1e7c03240078f1a001a3c5c78b000d1e3e3c7800696130d0c584420b8df6082a47dc6f911f5285e3968a16923718e448d4aa18ada2a82564c4c71591295e3468a56943b18d450e49ef85e627ba502c2e114092d861e98b6093770bbc4dd4929854624a2572c2a715c92dd62e5861096e718ec4434b71957a1cd25b7c77516db164c2e04b6b871e2da62b18ae896cf1c04222862696cb12ec06384f4958b111456247a18f42019250dc00714361e9a5b1c77511ad2d8637f87290edd2d7e37388ea8f9b0b7c16e81bb0f0d0ede3e683b68f0b1e140034b5d882a11625adc1f904592d664208b578c86237a5aac71106ee1cca3bcc5a30ef126561bb8892811302244ca4b538bb206923ffc6c90bd51ece38587308f03037c19841c9800e07243c088130f651f8623b87e110261ffc34246258c4a0cda5a8c6c906052d3e12d8364969b1cac1b2425d84ba06925a5c6930d1611fa5a4c4b30b7d1f8e23b86a90fc620544034b47834e268a5a2c1cd001d2d0e38280e106612d0636d87688a6b14d42988768967f0e3c5744b3d8db60cba59dc0110f0d2ce606e8502966f0bcc59ac72b04be0d92599c1a705012cc60de88de965f1cac3328669165e1d9a0cfc19f0dc52cbe36a8364965b0ddc4924b2b878623aa2c1c5870b062582594c5ab089e13ca1f0c06900ce0f82588c77516212c9e4408b2585b22c4e1c783008a13151458945038a061b4c28447b5902a1ed2591c701088a1422590c7830fa12c7e1dc87cd8f9a01923d0c80b0f412c7618b84f686d313c4309436386d21b6c1b14b1b85b2294258cc5350a6e0d9a58bc6eb0dda21e258ac88d112e15f44454b13871e2ac2588c3c30815249616c8924961f1c444494b0d888a1402585c4bb09ad2c26198832f01b2272a583c209065d2c1601480b896071a843a84b018a6614c42804aff817613d21e2c3c7078a01b257ec2d912592bee57d86470c7620fa57dc8350c7a22c24c6c2d1131919b637f876b0ed21b6c336832f041a1aca1edc3d907b601b257cc0dd020d2bde356847e8edb0124047476b8eda1b3c3b54af388222bca57ac6ed11012bce39a86c309ad) (ReplayFast.packedGroup 6 0x18be380864d088a18ba6a5c69113f1310639386fd18812a4e2508a929303075c4c04d49836a20ba684cd09063d351e55e87309a8b06f416f83029a871c3433b87329a8319fc0e18d3f8ffe291a69ec4db0d8e17a269dc2d912570e2c495454b8a9615ec2d64c678b9a319a19ac34b05a20b241e2806d01b20cd24abc0dd0e0a14444ab4d398aba2cfa698c6fb1a6133fe2a88cfe9a6f0e3c1834d35838619fc52386c50e6534ce2a5857b0b5528b63818a2c95b7122456d87d1083d34c635783cb0ecd34be1c08d2d8aae2ac24dac343136934ae057800e9a5301dc1dd4d27868603640834d25851e16c42d6807f02761e32691c291051a1842690c2f51a3f01140074d1b837a346a68ec1b30f0d346e0e182c0828b0f2437f8409080e05145114d1982aa03b265fc5310a6a32fc3b24423802e108a64dc445193501d603c80750b5d345e63484f29a2b29440fc86c90c2134461cf83a10f221e6c3e08d110a9215643f482c11a271c3433d87329a231e6c3e087350e721c3438789610d060b02687c17307e9343635189609a1710f427c478983ea07c43c44d09844203ba683c6f7018e10f427b86cb063d341664b879c9a0719dc0d689069a03325c18f4cfd85b233f41f64cff8e1e1cd267ec31b043e0bfa67dc78d16f20c025a0c7ff05fd05160a08145168133b667685e88f4b10543d24cf9874a33de1d3896099eb0c1c3e6c7cd0601091e00f8029048d33ce0b3892e946b28d44254cf18f52033a677c50506660aa40a883de99db1b043984ceb83ca003a5a0cb41066133a61c383ec99cf0bd43818211066d33962ec85ff0bfa1a3c21a4ce3882a223a071c5070a02053c04c80e299c30e041f74cdf892e10e266ec0ad001d2b56281850715aa1b840a88b4299b707641874cc3998617ea669c71319a5336625d84f299af08bc017810699ab02540674cd38e2a2582668c0bb0a05333e2ed86e2999b1c543a74ccb818e2ab436584f4999308940794cc7887613e2662c6cb0d7a30f2661c02d08693306390856b0e852e465c8884a997f0f2c3594cbd815e25b2557c2ef06762aba65dc5d50c5932e605d857716f932de2b5847e996b0e84659c16107dd1e2e18f831b0f1604dc3d580d085570aa4155876699631af425d84bf0c2632be3c287d9087d32ae1518caa995b07141814b4f85f22d3a655c19d04cd32a60ec8a3c96a300a405b49cf85e6273a3d2c1bd16a21e92653c43f194b1f6c3f247a5837a17b20fbc6110c1e07dc3d24ae781da2b9c2d647a58f4a10fa651c14101c532860158436993f159c2c885c098f71b143a84a2d86820f141978331042628b233cc67918f53276175833d0665326e38280dd12ad326613181a4818b03140608788992f0b8c1728784992b164c49d4c938db21402648c1f9045d323e378857d0e9d323633f891899170aac10a4c898bd21b1c26b4c8782ca29da06fc0df099a26b2642c65f0d9930e63ba8c3887530eac1d4878c899f133c17886e29907158c5754c818e22155439a4c7d91be22cc63e88e498ff17544724c7d83ce312263dc5cd123131e6204840f059e274a63bc12d027216b2095c39b02560fba63ac03101dd31ce2ec800e98e30a5c148822a98df072c1164c6d83ce1802095c12b06b131ae14887e294c70b8453149f385c2030c4f94c698d8e184a633c7e50b9e1e1a621c593188531962aa8aea98c70adc1d283ec8f7b1ef43ce4c618e061774108862898bf0a644b04c5d883a06fc5414c5b86e20ddc42e4c5985c2294262bc71106fa24e262ac3ad0ea10d7e1d6835e98a701943e382c2900711dc4014c5180f603ca627c4bd09ad1a963528750989b0afc0b783f4989710145a18aa893db0f244f64c258b9e3092624c5d50c9217f2623c005108131161e489e69887144c2e04c4189961b8a4fbc70113ed299661f87870062299261fc1a903e208aa61ec31b171e0c7261dc16f0f1930e62c985c2986f10fc3094c358bb21802619c031037e08c2618c15d07dd001600288e89857059c0764b9d83ee18424f9c3ab0639015e37f82eb06720f2419740059182209c00288931856015c32187470e861c7c390893f927e237a3c7c2bb0461058e01a816301e5015e37383b10e2e1d1c3a186750e3e1c8449f88df021a27cc42a81b906f22ebc5418a1d0bd6015c20d841d0d921b1c2e687d30f1e1e7408583af173930be491886a985b1bac5054c2b94da1d0a614c4f501760cc2002c0051125309e1da83b30f3930960d685ea98470bac19c830e984305940764c1f806a05bc0794005800a209a60ec36f183705b41f74c19845600541174c17807608b260ac5470b5902f62e98612800b001405e8bab182502f605e8c128eef1dcc3bb88da92d325a44544c1391d609463b888d6844f120c24084dc817b02f435d86bd09b62ee41288c0702be1c641134c118e8a2e4e42a88118d22237a113c39b14da057c1f98a7701e6300411282270b5e1d1425586750fde17ac3ea842084a302f435e8bb90dd62f7c1288c068e3300c4079425182e629dc608879b0f421fac3fc84ab0b1a16ba05ecbdf1726057c53b80ed01e604dc09c80bd026600c42d785ad0aa612ac3f787ed0f0e1f4c173871904a20d7a3c7c7e90f061e3c3e882e7102210825c9cc0702e62e4c608c2b707320fca5c9c17301e600c453b8a8702e6))) (q (ReplayFast.packedGroup 6 0x164c72d89e707920f341e5887d10ee1e94493806d10ea12cc28985c4822f1afc5af81170e3a1ca45f988948a8712c424a849100da2704070861b066d045e3ba86ed0dd631143ba86ed0dd21b944d989a10b26279c3b283c9079a0f0c43f85d50d5a11fc2b484cb1882150c051c0a3022d26863ba86eb0dd21b9458b88cb079226846ae8af6936715c44d94c45910631144674b138d7e2c4c5af86ed0dd61ba472b86e51cc22354463887b11b20f243b9871d1cdf26843b486ad0b32371423f4e619cc21af45e14e619cd23982736ce6d11cd39865af8e610e3a23a2730ce61118139b669c88d49cd712ac2d54e619cc239a669c88d69cc3398417e86bf16620c0a730cb5f11d21bb437586e91cae1b947348e611ccd39a63b98e6511aa231c43d83c913421da4356859908fd399e53c88b29ccb15cc4d9c68f1365398e35689a09cc31bac3748e2d91ca175432489ff119a2594262856b1c59397e2ec86e28c0710c43498602885b10b400749d985e6276272dc7711cb52c362898b0c9cbb0f4c449836d15d9396e38e856f0e8539663b888e892bf08444af4e57914a1afc72ac381060130462f18c109ca70e0c1804e4f8e52393a728cb8908b127761c1836d1ba622544ee8e4f85e61b8a726c6e911c9392e32388b29c931bac4664e478d7e06f41814e459086391445a4145828a2682722c8e10f4a230a721c5310ec9390609b80f09c7f0a3c67d4e3d83de0e541964e3b872a279a71cc5b10a52163271bcd2507dd35962628e2c8853239c1c188a2808f011c2148d649ba7374c4414e35963211fa719c02b09d538c64c683fb01c20cb2650c4eb136e3282717c2b1049514ee29d86e29c5b143c47a4e2b91be38ac4594435804e2a4c21a4051810a0142715c7a5118138a65c988e8890716b424185ae9c4b0e747124e2785e60cca712c36d07dd388e1758a949c430e5c1f64a758e0a0bcc53a41c7800e1edc0e34e1f887a13ca70ec5650e71386e1ca8b4e9ac7358c1b34d95865e36541964e198afa282a6e0c1bd1b81385e36d8e15820a0c3a709c7230e89384625c84f49c1f15145754e0d8afa254a705c19d042938260b380f29c0f02ec27c4e058aba0e445754e03836a0c1a53ec70514f938061cb8c1c9bff0e0460d4dfd80fe25826fdc1bd15652e665cc86309bf30ae46874df783f20c626fac38f1aa137ce0ed8023050d37c63c28c27198937be277861296a32d446114ded882a17ba6f5c2bd1a2137a615e89609bcf05941fa4abf82ca2afa6f2c2e5017e0c7a5c2c2e11709378e1a289889bc30ab435b4ddf826e03b2683cd0711653776362831a86430ac40f7822a86330c8435f831881ef1c0c1088ce701ee0cba6edc8370c8622f26ecc4bb018e13da6ebc6c90d760c6a6eac4870fc5374e1c1887295c3081c5704dd1837a0c1a141c28304fe373e33a81a70bd52cc64208b3110d537364d1888094cf07543498a669b970b645564dc99082237c31c88e49b8f237c32288b29b8b1d0424e8742958f00e45634b85875a2e126e1c381060d37063ff8302812f030404b49a9878626a26dfc1c116f136f620a8d3c9b771d4c14c874e9b7305c401a80f09b6f01944064b4d8cd22d326dac7a10f56034a6d9c1bb03561e1a6d8c341066136be0e98cea9b03281c5284ae185f217740e68ae097d307bc5f44cbf82a2167a64cc727197d28863828a208d3f177c64c46998d3211ec34f4d1187ca3442658c6c7196134563788d80997f11f465f48f98df223e2665c6f91995339637b8d14821b1c6c0864aaf8016339251dc00d155d0f3e1a183ce804328ec0104a218a2e28825d3c37d15a52b261738ba684f30b9413c49178012245a105c77304152ad63968ac8864b1b5419246378c6e2ad26b7c64f1add35d637f8d7495131c145444c9985f232625edc5d517b52a465cf8854938b019c4e249698e0a2a423bbc77712d12e0e2ed8b829b5b0fb41fa839902ea1e326d5c19d042d341601a80311a0936a62b184d89b4f14c42d04da5818e30aa683c1f91a0d039e07381069b4710640e285ec9b4315541c18ae89ac70efc1b5819704cd2b2608a82fb001a002423e8ac91ac60daa6cfc3bf04cd367636885fc9b3708343818cba9b331a441434d97877a0bcc1974d958e0a0282653c57d0af6329a51dc64f1475364e2158a278c9e289a6c8c4330c0227f42eb890e9977192c65d4d8f8d121d02192c6e1064a142a6c6c3c5168601b26c5c2d10086092a6c4c00b003e091c015824b0bfe0a742ea821a9b0f17741038628895312a40ba85b09b0b12a42d74aab8c6e172c5554d8389521172209c4130832241a6c0c57d176a1b0c2794d7f866605341974d7d805610d26bdc70b0e9d35e617b80e49aef10442f44d7584120f641974d7385ea29a2634cc6909ed051e1068332814302840a34d718dde0e9435387509adf011c0f1824a9adb02ac480498985de26226b5c3950ea535a6391899a9acf1fac2554d65888a11b26b1c2a504cd14b6296810e9ac30ef42034d5f8b021d4a0a3c14701c935762c887270ed1356e17a82110665014e02981069ab309840d24d57803e041a6aac56315311e9632287a49aa70e3c1c088a69aa31c2c5684a9185ee2a424c5c1e31315266e1768366865b266c1964d4f887a1bc42be860f0d821d3a6a6c6e707461d4a09fc13f146d) (q (ReplayFast.packedGroup 6 0x137e3918d2f070231ac4f0856b0ae6137c4244c6b8e4620dc0b68dc3154606f44278a211179316e2a289e0988b28542a485590cb62382621c37f1c0530e6567883096df38944494b658b3e142a5afc00f15db1c0c6ad4ac18e062d94713485790ae21b41c3884694ab20b41c1884294431df44b949cd8efa1d024e1c41709ad26ce0b085ac92bf259446f491f8e461d02486c8391c1a20da470cdbb0fc61d3a424c76108fd206e1ce8c1c8ec31c7c66746e58bba26ca35ec00d12bd166e0d98784830302a405789e3139a003a023c6e911ca1bb44408e4916be011c0c0820d0b360f2419f832d01ba209a2cdc59b114a39745af40218dbe083401089e283030604420459b921a392406e8181167a21020c0cb5f0dd6011c3728e570b361dd40c083c9104e0d0435e88cc8303212472b8b5f0b361dd437680470dca2c5c40d88830b2614540c08b6f0a1221dc64f891e8d7b03744f38515138518be2b4847e8b371bb44408aed16be395c1e4890d10921bac3728c3901ba36c436d890d0dd6395c4248b5f07920d0461c86e501ba36c43708a2113ba264430d862f080a0ac419681ef0d7a392c2cd822b037a234c56088e08c3703742888a548b37395c5af890d0dd621241e4834118721b9406e8db10dc228847258991080a0ac419681ef0dbe277435e87610c5e08ac0d381b509b610442ff861b0ede166c620caa910a91d86288876098730e3c467484995da2d7c72b87730e3a1bb46208c43187225cc1c5884898870d043b14c419c922d7c72b87730e3a1bb402386e510360f247374c399c8e21f25e9c5450b591d8626280af0baa037428289e30dc61d84673896c97071a2c3004991868224c4109899090ff0d0c106887f13c60cca59ec343041a0cb2589cb8908b52bd610683349543083419a8248943310cc0f4c1e90c01277606e89ce937b07744de49c38db61b6419887610a0926ce108862c87b70f6c58449a1840a270a0c3c069030d2656025806c921b011c413487f8686083412340218c96008227fc0451aae0224105c0290481045e32d8c6a808f1b9408b804704161ba43768b5f0eea13fc051887f0b260f2419f87690ed61b6c392899489ff1bb4372811704162d7c023877501d224342c984ff110124363ba86e5121a2c5a4cacd750d65243610683c9067e13fc196832f0b2e35e227fc20d07920cfc59e876889fb18c450c862886ef279c466420b95da082c37684fe8417354c1888047022e1b9c07486e50e5e0ddc105877109fa279c1e987a5870226521bbc3811151011e08b8b5f0dd21bb4023837710fe0cfc73687638ee61c740a2437795da1b9408b8b5f0dd6011c57a820d07920cfc6cb832d065e02ec36d81450ee60ddc7188d1908090dde4678377111518be46183771111011e46b8aed0dd2011c1c088a284170bf436b86d90e3a1ca44ee862e808f1bb408b820b1ba60834023462f914e316c4424047808e18bc3768dd316be1af437287631582229a3b1c1731b420db455088948c5f226c1c188c284171bb410584ff870221ca105c04716be082c1e9890d022e03a439784fd09fe2d7c08b820d0dca1934222862f0c5a1d8c36e87a50a15243644d836d1111082e376888116be03a408b872f09fa011c105890d09fd26561ba888489ff03a408b8b5f0e5e13f44528117041a2d7c35e86e502e60db427f80ed01762adc26d8ce3110d13fe08b820d16be1b942ea8cbb11262adc27f8e4e921b045c10686e50c9a111431686df066e1e963d288a489fb1bac4d0889c84170e0444d4047808e393206fc6890c01028e37486eb1195011e3768e57008e220408b86bf0dca083419f8d97132a0c02023c6ed11021b9408b8b5f1cae392437680a311d20cfc10683c9065a0cbc36d8047098a1dcc4d987690b3213f44868ca08147131432585d504ca037c44187730e3a082c73286e308fe16643e789c70145037e10683c9067e278c19740a38ed205240514047841a131428780df088a1934280862d170616642ee800f008e11fa586c64b0baa099458649a18dd61ba43728b171196233c10689a0961b278c3714af791be19044594ab787a60bcc19b4aa187a60bcc5e980ec950f109423f49a18e3a0db444583d305e60d9c05083368f4b02ec5434543899a1b8a08bc8411cae1b94589811716be1dd42a186e90dda14243d283c9162e21fc43b85930ace247e48f87250d5a1d923d2c5090eea1b946ae8e4913ce1c9455b45439cae2d7c2a183c915e9150e72b8b13022e2d7c37487751c92279c3948aa11626395c5af87750a861e9472485930ed61abc715892718851e963ba86e51aba39242c989e70ed61c9423f86d90b261dd428689a10f4a1abc49349b38e4a398a2a1c1171626395c5af87750dda26cc39287270a861d841e483cd07962c5c23f806d124e268425888770a12170a2a1cb5f13661c9c39281171626150c2848ab7923e23022a1ce5716262d7c72489b30e4e1c9439486db0dda1ba408b86e51542150c4404aa1956e22422a1c7750b261dac35789271872150c23f49b38dda395c5af89b3079222024d9ce5716262d7c3ba89e71c911e9628085bd095e112208bcb131cae1b9408b8b5f0eea1ba437586ed0f4a220c47388cf0792164c4f38d5d0ed61b6439286af08fe249c4d08b0d1c8926862868aa08f4b1bb43ba871d1c92) (ReplayFast.packedGroup 6 0x33c1a1835d1a9e02ec06e80d501b203fc4c780f90e4636c42be88cb10c622ac31d816d0702197c54d82b107de1d3459d8bd100de0af403689ef10a12cee18381a7048207bc1028611001e174c59d4db19b6221a446583811ab613d26d8cc65162a13d436184c10ea61d3c6b8816d07020e9c35183f50b5e120c6fe4b15915605b41c08da119c60fbc1d28d1481f303e458a857d159e218a07cc0f91b621d4c1ce88871a16222a6d8c6c30e2e13d44454d4f91b6263c5f24a03874a01fc6698a0312c12f9646d80cf06ba353c2be834317ca232c43188ab0c7605b41c083ef072a1d3419681ef0c221b241804d4f86ba239446d80cf17ca14846328343015202bc6a78997872a265a6a7ca071ca934562418cd30f22152c3a786a30fd1319642f8863087a18ec0b68d4f0d461a9c68a85791b42120c67b4be58a2221840b683811c4a0fbc444839514e92f161c48c6493971d046e28b4d08fd236e697886a91a3151426c48c593960cb210bc39507dd03e6448871717c9033e07c80cf042e02c4462421781f2236c10b84df11a103e65e280cf01f202c444d40f9978a227c067855701f22a6444e40f98e0a03e25e0cbc119392f1646b8bc5019e36c405888369b632f140b68557042e252c41c4cf1887a3292650c6a3176d2f160678bc51941085e067835d042d328619e884f909e029c05680b1001e26ec650484f814e02b4058800f13760e144274ca195360ae442742178e0a0cf417580dd193a0cc41548217032a0c3a5e2c0cf06ba3834269833d05d62f1467180f90e0a1484465844d0c7a05b454d855715460fbc15f85ad10a21d3418781e703ee172c46440f9867a0bac18780f919412f1619e82eb061e029c05680f919aa1c1464e8bc506613356007838513762142650cc9d032a1ef2454c2f31c4e2f041984845894a16aa3d6c2a31b55033e06787ad10ba22a444f8df5114d1eb646b80cf1942354c66a884511da05b42ae8a9b0cbe1eb471b4cd599aa37d44214cd59a5e333c28e85111cea338c6fa857d1b6222d2667cdf5118532fe6788bd091471ea466748a180ea08c20ceccd30d99033e1ae831101d2067442e88a91066227c451863d114222742be84df1136147444c843d1a9e368427c84f30d4e1b0c2618bb5026e1e843d580ce9143227c1ae870501ba144428b889b089222646968557150a1e941c5897109b22acc45082f30e46213420884b9034e300c730850b0a6232fc724419d81f2067446b4c5f8702197c3d68c6319a90676475819d18be0bcc7374e5d979a216a62fc19d06ba397441f882d107224340b683810afa147457d88351b42353c67183ef11ee120c3518c5e9cbb06741ae8e5d0a3a2bec73a857d1cf60e9c1d28e7110d2217c6a7843d1b4205b435185790f22120c3f44e718afa39ec1d383811ce22a6a73dc57d176a345435c87130e2a05b47264e7590c62a7e0b683810cbe2a6c1f787ad153d36c66d08db09cbb39cc2be8e5d10c205b41c083f519c639c615f8db09cbb39d47398e5d194a39c473ccd2f10d139c63918e6d072a2a645a785451ce23922736c4bb0afa2ed435c87130e2a1a9c7368e4c9ceb39d4430884f02da39de1c08aa29ceb34bc4238c6b870a31aa739c8631a5e22e2726c3f30906393415b843d0fc539c636789e09cdf32ec5e688929cdb05840ba8e64997732ec4314e659772334a731c2bd07e939361f984830b5e0afc5e749cd8e462732489c7a917a10676288819d05e639720cec10506ba145c22485110e0a0ccc19882a9042e3974391800d0e0a06741ca83d11c9a096c489836a9cc31a4461a419d866e06741b24e5d9cb60e7442d8d2f1111396e0b68c1d07de395e3d2885a9227283448981189c9b306c1c08385108d392619b83650546085a1aec0f906b9386670c83891aa238664678e1911850d76715835c9c8b20e45e688309c570cf466ecaed0f79320e1c48c828f7b029c66e44df8aae2a621aec8a511ae137c43583811c5623aa129c6cd06b20d742e683990f7a094a715c3431c56391465d8d791c8f15f41068703176a1d3c1ca86a1065e1b7c27e4e458e0608341a182f31c4e0cbc07f839507da0ac41208e31834e0c1a53dc343041a1c0c027864d136a09240d382b105fe0fb416b8a7a9c570d0c106870301ba0ccc6e9c2d7060136c632f87ad1af236ec3c64da182d636126bcc6c50601356e36583009a33288445044df914a137c46b4cd5916e0fd41f78a9f857e2f4245bc15902d21e323d6cdb3060d197e16f830089bf181418880e909be113428b851d153e21bc416886310c215f425d8ca5185a11043ec87df0fb61eb432f8cd502c205d445b8c63176533562d684830a8e1f4a32fc713191e2ed432f83a719aa1b3254fc4df0a3a145c2268381153e34bc4624a9f99c624346318d2f117215f40b683f5090616bc15f8a9e99cf173432d85ea99c70e9c6594ccf819e02541804cbb959e222a652c57d19b12c2e2be8bb51a2a2c2c2d587130e2a11042408ca4916f12ec1f38bb517be2ee438987e489bf0c4426f88b7194321bc64fc86d16df15741c48aea916f354c44b8845116e23b40b6892f0aba2a6c1f7813b09520adc5d383ba912f37d447444df89be225c437881b10b5225e5b78acf112d2dbe0b68b6e89bf1c0c17984df10d531ae15c8a9a90931e345e882b707e5)))) (q (q (ReplayFast.packedGroup 6 0xe8c1ce887087bf10544b743d183f229446fb8ce505ca281c353858101a21e9c3d58c9706571e8415f8c1881ef070c18340b991d603dc5f288d7114a02e407b83d1085215f464f8d5306562bfc1a180af0152354c4cb8c1a87a303dc1a1870501ba269465e832b993e34bc66740b981722292067c64b131626d205cc0cf01ee02e4195820d0e060d0c466857d1c8e1b0c27a80bb167a269419984ff12850cae1068703068603744b48b3d134a13fc00740b9865602e4382844b0d9e03dc06783d10afa0f7c43487a50b9618d40b6804f0b5e16b4251854508d210443be8be70bd10f7e2be816d070216bc67183f507de01fc1d2879b060e1f0468d43d1828602e21aec04f07a10cae05c8705089603dc067835d0656013c2fc83d18856193c236432b8e0a0cac3d2886286571c1418880e90656232c458857d1b4205b41c08db10cbe338c65f83ee86570f7c38286d50da2353c46480af159e05b454d888b07de0ac41ca842d00920f4406a80d90656003c03681d11ab110b6057834307a20354195800f03a209021e8c34313310d7605c870506b9061e2a28a9882871c1446640b990d6033c07b80b9030e050c1ae844b009e0d0c1e888cb159e15f40b6838111260bcc1f785af072a128c6b9833108d2035421643d18c6a172c1ef83431a9e338c567816d1536222c1f78d2305e60e541978b0903de01bc308874d1a290d76739857d06ba254c430435d87be213a0a1c0f7068603740678187009e041c0a181ef0172269465e87d5087633c442741439c4e050c1964187817203dc1a180cf08921f541ae818707a10d76434885f10c618d421e857d06b902e607b80cf112202e4225846f0bf3219c46e83df119111be02783430c9e2684237846d085e003c4f180d5020e022c4c940b98686033c06e89a5017232f4238c8671a5e22f205cc343009e037408384710286022405c8d6f015223da238c343009e03740838331065a1b844f182090a0a28e46b740b98c9e0d0c02780dd020e0bcc3918a75132602240458d6f049611c405c85f9013e1b8a448c0f70686033c22487d507a2061c3d2c57d18ca21a20c3c343030e1e9444843d18686353c43188ab119618ec54d816d0cbe0ac4567888b07de2c5417983950e9a2c24198806f0092035459d8bd0830f39cc427818711220bcc72d8d2f07a122462be8db101760cc41ca8dfe907f18ec21e835c90371b1417f435d9c0e0d723eac0dd15a903de46b80f711491f3612681a4842f01d411740f98a7e134207bc0f90f9a20fc07b833d014e02b40588891121903de3e6882d01f220fc3ea8837015e02a4007816d07020bd410b80f68fab1f543e6c0f90f9a0cf405380ad0162206c45488911c3202ec66e48a9917e2f14473481b91520cf440d889119aa38ac2be8bcd0176282c444489181ba2d7a40dc81b112122a6391833d05d622a43818ac10f7a02ec06e85dd19aa1b8c2be8e10915322fc45c89530afa232a427ce79117d1f3662f886a8f4b02bc4f143d1873a222207cc8d701f2229207fc2bb114103e607f80f91406033c05880af07a2156465d8e450f9a39722acc36f1cad0f4638280dd098a278c677833081ff03e40588a030c0a033c07f83d11152213c3d2855891531e9452a43d185e61c1406e84c51c4e0cc44548505041e36ac1e88a0d0b3e1cb41b540ff81f202c405780a9140623dc4ed857d01fd2bfe6ad8afe81ff1c8c07f49db8e4620e46a7800f02da2a8c4288e1b07dd23de179870501ba1314713800f03422542451c5cb0c7232322acc84314aa1562427cd51119d1e9673a8c2d10da0e242ac43df870223da07fc16d17a6278207ccc3914060f7c07c831101d203fc05380ad1c6e276a07fce45197603fc72e43df87be20dc42787a510c10f7e06780dd0e0a228c17580a7015a3274198800f041e0f7c0a885051c1b12e45e14c398c0a280c45c8e0d106e30e442788609c1b181450188b91c4a029c0568e371c1a20e271bce0d19ab3354007816d13762a8c4284e258c0a280c45c83111c4a38344314e25921a03a407f8e7491730bcc38280dd1152389c006800b032a0c3c05c40f981f222e24edc83110721c5c1ce89da98730e0417e88f71ce5280e50188a48f4b30e43d287cc94070cf4501886a953f0e145514a03953e210247bc16d0afa0fd467183ef0b5e120c47b8a028ab31c2c2be8aeb0ab215246b88d7b19c61a8c4b0817507ea361603f85ae985b354c3e64c0f921e1d123e6c16d07de0fd415f8dc30f9a2f42451c86b159e224a3eacd2f1059151e15f878c81ff32942be8c2d097639b41d383a51532228c2a985470faa01d473280ff12c11f562a385530c7a10f42be8231045e06f40dd860d0e9e1c4c3f287d5181d228e1d382bf07ca228c5e84c158af63052678c5cb0c6a184a403c7d3100e1aaa067c0cf11d5061e431885f19e221820a1c143030e0f7a6a7c38110c5033e06788d6988b1e143dc81fe81f32f3444440cf81f2033c5f2c343131f26243de435d89e61b0c36387531c7a184a07cc0f9114903fe3518c8e81f3236c1ae80f9131e2f9405d80dd01fe15f4214c8cf1bea218a07fc0ff10d2217c685886281ff03fc47384290e162bac6228d7a81ff03fc27a84f90d9610f472988b481ff233c455870b07062bac6bd8d7119c615642a486a312c205d46c240f991b6) (q (ReplayFast.packedGroup 6 0x22025fecc0117fa258261cc703065d2f565ea80f093370bac72480a1133530b664188e894a71c145294c158d3619a4176836b013605225f4c7230e821d0c6e286890c5d2f9e0ae8c3a97a700ec1174bc580362de25d6cdaf10a92e666cd88e4972328f405389489703240451e889287e30e140b483f096eb01fc03b845a96bf1c1406e89a50f790fc615e83f0968b0e2449c4b3b8976387a591c8b1147a027c58cc029001d2c566b9800e953b1c0c54e4b1385d60c3a585c29105812bfe5c28be90ea127d60eb89f495ab198c3f147f18e920f8c3f84ac18076191c1184a558cee1cc24d9c4850b611fc646b85570fe1244e3a187231721025604a86cc8fe326cc48987f093430bac19d8cda92270e9c1d18173174216b42d8857d01da03cc069807912251fc64d9855702e630544d085b1132e25c411380f308aa12ac3f687eb0fa61e6c38986a48f2f1e445d687f11cd5010626e85b101e601e41138455095601043cb87f094431c8c3a14a0d9a2637a2505c07501e1276e3a18dc513b5280e1808dbf060d2786346825f0501276e58c8574939b106c26e49c98bae17f24e1c6950e8926fe03b801519f526ce05c882692fb190c6e048ad83562fc2423c0af12f9151e01c8788817302e4475446f87ea33d42a340b98172235a06fc5d701bd0b3632585fe817302e445242238d1a097c52b8281059a018205cc223016211bc64f80b908de22046a9891088df088c05c846f108e26cc4404847816215641c28723115a211a237c381122211ba456c9e1115a243a111c8c10446229246dc18b0401088e46d898f044526ce1d18c1a934316044d9499782ea0fcc03f85b0931f0d244c742458692078418741db83b609124a1c2d9121b0e2c18048ff8c96239247dc1db168923c61a48cdb11bb02b44a648d986920bb447848d582da234e1c283ee8447088c46b432b874618f41b4832a917718fc21e8d168a5f2584260852e915f32e43a948ad8d1a2732111c223114905261b2814906d5227e24c869a90fb177417c895090cb05b441dc38907dd129e35487e3101e129c3c8402d805a003a3a5c21f0e9512a64d684450951088e111883b109b02c4435483b8172317c41783a31bfd20ae25d84bf01a105260a481188fab02b447f47b183f218f430a893308763342039c55710fa13643d8878d097e05ac08785b100e60492111c22311491f1e0fc8b74885b07e45c24223817205b4111882f106e0e8c2ab83f307de254c2d883850b0210b43bec28d052231ec18d442d80fe0b0603287c705810f460e989c8844711bc1d1890d118210b423783a302da03a42ab899907e6254c2d882b70aee16042be879107a21fc45c4884d0efa237411185a51191088e2ab816d1332254c2d883f3056e1e443f88b890efa1e744578dc7044620ac3ea477d8c861df441d484d909a21940f389710f7a1044730486582da2a7c42a484d88de0e8c0b688db19c2218241dc4ab0836121464448038122003a3d2c1bf0f491d2e36286c905c60b943ff87510bda196c20945a7845e306401f45a5888a2c8c254c0bb1005088e0fa81f10952169c2d283f3057e088c58944a989521d2c3ce831d192e1b2c4e148038e020c6418e81ef0d8a281c3a885770d422e62368c8030d0d11be05c8880885b10b4237883b113e317c058886488df10b4288851d017211bc4398833113a22642be8da10da20eb41da83b3110a1e3442680b110b921366fa88a719ea1c8c1c5884d15723462368c57d1b4223e45da8a070d721b44066831b052e214e2ad8cd288df10b428e8511017211bc4178839106a15f41d1816d1a9a1b1418d88fb07e63684241828d19a511be05c842d0a2211bc0b688cd0afa0e8c6a686c30e261c542798e4d0d7111be0b688790afa2f3443885ad125e11ba216c42d113e20ec05c887b074622ec62f886511ee214c64188d9115a145c463836911aa250c2c3899711a62e0444f83a31332320c46c8a9918ba151444889e105c21c8c4464999857e05a41f949978c9217544df49439a9a1c240c389e0915b1484074889f017221ec45d84ed115a191c19583a311ee214c62f88651286234c20a8997111a0b8438b836f170a298c0958e21057e088c72849978e4627842a284dc928728840f38e1691ef0ae41c283ec885b10b4452487d9566136425f8db28da31d4c6c08a070d7216ac389871506361294368482b882e25c2216c0b910fa05b441b882f074634bc216882d106a30741f78831070a20ac47b8a851079243660d838911d123de17681e71c29232e11384aa90fb21f41d188cb02da0fcc15c8855020a239e05380ad1376003a465c87d10d60e8c1c08cfc90fb02e443b8d2f10b2254c2be88790a2e21d4542887d020a213e05380ad1302003a216c82f074620dc2268517107210b4427474b895231dc3ce878d0e961ea400080d0917f107448448b98c5a189c0ca8c8a86d307e431e8d811bee375c1b448b185da2542195c3a303f229446c08df719ca0b8c17281390d4e03443d387ab06561e12454c07b1b09224618d831d01961e22427cca5176a1104389871516161f642a987d28fab325c18d47a5883a17b23bec41508ae169453f474b97421e12368c1f50fc517e6366874b0c2111be441872318b510b62be882f106e0e8c6a686c50636329430686b887a318f41d183d08853) (ReplayFast.packedGroup 6 0x1d4a04acd3d184a149c20d878717e2025222cc3f3044a0adc541841b08b21b0438987150da217aa22cc6e70c862a0c20d8c1f0ea21d4c6738bfc8407080c0d244178e56356204bcc011615025604b809487e31d2c63385ed1a0617a204bc6c90d8e17342e58c67012e1fd21adc67512fa2e4a0b4c1691859088e20b845882d3178c37387f1070221ac0b4884103c20dbc1c28893172621547098223121505a610e86e70fe2178c1f180e906de0e1461088931726215405d8be91c2632e42a285b90b660d3c54c84d9119a12e44d84007904e03242f18c2d000e317c435816907da0fbc47b82b1172621540f38281049a0b34449871714120d6c365811d09b10b361e887bc82d30e740b4889282f3330c2fe4169872a0e8c3ea8880800f032461688270dce05a442088b3000e21ac0f088f1069212b442a8893073a1c5c1f687530ea20fc415882b5014e0b3432588e502f21a8c4408b5f119a12ec5dc8582859b2abc113cd1f0495001e37388411562197c4888dc3044e1d5c18085610a9e069c3f28411082e1b1436482dd059a001c47287bb0c7635c435181ff0c2105a641380c9108211b4449816910aa23c45ff4169873a013c327816910d607841a48e2f07d911b64138d6f019230b4420864f0a3e178c23684ad10d605a45c98855137a384c2eb890a82d333841f6816902b20ad4113878c895b0d245c8446d809e0e541d18a75110223341a182f3153a112c236841112f5089e5e287568193230406488de82f30b8438b83850dce0fb41f782b502b222dc3d48a05170a1d443058ce2819305e425680c9104e089c1c08a57108211d646c886a865721a42228862844f0cac0bc84ad0192209c420822710aa23c42c3422782f212b406488410656209c6b785a308ea239411388b30b0a161e488886a8b0b013c326834907da0ac4477824a844f10545f283ef1502089a23ac91110d60fb41f783490c6e0554459851f009e041c05d80a7140a2e02195c4ad110103266b788270dce190c2d1899911020cac06487510d721b143608715063a0c6c3d2813903ea1e843fc88910b11032623a86e70c86266436286c10e260c7418d87a503ea07c4354880f101a1e44064800688eb1b9c2c285a30ea615dc23a858711ca22cc466851f0b49161e37386430ea6266425d8587181a0fcc15b80650f3a203435485cd0f4a325c36644758c86266463183ef02b21e84032879d0ff2203435484750b9a16243d28a7a8e971534627432b8dce0caa2c2c6e70c86266420a8be5056e161436286c117c60c6a2c2c6e70c861d443a98a0f0d52203c3c881390b0a0c743a5831894f7325c44844ad94f6237a113c15902d210543208637056a2e2422b822709592f961f683f30242137253dc179104e2f944358c5f108221ac1c083ed07de3604183830102d2056453d81c30d8a34d44724be585d60cf447088f717ca2102470c855061e07940538d5a8c6f18dc13883de82f323041d18881073a224c46f8d6f072a0e7447088271b0a05e46cd4dab86fe03da0bcc3951b560e0428f8c5f060e21040e1817910a936ae1ca839d1b0a21aa6cdcd811b130e044354d81916636044354d858faa224a6c0c4150ead35be373874907c602e43f8882291c330b446047f58fa61fd447041fd85d60cf453e41fb86360c740fe81fb1575359e0d389e0999715f46654a87950e13aa6adc00f03a62152241c4831ace16ba4eac6dd0bba345243ec87d13a93566334836a9a9f0b8455649d593aa25426a6ccab066d045e50a8aeb091614a408b4d359ae20b0233dc6830cf61fa25bdc72b16f512b63cd87eb0959346e39686e29a331cb45174d178cb617443074aff8de62bfa457c717115e281268ace3312a933e633e8cf88833106422c4cfd8c9e33ee42389a699e31c8c6014b49857e2d22677c4c7015e003c533847e99d71b64395872d145e13aa2a3c0330a8d338e41586cc99bb19f42f44cd58e06083419b41338266024c6da414786761c0c0a346718ce2068c2f04cd185da35a419d830f131200a4667c09b001d27ee19d89fa81f3029407c412d825a2fb4362831c94af0dbc1c28559103a20c4478884a94870e0448842d5850e0b545214135826a04cc503831c8447295c01182229913192c6444c7b970e156419e82eb18f5283615a8a0c8f631bdc3d84aa18e062a8265fc6411bd932ee1c68d3490ff1c0c43f46398dee18e21edc6ff07b51af638186bc958b19345624cb985da2eea2acc3e30ab132960ea8e6093bb1c144ee4a0d870e2832237c38108dd224637c88908b4b1bcc2d243698de20da245dc6f51175189637f862495430cfc5504b5f867a2d7a111c47b04452c363818b0c90ff192c43f4b1383c636223e3c33d162518e631c87c695eb1c0c57a46bd85ea1af2562c51715892afe1b78abe959b011c56642cd8baa0b3259dc6f516752aae37a8aaa9937143c64d49dd8682277264fc6ff1c9d299e2ec8a66993b011c3fd4ab78dfe2ada4ecc6ff13b11b9638186e49917178c71442a38546382a644c5d51379320e024824098f726ec18780a719d51f561798723067a0d9405387d51479016e2b0805b02512d260b483f482f3013c179872313de0d9c0bc8d27013604640368a410a7a2d225e2c307178a0c02632c6c31cc9316e0b28ce09877325c18e4a75872a0e741d1889314ea))) (q (q (ReplayFast.packedGroup 6 0x2eca335c74f0d720a3c669464182e60e242ae8d0f051e33fc39c873519e616c4242870d027637f230fc70b07122d2467f8cf90e65162e1cb8c58865f06e433f8a4e85170ae4420426d929228c2095c7110e660d5c09583ed051609b41604199832a066419745298272327205cc17f126202e2254c6eb087a18ec30943dd85d60ce4197416f825e39020aec4c50a1e12a20a6c88110aa05343768749070e05bc2d1815c830b121c2f4414d90d205341f181850efd0ab66db86aa830b1434262859312f202ec610414d91d20534440416f8dda0ab40b4816f10a20612156c3a11861061615688c682df05bc731414d829a21540c283870c8106160b2838707ea37ac46b414d829a23a20aec3dd02ba05bc46680c702d206120a6c869029a0e2442a85a30e92059458b888107bb05a41fa83ef057a0e8415688cc87ab0b841cb8aac855b031c0c2c7a10f221fe40c287350e6619ec260852909e90616361870f0b1613d20b4c39f056a33a20a6c3e301d2053442b816502d21dc44404169912621ec1f7414d8a1a164c26289790dfa05a41ea818512421c944f3876507ba0534156806c830b14342c984c512f21d2c2de814103090f562c986fd0e520bb44f387650dc60f54335861f0d6521ee3948e3a90d301c44604851870e05cc1fa82bd1a222472425c95b123d212606388ce901f131c23f47fd8d1627223c0c2f70f011dc61cb83ee8e9714345b6462595c2251a0c2c08b0309158624e869c82d3143464a4127838a3472038c56100e205a43254095909626844184071812a1ff4536807107a61bfc1bb8771024e192c3fe809514da01c417983d30dfe0ddc3a58625119901c60b2880f00e2220446b855701e62f0c26e8997002e3314020480f8ffa0254536864b0ee21d0c3a08569070a2a422c3c2b50b0d1ff647483890c951fc65a586008eaf06ec4d141c785ca071a044c6751a8d015602a808e810b022404282488c97059432546af85b20b6c438464b80e20fba320c91d11ad18de32084151b7a26e426e45cd8d5e23922dcc6411b7901c603885608b0f01dc15c893480e30594038454f86020cde16c8880824f05cc46b407180e20e0419b8071012a0c0409383f4866f2444038412785b60a3c2c28d2901e501c6435807105d60bb42a740718b9a01c40938395066e168c3a5836f0ead0cde04a8a6d072a09443a183770dfe0dbc3ab85690c6e2202038c86b024e01c4176816880e302541ca82e7024e17342dc8a6d09a603a403886ff0c96231c1b7838512a6222c42885771ad226845a7876f014203e44cd8587066d192e093836f112601c41ca81270b9a0f9c312c09514da1bfc325838512a621542bb8b3713de1dbc07686b301761894706850a80e3049c1b78893072a049c2e6809505ce16e41f38d6902121fc4463807110f11fc609385cd072a35a41f38109012a29b41ca88810c9601c61cf83a11786155c4a984bd01e604942c680710ff91b4617588808c5f191c31e8643102231f22dcca6d13d216e41b7888a824f049c2e6862f0dfe025453683950da21d2c3b4857712a6235a3a5c4bb178609421bbc7670e8614d41bb46d1812a29b437f8771072a35741bb87668c5f18bc128888102e62a92317c3950c5e1b4436a874b072e1d5e04a8a6d0976134c4ed8bc311191d2e25d8bc310f51b4604a8a6d072a1da42bb87e712a621ea341c66f054e1aca317c62f012a29b444086370ad21d0a31bc3970daa025453683951396224a317c09514da0e543b485770fce22021bbcdc50c5d049e46685cd06ee049c4354133897a1362093c395012a29b409381730c95049e1ca8399072e220431b835305ce134c0748c470a8a220431b8841183e049c0998c208c9727a446b463785d62f844fd462f8e82182e332847e8b9b0b9c47445b985da233c3b88dc50e821d0c1b286690c5d0dde1ca82e706ee23a443588931ad2042446b81730aae049a2d9c3650ece37143a1866f1c69154e2a989cc86ef16cc72c83768b671c7439488948b4b052c29e859c8b0f188464f4585825e377a2c1cb6711c9153e2a788928ac30254475454f872e220228fc6eb19b112b629e8962891b1bfc6b944598d061ce21f9c72911d50b9e5a286c31b510b5633e8738812b0254616409785ce093c504409585aa02541f9809708b20fb41f7807b02ba02544358855140611b615a878c88b3025c1f983a5012a21ac42a8a0317a22f9c7314097812e0874135809502ca0fbc1fa80f3074e0e9403b82c087e7025c04a816507de0e541d18cd11101025e04b82d597ae224a04bc095012e0b5443588551c06210216ac097012a21ac4208ab11ba2151467888de812f025c04a816510aa2a8c4204097812a09ac4208c4d18c605941f78719072a0e9c6b4879d02121e640918127091a017204acd8902ca0e146108169012a215410e80f30dce268444083a301860fcc50882c1012e0a346ee416986de224a04acd89185a0e140b486e70fe20bb439188df10aa21045ac82d5072a02546b48365169e079413e800f0e8a04542b88b3485ab059407983850712116204ac0e907c630b46c48a3d069e0c441c288550e460e541d383a51ad203a4269809b016e008c0088109185a1b9c0b28c2102d21fc42d183e311be21045ac8c1f1092319404a82d50e89025633a8095173d025e3738751012e) (ReplayFast.packedGroup 6 0x158434e8a95092a1264493806905360a9c53a840708161dac2258347095a16dc0ed8009172d249e3ba89270812170c1a385770fce209a3e3c27b04b21f1a588c3911621022646088d711d21554044497f92fe2302588c5550e7125fe45283c304fa2204488838f11d21dcc4bf88cd13cf2a642a28a2092ff1dcc1e186fd12fe279c2cc8b9e9393158c39c481b8eea235c2d9c55d0e7109f639488a5149216cc135827d11d2272429e8a9084fb22944f885b304f61ca44f787c711ae29241798b4d0dfe1cbc69c886b067209f45dd8b430f021a5c23c81188f8f249c58845b393e20bcc5a686ff0cea21546558d9707ba0cfc4358841036a16cc474838d103516ce39482f30dfe1dcc2d9427d8dfe0bcc40a899706720f745a689d91956028413e87c6967b06e465f4b3593c603741a08d568da3011c37686d110d502f621f80bc961b0e2c701496382c600ec4b180ee9617081c3154aff91d616462c888d695f70b6c1b98300951316045f685ac91cb143c28047598e0a2a2406e851516c919ce35085770eb1181630286728f5b18143d6464b8c0a192a338c6050ce11a0e302868290af215c472415d82ba239224dc49b11c921ee43d88e491231814448426d84da239257cc605178d189631288e490fb21f44724af595fe23924eac9d511c92bb666a88e495c3361c4724147828e239254eca9d11c92b7664488e4819f033c47248b99172239256dcc9b11c92b5e57688e48ec31d844724ac795ea239235ec6bd11c9028e30280a2804300844724ac5967a23924c8c99111c92abe58688e48dcb1b944724aa1958a2392540caa111c921fe43f88e489fb13f44724a7b8c0a37224fbc9f711c929d669888e494e7181464c4a7194e223924e0c9c111c926d64da88e4945b28b44724a5797b6239252acc4911c9293e63088e49483181457d4a3195ae239248bc605122d24de49b88e4942328c447249ad935a2392109c21311c9187630e88e4840f081c472421184222392222c44511c91ab635688e48bbb1774472420d841a239237dc6fb11c91c0638088e48c9b193447247038e062392324c64911c924a630289288433181410c46b38c0a1aca10dc605043518c631888e48c5718ac47246298c522392316c62d11c9189e31388e48d63181435848f38c0a23ca311c62311c9185e30b88e48c43188447246198c3223922f0c6050bc1176e2ed88e48897181422546538c0a194a328c6050ca1112630284488cab181432a47078c0a1c1a507c3c30e52173a40ac2ed10290d36205840905960d322a6c54d0265282e1ba891080ef08ac03b822c92ff1c8c37e877312fd280e01d8b5a8d4b00ec5608a4b0d4a08b24fdc1e70bae2e0a0b8c171141527a63b98742874b0e041d241db904e21044668d071101010e02181da92b70d2c4ad840905a20f024f3c7290ece1da44ed8ae506ca0d8c17d84ac93b7003417c84ad06cd071633b867d0cbe0c0418382dd038a241c4e6c55115d1272e02780dd1342267449849c98dfe1c741e487730ed11ade39182c713de24c2339c47d02921b7c3398de10d6e0d8c0358a40937f0ef4179836481fb24c407e899c86bb14741ae49b9809e0d2c125459b9346166c61349b1824e1f920adc55702b5268628b8af893370d2c4ad49998ad62a42387c30702e603b407983ef07ea04dc03b80151c7d152638785490e61265e17689a8928b298c3c6878704f3042c13c4131818603b42c2813111f1055e061815701d91f461e187290eea279a3cfc56306fa2baa352c28d1711039e05589bb1289021e033808701cd11562ab8ba1120d10862ab86ed01e603b44b88bdf157a16b43ea845500f2030c00b848108421f443cf879b0f0616341d986a492fb1074020497b98ba08c4115803503e237c22e7c6fd0ecd093e2e781f1049e064a4bcc0ab131225120adc15b0b591f562ab8aa68f5b0bac3ea87231ad20d9466887ad1b2921962078409078e26323f8c4c709ca1fc2320c64110c9192e19e82eb001a03545e0833087b705b41c083f486b30d0c17a820519060f6a08bc70b15ba045c3a8411d8e220dc41cb82e106b20fbc08e8734800f192c003496397162e3245dcb4b18691fc636e87f0874b059462d83f5074e0e9418389bf01e5071e31a85cb0dda28742f4801b038e07ea03fc171006a16c403f82308bab2e240fc8db488b7191c37581f9087a22ec25485790c2a15fc36485d30ba2375c18f82990196116a295c52b0d99126e2ea8a7283030d0c38280dd030110e60d481b7120d009e013849b0871035e26680d70a0d116e56389610f3a12943c2803308b5256e207840702fa0f02029cd5700a524d618f831b026e034207ac0f50132328a46dc42b1c621802110c22111b5206e40d873292430eb4457491d8e2e315227dc4fb088d242e56d85ec89ef031c25d84f70fce0c7c55681f903ea04ec5d9803501dd23de31f8bd291df07e46fb8639063e0a6468248d981360d9a463c72b1a3122de1c887388e1b1c3452a48918e520d943418766911b0e741b883ed8e161b9c56e8751022e0fb243dc701098a1b8c1778d1490d315f427c485785e630e23e6c7330e6a122c68b87e086af0b8418d835703de1f32428c1c306e60bfa3bfc16d070a0fd21d7c26306c90a561d78357052a1d423b8c47908fa1a6a3a5c72b02911aae27a84f3019a)) (q (ReplayFast.packedGroup 6 0x357a342c9b10fc10d5e1d683568cf70e0c31e86e90d8a1b245008b790e661844400848b0cb61a12333c07b0f8a2f9c161464b949611445d845e1837a34da2e1c3711c4116de498820914de2672071c701088a038a2d9c2f307a61bfc44845a5868603544ec453d84be1a2c14245358712149e18086c5038a1cca291c7031b2d12b61c889c88943299411780350f1912663278a5e88b3159422c44798092092a21bc17d1459104e326804f1501100667e81d103c625b21fec79119fe1fa433d8e1c877f31fc371426d815609b206bc44501ad0d8e37f864a860b143c4d6427f8d1a09a413f413f867e1c8c6b083bd14921024164813e854f0f14584427b9262041a0fdc5dd0e060bd4371411385b607ea021c6fb0dc6285c1b383650c421734089827b008601b2151c39b02b20fba14ec9f10ce2327a07bc38b01ed09be151863084cf0d2c1fd898d04870364196420386862a720fdc37506090506204829d028228da0d1c2fd0bc62cc44d141a1887611146ec88cc830b0be4130820281430b443b6400b845a09bc117400983b6224c02a88a5001202840d0800d11d623a4385800b0cea06144358339068e0d14413830d04ce096c0d18697093a128424a827f07ee0ffc1fe83630e6212b42ae81c38b86235a0d1c25b1082271c2ec8b4b0fe22d4c39686e3169e07ec1df82190e0106160c288e8834323a44758675001e02ac15340a191d200244e380a110d606161c7853482bb19d450a40a1861e02ac4a48d5b04d61a6202ac893114a076c004800b121e28844e38723142623ac02a80a102ba070c2ee895482bb02842f185c9121e1b9c510835b0e46271c33a886b0342003c2f08091199e0dac524836711020e540c288cd02ba267c4598af70bd2367c3738b9f0a4e1f3c2bb87531346062c38984128343178c0cd81a1034617741b28a1d07820fec1fc8b310486090402686508143237c408895f0bb22ad4007405583b623ac44988a50012002c48786e706b6271c3918a130142237c5c9881112be1a3c55a84c7001e1b8c02a886b0ac20c444df8b770e0a0e2c13088cd00da15f4180806f0d8a1b2c3a98dbb09ea04dc1db4055956a003c510835b0b461c8c4e380b10a462a544c08949104e21041fc840107fe0d941b3806304c2044c03681fb1aca12d402a41fb9102233438380c71422298445940a1921e1b9c510835b0e46271c2f18479104e028443581c3082e23342be85231102332c06381fb07660ed427c8171093210dc2268bb28a471c8c4df8947032e308a0fdc57d0b46332c06383b3076a13e427a8171176612e4226852309d5070e4e38675143a069c18783f9068a14dc48d88408143209c3738723138e02841358537072a0f041de806f11020b646e58cad119a07ec20b40a18e4619d442a81c3143a105c4d18881077a29244df87030142353223cc90f06b61c8c4e38675016221ac23c88cd0a7a22041de89bf06821adc29b8cab0386287442b453d8cea06141ca8d3b0a6f271c391836710aa2a445a787f288f3131423c86e2830b1b9c2be87fb019a267c5da86b903de1b0436187150e260a5c279843b0c1a18ac25387e30c6606142d544798bc614443808acb11e6172c6bb4417898a1c04371400b938e105c334866708fa026c005426791d219d442a803787221cca005c9c7029100264528267006e11f4004800b15221d2c16b82ed121a21aa1adc8d705d215bc510400b8cce26fc44088e9001609f6592886a806f099c45288eb006e09f2152c49d0a6e11fa005c00b128d00de391890f144226fc01b83fb004600a4059827f10d6158442a40378e4626fc4878a2105d20d943708e33015e00dc41381670a95099e00588eb114a19a413e8723121e288417482a51492251c435847908fe2ddc1de82f30cd21b9c008800b0cea02bc413816701da02ec133826b0d22204412c835b00da2104037833f153a36544e788f3143a172c0f787050366184446686a70189099e42a8267161a267442044798cd2002c00484790d2a099c0358118854b19a400580090a7a11e434a8a9104ce01ac15281191ad2166e43585618716153a29ec669121e11fc2638e330a4e2884174803791021bcc39780110cea02bc059882710d6059c2a7838b19162e4c4d18da5185603cc0d988cd017e143c4598af7006e166c55d899f052e1d443608713082617a229ac675142a23aa1b0c3c100da2714202427d801623ac13e894710d509f6474867504f90a9e435827d871e28520edc675114a224c04481db0ee61dd447488d704fa0d8440a82a710d50d8646b853506c2333a29ac8e90aba19d412d88b710a90d8647480b305350a9e1c785b2853734e4435427d8ee623a433a899710d60e3c40d41db914a0f0c39481db13520d8c36a82fb095a1da20edc8a507861ca40ed876b0ed21a0c37d41db914a0f0c04481db165e14f423f849d093209f45bf84ac84fb22941e18b2f0e5209f43e385b708160a6c4ed826684fb22941e1808903b614f42bb83610e52235c2d286fd098a283c448827d14622b9213ecb9f04f623a42058155125d076e1e18b2f0e52204c1b388150ece076c17c886b14422b9447487c71cd1076e24e853508fd022645283c304fa1ca44bf886b05da2d3404489e9093a38d2044c3c305da2d344cb88151182220439480890eea1f4446687c70d32) (ReplayFast.packedGroup 6 0xd9446080090ce21d1427186e2807b000c1d183ad0e920c442768707072a0a5c2f183fb10d61c8c1768d6906ca19c437180a5007a03e21fdc85b111202c440e429791260a5c4168817106620f41a38b90852f21ac14b834512ce207a14bca3d131207844a388bc819b18ec31a80cd108223cc0f08a3d16e620741ae88c0819b218440c882d10be0d74433403d816202cc007881f1bc6205a001cccb0afa1bb447c8bb50d72281c06680cb0d861c5438986a1063613cc0f782970876183431584a70c6616ac1fd879b00ca0a5466987930f76121c22e8547007a000c10043fb8afa1bb45da87150d721c4c47c80cd140e0c6c14b86c309e6183425385ab03de1a8421d862b0c660fec03a87828f7f01f42d543fb8afa2ed435c86c30e2613cc22087db07f51e0e6ea845c842f15f410b85c38afa22a22a1c2bf192111de19f82e90b46170c0bd898d080d0d863c1879285270cfc1068522817b0bc42a14083818e030c3c68abb0fb602f2040c083010211aa12acc9718760c6c05f81f10f09064638683610cfa11dc3f289070f7e1cc40c881f104aa0a4c18d47318f0e319c0d682e303e2064a1b0c70d184a1cc436085e90f4a24220e1c60109361b7c49481c306c106fe0df8ba490f70e3c6bc873290d319f433b838f19fe197c34248658c9e269a231c65d0cb6118a427c705078a2c1c6c647cf868a25e239fcd6d1479183e26c8189097e241a034c9a101ba01a44c944d18ade1cfa067c87f01aa033a231c63b087a183a22fc05305d61bfc2ec86e303ae0d8c39f89f5186a14cc32a846308be26dc2ba87cf09a120fe1a3884e9037014c6c7481587820d92409c0530e8120260dc82b914991f8e38285690a62132c580850b01ba14922b8c5710e7d18fe2be863e8bf707e455545d5879a274c4c68183081d170e1e281830b4515661a28407081205ec4c64541873632ca27dc37d19fd10d663f8a55086a18021ecc7690eca0f6435944b1888a195a248c701088a2c02213c3891519100e0bd818300d90ffe0fc803b049e23dc5c581b705660aec55d412b8b860fbc03d812a87af1bf42c98768858b0b141eb876f02960d9a093c65f024d0fee40486a886bf122c32d87e0854315a42b8847e809703741a0896b020e2cd402583c514f90a1e263856711e9093617587030dc5088e3ee87f88387020412041538e0213143f141058e3a27a206dc9d510f5014e06d88a5020a014c0f3881314da1c8c4608b87000d04165368813020904262ab8ab280cf019c25881c30b8e14542d040db81b621ac391854100a6040e0d3830281b7014c0f088410e46224c02981e710aa205408180db00a6069c0848949014e2b0441341098212014c0eb803b0f7a209a084c2bb0566014c53681090c66014c0d3822d03de252444086cf0db62452084c6e70c66069c17083ad045a252404880a7063a209c06380c3171e1754111410381b6014c0f0884100a629b439181e1129222cc4498649085a220419c891681b7014c0eb81e11746204c390871f0e461b5c39785fb005a11fc0538497188d014e081886b0922204c536871d0e3e1c8c36b872f0ab2275c3478a930c0217f421384970e8e014c449837310a9014e38486cf0db61b5c143828505962aa4167840307fe0fec150824d04d219546238d7f0c621abc22380db00a613ec0a9810911020d7c44945598e421c7c23f86d70d1e180420888130e460c0436582db09b62222153c6cf0db60a9a248c8a51026040c53681058e4623042ac80068207275c36b868f0c02125c40987230e5e04140818a97068e311a081ca6d020a1b5c4eb868f0c02125c3a3881509221c74391870902062292082c6db061d040e3738071104e0cf4082810308521d4c2bb8bf90b7d205646088138e421c7c36b85e3145e204c49f8600902700a440981d712a9204e43587230def2fd4449454185b6224a186c30d122e2d4218ac6c9062a184a29dc4b308d104c606381310dee03ba29cc5390a7514fe29f85410dc520461a2877313f2101c20482c914722be43b548018aaa2dc23fdc4b303061712233c4450a26119a3f8c64918fe27fa3f1c44511c9022e2e0808b0b791f461788b13001d1f3e2c98b388f8f164c3b247c581721be62b7874282570dc409546f78dee23ba210c16708411aae37988ae8c7f1bbc41f42958df21aaa0a6c717052904be10e814c825b04bc096424f8c7e280a0d8c1b1049d04d637981348b6f0d2c2db42a386de0a8a37ac6f51c3d1bc637888688a2f0e1c6fc40d78a2e035a050c17d01411dd6379891c8edb0d044e545a3867e219205cc519144901a603480b88a43168c29045258b4614922bac5a30ae912de2d184b6896b168c25a459f8b46167a2cec5a30b3917162e288d68b7f16fc46b45c18b82235a2dec5bd11ad171e2e388d682ff05fc46b41838306235a0bdc17b11ad163e2c788d68ad315a446b45678ace235a286c50d11ad145628a88d68a27144c46b45bb8b76235a258c4b111ad12ce25988d68b6b16d446b45958b2a235a2cbc59711ad164e2c988d68adb15b446b45718ae2235a257c4af11ad146e28d88d68adf15bc46b45198a32235a3b3c68f14ad1d2e38084450c591a6609083008d2f0eb457a43b78cbe011c6158bf502ce0c04079830712221b1416e80150d2a286c2be8bb500ea36ec1db46958b0a))))) (q (q (q (ReplayFast.packedGroup 6 0x1ccc05d81c504e203ac00a81c8803305c4413853511be06ec42083830442230418381a7003218ec4598519050e219436e85d708fe15b447a401987060c0436486c5060e06345fa865f148614d40b2804707ea1ccc1388ae90392348c2138cff06be005400c861101d6048c0ff81370f721ebc08741bb82e2209c0b28383043a39dc16485e304020c041fa83070376087c33d420182e2209c0b28a43043a0b241c1822111822fd418381a7142222cc53083f5107604dc1d282bf056e0eea0b8c38304422304100831306ba21047258a43110208c442a8c5f19ea33fc475880b0dfe0db463f8171086210cc4f189030dc613240078cef03aa084412e4171870633d4405867502e218021b6c04711660884460844912ae2334231843d0fca1224242845686bb0884460831304020e0c05780a9001e153c0c485e311660e0c023834305ea081452988cd088e2e64574865f1ca618ec21e85650aa21b143e68317860e344c0e0890686270e0c29388de8403290c44082010462088446083131976237a189c04f03020d7422580ce8403088446088550626080446f81dd19f908061008d3686270884460851b05920a1c2158171117632f20b8c22102e22302164c841052f178446f42958c66048402789b5015223ea118cc43108108861108b6b11d108861148221046234bc609422586fe0892118c4d30702001a114c07109a629b402980c8844b287c2a081af0f0e081c6d642218e8615141c08ab0842f05fc25985c4840f0af4236419d833a224a100c86910f506761b6891083271ab4475418f8bba081c3a5418b99f605c60ea8cbc82431004479411f818e3082077c3a307d903360528df5031500f60528df5014a1bb401e800307660ed42be8829018e05c456684f509f2019436187bb191e18344d1822101dd0296435803d014a03342ae88c30162369441440cd90d60294376803d0afa16b40b380cd1af620a408dc0b11185033600183b50afa1bb443583b300661e6c3f585ad02ce16ac05284ed023600f41d683a3023e1bc42798579062e1b1c2558473090a129c3d9844b0242184c4538829068e033208fc57d06260ecc1da8bb307f6181c3068296814b1bb42be800306260ecc1da84bb0aae147c08f84d7006616ac05284810339046e00183b3076a1bb408d818b807a23a208dc57d023635ea0b5c03b15b1046e385857d0aba24bc6a88da10f6616ac08d865b094a14ba094c2c912610486001857d0dda121a04ec51d11e900f600183a3075a00f437683b3076a224c2be8723013a16ac0198065101a047c46080090e8a243c32c86a9191e1b0c66984a50529047e01984bb09ae2ca414a409d8e4615142ab88c100121d1203ec09d11b101660f1849880671efc2d6401d831600f400183b3076a0eb41d1857d003a190c32380590f36019414a87eb101a1b0c64786a900fa11cc33184ab0b5616bc2a28121023e00cc13b8b9316ae014c3a24059803a1bb40c5803d00060eb41d1857d0b8601d402c8c8f0d8613d418b80330451016600e818b0afa01d42e186ed000600f431986a100b208a41d683a3006501660f78317198e18aa019c1a7006606d444988a510d628fc41340338c8618cc5c98b5718fe17f200ec57d007a000c1d983b50066016400e8065101a01f464786c319a60a54245884480fb196c35440338afa1bb40c5803d0e5e000c1da83ad074600cc10b831703e213d427c84c3098201f43ec8da1088101f63d787a30f0a043c0db801903760e4c094807d024504a60b585ae806715f418983b3076a0eb41d18c270f361f040c9812909ea13cc065831700663064117878508a6063c2d588530d9904a6032880d0f361f043d187af0f1a1b0c26184c1191e36cc019810f0d5211cc3318201045e1e2400d81b7003211741c981288403130c3d784c1021e36cc25d87a30f921e642a38015063e1e1439884ef187e108c1c9805d08ae04a609485a90245064e1da83b30f361f043c98c27074615f45d982950de2130c18b85a70067089416181b717161e1200ec6ed0afa000c189818b007a0ecc1da83a300b2309c3cd80650f261f043f5880d003a0c7c116822b01960b0c0198295007e1b0c0098c8f0d5211cc33184ab040209da019c57d00ca20340198785046213cc36186c7191e064c33186a8846315f427784530b5634cc2ad8cd30fa63214335401d80060ecc1da857d0dda0164032880d007a0c5c27a84f90d86130c6478bb30d52198c00e40598afa170c450401d80060ecc1da83a30afa151c11885c30f361e243e082c300b209dc00e844f040316ac09085ae831700f400183b3076a15f437680c709f205c45d98a610afa031c37684f90876000c189831f03de00f427a86c3191e1a8431583b3076a05c4032880d0f761b1c100818b0c661aa432d85eb11be17e647f8840807b000c2be86ed007a031c18984f509f20c7c361860d191d00f6001857d0dda00f4243c1f90c7a0fec14b83138d960c4c27a4297852e0c7a1fdc57d0d8e029427942979bde17e201ec4df007902963608609191d00f61888003075a0e8c1ca803d05b2224c42087230e9213b4383844b0afa029414b8827118200241ae87451166243c37a84b916f50a5e4608009138e078c6c840a58e921c1c05288df05f61c8c3a488c100121d14487860504be24ac42a40a58e46) (q (ReplayFast.packedGroup 6 0x12602c88cd0e0a03741a1851500c6278c5298209041a01244c9806d039205442248b38809301240bf810680c7233428a80590e0a03741a18d5709fe05fc191899280b3233438280dd068629f437080590a2a278c2828d570b2a05fc4624059919a03745628343065a07bc53e804500b2172c37486350c2610ec192857712a6233402281fd0302018a02cc095119a06041a18a7d0dbe07f402289e300b211c204ac045119a037456281fd03020d0c1968a7d08920c942bb895300c70054430402d805a011601088a4805b0dbc06e834301d208741c28d8905d6091405880c911d6276404a40258c7622ca010c343004207fc022823d01f60712010c045068605f401080dd0e0a25a44d28b1880430084012802d008a018c06a84d3039e2c12012c045004200a45358062804305f41a18021004a035419683bd014e0732010c04503a203f40be83430142263412480210ca2260c202839507920ef4466818d11d5009607e817d068602844c682490042011400781c103c600942328650804b00944c3417d82fa06ec1de820084070f24475420185fa07320ddc0450052081447e886a82fb0d0c0228209126208cc202402d805a23040be8045005225b20bec045068606544e8898d01430f1c121402d804201141a1823f04061db4225802911821474054802d08d202840dd80b102fa0ef40e6c045034e21ac089889282fb05f41a1840483770f1425b800f09262b2c6b940a180421db4225851d08d20d0c054896b09660f140dd85bb15962c52031c343040100b61a180a90a3a193c3b68045046e08fc208802d13c611842128197039a081c03183c90919018e3b68021008a069c031817d12620a9c1e282af0d420d944b788e31192223c38b8c8e80c70d0c03180a10381081e010896b1a4e13a42e385bf00c62d8c2d080a108fa0f1403686b1055d080e46082070152080c0074207804201140f18650840701140e88651004108064ce827a83ff01141a1823500920f1419641c9809e2612022c0450b4604a42db41bb86861034693898c81b31ba4634404583760824022834301b226344988327080901160dd820912620d0c02281070472071602481c1878a10120ddc34304ce090402483c50b6e10120d7c63f05d1011602285150a360ba4474819d919a066e6aa88c0808b01141a1819b033a0b44133884f040a32f4290419d8042066c22480fd008a0d0c20283c5078e0f2402487790482092c10283290ca2014c0ce800f013e1b8c2f885f313fa02a429087e30eb106760158023130e12d424a849313f9066e3b6851d031506365df88928317233426f88c0821f14c42ce40458686011408782410b6e0c8c20241718ac62dc2087c6d5066a08ec36f89e3005617fc175886b05e60b5c1f1889312ea214446f4101950a22ca022c2f71a41008620988b3021e0d0c381820d05262b1c4498021008a080c5168333072a0f2402480d511d6090438b87510d4213f40cd8b18808b2b1c106834305ee0bd4007804504150086106834314a6037408080211322230446f8b35150a1452087c3430dd21bac368820d14a62332080ca5301ba264430d4015959e224c00a88e900861c8c11088c10202043c091c56f0e890406080837f00860884460851b104e0e946f38c5b12220ad415e85850775043e00a88e90e4604041bf82211182010c2b7810f11be257c14384c7116613ac71985f5138e1b8c2a7810106fe0c443818c9f0e0a23ac46683010d8a1b2416e82df18be35c4254830703823112087cdab02030e040808827159e224c42a82211182005447480430e46212c1d28c1282030404521888110aa0884460810f16b20a5457b410f80860884460810111be290c4408855002a23a42b782fd159e224c7098675168232f41e78b308203215411088c1002a23a4021856f00a6300a021c01511d2088446080470702010c0808123104e043c0c58855148622040b683db1bfe0e541478171108211bc2a0889319e22cdc4874171843a193c47f88b3030223340b8843d16ea0b020c5c381153606340c58dfe831b0e042a7418b808e088446083810246209c1188043021e23fc32788b302e20af415a831106860604466863f159e0eea0b8ccb502c222041f78181026e04ec68588cc821f010c1c0801511d205b41ed8dff051e043c420823119ea11bc42a8d250a8215146788892821f37fc1ca83db0562010c00a88e9021e05c442a8a43191626f44408d9d0dbe0d0c23c8b0882e3370c08783810cbe0f6c1588dff057a06bc0e08787044a081c5e88893196a23ac44085a506b20d0c113410f870238c2080c043070208844608633020222cc091882703160f6c42a828b0242043a091c3810e1d043e7188a1082030404276804307021134323863b088e21045cc854e820318cc00a88e90086014c11088c1119a131408088b31c9618ec4208c7f0e022abc37182651102271c0ce4101919a10ac7168d650c7a243c4208689144d010e46f8dab0442230400a88e907c60bf442a8a43110237fc1ca8acf11261c8c179836710962cdc5fc890f0dfe1d145488537098e14fc50b8e33053a185c310804310ae2adc080835081d70bdc695401587060c0400a83830d8a2b4200cc8bb10a900560b88827070605940dd88410032109c1fa8a430cbe0c1c18083951102063416b86c515da) (ReplayFast.packedGroup 6 0x257c3a2403983f218f437689330382185467281370ba605d41cf803908b6032c2788065057e0fa43cd848280cb3064117878700ea1e3201cc63d19ca05d40e085d30d9207e449981370dda185431c832901d200e4635806480730e7c1d1813703f218f403c80390f421e443fc87df036a10fc229891107ca08ba03cc3e7060101961cf83a303f201941f48161045630643da81ca80cb07e401c87a100ca1e443fc87ab0f6e1f7c0da8935087e00042298c6e8073150c03c8039036a088c21f41b59c7216ba0bac1c10ba21b0431e8ce503f224cc09b86ed0c2a0d0c19a800b036a08ac03b828f04ea09cc3c887df064a03340ba874f087e1fa45db84510ab6123a192c63d19ca07e40da822b051e01dc19a8933026e2c7c52c832e836b18f40fc8343066a002c0e085d312661bb430a832901d206dc0da845b019613c43c2879500ea00fa0dac335036e07042e986c903f21bb419480e90f160c9419a81b5065202b40bb885c864b024419281c10d8e0ca41ab800f13020d1c0588bc311350d5e19a81b510d50cd631e8ce503f224cc09b8335034e0d4219ac343064a070436385c90652215410e8357112610b44758ba706690d5e4528a3f10d60d5c1c788e886af014c3488c030bfa18042a2865509b210ac4604351845601dc1478c5286872444197433591d2352c452432f914a05de1928329107e21aa035c71d0ee604141a38409080e24c40bb8a2300d50ca60fc863d1266209c376832f0c2a379419481c0865f07e431e80c712650ca667285d30c7a07e4191828f01860ca421f87d90fbe1e143c8803118a10ca614780c30c7a0ffc1938c5307d229da193c07b14ed0c9631c88de864723dc60c8cae863b0bb4458867106d50c4e3a18dc50ae90bf65b182fc821f0d9c1b28683142e043c3b7430b87a61eb213dc2eb06722eea03ec3bd0e462d3c61183390f5a2c8c0f2807d04f50bf62ea855882570b841cb837102550b465a789468597079c42a426383d6192452f414984c60522164c51911e90b060dc896e855f27ec42a42ab8ade048c4e186750d1a11fc2f4841101f5041e26284c9129e111c4c5810682ff27e439183c30ee605fc5978cb7144104f61c8832e826b193c0ee89b8825b16041da8c77026a04b409e42a98bb61c043328631096218a2153c8130d120a840c6429d980a03341744295898e23d2143c1d510a909ee2ee800e84cf25ac5b1840c849733a415e83871a260ff2124c43d0dda1b043618b1d0951091e1ca8b2e84870b841d68a088437232c2d541e99b7600cc3ce40d381a6286c3d585d303e61f7461b41df83d221520c5c6f3076a309c3c48d00828b191420a8c5d038a135a06dc59701b5021604286fb03bd02163b9818b0e3a05146f1881113a60f2c10d808483bf090c18781df0ee6062c082871d028a27e424e8de306ee251c00789d30796027c0c1808504361b8c2ba86211c85090e3b9818b0e3a1b5418582431b16091c00f89d30556092c51c876884870bc46f1800e8477378c3e88a948267087c2aa813300fe2f3a0d7c34712d60ba4204418b8812103c1e6898c827f131411d411988ee0cfc01082f3027e0ef414987230f5a26fc5248d950316090c42a8cab08f611f43448bd90bae15d408c8d93180a0f8c435838b049206bc1db882484930edc410418b867e0ef414987ad03162154122c8df01ee21aa0c5c3bd0e460a4c23b89bf0ce204641a983e3166e062c48780551c25046619f83bd05e61c8c524870516861e0429f81188487300c16581dd1b32127c17983bd13c238d211fc50d127508f60168957107105d62bd8ccc82c305840ba879c8477143449041ff85d61b7436984c50992131c4a485fd0c0228bc2158433001e111c32a821103fe2d4a0e8c1d1020d08e606688cc814b21640528862846f1c5c1ab42358e2e1a5a119c72b05f20eba020c1670aae0b642108ab9195a0102118c4af08fd089e39186e1099613345228148825304a44ad4225944226643a042018a26164c1eb87fb13a5057e0af83b504010886376831d05ae2e6c3ff421f8aba2a9a10bc6430dda07e431c8bb11bca10fc3ec82550f0a325c14c81ad063e01dc041420d85d21f120a5c0b31299043e0a5859c80d701ac1e585cf021e1daa105c6750e71082623e8a9083771e140dd41278e16285433b867d05fe2bac09385e50a561f92103c519050d08163308c848403030c09a85810279005e20f801701e5032603880c883ff19bc31841fd85d21d1a0f1c5d905f21b8a0e7c6f90e8e1b6438f889f09d507365488746839315dc37a41c58d8e12fc66e83f083831bb431e893c8377309c61e418f8abe2fba0c6c0530e8506163238c16811b014c1df404b92d6260c0258409081e0f241e383c5011a085c6d385c6828305042034095841a193404a418185d21be20bfc7731b89036e4c680da81cb00342ec81d1040a1a7c64f8865030a2adc262844701ca2e640a786b316c105f626384e315221d120a8c64d031d041e2ec886481fb0cec4bc40fb8ad628aa034c0dd0a22255c38284c5089202bc28289e314fa294c03482a902a2265206dcb630806103206ac405080e1de420140a18a1a036a04ac33f078e0f144c68ade80c73804449405985722382024c4470c61011601f87950f261f4c3cd865b173900b6466804900b20e54022802d1835))) (q (ReplayFast.packedGroup 6 0x18c460812110d60bb454a8cdb147a0224480809b013e0c741b58d630e0e19a4276891f02ee0ba2090c0631182000c02b88a50232220404488eb012e03fe1748161144215a44af8d3b15210226452808913f1025e066804080c7000c02b88a502322204391835306b601544bc891f0e8a21ac602890f05b20edc1c5885512ea0c0c12f8b3280af000c00a807110d61cfc460402582420092001c06300ae220419f8003012e25e443540979126018c19f81c101fe248a02bc0630006015c3e7886a810b1bb411b40579416224a001c003036a21aa001c09700ae0c44031821d068a000c2fc823a800723040018063068a224c46f814d11660214474879f05fa23aa042c0970c9a015c4c788271182000c44982e100c60ba40a38085075a05840ea87430dae1b3c38f8a71088a07f655688cc83ab151415085db0cca160c04a41618e821d1c38f82a0829b10542dc84dd0cea15142b1802383fa23a2001c02300c6025c44988c10006021464088e8810b23ac1a28a6d0ee6021447f864d11be18dc459402380c60d141f1889306f20df407f885512ea23a417882ef03b2003c00f80231be609fc4bb400380ae224c1d680030e2e230404b82e10dda263c41384210ea615ec121814d0eea154c56a40979126015c460816111d60eb404b800302ee07544134205931e21aa0bbc557043a059c210897d12e1025e0b088eb1182018c4498177036a025c43586db068a1e7c47480530e3e237c47982a1061e172c6e7874682ef224c460806305d205da04bc89300ae058447583ad0e2e0b8437688c100c60814413879f11d206d443583450e8615142b482a10e82196440d867512be2a4447982210b960de405f86cd012e12f445f84dc840b224c02b81d585c2263c5f9886a82c3018c0b0889300ae051c505886a82c3058436d86d500c6224c5d388e90ee61d0c539831282c3018c4498161036a21ac1a280ff03aa2b4c47441d5868a1d245368773152a27e466d8771062506d64498a0b00ad0586031889317ee051e1a282fc812b2a644664057828e1ba40a388931182018c44081b5038202545fa886b067e03fc46f805703de05841e4881111d2200406dcb6301b505862e5889300c6008441388eb0e2e058423b855702ce29fc30886130aa616b43518ca680af224c4608063110200845fa886b16a2224c031805711d61c5c19f8969119a05dc19f809908ee0cb42be8d6a828f224c0318881004207045fa886b028e02645a841c18382224a0dac881112606d40e0c2eb17ed06d64408063067e224c07f8e23185d05de62b88e881b70cfc1e48d7501b619b20b0c93911d103fe1bc837510aa336c4354095867e2bdc47980951539018e45280ff02c205dc031888082ef005407e886a82c3229407f88c10aae018c4408071104e2a6401641498c8223a207fc8a5002a21ac44980ff11d60e744c78a8f104d03fe09588e9002a21ac10e898f104e01c44608979067603fa095c01510d61c7412886f9118201c44c7882682531bfc475411b8bbe097207fc12b1101037643580151149032e57d88928087010c435406b80a625ca006c56b0ae61c8c65e800d05f2052423f40698252266a02dc13b0a5100ce0168837107220d406e8adb015e01a44f189ec80271bb453181f9170a0b8418f8a510756016c0b080e90026155c0194065868e239a009c1b502c2016c1708a51072a282c08d871d00260704035877312ba2182009c05b02c2282c08d858b10aa0de445281b50e3a0584376863d03f2016c1708a5107560e5418f8b8514c600e4350806b0ee61dac2e7857710c6032c032822b045a2b2407f81d50752198c32d8787002609da032c3ab036e06a43c3806505760ea208dcba7023621b2019ca9917be136441587ab0f521e843fb858d0065058602d82e114a20e5437681f9063e2e142c580390d422e9c0bb881f02c2229c063871d113a301c2e7417780b62e9c47481b500b60b84528839500721a843b9876b0aee209c0b385ad0a8a041202dc2e114a20eac1ca86ed03f20c7c5c2858b00721a8431e822300b6081447586ed05c20c7c5c282730ed6164c0bb85910dda298c413871d1bca27e43a18dc50b6a11fc205868d0562128442a4205872a207c0b088a7018e09cc38e83d7113905de424882880b7282c11182e114a20e540fc8b8500b6058447681af10dd016e11186ed03f20b8418f8a5107560e545c28a630b1600e4350863d04e61dac2bb82750b26099c453889d0e3a032c25d8177040a147c42a860906f21b3438d835503aa08ac02d843884cf0b84528839500721a842c581f9170a088c139876b0b261bb418f80bb04ea15dc31e896b054a233c4368b3b068e22d413389830562335a152c2e114a20e540d7886a84eb213446042738eee2d8c45342238dda00e40fc8b8514c6072a0eac2bb0559072e388837d09f61ccc39a865b0aca201a0e0c58b114906d60fc8b8511d505861cb89e480730ca401c81610a2a1bb40e087b10d8215dc2c9874f11d5066e1a38c7882ef25643a18569173d0586466817702c20ca443580b1033505de592816082eb2d2c3008a1903aa25b20b0c8e902c221ac0bb88a50072070436485cb11be29442c583950746224c6098d691442204c40d82a482c300e410e8015114a0ba40d182a711bd04de40d82a080f31bf4475407580a6) (q (ReplayFast.packedGroup 6 0x8ba02ac013112501360388719183201ec629404183f2379418f82e3009a31d43c240318dda07e431e8de50072010402a822d00ee31c401880831bee0c7c64b804c80ab07e46f281b703521e143ec80551bae0c6430980c7087d01560d481f91bca06dc3c28299009a0c7c0618abb05761282026c2990f961f6403886c905c2184c21f87e70e9a04ec1dc404183f200ec12783ff11ee2e2c0db8df705760acc3c3816f0f19002e01d8185045e002c1388732804f36e43c4818b0631006e5b1801a804b031c27b8af105c60b9422087d915b200c43c2401b8df6164c289844519260802006c8c10ac605c46a3854d1742137462b83910cea104442a800d18fe31b2006c6ed0006210446f8b57083a0642001c00300360034413802511d2009c02088a505262204376804d1182158c592886b1a8e0bb41a281571aaa063c2a68abd152a0bf446f88eb0e1a1fd2026c00300360104452829311020094474827d00821f3c4524041801a209c00a807110d6230402080fd11010106006882700e2230400a886b004a23a41c4801b00060c4402080ef11d50106312812e804f0094474800d104e009c01ec6411149009e001802511d234e443582ed068a2a54654897910aa23045778b10804b00f443580030036009c4528293001a209c44080250a9e0e2c42a89751346069c4f08da50e460d4c02088c100aa303a01ec0250006006c01388a505262204391800d05da0d1466d8a3d0112240401e809b013e23346b187010ec100960018027114a1c8c00d82e9009a23343808227004a0bb43a18761054100960018027114a0ba402688cd044e0034413801b052622041ad88c110d600942a789a301da0e2c0d380bb10aa25d456e89e111be0a843a38675152216e42c789f7116500960aa800d0006006c01388a5052622041ad88c105d221ac16c854f0d320e2c26e885512ea2b741a688df072a0f0420a8025116501360018027114a0d6c46082e913cd009e0018723001a209c00d801500e2059402b886b11820cec44080270ade02840904027804e0054435800d104e015c19d888100060bb403888c107c61c8c00d8bf9009a28c44a3404d801a209c2628da51199009e001801510d60bb4006882700e223043918a210df2212c3a0890f10aa2d341ca88d4804b0034413801b0c9a0134259808f004e119c0fe400d840a003403a88e8801b005445280211102006c001800d00d22304174829d119a153c1c5897110aa104456e8aa10202237a00dc063104e000c23a80d511d2018c4138003002a229408c8881001a2304488838b00350036001872306a601540068744803700544ba885501aa23a4031882700062294034802505d20464440834b0e46155c4d1897109b2069c208801b01b622cc54288df1726366414082590385036e0d3801512ea21540318827114a0d2c226804f026a090446f81ef036632c2012c015114a03544748063104e000c03482e9023218cc31d8025116623042ab854f15660e2c0d389751371035606d80d510d503965b188ea81b7018c41380030692036c654885481b70e4406d8063104e02c44e488c081b7018c413867501aa21ac06d88a5071223c442a8aef014e078405680b1001e230461a856315e5036e00182ed0cea0f8c54a8aef10aa25d416640d580c6209c03ac015114a008459340638dd2018c47480d511be01d4435838f01ee036c0938a151a6e0b7c33e8677139a1a1206dc00300ea21ac00a88a500c623a41c78d3911d62d8c2d9854e80eb018c47480db114a05941c483ef00e223041ca88e9000625e419d8881074623ac394807481b7000c06a806311d20d1451e890103b202ac42a88c115de12b206ac00301aa0bb4072816501fd035603188e910d600541c7811f10aa25d406a8b69118103560ee800310d6005445288e9071e34e41a98009050209642a7833f077a0bcc06d80d4823f018c474886b071e374c03188e910d60e3c69c811f11d62bac180865f0aa2159416e8316823f005445280db0a9d039600182ed01ca03fe54a88a481cb01c4460894700e2230403188e9071203a400183f507de0e5407f86cf023e0394475411f871233fc1588aeb142a0e9c2b28675141a043e1e8885481ff0e5403888c100060bb447480ff11d60e8c440833b14d103fe074872901cb039403ac2d1025d018e001872301fe23ac044801500e2059443588c1023e043c3ae894700c6178c0f184c709c601d2031c0ff0006022400a886b00e22304031816511d6043c1ca8947031227ac037811f0ebe1d7419d888105da1c8c10e88df07de0e1442a81c7058a19d41e8410f81fe000c044807111820054435810f1c26243c1198946821f03fc001808911d60054435812b00c60cec44082ed00e223040b2810f0dfa048655288cc821f1c8c1b28683021e285c26289650ce2254208fc0030e4628843a08121048e243a044c8eb000622940bf808881ff1d2403180030e461cbc07f83e3002a01c40b2886b11820cec44083a302422fe40918147070a21546458b9311e6172c08f88cd0a1a0aaa0a3c0ff002a21ac0318165067622041d183ee8243000c391884b11a6215207fc06300061c8c1a988a502320d14440886b05b203fc04b83b711820e2c02a885512ea1d141818d67121d03fe001811901fe2202031c0030e46015c45281191102) (ReplayFast.packedGroup 6 0x1dc2448bdf06c200fa008c00d0b96178c3748003108218f40028827118200443d28027114a301c1a38031110207e4009889305da28f447081a712360b04325822d00ee155c5ef8553025a0112018c3470006210417588e10f7a155c33c8bdf0aa6183a013c00d0bc600440018841000a209c1f18bf9004e2204015c2eb067a0c2c02c8c7b1535009e00685e300220f8c5fc8003108218f446085cb0f4a194c00288271762004c404843b11260bb405680250bf622cc0138df709e2254a013c855118208a4397839513be14dc1b28b4f0e8a097c12c800f0fe6337c23f8111092626542354025904e224c1768855015a08a40018841119a1bf4012839506ca2d3c33880bd001d00965288df705ca325c3d380d10272056a008c8c105d2304c06488a4801b1ba400188410c7a001441388c111be20fc452800d110200440128c13074629446fb8369140e02ec18a88cd0aee10ec28a8502804b02b441f88a5000621040b68a9f10aa029c4b8800f08223292008c00311be00444098b93003b0a2c3bf401180062104008805480371bf43e34011826e2882006c0031082001441388df107e229402988c105d60cf4056805911c20e140038a9b11d6304c37f8363001e176422f895f0d1214e41ec40059182000c4208071114a003447480050022006c46f801d11020ce46118763129223ac048809b1492224c01287430e82371440d8545054215d42fb8a990286133a012c6e90c7a0ba41d8855714f2059c54c80ed0e32034a00ec8df0006210403888a5006221544b982e9053a108200dc00310821ba431e8071114a172c62e801b110207e401880571bca06b43c3801d11d627e40ed8a6313e6058c3c6401d8006210437481f91bca1e1c5d880390c7a1a9c0988ba90cce0c8a00dc5cb00062104374863d00e2229419c8c230ec6069c47585eb0bda0f7c33a84890e821d14174854500fe2f7c54c8abd0d2a07dc6388d0c8023000c42088c1000a01c4452800d11d203a43918a6d112610b4440830d1845001600688e900062104460801b11021bb400888df16ae317400286d70db21b3c384872314da224c1708b95170a0eb4502803503de095455680bb0fb223342218b5d116606844fb86730c610016460800d11d2001400e80031082230400688e90036220403888a5000a1d0417486ed00222d5c4fc88eb11be31740af87450a8a2e8401380bb053a233407484b90d861b1c02b81ad0f0a07a42bb89f70a4a2df2002c0031082230400688e900362204376801116ae237c62e8675184a001425c86cb0d8e12ec25f85eb0bd223343c3841509aa1c043f788b31a12068405d85070a16144c2bb8bab04350016001884111820034474801111be00140dc8a91004a1d0c5e18568804b23a44608071114a2f0c17440058cea000c42088c1001a23a400d88810dda00445ab88df005601c445280e900ae32fc2e488b3004a0684466870100be0fe439e800505da010202fc8d10e85015e001884118ba01c445285ed0bd6105420d867513f21d043a2801d11d60ba42a286cb097e057c03f897b187a0a3c62986790f2d0106474800310821dcc39e800506ca284c137401d91a21d12008c8c1001a23a400d888100e2229463f8053003a00444a480bd099e23344b2829d0e8100464608071114a0034474801b1102007401580e9177a014c63f85e30006210418486e3013e0044007402b91820034474801b110201c44528003108203a402b85e318fe0074020830f05e202dc008c0110056098c30088b31c96258c5c940419302079c4a482f100810076029800310821bec38088eb119a007414e81370e85015e001884116ae230446f800d11d2006c44086ed18ba01c402b815702c6017c51e830f11260b5c13c8945187a1e240d681b106a1017e00188410dda2d5c0b1815711be317403881a7005207b45d7800f04d622cc01280910132027c4668789135a0d442898cc51785015e0748bbc809b00d43c7401b80e22294074833905d6308c3b18703034e23ac373801b008217740eb81950d7a066446f8523072a224c38b88eb000621045d788b3088a2c0c31840418052000c00781ed013e023200dc071114a0ce46118029034e1c0c1758003108209ac317827b00fa356c46f88930122026404f8c5d15060ccc19887610822105420d810d078a09a44598c67059e0a0c02f847f0e42133c30c8623010100360018841118201c4452800d11020ce4175804d00ae21545dd8b5711be31742b18d550082051446688b300c627b400d8069817630aa031c41b1aaa23342b18071114a000c42088eb0f3e1ecc38688930bce0ef429181331896084c201404d9182013402bc39102e101360018841118218f4006888105d601c4452833910aa2eec46f85cb18ba013450e86770cfa018c0e981e5001e02442a686e90c7a1f4c48387c303e6184403b805680c7230403888a5001a308c4404057845631c4161404d8006210431e88c100e22294006888106720bac5dd88df18ba01042f38d470ac62302020c1c509b5003646080710006210400681f9007200c4020803b11ee0a441938c53018605bc6fb40418006210401886ed03f218f46f28039008229446eb831905c6184c06380c3087e0c8c3ec8291009a1e12020c003108200c437681f90c7a00e414c804101860134041803518a2)))) (q (q (ReplayFast.packedGroup 6 0x10240e08c4082b7071c20581c31881025e660815e808f30ac02380970aae2f0c5598abd151222b2039cb2b135d016e039805b02b5081657f819e84031e2411781a38346314a0f6c6ed018e0c7a0a0c203025205020f4c1ab038d06361018129135d052e0b3894a820b0fcc0f440c3807602fc06180c7045a063420c878881e705840e340d587c601c40c3814b025500c6332803081a3041406840b989022c82056cbfb015900060958001014d02b63918224800300040a688b30162321c4134001800623a4000814d0172048c33a856f0a32237c0f6882707c607dc4a380d509d603f420881fb14f62a2a000c8e903da209c0a683e302e600042be8bcd1296151407986e70e121c8c6dd8831128e03b460f8189015900060f6882717ae0002079cbfb0e85034e24880d2800307b40a688cd104e05cc226850f01e603b4100877f11aa0af415a83a7074636d4000858684031314413817307c603f43828ae70a8a2fec48941f7814e059454f41ed816205320f4c063128d005e00b85ef0bda197434341e789d235f20f2c16100f2073a0f1c16100f208fa0efc2ed16562d320eec8430072220a0edc1c1037e01b20eccc7f0499067e0948203038d038e28780e282a717740cf414f9c12209a069c0d3029e054a0d4c4c50a1a01e40b081a916f907563aa8302818b151406240e3898a038a0a7c14f03a903e637180f906cd07563a4859e83a71d2435a41cf8eca23aa0e3c76911d507163b588ea8387165c47541c1879a23aa0dfc3cb11d506de2cc88ea836b173447541b387a623aa0d8c75b11d506be37d88ea835b1c9c47541ab8e4a23aa0d4c50f128104b6379812c831b191c352413f8de604fa019c341006502460c6809083470ecc3be41a1802a0eda0cdc68905510666375846280370a1c00d404b8682012a0cac70b0ea1064635f8314831f000c0d14041850e010201ac5d7006905be2b4816e8317000c5ac4187829a226a0bfcc7f04da01220bec00710d505de3a1874104120a82016c02d173213b42234175856e0e641f541718dba139430040e18e0a03842ca8504811315cc044414186720bac1ee8141066105be17487210e8505b6195846a82d31d243bd41618b2623aa0afc95f0e8100d601a808282a3131c390824c829b0f8c0a3c00501b905161798d1a828715b45194139875a1aaa09bc42f03bd04d61d68d4e82672b845858701088d04c642c86af1a920bfa093c005024d04be440829d119904ae00a886a824f21ac47485091181048615c88a4823f08e4440411182220e841fa8cff08b2283208dc42b040e0062088c38902d20fbc0ac824a821b014c60841078356268a082c42f1541034638080d082032e6447f8c7f155e09940834041841e01045a940ff98261be207ec34f010d03de44981bd0225039e1be89aa81b70ba4268401b986a00ac17c88c7102a003400d40d785de397a06ac6d902f9034e262830481a3054406b800e813f31fc0298c23049a027c4a440c980ae0bcc21b40c5837219fc1c88a5c80330a1c00c40c18c86085c0fc81be817b030407640b7870e2a8a056c7190189029e001884081370b2c5f58600813321d41ea88aa80d701ac42a409582ea2152048c26b039d023e4ae88548113270c42a408781ce2152041ca1910a902064dd885480ff1adc42a407d8236215203dc7fd10a901de56e885480eb32e442a40678c062152032cb4b10a9018e5a7885480bf299c42a40599776215202bc2c710a9015659b8854808b27bc42a404184ae215201fc26b0d3900d63458854806309ac34d402b84b62152013c28510a90076349885480370a0442a400d859e2152002c8c1000a0034474801b05ce229200dc82711d2000c420801d11be2d5c09e801a804b006c413401d907e209a00dc06510a900364608007001a001441380031082007401288550036229441f88df16ae19e400188410f7a31742a98bdf0312115200dc01b004b019445282290e8200945fc401d9182001c0068005104e00743488b9f0e42019445280c911d6009605380ad001e0bbc7068a30803b19d442a801d114a000c4208005104e20fc46f8b571182001c2ab84d90d8e246200ec00700372154008c0030039001e006872f000a209c4608011114a006c47580c9000e00941c28c8a804b2304114874505420dbc1c2889310aa079c21a853c8037094400888a5045205843a185450542199400d80948023000c420883f068e0ba40d7896b11be029c0b0840f0cea004438e8763020a274c0cd82a110aa2cf433288b30036260c0434011835e0d1c174896b081e0a7c0b0883f000600443a18dc5054215a4332868d182a0b4c1f0804b0f7a195c5274011800600d2006c005104e2304001800d0022009401588a5068e06bc4b58161081e0a7c0138031006b1c7c390873b08fe2e7c03382d280630d1c01381af12d6103c14f81610bc6000c3a18dc50a8a0a842b4868d182a0b4c1f0804b14fe22ca013c71d004d00ae0128011001a23041148027800621040b087430cea15a448d8a90804b004400685cb0bc6000c420863d000a209c4608027114a032447587a50056220440480131226061c012402b800600ac4204027904e0d1c013888105d6308c3de8557032a294c04a4027904e237400188410c7a172c3d281f9104e0d1c47081b90cf2246c1ef896f045a) (q (ReplayFast.packedGroup 6 0x8e05388df0c8600ac0068545042e370433a802280c32dac435402b801a051a013c00d0009005e3958092801b005c053800d0056001c46f8027016201bc50a82210cee318c5a48cff11be001c4b0861f02b220ea015c0a7002e001c41388df00560e242138d43044233fc6268c6319ed00ae00688a4804f237c1c480b100dd005e00b800d804e013400680b112d6029c46f805701ee21aa013c107014e237c00680b1045a086a006c107017e0454053804d010e00340558007009a22044a38bad11260bbc042842d0bb9003617683530156146405983e3128e2eb400480810056043c013800d07ee205403082330ada024a05fc0c3009a02fc092c08710d502fe05f8826810b0df404240bf9102029c1f1816302ae22cc46f8643000e1b9c02681a3186600ec53080bf04010456061886a810f0ce40434107809a23a4174856f19820732061c0a711be1784061408f91be023c05340c38186083447440c3904e029c45988df037a0c0c46f8643037a1b240268ac1030a29dc6d1828d16f2199a049c6d90e5a2a1a048c389042501c60388429084d01c64398885026a04fc44e404d80e20134122800711be000445280a700060014474856f05d202443a387c50a1a146c4138675128e22cc32b88cd088e246c01d86e515b22202026c071048a001426988df014e06e40c58007000222940838827009a059c04980c311020ce44a380ed01762b5a061c00711be029c4138311019a030c071c8cd01c622ca083c245017302c4002409391be06e40b380070a961c643218679123625bc3408a79164101ce0d0882680bb296400440318dce0b6408387570375005e00380011149001e46f8007006201cc08a8017014e00142698643043e059c497855d01ce1c6453c8bab01da31dc05c867d09561fb43cc87af00ba0494049852c804b01e40d681b7038d005e0188115004a005a08ac86b00e634e4003408f837a3732039c07311d2023c002407380e623a4047c031002e3014536808e821306f408440899a8a3704181871914f21b2416e890a80e721ac46f80a7000e06f408488c0806300c4038c8df014e190c09e4031814e08740398071035e005c00388e9000a301453687410e863304018890f028226bc0e781c1037e1674262819b02a60852039c86b00e6022446f40f1906e008443b4073802e01c40d78c0514da029c52c8893006201ca062cb1f18761e72044c0a7047223a2038c01711be029c0dc8071114623a2038cc0514da1d0433a8a1c802f000c0538007002e018e63588a4802f03c407480c514da1cbc00388df114a01c40c3804301fa02240948017112602cc10480630366003c23f81151ad1005e0b9836f02ea302c60e8a9b16921e441ca8cc90fae201400b40f1841e061c078810b8162209a078c8a50086001a00bc64302e61c6406a807101e2042c00b855b1365042e01d8bd5030903c6321836f18120a8c3ce8a5b0ffe30942f587850d761b1c08582528187190c01d80c301e102e62a485b10e1a02e467640c5814e04ac47440498dba1314024406f844a2172003c00302be01bc536822301ca1be406280070261031653680e5081203140e285b50e8504c611180e51656076c0c1815f081e080c111800d11be04c469d886a82bf088c0bb8339048a057a018c7411b8a00c20bbc177110104c6098887106e621620bbc22301ca01bc53686f911be063c0be415f844601bc0728a6d02ed03ce03c80f280df000c03740c58812101c0bd8a2280df23a405388df00de057c1118189038603940cf83f3018a071433f889306f604a40dc864301ca246c5a081b510d6100c19c83dd064210320e1c15f00de062409488df044603142bb81610372190c33f88cd0dd61ffc5238c8d10d61b1c17583391851062611188df01ca03140c481c50386100c33f8881123607b20c4c8df0aee058458b86431102233406384f50d8e3232062c0e5072a080c0ed81890372190c33f87ff11023504556886b119a001428680c5011506261018161072a06e4321867f0ffe07f4440406f814e088c072815f00de050414b886a80df237c11180e500de06240e286a10386100c440803903db06bc0e386d707e6224c170822b10d6001411b85190a1a195c22388cd0c5a07bc0f6422b838a1a8401c81af038e0fcc596889283871a840da80391101062644080e503863104205840305120554115886b0e320014059816301da055c4aa80bf0f1a06243c3406f91be088c44081db00de2cac1ca864307c61bb444982e113e6298c6298c33187908ee002886a82bf209c111815f0452220211cc1b90c8619fc69f415f91d2029c0af882711be08e469d884c8473001446f886b071a24920afc15f11d108be0d781ab032626ba0afc223045e209c072896b068e057a11bc1c50b821a842b685670072064c23f422f814e237c116c86b04570e3c492422981ca25ac1a08203081103d62868161035203d42e04227816604a451d8954844b0e3c2934223814e04ac111812b028e23a453686f88447304c474412b914a051c11188df0256209c0b28a9f07120fd41f782b7057e0e54112810511250896388838904420fbc399839b0cee33fc4b04223828e02c406e42218aca0b5210dc5e110b1085e0be886c80c706cc03141e58db20792109c37d1109083e2698146841306cc02a415f881e) (ReplayFast.packedGroup 6 0x9e0218049104e017c030838b002a014c08088a500da019c02a870301c6017423f802715f620c2036c0530342036a030c04300921c0c41380e300da0154033806108fe131c0a8808d01aa2172036c86b00c7014c080810b012d018604f886a80bf014c030805f05ea0844098807d101e07ea030c0e3026a020c381894f001e0bdc046404991d2002c021800d802a003438180e3014e0e3c59f8cf517ea33fc18385650fca224c0d38659004e02240264043809200c402980ff014e010c031800780a63014003404381c601040214057980a01aa021c043180e01aa020c04101350126018806d0092015c030895480932204018807700da0384024882700060d3c51e80a7114a224c0908abe81c3014c0c040d7814e21ac1c58afc81a7029c045cb0d10d501de01880771102033402988cd0e02131406b894680ef00c4036c59b00930124099813500a601b406d80dc80db012409981a7104e04d408a807710d6268c4178a7910e9012609a80530246038c09a804d1102033408688270a8a139c2708167119a1c045734041826a014c2748744807b034c043403b9c96029a019c337125900c64748b27001500760ae804c802f029c44088b3104e00ec6c18030801b19d45aa80088017005c435800b11d202c40068947104e084417580e300ae00cc0a5807d003900ce07181ad098e093200ec08908fe0074026400d81620bac38180e3128e015c10881a5007a00cc1c88aeb028a151434f8261001a074c0a0403d8422015c41380fd02d20bac38180e300be010403e803d03a611fc0a080490ace14e428680e1011601b20a5c1f711490516452888d112500ce4138033014d002e00588e8822f15140a5400b802e21ac005870304060f74108894680d30ce417580690661002e00b886b016203f441380a71c961b9c38582eb067201641c887031166002c01d81ef17960f741ca8116800331cc00040d181a2000204bc1d90001001e00380968287050c0004035806a000209bc137000105060bf8000805b00b4000401b80360002080c1010001027e04f80008237046c00040d781ae000204dc09b000101060208000827f0a54000413d908e000209acbeb000104ce165800080ef01dc000406b80d60002041c0830001025604a800082630a1c000412b855e0002092c2c900010436086800080b30164000411983a20002046c08d000104563f880008223206c000410b83fe0002029c053000104261038000820f001c1af409d813a0002067c0cf000103f6136800081ef1d9c00040f591fe0002077c49b0001038e63f800081bf270400040c9926e0002061ca5500010306324800080330064000406580ca000205fc0070f9902de46d8000815b30d4000407b80f60002050c1790001024e4fa800081232524000408f81be0002044ca2f0001021e6b28000810b322c000405f80be0002040c981000101d651a800080e7001c3f0407192ca0002037cae30001019e344800080c307ac000405783ae000200ec01d000101563478000809b180400040458bae000201fc42b000100de07281ad0409009e2638144802f21ac00b810a804320fc000401791d2005c4358021006e0e4401388a50572379a013c391007e009c419882f02ca0442013c00104da31fc47f826503c2009c2ff8447086202ac0f3800f014203d40d88132807f0004320855d10660784105849a806f03a407e8001059606bc63f88ff04ca019c03d847f035a131c26780d7001d009e00081af18fe23fc0f0849b0bfe189c2188193007d0086000801710d61c2c01080270722381439a826d0a8a01c4176800d006e21cc0b280b6806f03bc44c816b113900ce28b88a4804f0004385802703c2126c33a8036804f20cc417838701dd008600080e905962844053821d069e01d403880911aa1005e053886b0002005c1368021110222cc01d816b119a2f240d440219102005c373870b00420e445758d1319fe15943e9816302ae309c3fa8961018e0202010c00107c631fc165894705de021444980090035005e00083e318fe005c0d78ba711260bb41f98b2b00121b8c1b28947032e05c200bc0010aba38143d98ba7015619d444980b30036003a006c00118fe14346758416800f178c000c017001a001c5b78000802f0184452807300aa237c026884d0112005c03f8086802f2134013844b11be00841a0800d000e0134019863f1bea210c45a80f70a3a015c0aa893100de005c022403391be08f42f088ce804f001c373802711be13b44ab89dd089203dc226803281130154039884d11be0134064808781ee029a039c88100e6213402a408183ea0c6202ac8df004e0034003808100aa061c41181671a7206844618375111201cc43b8119106e376c0444073831e237a02ac081001a0134003808700aa01cc6a98375015a221202ac04d011e237c05380f7077a015446f80f70c86370433a890f1c2502260de8088811f001c44b800c810f023c040c027118222940268125004e2304413800d014e059c040888103f2021c47b8cc90309021e006800711be03340604081801a29e4440800d000e0334071406f801a252c00340178a8a005a030c8c1004f134c01380a68057134c11d4027804e08ea011c7a900461e1a013c8df02120032011c1f105c624d2006c00d1182009c030800d11be029c0118dfb042d))) (q (q (ReplayFast.packedGroup 6 0xf8c097888109da00e458d812d001a1d346d0401589a60072007c003112e00aa006c00b00721a9c0fc86ef03461e3460c802280072304001800f000e0034459400f800e003a006c00b000e11244ab83410c7e2332001c8c1001a21ac00185610016001c086890f0caa22045a3807a801f029c7338826801b000c006800b000e21ac6fa88b51186220c0ee88430d4e004c58d8911015e22543a683b5071636844d180850f1a006c4018db2801b000c0038015001621b4416885910be206401c821f19e61a9c65040078032001c00782e900960064006800f00ee15840be4019800e02e400380190042003c4358031004b01fc44988c106ea34b2010c00f007e147409e80fb012a21ac1c5886b001e00fc07d8071016d006600c800f0042018402b4021801621ac44080a7118200e400986a717be016a00cc00f0032166c02b4007801e001c174802102de044423f400d841a003a003c00d004a0014003800e804b0034002800d001e009419c803c804b00fc08f8087121e02ac048808e8003010405580b300010036007800d003f034c02b400d801a0076413816710d623040538719008d00360078019001a2334413886b003a045c086401d961a029a006c03f00a6131404387050ad615cc006847f0dc6023c01489e28033047c01f800f010e243c4358881168e023a007c8e9003a02e400e8019001e007c0ce400f801e00fc084813d10d6029c04a838f045200ca00cc01d004a21ac053838f1c1e006200ec01d004b23045b5823a803f003c072851302c21fec0ed802501e606ac23f84af024e16f200ec00b001e042401b844b003a007c01785450ada00fc23f804502560e440558091009a19d40ef8048805f03940178519021200fc0928acb128e1b7437086d90992024405980ad006a08c423480510b8d00d600586690cca06940c689af037e086200fc00f003a042401f870b003e15142b6847f02560e4439a401f801e007409286dd00b1007600580370896003c084803f014e007400f856d10d60e3c23f8045161a0c1c03281a70099007e00780e50a32042401f812515961b7436c84c9016a007c014853b08d201340ed84af0c1626ba00ec00b006e112c007804f0a32042401f81250dba132405a801f005211a4257847f003a00d201bc00f006e015405980ab00020166055803f128e024408d801d8722007202ac087009f151459f886a806f14642628143021203940b080790ff611fc0ed81e8801f003c47440198a3a00fc04e80af027e253c5868018801f003c05c829a801f23a4005802d001e028c01b8826807b02044a34037806e0ce417580591c0a04a41018068806f059c2ae83e3174e33cc466894b0afe002c0b38881014e00e406387191bee36e414c80c4805f04644a3402d853623a2007c8e9001e001414d400f8536209c055850f098a02cc01f855d02ce2b9c03c8e050f6604cc33a80ad001d005e435838d1c050036022847e8017017c0058147001a00bc0168017006e00f4027838b00aa0b6c02e4055961a20c2027c00b006e00f402a831110d60e2c69680f11452222201ec0370e06038c09a810d0a8a21ac01e84d909ba12e4208808d009a0bdc0d3811300e900de02987030016038c17989dd077a03e2017c063005e034c00b800d00161c0c413813500ae01dc035810d00da059c292854501da02ec2d6894b0aee23345be85030dc218745ee402f802e003407b802f04063014117804f006e11fa027c017001a019c027402f801a005c027800b005e029c586817c805f003400b804f0182002c413814f005e01bc01389710faa155c54c8411094605b2037c86107160682027c0f70e06002c071813500ee043409b806f13c6023200bc05f002d00b6016804f019d0156005817c8043014c02a8570801b0034010807d1102002c4a1823a80fb002c0a3807785d201aa010c021164e23a2037c5330ae901b602987450016038c06f849701410036031805f001a005c02b8067801601864358031871634b4460401791d221ac5b5803c801b002c0028031001a220406b8134801b00c40068881019a2334030886b168e014c3a280e3009a125c0f3400d91020334466803100ce00f402980e3001a00ec43582d90e8a005c20881030099005e2a28ba1002d019e01e80f50192037c071806f001e03bc0d3841100ce075442c406780ce268c052406781c61c042668235011a0bec4d1885a80c7002c0a3406181a20032018c03100bf002c002403d80162302018c8e91bea21aa013c38b1a590086005823a802b37d4414884314f222d2006c70101c6030422288b90185002e010800d0016009c0388062801b037400a802106821c0c00680a9015e003c1088d97019621aa013c70300a6005426381fb01d60232010c0150162037400580070016014c0c08027001a0054018802101960292018c0150a2200f4001800b004e0034029801501c61444262841705ae0084018838b125a20bc09c88308063216409c885a804f0f8c1a980090016009c097891e804f005426280af00610036005805f001a038c005804101b90036005800d00c2009c1ba889280c304d40718083002a006c4b6403181c61c0443e400d81c60104435400b91d200c4006800a80bb24b40534049961e1cda021c0e507e62cac0ad40278d5e0c0200ac061002a229401380070091) (ReplayFast.packedGroup 4 0x39c4828565002500560058a4100060e240b286e907ea109c1478cff000e20d444388ab0e320afc15180e7017a072c3c685650f0e2b0c0f98610802300140038104801f002c001800d000e00140048427072a0e2467f844903c6089c082800f0022039c08e89050aca21e4009c19900e50046005863b071233fc374888b10e210f412480be801f0264443400d904e000c00880050002052400140098236251a003c827000e07dc0014007904e000c0a68165000a0004474870b07120fd439983ef056219d41ce88930166043c4aa400380062292002c0dd0007000c00383390102251c00240079102002c053821d0006001c1f18013000a19540048093128d000e001800f001a08a4001800d001e002c0728007089222cc0538881001607e401c86a1002a23340b080790a2a07942804015801618ec374843d01b2064418d84a9072a1b1c0e481c4801b003400a80a6801b001c001800f014e0034094886b161a22cc41386f714ee0554021400f8006029c00780a70006005c005870b0c7a1ba4003886b071e285467f8aeb116633d408380bf0fee06543a7843d0276162200ac003001f022c03b88e8801b2c9c4354003805a007c001800d004e00aa006c003001e134c086886b0a8a2e8400a80e9004a002c03580a7000e00ec459810d0a8a)) (q (ReplayFast.packedGroup 1 0x12001c14d00050006001814d104e000c0fb8005000223a40058007001a0014004844903c6000c2138395001e004400a8c8700160e2467f88311072) (ReplayFast.packedGroup 0 0x180010162))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478454 : (runProg 6 (evenMask 217) (s2478454,get4 s2478454 0) p2478454).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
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
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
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
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1463 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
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
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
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
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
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
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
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
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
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
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h28 h44 h56 h58 h60 h64 h74 h94 h120 h122 h188
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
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
  have u78 := (R u14 Z652 14)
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
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u39 := (R (R Z4124 u56 56) u120 120)
  have u103 := (R (R Z4125 u56 56) u120 120)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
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
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2478454 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3813,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z940 u3 3),Z1651,(R Z2592 u122 122)⟩,⟨⟨(R u71 Z361 71),(R (R Z4046 u56 56) u120 120),(R u71 Z361 71),(R u71 Z361 71)⟩,(R Z1124 u94 94),(R u37 Z1906 37),Z2772⟩,⟨Z582,(R (R (R (R Z1311 u10 10) u28 28) u58 58) u154 154),Z2217,(R u121 Z3039 121)⟩,⟨Z803,(R u14 Z1512 14),Z2392,Z3317⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3948,(R u65 Z65 65),(R u65 Z65 65)⟩,Z973,(R Z1735 u33 33),Z2633⟩,⟨⟨(R u65 Z424 65),Z4073,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u71 Z1165 71),(R u101 Z1941 101),Z2806⟩,⟨(R u14 Z668 14),(R (R Z1366 u28 28) u155 155),(R Z2270 u124 124),(R u121 Z3137 121)⟩,⟨(R u65 Z853 65),Z1559,(R Z2434 u103 103),Z3386⟩⟩,⟨⟨⟨(R Z164 u3 3),(R (R Z3995 u56 56) u120 120),(R Z164 u3 3),(R Z164 u3 3)⟩,Z1017,(R (R (R Z1788 u3 3) u33 33) u39 39),(R u60 Z2661 60)⟩,⟨⟨Z497,(R (R Z4136 u56 56) u120 120),Z497,Z497⟩,(R Z1205 u56 56),(R u57 Z2076 57),(R u57 Z2923 57)⟩,⟨(R u71 Z736 71),Z1426,(R u101 Z2322 101),(R (R Z3206 u94 94) u122 122)⟩,⟨Z881,Z1582,Z2484,Z3545⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u78 78),Z4025,(R (R Z295 u69 69) u78 78),(R (R Z295 u69 69) u78 78)⟩,Z1060,Z1856,(R u37 Z2714 37)⟩,⟨⟨Z538,Z4156,Z538,Z538⟩,(R u57 Z1248 57),Z2148,(R u121 Z2944 121)⟩,⟨Z768,Z1490,(R u14 Z2347 14),Z3253⟩,⟨Z905,Z1605,(R Z2537 u97 97),Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3821,(R u65 Z21 65),(R u65 Z21 65)⟩,Z948,(R Z1655 u94 94),Z2606⟩,⟨⟨(R u71 Z368 71),Z4056,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1129,(R u37 Z1911 37),Z2784⟩,⟨Z599,(R u74 Z1317 74),Z2221,Z3105⟩,⟨Z811,(R u14 Z1516 14),(R Z2404 u39 39),Z3322⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3958,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,(R (R Z991 u28 28) u148 148),Z1751,Z2642⟩,⟨⟨(R u74 Z470 74),Z4078,(R u74 Z470 74),(R u74 Z470 74)⟩,(R u71 Z1172 71),Z2029,(R (R Z2829 u39 39) u56 56)⟩,⟨(R (R u14 (R Z677 u10 10) 14) u142 142),Z1385,(R u37 Z2278 37),(R u121 Z3144 121)⟩,⟨Z865,Z1564,Z2450,Z3425⟩⟩,⟨⟨⟨Z184,Z4000,Z184,Z184⟩,Z1021,(R (R (R Z1814 u67 67) u97 97) u103 103),Z2676⟩,⟨⟨Z505,Z4141,Z505,Z505⟩,Z1213,(R u121 Z2100 121),(R u57 Z2927 57)⟩,⟨(R u71 Z745 71),Z1434,Z2332,Z3211⟩,⟨Z887,Z1586,Z2488,Z3599⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4029,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1075 u69 69),Z1866,(R u101 Z2736 101)⟩,⟨⟨Z546,(R (R Z4163 u56 56) u120 120),Z546,Z546⟩,(R u57 Z1254 57),(R u74 Z2161 74),(R u60 (R u57 Z3001 57) 60)⟩,⟨(R u14 Z772 14),(R Z1497 u94 94),Z2358,Z3260⟩,⟨Z909,Z1614,(R (R Z2562 u58 58) u178 178),Z3670⟩⟩⟩,⟨⟨⟨⟨Z35,Z3854,Z35,Z35⟩,Z958,Z1712,(R Z2616 u179 179)⟩,⟨⟨Z387,Z4060,Z387,Z387⟩,(R u7 Z1139 7),(R u101 Z1932 101),Z2797⟩,⟨Z637,Z1341,Z2253,(R u57 Z3112 57)⟩,⟨(R u1 Z828 1),(R u14 Z1520 14),Z2411,Z3328⟩⟩,⟨⟨⟨Z155,Z3983,Z155,Z155⟩,(R (R Z996 u28 28) u148 148),Z1755,Z2646⟩,⟨⟨(R u74 Z482 74),Z4109,(R u74 Z482 74),(R u74 Z482 74)⟩,Z1182,Z2052,(R (R Z2853 u103 103) u120 120)⟩,⟨(R u7 Z714 7),Z1390,(R u101 Z2304 101),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z871,Z1569,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3445⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4009,(R Z188 u67 67),(R Z188 u67 67)⟩,Z1041,Z1822,(R (R Z2694 u120 120) u124 124)⟩,⟨⟨(R Z515 u3 3),Z4146,(R Z515 u3 3),(R Z515 u3 3)⟩,Z1225,(R Z2112 u97 97),(R u121 Z2936 121)⟩,⟨(R u71 Z751 71),(R Z1446 u124 124),(R u14 Z2339 14),(R (R Z3233 u64 64) u191 191)⟩,⟨Z894,Z1591,(R u57 Z2499 57),Z3632⟩⟩,⟨⟨⟨(R u7 Z335 7),Z4034,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1089,Z1870,(R u101 Z2745 101)⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R u121 Z1271 121),Z2188,(R u57 Z3011 57)⟩,⟨Z776,Z1504,Z2369,Z3293⟩,⟨Z919,(R (R Z1630 u64 64) u160 160),Z2568,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3942,(R u1 Z41 1),(R u1 Z41 1)⟩,(R Z968 u67 67),Z1728,Z2624⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z4067,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,(R u7 Z1149 7),(R u101 Z1937 101),(R Z2801 u120 120)⟩,⟨(R (R Z647 u69 69) u78 78),(R (R Z1362 u28 28) u155 155),Z2260,(R u57 Z3123 57)⟩,⟨(R u65 Z845 65),Z1555,Z2420,Z3373⟩⟩,⟨⟨⟨Z160,Z3991,Z160,Z160⟩,Z1002,(R Z1763 u97 97),Z2651⟩,⟨⟨(R (R u74 Z491 74) u78 78),Z4132,(R (R u74 Z491 74) u78 78),(R (R u74 Z491 74) u78 78)⟩,Z1193,Z2064,(R u57 Z2919 57)⟩,⟨(R u7 Z723 7),Z1421,(R u101 Z2313 101),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z877,Z1577,Z2473,Z3500⟩⟩,⟨⟨⟨(R u14 Z264 14),Z4017,(R u14 Z264 14),(R u14 Z264 14)⟩,Z1051,(R (R Z1842 u44 44) u164 164),Z2700⟩,⟨⟨Z525,Z4151,Z525,Z525⟩,(R u57 Z1239 57),(R (R (R (R Z2140 u10 10) u44 44) u58 58) u170 170),(R u121 Z2940 121)⟩,⟨(R u14 Z761 14),(R Z1470 u157 157),Z2343,(R Z3237 u191 191)⟩,⟨Z901,Z1597,(R u121 Z2523 121),Z3644⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4042,(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z1102 u150 150),(R u101 Z1891 101),Z2760⟩,⟨(R u74 Z576 74),(R u121 Z1279 121),(R (R Z2195 u44 44) u171 171),(R u57 Z3015 57)⟩,⟨Z791,(R u14 Z1508 14),Z2383,(R (R Z3311 u120 120) u124 124)⟩,⟨Z926,Z1639,Z2577,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3816,(R u1 Z6 1),(R u1 Z6 1)⟩,Z944,Z1652,(R Z2593 u122 122)⟩,⟨⟨(R u71 Z364 71),Z4048,(R u71 Z364 71),(R u71 Z364 71)⟩,(R Z1126 u94 94),(R u37 Z1907 37),Z2773⟩,⟨(R u74 Z584 74),(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),Z2218,(R u121 Z3040 121)⟩,⟨Z804,Z1513,Z2394,Z3318⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3951,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,Z976,(R Z1737 u33 33),Z2636⟩,⟨⟨(R u65 Z430 65),Z4074,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u71 Z1167 71),Z2011,Z2817⟩,⟨(R (R u14 (R Z673 u10 10) 14) u142 142),Z1378,(R Z2274 u124 124),(R u121 Z3138 121)⟩,⟨(R u65 Z856 65),Z1560,Z2435,Z3388⟩⟩,⟨⟨⟨Z179,Z3997,Z179,Z179⟩,Z1018,(R (R (R Z1791 u3 3) u33 33) u39 39),(R u60 Z2662 60)⟩,⟨⟨Z499,Z4138,Z499,Z499⟩,(R Z1206 u56 56),(R u57 Z2080 57),(R u57 Z2924 57)⟩,⟨(R u71 Z739 71),Z1428,Z2325,(R (R Z3207 u94 94) u122 122)⟩,⟨Z882,Z1583,Z2485,Z3546⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u78 78),Z4026,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,Z1067,Z1858,(R u37 Z2716 37)⟩,⟨⟨(R Z540 u67 67),Z4157,(R Z540 u67 67),(R Z540 u67 67)⟩,(R u57 Z1250 57),(R u74 Z2150 74),(R (R u121 Z2945 121) u122 122)⟩,⟨(R u14 Z769 14),(R Z1494 u94 94),(R u14 Z2348 14),Z3257⟩,⟨Z906,Z1606,Z2541,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3823,(R u65 Z22 65),(R u65 Z22 65)⟩,Z950,(R Z1656 u94 94),Z2607⟩,⟨⟨(R u71 Z369 71),Z4057,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u7 Z1132 7),(R u37 Z1913 37),Z2786⟩,⟨(R u14 Z605 14),(R u74 Z1322 74),Z2222,(R u57 Z3106 57)⟩,⟨(R u1 Z814 1),(R u14 Z1517 14),(R Z2406 u39 39),Z3323⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3980,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,(R (R Z992 u28 28) u148 148),Z1752,Z2643⟩,⟨⟨(R u74 Z476 74),Z4106,(R u74 Z476 74),(R u74 Z476 74)⟩,(R u71 Z1174 71),(R (R Z2034 u39 39) u56 56),(R (R Z2830 u39 39) u56 56)⟩,⟨(R u7 Z707 7),Z1387,(R u37 Z2281 37),(R u121 Z3149 121)⟩,⟨Z866,Z1565,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3427⟩⟩,⟨⟨⟨Z185,Z4001,Z185,Z185⟩,Z1022,(R (R (R Z1817 u67 67) u97 97) u103 103),Z2677⟩,⟨⟨Z509,Z4142,Z509,Z509⟩,Z1219,(R u121 Z2102 121),(R u57 Z2928 57)⟩,⟨(R u71 Z746 71),Z1437,(R u14 Z2333 14),Z3226⟩,⟨Z889,Z1588,(R u57 Z2490 57),Z3608⟩⟩,⟨⟨⟨(R u71 Z330 71),(R (R Z4030 u56 56) u120 120),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1076,Z1867,(R u101 Z2738 101)⟩,⟨⟨(R (R (R Z567 u10 10) u28 28) u140 140),(R (R Z4164 u56 56) u120 120),(R (R (R Z567 u10 10) u28 28) u140 140),(R (R (R Z567 u10 10) u28 28) u140 140)⟩,(R u121 Z1265 121),(R Z2164 u122 122),(R u60 (R u57 Z3002 57) 60)⟩,⟨(R u14 Z773 14),(R Z1498 u94 94),Z2361,Z3261⟩,⟨Z910,(R (R Z1627 u28 28) u160 160),(R (R Z2563 u58 58) u178 178),Z3689⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3866,(R u1 Z36 1),(R u1 Z36 1)⟩,Z961,Z1724,(R Z2618 u179 179)⟩,⟨⟨(R u1 Z398 1),(R (R Z4061 u56 56) u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u7 Z1143 7),(R u101 Z1933 101),Z2798⟩,⟨Z641,Z1353,Z2254,(R u57 Z3116 57)⟩,⟨(R Z833 u145 145),Z1522,Z2414,Z3351⟩⟩,⟨⟨⟨Z157,Z3984,Z157,Z157⟩,Z997,Z1758,Z2647⟩,⟨⟨(R u74 Z486 74),(R (R Z4110 u56 56) u120 120),(R u74 Z486 74),(R u74 Z486 74)⟩,Z1183,Z2055,(R (R Z2855 u103 103) u120 120)⟩,⟨(R u7 Z716 7),Z1391,(R u101 Z2307 101),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z873,Z1571,Z2464,Z3488⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4010,(R Z190 u67 67),(R Z190 u67 67)⟩,(R Z1046 u5 5),Z1825,(R (R Z2695 u120 120) u124 124)⟩,⟨⟨(R Z519 u3 3),Z4147,(R Z519 u3 3),(R Z519 u3 3)⟩,(R Z1231 u120 120),Z2117,(R u121 Z2937 121)⟩,⟨Z754,Z1447,Z2340,(R (R Z3234 u64 64) u191 191)⟩,⟨Z895,Z1592,(R u57 Z2503 57),Z3633⟩⟩,⟨⟨⟨(R u7 Z338 7),Z4035,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1090,(R u37 Z1876 37),Z2748⟩,⟨(R (R (R (R Z572 u10 10) u28 28) u44 44) u140 140),(R u121 Z1274 121),(R (R Z2191 u44 44) u171 171),(R u57 Z3012 57)⟩,⟨Z777,Z1505,Z2372,Z3294⟩,⟨Z921,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2570,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3943,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z969 u67 67),Z1729,Z2627⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z4070,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,(R u71 Z1158 71),(R u101 Z1938 101),(R Z2802 u120 120)⟩,⟨(R u14 Z655 14),(R (R Z1363 u28 28) u155 155),Z2262,(R u57 Z3124 57)⟩,⟨(R u65 Z847 65),Z1556,Z2427,Z3382⟩⟩,⟨⟨⟨Z161,Z3992,Z161,Z161⟩,Z1003,Z1765,(R u60 Z2655 60)⟩,⟨⟨Z493,Z4133,Z493,Z493⟩,Z1194,(R u57 Z2067 57),(R u57 Z2920 57)⟩,⟨(R u7 Z725 7),Z1422,(R u101 Z2316 101),Z3192⟩,⟨Z878,Z1579,Z2475,Z3505⟩⟩,⟨⟨⟨(R u14 Z267 14),Z4018,(R u14 Z267 14),(R u14 Z267 14)⟩,Z1054,(R (R Z1843 u44 44) u164 164),(R u37 Z2703 37)⟩,⟨⟨Z526,Z4152,Z526,Z526⟩,(R u57 Z1242 57),(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170),(R u121 Z2941 121)⟩,⟨(R u14 Z762 14),(R Z1471 u157 157),(R u14 Z2344 14),Z3239⟩,⟨Z902,Z1598,(R u121 Z2525 121),Z3645⟩⟩,⟨⟨⟨(R u7 Z342 7),Z4043,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1106,(R u101 Z1892 101),Z2762⟩,⟨Z577,(R u121 Z1280 121),Z2201,(R u121 Z3036 121)⟩,⟨Z794,Z1509,Z2385,(R (R Z3312 u120 120) u124 124)⟩,⟨Z932,Z1641,(R Z2588 u122 122),Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3817,(R u1 Z15 1),(R u1 Z15 1)⟩,Z945,(R Z1653 u94 94),Z2594⟩,⟨⟨(R u71 Z365 71),Z4050,(R u71 Z365 71),(R u71 Z365 71)⟩,(R Z1127 u94 94),(R u37 Z1908 37),(R Z2776 u56 56)⟩,⟨(R u74 Z588 74),(R (R (R Z1313 u10 10) u58 58) u154 154),Z2219,(R u121 Z3041 121)⟩,⟨(R Z805 u78 78),(R u14 Z1514 14),Z2398,Z3319⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3952,(R u65 Z67 65),(R u65 Z67 65)⟩,Z982,Z1749,Z2639⟩,⟨⟨(R u65 Z431 65),(R (R Z4075 u56 56) u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,(R u71 Z1169 71),Z2022,Z2821⟩,⟨(R (R u14 (R Z674 u10 10) 14) u142 142),Z1381,(R Z2275 u124 124),(R u121 Z3142 121)⟩,⟨Z859,Z1562,Z2437,Z3390⟩⟩,⟨⟨⟨Z181,Z3998,Z181,Z181⟩,Z1019,Z1799,Z2663⟩,⟨⟨Z500,Z4139,Z500,Z500⟩,Z1209,(R u121 Z2093 121),(R u57 Z2925 57)⟩,⟨(R u71 Z740 71),Z1431,Z2329,(R (R Z3209 u94 94) u122 122)⟩,⟨Z884,Z1584,Z2486,Z3547⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z4027,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,(R Z1070 u69 69),Z1861,(R u101 Z2729 101)⟩,⟨⟨(R Z541 u67 67),(R (R Z4158 u56 56) u120 120),(R Z541 u67 67),(R Z541 u67 67)⟩,(R u57 Z1251 57),(R u74 Z2152 74),Z2999⟩,⟨(R u14 Z770 14),(R Z1495 u94 94),(R u14 Z2349 14),Z3258⟩,⟨Z907,Z1608,Z2548,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3824,(R u65 Z31 65),(R u65 Z31 65)⟩,Z952,Z1657,Z2613⟩,⟨⟨(R u71 Z370 71),Z4058,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u7 Z1135 7),(R u37 Z1914 37),Z2788⟩,⟨(R u14 Z609 14),(R u74 Z1328 74),Z2250,(R u57 Z3110 57)⟩,⟨(R u1 Z819 1),Z1518,(R Z2408 u39 39),Z3325⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3981,(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R Z994 u28 28) u148 148),Z1753,Z2644⟩,⟨⟨(R u74 Z480 74),Z4107,(R u74 Z480 74),(R u74 Z480 74)⟩,(R u71 Z1175 71),(R (R Z2035 u39 39) u56 56),Z2843⟩,⟨(R u7 Z710 7),Z1388,(R u37 Z2291 37),(R u121 Z3150 121)⟩,⟨Z868,Z1566,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3430⟩⟩,⟨⟨⟨Z186,Z4002,Z186,Z186⟩,Z1023,Z1818,Z2683⟩,⟨⟨Z512,(R (R Z4143 u56 56) u120 120),Z512,Z512⟩,Z1220,(R u121 Z2106 121),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨(R u71 Z748 71),(R Z1444 u124 124),Z2335,Z3231⟩,⟨Z891,Z1589,(R u57 Z2493 57),Z3610⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z4032,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,Z1080,Z1868,(R u101 Z2740 101)⟩,⟨⟨(R (R (R (R Z569 u10 10) u28 28) u44 44) u140 140),Z4167,(R (R (R (R Z569 u10 10) u28 28) u44 44) u140 140),(R (R (R (R Z569 u10 10) u28 28) u44 44) u140 140)⟩,(R u121 Z1268 121),Z2170,(R u60 (R u57 Z3003 57) 60)⟩,⟨(R u14 Z774 14),Z1501,Z2366,Z3262⟩,⟨Z913,(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R Z2565 u58 58) u178 178),Z3690⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3868,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z964 u67 67),Z1726,(R Z2619 u179 179)⟩,⟨⟨(R u1 Z401 1),Z4063,(R u1 Z401 1),(R u1 Z401 1)⟩,(R u7 Z1145 7),(R u101 Z1934 101),Z2799⟩,⟨Z644,Z1355,Z2256,(R u57 Z3117 57)⟩,⟨(R u65 Z840 65),Z1553,Z2415,Z3352⟩⟩,⟨⟨⟨Z158,Z3987,Z158,Z158⟩,Z999,(R Z1760 u97 97),(R u60 Z2649 60)⟩,⟨⟨(R (R u74 Z487 74) u78 78),Z4112,(R (R u74 Z487 74) u78 78),(R (R u74 Z487 74) u78 78)⟩,Z1184,(R (R Z2058 u103 103) u120 120),(R (R Z2856 u103 103) u120 120)⟩,⟨(R u7 Z720 7),Z1392,(R u101 Z2310 101),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z875,Z1572,Z2465,Z3489⟩⟩,⟨⟨⟨(R Z191 u67 67),(R (R Z4013 u56 56) u120 120),(R Z191 u67 67),(R Z191 u67 67)⟩,(R Z1047 u5 5),Z1831,(R (R Z2698 u120 120) u124 124)⟩,⟨⟨Z522,Z4148,Z522,Z522⟩,(R Z1233 u120 120),Z2122,(R u121 Z2938 121)⟩,⟨Z758,Z1463,Z2341,(R (R Z3235 u64 64) u191 191)⟩,⟨Z897,Z1594,(R u121 Z2516 121),Z3635⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4038,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1091,(R u37 Z1885 37),Z2753⟩,⟨(R u74 Z573 74),(R u121 Z1276 121),(R (R Z2193 u44 44) u171 171),(R u57 Z3013 57)⟩,⟨Z778,(R u14 Z1506 14),(R Z2377 u78 78),Z3300⟩,⟨Z922,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2573,Z3752⟩⟩⟩,⟨⟨⟨⟨(R (R Z61 u10 10) u130 130),Z3944,(R (R Z61 u10 10) u130 130),(R (R Z61 u10 10) u130 130)⟩,Z970,Z1732,Z2630⟩,⟨⟨(R u74 (R u65 Z421 65) 74),Z4071,(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,(R u71 Z1161 71),(R u101 Z1939 101),(R Z2803 u120 120)⟩,⟨(R u14 Z656 14),(R (R Z1364 u28 28) u155 155),Z2264,(R u121 Z3132 121)⟩,⟨(R u65 Z849 65),Z1557,(R Z2430 u103 103),Z3384⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3993,(R Z162 u3 3),(R Z162 u3 3)⟩,Z1008,Z1773,(R u60 Z2656 60)⟩,⟨⟨Z494,Z4134,Z494,Z494⟩,Z1196,(R u57 Z2070 57),(R u57 Z2921 57)⟩,⟨(R Z728 u143 143),Z1423,(R u101 Z2317 101),Z3198⟩,⟨Z879,Z1580,Z2482,Z3519⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4019,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1056,(R (R Z1844 u44 44) u164 164),(R u37 Z2706 37)⟩,⟨⟨Z529,Z4153,Z529,Z529⟩,(R u57 Z1244 57),(R (R (R (R Z2143 u10 10) u44 44) u58 58) u170 170),(R u121 Z2942 121)⟩,⟨Z764,(R Z1472 u157 157),(R u14 Z2345 14),Z3244⟩,⟨Z903,Z1600,(R u121 Z2529 121),Z3647⟩⟩,⟨⟨⟨(R u7 Z343 7),Z4044,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1109,(R u101 Z1901 101),Z2770⟩,⟨Z579,Z1288,Z2203,(R u121 Z3037 121)⟩,⟨Z801,(R u14 Z1510 14),Z2388,(R (R Z3315 u120 120) u124 124)⟩,⟨Z935,Z1649,(R Z2589 u122 122),Z3757⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3820,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z947,(R Z1654 u94 94),Z2600⟩,⟨⟨(R u71 Z366 71),Z4053,(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1128 u94 94),(R u37 Z1910 37),(R Z2777 u56 56)⟩,⟨Z597,(R (R (R (R Z1314 u10 10) u28 28) u58 58) u154 154),Z2220,(R Z3050 u124 124)⟩,⟨(R Z808 u78 78),Z1515,Z2401,Z3321⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z3956 u56 56) u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,Z989,Z1750,Z2641⟩,⟨⟨(R u74 Z469 74),Z4077,(R u74 Z469 74),(R u74 Z469 74)⟩,(R u71 Z1171 71),Z2026,Z2824⟩,⟨(R (R u14 (R Z675 u10 10) 14) u142 142),Z1384,Z2276,(R u121 Z3143 121)⟩,⟨Z864,Z1563,Z2439,Z3424⟩⟩,⟨⟨⟨Z183,Z3999,Z183,Z183⟩,Z1020,(R (R (R Z1813 u67 67) u97 97) u103 103),(R u60 Z2667 60)⟩,⟨⟨Z503,Z4140,Z503,Z503⟩,Z1210,(R u121 Z2096 121),(R u57 Z2926 57)⟩,⟨(R u71 Z742 71),Z1432,Z2330,(R (R Z3210 u94 94) u122 122)⟩,⟨Z885,Z1585,Z2487,Z3550⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4028,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1072 u69 69),Z1865,(R u101 Z2734 101)⟩,⟨⟨(R Z545 u67 67),Z4160,(R Z545 u67 67),(R Z545 u67 67)⟩,(R u57 Z1253 57),Z2154,(R u60 (R u57 Z3000 57) 60)⟩,⟨(R u14 Z771 14),(R Z1496 u94 94),Z2356,Z3259⟩,⟨Z908,Z1609,Z2560,Z3668⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3825,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z954,(R Z1658 u94 94),(R Z2615 u179 179)⟩,⟨⟨Z386,Z4059,Z386,Z386⟩,(R u7 Z1137 7),(R Z1931 u166 166),Z2796⟩,⟨(R Z625 u5 5),(R (R Z1336 u94 94) u122 122),Z2251,(R u57 Z3111 57)⟩,⟨(R u1 Z821 1),(R u14 Z1519 14),Z2409,Z3327⟩⟩,⟨⟨⟨Z141,Z3982,Z141,Z141⟩,(R (R Z995 u28 28) u148 148),Z1754,Z2645⟩,⟨⟨(R u74 Z481 74),Z4108,(R u74 Z481 74),(R u74 Z481 74)⟩,Z1177,Z2048,Z2850⟩,⟨(R u7 Z713 7),Z1389,(R Z2299 u173 173),Z3158⟩,⟨Z869,Z1568,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3443⟩⟩,⟨⟨⟨Z187,Z4008,Z187,Z187⟩,Z1028,Z1819,Z2689⟩,⟨⟨(R Z514 u3 3),Z4145,(R Z514 u3 3),(R Z514 u3 3)⟩,Z1222,(R u121 Z2109 121),(R u121 Z2935 121)⟩,⟨(R u71 Z749 71),(R Z1445 u124 124),(R u14 Z2336 14),(R (R Z3232 u64 64) u191 191)⟩,⟨Z892,Z1590,(R u57 Z2497 57),Z3613⟩⟩,⟨⟨⟨Z334,Z4033,Z334,Z334⟩,Z1087,Z1869,(R u101 Z2742 101)⟩,⟨(R (R (R (R Z570 u10 10) u28 28) u44 44) u140 140),(R u121 Z1270 121),Z2185,(R u57 Z3010 57)⟩,⟨Z775,(R u14 Z1503 14),Z2367,Z3263⟩,⟨Z917,(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R Z2567 u58 58) u178 178),Z3691⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3940,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z966 u67 67),Z1727,Z2621⟩,⟨⟨(R (R Z410 u10 10) u137 137),Z4064,(R (R Z410 u10 10) u137 137),(R (R Z410 u10 10) u137 137)⟩,(R u7 Z1148 7),(R u101 Z1936 101),(R Z2800 u120 120)⟩,⟨(R (R Z646 u69 69) u78 78),Z1358,Z2258,(R u57 Z3118 57)⟩,⟨(R u65 Z843 65),Z1554,Z2418,Z3359⟩⟩,⟨⟨⟨Z159,Z3990,Z159,Z159⟩,Z1000,(R Z1761 u97 97),Z2650⟩,⟨⟨(R (R u74 Z488 74) u78 78),Z4113,(R (R u74 Z488 74) u78 78),(R (R u74 Z488 74) u78 78)⟩,Z1187,(R (R Z2061 u103 103) u120 120),(R (R Z2857 u103 103) u120 120)⟩,⟨(R u7 Z722 7),Z1393,(R u101 Z2311 101),(R (R Z3183 u58 58) u190 190)⟩,⟨Z876,Z1574,Z2468,Z3495⟩⟩,⟨⟨⟨(R u14 Z261 14),Z4015,(R u14 Z261 14),(R u14 Z261 14)⟩,Z1050,(R (R Z1839 u44 44) u164 164),(R (R Z2699 u120 120) u124 124)⟩,⟨⟨Z523,(R (R Z4149 u56 56) u120 120),Z523,Z523⟩,Z1235,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z2939 121)⟩,⟨(R u14 Z759 14),(R Z1469 u157 157),(R u14 Z2342 14),(R (R Z3236 u64 64) u191 191)⟩,⟨Z899,Z1595,(R u121 Z2519 121),Z3641⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4041,(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1101 u150 150),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2758⟩,⟨(R u74 Z575 74),(R u121 Z1277 121),(R (R Z2194 u44 44) u171 171),(R u57 Z3014 57)⟩,⟨Z790,Z1507,Z2382,Z3306⟩,⟨Z924,Z1637,Z2574,Z3753⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3945,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,Z971,(R Z1734 u33 33),Z2632⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z4072,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,(R u71 Z1163 71),(R u101 Z1940 101),(R Z2805 u120 120)⟩,⟨(R u14 Z667 14),(R (R Z1365 u28 28) u155 155),Z2267,(R u121 Z3136 121)⟩,⟨(R u65 Z851 65),Z1558,(R Z2432 u103 103),Z3385⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3994,(R Z163 u3 3),(R Z163 u3 3)⟩,Z1009,(R (R (R Z1787 u3 3) u33 33) u39 39),Z2657⟩,⟨⟨Z496,Z4135,Z496,Z496⟩,Z1199,(R u57 Z2074 57),(R u57 Z2922 57)⟩,⟨(R u71 Z733 71),Z1425,(R u101 Z2320 101),(R Z3205 u122 122)⟩,⟨Z880,Z1581,Z2483,Z3524⟩⟩,⟨⟨⟨Z289,Z4022,Z289,Z289⟩,Z1058,Z1847,(R u37 Z2712 37)⟩,⟨⟨Z535,(R (R Z4154 u56 56) u120 120),Z535,Z535⟩,(R u57 Z1245 57),Z2144,(R u121 Z2943 121)⟩,⟨Z765,(R Z1473 u157 157),Z2346,Z3246⟩,⟨Z904,Z1603,(R u121 Z2532 121),Z3651⟩⟩,⟨⟨⟨(R u7 Z344 7),Z4045,(R u7 Z344 7),(R u7 Z344 7)⟩,(R Z1123 u94 94),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2771⟩,⟨Z581,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2211,(R u121 Z3038 121)⟩,⟨Z802,Z1511,Z2389,(R (R Z3316 u120 120) u124 124)⟩,⟨(R Z938 u3 3),Z1650,(R Z2591 u122 122),Z3810⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478454 ok2478454)
