import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2226918 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 13423370312) (lf 286725) (lf 286725)) (lf 11437233557518980268054) (lf 1826911) (lf 3350935)) (node (node (lf 14027071633) (lf 126458870415456) (lf 14027071633) (lf 14027071633)) (lf 11806208975238779502624) (lf 66527500755017) (lf 3514795)) (node (lf 6375596059) (lf 1794255) (lf 13577312605488510992432) (lf 12214255623)) (node (lf 1400875) (lf 1761367) (lf 3326211) (lf 16912711708))) (node (node (node (lf 1122439) (lf 16644595832) (lf 1122439) (lf 1122439)) (lf 12752216218) (lf 8265145767599913156766) (lf 3408201)) (node (node (lf 1237015) (lf 139654083887216) (lf 1237015) (lf 1237015)) (lf 46734412161093) (lf 7449976939) (lf 3359083)) (node (lf 53328528793629) (lf 100344827939109294114897932) (lf 1007667) (lf 15033171975)) (node (lf 1433647) (lf 136904298930389) (lf 3260687) (lf 16643981356))) (node (node (node (lf 9887797112474236461060) (lf 14228774996) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 69823350956087) (lf 1013431976714764448) (lf 3227987)) (node (lf 1253401) (lf 98531217821735768159698950) (lf 13429734148749316948012) (lf 3482023)) (node (lf 106113677910169) (lf 53331750395977) (lf 2039929) (lf 102264782405656)) (node (lf 1450033) (lf 8255168603) (lf 3195163) (lf 136351656640566))) (node (node (node (lf 1695919) (lf 117661971955796) (lf 1695919) (lf 1695919)) (lf 140200686117039) (lf 1892455) (lf 3440987)) (node (lf 10404369013426501148690) (lf 8560262142083443769540) (lf 110621361578709332567638062) (lf 3187075)) (node (lf 10699552943005631823907) (lf 8265082710607389065360) (lf 16980476124) (lf 10469343260)) (node (lf 16174686353) (lf 12839366271999406604316) (lf 3440941) (lf 139650460008506)))) (node (node (node (node (lf 1204359) (lf 14228676692) (lf 1204359) (lf 1204359)) (lf 35737953558553) (lf 69825498701911) (lf 3473729)) (node (node (lf 3422740499) (lf 139653010145376) (lf 3422740499) (lf 3422740499)) (lf 12953567408) (lf 66528037642313) (lf 3391845)) (node (lf 86441664369572614550798358) (lf 1925339) (lf 13577312604388730732592) (lf 12886007872)) (node (lf 10994520702001000833058) (lf 1540282755446358038) (lf 3514795) (lf 12885426220))) (node (node (node (lf 1122313) (lf 13422420040) (lf 1122313) (lf 1122313)) (lf 35738222026797) (lf 53332690051153) (lf 3162443)) (node (lf 30238650343447) (lf 55530236715013) (lf 109412288176133265261609002) (lf 3178861)) (node (lf 18143888220177) (lf 14832738501) (lf 1666398938913718322) (lf 15435874311)) (node (lf 7449468971) (lf 136904298930377) (lf 3490065) (lf 105565330604086))) (node (node (node (lf 647185) (lf 819279) (lf 647185) (lf 647185)) (lf 69823216705591) (lf 6913040483) (lf 3391829)) (node (lf 1261038683667218440) (lf 1646665) (lf 131957302051020) (lf 3391859)) (node (lf 123705863938201) (lf 62128917192777) (lf 206716307046456) (lf 109961363914776)) (node (lf 35737416605713) (lf 14967087323) (lf 3522845) (lf 13087752250))) (node (node (node (lf 2214731789) (lf 131955623329876) (lf 2214731789) (lf 2214731789)) (lf 7084410014100092207262) (lf 13208364209916567371846) (lf 3162463)) (node (lf 120409073868947) (lf 8560262142083443769480) (lf 132507192058031) (lf 3383707)) (node (lf 10846928735012479320070) (lf 6107603027) (lf 69826438225983) (lf 10469531676)) (node (lf 3691405331) (lf 139103053766869) (lf 3359031) (lf 12885549120)))) (node (node (node (node (lf 4630585349) (lf 15033983072) (lf 4630585349) (lf 4630585349)) (lf 1405189058732695576) (lf 69825364418591) (lf 3178821)) (node (node (lf 10403111059) (lf 2064484) (lf 10403111059) (lf 10403111059)) (lf 1597507) (lf 16175145191) (lf 3539301)) (node (lf 10671579287) (lf 6241787981) (lf 1085498367919587536) (lf 13422362631)) (node (lf 59927477755949) (lf 123709622509781) (lf 3211529) (lf 647212))) (node (node (node (lf 9740205138888510980100) (lf 123158724870216) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 1423172670715281436) (lf 1585320401457250336) (lf 3293515)) (node (lf 47832447049751) (lf 97926681079912863791333380) (lf 1941613) (lf 3244399)) (node (lf 53328528777233) (lf 647239) (lf 2039991) (lf 16643981319)) (node (lf 12819243183) (lf 8265118743802991411352) (lf 3277079) (lf 12214460470))) (node (node (node (lf 9961593105864873607174) (lf 16107044943) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 69823216672799) (lf 6913024035) (lf 3539285)) (node (lf 119307817394313) (lf 44535120437257) (lf 69826572574827) (lf 3252619)) (node (lf 123705863905425) (lf 101553310987325458780586000) (lf 8523833435) (lf 117657945423896)) (node (lf 11215908654132681342992) (lf 1810525) (lf 3457315) (lf 116560715481146))) (node (node (node (lf 5435957257) (lf 123159664394326) (lf 5435957257) (lf 5435957257)) (lf 35738356260913) (lf 131407143297191) (lf 3293535)) (node (lf 10478020867438799962124) (lf 745551) (lf 9372022478413690945710) (lf 3506559)) (node (lf 15503646887) (lf 102157552558725185994768402) (lf 1720444884026638398) (lf 13892812828)) (node (lf 31339772796951) (lf 123709890928797) (lf 3522871) (lf 123158187999296)))) (node (node (node (node (lf 73735) (lf 15436636262) (lf 73735) (lf 73735)) (lf 94905178124558541550665770) (lf 140202833862875) (lf 3260743)) (node (node (lf 1286297) (lf 16913317990) (lf 1286297) (lf 1286297)) (lf 811075) (lf 16712081641) (lf 3457383)) (node (lf 14966841503) (lf 5167947789) (lf 1085498367650955440) (lf 14227767303)) (node (lf 11068532859376786292748) (lf 136903762043081) (lf 3195149) (lf 15033172012))) (node (node (node (lf 900803498022609030) (lf 136352864600136) (lf 900803498022609030) (lf 900803498022609030)) (lf 35738356244527) (lf 123710025113761) (lf 3457357)) (node (lf 118208171548823) (lf 1630279) (lf 62129722662989) (lf 3375473)) (node (lf 53330676293657) (lf 1695943) (lf 1892567) (lf 17046757502)) (node (lf 16040452267) (lf 6376104027) (lf 3424537) (lf 123157516910646))) (node (node (node (lf 1302663) (lf 2064463) (lf 1302663) (lf 1302663)) (lf 140200686117051) (lf 13134568226422340206660) (lf 3473751)) (node (lf 32437539397651) (lf 12101532530700077023240) (lf 69826438324327) (lf 3449251)) (node (lf 2886000675) (lf 132506252353741) (lf 16980476124) (lf 131951596797976)) (node (lf 16174686383) (lf 53332555767885) (lf 3326247) (lf 126456320278586))) (node (node (node (lf 82209907429036952849055752) (lf 136353804124246) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 35738221944865) (lf 66527500755045) (lf 3408225)) (node (lf 10478164998020239958028) (lf 1695949) (lf 62129856913457) (lf 10469212167)) (node (lf 1908903) (lf 186922681647172) (lf 3195139) (lf 10469802012)) (node (lf 34638307680279) (lf 139103053717661) (lf 3522875) (lf 136352327729216))))) (node (node (node (node (node (lf 286727) (lf 1597519) (lf 286727) (lf 286727)) (lf 11437260579666835849238) (lf 53332690034775) (lf 3375425)) (node (node (lf 14027202705) (lf 131956428636256) (lf 14027202705) (lf 14027202705)) (lf 11806208975238511067168) (lf 66528037642341) (lf 3539297)) (node (lf 4228112407) (lf 1925327) (lf 111225344864161882050265136) (lf 12214919222)) (node (lf 32438747504683) (lf 47834326425623) (lf 3350935) (lf 139648446742556))) (node (node (node (lf 1237127) (lf 2064451) (lf 1237127) (lf 1237127)) (lf 104466155389082) (lf 9371954918371161129118) (lf 3424585)) (node (node (lf 17044108140563) (lf 16913465464) (lf 17044108140563) (lf 17044108140563)) (lf 55530505183301) (lf 7315742763) (lf 3441003)) (node (lf 35736342749209) (lf 14027432133) (lf 811091) (lf 15033491552)) (node (lf 3288719399) (lf 123709622493337) (lf 3293455) (lf 2064428))) (node (node (node (lf 9887797121270329483268) (lf 14362001487) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 69823350956079) (lf 1013431976714698912) (lf 3277139)) (node (lf 31337759301641) (lf 127008023060679) (lf 13429720636300764741676) (lf 3506545)) (node (lf 123705863954585) (lf 62127843418185) (lf 25233924200) (lf 105563317338136)) (node (lf 35737416622125) (lf 6376087579) (lf 3277083) (lf 16912924726))) (node (node (node (lf 927837191354318982) (lf 123159530176596) (lf 927837191354318982) (lf 927837191354318982)) (lf 140200686117023) (lf 57731273482311) (lf 3178845)) (node (lf 102815008792731) (lf 7969930299079227113608) (lf 132507192090855) (lf 3219847)) (node (lf 1368103) (lf 8855378520966094717072) (lf 2089087) (lf 100066027552796)) (node (lf 132504104607889) (lf 12839352759550854397980) (lf 3522861) (lf 12885450816)))) (node (node (node (node (lf 1597587) (lf 14362001475) (lf 1597587) (lf 1597587)) (lf 66524816023607) (lf 53332690001951) (lf 3506497)) (node (node (lf 10109185075051814371347) (lf 15435874404) (lf 10109185075051814371347) (lf 10109185075051814371347)) (lf 12953567392) (lf 13282160193960349040712) (lf 3424613)) (node (lf 10805829787) (lf 1053962173398220994) (lf 132507192107241) (lf 1597447)) (node (lf 10994736881380318601250) (lf 1540278906820018198) (lf 3522821) (lf 548908))) (node (node (node (lf 40133852209157) (lf 13893173320) (lf 40133852209157) (lf 40133852209157)) (lf 35738222026781) (lf 1585320401457348688) (lf 3195211)) (node (lf 47830836387863) (lf 55531042086981) (lf 16040960235) (lf 3195245)) (node (lf 35736342732825) (lf 15906480325) (lf 2089209) (lf 15436144742)) (node (lf 4228243495) (lf 123709622395033) (lf 3522835) (lf 12214362166))) (node (node (node (lf 385055) (lf 1695844) (lf 385055) (lf 385055)) (lf 69823216705583) (lf 7181475939) (lf 3424597)) (node (lf 10330428900450345598984) (lf 44535120453701) (lf 138554371817676) (lf 3424627)) (node (lf 106113677893777) (lf 53331750363153) (lf 206716307046456) (lf 10201194520)) (node (lf 62126769446957) (lf 14832853147) (lf 3490079) (lf 109963645616186))) (node (node (node (lf 5435957261) (lf 136353669906516) (lf 5435957261) (lf 5435957261)) (lf 9371810785588483047582) (lf 13208364209916567371814) (lf 3211615)) (node (lf 981871590655615122) (lf 8560262142083443753096) (lf 140203907735727) (lf 3408255)) (node (lf 10847144907794593103878) (lf 5704933395) (lf 1720444884832075870) (lf 13087506460)) (node (lf 3959840803) (lf 139103053766813) (lf 3424567) (lf 13893107776)))) (node (node (node (node (lf 4630618117) (lf 819267) (lf 4630618117) (lf 4630618117)) (lf 1531963) (lf 105784551419033653416149022) (lf 3227973)) (node (node (lf 1253523) (lf 17046683748) (lf 1253523) (lf 1253523)) (lf 565315) (lf 16712016103) (lf 3359079)) (node (lf 12819095707) (lf 7315529805) (lf 1085498367919587504) (lf 13422878792)) (node (lf 59926672416781) (lf 123709622509769) (lf 3227913) (lf 1695788))) (node (node (node (lf 10268844169) (lf 13422592072) (lf 10268844169) (lf 10268844169)) (lf 1423171021246398492) (lf 1585320401323032608) (lf 3342667)) (node (lf 84022336846697872777953286) (lf 117111747322053) (lf 62129722712165) (lf 3285391)) (node (lf 53330676293661) (lf 778319) (lf 2089191) (lf 16644104312)) (node (lf 16040468655) (lf 9150593986187843240088) (lf 3326231) (lf 13893025846))) (node (node (node (lf 1187975) (lf 16107823216) (lf 1187975) (lf 1187975)) (lf 106115691405495) (lf 106993846205060452603936802) (lf 3359063)) (node (lf 972865490711134344) (lf 12101532530700077023300) (lf 69826572574823) (lf 3375481)) (node (lf 123708011454617) (lf 101553901283135817486237712) (lf 8523833403) (lf 123155503644696)) (node (lf 11216124826914795126800) (lf 53332555817045) (lf 3211559) (lf 117660227125306))) (node (node (node (lf 3288604689) (lf 14362116182) (lf 3288604689) (lf 3288604689)) (lf 35738356260897) (lf 1071984270166769830) (lf 3318163)) (node (lf 10478164982626875817996) (lf 876623) (lf 1974385) (lf 3539327)) (node (lf 1035927981531652230) (lf 1744981) (lf 14093884496544365527102) (lf 116558702215196)) (node (lf 34638441930791) (lf 139103322218701) (lf 3277113) (lf 12885721152)))) (node (node (node (node (lf 188423) (lf 16107044931) (lf 188423) (lf 188423)) (lf 94905178124558541550665754) (lf 140202833862871) (lf 3293511)) (node (node (lf 1745049) (lf 139653412798566) (lf 1745049) (lf 1745049)) (lf 1614019) (lf 16175145161) (lf 3506535)) (node (lf 1318945) (lf 7315628109) (lf 1085497268139327664) (lf 14228185172)) (node (lf 90673421238059478307651596) (lf 119311441666201) (lf 3162383) (lf 819244))) (node (node (node (lf 24740957921293) (lf 16913072200) (lf 24740957921293) (lf 24740957921293)) (lf 69823350956091) (lf 123709890961569) (lf 3178833)) (node (lf 6715326495144419672198) (lf 56630687899719) (lf 62129722662957) (lf 3408241)) (node (lf 53330676293649) (lf 1827023) (lf 1892535) (lf 85772107743256)) (node (lf 12819226791) (lf 6241869907) (lf 3473689) (lf 12214632502))) (node (node (node (lf 1433735) (lf 2064591) (lf 1433735) (lf 1433735)) (lf 106115691372719) (lf 1603338648727339076) (lf 3490135)) (node (lf 50031738724379) (lf 12101532530700077006856) (lf 69826438324271) (lf 3473785)) (node (lf 3422871587) (lf 132506252353737) (lf 2072812) (lf 136349643374616)) (node (lf 132504104607919) (lf 53332555767837) (lf 3195179) (lf 131953878499386))) (node (node (node (lf 10805715081) (lf 16913186902) (lf 10805715081) (lf 10805715081)) (lf 35737953509409) (lf 57731273498697) (lf 3440993)) (node (lf 14832345243) (lf 1679555) (lf 62129856716849) (lf 10470088732)) (node (lf 1450121) (lf 186923151433796) (lf 3227907) (lf 126454307012636)) (node (lf 34638307581975) (lf 139103053652125) (lf 3195197) (lf 16913006656))))) (node (node (node (node (node (lf 286739) (lf 1695939) (lf 286739) (lf 286739)) (lf 11437260579116744491030) (lf 69825498701915) (lf 3408193)) (node (node (lf 1204243) (lf 136354475212896) (lf 1204243) (lf 1204243)) (lf 11806208974138999439392) (lf 62129454227529) (lf 3195235)) (node (lf 6375596055) (lf 1794243) (lf 13577312605488510795824) (lf 12483354682)) (node (lf 32438613270563) (lf 52232641372183) (lf 3416479) (lf 12214255660))) (node (node (node (lf 1368199) (lf 2064579) (lf 1368199) (lf 1368199)) (lf 12550750362) (lf 9371950412022486253726) (lf 3457353)) (node (node (lf 30238247673875) (lf 139654620758136) (lf 30238247673875) (lf 30238247673875)) (lf 55531042054213) (lf 7449960547) (lf 3457387)) (node (lf 53328528793625) (lf 14832771277) (lf 811059) (lf 819207)) (node (lf 4228259887) (lf 136903762026697) (lf 3326223) (lf 17046683692))) (node (node (node (lf 253969) (lf 14362992726) (lf 253969) (lf 253969)) (lf 69823350956063) (lf 1013431976446263456) (lf 3342675)) (node (lf 1261025489527685128) (lf 8486430125394151096454) (lf 139104396091627) (lf 3539313)) (node (lf 123708011454623) (lf 62128917192781) (lf 206716307046456) (lf 10201096216)) (node (lf 62125695688749) (lf 6107586587) (lf 3326235) (lf 139650191573046))) (node (node (node (lf 1187857) (lf 14227898452) (lf 1187857) (lf 1187857)) (lf 105015911309487) (lf 61029942616135) (lf 3195229)) (node (lf 102814874558611) (lf 8560226109437932765320) (lf 140203907735787) (lf 3416479)) (node (lf 56628540137507) (lf 8855446076609906966672) (lf 69827243663455) (lf 102265050841116)) (node (lf 3959873587) (lf 123709890978005) (lf 3178801) (lf 13087801408)))) (node (node (node (node (lf 13020315782) (lf 14362894422) (lf 13020315782) (lf 13020315782)) (lf 66524279136281) (lf 69825498701855) (lf 3522881)) (node (node (lf 1237139) (lf 16107044964) (lf 1237139) (lf 1237139)) (lf 106115624206496) (lf 13282196226605860028488) (lf 3457381)) (node (lf 12819112095) (lf 1679437) (lf 132507192107217) (lf 1105987)) (node (lf 15704899755) (lf 1540282755446259734) (lf 3547567) (lf 1597484))) (node (node (node (lf 40133852274697) (lf 116561655005256) (lf 40133852274697) (lf 40133852274697)) (lf 33539064438813) (lf 12986944728738600452128) (lf 3244363)) (node (lf 47832447000599) (lf 55531042021381) (lf 15906726059) (lf 3309933)) (node (lf 53328528777241) (lf 15906611405) (lf 2040039) (lf 16107044871)) (node (lf 7449468967) (lf 136904298930329) (lf 3211543) (lf 13087719478))) (node (node (node (lf 647199) (lf 15435874383) (lf 647199) (lf 647199)) (lf 69823216705567) (lf 6778806307) (lf 3473749)) (node (lf 1261038684137005064) (lf 40136939708425) (lf 1957999) (lf 3473779)) (node (lf 123708011454621) (lf 62127843385361) (lf 16712007896) (lf 13892780056)) (node (lf 62125695672337) (lf 14967070875) (lf 3178785) (lf 12482895930))) (node (node (node (lf 2214731785) (lf 16913170516) (lf 2214731785) (lf 2214731785)) (lf 9371806279240076607646) (lf 13208337187768711561254) (lf 3244383)) (node (lf 1286173) (lf 647245) (lf 140203773452463) (lf 3441023)) (node (lf 12282355879) (lf 6107619411) (lf 1720444884832075838) (lf 109961632350236)) (node (lf 3959840787) (lf 123709890928845) (lf 3473719) (lf 116561118134336)))) (node (node (node (node (lf 1170973287317045253) (lf 1597540) (lf 1170973287317045253) (lf 1170973287317045253)) (lf 34638710399027) (lf 105785658228184424664121374) (lf 3211591)) (node (node (lf 1286291) (lf 131956831289446) (lf 1286291) (lf 1286291)) (lf 581699) (lf 15638257865) (lf 3408231)) (node (lf 14966579355) (lf 5436448781) (lf 8892402629997261095088) (lf 1105999)) (node (lf 11068316686594672508940) (lf 136904298930391) (lf 3326217) (lf 14227767340))) (node (node (node (lf 13490069641) (lf 126457259802696) (lf 13490069641) (lf 13490069641)) (lf 1564735) (lf 123710025212113) (lf 3391821)) (node (lf 84023517438318590189256710) (lf 112163609419970) (lf 62129722712109) (lf 3309935)) (node (lf 35736342700049) (lf 909391) (lf 2089175) (lf 2064391)) (node (lf 11745452199) (lf 9150562459341049888920) (lf 3375385) (lf 116560447045686))) (node (node (node (lf 1302673) (lf 16643981391) (lf 1302673) (lf 1302673)) (lf 106115691405487) (lf 13134568226422340206660) (lf 3408215)) (node (lf 1269787) (lf 12101424440460528091144) (lf 62129856897071) (lf 3408249)) (node (lf 123708011454609) (lf 101553901350691461298487312) (lf 8255266875) (lf 10201366552)) (node (lf 11216124835161333678096) (lf 53332555816989) (lf 3227943) (lf 123157785346106))) (node (node (node (lf 5436088337) (lf 126458199326806) (lf 5436088337) (lf 5436088337)) (lf 35738356228145) (lf 1908841) (lf 3342687)) (node (lf 10478164998020239958042) (lf 876635) (lf 62129856946281) (lf 10200743943)) (node (lf 1450151) (lf 1531274456545771588) (lf 140203706269886) (lf 117658213859356)) (node (lf 34638441930775) (lf 139103322218653) (lf 3359035) (lf 126456722931776)))) (node (node (node (node (lf 319495) (lf 16107724912) (lf 319495) (lf 319495)) (lf 94905178124558541550600218) (lf 123710025162911) (lf 3342663)) (node (node (lf 1745053) (lf 136355548954736) (lf 1745053) (lf 1745053)) (lf 1630403) (lf 16712016073) (lf 3539303)) (node (lf 18144022470681) (lf 6241755149) (lf 1007715) (lf 14362001415)) (node (lf 11068532865973856059404) (lf 136903762043033) (lf 3211535) (lf 15435874348))) (node (node (node (lf 24740957888517) (lf 139651399532616) (lf 24740957888517) (lf 24740957888517)) (lf 35738356211759) (lf 123709622460577) (lf 3211601)) (node (lf 7895918115861830975622) (lf 98530627489893313900199942) (lf 59930162339885) (lf 3441009)) (node (lf 87045020344130017658339344) (lf 1958095) (lf 1761463) (lf 10200907800)) (node (lf 16040452263) (lf 8255152219) (lf 3490073) (lf 126456051843126))) (node (node (node (lf 1433759) (lf 17046683727) (lf 1433759) (lf 1433759)) (lf 106115691372703) (lf 1603340847750594628) (lf 3539287)) (node (lf 10404368998033204142098) (lf 114912455614601) (lf 69826438291503) (lf 3506553)) (node (lf 3422904355) (lf 132505178546321) (lf 2072796) (lf 16912678936)) (node (lf 12953460881) (lf 53332555702301) (lf 3309867) (lf 136351925076026))) (node (node (node (lf 14026940553) (lf 139652339056726) (lf 14026940553) (lf 14026940553)) (lf 11806208975238779568176) (lf 66528037642343) (lf 3473761)) (node (lf 14832378013) (lf 1794253) (lf 62129722499121) (lf 360455)) (node (lf 1908913) (lf 14832836821) (lf 3252619) (lf 131951865233436)) (node (lf 11437260579666835947558) (lf 8265136760400524181660) (lf 3277117) (lf 139650862661696))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 14227767363) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 104465886920854) (lf 53332690034719) (lf 3440961)) (node (node (lf 1812127763) (lf 16913268832) (lf 1812127763) (lf 1812127763)) (lf 106115624206496) (lf 66527500738633) (lf 3375461)) (node (lf 6375858207) (lf 1925315) (lf 13577312605488242360368) (lf 12885426183)) (node (lf 58827831877675) (lf 1540282755446358086) (lf 3449251) (lf 12482723884))) (node (node (node (lf 1630343) (lf 17047249022) (lf 1630343) (lf 1630343)) (lf 104466155389082) (lf 1843297) (lf 3490121)) (node (node (lf 47830433718291) (lf 17047715966) (lf 47830433718291) (lf 47830433718291)) (lf 46734143692805) (lf 7449960491) (lf 3539307)) (node (lf 53330676293663) (lf 15906513101) (lf 679987) (lf 1106020)) (node (lf 7449485359) (lf 136903762026649) (lf 3440913) (lf 102266795671606))) (node (node (node (lf 385041) (lf 15033172047) (lf 385041) (lf 385041)) (lf 34638576148511) (lf 1013430876934635680) (lf 3375445)) (node (lf 1261038684137005078) (lf 8486466157489704943750) (lf 139104396091597) (lf 3359091)) (node (lf 106113677893785) (lf 53331750395921) (lf 25233924152) (lf 13087473688)) (node (lf 62126769446959) (lf 104576584825608357357961242) (lf 3391773) (lf 105565599039546))) (node (node (node (lf 1140957193) (lf 126458065109076) (lf 1140957193) (lf 1140957193)) (lf 140200551866551) (lf 61029808136231) (lf 3277149)) (node (lf 120409073885339) (lf 8560262138234951729288) (lf 140203907735783) (lf 3359103)) (node (lf 56628540203047) (lf 5839167571) (lf 69827243663423) (lf 105563585773596)) (node (lf 3691405347) (lf 139103322218715) (lf 3309873) (lf 109964048269376)))) (node (node (node (node (lf 872488965) (lf 15033172035) (lf 872488965) (lf 872488965)) (lf 66524816023577) (lf 69825364451415) (lf 3547567)) (node (node (lf 1269907) (lf 16643981412) (lf 1269907) (lf 1269907)) (lf 12953452704) (lf 132506789404873) (lf 3506533)) (node (lf 14966595743) (lf 5436448837) (lf 132507057660081) (lf 1597575)) (node (lf 33538393350157) (lf 999917878962077846) (lf 3178761) (lf 13422362668))) (node (node (node (lf 9739988966106397196292) (lf 117661166649416) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 35738221912093) (lf 1585320401457348640) (lf 3260747)) (node (lf 47832446984211) (lf 97926090784102505085681668) (lf 16040943787) (lf 3211631)) (node (lf 35736342732817) (lf 663631) (lf 2040023) (lf 16107233392)) (node (lf 7449600047) (lf 136903761928345) (lf 3227927) (lf 109963377180726))) (node (node (node (lf 647215) (lf 15436734566) (lf 647215) (lf 647215)) (lf 69823216672815) (lf 7181492323) (lf 3490133)) (node (lf 10805780617) (lf 57729796874311) (lf 62129856929895) (lf 3506547)) (node (lf 106113677861009) (lf 62128917192721) (lf 8523833451) (lf 116558433779736)) (node (lf 62126769446929) (lf 122060556427418) (lf 3359011) (lf 13893058618))) (node (node (node (lf 3288473609) (lf 139652204838996) (lf 3288473609) (lf 3288473609)) (lf 1581121) (lf 13208364209916567142438) (lf 3277151)) (node (lf 51131384602653) (lf 876621) (lf 8855513644349823500462) (lf 3473791)) (node (lf 15503581351) (lf 5839151123) (lf 1720444884831944766) (lf 10469629980)) (node (lf 1499191) (lf 139103322218709) (lf 3506487) (lf 117660629778496)))) (node (node (node (node (lf 1105927) (lf 15435874371) (lf 1105927) (lf 1105927)) (lf 67624193466427) (lf 105785658223678075989245982) (lf 3227975)) (node (node (lf 1745043) (lf 136354877866086) (lf 1745043) (lf 1745043)) (lf 680003) (lf 136905372803273) (lf 3424615)) (node (lf 12819095703) (lf 6241755205) (lf 1085498367919390896) (lf 1695879)) (node (lf 11068532865974057410602) (lf 123709622509721) (lf 3178765) (lf 14362001452))) (node (node (node (lf 13490135177) (lf 131954818023496) (lf 13490135177) (lf 13490135177)) (lf 35738356244535) (lf 123710025212065) (lf 3440973)) (node (lf 84023517546408279781031942) (lf 116561924366530) (lf 59930565189677) (lf 3342703)) (node (lf 53328528744465) (lf 1712335) (lf 2089143) (lf 2064519)) (node (lf 12819226795) (lf 9150593986187708924056) (lf 3408153) (lf 117659958689846))) (node (node (node (lf 1433745) (lf 16644694136) (lf 1433745) (lf 1433745)) (lf 106115691405471) (lf 1603340847951945826) (lf 3424599)) (node (lf 32437673631771) (lf 12101532526851584983048) (lf 69826572574767) (lf 3424633)) (node (lf 8264866511433774596240) (lf 123709085556937) (lf 8255135803) (lf 126454038577176)) (node (lf 12953460911) (lf 51133398294557) (lf 3309863) (lf 12483067962))) (node (node (node (lf 5436219409) (lf 131955757547606) (lf 5436219409) (lf 5436219409)) (lf 35738356162593) (lf 62129454243941) (lf 3375457)) (node (lf 10478164998020038606860) (lf 12175328519692063703106) (lf 62129856946257) (lf 10201653272)) (node (lf 1368201) (lf 186923151433810) (lf 3187075) (lf 123155772080156)) (node (lf 31339772698647) (lf 139103053717709) (lf 3440955) (lf 131954281152576)))) (node (node (node (node (lf 581639) (lf 16643981379) (lf 581639) (lf 581639)) (lf 12752216234) (lf 140202833862815) (lf 3375433)) (node (node (lf 116558702772370) (lf 16913399920) (lf 116558702772370) (lf 116558702772370)) (lf 1613893) (lf 1925227) (lf 3228009)) (node (lf 35736342749213) (lf 7315496973) (lf 1007699) (lf 14362402902)) (node (lf 11068532865974057410572) (lf 123709622493385) (lf 3244303) (lf 16107044908))) (node (node (node (lf 42334217805837) (lf 14227767375) (lf 42334217805837) (lf 42334217805837)) (lf 35738356211743) (lf 1013431976714764496) (lf 3342673)) (node (lf 7896026205551422750854) (lf 98531217785703672605851654) (lf 13429734148749317144652) (lf 3457393)) (node (lf 106113677910173) (lf 1712209) (lf 1144050660230742198) (lf 100065759117336)) (node (lf 16040583343) (lf 6376087635) (lf 3522841) (lf 131953610063926))) (node (node (node (lf 1695903) (lf 17047347326) (lf 1695903) (lf 1695903)) (lf 140200686117047) (lf 1603340847951945796) (lf 3359067)) (node (lf 10404369013426366930962) (lf 119311039013001) (lf 110620845065368920025317422) (lf 3539321)) (node (lf 6644129827) (lf 132506252353681) (lf 16980476124) (lf 139648178307096)) (node (lf 16174817457) (lf 51132995575837) (lf 3391789) (lf 16912957498))) (node (node (node (lf 11879587985) (lf 15033204832) (lf 11879587985) (lf 11879587985)) (lf 11806208975238779568160) (lf 62129454243913) (lf 3490145)) (node (lf 1302559) (lf 1925325) (lf 13577312605488510992464) (lf 1105964)) (node (lf 127555161342088) (lf 120960776315076) (lf 3285391) (lf 136349911810076)) (node (lf 11437260579666835947542) (lf 9298154428528259072156) (lf 3326269) (lf 13422362691))))))
set_option maxRecDepth 524288 in
private def p2226918 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ace02b805504d9168635985a0946f0f2c1104a318faa1f8420487d2945728ac51842b785360ada51ac48f09ce14621ffc0ed07fd28561b38a150a8d28ce1b383769463146428d832d09560c2a194c329064a0b82517c28b051e045c4b04a2d84ba096c0314a2b85360a741704a2983ba2582513c6530da5289619e83370a31288e1b3838a8e0b1c140314a21895e063250fc1e1143b00d40bf4a1b86da100c1c346138da2184a50cc4830a85285e01b817e8daf1b5c36c86bc8b271b442c94a1592720dd24aac3870ca6187a32bc9550cad284e2638558819f01ec0678038915712642a648278e72209c4554a118f0608bc3d246338c660bda507c8fb06ed2836258855e8b7b16f434086dd0a8d282e257851492af255c36b4a0986ce0a941bc868d08a9281e227845111a9281624b8a0387521532500c51f06ed27fe05480a50af924be152892e93fb1ce4413800c93f703b404f49f9815a07fa462c2bb08d907460e888c500a116fe09684328b731b642dc458d8b1a16fa4fbc1cb041e18322cec59d00a127d615d89f3889211a24f8c0510c761b842cd49ef91be0a024f6c1330c1927ae0ba828f051204340dd826c93d3150c46488d893cf148c22b49e586ce15244f1c93906ed278648984328c930d2421945858c92161436a854893bf08ac344462d8c5a0bda344c12b04fd19263248689129523ee47d8648925f112422a46c788920d9c1bc892f0d8e191a4eec2d306ea10a41c346c78dd21b1a4edc2a5090a117a4ecc139018d275e1ed89d29297252c22d49d5854a254a4e9c2a506f527460e582848c5f12042a4457f85ee15fc31749cf89760662472c54b018e1b7434085bc82a323942dc414382860542329c6e90ca5273612982209397023c1e580ea9393053c0ee828c821f043c03f8062938f139426285108ed7090413e46fb8ed61bec00641d983b2018a4e2c49b0a35076e0f181db00c518a603f81b300c515de2bb862905ed270e0e789c1869e14224dfc1b9043d26f6037806d05050f3608a83cd084526ee1b3838893730b5c03882d2936f112423549b58aa608624d9c5210add26c60de81b302fd192e36c864a935f09240ff49ad837605fa4d5c4d309fd26a631582f6934f082c4bf47ad8f5a00324b5c25512d52696204856e9323042c1108225021a2642132c16d04ca081a0c5c195033e128c0c549a38e76268604a87478dee1d1c00641498292267e39188111155267611a82809013202438d88aa93371dac37d88aa93331ccc41088aa932f0d6c1d58446932b09841318062932707640bf4991836e018a4c7c02712f1171e37285c6931b12c41e88558931708bc39e498986560ca42ac4987875a15324c2c4491307116c4c0c9810d11186635986189303161436a854292ff0a144bec6070b0f161c36b85468c1b1834142497b91de116a4bcc52d0a5e0b1a4bbc3a50a9925d6147810d051125ce0dd828892e3112423c845a92df054c1d680d292db0034173c29b053a0b9a4b5c25700c51a3634686c10c99259e0b6896692d306c4086806292cf096c103496583ae05b40bf45c98b1a17224b1c6490dca1aea464c8c90d1125860eb806292bf1aec4aec6e50d1124fe49f894e92b709641104959845a1f7a191c2e905ce0c8c15b4957886625562c3867a92a70d9c1bc495189061514327c8e705051836306864f0a89253e1ed837a8b831b8c2e0494d92761cf22efc6e50bbd252e29183789003200438988aa929312744a149478e5e207445549458fca1c244554943875e15324a0c43312232444324493f9272152249ec78903be1e7a49dc78d0dfe22aa2edc6e30bb524e646d86d492171d1c37b890a926f1a242c286bb0a1124d61d2849d0a9924ce23c854492632024006492f86ce14a2496c35b05d124ae38d884100c51a2e36c868a8f931f24382800c92530eac493c15301a524960ef85129247077c0bf492183be146248fc6e70ced2476124856e8bd3031c2f486e90b69135626a84cf1237014417b859d12331b8c31549178e262004006491587f21572489c60b0cff1a0433f49118dca19e2487c6e70d711a5e36c86968be316342f8490d87b604cc21746e78dd21b9a485c0970019242636c86d6920f1a4c36940bb8222024405d490589a61402481c409085d17ae36c85ea92031bb447fc6d90cad23f6258855a91f71b942db415182a2018a47cc6c70a5123de02880310b361b842c745a58c3a160e02885830b4923d60a2815500c5193e2c686de8b13162432748f391da1b4a478c44904162332477c6870d271ba434948ed8dd217a2475c54911d309fc473c6d711cb1b6430348e381f203d401e80d901ae15f600380510af21b8c2ce457b800e15f42bd48e18d821a3246fc58d0c19237605081fe91b71b9432448d98892115a46bc4491199235600382f70af61b4431648d3829e0a3a468c35f03c21462467c44908f223362a288cb8daa1614344845691931b9436a48c780a2074c462c59b0dc21792461c49102e205fa460c7cb0fae1f441528374917f0634183c307001922f6056838a917702c4205823f11730e2429381fe916f1ef423e87be916b22a4107820b0f5a22ac39f48b39162222c23e888c9163120c23c8894915f1f0410488ab0eb522b63ee87a1113a08a411b81cb04f922ae049800c91531c0c384820b0e65) (ReplayFast.packedGroup 6 0xa2a123c24703fd29ce2598a7309721982051c0a311c927c62808509035a27c41a84aa790b6002c3524aa5880215ba551c13904fd1b3e42086ce95431f9426387f69097214c005800c900b223442584c710092a7e128824f0b392a7604a87c8903b142440e834f0b392a6e115813304fd2a6653f837707c32a1c1f04a97834e15b253dca7b03ca1eaa54ac3d3085d2a4e00d801901952a46203842e951f0cbc19a8506951b0c44187837a95170cbc199843095130d141ec842a950f0ddc18b837887c315fc33383e08cc729fc2c585a10cc619bc209836712a60ddc18b83e0950b03bc1bb45cb86d2036c1eb8a7f0b952a0e53f841295030a5c1498378820b048c08280c694ff0da41dc837694fb0cd4199856a94f70a5c14c88f894cf154c2068a66903b14242808345103929e62a9824b14ef135c2b64a7586f20ab42bc4a738966117c1558660945f02b42048a2e94e309740ed4a6f812a1a92536c4d30ad529ae21884fb0ae112ce259844b08ad29a61b483d306ed299e126856e833706040cd4a658476277a52ec88114ba21d2531c3d706ed2986298878494bf14c43d747e58fd61f9252ec36712f1296e29585310f89296600d80190191295e12182450b0129561a985770c75294e4ae862094a31a4422d4a4f895613ba526c13902561dda525c7b300161b02524c8db12f128be1b389d9071228ae32985b49353257c28046c38cfe1b0a4c7c0950d4125e61ed83769263154c4d248b58aa62062457c56b12020e1a412c3d307b218ca410c34b0682114240ec4d10cc12066269856c902b160430b82be902311242364451880a103448d4161830a11440b0480d8f261e7c263871a900b002c342480386d60dda3f2c00b0d411eb625d89da8f1b02543534723868a246a38dc00b0d011c5e00587c88e1f002c37d45a580161a8a2bec1830af90b0619885a505811c360e585088e171b943b082290ec91ba6296852f10e91b96115822f0f0d1b8e25d85088b3700ec1a5859a8dc30e3c29c82c48da31b4411046d9889623e2368c0e906091b3e00586be8647016419146cd8e6622ba365c339131d1b262a088b4801b1cbc00646a78e461a9a352c7370d491a8e39986a28d831c0c3d646a18e121a8235fc71b12611a7e38f869e8d331cac34c46858e4e1a12340c6ff0d010c2e38b830a8ce31c543384601802e180214ec02705390a4638682908d570ce44bc42c786720b1a162c339058919ce38b867285830cc416042bf86620afa15ec33105790b0614a82c0857f0a5415f42bd852a0af2185c70f0615002e005830a801b207400646a790220032352c82500191a8e410800c8d431f94006469f901a003234cc81900191a1640a800c8d031e340064673900a0032338c80300191806385800c860b0c14006429d853a0032148c29100190bee17d800c85370a6c00640078c02001a2ffc6010bfd176630085d88b8b18042e245b38c0216ca2cac6010b290bde33982f680a319cc02846698ce619c230dc6730c350dc636883708ccb1b4434f45d58da217522d7c6d10b5d185e368861688a71b8c22946618dc626a22bcc6e30af1197e37186aa8cb71b8c33245fb8dc617ea2ccc6e30b31162e370858a8c1f1b84334408b8c1e022a00ac60f0029178e30785e28c6f1b6431b46238db2188a31ac6e50c69168e37285a282131a04084459b8d02166a322c6810cb5189e34086268b9f1b042e745a78d82169a2cfc6c10b3d190e36086be8c831b0434c46258d821892318c6e90c61172e37485ca82c31ba40b045298d9a14a231cc6cf0a5118de36585288c6b1b2429444a98d4612a2318c6a10951174635384a88b9f1a9425444538d0a114a1e3c661078d172e32f83c686e319041b845ab8c8a0dc22d4c64306e10c8631b83208b4f18e419045a38c6a0c8217bc63105ed05862e781608b3f17440b041098b960422045c5ab011501e62d380788b3716a403c40518b4601422c5c59b00a116062cf8050802b162c00a40078b02001a471c22d11c528860118a2e940f289451549ff803627fa315c3350c55264614c8a068647017c4c842e785ce0c8a457c821115d23de00c88f6931f0a744c748b584de22d250fc49b143d236623c88d8935f07944d74169803a05a2059c01b016505ae00e816a86e30a5c1b844538532114a270c33509c10d4e197835285630a4c15844df866a137a20bc333082d104e1998412882b0ccc20a42af85260aba018c019006100be00c802e8583007c16042bf803e0afa15ec01f05790d46197835086ab0cbc1aa40b7803602da05ac01b016918a619e8628821f0cec0874979853a25e201cc02100710d8e19b836286c30cdc1b04365866e0d9205ec023017902fe01180be89df0cf42774173804a05ca211c33b08450ad614d82b4884b0cec212442186761082163c29d058d13c619e84f0858b0a7416249cb83722882067c021019d03ee07d89ca879b0cec1e640bb804602ea4dbc4d3136d291e1b380ad071116862d0805092330bdc48c866a8af315e400349698db6238422f45f98c1e17e22fac6e90be901fe03f896891f31ba447c462b85ee137c31586e30d5d291637386d28e0b1f3c3824a4388fa150a520c4ad043d28fe2438548947b1044207891a947710ac16583868b9b1c7c200838e827b014409e859b0dc2173251cc4cd0a25)) (q (ReplayFast.packedGroup 6 0x12742a683a9074a14c42978b85170e25cc3f787f10ff61fb45af87a897130f442ae4973893a15341d483a50a6214bc4b98877113e220c3df886916bf10242ae8a4707a22d7c32a4b878eb21d0c4b9c49d0a561534296853112e52e1624e852b0a9a14b429887fd114225ce0ef897302fe0b7c28c851b095613c40df828892e725cc0b94b838eb228143a94b81885e2d7c33c4b7f85ca0cae19582b696fb1fbc0e5879696f71fb40e5879496f31fd40e5879c96ef1fcc0e5879a96eb0ab447b4b7386fe025c14d4b6f8ffa08243e24b6b836e0632524c021004a05fa13dc253051103f624e854d07320ea41d2827b0a5603f45b7820916d61fbc3f887ed0ffa1d9c1b380ad08120e24524865496d703f413d849d0a9a0e941d483990a5607042988b6905122dac04f855b011e09541128b71895a06325b7c0fd04f612742a683a507520e642988a5b0f6a1edc3dc876316db0d9c488c40912212dae14486b3051e04340ab491187b604b448840fd8a6203f44c7c0950d8103f613d849d0a9a0e941d483990a5607042988b690412263c2ae80fd051d2da6453887b10da221c3e183670812291c32a88db0d4a25e404a878084f709ec295875e96cb2a7c2ce840d0add2d8e224847708ad09ee298849d0e7e15341d2874f07521d4c1cc87510eba2d8c296875708120d9c3a686f703822d942a982b516d21d0c13d855d07a228c6518842e96d30a244b58255006a2d9e0b9817e96cb10241b389a50dd61bc432289bb03e218d4224875496c7070411a827505121d0a5b0c4090ca61b9c4dd81f513492d7e46d8a3296bb0f6c48f41bd8a3614640de8b5b895613c2102c1e5049208125acc2b705c12d5e0e5873c96ab14c429787b704121d42318c72309f618c2088c5370a7a22942048878817b044405e47718596116a387c7710e1d2bf657989da915f0aec2048afd0a3a148c4574b5390ae131c26285a4954b147c55283ce96a308b410d4b4f86f2148c22a4b4d8a4a23325a5c3d5080a10ba5a4c34908552aee2258aba968f0f54202842a968b0a942c24b43834a10cc2178077020e16025a0c2b50a961f7259fc3fb14252cf60a58b3e93d72cd44f54b398f9e0fac59c4b35953a1c2a4f5c2b50fba27ac3ec84790fad27ae3e38b3502e214cc4f54b358f8e2cf436f858d08ea0ad43ee87c90fae120c3ed809303be1d040bf828f00522cd259fc13f00c52cf615a85470fb92cee0a3828e96730fec38b406d80e201b42184b378936281a483c03505c911be483846e966b046c0664b33838205fa598c2d108a92cbe09c82848b7723842dd44158cd61052596c29f06fd2cae293838a923f15bc48f842e965302b415d8a22964f1bac4ae845494a7115452982d2964b236c1ba46578cae10aa205c40b0806246a591c6410c992c86121824512352c7e26b84d1123528c65188678856b0ad43ef48c1918219e232bc657070d2c7623b84d313e526de23b89b693eb134c4fa4b1b857e286a58cc20b0a89267608d899c95cf2b9c1c64b17869210c2581c8190a3a11a22f7c4fb0e46153c2b645eb8bde17ac32286ed1605244e4898430922325e4488842e8083162c2cb8040817f034c04680be962b24441ba4b0d8a9e2c32589c367070d187e16984690d26187a588c243038e0a0a587c4d3103215c42a78450961b154448d4b0b81420e3a584c52308d11c8e1a78722960f02b44fc8527071106ce28d8511036613c2582caa30c06194c3738b038712147c4d24b0185720e3257fc4bb0a012bde1f4855c9463236c1bb42b58a5e1f4c57b8475056a1f54295852d0fc228c43ec8499093a1f5c3ed87cb0892134c15d8afd88d21a6c34b86450dda0e1c564c51f159d25061a4812d07b625024b0cafb159228b409f896105112bee0a58af983ba0a3a460c8db118128261b3837714120e1a57bc5310f4e0ad42a6852b0aba14b429783d10fb21f4c518837d0fa20d9c1bb86470ca6291c1c3874105760ebc3e54a0991b6195215ac2b514121f441d0854c9413282429687d895df16242f74a098a5e1f4c2ad84b115de0ea43e587d708f62822577c54d056b156c25884750a5e1f4c15a87d10fae124c3ec8a0915dd2bd622a8af38d1a0dd2504c44914110ad62ad83a107de0dfc195849d05692bc647d80c691830d9c1b988c095df12743e546c387b60d2409986c295571c2c5554aed871228ac0634aeb812e1f22574c12d018d2b9e322869a95cb0fbc2ae46c388661b0c2844ae393120ad2570c12704fd06d60da818c95bf039411041d983c20762312c52f10f513de1528449057628244a986470c9a1a4c312846909ee0b4a56ec1cb0f452b6e11787a295b30a7c1714ad7815a031a56ac2bd0c2e18b24a0c94113a52b4e1ad82ea95a314842b641e983ce07a42bc4acf881215aa251c4550a460dd206ec2190436128c06e85c50c652b363b08acb812a1a0226ac5090a020d3c1a284d4959328b41454ac78d16117a562c77b1587025434c4ac1812a1afa55fc1eb089a18d255ec1ed06d618d2123c1e50152091a55dc62d089a15ea55cc6f90ed2246a53bc661153e29dc48d46ad8152031a17bc2f70d59136e26d856c956f1e343bb4ab5852e0a4c1ba4ab3865e0cd427f4ab18f221bf43c5891a955f2124409872512352ab6473827c955704ac4fb4aa9899e11a2538c28f14e2) (q (ReplayFast.packedGroup 6 0x2a0454c45f3852a17ca074c00901d129f619c833d08e529de53e8a7689fb0cbc27e49f1951e27c2331c3330cc5135654784d495330ccc54c4aa995162d0a52dc409160928f60768aaa90430ccc4104a2f866a2c7a391c32f0e45102e199840a93eb0ccc51e45cb8aae172a228c33308a117ce19985f289ef11fc27b476f8ede2ae24b9c209145d166e098859a925f11dc4fa416183d60582366c47b125d030e06080c28583007c160432380aa0c8a364c6c90d9904462988110918b027456047938132268238dc7930e351c5e3e787168b4b215c2d242c7804e0b1a162c02705891f7615a87dc917f2b7c45f821e907b0eac569461d86d20dac003861d0c660af455446ab8a562314437852f10fa1aac060852d1136296c5748973107a2eac4494ae98a562314437852f10fa1aac52d852d11360d9c368878311262eac41e8b871112255447d897893bb0a942ad855d09620f44579892e8d5714ac462886f0a5e21f4296889b0d561274574497b96460de2355cb090a561d7c4ee88c50e721aac4bd4b098a5614bc43e88c510de14b444d8ae9907a224c56ac367089211ec152845b14731a3c2c4837893bb14ac296889b0a5e21f43af83af107a0aec1d68889118a21bc1b38893089211ec152845b0d0e1a3c32986270b122772501c49d12f700dc1734621964a18824aac0ad15d105460a880c6918b14ac5c5463190be002c4fe44fd89fa18c2368c09513f903a607483090da22dac11242558442089412a818c915f11fc15d86968a0b01d403985048d2f194c3498b090715188e15283788c3f14f404845f38812101456a44cf8d2e1bb445a42d785120a2c0eb8b3c818706f429580fd0be62dbc311852d099e2e840618b95102214bc5cb40c388fe134c2978b9713ea1a6c3138645115e2e4c46283a1165a0aec224847f0c3e0b5c19f80c3071a100421f88c587de280a457c2a51739204623f84d3115d1d3634689da8c471efc10487f68bc311ec4084459869604ec21942d9869610c20fbc47b089223120dec1bd093214ac07e854d14720704298852d0a5e1d345d381d901fe0b6422c87490ea21d5c39f87470eaa0aec0fb847b0892178431183a10e9e2ea45114623812e0ec22f0c2a5012e1d3a22cc52f0a5a17cc5cb8b6f099e2e845d787850d8211641528bac88b31ea45c8852d099e2e84224847b0a5e2e5c15d897b08d213642f084bd08b21a4434785e30c4e067c18a82d28bc31ea45c887ab0f6214b42678ba108f614bc5cb82bb003a13744aa81690c4605642f081970962156c3e14b91845e263a311c62311fe26e416b8a3d172125562e985d70cc20144207836d12aa26e25d7c2090d422eac5d6c09717252eae224847b054a2ca45d4cb8f08b52e9e384870304121bda3a6c7eb0e9a08243d942d9893206f4298852f0a5a153429580fd01fe0b643aa87490ebe1d443ab87430e7e11ec22482bb048211b434a869b0d2e257432286ed17461d4c1d0874f174b0a9422d4ba38812269428f838685b317cc5cb8b6f099e0aec5d0847b08922e7c2368b930d2a1a6c34b83a112ba189c32286ed172a286c2048387071a147c14b801b018602b422d845705b21ec43d48785054612dc1a5821112352e7e15d82a508f611242368b9d8d2a2d9e46d8952947314b424c852b01fa2d9c19f8a3896cf146c5cf8518947312642a68b67072a0e840de80fd0a622e742f98b971726133c51c8ba18fe608243dd4a39854a0aec23d844914a6187c2588a38973b1d243a787550ea21d5c5ce82a5057611ec22484cd14a612c42894b9d8e921d3c3aa87510eae0a9415d847b0892187a5b3c4990a5603f42988b66837b126429580fd03be15342968531037a2d9e5ce85130a320c9c1b0805716cd2e765cf851b173a13c417f836116cf01f45b34b9f895613c45cec057007226c2468c5130a320c9c0408360837b077c0de817f0072015c468835f09e22e6e255851a837b077c0de843d051a2e660dd8172899f1fd410487bc8953133c0c384a8972f1fbc10487b6972b1ee410487f097271ed410487ec97070bfc5c14b9181860e325c7c6450d1d2e364368ae7812e1a92504c2bb015a2b9c2344a038f8608243fd45f38fce08243d740bd812e0032048c0910179084612184dd0ad903f629789730ea203f424e82c90a8214ac3af8a030ea610243aa89a10e761d4c3a8873d09761d1c04b874f06ce0f6c51883771412084432685f311c218645b182be946304cc1ed8a3092e714c407e84f3093a25cc2958b87114e15742a6855b065a0e94264830913fa02541fe4b8b812e27f25c3c49d140525de04a869e92e703f4279849d12e625dc2a683a9093a15742a6855b074a0cb45608b69970613224bbc49d12ee21b24b9c52f093a25cc5b48a03110d2da61b98563084e2da25afc249126125ce24e80fd12e615341b9852d09e614bc1d48b8716be22042ae83d10ab612c45c0868d14652e1e2ae855b065a1a7c264809517070c241fe49738a5e12743db87c30a9a263c1d283a90f6a1ee4096897297032d8c43f4b558d0a02543bc49ef846a247a4c7c98f0ec525ce2048b8081fb12744b98b550a5615341d483a50a6203f45c38b830eba1d7c39f874f04820d9c2ae873d07a226841bb873b0ca204cc11789ee970f09bc1048b6f0f721ed43e1840902722e065c48b8092e7) (ReplayFast.packedGroup 6 0x2d604d80b48d9700dc24e86ca9853127401b83af0d971b2c1734c2781261a9205ac809016a2512386c48509760d243864bd98a5e1dd205acbd9048202d404980990df628c42048c198a5e1a7a05ac0b510112a6e4be8a9a816b02d44a249f388f227ca05acbd9183a03044cc85470daa236c60c80b507b6309604980990df502d612085470da61b9c476801b0dba19fc36a88db0dbe237c05a4c198132306205acc23178a07f405a81fe978b10345e241d3850610cc0d381d2981f0f642b88c17104a18ac19c8c0e984704ec141807708653086243854313a61b5260fc4870a8530761058998983702543514c198a4e024c1bb83db0df502d660b83770a3e02d42b685b1035a168260bc335066615c249bc4bb039624dc3d64bd997b2303260ac8e90a8d2d26099822f04fd0d1e2048b488227087c089822486271c8c26f862b0d6e0d1c2c142f786260bda518c3db0266247c28f8a308c431214152862105a5304e5178b0d0ad930462b8856f0aa228ba607ca6b050502d61b3836b01692c5648f842f0a3e2c52089c11301d5303604986c0981715745c9855b07d62d0e26286ce960b131440645ef960a15722f3c1a3034e2b440fe41d380ee01442f785e703a513062248479080a151c36a895d0dbe237c36986e70d2625c415282ab168615b440c8bd709b21304604c13b03920a0a5a1c54f0aca2d0a603c5470dba19fc36a895d09a6233c26084b1097a157c31983d1067210ba602c5ad0169300e03884328983233c4b882ab05ef0bdc2604ba787d22e9a19cc1270671006e00d801d04053006187837497ff002c48b4be780e62f9a5fec4cd02c611ca5fdc79b054a1e3a5fcc24104761e9a5fbc62f054a2e5a5eccbd9104d2fd60e5897e95b30cfc56c4bd9928a026c049853d0d4e2f645ee4bf1890e2fc25f9c53d17b92fc6152854316ce1b525f6c9bb17d90cf619e838882fb120415d817c97df2f7c2a14ba98aba156c5208ba8944312045104bed871a0aec4164a21857610240bec5430da6194c0be8a2097d71dec3be88110ed92fa63cb878f10221e7a5f3c07708612a562028a9497cb18dc2fb4ba5889211ec5d24be38d5e13824bdc367054a25ec4974529925e19042944be18af2174c0b44a218dce28825efc67f0db92f66204809917b12f76049869e97b71b7433f890d0f012f6604986fb0d7e0d9c5184a218ca61a4c1c3851f0a4615bc510846c944f26ec513854697af15b410884d908a12f56049809b0d7d2e7622784d90c6a2e7214bc55b0aba2e4c44184c507d62b8a14ac295052e202c204838697a7006c00f838c97a329142a34bcf8b5e295a3d9c87b0f6621b25e6c90914310b6609882d88c37186c2eb4bcb885e0c441e9866095c309145704bc988122c4a40ac33110292f1e00d801f14461c724e9c8db13a52f16093842e978728e43d64bc196a6157a5dfc3f717712ef60a7814100c52eee1ce854c9773002c3a34bb7847a071c13e4bb580161a125d9c1d911852ec611a84cd080215d25d7c3eb07f6292a5d4c3eb07f616925d3c3f715c52e465c8888d090e20da5c8c489090620ca597c3eb0ab92bee005869e95c7002c3534aa18616002c14d4a7d80161a62538c55d17260fa42d24a2d8fee13145504a29804600941034a2590c60fd43b94a2182c608d4103499583962cba489c139122609fa33ac675082d017e02f8afa92d7017c51442d780be0b5a4b0c05f12c1076602f81d892d3017c538400b80be002a4afc05f145901fe02f807e91eb017c4ca48ef80be28820edc05f03b5050e02f814290bf017c47a485b80be25aa031c05f00c5215e571837e810701f4041817e90a7125c2a64311885e0c44218484f87f20fa41fb870e8cb32ca432e86590be219044fc852508d117ae20485ea89ff1b344af84fe80bf216c02f855a908b072c1148841841608dc13e45cf827227da181c4d10b9d0be610689f880bf017c279830305f21322415c92f11de1b323f5c4831631187e30f82068f9f12c40cc47b3881226ea19ec51f14d90cde1b38409146105f6050838c80bf0cf419b805f10a605f4288467392fa09f20bec05f10a60cdc19e817c867708dc54d417d82fa145a19cc13b0b050c06152897084d307945c8417b854a25a42a4406192ba1b3202fc85300be05e40304175841e04ac4bf406182ea289202fc30305f2132c4298a7d109e2e9c258830100c2017c181833b067a20145d487cf0ce62ebc3d9826903ca15743f5857510ae217c24c852f0aa62894422849906720cdc455817b06fa210419586c705ca0a944154baf94fa213c258853110ae23c623c89e88fd711e447887ea975b1b544ae88d88ce729f442784b1066e0cf44908475093620ac224855d07a2115c339868f012e16244e98840975308940478672974f0184181818c94fb124453e4937890a0d2449b4afb95f625ac16b4ba18a8a225a4d4c9a916c52e76375856c917b0d9c45e4b97919225c25c9c55b065a15725c8c24903f92dbe1f483f71495232e46585429353134c4d44b6b87ea15725a1c5f308d10c9e28c83270a252cf61528b4e965b014435a4b25812e1b02591cadf0d812c7e0ef828e9613039c1104b058ab62cfc1f58af3898a292a574c4c50ab52b4e44982410f752ae61d688aa9557039c1e74a9987d215622f7c32f0bdd27c600e89f0951f)))) (q (q (ReplayFast.packedGroup 6 0x1b4c3738c170daa25742c685bd182a011c055822f0322070c0e4876901ba0f443bc8c4701bf037c2a7844b0ade115c206848703a5037e1ec8451181d0376279820f0a8e1b4c37386dd0cfe1b7c46f86d50cfa274c3bc40ab89e6192409c820f0b7a011c05183db0ec1028e09c820f0a8e1b7433f8a950da61b9c60b86d511b61b7c2c688df156a028c5e284331846253c54680cd05a228c2023c649008e306c09c820f0b7a2e2409c820f0a8e1b7c46f82830dba19fc36a88db0da61b9c60a80ed156a10bc21984010146072c11481c30cfa1f6c41089d30f26127c402855a8147083c2a386dd0cfe04e42198bc50daa236c55a86df11be2a5436986e7182e30546158ab50a3e300455540478c92011c1078c1a808f19240c783d101461e8402386f311be2a8c11480aa808f063c1e880a301be1e84447881f10aa0f4c1ec8649027216f427980ed016a04242b789a50ada100420684290c061814303860b0bea177c2dc867f043a011c0e4826b0fba08a424684a1104a18ac2d98449157a03740f284a5816e2762246c19f00ce0332214c401085104263d083d10e6604e416483b701be15bc4d2840110f21b84084860708532a8c11487dd04d71e4c5e04109814216e406340df8aa602ae2af87dd16a603a435140a3831e0f6432481390b7a13cc0768c150a8e1b4c36f86d50dba1b9c46f858d12ba19fc60b82830146042460482290322070c0558401081a037c2b6842904d61142214c49f094a30fc0e9c45d055a23dc06640ab8ade29ac28e80aa821304e41418c1707b216f427981d28147192409c85470dbe237c14186d30dce305c36a895d182a063c1e983d90b7a13cc076848d181208a40c881c30146103421480df021209ae14c80aa821315b4204840d0802305c5eb891b0582127c2528c3f054a121c52940df8a3a02ac58640a38a8e1b4c3738c170daa25741e883d307b213cc2b8856f0a3a153c59f855f098a02ac31580a3180e1f5a055c29308ba204a051c5470da61b9c2b7854f0ae2305c36e83d307b203b409c862b12362094603848101fe17145da80a301be039c0848221044a02ac0db826b0a7a21ca246c1390a8e1b7c46f82830da61b9c60b858d182a0f642de81d383a615bc2b6840d034e231c4de80cc83a71e2c555418f8c9204e42de84f3031e1bcc37586f10dda237c46d867f12122a8c1418c2315162f1421784330a8e074c3d081c30b1618ec546835283a7207c2008c430f41063e32481390b7a13cc60b81d3098219dc34186790cf61a4c46f88db12122a8c1418547038220e424d87a1181208a40c7819103861f7459f8c45162a100420684090b0221e430b86650f260af45a98539112e12342b684cd0a2a0cfc62585a2891b147428f856506ea11a4155848c962b2c54625c2ab111d311640f81390b7a280448f840108a2127c3c985a4898304e42798a95178a10cc26086050c0e236c2dc89090a8e2a3440f8c17027216f45188c2d80e20332260c13908660cfc2178401178a2a5460b85bd09e62a8c1418c23038219f440f88391462126c18687a104521f743c985a50982089407286a28cfb308c09c8433178a2a5460b85470daa236c55a8a8d1461074e32481390b7a074c34186790cf619f446f88db12122a8c14185470f42063c0c88c09188a247c62583410542169a0e9c649027216f454a842f086611641a08c2d03a6181446d8c4b881221e440f8c4517ae14e444b4c458a3e0dd4152888e83a704e4217881f08660d042008c1701da2a8c14181d3188708a40e187dd10421e4c24f8b3f0b4930b62198341085e100422c8bc5182e13cc0768c150a8e1b7c36a88df11b6274c1418ab5185a08a40e18821093e30fe3eb8793167e2ed2616caab152f2a5c46341d3978a074c2b68aab8aa6153c2a882330bfe18ca10ec81f09e629ac200855f16a61e843c983cf0fba03542a98229043a15b40c381a908a129ae54584310ade0d4c2a78bcb0c7928c61a9863d0c7619842c5854f09b516f639885bd1525282e14181cf14d5268600885948983131450542f7982a2a5446784c1032210c42b884a105ed1e4e1f58aaa8c9302d43a98a310f261d6c0de89a101fa1d6439d874902660f6c324867911b6275c3aa4793946202d43a9820b0e7e1e4c39d83370a7a1d42518c0b50ea630fc3ac8c45188630b45184c45816a1d4c3ad8c45046a08ec624c7410442023c3a34c45988a151c36a88db0da61b9c37a87450e960ddc28f83670eaa15bc3a884c10a721d5a623c5470daa2574620ca0d11b130fe05a8c3f18863102622c3db1345310e12085310e7d310661f80b50ea61e4c518c73b146210242978750987f02d43a98c41171230fa620c23504761d04110855b0aba2e4c1e58a41177130fe3ad85470dba19fc36a88db0dbe237c36986e70dea1d146118a6906ee0dec28f8c2f05561d525abcb5704f930f60d5846a8b2b0dec21980cd00e22a3416883530062165431f4c3b87f60fac3f24c2f8ada30bc2b74c3980da032a0c9c19301e130d62ae8b93186930de01d80f0986b28dc1fe4c3385560dea618c3d9068a10ca535cb110506304c2068a6a985f10345174c2d967e15742ad83eb098a2ee2615c1d30ad92a3e28f854f151d02d605a88269607134c34986e7160502d605a899e8b5706b45864007800e16aa5f5cbeb0ee9) (q (ReplayFast.packedGroup 6 0x22643e18bab107525ce1528485169d1b2e296879c8b5f227c365810914de14bc29887a310f61e043e181cb025609042d746cb808e0dcc4b983a90d961d724b9c52d113e226441d889109a61e8c030c47f00c124b65b58779045e1e6a480cb6b0ec6238e1178784917f08d45fc8221043e15742ad8b93079612b4525483d8ab615745c984c507ce2ed2412c55b0aba2e4c26283e717711c3e1f3870e83cf160447685d513f2080c0f3816a904329bc3c047cf84321e4e0ac816a85ef0a4c14c84548213011c108820f02120bdc2e287928f93262415b47b38a32146c26284f08f270424108820f04121f0444e8565041e1e840e5888f0f1712ec370c477135100ae2e2889c802b00f4015801514a10bde10882f7021309bc08482108cf30fcc2ac45c58aba0f9c5a9855a842308442e286790f161b820a1c11b02860a040b78b328f1714b42e246798e7e082c296875a8b8b08442e286790dc11bce3de820b112d06ce01b849b06b620f419582b705fe06ca370cc1d181919e62e28679008e14bc341c3ad06e60b1c50188008cfb20bc24e89868cf3011c55c852f17ba0d9c33c889511161214152879d097628e422f467995aa1926049868480c316cc25d80610d751716108873f0eae082c3ad81bd01fa1d643a4847f0a5e1d441b3875d13ba1d522d9c1cb15fd16c623d888e842316cc10885c50a7609bc02385b10a7a20d41638875075600dc324888b116222542a186d50db6236c321879d16f2254c25d8ad90a1117162d8853d0a76222c5f888748b6314c42b2c53b112d08462d98531042215922d6c819148a290a2b2c0471332118429e82c710020eac01b80930c9222cc2a186d512ba1a14207c681001a12ec46c42a189622362108c4a50b5a14f4059c4810a861b4c349865303de2f1c2d8817d057602cc28e856508d102ce208840f05760d9c24085430da6194c1c586e7182e1b7431386d512ba15b410884d90576120418088130d0a021415080b28b6312042a186d512ba17122d6c531133216ca150c5ad0b6219842d082a11371192624d892c8b8b0c0443945b38b6614ec3ab45bd8a861b544ae87ac8b671d54298875d11fa23c43ad45a380c606fc28c451588f20a944c2446f82fa120415d856908de150a252c241094a1306606873e894b08ec11a8c4901261f24075c0931452026418383050442087c075805d0319037e1e2836b01c1011e2b1837304de028c02388868147158c1378373008e02d406f84a50eba1e8c53787810146158c1378373008e037c12085310f85129607e81bd1076227c44889370f45099648089b281bf011c06f826505ef083c4514265816a1d7206fc0b5008e037c11a824104761cdc45187c30fbe151c36986530a7a21ec3d9840901422f6c13288be81bf1e8c3ae81390b7a208c42c88a30a8e305436986df0daa1b7437388df0b1a257433f8c0905062a540e581c30322129444882f701bd129633e89d31121011e3248047098212942d185150a622e5228ac799045e04ac29887b904fe181c2dc852f0a2916be05681508b57104c33485d68b47090429887b88a2b2b5c43840c9944628ac064415182a20a0a260c047110a192410785470dbe237c252812b14ca1f543cc822f04fe08d4110808f0d4d12960238ab687c3148428f8a8f03fa2a1c2d58570856b0f8450040ab91c600ec07c40a387b604e405140478c92011c05581098a62030a055c0470c9202ac084826b846a090411d82b50442023c29886c0821304e408483db01472d2413580a2821304244b9852f12ee1dd2084c531131d028e305867f02720424051448d812a0032055c6490156011a214c769012a0a42135c6070c1616e433f8c030199074e0e7834f13c20a0a084c40d178a247c33c88db140102ae298878512e614bc3cb40a388662a5430186050c0e1b9c46d85b91526305c066837b14022a341498108808f192402382350476028c10780b68147011c11d82350c9204e42de80a301560f6c0e987dd17521dfa0e9c3d907b60f441218245047608d409c85470dbe1b742c685e30cfe2a2c0e982710392033410e826b066f2a743b2426b843e157c0c084b10339074e2a386df0bc616341e8823b046a04e44bf826b019a019c0e9426b827225fc2a386dd0cfe2a2c36f85e30b1a0f641ed83d10486091411d8235019a08740e9c1d316690876007804083a7087c2af81810f9d02ae3248047047608d405580b78fba088404786a2815704e42de85470dbe1b742c6867f086630b409c85470dba19fc217840915161b5446d88030dbe1634122824114ae16bc25240a39712192409c85bd008e1e8412282410272151c36f86d50dba163446d867f10062a2c21784330812031c06680b700e22f3a023c649008e028c3bf80ab04121f0419b818f8a7a21e2055c04701461dfc1ed86490e62207c42a8139015608bc5a486030c0a181c30586e70b8e236c2dc867f01f20dec50080cd152a2f142198319007604261688c2f146103762c688db0cfe03344d0837a81571e84051c0470c9204e41078c150a8e16f436986df0dba1b9c46f867f050602ac06e80a3045e072c3be40dd952a305c1ed83d90ed2282c3be40a38272083c2a386dd0cfe2a5436986e7182e1b5446d86df11be2ad421980a3068a282a055c6490272083c2a386dd0cfe2a5436f88df0506) (ReplayFast.packedGroup 6 0x1e141fa81cb031e157a079c221012214fc021c21f04420544514808f060d003e05b83c7041e151c36a88db0dbe163446f86d30dce04ac5498a81001e090460b86ac801f02dc1e3820f0a8e1b5446d86df0256237c4ae83e104de003c14181cb00862de41e88a010b59003e0078381078e02dc10785470dbe163436a88db150204ac0668a9311be2c4436d86430b921b4c3738047084e24242798235048a088406a853d0f6222dc3de84d301e2141c03880f281e309141e3820f0a8e1b5446d8a810dbe16340958a9311be2c442e486d30dce011c2138909039e09c407b400f878e02dc10785470dbe04ac36a895d11b6237c1f0826f001e0a0c0e5819b00871e746208b76801f0f1c05b820f0a8e1b7c2c6897f014204ac0668a9311be2c441f085c9046a0914110821f01aa06dc0e78271039603c407a800f07a20f7c2af80431482165c0a887b10b1506de1f08235078e02dc10785470dbe16344bf80a102561b6c32186d511b6237c142822f031e157c0cdc3d114661e5a0c7c21f09e612c45208151116e24143de4151836a081a05bc061130a063c23080e5070202dc03087c1008e109c12083c7041205443ee81e50aa6277c115860311da17d43738247043629e42b780db0b561f3a0a8c3c7025602dc03087c10482082433e82830c061b9c44783e10ab6018425887a1078e02dc03087c1041204ac12082830c0e16e4066860512ba236c2ef85c702a202a41f080e50702011c213881f0e6208bc0cd803b007e00f46088a8312e619b42c98030831f0f840308047031e1dfc1fa88970abe1e840e584b10dc2223a0c7c0b700c203941c087c1112e215440f867d078e04ac2698047084e09041048151050602a430186050dce236c40c85710a3e153c2a88a83150e2462072c0b700c21f0402383c70412215439883e109e621e4056818f08c2079c3bf83f501ca1f744d788ed0c0622b2072c77f0abe1a8c0728adf044a06dc5b841e7878e02b41b38241041204ac0a8897f15da073c0e385b50822079a0c7c06110f20f8405b80610f82011c1e38209015a090444b84d3021216d44bf877f07ea1a1c2af84b116c6223a084c8ed0dce2b444fc40b780c2306c3bf8109031e0f1c03080b70f42072c09581510506180c34986e70aca134c2b88385163a223a05bc235047602da1f0c4f307c1261660d877e92ef1b4c2a347cf83ca154c3e78268833703e407883d101aa157c11284b1033512e615584b909450f1e4bb83c7184925de1e389a28c3b0d9c30e41d38276074a0bdc54f1739019e243817a8033006403344a9896a12a24a6cc1718250056154801486270cd418944ff95162f2a10ec47f09fd019e033821c85330a6455d44a98aaa12a240ac915181516be00f881488fb0fbc5d343c7878e08bc4a643c788fa0f1c03085af133204244bb81090a8d16be03085af0eb511f61e3847d130a261e117893a930b0f1c23e8061021226642a289778dbe237c13e81cb127511f64c5810900c21d6c2a286df11be2d5a1e3c241098225dc11d823502120f1c624401386ce254c54380f10026010a1e3c53b1276024c3428699063f12ec46740f38b4219bc23e8a830ad60f1c51783df151a03cc18f850881ef1684337847d150615ac1e38a2f07be03dc1bd43c786d20f5c1e3497780c220f64cc875a8a43073c097828481ef0c6407b447d8a3e2612082c56f020a14821f0c061114604244bb85470daa236c36f858d11be1b4c373889f10b2208c39a883d08fa1f0c1f086ad82121dac0238427025625fc58880ad015216843378a830ade30441ef8a0087c304242a386df11be1dac2c68047084e0f8409186ac87c3151c36a88db0da61b9c47683e10a4126165438b0c88fb11f429d889888fb227c03088a30212151c36d864308f925fe09580c6907b018445181090a8e1b6c32182410f8614ec44c847d89a611f441e87a292ef227c3ae897715b602643c0497792ee018445181090a8e1b7c46f8add04f925de3ae80611146042412087c30a76151c44c86db08fa190c29d889909a624ec41ec5b311211dae09a81cf05051b2e40c8449164d19f60e587a08b5f120c3aa42b58a9e154415a45218ada15bc26b8662856b147c15a4061808e16bc030852d1116148432cc83d111914862698061008e04242b1852f170e21cc41982bb08fe14843aa85310f762b4c32c4521970e20cc23f852f10e60aec2b1826f0a621eec5698b030132180c3cd8b770ef208bc3b54061808e16bc08480610cfa14842988ab90a5a1ba43ab87bd16d602b43bd812b15e2275233ec52d170e20d2290c521008d054609581508c4b236c4ea4521970e14b4297889510ea20d41b382a517861b2a030c0470b5e042431280610a5e14844bb867c85c31f2417049778a6222ac1d487af16d602b43b685b78256031c2db85ed91b62e24519452180c211ec290836713b91486023852f0ab615745c9869f098a0f9c00540618a5e0424023853100c219f45c387af106e0904269847712fe14844fc89770bd925fe120856d0dde25de32185b30f1d19f65c3882e80c314c40308bab12f61efa030c87709a60182312c0470b5e14bc3128ab91049189602385af170e189433e868386ce11ec4ee467d88c21a0c3a446258ea221dc269867d00c301843cb45af9122011c2d78ab90eba18942968531140a))) (q (ReplayFast.packedGroup 6 0x16042c980cd14d2090c20b8189162e00040184143846a03040a180918a7a088404880428287050c104853510e209142958878848b04e43db826f16fa269a121c5a10cde29a40668a81082e10c458b88f700220de428f852309f9084656f86a6841308d429a810390f62e4c2ad855d043e12b40814143828614d443b4143846a14d40a141b78f02069e56f86a480e701cc42a414390f61f4c2ae8b930ab628dc2628afa82070f9c57d40df8206041c51340d586ce2bb2039c84702722a2c2c3867a808f083c10481b70f81003e0a18013041e151c36f88df01be09fc091812b04fa01cc06a86d30dce003c36a88db008e109c39a87df0aa615b40d382b481bf0354007823b0fbd0356109800f1042003c0a18013041e151c36a895d11b61b7c2e4858d11be04ac4bf827f050a2a4c0668859014208d41208245048601bc3e18a570b42184c2e180d50a7614f4103889910f6058c4a9846f0022099415840d587be2a1c06f80f4801f004c10785470dbe163452c81430026083c2a386df11be084416080d504fa003c02386d30dce09fc0398123084e0b4c0e186d511b60ad21aac1eb030a26d215acc1715020ad2169cc170f0e1bf42a98a96858308440a18013041e151c36a895d0dbe163446f812b14ca09fc14280cd0f9a09141218bf90a7614f43eb87d90fa62d9c132c06f06022dd2108c1430026083c2a386d511b61b7c46f86d30dce011c213800f018208440f3877d10361cb4428879f07ea157c132827d04fe070c0398123056b0ad4331856e84cb08d41208221043e29043df81b50c3d08460a18013041e151c36f858d11be04ac4bf827f014208d41208043117d079e2ad855d17262dac1f04143808e003c0a1822f03ce1e7c2ae855b07ce2c120f3cadb0287011c0078821028606ce23f877c828720845b58046825f02cc078c8090e9d03be009848303962ab42a240b381660994448800f0cb102ce1aa8c2506aa261c05984a50026084400780ef0a8e1b4c36f88ed0dce237c07840ef870a04bc05984a506aa0844132842701de20040098563036625f424d835b075600dc174802704fa050c0e082c081df004c108800f090e0a942a280ef0da61b7c36a86dd11da1b9c46f88db12ba189c00d8c1703cd0b064cb83e7140d079e13f89d503cd04be613835481e3305c00d827d04fe04bc08f85e7118d02ce0598c0d06a902ce2b1801304ca0d54078800f111a129429e853b111606cc059883281e30d5405d8013042212941328547070a309436e86270dbe237c36986e70daa08444c3827d04fe070408d80f11002265c1d5835b07ce2cda078c013182e257446d800f084e275407881e70a7a0f1a0f3c11f025e0a94243830103860b041698a8d03cd11fe2ad8b930aba0f86262870e81df1b5446d86df11be09f414180ef06f50f1e1528b670f2d0e161aa800f128d0d5605d8265001e20943ac42b380121d1a132c56304de02d4023874e82a307f40ff816702ca27fa030c0610efd004e0a88013066d05d624d851082a3004c4358047002621ac009800f113a17140a84061845e1e82009c52f002500ae0568264802700ac03082b315ca14c400980c101fa025c04e86a70d821a0434f86fb045e05d2159cae700c314c4030802b0026030407e87b510c2090405682b307c20996204826485672e1c01540e585662a82051c4770d9500ae072802b110a028c13542658bd627e41328b06805700ac072833680570544072802b10d509ae19b886a81cb14bc0a880e504d622ac1be855c84d7039405e815101ca09ac009835504de0274298809701861a9c34f86fb0d02245c2048349045e244a1aac3a101ed03961aa852f002603041e383b1115614b41c280e510c2219c408886286ab09ac0a880130a5e14b41e3806110c2219c15d847f0fba0d54104819b0c062dac4ef877288ff15745c9855b0d7e0f9c047800b085312b411243e180c2218a1e3c06110590e16030886886ab14c43da415182a2228a19bc0970d45079e2c5863b06a9066e05688ed0ca6066a0dbc26f01850546573815083372cac4fc418f812e1bea0bac241015a296a0a8c06110d9042605688ed02122ff4101410589a611fc23440f787de2e1c42b40f3898e2bca009c0f30136004c40480f38026242c3a740f18a7a1c7205dcc270eb9007e00f801d08d902de0f288ed0bea1b9c13489b50ada06b425387cf09be176435b402b801e00aa009c061001e227402385c51145003e05b800f002602ec06ac23b066d004e00780b7078e083c2a386df11be04ac53287870dca2742007c0b70026003c05dc3c7041e151c36a88db0dbe163452c8a81078e083c2a386df11be1dac36986e7182e1b5446d858d008e109c15a8104801f004c0078235048214ec59187628027003c05b83c7041e151c36a88db0dbe163446f86d30dce04ac5498a810026305c14186ad039614ec3c24013878e02dc10785470dbe16344bf80a10256237c11a82410442035402187b1002603c44718284802709041e380b7041e151c36f858d12fe028411a80430f62088406a82450daa236c0958a9311be2c442e480bb039e09c40e5859d0b32004a05dc8e302e9003e1f080b7078e083c2a386db0c861b5446d86d30dce011c21380c1001e02ec60b8ac508520ad42d640bb8a82158c11a8241044203cc29e87630176) (q (ReplayFast.packedGroup 6 0x18438580ed02862dac00c8139156d006606f8061003201bc0918aca80df050c06f806100de1232091c229039627ac14188e7168101be2ae855b07d613140d1822916710186030826701820242030c14300c2037c00c806f031204ac0918135027209e452687630ef21be43b481e70ab61df42588072834f2d340ff418980de084c03081a7036600640e7800f0dfa1e643b087910f0a0f6c4be854703a60a0c36986df0daa1b740e3858d11b619fc4bf8955015206220e7c1cb046506ce0d3806f0286018406f8019039e06cc11941cf8f321d8406ec3db0a8e1b7c36a80dd0db906ce0e0822f0322151c3be87770daa1b742ae895d0cfe0f443bc843311b2274c19f877b146a1db20d3c14300de018406f8019125a15742ad8b9312020f441f381a7090625443f581cb038e073c36f86d50b1a236c4ae87610e3625fc24f84b906ee02a41b48ab0834f068c11781b280df050c03080df003201bc0918135027209e45b587b9052e151c36a88db034e0f44519853510e1069e390880f141a21fc039c483034d01be037814316d603b41098061003201cc119c97d050501ce06f81cb038e073c3cc86fd0f2208cc3c285fd0a8e168436f80a90b1a2762037c14300c2006403985470dbe237c037828280e717bc3df406f82862dac030854100e6151c36f86d50b1a236c06680c7015215741e883eb0ab60dec11581a300220a940e1806e842f152447982f8834f151c36d86430a121b544ae88db0da623b40d38b4f151a27c4156835103fa07a431e41a3901a13143cf406184ca037c60d80608287037c537814281bf003c06f81a3041e011c29888a48413121c2a486d511b6257410b41a3801e037c453827103460824444812b16d61e0a138c00f01be099445240df8a5600d406f424386ba271206fc53701bd01fe03f807b02fd037e06f812b048614d410487c110f202b42db42438256082445142398936271a104c0191829037e06f820f0a562612081c3d91865037e08180df001e00645268c150d561dfa06fc1030412208400c855d0ab60fac11c80df0906152c36f88df04fa09fc0e581390f31037e5c9855b0032037c11ecae3098a220a11cc3eb045621fc09c8bf50f3508ae40284c51119082629b8103104209942ad84b10aba0f4400c82b5110a207c39887c1113a04e43d0888f04fe072c30186090c1623b432986430cfe10bc29a853310f2225c45d84030411040e4108b6b020609943bf41038a6e20845b586f90ec6040c29a8774842f121c1528b3d131a0dea10ac99108d6129c2cf41a38032037a081c0ad0032151c51386d30dbe1b5447688df11b6080c13f827d0346048c09a81390cc5037e09c8c148033003c3558019001e22940078019114e040c10780de820700640078103042314f443e41b786b610fa0d3c4870a92232459e4103801e00643e282370fc2229c11a8373034e088461a80e71726040c2ad41a7801e00643e282370fc2229c11a855d1726156c1f38103948218c2037c06f11ed006600c80358a6e011a00cc1a70206003c01a86ab0032018406fc5470bda1b5200cc035034e040c1b3838104e608ac06f85470da61b7436d86530cfe190c5e382111516090c2798c310a6e14cc00c8217042a08e411b8a7b11f21ef445b844f036e0b042ce40198a6e00d4081822b0a8e09cc36f858d00322b5c3d340198a6e00d4139822b0206151c36e867f034e08d4108824318622a2c36f85e30b1a037c076827115be1b0411a821f030208f405680cb00321a044e7868484872dac11a82d3046e14dc12142d396d60e0411a82d284232dac11a82110faa08a43cc421196d60842115c00f006a1aac11587dd04521e82115c00f046a1aac1c2420988ee1352081c379006a040c3ba822f0f2d040e29e8379006a040c11582370ec5040e1048035034e08d4081837906e630d21bcc03506f208a411b87970a7a1e121bcc2350a6a1f4c56f869e836f0d3c4e1898d0865040e29a8b6b02061dd411587d2834f00d40a18537046a1f0c11b81a70fbd050e56d8780806b050c0db853700690b0620584fe806b0de41c08235006a14cc1218237015a0b042ae82d31726156c1f584f3144e10042ba84ab09de26fc38b42c186ce0dcc61a87d505821d92169c55d0ab60b4c3ed84c516710b4e2ae83eb0442087c0718421139615d2121c3670f7204e42a38b890daa1b7446d867f12f210bc3b1840105a615d2085c0ad144d00d61bc823516d614cc01a84f30a8e1b4c36f86530b1a042c11b80ad148e25fc20087650aea087c0dcc4af037213ba085c4f30ec622dc0958242806b0de411a8035046e08d408587db043e2e4c2ad84ad0991042e056836703ce15744bf83d1141d00d61c08533058e15041b980c10e061efc12283c707ce10641e785590aea143428584eb088610fc08583b500c600d45bf43c78f7e0f1c2ba8a4b098a15641e8843513ca11d44e343c78f7e13941228a4a86f314dc1bc438595be1a8a1bcc2350a561f0411b87dd043e2e4c2ae855b146e12b42d242d38aba156c2558bae856b15742ad83eb0a562d4a0dbc143056a14dc0db42c18a8e24e44bc41b78f8608dc3ef80ad046a151c36f858d12fe06da15ac8a304cb003c3554143828608dc29a85370f6d09162638678848727dc3c241438286082629a87d2831301442ee85a10cde) (ReplayFast.packedGroup 6 0x1cc2a186d512ba08e6150855a83cf002427786be83c7053c14581dd10b5073e0df84f082430d245a3834708120f7421882d9024228bc0e78506836f0f6c26b411d85160a3c0f1885a816f126c0ef8289051e02dc5cc817e816f043403d82df0b4502ce1ae8057093614645ad824280e713f403987f5016602dc44b86f31132079c44085470dbe237c08e88950aba2e4c2ad879d098a29f41f58a370ef608d45a4411d80e61fd40f388810972219c0078757036e04cc08e41b7816e225c25c886700e61fd40078757036e13f43798bf51275079e03987f50972219c007875701662264168855d1726156c1f38a7d095a024c08941b780e61fd40db84970ef506de03984a70fe9047604c877a816f01cc3fa854108dd02ce03987f508de226447e80730fea13f43de87d91132082c05b888103ce219c0078757111602cc44d811d112a14d4122887506ce08e42ac84c514fa10640db8067106906de1d581b684730f441f38a7d0472152423a8487138e0d6c41a42398daa236c1ba82a5106a0d6c11c411d80e61fd427e87bd0fd61b7c46f811c84af151c473884483cf01cc3fa84fd0f7a22641f7823703ca026c3ab81e70da623b417c8875072211fa0f3c4fd0f7a01cc25287f4816f01cc3fa84fd0f7a1f641058237153601cc3fa84fd0f7a1f6444c820b0ef6151c36f88df016e0fac1fd8a7d0f3a21145748894823b21143ce40ff8aa6247207dc05700ba055a054c0a9023a031a07cc1cd033d01ce44580fb112a01cc44b80f90dd222043ce84b910ce2e1c41a81e70f5903ee44c80f9110209142ae855b07ce03ea07cc073112e135406084fd0f7a226407c88950a5e15742ad8b93098a29f41f583e90ef6219c0de857c81f7131453e40f98f3a12ec039889709aa030427e87bd0972219c561877b01f220d429780fd0af903e63a689d680e71e7403980b78aba2262039c3d109aa01cc44c84fd0f7a08342ad8b93096202dc18484c5112a22c412586d511b6257407c877b07f2219c22b852306ed03e621380ed09720ff205bc3d31132156c05587d917261354039823514fa13241f583e909e61dec11684fd0f7a1dec10688670afa14d444d85470aa602dc36940ab84ae03ec214825480e722641e9888100e6095c2ae855b172603ec1f3842914f901ce44082d10ef6226427e87bd09aa08341e982350e561f64039811b10be0684130855d113608b42a0884d102e1ca41e883f307ce29f42ad84c511622e8436986df0bea17241aa80aa80e72204168877b113213541e9872b051e07040d8807304c625aa039c7d9045a220427e87bd041a150411a88170e5209b407f855d07a20fbc1f983e710ce29f42ad84b1098a22544588ba10dbe01cc2e4803b025203e2168cb6b11310ac61ed820d0a8e1b4c36f86d50dba1b9c2c688db0cfe0334063894f14d22804217850b05a201c40548011061e0ac4308860f0b1615dc20b824f09b50f4e25c886705161cac2578757051225ac16b81450ef60f4c44b852b113614bc27f43d38e560a2c14482d70ef612e4433896b028a2204257875703be070427e87bd041a15f429a83d3113515f6213887505fa297226bc121085d0f4e44a84fd0f7a08342a386d30daa1b6c37388db12ba190c2be834f112a13f43de884d102e1ca444588b30f3a12ec22b85010a3a148c22684d716ca29d453983d3100515f644a888b11661b8c3ce450b87b616fa075c20d0a8d0246075809089fb12e427e872b0a6e226c29e8867158a1a6404689670a1615ae147828b04ba25aa27fc8751102297409684fe8a1721d4395811b10be220452e84ff87b60ebe32583ae85c71f2417144fd8a6e1a643fa84fd001e025c43344fd91361fd43ab809b025d13be00780b289ab12bc3ab44b9812e1a62257c0930d31129e117879c894b082c2a34497813a0264433800f0ead11fe3958b7288df225c21ac0130d550ed6106848105760ed2205c3790ff10c0e2a981870605053e1478289029e216a201c553043626d406b80d90af90f8624b8942879f252404d886903be126455c8a4905120a3c5de81bf11a10a6e185800b05360dfa18cc4bd033e0c6422f433d8ca61b9c19e43c7874a0ea45c143998ece131461d43798fee0de43f38497073215321d7c67b12050e661bc87e707321fbc1d787430a621ea41d287ed07521fc41e386470ca6291c2048b84878f28cc5c487fa876b02b4329819b0d2e2ec41c6437986f20e1629787ee86f307fc3f687f30a620b043a187a913aa191c3298b290a5a1fd217ec8fb12a90b4e047822085830b0404d87ec85830dcc61487f30fce14bc29687ef15aa1fd2126c24d043604042b742b587d22efa14bc133045e0a1213cc01312fa2d22138c01310de003c3af424b890615120d4c24b043206a42b6426785fa0c24264426585fa08ce18484ca83ff025c35041e78d1a27520e9c389070e02c42d741cf8ad615c40d28b0c838f1a640d9c4790d0906465cb85468313064446c4143866a2cb4270406183ca08dc17c4035812e1a0200cc537003200d403087a10efe050c1178189110a265430385b90f8214d44aa88788313003c572886a8287003c435889d026b2ba453841238d56228a06fc00f10d901be007826a80c3003c01a855d07f22b0201ac8a30033158c355400f8032037c0078a11001e1b4400cc03501be))))) (q (q (q (ReplayFast.packedGroup 6 0x1322183c2df01d2221429783b0860b046414542df86fa096e2ae8886847b096c0a0c14100c103ee36a88db0dbe237c1418a8504f903a64cf80e90fe21d4c00782fb10c503a644382fb10c62adc076899f0ea60b7c44181df051e0a2407d810d00a601ec040887f0d4e03a429b81db016620c429e868310e103a6029888303be0a243dc820d060a11bc28d8921098e08f41f480e904d90c160b98bf7143e20c216fc87f05be12ec3cc42df85be1ee43a9820d0906152436a895d11b60bec4318ab7169e0ab41558721101e211c35384b308ae0214291844d14c6235217dc0970d4d0b7e3cc887f0976108c50c88c917010b5e23781df098a124428942d186aa009a159c0590441096e087828904b6079a14dc0ad135d0a1615d8a23171e1b32122c4b1119d0026004856a83c700240f1411d8012047205bc009016d089e0048b72829f00240a7407f801201fa0f3c0091779076e004849680bf002402f41d9801225aa0e3c00905ad06e60048960834b00240ec410f801225a207bc009060903d6004896c81c3002418340b580120bea043c00912bd01de00488f480c7002431440618012076a02dc009021d0166004885a80a7002403140438372123a013c22d0805009629b86c08047002413780190e8e158c05a82fb060a0c1c012812e8033002417d8305060e1a9401380190046169200cc0270a820062013c20f048a1a8a00cc013003227f2011c547001219c4183800f0d7e1b7c2c680270aba11f409c83d10dba19fc21788df13fa014c13f81070c020a140d2843300ee16742e0884f0b9203d406380870786008c0704027804e003c46280430df5014e004800f0d7e0c1c4278043845e1a02013c6df0012003c2c688df05f60c1418388c50df604ac532827f018e1c5c11a82410142010c3604025884e0e8c23e829a8047083c29b85350d821a7c03080ad0bd1008624d835d120d005e20085728013005c00482270012005c010849d122e016416f80230d4e204460c40218012008c35382df03ce27f4010801700b20b44029802506ca009c297869f1022245c17482e5074a0ada02cc473002d008e00b800900460eb43a3805300b601641d0892b07520e540e3869e8047005c00482b30d3e008c07b86a4802f005c39941cf88c2073a05bc461016d02ce23080b2837311840dc410988c2293a039c10900e512be23087b2894f11845f54497976601ca0b7c16f00e511c6238807285870b0c039449589d201ca249c4ed00e51246271807282e305c4039448f8a6601ca23fc53900e511ce296807288df12440394429892a01ca211c53b00e5106e247807282e711840b9441988e601ca1fdc46111610fe623088b287d3139c03942c788c20b1a1e9c46109e10b1623082c4871f230c039430b88c214fa16fc0250e5d0b465c987368567005c2978732838f071c38980170e6614b416f402380121afc00b8733038e008401182d10e1225bc5c3854d05661c4c24982df80e62eac39342d18012005c39982458026089e29589fc804b005c0f387390026009438441e7802e14ac3994025802e1ccc24c80250042248a00bc05300b601640f3892b002e2b9439b41e7802e009c0118373044e1c7c122800f0dee0e5c1c7841b03ce1ce2122c70905a2005c004824485a3005c113871f05a20dcc00489fa85a300840118397124d089e1b98009044e1a842778737038e07bc2a082271152151c36a895d0012005c4fe855b0aba2e4c25883e7061614cc262872700e62d8c39742458df62dac39b4227844e1bdc1228726844f0d9c0e3820d0a8e1b5446d822706ed091600b8021004624a45f88712831b24e460f401780121a9c0c6801705a21afc1e983db05be0fa412285430daa236c1fc8a330e3d0fe600486bf07361c4c152872687d3002416886bf0d4e0f4c1ed8017038e15040f788a9016a151c36a88db06ee0d9c1f442df80120b4435f86a707a60f6c00b81c70a8207bc16f88a9016a28541f4c5350e3d0b7e00482d10d7e1a9c1e983db048a150c36a88db12ba0dd429182de848b0094010847502fe077c12243d380121bec04c801685a3026c00bc7371712002435382b305a21afc2a0818d076e071c10685470daa236c401800f0e121b6c321895d002d0b461e982b305a21c7c0e3820d0a7201cc39388cf0962157c39b43d386fa063200bc0250042002400b817f092a126c393840f00e5005e37f8a690e2a005c0e081df0e5e0f4c39384bb1296115c284830f055a0a621e9c4830e4d0b460e382b3041a151c36f858d031a0024353854107020ecc1b9895505a10f3615f861b02d50b7e22d8726854304dc61c418d844e071c15082b3041a151c36e867f0daa236c36f858d0da61b9c00486a700b2009c01182df0e3e0e3c200842f025a1bec29a88c50e720f3421183770792063216fc1c70012255451982d0844f0f442ae8736831b0164029805b038e03fc3828309154a08d40c6822685a3231437d42a18012026c35f86a7004e009401080230542034c08d81470df60f6c168854308ea05fc0ef82e717210b4601380230daa1b7446d867f1466173421742a18012026c35f86a7038e15040f7802700461a8445485470daa1b7446d867f01321bec48683db080228cc1c7871e848b1c9c241872e838f1cdc38185310e6614ec0048727038e1c0c29887330a76) (q (ReplayFast.packedGroup 6 0x4562cc8288808721a4241859d052e1fb44ad825900860a2408a81d8852f21a43da879503962c6410586df11be0a5c2d087730086088458481150a6a10822cec8690f6a16743f6820b0b3d16863da820b046a09f411788c50ee5167e3ca84bb119e123a2cec259026d164e07f87d10b26094e129827b0b330a2c19181d88b2721a43f6837d10ca120c3ca84bb0a6e21bc097820f0a8a1b6c32184978a02134c21142299486049625d8bac81df04bc10780ee81ff219407f8125026e08a41e1c26300ee07640aa828e845321a409b83350f6a079411a84830f2a21bc2a988090e9e2b043b9822d041a151436988ed0bea1b9c17c8247035222d4114856e866b021c0aa8008845307942a984970436175c1e18669082506e606c80db0a7104de144828b028a0762092c0ff10d21fb409288090e9e15dc06f412590ca1e540788213090628f207fc80910d2219424187950e9e164c3b982290fda150c36e867f10da049407f886f0aba156c5c983d1099210bc25584010aea01dc0a5859681ff1e5424182290fda1c6440381b90906150c36986e714f2299c2a986db0c8623b436a84bb03ca092407f8b5f041a26bc2d681fd080a029427881cd066a01442d485d7157e05aa092c79510d2219424185930ee61d3c11487ed0a861b5443686d30dce23b438c8125026e16642a98a7900a20bcc2eb81b903ca092407f8b5f041a26bc2d681fd080a02940b58371157d06e60dc87b48b33046c437859700b6123a2cbc26303b20a3a114c2290b9d164e076886d0b1715742ad8b930b0f132418483fc8087087c02185748b0705140aa80528b031574436457f898e2d0a2bec8690a7f156c2ae8b93098a14fa21ec67b08550ba61ad82e8879f20543b9435f893214bc29884f3079e0d7c2a6847303be146458f80b7076210f21afc0b9099a14bc43085310f6a1534295886f08e613cc11a81cf079e12ac3a780ad03be06f428d857d105a0ec415d886506be112423d805908d21f4434e85f1135d15f627983cf037a077c3a7852f10c214c43da852b10de00ac26ac49b09a915de213855c8ad70f9c1f982708a7f0f9c367421582aa051410a42d18c3219ba024c04905a1048602481208563012415840278092009a29dc04914a9001602480048a73012446a415180920542299c049164114b60248b0c8533012414c433980920ce209ec0490279141e024861c83a301240e844ff80922d9227ec049161d0106024804089e3012440e44ed8092295a274c049153d139e024891a89c7012453944db809215da25cc0490afd11f6024866088c3012431944038092160a19ac0490b410cce024859c80a3012402843318092162a197c0490c590bce024858085e308344f242ed82aa021a138c7e50016008a11ec23d021d03ee1b380fb0a8d042639e800f0f1102e60ef828880b7156c144828b03be075c02d81090ae9013e1c9803702a6034c14680b903b1012642c804910a209c429788550972138a026c3f30ac101260248ae908f9012613880490a5e2152024c3310e960bcc17882ed009e0134024832f0ce2025c04a883f0ede142c5ef84e28663024c338427188c2215429887b11086100c138884908920cd434d864509b620fc1998331071a02b404d874a89b70ccc1988b1284e3118442a840309b6139c4288531109211ec41489490a5622ac13880b70fd1139e20182f305e20bb4027804d009211dc55744db88c22154201884908f624d441444619086100c26d84610da6138e2a184db88060bcc17882ed009e01340248479155d0c162ae83e7086e0c14212446186660cc423044d586b6146a25cc8fd09a9100e25c87e909b6123c211885d0f62082c5e88402897312e426dc47310a912e617982f105da013c02680490972136c55744b989721574199832f07a22fbc21544db866612e4197855d07a210ac33b86e70906214424781df10ba0a2411a8c16897312e423ec55d17260f9c23e44b98ab612c42628851109212e45598bcd0d79135e1f7855c89730bcc17882ed009e013402484b889ab0bcc17882ed009e013402486db0c862acc25cc483155d08560298061092a1462002c00504290b4611682d0856304b4158449784921f3a0d4c553035109362a9824c889b00745f0444589361132213c3ef14490ede21383b68767109c1d94157884e055a1fec42707f90ec621383b086c3109c1b04421884e1082074c44501d1110e22180e888831104074443f887e03a2223c44701d105560aa80e8828b051407443e787ce03a21f2c3e501d110ee21d80e882a7054c0744391872203a21cbc39701d10e4e1c980e887570eac074443d887a03a21afc35f01d110e621c80e886b70d6c0744437886e03a220ec41d01d1107e20f80e886b30d6407443ed87da03a21f9c3f301d10d5e1ab80e887e30fc407443f587ea03a21d1c3a301d10fbe1f780e8875b0eb40744395872a03a21d0c3a101d105360a680e8873f0e7c074447d801619c21d4c3a901d1017e02f87dc88c3194c34983870a460cd2226c1df142d100e1208c16866b0cc419a846886fb2dec43443078ad210ba17dc51d11950b7e0ef814e84b706bc27040e981d2221412d84350fe1096e4cf825b0f1a03a4442888705be156c5c988ab05f62da216fc25b0f1a03a4442888705be2e0c183836588e614c405b855b1726) (ReplayFast.packedGroup 6 0x1bc433b86d30c8a150c5e4816b1722077c147811b086210bc16783db0e922cec3b642b78002083405782c906e610241c084290632194c3738b61052a2f242b885510a9e0ae415f84cd0c2a1064153847d07b60c340bb8a33056e0b94325833f08790c663238001041a02bc16dc36712f20a9e61289a282d725143a140f189122fbc1a340af815e0004106809701e102be000820d00d303c4022c09b0e8d00be3248754800325dc0158409070223b432986e700360a5445c89a50ae226cc058851f0aa2153c26681fd0a8e0e1c0b181ad0dba0ae423386270cfe1064189847508560114198805103a614b42c785d7062e0b6c017800102d5011620486e7134a151c36e867f0aa223b400d83810ca60a542b8854f117202c44d981fd035a147c1c38467062610ac2188163099a0ae420c84750db6190c31386df0bc602bc5af8045058a01b4098813b00d20b6c18b84610c5612e426d832f0bfe142433386a907c60a9415384c30af60564118819480d701a4035843085db01d42154045808a10241c0854b0da61b7436d86530dce19fc3218295134a15c4162851f0aa2153c1c38313057e10ac30a861708fa1ac418d850909bd0b162048be68567154c2a186d30dce26943ba85ad08fd09e629b87830a861b6c32182890382077c3be87610976125a122c36705761882108c211104e1d7c007827884231b4445387830ffa09145c5886f1126108c13d821106ce25e432688e10ab61aac25888d9114909ee19a8136844f0e441134245848a09e65c5886e848b224c45388270ebe003c3fe82450aba0f4446d8a3310fa14bc452895d0ab612c446c847e81c707640ee80e30565091636a82450d562292122cb930aba156c36887c5104e1d7c1068549090611e445082d703be18c4147828907ce043405586b302ad076e5c4837a834b05bc4c9417d8c9a2384180415191b60dea087c8db12ba128a077c47d17c5032e1f785588123043c13d832300c1010e06580ef10d6010c436809102a21fb429f880902f9054610584230f690246078886d008614fc060817d0fda04e4077886b0f2a010c43681510196123c43785470dbe237c13f8235047609043e880910f6905f602180cb08de077c0be828f0512015c02a807b010210840ed851907d209b20cbc30f0a7503fe0a2841d01d1032e404874f01de21ac07f81a50fda032c10687b504be016c43640cb832e010c065882d093603bc4358865048a06943f681971012032c416804306ba05f41ad41a581fe20243a780ef10d6219423c80430f2a083c06f8151034a152409c86df0dba237c33f827f046a09e419f843308620f4420085590a1a15d213cc0ef10d620243a7820f008621940cb80cb105a126c122c2450a350696404874f01be14fc021419781fe20243a780cb105a03bc435886508f2010c3ca81c1034a077c3f6820f01be0544306811b027204ac1ad841f084e110a0a8c22f079d03fe404874f019620b4077886b0086219443780b302a21ed410681970382077c3f6824101fe24cc09c864e832f20243a780ef10d6010c065882d016605443da820d10de1e5407f81970fda09044368279079d065e40480ff0086032c41680b302fb0a3c5608289021a055a059c1e1016505460a880ff808613cc07f415190de20243a780ef10d6219423c85430dba19fc0a887ed027216041e8890302f9054602181df010e0a22065c809008613cc06580ff8afa21b2065c1970f6a03bc435874f041a219451f86d311da032c3f6804303be11e42248795100e0a3c56082890ee608d4210810d002a1f440ab81e500ca0542065c1970f6a03fc43082c9058a03bc435886508f2112402184f30416152436f86d50dba16344ae867f10121d3c436858107a2032c2be855b027212c4598843281971d3c279855b0afa15fc1db813907922c2c065419781fe05f629e886081ff03fc0be853710dd05f607f82bb01de21ac432847908921e540cb82ed0fda307c36986df0d26237c234886d0b02083c510817d084e15a4117868885db03bc43580ff1442010c11ec10f05da04da0cbc0430e9e04bc11e87ec81ff03bc43588650f6a03fc43780f105760b2423c820d015a28fc369865303361a5c2b48bec81ff03bc43587b501fe18bc36983b501e103fe3da80ef10d6083407840ef808615041af837d0fd9010e07787ed008616643e8404381fe03bc3f68809008621ac434819710c903fe02180ff10d5065e1098ac10ac6065c0e08289051e043418c81570a621aca18cc19703820a2411a8795039a2b043b9847308ee12ec38c88070a5e0cd443087b503ca0c64343845f086a20b4154892f009217e434e43198e9e23b434989f9125e03f441643159356243c45a41978aa611cc269879515821dcc116847709761c6440383150a061ae436286bb0dce178c4ae8197033e0c640c38183007615da18ac47309a611dc3ca84bb062a1b142804435893a0ea42a643158aa611cc269879515821dcc11684bb0e32201c2f18197033e061c0c1831500d610d437385778aee114453645778e32201c297813710c208d44fa8572886b134c23b84bb0d7214021bec01301ff14ac43740ef808610d4435404390ca1e5443480ff0fa2164c3da804310de16643f6837d0482082c09780ef12a221b411781390aed166608a842190da0a5e2ad80ab0ab9))) (q (ReplayFast.packedGroup 6 0x2761b9809d0f2900f60eb803d03a614f43cb836703f214dc3d289111599065e1458197051107e613d81d6832f0514030417182e210a40cb41f587220dfa0f8c46908da06b40b441d78332074e01a8794833324ec08441798f4606643d081790f362b2c3b08473006a1e540db878f093a15341b283c70ab906de4eb864d11c22e920bcc1b70f4205e429887850a5e1e5c05681d309621e6c0eb8795050a10d43c741d789ae1e8a0e9c55b0f4506660cc878883a30cb42c341798e7a1e840bc81b70f4207443cd849d0f1e12643cf80130f12074c0a9809b0f2a00243c2844903c614bc3c3879703ca154c1b3852883ab0fbc42b41d38a5e2fa20e8c1b70f42074429587a5002625242a68bbb14c21e243c783a70f2e2fa416f82bb0f2a0d9c3c38bc90f3607942a98645089218e20e8c7a1075a15320ccc1990f4106de23987a08333004c0bcc52b0f4900f6004873c804f00f401d81e5004d05de26c81870ba217e44da4111833209ec0888565133214f4163887902c6223c0bb8179066e21ac1d982e7173e20e20dac583051906ce0598086820b0aec26985730de21bbc3228641070e148c082419d8a32146c25581ce822309ac0cc86a30a6e22944cc875b012a1dfc046808f040e273411a87dd0aa609ec088812d16b906663fc899900df01bc3ad419784ba021c0ec8a1c82f7126c0bd4181950e29fc23e841482f700dc1d582e882db036c06b84e682bf149428e821a827b290c36b870c8263025c48b4009812600240858bd5084606cc4c08685081e0c042228916801305b40f380088243224c408888c821714c44cc402786aa009a069c0370756034a078c543148a24c2073c3f307ce212a057c39f06b6111a03ac78113361cec10685470daa236c017855d07a228cc213406d86b61442035c20d021501a63a7809d0e7500be01780010492090411a87fb022a1f7a028c1d703cd00be000823504820924028806b128a000411a82410492065c028802f0a861b7433f86d30ca601a403586d511b6093c036840905be02bc071807506ce0dd451d81d2815f0b7c057877d07b6038e05e8868815f051c071828680d71d0c08a874080d300bc2a186db0c861b7433f8051032e000412782510482102409082c500ea0d3c1e88a0d0a1100be02881970002092411a802f03ea01ac32382db015e0884047806880db1f1c05c87da80d711d420486530dce26ec1c4838d015e147c15c8acf099a1064110821f011e03840da402f80a2065c000824f04a20924120823508120e042a386d30dbe1b5436e86db0ca61b9c2f1895d0cfe190c14a8bd3005e2b3c28e851f0aa2153c1c3806d058a01ac03a80e7057e185423e8311062e0c6c1ee850508ba03c40bd40e780ea0f4403582d9090e12240bd80f109b61aa425f80e681e30f4418d80e78f3606640c0855f04461de4073822a80db16bc29682cf026100be20480010a8e1b4c32981b717a60e0414a86dd0cfe23b423a8051032e093c1288241099a159c0ce8201005e01b424480f10b5e286c09e40f18812065c23a85470da600042b38241049209441278653036e23b4266819d040200bc03684f509f21b7433f86df0bc601ac07889eb033e1e1a078c5470dba19fc20480010482094412781970da6194c0db856711da11d4266819d040200bc036806b09ea13e4241823501e2060410f40f18dbe178c0cc879a80db1024369865317a60e0414a86dd0cfe1b7c2f181d109be1ac435786b70c2e199432f865b080601ac03a81d503e2121c036838311f2114c0af879b03320c6c25f406d8dba19fc03a806d0c4e1b4c3298b1314360b5418b80f083e31b7433f80750daa2574369865309160afc5898387143603c4291831b062e11720eac6b708061ac430b831306962c6a03ac2ed085d00be00084090a8e1b4c3298bd30dba19fc028824f04a20bbc2688b89085e10ac03a83310c760d4c243802e83a30b1419885e503a906760b181fb16021062090c4090da6194c5e98381052a1b7433f86e7024216bc0e98a1b159204f62688a2f0e4604c6188842b07ba04f2090c4090da6194c5e98381052a1b6c32186dd0cfe1b9c090813d162d03c6215843102620f8a028c409015a03ac3698653071a0ae4476820d000206dc1008163032e1b9c1c4851f159e133420c8475049e09445e986dd0cfe1b7c2c682a100a21ad42eb84e90bf616bc1b6852307020a5436d86430daa25742f1824904821e4c0f880f1024228bc18d831d09e208c40ce81d083e311d426f84a108ae11bc44641b78a4e07e41c441978ac615040f78381061505ee3a087c70fb61d940ef8b3a82d7131415a40af8fa2026c3a04001800202ba05dc8650163025c3424001800208341b380bb08120e0405886470cee1b4c2a18a43090211e40b586eb0de2191414a89bb179207c4231817b0c6a154415383db06ea10ac2178075032d05ae1b38409134a15c415385510a9e137423283db036e195c1ba842f00ea0c3c55740b1800208341b380bb08120e0432986e716c20a545e989bb179215c405882a709ba11941ed85430daa1b7446d867f06ea10ac2178075061e14b205dc001041a02ec1868553056e02bc1b3800104160834204816b054e0f6c18c8b9113c6150a18cc1df051e0a242ae855b023610bc05588c0861b0adc05780010416083420489a516c2) (q (ReplayFast.packedGroup 6 0xa2403b858702a904ee0ec826707fa051209cc597051504061068100824f03bc3b180750eea092445a847e824b25744ed410193361cea077c4830a6e09ec3c18279090608d415940898a6e0842034c125183d010625b84bd08f900ee243813d0a861b4c36a86dd0d26257433f81d705260a8c02081330076070c0e4806901de022417a815b059605f2044c449090e007c04440ef8892121c2a186d30d26007c15182930dba19fc36a895d085e0f540444069808204cc24385430dba19fc03483d5152101a624385430dbe010401d822f0266075c36e867f0daa25742e486d30d2611240348469059610c4080819311b101a62438543008200ec0e1813303ae0a8c14986dd0cfe1b544ae813d00d20b2c218840d042603ba034c13d090e150c36a81d705260a8c01d81c30dbe237c02080691692083c105895d0da61b9c329821308fa1abc2708ba3025e13045f9890a80d300ec0e18041045e04cc24385430dbe237c0eb82a305261b7433f86d512ba1b4c349813d089209d4034812715c2041c21882cb08d2236425b847d0d5e096a034c4870a861b7433f86d30d2611240ad81f100d1049e22484870a861b4c349801f03ae0a4c01d81c303920a8c36a895d0113084c273403b808208bc09984870a861b7c46f81d708921b4c349801f0dba19fc09e8281035e00ec2f081f708d60b2c16681f10862166c0838569043d00ee24384490a861b4c3498041045e04cc36f88df050206bc4d381d705460a4c00f86dd0cfe1b544ae85e3027a236425b81a708fa174c35781ab02b2065401d84e70a66041c12d843100d30b2c2344041890e150c36f88df03ae0a940d68041038611243698693035e049c09c804b05520a4c00f88ed038e01a45f9898f02ce080c0fe808903d23012093c1c7050501060eb82a3054a0a4c22484870a861b4c349801f0dba19fc36a895d008211a41658127044210cc0ad83e30cce084c25c4127890e150c0eb86d30d261124020846905960a8c149801f0dba19fc0a185d50bb208c4230815b024e04ec179415b83f610ca0a1c4870a861b7433f84490da61a4c00f81d705260a9415181ad008211a4165814308d60aa436a895d02b623e40ae821308f9050e32d814308fa153c1f184330856049c19c867482bb0efc1dd842a82b7056c0f4816882870f041de842a808304f4243854303ae0a8c0d682a9054a11243698693003e1b7433f86df0bc61b9c0f182f5038e0624093813b0442050c02085db080a15442b7827304ee08ec3498449031606540ae815911f217841dd82cb085506260eb84870a861b544ae86df11be04f40f88283031209fa0f8c4870a861b7433f820105ea11243698693003e08dc2ea8223028615a42b38241085e10c41dd82cb11f217840ad81f08447121c2a186dd0cfe1b4c3498449080e088c2178431077a0eec16588f902b6178211bc6b109da1382100c459069607ee1dc843083c704f424385430daa075c14982a3035a0a9422486d30d26007c36e867f12ba1b7c46f81fb0312071c100847d09721abc110866709c20a0c1f181e28463150c36a895d0425088e083823f08620b2c0f84221824e04ec199421f880619d20e3c20b038d07ee09e84870a86075c14982a3054a11243698693003e1b7433f86df11be07ec100c4b7090e27a20e3c20f038e263a0fdc47d097207ec3578667039213841f18bc509cd06b624385430daa257409e86d30ca61b9c36e867f08921a4c00f81d705260a9415182bb08d2286c0fb81ad0402084e25b88d8840311f425c84610d5e199c19c84e107c60c1c5d141fb88fa12e423086af0cce0ce427083e30502078e22c853283af11242438982838f2fcc03441af835e30f20d5c1ab02d1069e1ea84870a861b7433f845908921b4c34986d512ba04f40998433085e069c149845a834f12f425b8449090e1dc40bec449003e178423481ad08a213840a186af080e11f20bcc22d0aa62d441aa81b882430da41eb837482270a940be837a813b07344e04067824221ca01ec1110f8100d63d181130f2e00f43c28179127600d439e879500ce08342ae809d07a21d8417e8a3282271e8c2ad84b102f224ec39e879b08fe112423c803d0f0a0834466405180a2078a084c6d511b625744f38978813b15741f5855b034605e401e8785041a02743c4879b04961b544ae84830ab612c40848113038e08d40cc41098f3623640bc406782f21e5401e8785041a1e6c2ad84b10212019c3c74109813a1e243cd855b0962042401e878502f210a409b823502260664241879f127a0d6c10a828e833308342a486d311da069a089c03d0f0a02b423f8796821300f43c28179041a233a04ec7a3013a09bc0cc409d813a1e52008c2af0022033204ec55b013a1e1c48a810917261c6c25680970225042608484f304cd04262ad8af7034502760bc803d0f0a02743038909094902763d1803d0f0a05e4105809d06761d8448a8179007a1e14105809d0676075c3b0409d813a0704109826f0aba0f441f383f307de0fd438d87950e16042427787a503f61e6c100879f034613941ad8516840300f43c2823703ca05e410587eb04fe1b4c08d88ed11ba034a0fdc795007a1e140bc820b02f21e3c3cd8bfb090e07e62a481510da902760bc803d0f0a084c420870b013a075e1378795013204220e9c3f50ab9) (ReplayFast.packedGroup 6 0x3bc3b2805104a61cec3b1820d0a8e1b544ae805d02761dfa02ec05d01a21d9a02ec4730ef200343be805d006a12ec35584350eda14bc3ba892f0d2a2574366805e80bb017423986ab001a14bc253405f831e1dca02ec49d001a1df407787650ed21be42a6805104a62f6435583a508e61cec07e876300561dca019c05902aa0472006c8ab00660174006883b09e603441bc81df051e10ec2ae40339156017c02e84f301a20de401983a1072a062c298807f08e60a945d2868f0b12076a03fc75d10f61f0c4ea86470ca62ca4239405f80ba13cc068837908e600cc3aa8499037a22ac0ef8531086a14bc1d087bb106621cc0c580ad16520aec32e80c90b1a00a4063817f02fa046c0dd828c80bb13cc068837900661aac02f805d031601fc3aa80830ef204b40de85310a5e1eec43980ad08120352041cb2f0456156a03fc05f1121017602f805d1121017e05b805f09e603441bc835f00bb13cc068837908e600cc29584991156077c29883a5122a01fc041812700ba12ba02fc4f301a20de423984490a5e042c355887b0932077c298805f08121f0c41d847b02ba282205bc37309e603441bc803308e622ac29880b70a5e0ec2085c4f301a20de4019875d08e622ac298852f02160dcc05b83b0821700cc0b5874e81a314ac0ce40338a561504279810b03de1264108801306f20f8445581df01a211cc1d681af03ce077c0be812700660d8417f81cf064d034645583ad03be0f8424c810b03de068c14680d1034a26c40ad41a391560eb40ef83e10932042c0f781bf02b611ca0cec5410339042e23984f303460f8408587bb0f5e22ac1d3839d03162b543db410b8a82042a0d1c5410a5613cc1bc819d802608420cccbf30f6d037e06f875c83131d24007882c82fb05cc0bf402184860cac0104127833a0a32073c20d042d038e1d78a32817b1ea43da800f0e7d016e02d8864813f0ab4093408f855a252a046c097003101de005801980321d1a02dc17d0fe500361d48852800307a444f800101c61fdc006808f044a0954256855a800302f444f80010312227402d89470eb221a43ed81e503c601dc124855d07a211fc43b8a3315de0be203bc8a1031222744a380770eb210a4106888d041220da000c7db00b6062444e8869011a2284124809f000207a40c4889d091a1df41ed881b0e5a083409680eb05621b7c36a86dd07f6163446d867f127e0ab42ca409f8fb6016c04688a10492154c0f28189113a21a4246877d10361cb44a38759041a227c2ae83d107ce039c2ad849f096208ac0d183f9033211241168549014a1b4c36a85f511f2236c1aa836906f60aac1568538811b1234046858b113d023607c81e280b707dc0c4889d10d2078c3df81f1111a02340b1809f04be016c44f409f8892062444e848d0efa078c0048759114209ec1ed812d0a86308436986d50dba1a4c46d867f08d611b4081842f09b217ca046c48d10d2078c3df8009013e1f6c0f185371142154c0048759091a1df429e8877011a09ec10383db025a10244f741f788461efa0f8c3f90845078e3fb89470eb2038e00780e28313078c2a0852b0311078e0f181e9928e1d620f1c88d03c60304246877d08e607a432386510ca616340f881b7106e14bc07e853110ee25543df41f183c611cc297843504f621dc41b8b290f7d07a60f1848d0efa07a4297843510ee275441b41e987b628cc2978876811707b406c836f011619741c541e3817a062a0e9c3ad03a303a40e3c441064a0d8a0a7c4cf136d0146028814e8367150c36a88db14d106be0f3828c83570d440d3c4030c7d05ae2ae816b0ab5067e0c9874280bb015c02e8156827704ec46c40b38166108a097c1cb0906183207dc03501b61d7c0d781ab0eb2135c0e9874f0e7603e43a181cb025e08d407d412f83561d640d7875b01b61d7c01a855b0aba069c07c8743148214dc364874104ae1cfa07dc75b0a6a14dc36480fb0ea103e61e1813681b704bc3a1827b035e1d6c09787430eaa06ac3ac873f026e08d42ae83d107ea0fbc0d3873b0e9e127c2ad813b006a02ac3a0822d03ca154c37a874501f21a1c348868b01b61b9c2f182ab007e15b40cf84fb064103e624186f50e8a117c15682ab02f22f342fb40db845a079434386910bea1b9c2f18b51049a06a401380db01f22532022c097008906c60f288f8835f11cc2ae875503561d641f7874f0a5e14ac3a8875f12f610d43a441ad86b6106c10a4171836605c20d5c55d15d2069e1f383f3177106562a38012825f1d7426b812e8327242c097418b86be21a20c4c8a100260de20bec00f0ea905a62a0852f0d56004c3f7405f8a621f0c2a0849d129215343ae80fd074a02b443686ab081226ec32e858d0be225544d7805f0f0100ae015824f04a202b420484d3148e0cf447f85b50cee1bb454482a10a5a2b3a0aec4cd02b71464193808386c2020c02b817282b30b043a14143889e12a209cc1e5049226d203fc3f7142501de24781390a6e016c03b826102e601fa09ec98f02021dfa08bc28b051e1acc08b81b100a503be07787810efe063c021855b13361cec2398779096204f421a852f04f61db43ba8763015a0a1209ec4f30aba063c0e8413b897600d2093c449054a0aac28340ef8f021de407787630202151c36986e709e6049c3c1855d0ab62e4c0c781390276)))) (q (q (ReplayFast.packedGroup 6 0x1eea05dc3db0175062e0a3828b051e0574030415582aa2be20bdc1dd00a504ae44880b116aa04ac0bac00d027715742ad8b9304ce05ea09ac05d0ab904ae02d87f30a5e21cc26b804300a21d5409b823508e610d413d88330f762ca432a88ff11b61bb42ae800d111a0f4450088190d55016e13780b10c92016a06fcae701bd00fe1a0803e823b2e44000888f090a20e203bc13b00ed02e61178b4904fa002c0e58000804702e40858097004500460c888cf097a004205ccae7021501ee1b9835b00da002c00688a308f20f442a486d30daa1a4c46d807b099a27cc15c811d093602e208ec393146621ea05cc32916b101ee05c835b02e901b6005800d114602e41e8807b10da01b409a810b0ff6047405f883a80db002c03d886d001a228c05c83d100da20ec08ec487054a07e203dc067001601ec08e8959045e00cc3fd411d80160fb41f28aa7092202e408e87fb08de249208ec00b001a228c1f683e5154e124423784230f86090408e81c10ce5047628980b9801612c405c819d034600d4448818b0ff6042c03d822f023a067c09588cf08461f0c12088e90329032e12480ca8347002c448819d017212c44678066833b002c0cbc00d1145064e0c2818e8317062c196800b03be01d411983fe8317025c070818a830b12ac0c540b983160614196800b001a0c2405c804703be01d40c983fe80eb01d41474193812e0382029c15d02b6014a0c7c49b06b62482023c0470e861cfc105875a8317002c19684ca830b08f408e800d0222002c04487fb041e064a03bc0770fc905be4788422823b0cb400584cb0173024c07040ab80ce00862ad80210156077c1478289021a106c0b7851905ba047405c416f892a11c450f805281730d74287897500a500860c58185015605bc05c802100a502e60ef80b9021a0a3a0c6c9570a8d062e2ad81850156106c005800d08321434170844508fe0eca0c2c00b022e2bdc2ae83f70ab6131423f8afb005e108c5b7403f897a0f7401f82a30b4d033e0c689d68157077c2ae855b051e0a24067810d01560e3c08e81768303051c147416987360b1a036c41b00d900ae015815983fe010a015c4730d5614c40b4837902b21f8c38387a9008e00ac1c24169886a05a20bfc0950d4105a63f38159006a0de429887a90fe612ec36686870ca62ca40b4415785720b0c45e87ee81db03b40ab417b81da0ff202ec3f500b904fe09f805c8297052c02e4147828e017204ac09500b905de2b1826c82e3158c1e9416d8ac610920b5c5750421058e20f821082bb098c108415b84c208420a6c4930421052612c8210827b13ac108413b89ca084209ac3e90421001629a82108007000c00240cb845a032a097ca81030100860f08020804f08b401340a78aaa05da045c0a70115049e12f8170823f12d4181411d88de069208bc00d026901462958050818700345a94047808e030a085c4ef0085041608087fa81871ea4061820d0ff10406005800081fb112425d81cb025e1b3422a8509023e0aac0d54073841a03ac03986d281f30a9436340f383ca18da077c1a706a5036e1f5805c81ab1f5c439829b0f75032629281ed03d600542bd400b8192002a026c185030e14e201cc1e501cd009610685848017002c012821115d209c4263856b0ac1002e006804d08ea002c5a981df017e146c41c83590b4a16c416b400b809a13cc06a82d701b6131c402800b053a121c48b817b0071036e06a82d703be013423a80bf0a360d645da848717fd035602684f3090211e411580bf10650136574804c817f077c26a404d801a02fc5a9804d0b49034622584b708ad032e10c8b51030605b205fc55b004a084404680db019602fc01cc46f03be0a3c0d6858302aa00e40d240cb841a08f407940bf89e6201425888d6811b054c58f402581f200940268ae9011a009406587e5091e02fc06a8bfe817f1b3c00680be811b00941f38558804b2ba40688025011a1572068c00d01922d4a012c4c715d2034410580c90016009206ac00b00ee0a740bd40d1891e12c446784c715d22ed4064c3e70ab902fe2d285151769026626b8042811b0f9c1f987e480cf123c108405585560a62028c00d0002019c10885410026030404683ad00a20564297853102a60c1408b80d300a901461088541002603040288158811b019c5ea8373001a02642c5406780ce2f540468210816f052402e408d806a12ec297847310f62524415883a80fb134c10e406797aa019c1b98c2880ab054c2978531001a074c074805500fa02fa033c00d011a14bc0338472811b1504108801305821504006821102a614c42978473128e01443ee88330f7621cc2a98249020a10040e986b31391019e033883280ff0034000407b87e2017203ac14d00b900ce019819680bf026c046405d80be01fc02e84230ec50176041807b00fe1d9c02e877f0df60b4c12c878300ea11fc3ba40b38aaa1b6203dc05d01a204f403f80b70ece03243be876501661e0c068876300ba1dfc2a386d311da09a40b1899b08de077c0bf828f051201ec01c810d02ae06b2068c07f084503263b280b701de1d9a05bc37309de1e0c059c48f00ff01fc3b38083801e0a9a03fc781010601fc3be81df0ef201743bf855d0a6e0a241e88087184202cc3b6408380ba1dfc3b181010a8e1b544ae82390ef101fe3bc805d0efe) (q (ReplayFast.packedGroup 6 0x3e09683db0b2900161ec84bd01d1000e01a8067009e010402d8003001e001404487c3005600443ef402b80561d744118b8d041a11e42a486d311da091c36e867f0daa236c36f858d0062233a020c005024500ae02081dd03b2014c09f828a8023052408a40058006016c027800f005600141148000800b156c262805d000a156c2628089096215740ef828900a6056c0b98a1f119e08345b787af036e010a002c0890aba0f442ad84b117261d1437a873f056a2ee4002804307961d4412a836700221d0202ec1df00830a3c144814b00a500ae5c9855b009e00ec015800300760224027805b001a045c0ef80430512014c0ad8173143e06dc41c403b9726156c00c84c9012a0382018c12d07b6275c4aa894f0b9603341568041006100662ad855d01b6030a007c00f003201dc00040198006016c01d8019009e062c41d806117a9003e02d804f0006006401d8197000220ec00783491146026c297804310f60f6c122403b8006017401d800e80bb01741448141051501861ed811280bb057403080528033016c00c80010452020a01dc04f0ab61574196802b8276025c07084c88033000c01b800903be126c02e8288801f051c145817b0301000e01a800f0006006403387e7016201a402d401980ce003c02d801900061f9c02787fb036e00aa001c00f006a016c0018067045202c2001c067001e1fec00780030057031c0214003801e016c00c82c90076013c044874307b602c423c812d00561f8c38387a9008e0bc42a4893f0da61b7c36a86dd0db60aac15686930b1a236c33f80cd0152200c1bb8a690a4e00c42bc847d02ca000a018c5910cd600c420b8071085900ee00789448023112423c8af5055a0aac0f288d90d0e1a3c05988f90b12155c40180810a71003e007804f00de00d402d8011107600ec033401180c6003c027806f00b6006401a822f026602e4033803b08f224cc467871103121d2430688eb0dbe1b7425883730b1a19fc2ac801107a2184c5544063809e016c01a806f001e019c01d8800801f003c031806e80ef08a402d400f809e01bc02d8019006a003c06f805b009e00640378001093604cc01b809b00fe010a007c001093608bc09980eb001e010c05c806708f2233c30684b103822a642ac851307ee01da05cc5410112011a007c541045e04cc1b9800f07b61bd404480bd008e269c0c681c1067e019c28d8479096202e2075cbd5006e126c03fc06707b611e42a186d50dba19fc2198151067e0a7c03f406f81d61aac03740eb97aa020c01a805f0396016c25d8019009e1aac279811d0d8620e2041cbd506e630a44cc407f85d605a4172405f80fe266202ec9ad02f9006607d805f00ba0064031c03500b608a4033405f80be020c021401981f600d402780b100c60064058805b01362664021893701d503ee3fd8c2701bd03be03f88a281d730a440040e98556043a05cc22f0266152c4f686df0daa1b740e181c911be274c087867f01720aac4868433020e03ba063c55b15ee28b2031c55d0ab6036c06180008033025400c405d8fee15741cc855a809f0174027815500a60a2c031816b086e157205bc05b09060002027c08900b601743e180eb006a013c3ae80b7000a21ea05bc123041a02b405b816b018e160c0a6813d063e0002063c123041a02b405b816b099a0a340e081df0002120c25d85490da61b6c3218503067e03a422183d105e221b41cf80c7107502de091816303b20a3405b811b11c9013e091815313920a340e081df03b200040b1804f090612ec0b5887b099a03ec04d83ab10da110407483d1067e28cc4b1850281f705ac26684bb090620ec0e883a310da0d9c31282a50d76140c19f844307a22bf2075c05d02aa014a06ac86d00b62d1441d40c7915e019a031c28b05120514031404f82a60a340ef89c9072e03fc02781c6816f11e4033405d80ba017c063405d800a0354005800100b604ac2418035018e072c25d8043001e03ec02e819914321b4c36f86d50db6194c46f86430a1216cc19f84cd016e03ac61283ab01d205ac117899c816f022431287ae80bb002c0008483039612ec00780fb0fd61b4c36d86530c86142419f812f07562f1c07e80b700ba111a07ec4830fd61b6c32186d512ba1b7c46f820b045e2edc29080fd00cd04be00780fb10020a940eb8066825703540638043001e03ec028883c81ab031c021800f184e02ea063c0890ff6135c02187fb001600040b0805b128a1d0c05884830056011c3d485490daa236c36f858d01521b4c329800b02561f9c00287ef015a0d9c52389e5018e100409783d10236127c2ac80d50885058609a87fa825702c410487fa81d70d9c01b83ab08022c4c1c482b90142034c21c82e281ab0d5c26440bb81f61d72058c02b0ff102060b2816080b7016c3f98891010204dc14b87d702aa014c2a9812b111e002c446827b0f7619243aa820d046a03ac2d686d311da11fc06a408196aa04ac44780b111b61b54040888d0c921d5405d80eb0f7502ee095888f1486108a040c0b111b61b540c8812b111e224402d87f30156077c14782890d0a043404980ed00ae02042a18475017614620c8c0b10ca21634095888f01121eec3428093000a1d54439820d12a9018603088d281772e6c0b840b18256223c4098725017602c443286490eaa28cc43982b10a7a) (ReplayFast.packedGroup 6 0x1f9c25d800f0852055c23f87ef00d602b403984110ad2288c1278501039a16ba009c00300462512004c229084500160028001000e016c25d800902de003659287b48013001c000805b097600240b7898e8013001c00084f3016e016c25d81090a8500160018007005e0014004800d10c10026000800700b612ec478847e800b0024003800109e602dc2a186df0b1a001437a820d14b100260498003000e00bc14886010d3e002423f4011800213cc00380b70b7a016a007c00700ee0002005c0010006016c225811e80130004001800709e602dc02d84bb119e1e2c5b181c5039a1a1c34586930dce1af44db89ab03e60d1427e4005800e016c00084bb09e602dc00185430daa257417b81b30db6190c04e80050da61b9c17d84b309c629dc02584fe800f0024003800b001e0e840ea8ae6801f016c00080090006004c058800b08e611dc2248051017614bc25d8043001e0a9436684f70d0e1a3c43d871d101617d42c48135024204dc00a827b052e188c1bd87b70fba0dac1ef8018801f0024021805b0006004c058800b08e611242978007000220ec38887ff105e04d41b3813704f608d414b87af0fba154c0f280f30d8e17dc0a1800e801700242398003000e002400580010a5e04c4408800d812e1a7a005c009000e010c006800b14bd00360008009069211cc02d8001097601f4001400b8012000c00980b1000e20ec3ff882d08e6002c3ee82970229002619b805b000e20e443582a5000213cc08e8731103e000c00980b1097600f40048985107a055409b8059046a2b1c3ee85f70aa6079411680270432061c00680cb02520734016834d00f100361ef83430641002643580071072000402d8985128220f2003c007126a0022003c009086a000c0048007129214bc0ba886d0eba2db443d400b80b600040018249029e00740054009866e000c01e88a30e62207c00382c9002602c402d886b107a002409b8235052e1f742a981e5045a003423f887906ce02b400886471466254c54383d7055a1a8c042829917ca0062008c8ed0bea194c102813906aa0e2c0c183cc801b001c116803d03ca000c2a98731103e016c00084bb0892029c006887906ce03cc36385f7001f0ab41558178801b016c116800109760b241c0800d0d0e2d8a006c05b0892000c26981e50aa617d434986e70082086c58e857306d2035c15e82d10825002e02d800108ee11240f280030aa612ec45a814f01461bac37781650c6a190404f400980060f6c09680e310f211fc1ed8003000200f4398881f00b612ec00487dd0d461b845b182d3038a0734343868f046a1b9c2c4810309f9002602d800108ee112400184bb0aa609240f2822d014e0c540a7891f069e0d140b38450800f00ec41040018002002400580030046041401080090006008c082800700b6003400580110086005c41d848700661f7c007820d03ca092403680e7044e21ea003c0090016000c01181050022010c00b883b001e003401981df00ea25643ef88230e6a016c2248479002a001c3e180090479001e2a9820d03ca09242a480e70da623b42fa8041135e0d545a883c5014a001a00bc0090016000c1ad818f017e064c1cf8265095602bc21f80e5028a07d40b640118012000c01181050016003c0068011002e007c010c23d0f85007e02d883b054a121c01240178066077c1ad81ad031e02fc211828d030a1254221811902ed00460048003004604140ef8075001e003400580330fbe154c411873500b6112423c80110f86005c41d8015003e14f4043887b036a0aec07c8b9f0342022c0f5844c803f016c152806500ae06d411a801f0006016c343868f0bea162402485270c45007e4b8805a802f077c05f849b024e12c40da828d12ce259408d80a1005203142dd88d88023016c23c83730006154c005820d03ca09242a480e70da621ec37380d506b6063c03d8393099a005c21f400f800600240118105011a02ea006c009020203ba004c001001e0024018800d000601140268021171a000c096805b08f2150c36e867f169611243698693003e1b544ae86df0b921b9c36d81df018200dc015804301220a2404b8aeb046a245c1488a6701a203c401f8010809b030400181ef00562e3201bc49b03be00dc147828906ba043407640458006008c00481588083154c0d8400f801201140214009801a00c40018009001e013c10680410043008421187c280830034004800300b600c4027820d025a0f6c07180cf001e11e42a186dd0cfe142c02087af0a7a20ba020c33f0006126c01bc1df1242146c14484ab037e05c2004c00f001a016c004875d008202aa004c00f006200240064019845a013409c40098006016c00480190f86033c017883b10f6126c01b839b012603d200cc1df0156024c147828901c203dc05a81e700c22ffc0dd8444801f00c400c800d01821504007804f0846011a027c12d01b9003e0018373021604b400683db00b6038c3f780c10a8211e42a186df0daa1b742c688db0cfe253c156800f0a7a011a00cc00306e6042c00c4031800600c402780211041013e410800d00b6010647e88f08063000c011817e803325140cf400d8002017c00180ef0026102c00c800d022200ae0ef828f05120a5c086817700ae03b2008c22d0006154c37385f500b60cbc06488f903520dc427380d9186d))) (q (ReplayFast.packedGroup 3 0x263c0068235052e28643d386d30daa1b6c2a9822d0bea236c4ae800b06aa172c5a782ad055606e429c815f1579003e00a800f171900560028099001f004c0028001000e13cc05b8155026e016411a80150176003c00b87cb007211fc4174017800213cc09b8235000e0834001805b14321b4c476801b0daa257446d815500b202dc25d842908fe005c106819b057201ca00bc69f0fa6021404a8b4f0b96115c0478054802b05540a9809311de034c48b40138006008c00987a90013001c000800900b5004e00180230ff6001404c805b000e000400184f3016e15040f78013008e151436d86430da6194c00280bb0046) (q (ReplayFast.packedGroup 1 0x1c27980b7000a150c36a800300b6000425d81250131000e007800300121f0a001c013001e001400084f3000e02dc001805b097609ec09b87010f56) (ReplayFast.packedGroup 0 0x1a8003000200445c640018002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2226918 : (runProg 6 (evenMask 217) (s2226918,get4 s2226918 0) p2226918).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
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
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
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
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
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
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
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
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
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
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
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
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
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
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  intro h44 h58 h59 h62 h64 h82 h84 h90 h92 h94 h122 h123 h128
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u81 := (R u90 (R u84 (R u82 Z892 82) 84) 90)
  have u86 := (R u90 (R u84 (R u82 Z901 82) 84) 90)
  have u66 := (R u90 (R u84 (R u82 Z904 82) 84) 90)
  have u114 := (R u90 (R u84 (R u82 Z905 82) 84) 90)
  have u20 := (R u84 Z970 84)
  have u26 := (R u90 Z1288 90)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have u74 := (R (R (R (R u90 (R Z1337 u89 89) 90) u92 92) u94 94) u122 122)
  have u10 := (R u74 Z440 74)
  have good : Claims4 f s2226918 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4080,(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z1365 u59 59),Z2382,Z3613⟩,⟨⟨(R u71 Z369 71),Z4148,(R u71 Z369 71),(R u71 Z369 71)⟩,(R Z1630 u64 64),Z2655,Z3763⟩,⟨(R u7 Z720 7),(R u101 Z1895 101),(R Z2881 u64 64),Z3905⟩,⟨Z1023,Z2170,Z3327,(R Z3978 u62 62)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4098,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R (R (R Z1496 u89 89) u94 94) u125 125),Z2430,Z3653⟩,⟨⟨Z493,Z4164,Z493,Z493⟩,Z1723,(R u37 Z2703 37),Z3801⟩,⟨Z762,Z1931,(R u57 Z2925 57),Z3925⟩,⟨Z1129,Z2261,Z3386,(R Z4014 u86 86)⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4115,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1560,(R Z2484 u128 128),Z3701⟩,⟨Z546,Z1791,(R Z2777 u62 62),Z3830⟩,⟨Z790,Z2022,Z3052,Z3944⟩,⟨Z1182,(R u37 Z2290 37),Z3443,Z4047⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4132,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1588,Z2594,Z3737⟩,⟨(R Z625 u5 5),Z1865,Z2830,Z3866⟩,⟨(R Z833 u18 18),Z2059,(R (R (R Z3210 u94 94) u122 122) u128 128),(R Z3961 u86 86)⟩,⟨(R u84 Z1227 84),(R Z2353 u62 62),Z3530,Z4064⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4086,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1400,Z2388,Z3617⟩,⟨⟨(R u1 Z401 1),Z4152,(R u1 Z401 1),(R u1 Z401 1)⟩,(R (R (R Z1654 u92 92) u94 94) u128 128),Z2664,Z3776⟩,⟨Z728,(R u101 Z1901 101),(R Z2885 u64 64),Z3910⟩,⟨(R Z1044 u5 5),(R (R Z2193 u44 44) u59 59),Z3337,(R Z4002 u86 86)⟩⟩,⟨⟨⟨Z141,Z4103,Z141,Z141⟩,Z1502,Z2437,Z3661⟩,⟨Z499,Z1728,Z2722,Z3810⟩,⟨Z769,(R u101 Z1936 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3929⟩,⟨(R u7 Z1145 7),Z2266,Z3397,Z4035⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z4120 u114 114),(R u7 Z306 7),(R u7 Z306 7)⟩,Z1566,(R u57 Z2490 57),Z3708⟩,⟨(R (R Z570 u10 10) u44 44),Z1818,(R (R Z2802 u86 86) u114 114),Z3835⟩,⟨Z797,Z2028,(R (R (R Z3076 u44 44) u58 58) u59 59),Z3948⟩,⟨Z1196,(R u101 Z2304 101),Z3458,Z4052⟩⟩,⟨⟨⟨(R u7 Z336 7),Z4136,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1600,(R Z2615 u59 59),Z3750⟩,⟨Z644,Z1869,Z2839,Z3881⟩,⟨(R Z938 u20 20),(R u57 Z2070 57),Z3231,Z3966⟩,⟨(R u57 Z1251 57),Z2361,Z3572,Z4068⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4090,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R Z1420 u20 20) u26 26),Z2401,Z3632⟩,⟨⟨(R u65 Z424 65),(R (R Z4156 u62 62) u114 114),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1659,(R u84 Z2680 84),Z3783⟩,⟨(R u71 Z742 71),(R u37 Z1907 37),(R Z2906 u128 128),Z3915⟩,⟨Z1091,Z2250,Z3352,(R Z4006 u86 86)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4107,(R Z164 u20 20),(R Z164 u20 20)⟩,(R (R Z1523 u26 26) u62 62),(R (R Z2460 u44 44) u64 64),Z3668⟩,⟨Z512,Z1735,Z2753,Z3821⟩,⟨Z773,(R u37 (R u7 Z1971 7) 37),(R u123 (R u121 Z3029 121) 123),Z3933⟩,⟨(R u71 Z1163 71),Z2271,Z3427,Z4039⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4124,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1572,(R u57 Z2503 57),Z3715⟩,⟨Z590,Z1831,Z2808,Z3854⟩,⟨Z802,Z2033,(R u57 Z3117 57),Z3952⟩,⟨(R Z1203 u20 20),Z2329,Z3483,Z4056⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4140,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1608,Z2639,Z3755⟩,⟨(R Z673 u10 10),(R u37 Z1879 37),Z2858,Z3885⟩,⟨(R u84 Z952 84),Z2086,(R (R Z3236 u59 59) u64 64),Z3970⟩,⟨Z1344,Z2368,Z3579,Z4072⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4094,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1469,Z2411,Z3647⟩,⟨⟨(R u90 (R u74 Z478 74) 90),(R Z4160 u62 62),(R u90 (R u74 Z478 74) 90),(R u90 (R u74 Z478 74) 90)⟩,(R u37 (R u1 Z1678 1) 37),(R u84 Z2691 84),Z3789⟩,⟨(R u71 Z751 71),(R u37 Z1912 37),(R Z2910 u128 128),Z3921⟩,⟨(R Z1099 u18 18),Z2257,Z3373,(R Z4010 u86 86)⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4111,(R Z189 u66 66),(R Z189 u66 66)⟩,Z1555,Z2470,Z3675⟩,⟨Z526,Z1765,Z2765,Z3826⟩,⟨Z777,(R u101 (R u71 Z1997 71) 101),(R u123 (R u121 Z3039 121) 123),Z3938⟩,⟨(R u71 Z1171 71),(R u37 Z2278 37),Z3434,Z4043⟩⟩,⟨⟨⟨(R u71 Z327 71),(R Z4128 u62 62),(R u71 Z327 71),(R u71 Z327 71)⟩,Z1583,(R Z2564 u18 18),Z3721⟩,⟨Z605,(R Z1843 u44 44),Z2817,Z3861⟩,⟨(R u1 Z823 1),Z2051,(R (R (R Z3205 u122 122) u125 125) u128 128),Z3956⟩,⟨(R u84 Z1215 84),Z2340,Z3506,Z4060⟩⟩,⟨⟨⟨Z360,Z4144,Z360,Z360⟩,Z1620,Z2649,Z3759⟩,⟨(R Z678 u10 10),(R u101 Z1889 101),Z2866,Z3897⟩,⟨(R u84 (R u82 Z1000 82) 84),(R (R (R Z2141 u10 10) u44 44) u58 58),Z3319,(R Z3974 u114 114)⟩,⟨Z1353,Z2374,Z3596,Z4076⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4083,(R u1 Z10 1),(R u1 Z10 1)⟩,(R Z1366 u59 59),Z2383,Z3614⟩,⟨⟨(R u71 Z370 71),Z4149,(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z1631 u64 64),Z2658,Z3764⟩,⟨(R u7 Z722 7),(R u101 Z1896 101),Z2882,Z3906⟩,⟨Z1025,Z2185,Z3328,Z3979⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4099 u62 62),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R (R Z1497 u94 94) u125 125),Z2432,Z3654⟩,⟨⟨Z494,(R Z4165 u62 62),Z494,Z494⟩,Z1724,(R u37 Z2710 37),Z3805⟩,⟨Z764,(R u101 Z1932 101),(R u57 Z2926 57),Z3926⟩,⟨(R u7 Z1135 7),Z2262,Z3388,(R (R Z4015 u62 62) u86 86)⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4116,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1562,(R Z2485 u128 128),Z3703⟩,⟨Z554,Z1799,(R Z2778 u62 62),Z3831⟩,⟨Z791,Z2023,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),Z3945⟩,⟨Z1184,(R u37 Z2291 37),Z3446,(R Z4048 u62 62)⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4133,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1589,Z2597,Z3742⟩,⟨Z628,Z1866,Z2833,Z3868⟩,⟨Z917,Z2060,Z3211,Z3963⟩,⟨Z1228,(R Z2354 u62 62),Z3534,Z4065⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4087,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1401,Z2389,Z3618⟩,⟨⟨(R Z410 u10 10),(R Z4153 u114 114),(R Z410 u10 10),(R Z410 u10 10)⟩,(R (R (R Z1655 u92 92) u94 94) u128 128),(R Z2670 u20 20),Z3778⟩,⟨(R u71 Z733 71),(R u101 (R Z1904 u69 69) 101),Z2886,Z3912⟩,⟨(R Z1049 u5 5),(R (R Z2194 u44 44) u59 59),Z3338,(R Z4003 u86 86)⟩⟩,⟨⟨⟨Z156,Z4104,Z156,Z156⟩,Z1503,(R (R Z2456 u44 44) u64 64),Z3663⟩,⟨Z500,Z1729,(R u101 Z2729 101),Z3811⟩,⟨Z770,(R u101 Z1937 101),(R u123 (R u121 Z3026 121) 123),Z3930⟩,⟨(R u7 Z1146 7),Z2267,Z3410,Z4036⟩⟩,⟨⟨⟨(R u7 Z314 7),(R Z4121 u114 114),(R u7 Z314 7),(R u7 Z314 7)⟩,Z1568,(R u57 Z2493 57),Z3710⟩,⟨(R Z571 u44 44),Z1819,(R (R Z2804 u86 86) u114 114),Z3837⟩,⟨Z798,Z2029,(R (R (R Z3078 u44 44) u58 58) u64 64),Z3949⟩,⟨Z1197,(R u101 Z2311 101),Z3465,Z4053⟩⟩,⟨⟨⟨(R u7 Z338 7),Z4137,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1604,(R Z2616 u59 59),Z3752⟩,⟨(R Z647 u69 69),Z1870,Z2841,Z3882⟩,⟨(R Z940 u20 20),(R u57 Z2074 57),(R (R Z3232 u59 59) u64 64),Z3967⟩,⟨(R u57 Z1253 57),Z2365,Z3575,Z4069⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z4091 u114 114),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1447,Z2404,Z3635⟩,⟨⟨(R u90 (R u74 Z469 74) 90),(R Z4157 u114 114),(R u90 (R u74 Z469 74) 90),(R u90 (R u74 Z469 74) 90)⟩,(R u37 (R u1 Z1666 1) 37),(R u84 Z2682 84),Z3784⟩,⟨(R u71 Z745 71),(R u37 Z1908 37),(R Z2907 u128 128),Z3916⟩,⟨Z1092,Z2254,Z3353,(R Z4007 u86 86)⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z4108 u114 114),(R u84 Z184 84),(R u84 Z184 84)⟩,(R (R Z1525 u26 26) u62 62),(R (R Z2461 u44 44) u64 64),Z3670⟩,⟨Z514,Z1749,Z2754,Z3823⟩,⟨Z774,(R u37 (R u7 Z1973 7) 37),(R u123 (R u121 Z3036 121) 123),Z3934⟩,⟨(R u71 Z1165 71),Z2272,Z3430,Z4040⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4125,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1580,Z2511,Z3716⟩,⟨(R Z597 u92 92),(R Z1839 u44 44),Z2811,Z3858⟩,⟨Z803,Z2034,(R u57 Z3118 57),Z3953⟩,⟨(R Z1205 u20 20),Z2330,Z3500,Z4057⟩⟩,⟨⟨⟨(R u7 Z342 7),(R Z4141 u114 114),(R u7 Z342 7),(R u7 Z342 7)⟩,Z1609,(R Z2643 u113 113),Z3756⟩,⟨(R Z674 u10 10),(R u37 Z1880 37),Z2859,Z3886⟩,⟨(R Z969 u81 81),Z2117,(R Z3237 u59 59),Z3971⟩,⟨Z1346,Z2369,Z3585,(R Z4073 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4095,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1470,Z2414,Z3649⟩,⟨⟨(R u90 (R u74 Z482 74) 90),Z4161,(R u90 (R u74 Z482 74) 90),(R u90 (R u74 Z482 74) 90)⟩,(R u101 (R u65 Z1692 65) 101),(R u84 Z2692 84),Z3791⟩,⟨Z758,(R u37 Z1913 37),(R Z2911 u128 128),Z3922⟩,⟨Z1100,Z2258,Z3382,(R (R Z4011 u86 86) u114 114)⟩⟩,⟨⟨⟨Z261,(R Z4112 u62 62),Z261,Z261⟩,Z1557,Z2474,Z3689⟩,⟨Z540,Z1773,Z2766,Z3827⟩,⟨Z778,(R u101 (R u71 Z1999 71) 101),(R u123 (R u121 Z3040 121) 123),Z3939⟩,⟨(R u71 Z1172 71),(R u37 Z2281 37),Z3436,(R Z4044 u114 114)⟩⟩,⟨⟨⟨(R u71 Z328 71),(R Z4129 u62 62),(R u71 Z328 71),(R u71 Z328 71)⟩,Z1584,(R (R Z2565 u18 18) u58 58),Z3722⟩,⟨Z609,(R Z1844 u44 44),Z2821,Z3862⟩,⟨(R u1 Z825 1),Z2054,(R (R (R (R Z3206 u94 94) u122 122) u125 125) u128 128),Z3957⟩,⟨Z1217,Z2342,Z3519,Z4061⟩⟩,⟨⟨⟨(R u71 Z365 71),(R Z4145 u62 62),(R u71 Z365 71),(R u71 Z365 71)⟩,Z1623,Z2650,Z3760⟩,⟨(R u74 Z685 74),(R u101 Z1890 101),Z2869,Z3898⟩,⟨(R u84 (R u82 Z1008 82) 84),(R (R (R Z2143 u10 10) u44 44) u58 58),Z3321,Z3975⟩,⟨Z1358,Z2375,Z3599,(R Z4077 u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4084,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z1367 u59 59),Z2385,Z3615⟩,⟨⟨Z387,Z4150,Z387,Z387⟩,(R Z1632 u64 64),Z2659,Z3767⟩,⟨(R u7 Z723 7),(R u101 Z1898 101),(R Z2883 u64 64),Z3908⟩,⟨Z1028,Z2188,Z3331,(R Z4000 u86 86)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4100 u62 62),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R (R (R Z1498 u89 89) u94 94) u125 125),Z2434,Z3656⟩,⟨⟨Z496,Z4166,Z496,Z496⟩,Z1726,(R u37 Z2712 37),Z3806⟩,⟨Z765,(R u101 Z1933 101),(R u57 Z2927 57),(R Z3927 u114 114)⟩,⟨(R u7 Z1137 7),Z2263,Z3390,(R Z4016 u86 86)⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4117,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1563,(R Z2486 u128 128),Z3706⟩,⟨(R (R Z568 u10 10) u44 44),Z1814,Z2781,Z3832⟩,⟨Z794,Z2025,(R (R (R Z3074 u58 58) u59 59) u64 64),Z3946⟩,⟨Z1186,(R u37 Z2294 37),Z3449,Z4049⟩⟩,⟨⟨⟨Z334,(R Z4134 u114 114),Z334,Z334⟩,Z1590,Z2600,Z3743⟩,⟨Z631,Z1867,Z2834,Z3875⟩,⟨Z932,Z2061,Z3225,Z3964⟩,⟨(R u57 Z1248 57),Z2356,Z3545,Z4066⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),Z4088,(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81)⟩,Z1404,Z2392,Z3619⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R Z4154 u114 114),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,(R (R Z1657 u92 92) u128 128),(R Z2673 u20 20),Z3780⟩,⟨(R u71 Z739 71),Z1905,Z2888,Z3913⟩,⟨(R (R (R Z1072 u69 69) u81 81) u86 86),(R (R Z2195 u44 44) u59 59),Z3339,(R Z4004 u86 86)⟩⟩,⟨⟨⟨Z159,Z4105,Z159,Z159⟩,Z1508,(R Z2457 u44 44),Z3665⟩,⟨Z503,Z1732,(R u101 Z2736 101),Z3816⟩,⟨Z771,(R u101 Z1939 101),(R u123 (R u121 Z3027 121) 123),Z3931⟩,⟨(R u7 Z1148 7),Z2268,Z3424,Z4037⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4122,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1569,(R u57 Z2497 57),Z3712⟩,⟨(R (R Z572 u10 10) u44 44),Z1822,Z2806,Z3839⟩,⟨Z800,Z2030,(R (R (R Z3104 u92 92) u122 122) u128 128),Z3950⟩,⟨Z1198,(R u101 Z2317 101),Z3469,Z4054⟩⟩,⟨⟨⟨(R u7 Z339 7),(R Z4138 u62 62),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1605,(R Z2618 u59 59),Z3753⟩,⟨Z652,(R u37 Z1873 37),Z2850,Z3883⟩,⟨(R u84 Z948 84),(R u57 Z2076 57),(R (R Z3233 u59 59) u64 64),Z3968⟩,⟨(R u57 Z1254 57),Z2366,Z3577,Z4070⟩⟩⟩,⟨⟨⟨⟨(R (R Z61 u10 10) u18 18),(R Z4092 u114 114),(R (R Z61 u10 10) u18 18),(R (R Z61 u10 10) u18 18)⟩,Z1448,Z2406,Z3644⟩,⟨⟨(R u90 (R u74 Z472 74) 90),Z4158,(R u90 (R u74 Z472 74) 90),(R u90 (R u74 Z472 74) 90)⟩,(R u37 (R u1 Z1672 1) 37),(R u84 Z2683 84),Z3786⟩,⟨(R u71 Z746 71),(R u37 Z1909 37),Z2908,Z3919⟩,⟨(R Z1097 u18 18),Z2255,Z3359,(R Z4008 u86 86)⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4109,(R u84 Z186 84),(R u84 Z186 84)⟩,Z1553,Z2463,Z3672⟩,⟨Z515,(R (R Z1761 u66 66) u114 114),Z2757,Z3824⟩,⟨Z775,(R u37 (R u7 Z1974 7) 37),(R u123 (R u121 Z3037 121) 123),(R Z3935 u62 62)⟩,⟨(R u71 Z1167 71),Z2273,Z3432,Z4041⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4126,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1581,(R Z2562 u58 58),Z3718⟩,⟨Z599,(R Z1840 u44 44),Z2813,Z3859⟩,⟨Z804,Z2035,(R u57 Z3123 57),(R Z3954 u114 114)⟩,⟨(R Z1207 u20 20),Z2333,Z3501,Z4058⟩⟩,⟨⟨⟨(R u7 Z343 7),Z4142,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1611,Z2647,Z3757⟩,⟨(R Z675 u10 10),(R u37 Z1885 37),Z2860,Z3895⟩,⟨(R u84 (R u82 Z997 82) 84),(R (R Z2138 u44 44) u58 58),(R (R Z3261 u125 125) u128 128),Z3972⟩,⟨Z1347,Z2371,Z3589,Z4074⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4096,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1471,Z2415,Z3651⟩,⟨⟨(R u90 (R u74 Z485 74) 90),Z4162,(R u90 (R u74 Z485 74) 90),(R u90 (R u74 Z485 74) 90)⟩,(R u101 (R u65 Z1698 65) 101),(R u84 Z2693 84),Z3792⟩,⟨Z759,(R u37 Z1914 37),(R u57 Z2923 57),Z3923⟩,⟨(R Z1101 u18 18),Z2259,Z3384,(R Z4012 u86 86)⟩⟩,⟨⟨⟨Z264,Z4113,Z264,Z264⟩,Z1558,Z2479,Z3690⟩,⟨Z541,Z1787,Z2772,Z3828⟩,⟨Z779,(R u101 (R u71 Z2000 71) 101),(R u123 (R u121 Z3041 121) 123),(R Z3941 u86 86)⟩,⟨(R u71 Z1174 71),(R u37 Z2284 37),Z3437,Z4045⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4130,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1585,(R (R Z2566 u18 18) u58 58),Z3724⟩,⟨(R Z621 u5 5),Z1851,Z2824,Z3863⟩,⟨(R u1 Z828 1),Z2056,(R (R (R (R Z3207 u94 94) u122 122) u125 125) u128 128),(R Z3958 u62 62)⟩,⟨(R u84 Z1225 84),Z2344,Z3524,Z4062⟩⟩,⟨⟨⟨(R u71 Z367 71),Z4146,(R u71 Z367 71),(R u71 Z367 71)⟩,(R Z1628 u64 64),Z2652,Z3761⟩,⟨(R u74 Z691 74),(R u101 Z1891 101),Z2875,(R Z3901 u86 86)⟩,⟨(R u84 (R u82 Z1009 82) 84),(R u74 Z2156 74),Z3322,Z3976⟩,⟨(R Z1363 u59 59),Z2377,Z3602,Z4078⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4085,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R (R Z1388 u89 89) u92 92),Z2386,Z3616⟩,⟨⟨(R u1 Z398 1),(R Z4151 u62 62),(R u1 Z398 1),(R u1 Z398 1)⟩,(R (R Z1653 u92 92) u94 94),Z2661,Z3775⟩,⟨(R u7 Z725 7),(R u101 Z1899 101),(R Z2884 u64 64),Z3909⟩,⟨Z1032,(R (R Z2191 u44 44) u59 59),Z3333,(R Z4001 u86 86)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4102,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R (R Z1499 u89 89) u125 125),Z2435,Z3658⟩,⟨⟨Z497,(R Z4167 u62 62),Z497,Z497⟩,Z1727,(R u37 Z2716 37),Z3809⟩,⟨Z768,(R u101 Z1934 101),(R u57 Z2928 57),(R Z3928 u114 114)⟩,⟨(R u7 Z1139 7),Z2265,Z3394,Z4034⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4118,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1565,(R Z2487 u128 128),Z3707⟩,⟨(R (R Z569 u10 10) u44 44),Z1817,Z2793,Z3833⟩,⟨Z796,Z2026,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z3947⟩,⟨Z1191,Z2299,Z3452,Z4050⟩⟩,⟨⟨⟨(R u7 Z335 7),Z4135,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1592,Z2613,Z3746⟩,⟨Z635,Z1868,Z2837,Z3880⟩,⟨Z935,(R u57 Z2067 57),Z3226,Z3965⟩,⟨(R u57 Z1250 57),Z2358,Z3550,Z4067⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4089,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1413,Z2394,Z3620⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R Z4155 u114 114),(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,(R (R (R Z1658 u92 92) u94 94) u128 128),Z2679,Z3782⟩,⟨(R u71 Z740 71),(R u37 Z1906 37),Z2901,Z3914⟩,⟨Z1090,(R Z2218 u105 105),Z3351,(R Z4005 u86 86)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4106,(R Z162 u20 20),(R Z162 u20 20)⟩,Z1514,(R (R Z2458 u44 44) u64 64),Z3666⟩,⟨Z509,Z1734,(R u101 Z2742 101),Z3820⟩,⟨Z772,(R u37 (R u7 Z1962 7) 37),(R u123 (R u121 Z3028 121) 123),Z3932⟩,⟨(R u7 Z1149 7),Z2269,Z3425,Z4038⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4123,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1571,(R u57 Z2499 57),Z3713⟩,⟨(R u74 Z583 74),Z1824,Z2807,Z3840⟩,⟨Z801,Z2031,(R u57 Z3116 57),Z3951⟩,⟨Z1202,(R (R Z2325 u105 105) u125 125),Z3477,Z4055⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4139,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1606,(R Z2619 u59 59),Z3754⟩,⟨Z668,(R u37 Z1876 37),Z2855,Z3884⟩,⟨(R u84 Z950 84),(R u57 Z2080 57),(R (R Z3234 u59 59) u64 64),Z3969⟩,⟨Z1341,Z2367,Z3578,Z4071⟩⟩⟩,⟨⟨⟨⟨Z88,Z4093,Z88,Z88⟩,Z1451,Z2408,Z3645⟩,⟨⟨(R u90 (R u74 Z476 74) 90),Z4159,(R u90 (R u74 Z476 74) 90),(R u90 (R u74 Z476 74) 90)⟩,(R u37 (R u1 Z1677 1) 37),Z2690,Z3787⟩,⟨(R u71 Z748 71),(R u37 Z1910 37),(R Z2909 u128 128),Z3920⟩,⟨(R Z1098 u18 18),Z2256,Z3372,(R Z4009 u86 86)⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4110,(R u84 Z187 84),(R u84 Z187 84)⟩,Z1554,Z2465,Z3674⟩,⟨Z519,(R (R Z1763 u66 66) u114 114),Z2760,Z3825⟩,⟨Z776,(R u101 (R u71 Z1988 71) 101),(R u123 (R u121 Z3038 121) 123),(R Z3936 u62 62)⟩,⟨(R u71 Z1169 71),Z2275,Z3433,Z4042⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4127,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1582,(R (R Z2563 u18 18) u58 58),Z3719⟩,⟨Z602,(R Z1842 u44 44),Z2815,Z3860⟩,⟨Z806,Z2048,(R u57 Z3124 57),Z3955⟩,⟨(R u84 Z1213 84),Z2336,Z3505,(R Z4059 u114 114)⟩⟩,⟨⟨⟨(R u7 Z344 7),Z4143,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1614,Z2648,Z3758⟩,⟨(R Z677 u10 10),(R u37 (R Z1888 u5 5) 37),Z2862,Z3896⟩,⟨(R u84 (R u82 Z999 82) 84),(R (R (R Z2140 u10 10) u44 44) u58 58),Z3318,Z3973⟩,⟨Z1349,Z2372,Z3593,Z4075⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4097,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R (R Z1495 u89 89) u94 94) u125 125),Z2418,Z3652⟩,⟨⟨(R u74 (R Z488 u66 66) 74),(R Z4163 u62 62),(R u74 (R Z488 u66 66) 74),(R u74 (R Z488 u66 66) 74)⟩,Z1712,Z2700,Z3795⟩,⟨Z761,(R u37 Z1915 37),(R u57 Z2924 57),Z3924⟩,⟨(R Z1102 u18 18),Z2260,Z3385,(R Z4013 u86 86)⟩⟩,⟨⟨⟨Z267,Z4114,Z267,Z267⟩,Z1559,(R Z2482 u128 128),Z3696⟩,⟨Z545,Z1788,(R Z2774 u62 62),Z3829⟩,⟨Z787,Z2011,(R u123 Z3050 123),Z3943⟩,⟨(R u71 Z1175 71),(R u37 Z2287 37),Z3439,Z4046⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4131,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1586,(R (R Z2567 u18 18) u58 58),Z3733⟩,⟨(R Z624 u5 5),Z1862,Z2829,Z3864⟩,⟨(R u1 Z830 1),Z2057,(R (R (R Z3209 u94 94) u122 122) u125 125),Z3959⟩,⟨(R u84 Z1226 84),Z2347,Z3528,(R Z4063 u62 62)⟩⟩,⟨⟨⟨(R u71 Z368 71),(R Z4147 u114 114),(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1629 u64 64),Z2653,Z3762⟩,⟨Z705,(R u101 Z1892 101),(R Z2880 u64 64),(R Z3902 u86 86)⟩,⟨(R (R u84 Z1021 84) u92 92),(R (R Z2164 u105 105) u122 122),Z3324,Z3977⟩,⟨(R Z1364 u59 59),Z2380,Z3604,Z4079⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2226918 ok2226918)
