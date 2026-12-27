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
private def s2226918 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 116558433779736) (lf 57349) (lf 57349)) (lf 35737416605713) (lf 123709622509769) (lf 1720444884832075838)) (node (node (lf 5436219409) (lf 12482895930) (lf 5436219409) (lf 5436219409)) (lf 35738356244511) (lf 53332690001951) (lf 3178785)) (node (node (lf 10404369013426501148690) (lf 15435874383) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 112163609419970) (lf 13208364209916567371846) (lf 3227987)) (node (lf 123708011454609) (lf 15906480269) (lf 132507192058031) (lf 3252619))) (node (node (node (lf 1105927) (lf 10469629980) (lf 1105927) (lf 1105927)) (lf 3959840787) (lf 9150593986187843240136) (lf 3326211)) (node (node (lf 46730922074131) (lf 116561118134336) (lf 46730922074131) (lf 46730922074131)) (lf 140200686117051) (lf 9371950412022486253726) (lf 3522861)) (node (node (lf 10805813403) (lf 16913170516) (lf 10805813403) (lf 10805813403)) (lf 12101532530700077023300) (lf 66527500738633) (lf 3178845)) (node (lf 15503646887) (lf 53331750363153) (lf 132507192107217) (lf 3506559))) (node (node (node (lf 10268844169) (lf 13422362668) (lf 10268844169) (lf 10268844169)) (lf 104465886920854) (lf 1810525) (lf 3162383)) (node (node (lf 84022336846697872777953286) (lf 15033983072) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 1581121) (lf 123709890961617) (lf 3350935)) (node (node (lf 12819112095) (lf 16107044964) (lf 12819112095) (lf 12819112095)) (lf 630851) (lf 7181459499) (lf 3391845)) (node (lf 12483674283) (lf 5839167571) (lf 2089209) (lf 13422362631))) (node (node (node (lf 647215) (lf 109963377180726) (lf 647215) (lf 647215)) (lf 11585104749883086422042) (lf 139103322218709) (lf 3293463)) (node (node (lf 10330428900450345598996) (lf 117661166649416) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 1614019) (lf 106993846205060452603936802) (lf 3375433)) (node (lf 53330676293661) (lf 1679437) (lf 138554371817676) (lf 3211631)) (node (lf 7449468971) (lf 14765695172) (lf 206716307046456) (lf 16643981319)))) (node (node (node (node (lf 286727) (lf 126454038577176) (lf 286727) (lf 286727)) (lf 11216124826914795126800) (lf 119311441666201) (lf 17114718399)) (node (node (lf 11879587985) (lf 123157785346106) (lf 11879587985) (lf 11879587985)) (lf 69823350956087) (lf 69825364418591) (lf 3457315)) (node (node (lf 1286173) (lf 16643981391) (lf 1286173) (lf 1286173)) (lf 56630687899719) (lf 131407143297191) (lf 3391829)) (node (lf 2886000675) (lf 778319) (lf 9372022478413690945710) (lf 3449251))) (node (node (node (lf 581639) (lf 123155772080156) (lf 581639) (lf 581639)) (lf 34638441930791) (lf 1794139) (lf 3449251)) (node (node (lf 46730922074117) (lf 126456722931776) (lf 46730922074117) (lf 46730922074117)) (lf 140200686117039) (lf 1585320401457348688) (lf 3408183)) (node (node (lf 2214846491) (lf 126458199326806) (lf 2214846491) (lf 2214846491)) (lf 114912455598217) (lf 16175145191) (lf 3277151)) (node (lf 1908903) (lf 101553901283135817486237712) (lf 1085498367919587504) (lf 10469212167))) (node (node (node (lf 900803498022609030) (lf 14362001452) (lf 900803498022609030) (lf 900803498022609030)) (lf 66524816023577) (lf 53332555767885) (lf 3293455)) (node (node (lf 100615582834835) (lf 15436636262) (lf 100615582834835) (lf 100615582834835)) (lf 1441187619047669808) (lf 1013431976714764496) (lf 3473729)) (node (node (lf 14966579351) (lf 131956831289446) (lf 14966579351) (lf 14966579351)) (lf 876635) (lf 1941613) (lf 3539301)) (node (lf 59926672416781) (lf 5839151123) (lf 2089191) (lf 14227767303))) (node (node (node (lf 1433745) (lf 117659958689846) (lf 1433745) (lf 1433745)) (lf 16980123835) (lf 139103322218653) (lf 3473689)) (node (node (lf 119307280507017) (lf 131954818023496) (lf 119307280507017) (lf 119307280507017)) (lf 55530505183301) (lf 13134568226422340206660) (lf 3490121)) (node (lf 53330676293649) (lf 5436448781) (lf 69826572574827) (lf 3342703)) (node (lf 11879702699) (lf 47834326425623) (lf 8523833451) (lf 17046683655)))) (node (node (node (node (lf 1597587) (lf 139648178307096) (lf 1597587) (lf 1597587)) (lf 12953460881) (lf 123709622493337) (lf 3187075)) (node (node (lf 1204243) (lf 136351925076026) (lf 1204243) (lf 1204243)) (lf 34638576148511) (lf 123710025195735) (lf 3260711)) (node (node (lf 51129237069845) (lf 17046683727) (lf 51129237069845) (lf 51129237069845)) (lf 127008023060679) (lf 62129454243941) (lf 3539285)) (node (lf 10699552943005631823907) (lf 1827023) (lf 62129722499121) (lf 3187075))) (node (node (node (lf 1630343) (lf 136349911810076) (lf 1630343) (lf 1630343)) (lf 34638307581975) (lf 6241869851) (lf 3522821)) (node (node (lf 1237015) (lf 139650862661696) (lf 1237015) (lf 1237015)) (lf 140200551866527) (lf 1585320401457250336) (lf 3522871)) (node (node (lf 2080595991) (lf 139652339056726) (lf 2080595991) (lf 2080595991)) (lf 119311039013001) (lf 16712081641) (lf 3375457)) (node (lf 1908873) (lf 132505178579145) (lf 1085497268139327664) (lf 12214255623))) (node (node (node (lf 9887797112474236461060) (lf 16107044908) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 34638576115739) (lf 12839366271999406604316) (lf 3522835)) (node (node (lf 118209782161559) (lf 16644595832) (lf 118209782161559) (lf 118209782161559)) (lf 1441187618644951072) (lf 1013431976446263456) (lf 3178821)) (node (node (lf 35736342749213) (lf 136355548954736) (lf 35736342749213) (lf 35736342749213)) (lf 1794253) (lf 62129722662989) (lf 3457383)) (node (lf 11068532859376786292748) (lf 1531274456545771588) (lf 1892535) (lf 15033171975))) (node (node (node (lf 927837191354318982) (lf 131953610063926) (lf 927837191354318982) (lf 927837191354318982)) (lf 1581213) (lf 8265136760400524181660) (lf 3277083)) (node (node (lf 118757524684936) (lf 14227767375) (lf 118757524684936) (lf 118757524684936)) (lf 55530236715013) (lf 1892455) (lf 3260747)) (node (lf 123705863954585) (lf 100344827939109294114897932) (lf 69826438324271) (lf 3457393)) (node (lf 12819226791) (lf 1540278906820018198) (lf 8255135803) (lf 100065759117336)))) (node (node (node (node (lf 4630585349) (lf 105563585773596) (lf 4630585349) (lf 4630585349)) (lf 3959873587) (lf 136904298930377) (lf 3252619)) (node (node (lf 3422740499) (lf 13087801408) (lf 3422740499) (lf 3422740499)) (lf 69823216672815) (lf 123710025162911) (lf 3375405)) (node (node (lf 10477894764999764770828) (lf 14227898452) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 1646665) (lf 62129454243913) (lf 3473751)) (node (lf 10846928735012479320070) (lf 62127843418185) (lf 13577312605488510795824) (lf 3383707))) (node (node (node (lf 40133852209157) (lf 12482723884) (lf 40133852209157) (lf 40133852209157)) (lf 11437260579666835849238) (lf 6107586587) (lf 3211529)) (node (node (lf 47830836387863) (lf 14228676692) (lf 47830836387863) (lf 47830836387863)) (lf 9371810785588751548590) (lf 123710025212065) (lf 3391803)) (node (node (lf 6375858207) (lf 136354475212896) (lf 6375858207) (lf 6375858207)) (lf 8560262138234951729288) (lf 7449976939) (lf 3514795)) (node (lf 32438613270563) (lf 132506252353681) (lf 811091) (lf 12885426183))) (node (node (node (lf 385041) (lf 102266795671606) (lf 385041) (lf 385041)) (lf 11584834533905444192282) (lf 123709890977949) (lf 3162391)) (node (node (lf 13745439023113) (lf 17047249022) (lf 13745439023113) (lf 13745439023113)) (lf 565315) (lf 6778806307) (lf 3227975)) (node (node (lf 35736342732825) (lf 139654620758136) (lf 35736342732825) (lf 35736342732825)) (lf 1794243) (lf 139104396091627) (lf 3359083)) (node (lf 3288719403) (lf 1531274456545656852) (lf 25233924200) (lf 15435874311))) (node (node (node (lf 2214731785) (lf 105565599039546) (lf 2214731785) (lf 2214731785)) (lf 138551351525532) (lf 53332690034775) (lf 3473693)) (node (node (lf 32437673631771) (lf 15033172047) (lf 32437673631771) (lf 32437673631771)) (lf 55531042021381) (lf 61029942616103) (lf 3178833)) (node (lf 123705863938201) (lf 14832738501) (lf 132507192090855) (lf 3391859)) (node (lf 1450033) (lf 123709622509781) (lf 69827243663455) (lf 13087473688))))) (node (node (node (node (node (lf 155653) (lf 117657945423896) (lf 155653) (lf 155653)) (lf 62126769446957) (lf 136904298930391) (lf 1720444884831944766)) (node (node (lf 82209907429036952849055752) (lf 13893058618) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 69823350956091) (lf 69825498701855) (lf 3277089)) (node (node (lf 102815008776339) (lf 15436734566) (lf 102815008776339) (lf 102815008776339)) (lf 116561655931074) (lf 13208364209916567371814) (lf 3277139)) (node (lf 7084274890716363292816) (lf 8707854109071898083468) (lf 140203907735727) (lf 3375481))) (node (node (node (lf 73735) (lf 13892812828) (lf 73735) (lf 73735)) (lf 1499191) (lf 8265118743802991411352) (lf 3350935)) (node (node (lf 46731190509587) (lf 117660629778496) (lf 46731190509587) (lf 46731190509587)) (lf 106115691372719) (lf 1843297) (lf 3178801)) (node (node (lf 14832345243) (lf 139652204838996) (lf 14832345243) (lf 14832345243)) (lf 12101532526851584983048) (lf 66528037642313) (lf 3195229)) (node (lf 1035927981531652230) (lf 62127843385361) (lf 132507057856721) (lf 3539327))) (node (node (node (lf 110511187435657) (lf 647212) (lf 110511187435657) (lf 110511187435657)) (lf 35737953558553) (lf 53332555817045) (lf 3211535)) (node (node (lf 84023517438318590189256710) (lf 819267) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 35738356228145) (lf 123709890961569) (lf 3375425)) (node (node (lf 14966595743) (lf 16643981412) (lf 14966595743) (lf 14966595743)) (lf 745551) (lf 109412288176133265261609002) (lf 3424613)) (node (lf 15704998059) (lf 6107603027) (lf 2040039) (lf 13422878792))) (node (node (node (lf 9961593105864873607174) (lf 12214460470) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12819325099) (lf 123709890928797) (lf 3375385)) (node (node (lf 10330428896601853558792) (lf 123158724870216) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 1630403) (lf 57731139264581) (lf 3408201)) (node (lf 35736342700049) (lf 5436448837) (lf 138554573168844) (lf 3244399)) (node (lf 4228243495) (lf 120960776315076) (lf 206716307046456) (lf 16644104312)))) (node (node (node (node (lf 286739) (lf 131951596797976) (lf 286739) (lf 286739)) (lf 12953460911) (lf 136903762043033) (lf 140203773386943)) (node (node (lf 14027071633) (lf 12483067962) (lf 14027071633) (lf 14027071633)) (lf 69823350956079) (lf 105784551419033653416149022) (lf 3522851)) (node (node (lf 18143888236565) (lf 16644694136) (lf 18143888236565) (lf 18143888236565)) (lf 98530627489893313900199942) (lf 15503777959) (lf 3424597)) (node (lf 3422871587) (lf 909391) (lf 1974385) (lf 3473785))) (node (node (node (lf 1122439) (lf 10469802012) (lf 1122439) (lf 1122439)) (lf 34638441930775) (lf 6376104027) (lf 3482023)) (node (node (lf 46731190509573) (lf 131954281152576) (lf 46731190509573) (lf 46731190509573)) (lf 140200686117023) (lf 12986944728738600452128) (lf 3424567)) (node (node (lf 2214846487) (lf 131955757547606) (lf 2214846487) (lf 2214846487)) (lf 128107668906181) (lf 16712016103) (lf 3293535)) (node (lf 11879637129) (lf 101553901350691461298487312) (lf 8892402629997261095088) (lf 10470088732))) (node (node (node (lf 24740957921293) (lf 15033172012) (lf 24740957921293) (lf 24740957921293)) (lf 1405158271937331224) (lf 53332555767837) (lf 3326223)) (node (node (lf 118207768879251) (lf 16107044931) (lf 118207768879251) (lf 118207768879251)) (lf 1441187619047669792) (lf 8302034753247350751392) (lf 3506497)) (node (node (lf 14966841503) (lf 136354877866086) (lf 14966841503) (lf 14966841503)) (lf 12175328519692063703106) (lf 62129722712165) (lf 3359079)) (node (lf 1351106279510458380) (lf 102157552558725185994768402) (lf 2089175) (lf 14228185172))) (node (node (node (lf 1302663) (lf 123157516910646) (lf 1302663) (lf 1302663)) (lf 1532061) (lf 139103053717709) (lf 3490073)) (node (node (lf 119307817394313) (lf 136352864600136) (lf 119307817394313) (lf 119307817394313)) (lf 42336097181701) (lf 1603338648727339076) (lf 3162443)) (node (lf 87046200935750735069642768) (lf 6241755205) (lf 69826572574823) (lf 3375473)) (node (lf 12819243183) (lf 52232641372183) (lf 8523833435) (lf 17046757502)))) (node (node (node (node (lf 13020315782) (lf 10469343260) (lf 13020315782) (lf 13020315782)) (lf 16174817457) (lf 136903762026697) (lf 3195139)) (node (node (lf 1543675923) (lf 16912957498) (lf 1543675923) (lf 1543675923)) (lf 69823216705591) (lf 140202833862875) (lf 3309863)) (node (node (lf 18143888187405) (lf 17047347326) (lf 18143888187405) (lf 18143888187405)) (lf 7896134315035445444742) (lf 66527500755045) (lf 3359063)) (node (lf 1368103) (lf 1958095) (lf 13577312605488510992464) (lf 3219847))) (node (node (node (lf 1122313) (lf 16912711708) (lf 1122313) (lf 1122313)) (lf 11437260579666835947558) (lf 6376087635) (lf 3547567)) (node (node (lf 30238247673875) (lf 13422362691) (lf 30238247673875) (lf 30238247673875)) (lf 140200551833775) (lf 1585320401323032608) (lf 3211577)) (node (node (lf 6375596059) (lf 15033204832) (lf 6375596059) (lf 6375596059)) (lf 8560262142083443769540) (lf 16175145161) (lf 3408225)) (node (lf 127555161342088) (lf 132506252353741) (lf 1007715) (lf 12214919222))) (node (node (node (lf 10470162573) (lf 16643981356) (lf 10470162573) (lf 10470162573)) (lf 34638576050203) (lf 12839352759550854397980) (lf 3195157)) (node (node (lf 100615985488019) (lf 2064451) (lf 100615985488019) (lf 100615985488019)) (lf 12953575601) (lf 1013430876934635680) (lf 3195205)) (node (node (lf 53328528793629) (lf 16913399920) (lf 53328528793629) (lf 53328528793629)) (lf 1925325) (lf 62129722662957) (lf 3506535)) (node (lf 1351139264859291660) (lf 1531274456545771540) (lf 1761463) (lf 15033491552))) (node (node (node (lf 1187857) (lf 136351656640566) (lf 1187857) (lf 1187857)) (lf 2072769) (lf 9298167940976811278492) (lf 3326235)) (node (node (lf 972865490711134344) (lf 14228774996) (lf 972865490711134344) (lf 972865490711134344)) (lf 55531042086981) (lf 57731273482311) (lf 3342667)) (node (lf 123708011454623) (lf 14027432133) (lf 69826438291503) (lf 3482023)) (node (lf 16040452263) (lf 1540282755446259734) (lf 16980484317) (lf 102264782405656)))) (node (node (node (node (lf 4630618117) (lf 10469531676) (lf 4630618117) (lf 4630618117)) (lf 3691405347) (lf 123709622395033) (lf 3260675)) (node (node (lf 82814444134824463330082835) (lf 109964048269376) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 69823216672799) (lf 140202833862815) (lf 3391789)) (node (node (lf 10478164982626875818004) (lf 126458065109076) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 44535120453701) (lf 66527500755017) (lf 3490135)) (node (lf 10847144907794593103878) (lf 62128917192781) (lf 13577312605488242360368) (lf 3408255))) (node (node (node (lf 40133852274697) (lf 12885426220) (lf 40133852274697) (lf 40133852274697)) (lf 11437260579116744491030) (lf 104576584825608357357961242) (lf 3227913)) (node (node (lf 47832447000599) (lf 14362001475) (lf 47832447000599) (lf 47832447000599)) (lf 9371810785588751548574) (lf 123710025179345) (lf 3440955)) (node (node (lf 86441664369572614550798358) (lf 16913268832) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 8560262142083443769480) (lf 7315742763) (lf 3539297)) (node (lf 58827831877675) (lf 8265082710607389065360) (lf 811059) (lf 12886007872))) (node (node (node (lf 647185) (lf 105565330604086) (lf 647185) (lf 647185)) (lf 11585104751532957909034) (lf 139103053766869) (lf 3211543)) (node (node (lf 31337759301653) (lf 13422420040) (lf 31337759301653) (lf 31337759301653)) (lf 581699) (lf 7181492323) (lf 3260743)) (node (node (lf 53328528777241) (lf 17047715966) (lf 53328528777241) (lf 53328528777241)) (lf 1925315) (lf 139104396091597) (lf 3457387)) (node (lf 3288719399) (lf 120960776315076) (lf 206716307046456) (lf 15436144742))) (node (node (node (lf 3288473609) (lf 12482797626) (lf 3288473609) (lf 3288473609)) (lf 1564735) (lf 69825498701915) (lf 3490077)) (node (node (lf 32437539397651) (lf 15034081376) (lf 32437539397651) (lf 32437539397651)) (lf 97926090784102505085681668) (lf 61029808365607) (lf 3211601)) (node (lf 106113677861009) (lf 15906480325) (lf 140203907735787) (lf 3424627)) (node (lf 35737416622125) (lf 119311441764553) (lf 69827243663423) (lf 109961363914776))))) (node (node (node (node (node (lf 286725) (lf 123155503644696) (lf 286725) (lf 286725)) (lf 62125695672337) (lf 123709622509721) (lf 1720444884026638398)) (node (node (lf 10805715081) (lf 116560715481146) (lf 10805715081) (lf 10805715081)) (lf 35738356211759) (lf 69825364451415) (lf 3359011)) (node (node (lf 837756402579759250) (lf 16107044943) (lf 837756402579759250) (lf 837756402579759250)) (lf 116561924366530) (lf 13208337187768711561254) (lf 3342675)) (node (lf 8264866511433774596240) (lf 663631) (lf 140203773485231) (lf 3408249))) (node (node (node (lf 188423) (lf 116558702215196) (lf 188423) (lf 188423)) (lf 31339772796967) (lf 9150562459341049888920) (lf 3416479)) (node (node (lf 15944596496389) (lf 123158187999296) (lf 15944596496389) (lf 15944596496389)) (lf 106115691372703) (lf 53332690051153) (lf 3260721)) (node (node (lf 14832378013) (lf 123159664394326) (lf 14832378013) (lf 14832378013)) (lf 12101532530700077023240) (lf 13282196226605860028488) (lf 3277149)) (node (lf 1450151) (lf 62128917192721) (lf 132507057660081) (lf 10200743943))) (node (node (node (lf 13490069641) (lf 1695788) (lf 13490069641) (lf 13490069641)) (lf 66524816023607) (lf 53332555816989) (lf 3244303)) (node (node (lf 84023517546408279781031942) (lf 1597540) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 35738356162593) (lf 123709890896033) (lf 3408193)) (node (node (lf 12819095707) (lf 2064484) (lf 12819095707) (lf 12819095707)) (lf 876623) (lf 16040960235) (lf 3457381)) (node (lf 26941055131661) (lf 5704933395) (lf 2040023) (lf 1105999))) (node (node (node (lf 1187975) (lf 13893025846) (lf 1187975) (lf 1187975)) (lf 1581243) (lf 139103322218701) (lf 3408153)) (node (node (lf 10330428900450345598984) (lf 13422592072) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 1613893) (lf 13134568226422340206660) (lf 3424585)) (node (lf 53328528744465) (lf 6241787981) (lf 1957999) (lf 3285391)) (node (lf 7449468967) (lf 1761367) (lf 16712016089) (lf 2064391)))) (node (node (node (node (lf 9518817198302440767492) (lf 136349643374616) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 16174686383) (lf 123709622493385) (lf 140203706269886)) (node (node (lf 14027202705) (lf 126456320278586) (lf 14027202705) (lf 14027202705)) (lf 69823350956063) (lf 105785658228184424664121374) (lf 3211559)) (node (node (lf 51129505521691) (lf 2064463) (lf 51129505521691) (lf 51129505521691)) (lf 98531217785703672605851654) (lf 1071984270166769830) (lf 3473749)) (node (lf 6644097059) (lf 1712335) (lf 62129856946257) (lf 3506553))) (node (node (node (lf 1237127) (lf 126454307012636) (lf 1237127) (lf 1237127)) (lf 31339772698647) (lf 6241869907) (lf 3490053)) (node (node (lf 10182728842672787832836) (lf 136352327729216) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 105015911309487) (lf 1585320401457348640) (lf 3473719)) (node (node (lf 4228128799) (lf 136353804124246) (lf 4228128799) (lf 4228128799)) (lf 119310502109321) (lf 15638257865) (lf 3318163)) (node (lf 1450121) (lf 101553901350691461298454544) (lf 1085498367919390896) (lf 360455))) (node (node (node (lf 24740957888517) (lf 819244) (lf 24740957888517) (lf 24740957888517)) (lf 1405189058262908952) (lf 53332555702301) (lf 3457297)) (node (node (lf 100615985504407) (lf 16107724912) (lf 100615985504407) (lf 100615985504407)) (lf 1441187619047604256) (lf 1013431976714764448) (lf 3522881)) (node (node (lf 1318945) (lf 16913317990) (lf 1318945) (lf 1318945)) (lf 1695949) (lf 62129722712109) (lf 3408231)) (node (lf 1351139265060642858) (lf 1744981) (lf 2089143) (lf 14362001415))) (node (node (node (lf 1433735) (lf 12214632502) (lf 1433735) (lf 1433735)) (lf 2072763) (lf 121510330736797) (lf 3522841)) (node (node (lf 87971199107208) (lf 16913072200) (lf 87971199107208) (lf 87971199107208)) (lf 55531042054213) (lf 1603340847750594628) (lf 3195211)) (node (lf 88521357631641) (lf 7315497029) (lf 69826572574767) (lf 3408241)) (node (lf 16040468655) (lf 1540282755446358086) (lf 8523833403) (lf 85772107743256)))) (node (node (node (node (lf 872488965) (lf 100066027552796) (lf 872488965) (lf 872488965)) (lf 16174686353) (lf 119311307448473) (lf 3219847)) (node (node (lf 5570207763) (lf 139650460008506) (lf 5570207763) (lf 5570207763)) (lf 69823216705583) (lf 123710025195679) (lf 3326247)) (node (node (lf 51129505521685) (lf 117661971955796) (lf 51129505521685) (lf 51129505521685)) (lf 8486430125394151096454) (lf 57731273498697) (lf 3408215)) (node (lf 56628540137507) (lf 1712209) (lf 13577312605488510992432) (lf 3416479))) (node (node (node (lf 13745036271621) (lf 139648446742556) (lf 13745036271621) (lf 13745036271621)) (lf 11437260579666835947542) (lf 8255168603) (lf 3383707)) (node (node (lf 47830433718291) (lf 13423370312) (lf 47830433718291) (lf 47830433718291)) (lf 140200551833759) (lf 123710025212121) (lf 3309881)) (node (node (lf 4228112407) (lf 126458870415456) (lf 4228112407) (lf 4228112407)) (lf 7969930299079227113608) (lf 16712016073) (lf 3440993)) (node (lf 1400875) (lf 132506252353737) (lf 1007699) (lf 12482723847))) (node (node (node (lf 13691486349) (lf 2064428) (lf 13691486349) (lf 13691486349)) (lf 67624193450011) (lf 123709890978005) (lf 3227925)) (node (node (lf 1253401) (lf 2064579) (lf 1253401) (lf 1253401)) (lf 12953575585) (lf 6913040483) (lf 3227973)) (node (node (lf 35736342749209) (lf 139654083887216) (lf 35736342749209) (lf 35736342749209)) (lf 1794255) (lf 59930162339885) (lf 3539303)) (node (lf 1351139265060642828) (lf 1531270608053633044) (lf 1144050660230742198) (lf 819207))) (node (node (node (lf 1140957193) (lf 16912924726) (lf 1140957193) (lf 1140957193)) (lf 16980123805) (lf 9298154428528259072156) (lf 3391773)) (node (node (lf 118757994471560) (lf 14362001487) (lf 118757994471560) (lf 118757994471560)) (lf 46734412128261) (lf 57731273482279) (lf 3440973)) (node (lf 88521223381137) (lf 14832771277) (lf 110620845065368920025317422) (lf 3506545)) (node (lf 16040583343) (lf 12617996332616565440534) (lf 16980476124) (lf 105563317338136)))) (node (node (node (node (lf 4630683653) (lf 13087506460) (lf 4630683653) (lf 4630683653)) (lf 3691405331) (lf 136904298930329) (lf 3285391)) (node (node (lf 10335994003) (lf 12885549120) (lf 10335994003) (lf 10335994003)) (lf 106115691405487) (lf 8265145767599913156766) (lf 3440941)) (node (node (lf 10478164982626875817996) (lf 131955623329876) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 40136939708425) (lf 66528037642341) (lf 3539287)) (node (lf 12282355879) (lf 53331750395921) (lf 13577312604388730732592) (lf 3441023))) (node (node (node (lf 9739988966106397196292) (lf 548908) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 12819292327) (lf 14967087323) (lf 3326217)) (node (node (lf 47832446984211) (lf 14362894422) (lf 47832446984211) (lf 47832446984211)) (lf 9371810785588751483038) (lf 123710025179297) (lf 3506491)) (node (node (lf 10805829787) (lf 139653010145376) (lf 10805829787) (lf 10805829787)) (lf 8560262142083443753096) (lf 7449960547) (lf 3195235)) (node (lf 10994736874783114616866) (lf 8855378520966094717072) (lf 679987) (lf 1105987))) (node (node (node (lf 385055) (lf 12214362166) (lf 385055) (lf 385055)) (lf 11585104751532957909018) (lf 121510733455517) (lf 3227927)) (node (node (lf 31337759301641) (lf 13893173320) (lf 31337759301641) (lf 31337759301641)) (lf 680003) (lf 6913024035) (lf 3293511)) (node (lf 35736342732817) (lf 1925339) (lf 138554573168874) (lf 3178861)) (node (lf 4228259887) (lf 14765719765) (lf 25233924152) (lf 16107044871))) (node (node (node (lf 5435957257) (lf 13087752250) (lf 5435957257) (lf 5435957257)) (lf 35738356244535) (lf 53332690034719) (lf 3522845)) (node (node (lf 50031738724379) (lf 819279) (lf 50031738724379) (lf 50031738724379)) (lf 97926681079912863791333380) (lf 56631493189671) (lf 3342673)) (node (lf 123705863905425) (lf 15906611405) (lf 132507192090799) (lf 3506547)) (node (lf 62125695688749) (lf 136903762043093) (lf 69826438225983) (lf 10201194520))))) (node (node (node (node (node (lf 548869) (lf 10201366552) (lf 548869) (lf 548869)) (lf 62126769446929) (lf 136903762043081) (lf 14093884496544365527102)) (node (node (lf 14026940553) (lf 117660227125306) (lf 14026940553) (lf 14026940553)) (lf 35738356211743) (lf 52232909938719) (lf 3391779)) (node (node (lf 981886983952629915) (lf 16107823216) (lf 981886983952629915) (lf 981886983952629915)) (lf 1630279) (lf 13208364209916567142438) (lf 3375445)) (node (lf 8265006124671624773776) (lf 647239) (lf 140203773452463) (lf 3424633))) (node (node (node (lf 319495) (lf 117658213859356) (lf 319495) (lf 319495)) (lf 31339772796951) (lf 9150593986187843141784) (lf 3424517)) (node (node (lf 46731190542357) (lf 12885721152) (lf 46731190542357) (lf 46731190542357)) (lf 140200686117047) (lf 53332690051105) (lf 3359031)) (node (node (lf 1302559) (lf 14362116182) (lf 1302559) (lf 1302559)) (lf 12101532530700077006856) (lf 132506789404873) (lf 3211615)) (node (lf 1368201) (lf 101553310987325458780586000) (lf 1085498367919587536) (lf 10201653272))) (node (node (node (lf 13490135177) (lf 14227767340) (lf 13490135177) (lf 13490135177)) (lf 66524279136281) (lf 51133398294557) (lf 3260687)) (node (node (lf 87421443301523) (lf 15435874371) (lf 87421443301523) (lf 87421443301523)) (lf 11806208975238511067168) (lf 123709622460577) (lf 3440961)) (node (node (lf 12819095703) (lf 17046683748) (lf 12819095703) (lf 12819095703)) (lf 745539) (lf 130857723322538) (lf 3506533)) (node (lf 59926672416811) (lf 6107619411) (lf 2039991) (lf 1695879))) (node (node (node (lf 1302673) (lf 116560447045686) (lf 1302673) (lf 1302673)) (lf 12953542813) (lf 123709890863261) (lf 3424537)) (node (node (lf 10330428900450345582600) (lf 126457259802696) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 46734412161093) (lf 1603340847951945826) (lf 3457353)) (node (lf 53330676293657) (lf 7315529805) (lf 62129856929895) (lf 3309935)) (node (lf 7449600047) (lf 52232641470487) (lf 16712007896) (lf 2064519)))) (node (node (node (node (lf 1204359) (lf 16912678936) (lf 1204359) (lf 1204359)) (lf 132504104607919) (lf 136904298930389) (lf 3162371)) (node (node (lf 7674638256168252833928) (lf 131953878499386) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 34638576148527) (lf 105785658223678075989245982) (lf 3227943)) (node (node (lf 15944730714125) (lf 2064591) (lf 15944730714125) (lf 15944730714125)) (lf 98531217821735768159698950) (lf 1908841) (lf 3490133)) (node (lf 3422904355) (lf 1695943) (lf 62129856946225) (lf 3539321))) (node (node (node (lf 1368199) (lf 131951865233436) (lf 1368199) (lf 1368199)) (lf 30239992635415) (lf 8255152219) (lf 3514795)) (node (node (lf 10182981044251920580612) (lf 16913006656) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 140200551866543) (lf 12986944728738600452128) (lf 3506487)) (node (node (lf 6375612447) (lf 16913186902) (lf 6375612447) (lf 6375612447)) (lf 128106595131529) (lf 136905372803273) (lf 3342687)) (node (lf 1908913) (lf 123709085556937) (lf 1085498367650955440) (lf 1105964))) (node (node (node (lf 42334217805837) (lf 15435874348) (lf 42334217805837) (lf 42334217805837)) (lf 1531963) (lf 51132995575837) (lf 3490065)) (node (node (lf 118208171548823) (lf 16643981379) (lf 118208171548823) (lf 118208171548823)) (lf 11806208975238511067168) (lf 1013431976714698912) (lf 3547567)) (node (node (lf 18144022470681) (lf 139653412798566) (lf 18144022470681) (lf 18144022470681)) (lf 1679555) (lf 59930565189677) (lf 3424615)) (node (lf 11068532859376786292748) (lf 46734814781461) (lf 1892567) (lf 14362402902))) (node (node (node (lf 1433759) (lf 126456051843126) (lf 1433759) (lf 1433759)) (lf 16980074653) (lf 139103053717661) (lf 3195163)) (node (node (lf 118757994471574) (lf 139651399532616) (lf 118757994471574) (lf 118757994471574)) (lf 46734143692805) (lf 1603340847951945796) (lf 3244363)) (node (lf 106113677910169) (lf 7315628109) (lf 69826438324327) (lf 3441009)) (node (lf 12819226795) (lf 1540282755446358038) (lf 8255266875) (lf 10200907800)))) (node (node (node (node (lf 1409359877) (lf 102265050841116) (lf 1409359877) (lf 1409359877)) (lf 132504104607889) (lf 136903762026649) (lf 3227907)) (node (node (lf 1812127763) (lf 12885450816) (lf 1812127763) (lf 1812127763)) (lf 69823216705567) (lf 140202833862871) (lf 3195179)) (node (node (lf 51129237020685) (lf 123159530176596) (lf 51129237020685) (lf 51129237020685)) (lf 8486466157489704943750) (lf 66528037642343) (lf 3424599)) (node (lf 56628540203047) (lf 53331750395977) (lf 111225344864161882050265136) (lf 3359103))) (node (node (node (lf 40133315338245) (lf 12214255660) (lf 40133315338245) (lf 40133315338245)) (lf 11437233557518980268054) (lf 6376087579) (lf 3178761)) (node (node (lf 30238650343447) (lf 14227767363) (lf 30238650343447) (lf 30238650343447)) (lf 7084410014100092207262) (lf 123710025212113) (lf 3359035)) (node (node (lf 6375596055) (lf 131956428636256) (lf 6375596055) (lf 6375596055)) (lf 8560226109437932765320) (lf 1925227) (lf 3490145)) (node (lf 32438747504683) (lf 132505178546321) (lf 1007667) (lf 12483354682))) (node (node (node (lf 253969) (lf 17046683692) (lf 253969) (lf 253969)) (lf 67623924883483) (lf 139103322218715) (lf 3326229)) (node (node (lf 18143619768341) (lf 17046683715) (lf 18143619768341) (lf 18143619768341)) (lf 106115624206496) (lf 7181475939) (lf 3211591)) (node (node (lf 53330676293663) (lf 16913465464) (lf 53330676293663) (lf 53330676293663)) (lf 1925327) (lf 13429720636300764741676) (lf 3178857)) (node (lf 1433647) (lf 12544200348022960848916) (lf 2039929) (lf 1106020))) (node (node (node (lf 2214731789) (lf 139650191573046) (lf 2214731789) (lf 2214731789)) (lf 2072733) (lf 1826911) (lf 3440925)) (node (node (lf 1269787) (lf 14362992726) (lf 1269787) (lf 1269787)) (lf 55530505150469) (lf 61029942616135) (lf 3457357)) (node (lf 106113677893785) (lf 15906513101) (lf 110621361578709332567638062) (lf 3359091)) (node (lf 8781505959783715651750) (lf 999917878962077846) (lf 2089087) (lf 10201096216)))) (node (node (node (node (lf 9592613174099549683717) (lf 109961632350236) (lf 9592613174099549683717) (lf 9592613174099549683717)) (lf 3959840803) (lf 136903761928345) (lf 3318163)) (node (node (lf 15944596496403) (lf 13893107776) (lf 15944596496403) (lf 15944596496403)) (lf 106115691405471) (lf 9371954918371161129118) (lf 3457325)) (node (node (lf 10478164982626875768844) (lf 136353669906516) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 44535120437257) (lf 62129454227529) (lf 3359067)) (node (lf 15503581351) (lf 62128917192777) (lf 132507192107241) (lf 3473791))) (node (node (node (lf 9740205138888510980100) (lf 1597484) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 12819292311) (lf 122060556427418) (lf 3178765)) (node (node (lf 47832447049751) (lf 15033172035) (lf 47832447049751) (lf 47832447049751)) (lf 9371806279240076607646) (lf 123710025113761) (lf 3522875)) (node (node (lf 10805829783) (lf 15435874404) (lf 10805829783) (lf 10805829783)) (lf 647245) (lf 7449960491) (lf 3375461)) (node (lf 10994736881380318601250) (lf 8855446076609906966672) (lf 1666398938913718322) (lf 1597575))) (node (node (node (lf 647199) (lf 13087719478) (lf 647199) (lf 647199)) (lf 11585104751532957843482) (lf 123709890928845) (lf 3277079)) (node (node (lf 10330320810210796666888) (lf 116561655005256) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 811075) (lf 7181459491) (lf 3342663)) (node (lf 53328528777233) (lf 1053962173398220994) (lf 131957302051020) (lf 3162479)) (node (lf 7449485359) (lf 14497259716) (lf 206716307046456) (lf 16107233392))) (node (node (node (lf 3288604689) (lf 109963645616186) (lf 3288604689) (lf 3288604689)) (lf 35738356244527) (lf 69825498701911) (lf 3490079)) (node (node (lf 10404368998033204142098) (lf 1695844) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 117111747322053) (lf 61029808136231) (lf 3195219)) (node (lf 123708011454617) (lf 14832738445) (lf 140203907735783) (lf 3539315)) (node (lf 62126769446959) (lf 119311441764505) (lf 1720444884832075870) (lf 13892780056))))))
set_option maxRecDepth 524288 in
private def p2226918 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x82c5134a2d8aa614740e74a278fbe241c5134a2b945622b420f80f09457082c50687e31216289a506c41f0bcd073e2778a0d039d28a625989d993b21c221f3c3e711c927fe34885de87cf13f41f387d711fe229c4ff81b30416289e038816f01d927fe28789ff0bb61a441ec4985930a1d02512ca211081288e1f488a094430fa4423422f845e03dc0588a0b907e1ebc5094a0788961c2c3148677023d27ee3c986968d2326543c24525930a19d21f3c44b14150d863a086250eda167212bc3e9123d08be058805700b200d44fb8231045e08b4000800307ce030c1b0807b00f200dc02d8017002a00cc00380050d220b1c36186c50d8e18d431286290eee19d434d8787023e0754218853b13f60d2c30a86f10d1a18740cd86710202095c29284d5142a286c503880d0ff6200450fc413143b14d42f34a07940e283c0784a1b8a26176a50cc8b9002528561e085be8a4b28542924a17876a0cea503ca0711bd285622585dd100e2394078841f083624e2507c41f082a247a3abc5170bb51bfe3e588f300e11a46058819300ae016401a89f7046208b4000800307ce030c1b080f700f601e401b80170032005401980050eae10c44fd86150d1a066c507852514221bfc34888b50f86284e04e8012942313542a9851103aa28342744a0f8002016400280b10326015c01a89f7046208bc116800307ce030c1b08033002a006400b803700f201ec3ab843113f61854346819b00b6001c22583c114161354507853b06961bc430e86710202095c2df87770c6a1c1c1ea4a0f83aa13b4506c69d0e871e243a1487d90fa1edc0094a0b900e239430cc9330c32106c0794757823e19dc33c86290c561c2c34f81d50eae14942a986ff0d221a664c5889a8d230fa4450869912391866453817f12650d8603d8079006e00d400b8019002a00cc30c86250d8a0b1c1b046198cea1a6c08f836f03a90d861b0861903aa1a7c3158679023e1104226844f0d22282640789fd84e61fd237fc7fb0fea202c34cc5330b311a4634888b511c6237c180841107c51a461f489171142196620d817f01e518662aa836f0a4a047c33b86290e160f621f3c05700b2001400180010cb2196c32e865f0c22185430c861d0cde1a5c37f87630d221b6c0cd89fd020227ec12b81bb006a01ec03c8037002e006400a803307ce047c33b86790c5218ac385869f03aa155434c49ff8a6a250a34cc0b10d311e5e10985a88a4b1494403475787820f5a34cc80707b214922ccc2130365149647284fd92320fa620a80f087cf015c02c803513ee08b4117823100fa01ec01b805b00320054003800308820dbc22781d50d321a6c34e86350c4a18a43a587770f2e1db43c2874307d227fc2dc83cb09da0f9c301852509fa1402292c4f90bba1d5c2cc852493ff16fc26a89fe940f03c420b88ea940b107c204892c93ff23944ff88069407084c2d749ff93fe2462500c273114527fe20a83dc89fb16742bb43e980ae016401a89f7045e00dc02d8007000213f418583e90b7d27f61a480fd037d27ee376866f00b6015c0038003020227e60dd834a93ef001400180010182066432f89f58eca1a424f9c9c1059927c62ff89ef93a21cc24f6c7990ed527ae14986028d4f08d407086a70f32198a4f4c0630696190c4f3c7930dd927963e188b50025278e16589af0469278623183dc93bf103c4eec46107b9276e36587378e721cda4ecc7950e65275e4e8876a938327043cb474f8f121d3a358c6330d61275622589d382c212b24e8c7990f2d273e3a787890f3927363c48786939726c43c149c988fe12b24e3c79d0d571e2435549c58f3a270e3c4871693831e6436149bf8f2a19924dec17d00e109be13788ec93771ddc2df49b980c600fc32087910c6d192e36f862380c6188c32549998c661e3a387c62f0e1d26163ca86c492fb26b43c1426f84de15fc473857b133217042e688eb10c225f42a4898511c925f646e88b50bea09cc13b826d12fa226c40f887f11c626de12289b584fa05844d5498584e6226c26a8245130926ce39f89b18f321d2a4d7c6c3135b1e6435349ab8bbe26a616589a78f0e26963c486c69347047c08d804d01f603e44d0c00d00c6184c3c986428c2f003430c8616933f1dcc3a2499993321704475499d8c661b324cdc0b104692666137857f0bc2239a4cac7950e1125f622b846506bd09be2e085c911d6239c13785e18a262392137c8ed0b92239c2e688610b8223ac306898b113609144be85e10f0a1e1c31286290e821b1c4ca88e3113609ec46e85f505920b2c0fc81610b5a207c1ba83bb04de265e0338069056d26562a488e513271354273497d8b9a21842e088eb1316226c12285c911ce25f42a488e509aa26124c8c00d0696185c3c086ee92fb23b430688dd116a17d422b846506be25f40f7898f84c607024c6c4610be9262e13988ec93130ee410a85ae930f135428989858bb6260e3c289818c4a1d04273497f8f2a1e12351c063041219043c886a292fb15ec2a3497b8a5206840d9497990fe222c442897785da0f421adc35b002525d62dd823292e702ec1f84971817e1204143896f87de16f411a496d873625ae22684b292d3111423c84ac92cf21bc28b887092cb258c49f85171281258e28e851312912586436851d10e1257e10182c892bb1ecc3dd82450fc5) (q (ReplayFast.packedGroup 6 0x5c03c807b039e12bc406805900ae0014001800105a20b3412280c10fe2196c30a85cd0d2e204414181bf0fdd12be2e085c710221fc414484af059a1fb4365811909fb18bc33d4257895e1fb2003c1cf016201e401b801700320054019800704ae03b40bb863484af1a641f48a3907d203c412b8a071515095e32c8a5514a20462003c1cf016201f403c803700e6005c00c80150066001c53f87c3116a0b0440f81190cee18a4385825711be284c07680f1027a10440c3425794161b3447188e1080a03c2003c257016201ec03c8073002e006400a8033000e13f44fcc2770fcd13f607880ed02da0fa44fc86ff09fa14ee42f886689fb0fa429d819d03d613f40d985d1144214cc52049f982da27e40388277121d27e6204885f04ee24bc43a86cd0a761c2413d86250d8a0b32292c6250e120f52003ca650812106c01980b107d2095c0e7807d00f601e401a805b00ae005c00c8015000e000c0008525104a20a441386cd10662974384870b048a189431480c10e661a74136865b096212cc40b88130c2a10ac22481cb0dda27e2292c4090836046433a86770c4a18a4399870b14ce245c48a84b10a4a11fc122892314d317344334a679416295252bc0b101e1217e1228a5c8ff3217c00942b1855e0ac4038429f852622c214ec29d053d1b6e23f86028a7706741204257839e02c403d8079006e005c00c801500662a0c05882570d3214ec456866f84e6255a12bc0b114fa095c47581190cea18943628525059a08ac2e3886084af02c453e853b04ae046433b86290e1603c420d83d9089624e229dc3e9083e14d45228a2514ae299a156c19d055a0902292c525023106fe0e581d50a7606fa0e7c035039e29a2330c7a70ff2004a257c277101d073e01b8a8714fe02c40198037039e2a1454380ed02ee198425782450c6b09dc45744af951a02c401980f108120fa400c803700f201f40e78a85006a016c02b800700060004060865b0cbe185430e866f0db603fc21c8437095e1cc439986350c4a1c4c384874114f224541f6830d149213f2546c0b1006601cc01b807900f6073c5428a8701da05dc0bc866107d205b448b88a511f61f4c53c824500e21c244358625033a1b141208a2384f60b32330c0b100662a1c0768177006e01e403d81cf150a198452e8a22950f00cc01b807900fa02c40e78a85006a015c40f83e9104a29e438486250e661984543824515172064544c27310652a1e05880030002030432d86150cde03fc2578829083603c2542ca7d150703c453f841f150309dc4ab4a7f84ee23b253ec81d0f56208c40f8831083e14d41f48a66895f10dc21884ae8cb3206432c88288cc3198453c4a7b876a106c2694a79839e00d402b80170032000c00086cd0186196c30a866f01fe10e421883d693db0aa415580708e9727b43a54a77841a06ca53ac03114b129ce3ca867494e31524537c4410be929b631487870bb129ae1bd83790be9073e01a81cf14d31e9c3fc80f70162284a533ca591451298e20e85e694ab106c20489170d9a2492292c52505a1284626a88b989d618665318740839f29542878a110bae186416081cf006e006445c87c30a6614b43eb87df0fb61354524873f0e8218d4312874b0f0a140c2ed856b12ba17343f54a65816200cc0784a55816201f403c8037002e006401988b90f7e00c43e183e90f9628a4505841b0fa522e607b80b1006e22e452a4a638c4a1e142ec4a6184fa0b1a4c2c98509dd22e607b80b100fa01e400b801900660fa445c80f094bf26cc28248b98836284c45c8a0b118129761688a538d8e18a43c385dc944f08bc1684a1180f600dc00c801514a6289c4758a111081289e299852d0a6a250c513885294a702c401b803314ae294a52dc9b309d529662e185c5062d292e5258a2894af1efc01887c30fc60fa420f8a2894a700dc05880f714a6295645a8a1294a702c407b8a0d11a2284a528c70b0f1219da30cc0350c322822527c4130bcd2936139880e94970cec19c82ff077d292626a851309d5291e0bf841d01e5291617082e306710a7e14f80708e8b1d143b9870c947f067451f4a118a6214ac47288e91422239a521c1eb028201c2520c91d1422246a51fc2a30481082e105819d036528961c6838f0675281e5038a308cfb18cc33e4619806e1a64058807d00f200dc00b801900661864512883a92ff25fc3a04a3d841601c2512c6591096282c5124619816201f403d807900e6005c00c80150066186251dc76d146b1e543a049ff93fe28c2330c6910bb9186630c86610a6614b451a88ab142222a251ac2731475289e4a88a1112951986330889904e62352330c0f70c32198451a802f0f7606cc51385530a3a0d842774a3b929a28444a94a39944628de1398920946b03dc5094a3384e624ea330ca13141a1f8a30cc3e90c32282c48c461f8c3e1982514c33b06720dcc1824a0b9462112c51449f78966266631487348d9b0f041ea422f8d9a26642ed41cf8066005400c801700e600d401b807900f602c407b819300ae01644fb8231045a08bc0e78a0a9463112c1ec4a2f8f2619ba0e7c1cf058e072c362869b8f2a1a6a0e7c1cf0f4e1fe450943e78b720f520e7c3e7039e1a62515c5351419073e515850f0a66073c2a988ab145b09cc4a94a2b836628ac5168a2711321eec5094a278426) (ReplayFast.packedGroup 6 0x1cf646080128e732354009472d91a2004a395c89900251c8e45e80128e3f2324009471b918a004a360c83f00250d661ac801285c70b8c009434f869e004a170c2e10025188636086208d2b1b0434a46738d8219ca32bc6c10cad18f6360863c80c71cb403147058e5a1caa36ec72d0db900363b2800c87971e041e5468f8f021a3a32ec7810cb919563c086548db31e0436c44e18f261382001c7930005184e3c986128e071e4c39146d38f261b4a329c7930ca518c63c886308d9f1e443af41918d9e064204dc6cf0135007e367801e8d431b3c35046898f121a22313c7890c4d1b963c486e48d0f1e5434346458f2a191209dc7390275190639c86408c371ce430d47018e721c6a374c7390dd11a163b986848c9f1dcc32746498ee61922041c77301051bde3b987708deb1dcc3a846e78ee61b9a2a1c7990a8510ee3cc843a8c9b1e6432645bf8efa16fa345c77f0b7d1a263bd85be8d0f1de42df45438eb2150a342c75b0a85138639e84e088771c7c21d43cb8e020f2a33fc7050795194638183ca86e31bd41b8464f8dee0dc20c8c68b0321193634281908c931a240c846458d0e064209dc67f0275026e328809a8107193404146418c9e020a031c64900c518c632080628c5b1914031401f8c62007a313c627003d186e316801e801b186c00646218c420032522ca4514952b9656f8ae49553009455446ed87161bb2559c2df156528a65228a289373008c4dc4a7585c629d256cc53315b1264e2898992806b086401a4199804e0662060c0250181066e013819a87970b741e544e185be13822bbc38b0aed0ea61c283a885fb0b6417e4575871615d2247c389091d122e1c4848a891b0e2424642fb85b20bea01fc023007d00f6011803c861f00a4187430d80520c32185c02906150e9e1c283a687570e141d543ad870a0eb2062c0250189030e01280c2940f0e445034a5985c62962024c02b00910ef61c683bc87770e341dd43bf871a0efa0d1c02f0345127e1c8849e86030b84180430385c20c0a250c391094112761c8849c862f0b8c18b431385c60c4a2c4c3930b110c5617183148c6b15ac31a4b0b878202ec1f7433986220ce2323c64700c5279e245834b8696279c39346138c26003235cc6b90f2a1e6a584c78b133e13ba35fc6cf0d7d1ade3cc86b69487022452149bb8f0a146c2ec42bb8f3226ea15cc2bb00de0ae2376c34b0aea1bb43c987608d4b27443c146838d4a1d9434147b791061eda583c04701e92c1628b85d896070c444544b018a42177a57fc489090a27a257ec3cf07a11a06340806295f712a418d83ec8d0319043c8868095f315942d44af780d2019c15f4af587220e342684af3816203ba323c7650c8d2bb6444889508fe221a572cae515d90c16170830488eb042423a4acb87822b2c2ee43cf8b720f3c2754af187820f4a577c0c901d92bb62d785b106fa15141af4aeb808e03ca574c37906ea0cca573c2a5054601c2572c2e105c60cca51ec21114790ace15982b500e12b8e389878295c301040474adf87260e342d74add8b6a0f4256dc3c107e11ede3db807095b3085456bc04503652b561e3847907d9183e3c8860f00191b563c086d495a7076c1194ad18a3a1762567c1a1159b011c0d947878f0e1e243b7463b8f0218ea565c69107a12b26190899987da1c4c370471793321c5a563c55b0be9284e29885e691b304f409f87eb11b2284a562c27d13551bce379834a935f2a944d782ca958715142d74ac187f60f7255fc45b087d2af64588abb84e6256a55cc1a7048127de4fb8786956f0f0417683d50e8a139255ac41f0a6a0ce602383389567136c26e89909563090c13e8219058e26bc5524aaf8a5e2ab620c85e6955716d41e94aa9816e02cc4d04a8585da2a12553c7eb11b2004a552c0bb04692a8e18485048cdb056c25946678f12199a319c6330cd92a861018249144d190e3218062953f0c2454ec4d50a012a6e0ac8a869533056405386a6952f26741664a9581960272549c161144d2a462ec897f13252a3e2dc84e6951b0f042ef869107a518961cf84b287cf0f9c31287850bbd1d060a281068ddf1bbc1a5470982b20b2a1f3c7090e820f9a4dfc9bf0e112a2e1e083d0950f09dc41a4a8589aa139250ac9550aa6215a3bbc4d507820f5450a87770e0d2a0e19083d1094a0fb23bbc7990eed29fe176851f09dd29f62258a6087cf0f9c2754a7988ee12aa533c2ed0d99298617683d894ab080c1684a518a36177a378c2130b6118761a5861d0de129062f180e10f1a19ae39c866a934b038416389a50ccd26f60b889bc9473009401382369443116c1f047138f321c4a505c17b04220b5a503c143011201c245ac491099120762bd85590b4d1eae14482c88e1720743d580128dd70834038469f8a6616c2107c217041e01c2308c6110dd60d2a34cc56b08fe181234bc235046602f40cb8195134119ee1d2859c8cf314e429e84e48ceb0f041f74659864601f4190463589aa140a317c5ed04b518ae2db86028c5307cc0f681b28c2b1e243854035852608d2003c24514c1000601a80070002203a257c44107c1073e0f881b2800300d4003800113f901662b58592800300d40038001101d000e376834a8003001c01a8017002a073c03c8001023209dc3f640018cf218ac34f86750c4a1b1401a8007002a))) (q (q (ReplayFast.packedGroup 6 0x2de605d8aa50b7a0fba4bcc27310f22de44bc87f317d217145ee4be98486171c42c4bdd910e22242e085c7112a2bb442c80bb05122b225ecc9b10a0107b62d885a703da1622564cb6d0d861c4c4e88a9787de16d436d497992f228ac43f497997ba2a5c4478979110a105c509497991160bb428a8b7911120f3418c87b510f622042e085c5112a2bb4443830907822b241f683970e2a2f6451a897914e22a1254bc27310f22a5c1018838952f2de4444827310f22fa443f839f0b86223428c85c10b8e171444a8859110e15ac144859b13ae1a6239dca970e751d2e3a5859a97d309cc43c8b79111228ac2e287f3110e059c2e388590b82170c1218895111a0a2416789c10d312f9e2a9859497cb26541e94be388fe12a23a5c74b0a012f7e28087530e9e1c043ce83ed0b6a2e6a5e7c9950e292de65e78b79110a103c2f34b7996f22f762e1888c96f317144438b790a922f7420c887f111614545ef4bdd8bce2f3e5bc85490a1e17144438bdd110a222c295888d179e2f7e26a83c117be0bb42208be189ca1d163a283d097bf0c241e084d505da2adc272873f0e8e1c4c37483f107da0c841918477072a0364264841d0fe52f765bc840f08c20f6c1bd853506012de65bc898d11092f6e0a184a097b31c344cf86e70e0e26c438984d5061213941f685010cb214e42b98afe97af0d9c4f44bd5937e03825bccb790be92f4613b881696f30f3444584410b8a221c1e08b7917a214d45e9c3c1079a25e25e8c52b111a1c344cf850f09aa13ac1768bcf8a6a21fa5bcc5c5110e179c2e385c3083a106442c888d0fe621fc4bc80bb06122de4383477588960e7c0b08774979b0fbc58b80e09797056c0704bc98e021d4a3bac4b30eea16725e3cbb705a12f161ee837906012f0e5358300978302c423b877c977f10541ef4bbd850e2eee0ab82ca97730b342ce8bb78dee1b225cacaa5172a2c2a375c2150dd52ed62e2892e976717b44494bb185da13541848ab70d9a1c1c38689b10dce14042c68320975f080c42a4bad85ca0cd25d5c0bb01c12ea636c86ee974f0ed419e4ba58b6e18025d1c3c7079226425d0c6ef090e18b24d0c0b9016a26825cfc21b043a184a5cec5bd07d92e6e23f85fe97330f6459b82e713d12e5e27285b907a12e5638086ae93e327c425449c781f2053c08d42918526086458989c715490a3e148828f0c592d1e07e8b4697271a943014b91825604dc2564129850204a416544d9843e13643434b8f84420f143434129825209725c6c56f0a012dc610c80b716e12e2e37784d90c2d2e2614986008ae315c43004b878fd2235c4f44b858fba232c4f44b8385ba0b641e84a3994721ec25c0c3850716164a5bfc8fd11861f544f44b7d934e0b225bdc1591541159e2b3850096f31c4c1f84b77843208d25bac1630c592dce2da85ef0be22d4c3794b71852208d25b7c90f00221ce25b6c16705951dc6479877096d723042ad88aa9193250447f855b11912da61da84ce96cf0a6c14c864296cb057c2594b6382c20b2a5a8cb5316a12d860ef860096bf110c2564023804a008c0724b5d84e609dc40c4b5b88fa12b25acc36506c60f62409c27710251dce37986110c421b4410f877305f92d5e1c2838909612d561cd844909512d4e1e9836b07a92d4630e872508a11c865a486310c8e1c84394848b07821b341e9836b08a12d3e1e180fd088e2d2421d4b4d9692122a5a5c2dd05b20f525a4c3c308560f4a5a3c3c3088611ec21d4b358bda04dc59a4b45825a04bc3014b438bda120c59a4b418bda0a542b68600967f0be430949f58d121e7221bc5ed04fa086416586c3135a1adc4e88035046618bc12e8b3b0c06180405980b703ca062421b80ff033627d43384b3d8506180a59dc283161d2ce62b585fe966f0f0c22183d2966b0a5c3014b3381ee11dc21f4b3193ae1652597c2830e11230644f88c0965b17042e3887696570a2c146862c96530ea430886f8964f06ec4f44b25864613ac591ca350dc52c863a484ea963f17b414186da963b059c0ac882896372194008875a9633265458a4b178e26198a51dca3b0b291dd639b8774962b029c22583d2962717b436d4b1184ee20b2587c5ed14312c362ff89c507d929d622184490de529662f682830592270450c4a4b87420e5c3264a198ad6180246ac62d0db20c32468c4d50a09193623d848313d113760dc84dd0c99233642288510ab61f2a464c0110e3523161e283d29183004439548bd886e03fa44cc55314fd20fe03187670ae91fe605880348fa70e6c4f447cb80221b023e3c01110f91efe008870a8f3306ec376479580221cb23c9c1b71341192e1c3864b061d1e46101859c8f13170c2e289288c83012c1d086408f0322fc47c87d113411dfe064810301da0ab402080708efb0fdc2e783148ef70df41bd83e08ef3135c15d477389b20aea081c0c7020602723b8c0110eb11d9617083e08ebf0e3c53a40138fbe004a39ec7d30e791ce63f387388e5b1f8c396475b8f661fe2395c7bb0e551d663e58a188e471f3c391471f8fb61c7a38dc7d70e351b063d786c086bf1f1c1af42e380620b8a3a8c38f14b10c5e1c7831686270e3c1894315871e0c52187c387061d0c361c3830c86170e1c185430f85b60c3a186c2db06190c2e16d830a86bf1efc1af401180220d7a009c8cd0025) (ReplayFast.packedGroup 6 0x3f466384e90cb22f5c1904cc785d20bc44c84cc589aa14541768c27198732842754cc18f761ecc12187a6997f227c3ff824310c932ce29881f30b8e17142e185e70b82101c0938cb3100e1fec408880310121fd43f8851509aa0c2414485050e9a1d4c3a78a350e021e7465c8805081e200465ec2ed09d532e623f86db0b6a0fb2659cc99195231dc65783091976145426a8cb30a0a32943a687530e9e103c51a86e90e021e746538ad508fe0fb41f985b505ba009406e80bb09d6139c192886310b620dc174854f074232344f44cb386120bb428a84d5196532d60b38c95193532ce28280db8e9a1d4c4ca87010d9a036c56d4cb18b8614c42e0840719660e546584cb38b6232cc2d74cb18a62179c6588403081e07cc20385c7196a32646548ca5195e32e465dc8a7048621b265cc2ed0612145426a8b2317ea152457c4cb58ff620044038803101232d417683090a2a13542b28b23196f15242d44cb58ff62004403880310120bb4184851509aa2fd2658c5310b82101c2e38c6c83e714c42e084070426179c2e185c703e631b665885a90b5e0ddc1dd806918d932c665985b1196216241a983bb18db021c6364cb38a8a1624658c069009218a20f9c21303e606cc024806913120ee42c485450b6107ce10981f3098e0b5c0f881a2995f22a4121886e995b086426a819503721414322874c99570fc438085be9953228c1218868994f21ac12188a4994b219c12188a0994703741f94ca18e021d1a5dcc167073e2ee264fc0a717612f2618480bb1792140264ec2730fcd2f165e283de993721d412188ae9933226c1218860992f145426a82ed0e8613aa649c1890331323614585730c01101e2e28a011006101c29a85c11022203c5568c7510092f960b0844b17c931d613987f504ee325462fc1610fd928062e38c5f140231d42e08aba98eb17044584a4f8a6a2ab2500cc5f140231d41398535149e228263ac535149e2482500c5c50a6a280463a8aad127531d61e685f7094631d2643c2931625280629a8c5f190e179c2e284191402323413988a4990f171429a886910ea179c64784130832219c435815b1925317e1218c5f0b8e287c4334c5f98be321c12185350b8e2ab44354c8784862cb42e38c86992b09b44bc8b1f050627ca643c47f02ce090c6438874992711fc6434c918bda2c7c4fac21913e9321e643844b191f09dc40a4c8d88fe2c2c38a89950782322e58a8b5c991314d42e085e70832170c2e388b112aa084c64581b315b20cc42d785b10a8a162403781f51911322e0f981a3076e01bc0f88c8985ae09c40c24c87895a1cc43998713132a19d406d8af0990b16ac641c33719030dec1824c7f9142080c4234c7d9152080c4274c7b914e080c4264c7985f226e263bc8b1048621da634c7310e2619d2203c5350bce101c20c841318d2170463b8c79048631ec45188a5114222c440c83c1017611fc1f78b190e2931ee63485350bce104c20c84070b82171c1398c7498f331dc63485350bce104c20c84070b8e2cb4433886910d6205431fc3c108fe112c0ad863e98ef31a429a85e70826106420385c10b8e09dc63ac95b125e248449d8875078211fc1218b0b115e1c544ca8b1518e709c44194c6998d217044084b6796ce190c241860298d7135428884e698d3171c29a87f10bce104c4008419100a101c401880f18d2170c4048c6b18e317b4637c26d12f12f965f284ac98db068c0d94c6b88fe0f0436d879b0f421c0433a82270d0e13544034c69858627f2115c47f0e26274433a822b0db507ce2d885af03e6319e2a2858898cb0864149823a98c70c141994c6184061fba62fc5c70b8a21a4121880287af0b7416c83d698bb09b41398891050622b262dc5cd0ba6256462cc47f1259315e1fc89dc98ab0c6c27547bf90461efa5efc74514fd2c36184847f17be16cc2dc8b0c972709142ee82891725314e485855b0ab21e52628c3d50b721392627c44508f612b25c5c4d717153136222847b0951312e17683e69893183c36882fa827f03d409f80f0988f077425984ad010204e43164c458d1e18b2621c0c701d931061da85ae80f301f403c84b0987f14cc2d74c3d8a662b924e5c78314a1141e4e58506987707e40d94c398c66039261bc9c116d919a64cf8668986b0c241f94c338e4e1232618c441181d30be17283da985b18cc3d14c2b8b7a0fc2614c60313de12b2613c0bb06122b6a598cb310c0130963cd8a3509c9308e05080a90c25308650c856b1661307e4e88a18964713945918320983b15ac4474c1b8e9a30664ca83d0981315ac6044c17829a03b238bc7170951305637a870c98270f1c242856b06122c32608c28b051a27a2607c2e507c130362b6856913d1302e0c9850697cb2f943994c099432273c283497992f2224a603c09301812bee39b8afb07a11c5e38b83ec980b14442b58a9c8c6b144431a4a9f8ad62a7a601c2450bb5300617284e4944705345114bc997920fca5ffc39f09612a5e50c85b30a011aae35786ab0e021e7454b49d993b612c231fcb1513b212b2028c6310c7e01425fec44905ce2d545fdc9d907a12fbe2f48bee97f30f041f64bf78c5608ca5fac3210a0226c43704bf3816203ca5f8c56b143218142f4864c97df17ac4f44bed8f362fae51a84ea97d316e42804bdd88b60f723e9c3a50fa5)) (q (ReplayFast.packedGroup 6 0x2b7c46e87ff017631d266fc8451216171447b891310ca0d342f2856b0f0627444d6889f051218042db85b30726298c3ff8cbf15490e4e1a68845121617942b587831362143c29a83930a01244e42285c71215220e2e38864908b1e3c4ce834d19ae227c489886519be220c4228ce384063382489c90f122609b444149138f0627441278ce30b9a244a671c883113e0d3459d85d112053386122827d0591337e136890e99ab33541a64cdd85ca0cda66dc5690d090e961d28b6499b3091c5524cd784e6243a66ac51d11fd26ce50089b31121334e28e8c0299a30c241f64ccb8b6a2ce24f9c9f3161d2f961e0847f17c92b7e20e8ade920f02c41f94393861223721a6c393071a0d344838ccb0b4d333e52982c899970d34483838d0726332a666c27d16c5332e0d785ac999305a4311432b87c20f741958300998f0bb45244ca9843232a265ac2ed1612177a57ac46109912b7e0bf8af494bf28d44484a2589aa0c2452f889086ab011c512434d920e0d340d4835486af09240ac8a5c86ab069456f434d86ae0d341aa85608ac709241644355920e0d541ab88c904da220c139889f0ac6240c2a48cb51216330e2898a9099831e1465dca35132532d61a6835506ae09dc3df85e50a62171c56f88650b8a07e447b8cb30ffe311c47d8161192932ce0ac8ab08ac714a42b143618a3e0e7c1b04c99927e32644994a3b947631aa4b9c3c112e532c64bf8a48995f12143014ca9852608ca462c0a1118928ee2b58a3a994b16bc1bb85a8993f144c2ec4c8985da314262dc57b0c1931260318766818b191c32f80c48d031a040b54c47883a284a609c45b0be92e6602080ec886f090c21b477f801e1dfa2b1c38f072614322aec55d06a6158a3b9c2d90ee50f5e1eb8b988e430e243904c0d96ae311a564c47f15912ec65158c88974f0b646634a4b8712292a5d1c38b18191f4e1c287d2934300944d04ba187122e8257fc38915fd2d3e2f88b4e8c9b0e243264a45944a29125c3c511193d2e1616c8c48968f17ac6094b2d85ba2e8a58cc51917612a7e4888b86950b24145c2464182be190246cc08511b128062888a9e937f17c45a344dd843e1372448c5151509036e06a80da8c9700a432547cb8b8e316a3e3c8450f951e5644187c68ea3242c3ca431780620c5a18ac03106291b7e4bc889083df07bc0fa85468acf106c5d3430b87860f1431086df0de60c2c2b345e5994a17042f289230b8a24c43a880d50b86253c59689bf140223bc6628946937f170458c88b10bca248c2e289310ea22cb42e1894f078209c441a8947198a23bc527893d179626fc58a4ca58b822c6445887510bca248c053827110692c665968751048617042f289230b8a24c405d83c10b86253c4a38cc511de14d45418835014e05640708aad0cca2c6449e4a8384ee256a345caa50d621a2a3a8c5c11022179449185c51262170c4a78a830ea214d46524c6d89aa0f0418482ed0a0a305660a83d48ea332a42e08811150617943f5875118d932a62e088111506171449885e51246170c4a78ca591de251c532c3090782135428a82ed09d61cfc3a387130dd20fc45328322950717042e1894f0b8a24c4408841f11de0c2420e893d0bca248c1e0894709aa145417684eb0e7e1d1c38986e90e1e2a0a651c53518db011c5144c198e7e13aa50ecc190dc5179650e826b0b8222542e08a1d18da0c646518811178a103c49e827110ae22c40b385e49947105c5e24c6d8b822874477841307ba11bc4ad48d991b2061a5e5c0bb179528762e08835194624f44ad827304da215c458889502c228742f2c5c10b8a24c459685c30b8e1794209841710222ac40fc820318da255250eca1d1789328e2e0840f07ba11844ad4c9991ca2f5c4934c7789aa14542734c758a320c245f4c71313622fa41f84c2f85da0f52600c54918012fb62a981fd0b291d3e3a7879d161d0c4e0188312809301a4024820a94b713545f640db83e617042038c9918ee296c2e18caf1976036c6538bd70b8a32a206dc5190ad617146548a9f06121d4c374870101b6329463a840f185e0c2426a851917ea0c8c1ca80dd07e611dc2648c7588c2326a06dc2ed01b52f5e28c856b16192a8e0538a7c94b721c412188aa93332054121881891a3145446845438376150a38bc3a102d212ca34ec3a1096113a628a84d515450896116850483e707cc29885c1080e179c65881f90b8e170c2e28cbf19821bac0938cb3004e08943fd8811100620243fa87f10cc2201c1848289032e08b40ca851509aa13a434e840f1002330c56d469d9006201463a880e89d302443fb87fd05ca0bb417888010c26103c321880507c20e8423f816908821c5c2da8c28844b14c42e285c30bce32646548c77195e32ec112885b106e13a41768ca5081e328a274c5c3195e32ec26a85150b8a32a41848a5b0a0215bc34e855509d21d243a386a10dd207541b483208d3b14c442d885d10c6170c6578cbb0a2a17146548309004e179c2b28573133206645eb81890d3a07342a485a710ea17d42608ca3996a329a5ebc6e5138619641918aff1945266634686930006018c24283c713321962112c4d50a2a0c2401382430176065c0ca82250452225c44e872b01223314652840f194e11fc1f98bc90e3a1c5438c856f0d7e28d437388af04da2d744bc85ed04ba) (ReplayFast.packedGroup 6 0x22841e0804708fe088c06a80ed029a07ac40c844b095a1cc4399873509ee1c4c4ca89cd0cea0f4c2ee81350146092c060861f0d6907ae02380ed15ce09ac0b689d903d609ec60e423d914622b444d851b061229b42ec87830e2626c445383ed11a216d40c9889f0c05040e2e88103016200b406880c90e5a08f420a89d30e461d6423f86750e26270c39887830f3a27542ec882d19ce144c68849d384ee1c8c3ac847f0cea1c4c3c185d9129a144c4a2423d88421c8c68c8cf708fe17644e987370f19040e2e8810304792a0662e8956847b08f45078a0508fe2a0441889d50e62274458f86df0caf09b44ab423d929623ac2e9892d08fe0c24396809d01ee255c1368c5d0dbe2c4c2f687a30f421afc3808b9d04b9040e2e885d302061054023823d123624a423f8d0f0bb2143c59c888d03d62c7c32b882c847b011c20a85d10ba60c5c11e847f122a344c57682831a1207ac41381610896343414185ed0f061e3c3c689d1133a1cdc59d8601059a12cc495856503f20e546424d1384da24ba686c5d90a26249a11ec047082a343c2ec850f0a2634440f5823d1056246467a865793de275211ec657110e343439841eb95ce03b40b689d9047a07aa688c26d1289343e3c1878d13a21cdc6878d110cae339c58f89d51109344613b8ce49a1f09ac136892119f71e3439b89d51065195e48a89d5104d040e2e985d101aa10841e68d1919ee33ec081838908f611fc45d88e110921c8c4938827012202740b080f70bb21e3c3c2867d146a292463b82e505d20bc42a783e10de6110432b80af023533ee49485d90f06274458f8d14967309b44a641038ba234642ec85d30f061c4c4d889d10206344413d82830482221c43f888b032613a2081c5d30f061c4c16d878d0e6e1e1451a89d10842174468c8cf704da343c13d828d051623dc12089d303521dfc081814d030e022c5ab8365095a01cc2208d1307c233ec172830117de29241a9877b167207b44a04d0f93a21c4c4768d0f125d33de13b826b19ee176268cc5e111ce148449f45e18a36178268bc26d110934564a6826d1119237638989b107da16d42dc860311ba1412536c51b14d9344e1b28b570f9a209c5f78623189e17fc2b786f293a71d94385844113a5344630185ed10fe221c687c30919712b9e0208ae69a1b27446824d0b8cea2b8c2ee4d098a1e17643c189d10a66307423f8aed167624aa4ecc8f713b209020f5c2bd03d606ca60ec50f0a6617643c189d10c0618142f68c1c89ef1cc439a871313a227341f6860509ee1762683c1c709cd34162f68b3c8e8b1354176874509d529b6536879c9a0717743528ce69a030e5c2544cff9062105c41242dd925a105c48a42db85b60b7445d847f07d933f64168309103d33ee012802907e533e635285dc808700ac0214cf78f0627446724cf5963e222a679c521114d1a760af869c99e305440ae862c8dbb1b743494cef851a2eea676c47f17f123561c388d499d7274438982db197222ea674c02500522b6c3e64ba98f1a1cdc3c189d10e2611fc36d8cb9159612a42f485eb061a0d8c5d44ce7904e2c7c40b4ce5925e2c7c4494afd93a22c7a530c2ed146a265457e8a6099bf055c2564cd781921cb25fdc47f078220cc476894502c2112c1768bfb095933562a988990e921d1c4ce86a10e1e0b340ea811307a932fe23f8b13138a19d257dc3c10f361e844ca870115f531065b189c193822c7a616c3230cb200f260dc17b02de01c25e1c0cb01e12e1e008866096d70a140ff82c895eb004438d4ae782ea03b256fc5a7011b02342d44aad84f6159423b860c8087010c0384a43990216aa51ec5331881244e235891293db27b44a0852111d127b6291851d11c90e361e68355071927660ce8070937b0044391491380221cf2487c35f00220b82485c0110e3d240e1db8ae491ff15fc29385a691f722ac2ac8b6a91ef00b4017824091e7245c234882491bb064c44fc27b0481220e2a485f490cb11ac460484582ce276416548238e5e123a1a6c34d14791bae1a686ea80230d34008477f869a1dfa3ffc34d15cd1aae1a68a4285670d3415942b1869a0ac2236c34d13d9083e1a6820e88bb0d344de429d869a0a72038c34d00e10e4e22d846b0ea10e465e183da810f021c04681b2871f14bc2f34365895a0d94258438d924220cc236845d16dd0d56237845b08d61efa1a6c34d12160e4c66a85d8869b243c1c68391071e23ec1a688f3081e2bd21a6c5c3120623dc1c788fb0d560d342f2856b06aa1ffc66b889f155a171c46e8865197e0c2428c8289184e1c7438c86b10dea2a942dd85008d570d543ff890f069a14d447f88dd170e09dc4114355921e17941a6838d072210741aa85c309922374481844108c20c2447f88f3180a0bb41e08c1a871f0e3c489469988fe1aaa1c7c8f719ae227c2f2834d071e0e345eb88dd0a6a0d543ff840702ce211447984130676171c019886501760a240728c2d0d3121161a685e519ae227c47b8bd711ba0d543ff888308fe0a2458589c50d310d5629a841f06a90e4e422890b0726244e2e1890287272114485839311ef171447b4393908a242c2f2834d15be23ec48988650ad61e0c4e8871308fe2e6c5eb85b311ba0e4c2f38a0d08261ffc58588f295bf244c432834d108a242c2f2856b0f06171447b8cdf149e)))) (q (q (ReplayFast.packedGroup 6 0x1adc4e889cd0e6e237c654862f0c0618042f18c4f03ca06ec27c85230dda292c4b544ed9a5e13b44568b5d04da112c43c8add052617b421088a3008e11fc65f8c290162305a56ec40911362d7422588a714c314842ec8a610f09276e29085d88d7b148453044ed9a5e0a244ed824510a609dc4188161089609b436f85ed09da316461444ed84da1b7c10c85ed04ee20c4225816105121024475894305da13b22dfc70f0b7d13f60dd8a4a89db1cb4065809d01ee097435d86bd0d6e18543a184fd0d860f4408e82cd0b720724276473b84061cec31249db9a5e0a2456e842106322d9c502847f04ee20c45b189db13a92d9e14485dd0f1e267451c827716c6209a51cc5dd0f06274438989ad051211fc51c8ced0c0a18ac27f823295bb34bc14480d50812087448487e111d609dc418844b16c61b0c36286cb135a27444ca873713aa1c5c241894305da0f442de85b504662b7411a421d87ca0a2406a8277043a2bce2ee8783135a0a2401a826d1a7e058440b421d84da34fc0b08817043a129c579421d851217743c189d11a8226b468f878d0e6e1e144ca8b831722351404982330b7a086c10e83d107a600745b34d458f1a1cdc3c7899d02d21c5c16782011081024e6a0809307a616d456ecd310c02197c0f286468127350404980c30cb6197c3298647015a079400e8adc96cf188400686130cbe030c02e805717222d9c2f48a749a830e2c1c486049a5f040c42d88671a8209b4647897911b2351450988711a5e351e10188369a5f112c0b082cd0d8627444df8b431a5d35162058c7108fe21a21b0c55304060d8444c4d418206216c43387b31a8209b464788d910b2058422585ed185211dc23f88691a871d6c3bec0cb01e2011c3be4d41820620dc081887310b621743d88c8f02c2112c13688d910b217b4614847f10d21024430886d0a420bb42ec87830f1e1e143c689d1133a28d439b8601059a19e425981fb149534fe4d485dc9a7b19740614d3b862614325e0cbc10c0534e652488a89a6f11fc12282890bba2e4c3c1878d0b6e16d42f485eb135a1c4c4e88737046625c41f686050962079427f8d358fa615d43768769073a188a699c26d0dbd31c6225816118e230a250ec51f05da28741904bfd8c0a180c2b685b517fa2fba698c3c1078a030a697c5ed10ba1ec416686c30d96274439b8601168215a43e984b29a5b15643b84d2b971613aa694c1db03be2e941194bb397662e4a693c65b0185349603e84b29227116c489411182220f42691c2931a4321e413688ae9993055c6644add95ba180268fc025004e08e268ec2f315960dbc2774d1b8022279246ec07f11b92ea62b281930a1928e61f285dd0f061c4c4e88ceb19da1b6c1c3830d0bd217ac5d486d70892000a41fcb930c5618142f48a39071620fa68ac84d05da2102579c5ed17252366144828310b1040e0818caf0e3e248c2e3871f020625645418d1b008e23644778d150a3617643c187130ba624c41848af315b5346e38f81031a1d34562e8894e9a1f33f45534cf7840629725d6c39517591c7e2e3871e995f307467e8cca8e3f174438f88ad114a22a4657804711362e742e988a2995f1c7c0818a5799fa1caa38fc10314ae30742e8871e983b011c5e2471f94ae0104081871f01920274077813d0242061a38fc5d3008e00cc67b872d195e1c8c38f847f0a262bb460e4cf7927224d448b88e3124a24cc289830905da176419186e78dce1e2a657ccaf127d295e0818cfd1996174452b4ccb81e200b417083de94af040c67e8ccb0ba61cf418b8a290a1e33f4687872d19fa17643ac87830e2611fc52b4ccb820633f439e85d31a2a11fc665894b127e246c473852119ed332e6578ccb0a2614544754ccb99fa332c60ec47f11d6237c2ec87830f1a274439b8b1f13aa21fc1358c1c9a2b174c687ccfd0e4534364168d0984ee253267ec0c901e133de2ec87830e26295e52b8674999729943ac4caf9286249c5ce88e4990b332c1f74aed8a360c245764c1d903e33f428d81ea982b00ac0784b9d8a362e72573c53315cd2e76184847f15db17640f5878293a7274c4274907904a33f467641eb8e26241c0f54ae7876e0cea4e9c84910822f5c428486588b621921b2c36512d227a246ec08109611d061ca84b28d1311ec5af461f8d121aea081c5c702050da626a85151979040e081836901922a9a1b4c10312b217444a785d3127a187c20a8923008e0c64498891111ae03b40a68a83106a112c5538857128e027428980f7027a17640c3878f0f0a1e34039867d146a1cdc08e8993096625a41b485530a9e2ca235ac26d12b5187e4ac8931127a244446b88ef0a360c2442b894709aa17643c187850e2626c451a8ad509d21404275899303ca0ba42a9854f000613de3b085768207171c081436d87820bb460a8a008207040c1b680c90e790db608185d1114a13dc2048925082a245c1e0893906321f4447c89350e7a212c49980910a2617643c1878513a228d44c98a4906da153c17c893b04da22242f68283195e1dca27bc939126a238c28d85d3124a1084184873d126602742ec87830f0a26c451a88d11492064c172893b048209dc1368a210e81092e16582c900fe07ec340423d8c261a340cc41eb93a22372081c10303d6032439541eb820622b42e888a90ba6228c23f823d082a) (q (ReplayFast.packedGroup 6 0x9142ee87830f1e1e144d689d1133a127c1f283c10842011c144826d111217b410c8ca9006a18043438193016213ec0768935029a14b461d82ce893f020c452810305ba09b444442dd90d609142ee878f133a1e0c4e886b7135a0a243e888f901aa17b410c8ca9006a180459a81e504ee20a4165825d19e203ec69e408385ba22bc04182dd0206216c5ae826d10f220ec14982190c42127c5ee83dd1146110423588c10a6e11fc2f687b9112e227458987a30f4230a435f8737029a054c0af825d0c5e12a407a80fd036e011c4f48397113518862f687b9112e22741ff84151146226c23f8b130f461e8435f873704ba18bc34e80f901fa06dc0dd836513d2043468045418c4219fa16ec08302060b742a08aeb15f7105c5158bc495e7049407a4aeb90ea234c3f2890d12ae24bc23f8d3702c220cc1358bb28a830ffc1ef83dd14ea0de40928473087a2baa16ec08302060b7427ec4170b86284c3af84fd178913e62f68b6318821b0c4948c1f12550b76041810305ba1504144849f04da2bcc1228909119e1f8413b892d10621b7c23f81610bda086458f88530f461e844ce86bf0e6e0b34317825d040207ec27c4af3810609b416e849f02061504144827715e62bec4968c410dbd2bee14480c295e7340c418449f87ba116c53a849f15d71df456ecc1d19951df6007877c893f050c24f4ab5848a34fa53acc1d01e915061368c8f11b221640b085ed0a8221a43e9c47f185211041ee454187ba110413688590bda323c0b088d90f661f4c61442dd81060f3408183ff082a150414482dd08fe29d40b08ab5048a242446787e111d609b442986df0bda086458f8c290f461e842268445133a1afc39b82cd04ba18bc34e81fb01f22c9a55ac1610512310416586c3135a27446758d1f1a8234dc6994a758206020c1ff84150a820f3413b8cff048a09b468142dd85ba23841228277104e058416586c7139a178c29089268a8321cc434886104da216417acb1f05ea1e7227ec417008e14d455a833b05fe13f2253c30107b5024e02385350a81020e04980831241024e04188af0126129c339c535008e107c2a0c75f1451129e0498083094e171449783c108fe23b448688d305122b744bc8ce50bda086465f8c910f462bec05e80bf0d7e112c221862f04ba150407f867314e92b761358bfa894f040c43a40938106040c45780d512ae21d412282891a7e0584419826b11262ecc10c84a70125087623b821c953b03c44f8c0cb0e711f4e23b8d4285eb27342ec852110d9020e69782f511420a2404187d3142624742e1891b04ee09b4412897918fe05844f947d3851223c445b87c90816245423f827704da20944bc884702c217b410c8b1f192a1e8c3d0820103f61afc39b862f04ba13e60dd80f906c90bd60418d2f09f2227444b87b9153a284c45585c3115209b45ae856b10f220ec2f68293043228643d1879b0f421afc4ca87370c5e09740db81b9037603e407d80fd0fa6112c4f884b302be042c326862d07b20bd430b4a9d89f2020c697840b083e228c44d847f04da2d7443c844b1a462bec5894907808e14d455a833b06e613f61df80690346021a27ccd2f0512020c27c816109fa284c2e185c518e209b423f8979109224ac494820313e51e4610186bb8aa6308227ec28902c2112c205841f18e209b423f897910921f3445d88e10bda08643c48927192e1aec39a879d0c5e12cc64684fc89f334bc144808309f2284c2e1879104ee209c417882d04da204c1018bd712f2325440f8cbf029a011c5f947918b8a020a27cc40b083e09dc136882719ce1e8438085c3120d13b628f8553073e1e421cec5c5104d020e04188a11a5e247c122828904ee2094061ca5316c5020e2768d2f010622b45ae826d089621e42f68293018611fc65f8b13185202c457d814d15d6226a061c26d10f220ec5ae88a301861e0c2ec8cf3073a226a1ebc2f30aaa193a1cec0470a1e229c51485131605030e4518219052617b43dc8897113a03544d686b713a226fc12e862f1686180407d81b7037206ec1ce87330e6a26544e685d907ae3194061865b0c26000c05582f514610f5e27c85cf11510e7607d8b4311460a4c2f6844b0f72225c44e80d507ae3194061865b0cbe000c323839d16c90f5e30187bb0f72225c44e819307ae226c02385cf115228644558533036626ee09f86ea87af112c52584b302be042c03183d70d2626544dd819a907f144c54e408389da34bc081808312ba091413b883104da20fc36f496b97861cb241fc5ed089605841448c2908ee11fc496821d8efa1cb2041c28901aa09dc136821d1212233c3f088310dbe214c0b085ed043231045b186c30d9226b435b89d1137e00d412e862f168603ec0db81b90376030c32d865f0006184c323804f073a00041008082843b09b413b82891a7e2bcc0a68161016203cc68180470439024e14485dd0f0627444d68d1f0f1a1cdc3c289950f1e267441f8a3912d62d8c049483f907e0b64565483f8bba1e0c4e889ad051211fc41f8bf6812708cc04982349473120c66f483f851217743c189d11a8226b468f871308fe34dc51c897119da18140b4830903ca2ff441f496b82d20b3c04084b289db34bc27688a10f9222dc48f8289048a09dc1368825110a211c0b085ed043231045b189150d861b1c3658409135a) (ReplayFast.packedGroup 6 0x1e0c3c7878513a226744ca8601191a180c2b78b6115fe2e3622782f307a12d860ae8b608d6713c418b894511da144c20d80470bb2285c3c18c1f12a5197e2f68d32849b268c12685d30183146c2ec878313621c4c1118ce90d662bb418480c10b6617e62fc85008183122424283090782146c2ec87830e260fc44e88d410f1a1ba43c28a350c0232342b783090a36331c461871b0122197c0604b6184020b32359c51b0bb21e1451a8b60849b171c1118957049a09dc35988310ba624b45b3c94305da145426a8909119e0f0418484eb0e8a1cfc227844713622e34001465f8cb6197c001864705ce196250bc533142d2d96475841b008e33f43964b61998e249a5a8c3c119a127be4f78b478ba2202244cc5d90f0a28d444c49ef900e006c2e3880d13de202c4d1880f16061fec1da85330a2617643c189d1168e15242d3856504da18042f687f2968f330c4064b2799ba13924f7c80d0fde145c403820313dd2c5e17684ee9607144c508c2ed1421136e184856b0a322d1c2cd85950a020d9c1d184db13d12aae28a8c6c8a0f2bb428d83090bfa141c2ec49a38512268c46c826d10e9268e141801b152e09ec47b8283055a21f40648241034e06744d142ad91ee09b41568738952f1fcc136880e93df154c51d42ad8192090415681a713471174076410188720f14080431f84da215200dc5f705820c7c00d893a93332c7416548c582c6190a33bc1fb0402190c4d186130cee1854462457193de2ffa1b0c28910e90c7e2fb82c10036020c18f8361101e15c44bc828316da1b0c4e885c519c915c62fb82c10036020c18f8361101e09ac41985710bee0b0400d831f0512171c43a4361880e07cc4768953128a0d8442a40c5804a0312312c9c50c550c7e00d8625063d1f2e3a0880e8c4b18943a0c24912ad1896041880e863f020c00d831f05120a0c4ab8875112617742e9892f08fe09ac67d431f901e059c69f895685d71d042d6401b952e006c175831f120e18942e38ca68c4b029c0ac85c710d60b2c36386670b8a189239dc0bb13491c1624587050d2518965d58924863f006c13b882881c72b6c58b80e285d7006c54b8939049217743c7899d04ee09b44148b2f1111040e5a88aaa80372a5c041816704da0bac4bc85ed05061cec053844b18520e2423d847f063e036c31281030036174c495462583e6101c2e188511082213c31289ef14310c7e22580a705060c7a39dc2770e76171c4cc473b84ee09b44bc828302ce0b2c36189d10b8a339a175c26d04ee2a5c0b382eb08961cec121824910e6317436f85ed0f9630a239dc27704da0bac0538571050623645f286898ba6221a2b8c44b014e0c7e0b3831e85d7059c418881704920a0c69f41038bda059c225857104061cec16686c30d8a1b1c36589d114e6265433387371682047c1ec82eb009a012c16c81031372009406f431f96c61a24365873702ce15c418f46898d8e1b2c33387371a4a039a2b8c483147230a4399899515550c7e25986890d861b1436389d1132a199c0118d4101ce0f645558b5905b20c7c08185708c7b2d84351457187521bec37c80030c6217a42b8401b8896029c0b3858b03e60b2c36286c70d9629cc4ca86670e6e047c1ec801b0c792bae51880e7003218f254bc083152e2bac4068907100a07cc13b840710161fb43fd816108961cec3f74aeb952e020c40282450fe209b43f982770bda0a0c3f68161089630a423f85d310052a5e0418805152e241c13b87ed18e2171423f8802952f020c406808311f2020c402827718be34fa483c28318dd23e6141826d0fe522fe63082c88fa3078c281475f8ad21bba31ec3d90966039c03e8b59063e0ea401f863d0df9040e30081030c051a7603c80e48233072408c462187860f1407f44fd94e61386025811885d711241cd84b28207120c5d140838106256c04185e50106040c43b88b1127a2564117c24504ee09b441a8895038b09f4061418d8402217a041c0831276020c081818d038a13f449c41c58206020c435826d11120864452818d051209140e28c1d01ea03c40a680b113c50716122827704da212c414888905120ffc20a89250626238c0e2893505d624dc6718523045d0bae2f685290bba1e0c4d689d119522ea430041c5848a08642f682890fa222fc47c851b0bc61e0c3c789ad0d6e27444ce8ca9006a18bc12e8129191a180416482cb032a02c405e853f038a03f40858201029a03b43c089e900660bac00f449f8ad626c44e88a96831b020c452810310d60a2424f818d14261d7c49b85c3126a241c471851904da222449985ed0f22212a0c6c083122e2294081886b051224e4122826d1112063431080470bba1e0c3c789ad133a32a416482dd832630ea0c6c86b04da222410c85ed048a0a2445f88f90bba1e0c3c289ad13a228d416e8ca9172618041f283c1032612142b281e506261a1c27d818d0a7a24d40cd850d0d1a143c0018d1d09c11886287852d0a66300c49a89370f06274459d449f81062294081886b093e102c20f892504da222413b88291266238c48b83c10bda086434e8621044b0c2428a84d50d0e32ac3a682248d3b08642f689170782238c14487d1117e23e449982ed0b8624d4184851509aa19fe3bb8687195602ac35486e3017e196434b46218b8624d224fc083122e2294081886b1272))) (q (q (ReplayFast.packedGroup 6 0x24e3f8809310c11eae00d85c70612258c3d5880b083a29923d5c28905da145426a821d0ad6127c5fa86c30e7e1eac2c8889092c721c42b58963106d231e401892b0ad6231c4f9c96310911cee4a2801b0e76311c4078bb50b86171c557894d10ea331447648c582aa23124ddc5c3109d1cee4a989bb043a1cec4a289f312f215ac59d85110f3e1bdc2fc885493e7170c4a6473b84d617142e38855125e20cc43a820302b2029c144873a937726ec00d40938832024a4e7ca35197926ee1e689bb0832024c40749bb8b86254c4a688ed128a15ac42a89638a32258a4c4c6b1154925ae50c89cf14012406244862c8ed718b44d6868f154a08e410d819a8e8304bc340445d82aa2dd21d1c25b049b06240cd421d80360b04009824904860874439824d074623ac22e819d84ee20c40ac85d104ee20c40538a81076a14cc32f80d50bee0f340ce8ad90ba60c5c2c78337006606b42d785b10a9615942f9806f03ea27640c180b116d2037c23b866313a2181a0cec19d034a152a2c7ca6b0609152e2d785b10ab2162222ec21d00260924121887312a21b0412488530406250c1fac5530a2228ea1d1c013049208741218873049a250c13b88310ba2029c176894b0cb6135427587470ba61c3c533892c8073013401c801f16410ae614189f2849b004c3a0821d8582004c2e380da83ef0bb426a8bea838711942fa411183e6202a009c9a3002608743b589010a9609143f088cf0582257400d83cd1286297c13b883104da1b7c42985ed043204445f3841b0a5a011c0e181b30e5a28a44b581f9060e0e8c07880f517fe075c10680b10aa20f044a886c30d8a154c38982bb0d3607541fa84d7009e012c57f41c3808e106c0cf845d01e904462a5824514be09b42fb82c10572257400d824d17ee14a4088872d0746067c2c0820d03ee16a42ac81c28747117407a80ef0082031c03841118036297c1268bf70a9609144a182ed063209b436f82190bda09dc41882c112ba10141898a6307821cb41d185650c021e8c3cd86bf132a09740888a66874714a44c4850d033e069c22e8c4300e1093618c854b048a297c13686df043217b442982771062250c3f088cf0036147c1018553166215941268399059a053439680f501de06c40d380cb1a750e662f68b310d861b2435b89d10dee0974301859d01fa04cc1d1839917450936176840514c60f041268a7e8aa3053422e82cd033e30ea2a5c54b17ee14a4160895d00360f34436855117ce106c02383b50ace32044dd85b08aa321cc42e88630f62148417685d90f0a297c6478bfb0b9e298a2a5cc0917ce162c1e6887310ba218c3d8801b10da258452f826d191e21642f68c2114c62b4460f87830f1e152c2a889d1133a18043018b410b1e2bfc0ae82cc9843011c296841b062228a260fc5ed07822b443c187850d6e27444ca8a350c02180c6038569090a0bcc17c8773044203ec12e4c0990e6217443187b109e2297c1368c8f10b221b429185d90f0627442f6860116821e343748785146a26543c7899d0d6e0bb45fd8c070b1e16341668321168a05743254c0789ca31442dd85b902220972480c5c304391dae3f882450b86203210ec013134624043b5821d175b21bc122894a843b2eb45fb801b0bee0f3410e8a5b17cd2fde4a8824510e1296e0238533076a159c640830506a607b210ec2c112ba006c52f8bf7048a250c32d865f04da1b7c10c8c0717fa298c52d821d0c05296e1768a5a980f10145318bfd878208925fbc873160621b25d6ca5f17ee09144a1851117592fde2b5858b10e621b44b0826d10b22c3c3cf86f70bf220da5f3c861048a23aa5d6c8530406154c32f8c2094c724b4122886894bf255c4fac24510e91dae48080131346006c623841d079a1dac04988e711d21dac00d85c513df10741e68317118e0f04651886111da23945f284d50bda27d458748c791c214d4531476b8036311c16085c50ed60f044638949127e147c176894d04ee20b44278c7d0aa6093427748c7918e006c623841d14ca2502463c01b083a231c2f6897914ca3442463c51906122864463879f10da1bd450049638bf2154c52f876c8ed7311c2eb892b125214644b1876b125e27441368b0f0dbd258e495856b124e17e442449018026268c3f88809048a20340f9840710161fec28c85c510060c2446385ed152d231e50c8c090f4208b43808ada8fb3010407a45f984062f9a0f5c5b3136217e40f5465b929614544a14525891212141e0800315fe196c32c8c070a4a1b8a009c9ef00262ff4066c5d10582006c5e185d30fb2240446388e7062e24a420d8047142e24fc4b189490bb21e143c58995146a1bdc4a68277105a213c63e8bf70aa62eb42ce40438836117407780f5019a010a5ffc5c312592ff65e185d30ba21f6448088c7127e24a44a682ed0a4209dc2ec882d0f0a2fee4ca8a3517ef0f0436683d10156028c22784471a552f0e2e386c18ba2252a126c7490e8e267438782cd07aa04541e8401393de268c2e3824d00362d9427885d3062e2ecc2f68bc317ca106c0238cfd142e25942ec8785146a1c6c36080130aa6264a5f9c54913252f96136887e978723b420d804719fa1ce25d9c4f100360c5c35982771756106c0238cfd142e25942ec878313a228640094bab91661f0447288e1103e210428983c10bb2) (ReplayFast.packedGroup 6 0x5440fd862300c61cbc3b486930a4a1e8c35886bf0745149630086030aea0d2429f853d091618bc1e0861e86cf08644d686b713a232a4317860103ca14fc1d185750d2a1da2103c093003607fc4a8826d0dbe086413b88310cbe24243f0880d043a17dc1e684f114b6250c47584d503ee145417686c50d521e6c1658035191a2d14678865d1a620aec60c41318126031409886df06ce081c45f88530ba6024c4a585ed101a088c00d892d16ca196c2928603138a2d42292c09312860bb418483c10bda242446787e10912195c36186c50d6e1c4c4e88995146a301c56d8c8d07a20dbc2a785248caf024c48487e1043a0b245b081fb16ce190a1b3c4f11785081e04989568263024c32b40c581262a0204bc131012e03120ffc73b06ce07fc12485dd0f1e26745b4820713e6136e4af8812840f2da40ff8367049217743c7899d02b22cbc52a883883ff1cec04988bf040e13c40ff83e509b6024c439801b09460a241b3824316d21b7c10c85ed0e121b0c4d686b713a22dc412e8b410c0603f438283a28cef18ec01f42078e76024c45f84db012607fc1f2887312962424467867f040d0d2e1218a98840f0d9c05381590ad6006c2518289048619dc16780b70d861b144e88995143218142da85e90bd62d345a9834a83ff136c049887312121f8439d892d0e8213c445f836701760f04144824302b2029c33b87ab179a081c0ff866309121daa3a0c093125a1cec26d809310e60d9c12180bb0512252c2b586c10cc61eac45f46c1935a27445d28aa489b7024c39d82771062087426d86b98ba624b226dc3670e76024c26d88530406056433b82cf0d8626c44e886c10ad618141f58c051285136e1418d3286db09b446c43678b1608743c484db06ce1b1c4e685dd012622fa1b3cb6909b60db400d84a30b160d9c10e895f05920b2c42188390f5a20dc10381ff043217b434086b90e811ab636389cd19a6201a095c12b168a16dc11a44db843a1ab452984db16d2162c1b3821d05920b2c5b582031072136c356858b06ce08744d28a3b8f0617724d2c9ad0d6e274468f8d4119e21a3c59d83a3843217b41d18ca889b71ab41b6858b06ce087426d878f133a351c16446ad96d20db42c583670126087443986df0fc2233c48482190bda1ab436186c5135a1adc4e88a73195200d412d825d16822cec3008189012e14fc07e819b0d1a1a3c4fd8613000633c40de804d089e02ac08f44db86da162c26d47419a8220e43d685ed0e8122fe13b88308d731ae4094436d8b1626941b686c30d8e27444e68a3b0dbe2cec5e1436d86da162c4d28367043a0b240fc86ad14c608742ed878313a2080c41c8b3b0ba2213a356c58b043a0d9c16482030d591d0630182cb059201fc3a0436d86da162c1b388be96d3162c4d2430b87820c2a01cc0a500712b9e0238ae68e8b14543a24b318a4232d219cc52d06710d965ab836483ef14540fb46979a3e1a5a01cc2f100712c861c58d3495cf32bc51444f9850613e216fc2df1715289628a8a2495b30a0c620433988120ce246ac02911a92b3e0228ae694d705ec5cc491388c2244a531c50f12ca2b3c4f64a3b843a17721b6c09306da203245fc21d012620342ed878f133a22fa1b3c3670f1226944f9c28317a12696136878886cf0a24141878906ce166e136885889b708744b085da86cf2694146828b05061e2410e801b094609b4440887b0f6a174c2e88839110e223410185dd0a2e289c3c1878b02ba26c437b86310df215ac26d85950b360d9c1d349bb8aa6261a4d2c789012631724bcc20702ba0b42463c5b5118d258e5cf8234918f2d4c5f747ab82b2029c070478992a61cee39d809312ae08742ee878f133a2ebc164473b8126255c10e82830512224c43a85d10bba25343c585170dee17444a6856b063e17e44a246ad8126214a345ca1909aa309233fc20310a50db628e8806820717a42f585b50205024e10e801b079a1cec04985c3127e19fc4a08c470b8e201c2e2886d124e0c5c05d836d11ca309c38e86b10d1519fe049873b043a0b041368c7b14b225e21b6c5310f55024e00d873b043a024c33f836d0b8e311c2e18789101221bc13b80bb105a05640538bd514cd19fe2e18a4f11cd0db61b6801a8cef056405389a486db0b0452785c30b8a252449488e70b8e0f04176886f051209dc4dd8c7d19aa20b2049c01b0e760874049836d0b8a19dc356867e8f5710641da83338b1e0cca356c5c71426106443082770176207c0ac80a701c2198c4d6868b806a31ba33bc2ed0a2a171c26a821d0d5a0f04136897911b217b434588630f622174647883702b2029c01c8ab71556299c3bb85490e22062c2fa899d0cfa110416389c70ced1a2e10c868a8d5b09dc17685150b8a171c26a821d11ea22ec4348849051209b44bc821903ee1aa43328235046606540cb882702b2029c01c80e700762aa21b6c5c5043a006c2e3836d0cfe293c43088e9051215ac28888c70b6e2a943d586ac918f0a24300879f0f571bdc2fc88408cff293c470436d8b8e19fc6628871191e029c1b6467f925615ac4f9409389aa006c39d821d0b8e293c2e28093188e1e943fb87fd0fe2200c3fd826d11f209dc1e0851505da0c244bc87ed0bda086433f40938036293c2e383cd118e1eac049828912c527be2a4889092c713c43fd89ef11d1)) (q (ReplayFast.packedGroup 6 0x24b423f858b018a05641b08909119e0c6462e826d05721b7c0fc82010bda2c7c61487a10f3e110422684450e6e12c41f083a9065a1bec4bd80031296135c2a781bb0ade1a121b2c0931272254433f80c502b21ae415cc3610126317413682cd13821b7a088c09306c2067401d840d057204444a842b986c203140ac80930cfe09b436f82b917850676049891f06c2067445f809310e603140ac809303fe254401d801b076a0d8414482430cbe09b436f885304320e741b28b95125a0f541cc82c70d8627443038565086f14cc2d343d598a617cc45a439d88020d2c05d892c833b024c48f801b0126067448f4365876a056423b836509921b142f982c7073307e434f4365932a29cc25180a71212233c23b84c90882119422b8af1138e046c08f875101fa013c29b89e6833b024c0ff895100760d8406282c103390d860498956863f02ec23f8436861f0f6c17fc2ff121d024e2e2809283ef15ac2fc4093812600ec06280d5080e0c3c13682770dbe07dc1cc8915073a104c50985c309f107de06281f7061e09dc58e826d0dbe171c049803b01aa101c492891710d6212c2098ab11426080c49b430f83ee00ec06280d5080e24ec2e388750e5e2ed2103c5110d1507de10389df040e07dc01d84190582278413c41f784d620cc0628159063e00ec5578953018a07dc10182d10d86171c2e285c306c221d4497894d0ad61b02103c03b018a081c36f8aaf0b8e1dac04988470b8624741018a591235081e136871e83ef00ec06280d5080d025e2f680f9090618ac12e403b861e1d0413b883110a609b436f8c5d018a23ac01d893902ce0d9448487e1119e250c26d8b630d861b1c36486cb0dca1bdc39b8c4f09da174c43985ed13a2180430189ad06ce32a401a8515191a13fc2b7819501661aea01dc30f0e8209dc418885304da1b7c62e836509b6315c06287090d8e199c36289950d86274435b830f128605642f6836507ca23ac48487e1119e247c17680a70f56039c1ea803b0b7a0f1412d825d03ee2cd410381b7012d136e1b2830f018a090c2e9887287330a0c4e94365861e250c47580c5125a1f844678741073224e40b38a8104da09dc36f885310622c7c56c87a30f42090c4ce87010e6e21cc5b082cd03f62f0c23f851506122c341f9856f01720d9221bc699154a18945bc43998e82136c1cc846107c22b1c1804399886e1b7c1878951061e0a0c47589430a3e1d043f088cf018a09dc42988310406154c0ac82cd07321b142dd898089b710dc36f82830e820c3c4a188eb018a24b448f821d04ee20c40538a670e222674384443784da1d02187c5c5018a1d044c489df120e0354160830f03e6171c2e1826d0dbe136c470843711c5136e26d875f05222b64647475f8bda23d445d87cd124e21a44948849043214545b686c30d8e26b435b89d10dca32a401a862f191a180c3008195016606ec23d84ff0d77292c5d3832089b72494435893506121cec361827713310c3e06287411312277c187826d0dbe24dc2e3876a861f1d044c489df120e031413686df061e23844718b1f02ce1e8c4ce884104060b3221bc0db05222182187c9df06260b044b580db0d7613c426d843715b20c3c493443782ce10dc647430f873e059c2f68ad90e1223d445d87cd10d2211436186cb134a11ec4e88737061e18044b686d90ebd136e29582c101b6249443587050d861c2426d496b8ba21aee2f68c9912d6147c2a982030d762ee449a49a58432147c1cf85ed0e121b0c3638845135a1adc4e886e508f632a401a862f0c020c8405981890ad22e9a4c4c9070e8203142e285c3134a024c48a891b06122624121873b0d8609dc384882493bb237c0ff88e8926f24ac49b8ad904ee20ba4e9cc37163d271610c8aa4934b024c46f4907920e1d024c4c5c710cd25ae4e9884a8e831d044ab495f8c621be41d5473b817626b4389873a8ed70b0406d47418e3e0ff43a0476993a226b42f68bc100691d0647689450e3e0314160892f0b8e21d464d836101761d04564893a8e83103c50985c312a625341848c0512d61d542db89888e7730ac552472f851202ec56443fd87fa2f1238fc09312411c1605d89ad0d822ea411c465b8ad61464280465788c2293c1c845718d6e26c44e8825b09d23234649411197ba314c4c640c5818a17dc16081110ae2247c041841113ba255a2b8c11115f615c21b0c36d06c115c606281110cb617dc16088670512020c62385c3123a246448d8511124209b436f884718fe17b435d41118cb60314400880d0fe20a2408885c31012203c509827704da202c3f687f30bda15c440285c509f2200c20386568ae3293c2e288070ff625ac4014111881e0ff4209880510061fec23f880f04ee1fb40b0826d0fe62b6458f85710221196e06285f70582196c2e3891f195e104438f465b8b8e203232bcbd70ff50ab62e987cc83d703143c4801b043a203c15684f10ba60c5c49785dd0f06189c476851b061207aa313c41b0a662b9a156c2ad11260a0c30f42ad8036187c13d82ac8c3f174c0608bb2805300a40138504840f086431781b9036e1b0c36389ad006a0e8c34686930c26018c055804d05f2000431341319a620aea062c093018a04c44398957040e024c00d81ff04da1b7c10c885304ee20c432f89090fc2128c10e853d86ce1b0c5b082cb0592) (ReplayFast.packedGroup 6 0xb2c168802301ce2d2c440828d051623642e885d31116223444380cd0a262fea066c07b198e31e2060c1030e42180a021c0130086209413b80131241010e009880100860ae44238919124203040b5891d0bee09b444285ed019a219c0da88df0a660e74361836709e2296a0dac2190bda05ac01d85210bb61e0c3c787850d6e0d9c4ce8a350c5e0b24098c1c718ed033644285ed02d6247401d87c911e2088c2e989150ba2246c18b85130c4e176c46f87830f1e03344e8899d02622bb20b5c03b0a3a080c08acb7d0bb503063e488f10076091443385d3108e245413688850bda174448d8317022a247406086270f061e3c46f89d1133a03343018131991a2d843478900822b00ec2898790819b27444d88c8d0ae213a410f8198818300ec122886713b6237c20d804719fa1d62009c0430572128c01d8013018203344368131022a2132098c0cd109a033415c80430076004c40380c110da25140ff894111fa1f5425185f704da222c19684f10262296c52888e4826308642f680130f061e3c4d689d1133a0b2416581fb02a233c432e80351952180427d8130819b03340da80430076004c15c84a30412177400981ff0f061e3c4d689d1133a347c6a082c9059601fc0b5812b0b6e2b4c3404209819a06d4021803b00260ae425181158bba1e0c4d689d11a3e35043c1878f135a27444ce82cb0256092a066c1b5008600ec00981ff019a17743c1878f135a27444ce8364819b0d8410481b50086030406680130572128c08a82ad07320eb21cec3b508360e721ccc03b0bee296c5298533076a106c023833b00620b242a881f907310eb600988db0f822f94196c1ff0bda086429e42ad821200ec28985db0f1e267416482cb16c207e40fd814d02a20cb401d85130bb61e0c4e88d41135a347c3c28a3509e222cc18a82ad0c062eac23b840507ee1fe45f241158076004c0ff85210bb62df43c1878f0f0a1e344d689d1133a265451a86e91a3e350408a439d85920b2c0fc814d073329ec22b8ae486c307fc42880430182033400982b909460d844ee8047083600ec2ee878f133a0b2c0a680f486c307fc48287dd0076004c29085db16fa1e3c3c2878d133a265451a86e9022b0b2c08a8360841306d402180c1019a004c15c8789041200ec00984a30bba1e3c4ce801305961f944868783135a2744095824b10a905ae03f8601168a077c0b542098076082428785130a420e64529803a87330b240fc894d11da106c1da8047142e06cc2b3850914850826104885486cb350468f82c9059605740a88d290d45082601d85db0f0a234c3c189d11a8226b468f8a350f1e26740ff8b6105920b2c0fd81510c8e018c32187290ece0ab41048600855b16cc5f782f30aaa1392104c8d313a2128c3018477041215d41a484d70cf2122c17c83c1173e0aea104ccc711da1acc20d877d0e7106d602180c1019a004c15c81b503d7323c43a41b5807621d413688590bda06d467c8600836b07fc438803b0aca06d4287852110c20ed402385a71902159a0dac87504da21642f6883703fe21c442e87b110c600ec25185f70bb61e0c3c7878513a2267451a8b6105920b2c0ef81510c8e018c32187290ece06d42ba85250cf2088410f8b3e836b13c46638a5b10c103363f8803b002607fc40785dd0f0a28d43c7899d0f061adc13687f30fde17b410c83670c5e13542898d07059103062fb803b057207ac06681ff1282010c2e985d1127e296c06088e4819b07ac0da803b0026010c15c85dd0412033401d82770ba6174441683170182189c40f40cd8f1a1ba43c7899d0f0627443c2801305920b2c0fc814d055a0334196ca7b08360ed422b8c3c819b00ec5f285ed0c3e0332156c03b0a42350451a8995002607fc2518115055a0d842e9832c86c305440ae82ed0a42331c0fd8cf10c9618ec1908c2d12be02ac5ac411585da299c08a8aca865b0bb46a0883d17f62122104c04300760ae400981b503d617743c189d11a821e144ca878f133a1e2c00981ff094609dc417885116c20b2416585d303f608242e88948841305440ff87dd0c621be401d88cb0182187c1d688c717de044c08a83d683d706d402182b9100e07fc405803b002609b43f985ed03d6176c3c1878f0f0a27444ce8a350c020b242b281f90ba220246638a3d0ff507ae2898b4682d70824341816a836b07ac2e8894c833b003c33040438506067468b819d06da0674141827b05720cb401d801304ee09b434488170bba1e144ca8a35008606d44454043807617743c7899d0f061c4c13681ff111e23dc2e985f7076a106c1b0846508ae1e542ac804300de15f425085ad09a207e40a682d086c3106c0ff826d111e0ed4264847717f20c1c31341b58f6a22040da887f17a60bb4533844f088e028c05582df09d50cb647c819c857317dc1608083003620020dac5130a421744473419d93462482088cbd90f0503161198235032e065455440938a2207da01dc093022221cc14480c5048606741b0826d0dbe17b410c803b072611842f9893916da1b0c35b89d10c5e18040da85650a8d00ee049811110e60314121819d00760ae449c872f158224b215cc03b033a10341ee411181260d8445f809312860444049885306ca024c49c80c502b20ae41b0819d0126317413686df0bda174c3e9892c8573024c0ce803b07f6))))) (q (q (q (ReplayFast.packedGroup 6 0xf3433988a71136187c20e85c50b86228c53288a88c430f043a2461f8b82020a2ffc47f07e516ce061803a8afb029c5e545718076248c00a881083c30a5412d81e10c01137e1a8835d0abd0e761a8826b86ba15820eec3ef07da02fc46a418d8bfe18140ee8bee82470634091839d183a09aa1cec41712ad048e2e685d714be1ce40918415008e09ae57983dc8247175c13585cd0a7a048c04e85dd01621e0c4d6887511260e745bb418d84ee173426f818d049209143f8418d831a203a2b3c02d18290e762e6839c8a7b17341f082e504ee09c42e489571a3217643c28a3508ba14f41228bad149221b22a8c86b048a229229ec945129a149665885dc88bb34e445343d59492222a1d6c17d1836020a1ccc3090a36141210dc38b189215da0c6c48b0436215443a893b02ce172c49780bb0fca234c486818d0bba29743c1878f03f626b4389899d0c6625c416580e501c2190c1cc801710662e7c04f82370c2606542e4894c831b058c0c6421b90ea215427d85cb091624bc05d87e5121a17743c1878f135a1c4c4ce83d5029a0564419846307320b2439d8aa5047225bc0fd821b08ee1174266868f081a0eb40cd43d5925e17743c78633133a1e0c38989ad01761f94469890d05a2039407082cb040207ec00b82870c5a190c1ea8b9f046e17244a68309032a0fc41e4861689b7086413e8cd88917173424684db09be122c418413b890203e409d448b90e6122c699815904fa141e10c89e289fb17944ab44fb802a248227ccbe90e7d137e13b84db92ae12362fb85e4891702ec2e5892c88cf086466c436183f60f52011c5df12fa336200dc8cd0ab2214200ac01b0046005412480a10b8e2562128c5210bbe1e144ca8a3504a1005600d802312b60d8454d801486cb17144ac43618036008c1b08958804717041b2802288630edc34f434b8d8a28d463540238b9a008a196c5331039008e196802302b2005600a8d3e865b008c00a887312ae172c496826d01761b7c10c834a8047008c12480d5065a170445f437786ee0ef21ebc8c90ab2250203ac141056d008e03a827700460d8441840238b9a006c03a8277102a008c13b85dd0f0626b400a8cd904ab09b410c881684a314841768c8914e20f62081cab30a0614fc32441018e52123203ac5c100e903fe4f7892681af06c404740758b9a20cc4ab826b121a1f9443a88d31126086400a85dd0f061e3c3c289ad0d6e26744ca823504662dc416582c90166035c0ed8163118a188c5178b7304ba03fc310843107a501160b38d3e802b006c2f283d7008a006c4ac824912b6122c0ac80a704da225442b827d19ee21dc4aa80150882112c49e85f5128e15241f285d1129e0c5c28984d50bbe2adc3c7878511de18cc4ca83b50a66039c366803319b9005613f824907ae0f04053810102b2006c02288d712221fa457887070e2218cc33e87ab01ce119c08f825501fa094400a8075009e040c15d448b808a006c543895a88cf0564053811a87af011400d83d70ba624c2228c3b509910f5e00d804510ee09f435a889487ab01ec4dc4045808a0d962e680a0865b17043e5416b911209f443540cd84fa21d2022c16b019a17341b28045065a09f413b83c104da22241ea8816865b0f0443585dd0f0a265458a8c8e849702ec685404586ca09dc2e480450bba1e3c319824b04fa02ec3d5828584da205a125c58b102a259c0ac832c808b006c13b84a306ca09ec022827d050a0a1c05d824b0852115c249843f01ee09b4228881711021ed441c848d02b2029c3d587290cca13f4323424b84fa092c13e827704f6070c13684510f2a11dc62d404587ca172418b85d7079a03543d9881510e2029c0e183d708ae124c21f85f50c1a16842cf8583099e132409e842500e2011464143d790e20f5c3068b1b0ab217d422084b7151a143c40e445184fa02ec58588170e3a18cc3d543d790e215ec0e18b1a86cb17342e0887304fa34ca066c16b06ca173406643d58bba1a4458a43ad861223b2066c87504fa224c05d85dd019a1e3a1cec875073309f4135889286cb255c1b0c01b0bc9033631987ab019905ae0b5827d068f172c2e688688387156c0e1434187860f4a196caa1106d0ae6419846712750ab62e98874849709b4447420984da03320b5c5cb02ab24bc1368886820304e4080413594ce2f3c5a8410393d2137c4d04101825a04d45e640c187822f32054c2490bb9028612482430ed621ca011c8350b96209a00dc03b049217743c7899d02020b2c0aa8159059201fc011878313a2040c4868785132a1adc00d84a30fca224c46985ed0c02180c0ef80c108ba231405080a90c2e28bc10f88bd04b9040601181030506224a011c24f0206008c066c26b1065008e081803b049217743c28a35132a1e3c33e8633133a056405387ab05960b4401180e7121a02c413d8289051a0a2c03d88751656191c36a8671020217442e98241129a24bc0c986cd0a0e006406682fc8203113c5a981010235040e081816b04ee1ea20b5c03b049217743c7899d04da040c4f982c903fe006c3c189d1059601fc0aa84a302d607ec6a08785132a1adc4628703018208241a0834708a22e0a104cc2317a206d610f81b90c5d03066a08b4b018105ae6a088390f5a17b431e410384da00ec12485dd0f0a28d44ca878f0c6626740ac80a7165e) (q (ReplayFast.packedGroup 6 0x23fc00943398672004a0f6c4f103d9067e0cf80128a13142400943118622004a2c0c5810025161e2c380128af315e400941a18342004a285c50b002517262e480128b9f173c00945c38b86004a294c529002514ae29580128a5b14b400945898ba2004a293c5270025068e27881a28a1b1434009457f89e2259220fc57f00250c5e278831686e713c42c4431589e20c5215ec4f10ba9093e01787de833b00843f1800f033a1a0c395419d801e0dcc39e802f00421f8c127806d00d60194018802b0c4a1f3c34e87c30a6a291420f819d080e076c3f5829105791a761b986250f9e00843f1800f0e7a00bc2e087df00421f8c3f58bd70b861f6a312c0210b8a1f8a1b9c0210fc617143e7862500421f8c207845f06a201ac24684a107b60dcc264462580421f8c0078759005a106420e819d0b33093c3e180210fc6170c312402d801e1d6401087e3049e00ac01685990f76291c52785e7033a1f0c2958625802633143eb4599801e00843f18567807614f62e08aa6857b1edc13487e6805f00840ed87eb007600bc3dd41db804217043f1402f80421f8c298802f005616620bbc2bb0f05048e123862513950086032806d00d6048c37f802102ee1ad43d3417780ca01b403586c9049e09142ee81770f9e1e0c4d684db0d7105de364802100ca01b403581230dfe0fe42e587eb006200b41fb8477049e2e4c2f686b882471b2400a87a70fce093c12285dd0f1e2674015802d001e09b443e827d182e0b2a010c5d7006200ac016800f0e7a076c34e81230eb205dc225853d05ca159c15e85d90f0a1e343d789950e6e1b043e7842115e2028c00e87d701da0534259896900420e543ef8533066d1b06007875908121f0c17687d68acf05dc084869d00d60194015802d030e03b229ec00f02461d6439e817708961a7412785d7044614f44ae80831596172c3e7453d801e048c3ac873d02ee112c15e85d90f0a265451a83d10b72159a15ec02f0056143c0d98213057905de3f3824f0446175c0bb895d001e1cac2ee878f133a01b403580650a7a0534165827d04da1eda29ec53d0d3905de007870b0d3a05dc29ec02b005a03b2091c69d03b610542eb806b00ca00ac016800f193a1cac04180ed030e14f423781228d3b1a74127819d048e17743c7899d001e01b40358065193a1cac37282ca80431e3439b8785146a1f14010855312da0b7c273469d801e1cf434e819c8d770c3436e819a8d3b059c0ad86c08acf13ac3eb416582ca1a720edc1db0f9e003c39e8567033a093c12385dd0f1a1cdc35d8031005a0fdc23b84ad02ce1b220edc6bb049e159c0ce82470bba1e3439b878f0c6626743c18713135a003c39e87bd0f8a008405d86c902ce25c407080e50966005c03e871f0472258c16781db0c851c7e127806d00d60194372c27d0d711b2664e87ba8d77093c2b3819d048e17743c78633001e1cf422086bb0f9e0f743ac857d13f21c2a360c7bb0e1609d43f346bb806200b41fb84770f062744127806d00d601942e587eb029e1ae215ec7d70a3a1f7a127c7b300da1aec12785cd00d6327415e88f68d7701ac032806d0d731edc13687e68d6b10442b346858a46176231ec1f50b1106365d1818d0b290d9e149836688a30edc03485330b5e319c218429787fe0f720e1c3c112ed004e59c829711521a1414b88a90c7a21bc446827d048a253400989350bba1e3c4ce8b631621004e446801312921ad449f401388a2152414b88a9129a004c00a898d1235004e4a684510a9224fc4c6891b0c7a21bc14b88a9048a0f34009894f0bea172c0e186c1078224a2228c297115218f4437888d129a091435c89350d76246c00a8809127e004c4a786b51292172c0e1892907821b042fa85591216124c2288b3111cd114620d84508d83110422b890b0d82177c2878521103a0ed447346c18f0a26541e882ed11ce0ed419646b5852e22a431e886f19a61e3c4ce86b48d770a5c454863d10de2534122827d0432315c49486bb10122a944d68a3a8d77118420883dc8d730a5c454863d10de2234122827d0186343235acce3109d053e2f689ea816f02dc0a780e0865f0cbc5e2466d889619b2348c2470bb918f614b86908c2b185431e458f8b1e0cd2348c5cd11521a442e3894b0492253c684882d129a09b42ee888d0d3f1e3c4ce8b2e8d23253c34889351152202434f80428d670054009469f882232ba348c94d1152171c4a586910bee128c0418809049209dc416826d111a1a6614185b28d2317344a7429784e6253204bc297012d093612285dc825309f410c8245133a1ac435f8ce1059608cc12d812903b601fc622824c8d1700cc193468592961a0e01d85e48c4b091c28d83090c490bf600e82fc8d03148428f867f8bfe22b2338c5ed0376336a333c5ed04ba18bc07c80fb0f2514be2978a0c8ccb176c4bf84e486bf0d7c00882e107b50d9624583651261197e38989d11909197614987688c9717b45c4464988ee30d22ffc5c51146192444d88ab0a62179c30f85c70b861fd40f985e5114e216c45480bb06123314450840f114a17fc38e86b1006a3482324c8ab0a62179c5578a0d082622943fa81f311422ec42e3847f10b62c2c38e88af0c6615f45ae463d8e6a2722313c61f01b61fd2312c0bb0e261cec5f48aad07e5187e457861f114217044ef80828c3f) (ReplayFast.packedGroup 6 0x195c47a8389070e1aac47883c107da1c544ca88fd0a2a236c51585c10ffa15c464546ab87ae242432b88fd0a2a287c46d43d791ea195c1eb86ab0f0617641ebc657068a0d0c19f806100be016c35c40dd91ea03741eb86ea8e0b177c35cc51316fd1ad647886b916fd0f5e1eb868312110f5e32b8389070e1c14478801507821ff41f687190e261bd43c18b05120a1c7c46d83b50d6a106c264808308ae05c41eb47058cae0e2c1c284610e0a133432e814d108617d42a48721120a145c1018bc70b251c8623084c9076a0e42382c657081a104446d87fd0a36092435589ca8cbb0914124865c81bb1c1406e891104e6227432b8389071609b4364888108c20a0c302879b14da28d446d840d0bea15241f188fd05ca135428984e48e0b0374488803b0dd709cc44e40dd8bee1bac249849b11ea037446d83d70e091aae1c483870d551c161c483870d6a1d343a98a350e022fe41f688f10b72103423085f507b6300447e43d78cae143c28b8513120a0f5c18286e1876a16c235ac657068a0d0c19f806100be016c31e869f89aa2dfa06ec49b0cae0d141a1833f00c2017c02d80dd0e321bd435a40dd870a195c28d88f5070e1a7c370832105ca0c943c1838907e61c143fe80dd14a11c7e32b834506860cfc030805f00b61ad635a8b7e8e0b23d41c4838717f21bfc478469f87121c4c4d8869f19a11bfe51083df093a1042375c9110b82242232ec863195e1ff232bc273113a19742e485891222218c1228cf90cad1b9e1e686b28dcb09dc41046dd88c20f7232ec5c312111346036819d0b0216ba1d1c41b02fe134a0c6cb810319040e005810283c30a4c1d1412d8bda0782095c12d025508f6013823c861f103418742118a6619720bdc17b0421003e034800e894711844794421894610820c2c4a30309061e251818688e7128c2394471894611c2213c4a3084d108e25184228777128c1dd449d89461272041c4d10105132e2658082899f133c04144cd899a020a264c4c90105134e269808282fb05f404141818302020a0b8c171010505ce0b9808289231244041445988b2020a22bc4570105115622a80828987130c041417f82fe020a25ec4bd01050fe61fc8082880b101404144018802020a20dc41b010512ee25d8082898b131404144c18982020a263c4c701050ee61dc8082897f12fc04143b5876a020a25cc4b9010512de25b808289331264041449b8936020a24ac4950105124e2498082892f125c04143b38766020a22fc45f010511962328082875f0ebc041446388c6020a0bcc179010511a62348082896b12d404144118822020a230c4610105107620e80828807100c041440f881e020a206c40d01051b2635988f08d3b1a743fe46c18dce0c8220cc4190105099e13386de8d730e2c1c3838509aa14541768bf48d6b135428a863c8d571c4c4d883ed0d3f16e431e469d802a23c2333ccd115c6294232ec2131599195e1448d408c7b0e1c1c585008c4b31fc48e45d58bfa12b22b3c3ff1789154651f8a6b069e0ac455c80ec8a7b079c2bb437986f20dd419e4083810624e45198683114905ae4d38cd2810728cc29e85d510d6020c452893b04da05ac2a889330e7a212c44486251052172410c80910a26177c3c18785135a28d411982351492065c0ca80b10ace05340a8815d01da1e0402382f111c5175629e8a330b9a020a29ec84b0a7a24cc28e8a33114a20142ea862584ee24ea2eacb1d15411666294850c805f0924017453d9466229449d826d0a7a21ac0b58a33114a201449d8277163a20a4425826d1112092439e893306ce24f42e485678432144c2ef87830f1e1e144d686b7133a28d411a82c7132602c40e3809d01ee09621b3c2490bda2cbc36186c706ce27342898c028a7b24ec51988a504ee20a413688890b9a2014124893d0d3e1772187c913061d127e2bc8546891706d4333446d8502054416543bf8a261722016c9b10ad6145c1848c0b00590eb6352875686bf02ec01a435b86122b6c65088908423084457043598a92261a007c00f07590d56007865c869f003c60d434d801e0d32182c00f0dd50b8600782e08567003c1ad42b1801e1ffa14ec00f0d55093e00782b2841f003c15841db801e11b20cec00f041d02a60078a0680e3003c14e406d801e01c2035c5cd0eb500c600782c100ca19842fb8083069e0d641ad803100850196007834f06b20d6c39c80a900da1d44032806a80db02a42eb806c815309242b3872c80db00ec2458aa680cb01942ee406b954e003c00a8759069e0d641ad876500d609b43ca406b801e0d6c00a875912260d5405485cd0f1e1d6c4ce8ccc80cb003c39c80150eb21e3439b878f133a0d6c03287651226059c5b689c905121c8c2e9875a80cb003c00a875908821d92018c4a30822244c1af402f94a61c22016c3090a3615ac63a80b1113e127a015c4770c0d00862c182a90c19003e010800f0a7a003c010802b0a6a2794035824f005a1cf45eb85c50e4500ae007802d0e7a093c0ed8aa700560084035819d00ca00bc1df80310b8a1c8c5eb89e506760cdc209830480d7170c010402d8042003c016841d0cc20194036806b081e1bfc20c84030b321c8a016c021001e1894391802d0cae1ce2010c0210fc513c6278863c88a313c4228445d89e21172009c7050025152e278854a8ba3))) (q (q (ReplayFast.packedGroup 6 0x1b5c36c80030ec60dbc2ce85748ed305fc16b474b88fe237233cc7ed082232ba2d5c3c106122872285c5090b550a063c087888187030c4a341c987ba0f84206830081872af40618811002a248c4ad8277106a0564136889510ae142c2f289590492144c2ef8a27130e1494017878f03f608042a7855503920b94140867d153e0f8407e84410239142e2c4850a8cb309f410c89ae8b1b0fe41ee450b92b6030c4088273116221dc1368277112a20d413e85e5005e2562117c3b515c9030e4a3822f124617944ac80c30ed223ba09bc30909aa0bb43c187850f1a1c4c4d88a350dd22d4456d84e90a02224432c8321026e079433c858d0435030e2f28959128e08bc49180470a16106c20489310782030c2898317057a2a0c2ec874b106a1e143c688b10896265451a873702c20f4425982e5072a0cdc2998a150e51030e54188350b1221dc28580c30835142e02385e512b208bc3b9852d0b1228a443b850b036607e409f80f5069a053442f88b08ee717943b980471a1e0af2061c95b0bca2564139826d1162030c44a478981ea003c0364781833e29da3b9c047081203c40658aa68ed30bb429087690f0a28d44ad876b0a9229bc1e7476b8a422c5a3b4c5e512b2276c4a347658e1a267c66343cf932a28d41e883cf07b11d064ca8a35172d14e627280ab01460b7a117c22f0bca2562117c857154e251c46b822f0e8232bc2e988b108221054498858911de144c26a830913b61e0c3c2878b0e2626c451a86f715aa13a4280899309da07942aa85390ebf000c27b422f90ee2aec458875f178a1044117895a8ebf2aec553804707d2105406383dd01ea0494007818708c2256a061c27d048a030a3a5caa70e8303242a846e588c217d2088c51b14a20c2408840d3854a034c120453b800e24842e4892304e61b9208ac1730932020a003c75b0e8214ec400874b123e24642898115049213ec3b285df02ce1e3c3c6899d0e6e0b2c13d8007072a12cc258844108ee0d662fa85a10c19001e3a5891f0a762004124811512321d7c00388df0a660d642d847658e8214ec400874b123e092427d875f022a001c46f89190a260ed437087050be609b424984c9110a10042ef89150f0626b426d8a688ebf1d0429d8801000e237c3a5891f1232144c08a81f9060a084c450824909f6289c0a6816702b20ed424d84a3099d114610a84508e831d94491453b8a761d7c3a0453b90ce045400388df0e96247c48c875f124628dc45082450ed214ec1824769808e14cc0d981a3130e160c65b475f81aa1d7a29dc213114207e40238759188617340a6853a82bb07a42a340078eb61d9c433874b123e2464423815d1002001c490415d82ba245406a80430b96248a003c24516021e3c4ce8783135a144c26a88b704ee09b4412888502b200e410c827d000e0804062476782ba174c48a415d82ba1d043b2ca370dcb1b94450475f80861d6a0aec9190e96247c433851309aa211c3af8a510f061e3c3c289ad133a28d451b88a1124209b4442815d070f0bc4275415d916e086413e8235124202fc13b8387104a057410080068ebf219c3a5891f048a1d6a3a5c5d7146e1d2c4504115822a1d6e51b88a08eaf01644eb8b0e8ea714d420c85e68e9700ec2e08922822b0454341891e8c4b13b45db82cc822b0454442826d12410b5616a80f4822b28dc48e89190a3a211c45086250e96045413e8867137616223a5c2450492219c02187418b9a248a39ecb050e77154c660473581f603f435a472f85022eea394c9930b111c7e0b9818100d91b9649086e5007624841368885050600bc02147058ab634b2379c3b506751bbe1dc80828dc314cc37046eb860a16ba1d6c3ad14311b9613b88248d93115c232803089a306040b984d08d8303ec04f811a89170bec36a838a80b7016c245412980b604a235cc05b1651040e02d810286c3016c1b046b580b62642355c05b12bd031602d80c48d47016c608469f80b61a8a34ec05b17dd0b7e02d82de8d2f016c664430b80b60c2a32ec05b17e1014602d80508caf016c596428f80b60a3a323c05b1655190e02d89e88c7b016c3b9461180b6184230ec05b0c39000e02d80028c63016c379462380b6188a316c05b0c8d15c602d864280c7016c03143d780b618c21c5c05b0ddd0e2602d862c870f016c34b438580b626e21a2c3b309a50d0e1238a8c806323040088030867f1fbc00a883a819f1004023817f01e60b5c067834c815302a426441ab8b5e06ac28640dd8766117c264405b80b6243202fc4cd0116132202dc3d704e622741c480dd00b6118436485cb1221016e1c48273113a037402d849712221b24139889d0712037402d8491071624142b8865707b61974172830f11b6146c02f430f861e01862ac85f480bf0e1c1c286c10bc5016e2b883dd07120e2c482857109920ed446d8657068a0d0c19f806100be016c35a457184e622741c480dd080a0fe434e438b8cae09cc44e834506860cfc030805f00b60e2c1c383850a2e210c101869f0e950e26375838907af03742e28908871303741c482450ba6218a1c4c3890f1a1cdc5ab81610dc90e2632b834506860cfc030805f00b61c1206ec3d71212171c43188f50cae037447e84d50c7a1d4c380857111e20f5c4848389070e0fcc05d8afb0ff915c61c4838717f103761eb890901ba) (ReplayFast.packedGroup 6 0x9f412288130e1208ac3f7407790a221342fa801b09261c8c42380770e42103442047238d4a172428985f704fe20dc12282c10f5a0cfc2e58849062e177c09b842510811b66352827f19c220da03bc6ed00ee1b643f7457580ee1fbc13f88370d4a0a4c2ba883a8db31a9413f883704e620ec13e8575805e204a03bc855109a01dc291c273107501de36c807709aa148c17285748a471a94428827f106e148c6018785146a220c272407780ee172442b45758d4a1b6413f883705820f8c2ba841080ef1a9418c8297109209fc41b80770e351b66426885506321a9413f88370a421b64139826d1076204c4db88388db3162c20883910db11c6e2088bc48e0304dc528427f84fe09cc42a45b7834214b42db402180421c7c26745638ac615da379c4d50ad63014272831b0b251b9e1fc83da8ac7079c0ef85628db3006c37245058a0214140f2819884ff215441d86d9108e09fc42086a50b9a215c2c485d30a36212437987ef04921b9a379c6a5173a08aa373c5e30f1e267437346ed84da20e2373c6a5049209b4373881284ff20ec36c884709fe09fc42a46e7965e20e22c8c4610db509fe35287ef049209b4409883902b221342c486a50a261eb42ef878f0f0a1e344ce8a350e6e29244c982e507be0f84206844116c62a4c39784b304fe02042c8869e8db710341ee46d990761b9c2e688568daf2a8c386899f06d11a9642a82730d4a20ea1c8c45b07211b4e23083908d4b214c01d85c110ad1a4e026804b0cb7086402d46078e3e0b5a2dcc45105610fb6184856b0c0e1e843cf87010dea0fb42dc865a8c6f130c16b462b8b5e16c42a284f08aff19bc2bf45b7854a0ac41a68ad68843108453244258a6610922bfc8ad007617344ac4575848a09b413b81c50afe15d428e882b109a058467b457f84da09141018c7b102620e428e89b4838b091441781c5111d15d62f1878f133a338454988168aaf124c22b84ce801f003c0c344cb876a132a0bec17d0fb115465a98b49000630ca212c04708361bca07cc0fd01f2190a12cc2590b6e097a0e3c04102fa03ca090c5d30241069e582878709d904862e68121104e09dc497412181a2228c498803b01aa010c4938caf082a104439188e102c22124064809d0a42344c2c480f70bb2221c3c1878f0f0a17b414186b7133a28d412f82cd038e264a074c9e501a2226c2f080d501d2173447780430ba632bc47080eb082217643bf878315fa21fa074c0d11136035407480430b9a23ba074c9e50192034404e80ed01e204f42088121030e173400740d1884a069c07480d1019202c4023858904820b8439189e50a360c242ec87830e262b6c1ef8758884b109406482730e7113fe20a8cae89e70ba42aa8b2289c705fc20880f488870dac2084425947e0d3c07642418b8e09021ebc94717ae25021eac05515c1090666b8550834f069c02082b104810dbe023841b01e50dae2ec86a516250c360be817100d90bf610081fb07110b6e26784cd076a1092140c40d076a134a125c83304961fb405d82470bba1e0c4d680350509092e00280d510662a2440c80430457104436e422788362c1a108c3b50b4d0776123824a800b01dc0028293051208aa03bc00505120a4c0cd4005800a091403b85ed03ba066e136827310f101de0cd8077000a091c12286db0f461e6c3ce8a6d0d6228d44e685d90a26201c28988e50a26011c2bf8919114e084420a83e903260f7c05882e518ca09941ea419b8336001412282270bb21e0c4e88c870457224c13288ae844f066c002824503ba0f0403b800508fe1b6c3cd87a10e0219d4676822709e61a1a03bc005048a01dc17e81dd86d622ba0cdc005048a0a0203bc19b00ee0014122822b0f060a0447689db1289066e002824500ee066c0ee822b04e60daa0eec005048a01dc0cd8319078211fc1f287070e621e0c2ec82fd06d61b6c3cd87a10e020b6c33a8ced044e0c3434386d70db21b4c0ee844308920e2c26b894486d717b4193c26511250bf6002824500ee0a06139819a83bb0f4c1e884a909c60d8c17e419b878211fc3dc8897115e2d74136844b107621e42f68219190e08ac61487a30e0e057c35f83d30156016a03cc047082a03d203bc077000a091c122875b1412001412285f70336229c457826d10f217b410c8c870f461e7435f89cd04ba176456889db01ee143c45580791135066e2fb826504e6251444985ed0432321c3d1879d0d7e273412e85d915a2276c07b850f12a623b403cc09d008e1054063828080ef0014122824700ee1e744e685d90e5628dc33082e10e360f7c290841513c901de643873904da21f2002c0051475018e0dd81b70c85015e13b8952800b0c7c23f83e5135a1c4c4e88d1f05b625bc36d86050c5602fc2da85eb0bd2159411985dd07da064c0f2878d060e13fc37487370a1a2c8428784a900ae0f5c03181dd0d3a18dc349836b064e00f4002819a80af11fc4e886db0bba1e3439b85eb135a347c1f2871305b618142f4896f017e18ac11981e50b6a0fb427f8b21095212c40c98565060e1434287878b0dee1ba43c786a1017a015c3a5807902be01dc193836b0dda1874308838b0b3a1c943ae845305da0bbc2ab86170312072a02bc05708fe0f942f187830f1a1e2c38989d10e6e1bdc16d86db0c0a1d2c2da85eb0bd20fb4590830d0952)) (q (ReplayFast.packedGroup 6 0x18e431d805d17420f1c66840998016080c17483ab0df21b3c37d82d903f60c2426a852113b61e0c3c289b113a228d4014850113261aac2a7805d0aee121c2f5828d0c05001e29089ab0132276c3c189b10f0a28d4099800709aa0c24280800b1326152437288750b9a030c2fe8aec82ab1cec4ed413389aa1e0c4d88029079a1acc09b40998a4228440058521063202644d5813302ae24c4141815482af0d1c13e81548267172c08c800b063204cc3b3886682670fe436982ac82330a240614099848a092408c8099024220041fc880282331fc4434856710cd02660908bc5100101762a78555000501462908386801714840d385d90f061e143c689b1146a1cdc39182d905d201440b0809903f60804005805d015e0d240c7831b0dd902be26a85210052055a02ec4d50a4217643c189b100520ba416c878d0e6e1e1451a84ad088a055a005c05102c214842ec878d0e6e002c2228b5a801714842ec878f133a014402e8b630492091404c81fb02c21c8c17882e905da0b643c687370f0a28d433e8783136213540c585010a060c6c25881330e96000c1c5868d0caa066400580af0232264a0c5c5210bb2014404c81fb02c21c8c17482d90f1a1cdc3c28a35034e062c18d84b109061d2c3af418b834e14842ec87850e460b64174809903f61e3c4ce805100ba2d8c1248245146a1e0c4e887130d6e1d2c00187610aee025c65c818902422a5a0c4c59b10e9017604c81fb00a2058429085d90f1e267439182e905b21e3439b8785146a1e0c4d881a709aa0b0c02e818919de04e4258831b0a02264c2a780030ec214f202ec5210bb21e3439b8783136213540c7847d00b9062626a85210bb21e0c4d880290e460b6404c81fb04020ba43c28a3502af1d2c321409980a2058429085d90f1e267439184d50f0626c4014878d0e6e069c16681e701322344274850306360c7423e84b10c8204e42fe87588133148426a85d90f0626c402881610f1e267416681e710be1c8c17482d900521e3439b8785146a1a840d389930a9e13ac001868d0ec2078c0c481cb0096190c35181390a7a12c402ec31b0a01014629085d90f1e267439181e500a207ec26a87831362079c0ab816700ba0bc416c8029135a141412b812103d6065c11c823301322e7c69341578a0a0b3a028c72305d20bb416c84d50a4217643c189b100521e3439b8785146a0144280831b02ae1d6c259818f08a61c943a5861c82af14842ec87230f0626c426a80510a020c6c17482d900521e3439b818b0d1e1a543b28631031e055c0b48388831f10ac259418b8a4217643c6873709aa1e0c4d880290e460b6417682e903ca0144280831b031e140c1788785146a062c15d81bf0e96000a0c7c703031e000c2f48453096612a40ab8697104506fe219842d0951062e0c58b9f0331063e21a842f095101460d385210bb21c8c17481e505e213543c189b100521e3439b878f0d4227442ea83490a0a17ec0ab81690eb6086c02889fb08f617ac30182c5050626c426a81bf0396063c0c482bb11a210b418d84a88bf71c8c29085d90f1e26740d3847d05951416122824903d6048412b447d8a4217643c687370e2e0d2426a8783136200a4323868f08fa086c2fe85fb051212b4258842d06360aec468818b0a0911f629085d90f1a1cdc3c189b109aa11f43ae84ad096210bc216831b0576062c46846478ec6191c2bb47178e2e0e84215c42b09611d962ec8785146a1d2a3aec139050e12c418d85048eb7055c0b485708eb3188c41145d5834e14842ec872305b20ba417684d50f0626c4014878d0e6e1e3c4ce85d50a9e1484548472f848a2ef22eac0030c3a1cbc3b08725040215dc2298a390c85079629085d90f0a28d40d387830e2627443c6873709aa26c4014872305b20bb417483090a022b5427481e50baa1d2e2a789928bab000c30e86310ec21c9434b857708a6175465c472f8006187431887610e4a1a5c2bb8453059a1c5c351472389aa148445c41e783ce1f420f1c1e3033113ae22285210bb21e3439b871709aa1e0c4d88785146a069c0b084b3095a1c8c16c84ea8e4715542a784d50a423154376c4d50052234428081e50c9a15dc10d876108fa000a36cc5c312ad0d561fc83548d4b17b412e81b50e69111e1e1844707a10f66176876507b1023604683ba8cf72c242ec45758c321ca2291c2050cf50f5e1eb892686ef15fc439433f84320a4c2f6825d1666053a13fc247130d006e42a801b0a4507fe0bf82268037006c42a4077850e08d200cc2fb003a0064073401b8dda1a9413f883700361b1c4e6824c80372154352827f106e091400d8ccd1025006e36c81f9058201dc220845708ca11843e38847067e1acc42b81ff109a0ddc428801b0af60ed42d6437784fe20dc13e82190d4a091466982cb0f0605344d6899b06dd07fe423827f106e1a9412286a51082213468a8521038f177c1e7878480ef01dc42b81c70d66211a0e3c1c710a21a9403b885704fe20dc13e8245058215d442082cb029a0a020e3c07710ae0b040ff88470aea21040ff86db108d01de13f88370d4a09141608723108e0cfc03b841b0bba21043c28a350bea15243b5884c80ef0b043918847067e1a9403b858b04fe20dc13e82450596053426984cd08ee125c4248d0b016217d41b781c706ed1c8e352827f106e) (ReplayFast.packedGroup 6 0x170420540418b82175c2c58241044614c4061803b0bfe14bc509821301d6170c20e83f3069e084c1e4838f00820eec1a984f1194903ae509841d042614bc29882410446106416b80eb0f0218a40e5441994261074109852f0a62090411181f50396170a03bc0bf00ed102e2eb84588483170c236852f048221b443085151426105c2058a37083221a2120c5d7048111b62eb85c10b1617fc22cc03b0185114e0908868888b13ec40744358ff6005446f441986d21d1c374873f0e260bb41848a6507822d4420e8321094a1d121e4c1a30365025604a8650871f18ac16b433597c20b94176889b0836011c11384c50669008e123802286f70f1405183d286cf171445143438c2a2bc215cc85b10ce00543f840b985f202e2032c01100ca1982126c419071d07161bd837d07b5015e4a9826d00ad04a62088a74821b1014266410b814e0d0a02bca2d1156015c08582b912a2223c0868129038a21c2094c2b912a2250402b882f0252202c12485cd0d322552094c2b912a232bc20a88e90036002c2c4410d857225444558057021624743598955038a0432085c8ab06ce247435989550b9a223c1b3891d11561acc4aa845310e20864455810b0be217bc00a880b0572254400d8057105e10d4438824504fa09345be87830f1e07ec10089ad133a08d423682cb01622a140a6836f089e23a41738aca821722ac15c89510036255402b882f0fba04a4085810d8b9a21c2085c015048a086413e8c0313561e0c3c7878502a226b435b899d132a08d412e8ce1021a03ec08582fd15e234f2094c8ab057225443ee85cd10e2114c13e8219048a0f0412687830f1e26b415d812909ea08ca1b3c3c906ce202a1e4c05708220f74230827886cf22ac02b888f04f211841e4887106ce25544a0844508a7172c49544458572254412484db135a1e0c58086db11d10d9e15c895100ae20bc1b3894087930f2421ac5cd12a90f264558057105e0ae44a88249111e0a0c38486c7139a0ae42ee8950857328b42eb85c10571026e11080fb013e0f2404d871d07e110ce20e83bd81060dd62668375077910be0dd81d2885b1d3c31a442b8242216a14fc27d053d108e1da841b08c20a042648bdd02e21282203c457092606621f9c34f05ad0f1e00a83d3014e2d721d3c3a70757188c37e43a383be1fd219fc39709e50616034806f03090bae101851d144d0ad6175880b067e203415a8811003609cc13687f50fe6080c2e687f10d5a33821c3c21905750d2624884cc867f09cc3fa81df0bc90c961da852709a10bc62dc85b685d7018440882b585e227f2030c7a50bee01841758461064a20042ac857b0b9620742e485a915be200c1da84b702ba01b43fd860d0b820aac15a880d0fea1fc428d82450e02201a175c5f705d6179440642eb8bea156c2ac8b8709260bac01087f50b160cfc1a442eb8ab615645c384930bee162c1dc85a10c1a17942e681db101a1fc419f87f480c30bac030848d101a0bac2c585cd158e17d43f88b870b460cfc24980210fe90bae175853110190bae17583498b9a1fc2175c50f08c2200419285590b96200c29987fb04e61fd42fb87a5048a0bac2e48137100d0bae408834905d61fea1a4ca510b910bae40883b50ba2177c289880685a31e3c3c6899d0e6e0b440fc82ea867f091419f878f0bb90cfe122880b06920e1c19f4349848a0d242ee878f070f267413b826d0fda33343f94349900e15642ad8b870a92077c40882450582172428985df0f0a09b451a87f30ed609f43fd8349076a05342ab4349956a1fd219fc55b100217cc0e4432588ae11945c341df901e0bc42fb82770fda077c403431f8bba00ea18dc5590ab600c2178c80f100e010c230803b05820bc418d880b0dca15642ad803104da1fcc2f682830a520c7c3fd83910a420fe42ec83130f061adc4e8833f0c021fc42b281a10a190c7e2c880428637006c2a9803b0a3a17643c28a3500861184185cc0f09dd0bc601d85130bb21e1451a804317e61b920efc81100760bc412287f103be176412fc5130b11077e160803b04da1fcc14185ed0036058402187a50fee1e0c3c7878d0d6e27444ce87370c0618041668b6108ee15940ef81f90406202c1858af90ab2156c2d78031072a2afc25980f7089a097c0dd864c861714cc294800b0ff50bae22082ea85e300ec0b085dd0f1e267447c82ca859f16740ef8592831f0ed40c742c3880a2f120d3c459034d0ae64aa803b0bfd0a6e1da83a284cf200c00a891484af175c2e285e50076228a11cc3cd08fe086c47685c710ea0f9406a8b0b08461c6450985e70dea25144a98a010a55086e2e388750bae14d451585e7101e101c20980bb1242179423f86750e3a18cc358857d006a099c4194165863e0a6414d80bb08fe15ac585865f1386198c398879d16aa059434e8b9a83cb25b432141e38aca072e2d78ca5010f0eec0438069034506fe30f87f4834f069c23282b8834f2dbc23487be83330ed4264418f861a020a0c5c219052618ba0abc46b158d02e626a82ed05e60c2a04cca3514fd00f638983c7057610d466840298e46026417882e905b207ec101830909aa14844ed87830f1e1e143c687131362267451a86e9005214044c983250a9e055c01e80b915fe158c10d8761090e017205cc30919a20fcc1e380b90c85055e2a782e905b2)))) (q (q (q (ReplayFast.packedGroup 6 0x9dc0c14025849e1724056804102ba005415a841b080a09bc012845708ca09043a88b1b0a3609142ef813315e900962e4804102ba005415a841b04de093c107827b015a17dc267814d053a01d40bc8609158e16b40eb800f004216bc2a4801b0782143c012894310da1f5444582450432177c33387830f1e26b44ce8077058e080457a862d08520402012c309078201042c584d505da0d6c3a28b2516461c8c012844f00fa21cc05f86aa82bb093c107827b0b9202b402088ad10f2216c10c88a709aa144c09184cf053a172c30485ad1146152401182b50836226c1ad8a25045a07ca091c45708ca2302056c57b0ab2085c2fa80ad09820572056c57b042e183409180ad03b5048e10b857b0c1a15642a3826303de173403a8083076a048c15b824b828e03ba091c57b00821564372853b004217342e480610572005445681231135085e2ac857b049505762ac85ad02ba18344c7854681ff22b41ec88a68043172c01088e1049a183407f88a303b606041dc8217099e16b42ac824080430f341da832d076a172c120825500420664451841b04cd09562e5849304a9093624985cb049a09561208ac7137909362ac824b8bea156424d84b704730c142d640ff8082172c49685c9068e09145288785146a03fc11c824081ff03fc2fa424188ae11944de42398b96010449685590bea110435e8926834f04240d341f7807622b20f9c5df139e1e120f1c19d0ed106162e480c282d313542c441638082015c06181630bae00ec06a8273037d058e0b48163030a030a0e5c179001d061600d85530b8a170c4978a2b136623b20b4c16302d20f343394169808206142e281690b8506162eb80c30076187c4a285d70082030c0bf85c70b8a170c02b82690dbe239443689270bda0a4c1f6847708662bdc505416b91da2f5c49741638a76058c061416987ae23920b1c4170082015c2eb803b01aa006c0df826502c609cc36f86d901a221d44a282930aa614443ab839f145623b20b1c5e70a76138c19783de825f010402b40eb88ae0d2206ec463001d02be407892f138a224a056c1810ddd003e5448819001e05a40b58835030a20cc0e5878313a202b430185ed050902b6075816b106a07cc2b9800f03c6053440c882b0036037441881850f0a20cc289878b0dee07dc41780ad09462094140881f146a1e0c4d8881b08ee04bc26683f90822209c3f68723090a058c17480ae83e7003c0f1814d103220ac0b58835003603744188185106603ac289878b0dee07dc41780ad09462094140881f03961e0c4e884d50c0a044423b882707f213320e5c81902d620d40e5883283c72064415816b106a0374418883301d6144c4d581cb85060a12007c0dd106206143c28a35105603ac26a851309ce206400787ed02ce0374418801b105603ac005881f039606143c28a350f1e18cc056855503c6006452441e39056006c2a78555103205ac41a818510661e0c4e8881b0da218442f5847b167a0a12007c82b01d603744188819003602b4005881f104a05ac20a8079008e04fc007416b803620ac0758819015a209406e883103e6002c0c2881f03c615242a9816b105e0e342bd82390fda10542998079008e2b7c09f8186847309240b382d0843712cc256836308f2122a0f9c0dd106220ac07584d50a2602b40c28785146a20cc251816b09cd078e06e8831105603ac26a8513130606120e5c0ad104a03744188249048a1fb427f8814830b0374418882b193e03aa0b5c5490bea20ca0b4c0dd1062091440a80ad104a037441882490cf103ae07585891029055e0b58ce0815b02b441940eb81ba20c42e485cf106a092c41340ad815a0f345ae86b30b9220d2071c5ef0ef1030623c8b5e815b02b454488191066038c13e8284815b2a2440c80dd1062038c12285dd0f1e26743c189ad106634fc16480ad04aa08ca056ca89103203ac0b480c10b16037441880e3048a17743c7899d0e5e1ea40cb875b015a1a7a060ca891032037441880e3048a17743c7899d105e0304671801a81d720cc5448819079a1acc41a80dd1062038c12285dd0f1e267400a87ed003609b440b8ce3105e172c4158827062e0efc0998425103d038e40a8a8910320f3435985cd106902b632980dd106217743c28a35132a2a2440c8015103620ac38589871492024402e82f9015a2cda06eca8901d62062060c81704da20ca04fc0b5013e0382043c3db06020d441d980dd17b6134a020c041010e093412088ec8083284c06080870b1603ac2ff8041081e100c51b80e30b8e0904407892f10ea029c53387070e26309c2e140e38b1603ac2ff824118e503062c580eb0bfe021c4a282751056162c07585ff0b860104403853103e6284c10985c70ea61714207886d11ca249c51b80bb184e0c24053871d01c618cc01980e103660f240a681f105ad021e2c580eb0bfe01042f28157010e28dc0c2880704ea20ac0ad80a703e6171c2e2886d124e02ec23f80c0830b055c4a2408782ae021c4a241578472072c2c580eb0bfe28dc043c58b01d617fc2e180410b8214c450982130b8e104c13a8157010e0e3c0c2854a8397162c07585ff0b8613542e281cb0bca24bc29882130b8e086c23f887511da14540f18bc88473072c2f2858b01d617fc1208239176909062c580eb04e617fa0e5c58b01d617fc0208a4c81d7) (ReplayFast.packedGroup 6 0xbb43bb40f98b0207c428640eb87560ea2054c54f0a85022615882d3077216c2031c1d5039a013c031408785c20f7a02fc1a7001d014e22288ae80871244086402184e60082018c29308cd00be2dd8221043e00e430b40218042030c02081f70062010c01785d308ae124421f80d504ee003c1a8805f01d60fe420080810a760ae435980a7048e014a02fc0d5001e04f40e48183010214ec15c805f0d66029c123840100a7094444d402f80860354018845704ee003c01080c3008207dc017853b0d66029c0cd88a300a611dc16d814d010e03e415c40878062115c02180d500a611dc020802f05b60084061853b0d66228c13b800f014e02042fa8549011207dc2c4851309aa2adc0434053805e010401884570042030c29d86b31146066c0218277001e029c04080d5011207dc091885b00a60b6c2c48135010f226c1da85330b12152c22880a880a7008402080c303ee00bc040825f004200c40208457018607dc2fa8549008600bc040853b0d66228c24a8277001e029c044835d00a61c5433a80b102d2162455b889b076a14cc22885af09e22762029ca350e5100be021803108ae17d42a48277001e09b400d80210db6030c02081f700a6229c4458283005d014e061804103ee014c12485dd02b21e3c4ce82cb165e046446c887f000e1622029c0c3008207dc0cd88a311361a04029857510b5010e018845700420ad402184110b1a108c0434043856a00c422b827704da00840618081008614ec0808491080a1df421f84cd027a0412080c03108ae066c2fa854904ee003c00d80890852228c080889b084a0c5c09941018f72225c3408100826714a41da8425008e16bc28481b2822f0f0436683d10156045c21786b482030f0417684ef0e921d1c350870f0d9a2e341e880ab0146045c0e980bf837206ec35a40898062115c04485f50b4a133c24a830481130224018845704ee02fc0c1813d028610fa05fc20d061900c601080c304e60c6c3728030815301bc0c14053853e00de10c8022806300840618273006e02fc01883b300a614a42d840538042030c1398081017e00c4364853b0d66040415a827707660854106805301520e0c20d8302820309dc139810111360bb41398681001e029c01080c3008207dc01b858910b6049e12383e6820309dc00780a704e609b443c83b3006e149c2d385b10b0202a4200827311460084061804103ee0ecc01b8101099e11dc2c4885b02470a7c10c8247172904060a6858910b603e605d829f0432091c35340a9876602a41a240bf806e14a401b8579093e16a40f4826d038102b62e78312806f00dc0568461061d02b601b83b50042030c139858b0a761acc47d80ad0a6607b2056c021018614ec35987b9112e020426a804103ee144c00d85370bea11040cd8b5d017e02b44518401014e17d422083b50042030c3708533060a169c093856509320ccc0418307029a14043aa874d0d7e19f44ca811f078e0d04027804b009a16f435282950c8502b605385ed0f72225c26a83c115e21c1c38682bb133e088410f845d078217b417982f9015a01d205fc2b5017e0c5c21240bf88361b8410683050932063a01bc2730042030c01b80310042030c3648ac6806f0084061804103ee14dc2ac86e5010214ec35988970f72226c00d85f50882066c5ae80ff014e0ad4310842b198e1cfc3a487470e861adc3508036815b1cd4242843a8103229c3598918806f08641498693015a0bb42f681d5006e196c3528081089e0dc201bc2ed0156186c1ec8037089e0092056c2ed0bda15543528025015600dc30d408582ee177a03bc0a715e101d617682f305f218f2035c2130dc101860538b4e804b096c12e81b701f100861398021004a11942fa4025815a009401086e51182172403080bf1a3501863b8804100e9009601084570be9008601280ad0ab601ac01081231182124c39081990992017c450889b072a01841ac406b8ab600940208c530926115c39081990992017c1ac891f00ee23aa010c55b004a02b40428245020201ac2498457072209bc264835904da14ec1ca85cd004101ae008806a820302b420380bf802201941718424810b17242a489870ab600940568af50926115c39081990992017c1ac891911ca01de1ca80618b9a083c0104025815a01042c58025092601842ad88fb00ca106c2088d1b0e0a01d42e44061804a12d42fa4025804a0e541d983b9076a13042e68061082209bc1ac820f0a76008613d85c9015a010430485f50042152400d830900ee250c43687d51186222c45382190a360c2403a8429087e03dc1228a510f061e344d686b70dd208d41198259064202f40ca81bb05de0b9c35a407789aa14541768b2280eb1d445818af480c3172c01283b30982131c02081c905b5009605680250b9618342e685650b0601d4030806d00ee130c186813d158e10fc03240778b92010405684cf0aae1194120875116360194122841b04de044426a8af480c300942e5860d00ea02b403084cf0aae11a42328065042a0f52030c0250b96183403a858309860c345638061002a072429d40758b0615942e685c9062e010405688ad0246229c451885b099e2b1c2fa84d50a260c3446085490b3e018421f8247027a177c088806d0f0a226c0428a35164d0096012826d0b9a265a012c0250a76118420884cf0282)) (q (ReplayFast.packedGroup 6 0x25144768bc512422ff409a407782fe084c12582d680bf008404783cd00be106c035805280bf00841e6805f06a60d7423a83b5015a023c29981c7062e01ac01088af00a6063c0e5810d0105017e1e683b5015a008402089570a26110402f85df0f061e144d88995033e159441f830700ee14cc0e34077883610044078077125d071e5748c62833f023c1da8436815b00840208957011e11040568921033e08840c788af026a01ac476419f804202b4490804112ae023c220821111da04d629082ed038d02b60c2802108be11545b78579011e02b445785290f2d02b6010804112ae117c22a8b6f0af214a42c48875051202b40fc8cce815b16a4047c0210a92023c0cf81f7128a021c457818f01ba02b41d18159130e04662c48875051226a418f40ad815a00842a4808f033e07dc4a28087115e063c299840d076a011c19e82e5043a144c26a8664815b00841be813516de15144a2819f03ee023c2a48087004223b429088af0bb61e0c3c289ad146a02b40c981190e5221d208cc289023102b601088ed0a42176c3c28a35132602b42cc421d808e01e40d3830c83ef00844a2819f011e15240d5c987030904d61ae8134810f008404780870a9201044ab89871289067e01081798082255a079c0c9056d021e043837d004209c41358474810f03242948213056e2f1426085ae802311542088011010d03be020858b023e005445640c98a8a04d2047c37d0042023c2a28560811f04d40cf80c906fa0084020835d01de0284109827100aa11d407984c3098218dc1fc85af036209a4047814881e7032415e8bc481df0df406482bd06ba008407781cb098608fa077c37d06ba032415e819f01e6168c0bc8021008206ac04181a50a9207dc4758943021a2f1449680ef0a7602c41ad41ab8a921044202853b036203b405881a511d6250c1ad892c834b27d44574179804209c4157841108e9052612a824f00d903ce06482bd06ba0df401080f3042616bc26082ae81e7032415e819f0042010407984b709820acc5e2877d12ae14ec2c5814913ea05e20a4c21d0a7503ce0d580c9004216bc18280f3096a06940618147035a03b2079c083029206b407942bd808214cc15b80a10356089a15bc533076a280a050c0a10fea1fc4122880c835705c426286ea833f04d41ae852901920df40108185035613141dc84c1076a067c157c271047f2f1423a419f81420e8c15980ef018e032c0368313033e14320d5c529004216bc109820d060a02841d1830d034a020c0a4849906de03cc18981aa834b02841d18411031e22ba09ac02106fa1582069c7cb115d03261be80210ac203241be802106ba034c23a827081a703242a2835d0426099415980d30b46130409a40d381ba084c0d285af01a614cc0838bc5013a08fc31b40c9819201042bf8021020622bc12481de8353019446041a5835206942d740c986fa008415782b70ac20e7415984750192072c07742b7995e0abe020857f024203442208411083614ec1e08589055e03a210ec21d115d0abe29d874501030204081423582fe08d415882a50772020c21e85d304c50aae4fb85dc85531554226804f05d2193a153c5290de10a8611085988523102418b42118a4e08420e2c45507b905960b288ae837f0714253416582ca226c1b385c70c4e216c0df85e50ea60a440cd4165914e06fc2f281650a7617fc18c85c307fa228c500826d0eaa171c43c86b110b6189c1af4257878223541f841658b8617942e382570bfe06fc44b87b910b602840b2836684af1d4c12b429d96ba22ba06cc55311221d1c37482ed0a320c2458c829d01b20c8a12bc89b037e006c2ff85c710b6229c2a988910e7e1c4c6138256853f0c1c188897311450a762a9835a84f30c1461f4143845e16b2088c565044213540884141876a0a0429984c9028605041828ac305fd04260848278830f04240c34295821211c2142c10908e501560848054820f0424083400f88d2003a0b6c16d001d0496092800e82eb05d4007427788de003a13ac277001d09c6138800e84df17dc15f42698bee0af2133c5f706e5098e2fb84a081871834061425f8936030a12dc5850185096615780c284ab0aac061424f8552030a126c5870185090615080c2846b0a9c06142338b06030a117c57b0185088620f80c28437182c06142178b96030a081c5cd018500260048102842b0b6410d420f85a200820f9cb4b0aa107b614c8d28816b297401d409b816a026a014c201005107a61218658835714a40d54133889604ca091c219024502a62f780a883b70a9c17841cd848a33320e4c03b06c907062a68670834f14a43c04199842a10c2024c0d10091058e2e0816281b7010462940a18142036a0c7c6b30a75060e0b488ae81b7216c06d8247115905e645187b90cfe229c44d85e1026f04dc4ed417789aa110419a41698042015a0a8c4d50aa6080c175889109ca16740a882f3074d009601089510aa622b4101827704da003c36f821904fa08ac48f83c118d61cfc3a486b701c61a843f088cf0e5a07540e680910096013c02681b9004a17c435a415d91d6010447441418926030a08fc80d0082202a08dc11b023e013439a413587ba2f1422a822e8267029c0ad811e824709f4119411992ea139a086c4970185004e123869100261e0a082c5cf1259023604685a68203) (ReplayFast.packedGroup 6 0x1e144ca878f0c6602dc3c187130042045c44d8217114602ec1e08b0b151a038423b81f30882053429b85f502fa133a08bc12b115e094405382748213045c0b88189082208ac03c83dd02120c3400884b904b2096c06141718e36045e0d4841b008e295c0d4841b025601fc457802100ae147441d85530a76225c3dc885b031209b40cd82170432228c1e0818509aa0c5c0bb85f509be06ac0d084c9099a0ebc0b888c1020e14dc2a280c304f61cac6358091013a1cfc3a48747016226b415d86a10e1e08ec2f88b8d032a1ad417c81168357154c65d8714835304ac03f88af0042015c29d87b9113606a40908589026f147409b41a9913601fc457802100ae20ec2a981a90a76216c10b88a3030a0d6c1168a24835320ec03f812b115e008402b8553035506861e08047083611dc5fc83ef060e02c41b784bf0b1d067e0d082a08313072c1134065881a071403282ff08be0f8a008c45f002105f61d7855e82630ad4407412b82ca22b2092c19509b901fe03f88a704e62512040c2470176177c4be823680ff01fc341894280ff251403f826d111501fe092801b010221b4122827d00fd02061608081128a05f449381250256201c0ac800704da222c0f4813082fb001c10b412b82560a5c0be8007024a0f7420a84110626040c436894504da222c0e686c30d8e26b44e681230bc6064c2f082a113d905f600382450263040c436412b825611844a2412b8256201c003810310da0494003894502c209b444581e9042e249a095c007020621b4122894508b611ac57a8007024a058400d812b1282080c5138517030904ae2358559045e083c2f1850f011a16a40238415027e0c12092c275128901de20a81c300ee251200ec5d7101e11143e5812510ea0a2400d8167002a085c49780bb128a144c50d89870a4a29043c6854f05ca007439b84af04290496003810282330e5c154410d8d6a1cd42f8825c811f023c2ae40cd819a224a078c0570392080c65940418082255c2138020819727b402b89430a3e23aa05ac22f0351024e057889304fa22ba016c3f9037d001e0c7803b0582001c016824504920e8c13682750126105403c804709fe0f74078813f11b2216423085f315ba061c065819910d225841b54093831e2f140c7803b04ea09b400d80b508c2058422082c104920e8c1ff8093024211fc25687310b122744074800b19e902d601d818f058209241d1829707c20f741728411012604842c480e90e4629b467a4093807609142eb8be710b20bd4434402d800e09d4003802d003600ec03fca53008b2d8c16480210406015a016c283051201140038189050600ec00d858904da178443f888b0016176c010878300ae00b43444045800e00ec0c7807f0126011400d84ff03be09b413a81670b660a2c146828311161ed443d8a1b016a1e3410087370ae2313c02e8986808b001c049807f031e011401d851314361e3c4ce836d00760b044d58b6d029a01e41d1404580fe00ec0c7886d05120014493810d008a0584023826d07d2222c0588506808b21b4144804503bd043613b8ac0812701fc0c7803b0b12024c43680050b9e249a049c03b0582024c1d1841500f2011c1ee814d024a04fc00d85f3030e0bac0cc805681270db4022c045007501fe2c8818e80ef0f7c1728524800f00ec0c785d70582001c3e581a5021a070c090841111da2e742c44007823225140cf88ed000e00ec2ed878b0dee1e3c4ce8a2705920a0c0be88930036002c049895300ee203c0ac8208800f067c4768945007601fc144817d058a001c00d407f833e23b401d81190bb61e1451a878313a21adc4d689450fca063c0e3814d00fe078c0f8887503da04ac1c485710d1e27ec0988893178a08240b08410826332a40c5864b03c2065429f8131037907c665781210e72110c3bf889283c7063c4a2803b0232067c0e388ed0bb61e3c4ce8783135a203c5b6815901ba16344978209003602bc0148134838f26ac01d419f823225140c783190076176c3c786330fca0f340e381e3033e26ac513828d051221d400d82fd0daa13fc40780198a4a261c2aa801883c700ec0f18415195e01e40f5814d051226aa0f1c1c70076176c3c7899d0f062744407820911260a0c6828b0f13562db423b8953029a103406e84ca838f00ec0be89ab029a067c0f14119807625140c785130a4223b40e181c7023205340f1c079101e059c20680dd07b9071e01d81c3033e04620e1c5d70f961054086419f829a056403c880e82fb0a2409ac58910e901de0108945004201044ab818f082204341ee83df05ca01da086c2c1195e069203bc0210082255c29280ac80e304d40388021128a1d340be86e30082255c047806b11da14840bf821305ae0b0c03b8921021a0bb41ca819d8d160b52038c021128a1d340be808f00d601c20bec021011e01ac47682130082255c26084050b5a0a9c4978565061220fa09ac021128a023c03588ed0882265409a8411080a24840e1892e826b023c035813500e301dc038413580ee00840bf821305ae023c035810d096e0ee403681f50b5214a418a89f107ed04360f1819d011e16b40fa817d00d901c60bf819d05ae00840868071046a21d2086c08f010616b421e8263043501c60ce817f05ae0ee403681f50292008403888930bda08640f8804112ae24bc18984410b32))) (q (q (ReplayFast.packedGroup 6 0x462eb8161079a005422587a502060ae4050885f055607e41ca81850b62144c2a4801080a714cc02380530a7601e420a8bdd07ba04fc1828903030d014e0238533008b061422585130bb21e143c6873709660f3c1ca82e501d5005e00b84fc80830f3402940178036003c0148045002e1794699880d06ee080c0b08ab10125005e0b08057025e047c07783770afe14ec12181c904da0f9405d86df1562086413e81f9154a1abc33580e51796005c09d8361063201040478bdd01b50116014801b001e058403f80450406018c037853b15f609b41bb88eb0dbe09f4312406f80c6006c022820300fe154c014800f0bca162c065877511d5018e00d80450406003c03f855300520584031853b15f609b41bb8bbf0dbe0b9413e8185059a14444c24063840601fc2a98161079a112c3398377119e1f8413686df04fa0b3436186c50d961c4c34d873700de041403680c1074a018a037c20302c209f40be82cc808b015c097806f01ba14ec0698305035a1cb462180c700890376037815d001e04bc0c28029089601fc3a283c1012501be02b8029001e011c037853b141e01e45ee813f01b601de0cc818680df015c007812f0afe0614014816101ba01bc1068305034601da075c33d05220cda03bc077018e1cb2037c44b0a66011c2bf83c900d201bc119818704f2030c07a80ed072a11dc50280b118d212aa06ec533008e15fc066820d060a051c0d1807681a7003c02b812f0afe09b4047855b01b60c04510408f8bea304c069839300ce265c117808e81a717d423583930776050a066c1cf079101de023853303660c143968c43008b04f404e402984ea003c27e85d7115e011440780d300ee00a200ec01d135501de0b386911352088c10480cc808b13f400788af01ba015c00d807f01d60114476856701e2002c189819f10e90116023807700f2069c02240f1915e13f4122807f001e006c06e805701d6082444988ed0ace002c4ed83130f060a844d68193024503ae03f84fd01ba015c457853b005209142ee87830f1e26b44ce811711da011c29982091126338416e812281c3218408483e50241037627e801b00fe22bc10182091126055c01440cf825e255a049c2171259023e0618083842e1272036cb91090219d2022c17502da01b2016c2f30e8100460b085e315261e3c3c2878d03f608044ce86bd0e821cdc02282f313aa12cc09c80ea801f003c1398010804b01fc28e80568023040c03f800f10ea00b400d8271004a203c0088217125d004627e82470176004406180830e3e093411989bb00ad020e27e824701760044061856505ae07e410980570a3a154c2ef87830f161bdc2cb83950106133c220810b124210340b888ec802313f423b825f069a0b5c00884b9097a177c3c187130cea0f74490402584e213f40bf8a0b05ae07e4109834d00ae097c012892f044e030c2b285530a3a1f9447683bd082224841e0817705da1db42cb8395099e11045ef402d80fe003c10b802c80cb203c49080a700fe312c476402d829209c427e801110ea09044498219030209ec49780230262089c3ec802d11da2484032808f01260ee402b4093925e1f9409b8184811f06040bd84cf06fe0152032c92f12420f0400d84fd04aa0d34008814903021f9423b821b097601942d680570aa605dc38a83ef016229aa032c34d15c20e0402a402d830210443ec402582fe0b5c1098a0b080a045406783748023144c0c2400f80fe00b400780250022008402b851d04ea006c1158b7b056900460088029820621d2008c02d004a0044124807f001e006c03281590126085c49780bb0052103429983b5011e144c18b85df06761e3c0198c38805324bc05d8249012623b458081110f061e3c389899d00520b1c13d80c30c920612014c0290309024e175805680cb006c007802d0022009406a807f01ba038402b809311da10340328533076a0f8c11781410b4d024e03f802d001e009400880d5049203742c68b010f0626b4104809281c3154c28e8cd30f0a28d4185408f876a08841088279011e097c2644011901e003c2088c1d07ba03d4008830d0972096c061808f03dd0096012802d09fa006c01080e1056a09d412180f11a650386007822b09f900962f28376801f085c070802100ae01fc012851d003600b410185530a76005415a800f08a62b443c1878f0f0a1e2c389899d0dee33a42ce85f9072a15940a881a10836020c51180c282a3040c0f5817710c1003e01080570a3a080c2a98015056a334c3c1878b0e261bdc2ce8395034a106c67481510396003c26941518a3a334c3c586f70f0a28d43c7899d048a2dac4bc815103090696010805719a61e3c4ce8ce3022e2f92012c21701c200b429d8015056a058c2bf801b00fe24b40c2802510e505f62a9834a82ef0bb41e08995146a299c2238b8d0a710386016853b002a04c400d853b00fe00b40708103034a045c476841b008e089c09f814d061a33dc02b83b5046609e208bc2ed0e460612084c31301d2067a070c16312ad00b608180e1115e1644095807f115e008402b851d01c21b942a4846110b6059408480a10fea226c0168b0111461e0c3c2819b017628d410c802304f6045c23b80c30aca05c663a8184822f1c4c05d8a8f07dd038629d88af0042015c14e807f02121fd4053812b0a3a0594050885b0bbe) (ReplayFast.packedGroup 6 0xf600183a300060f340c78029005a066c00183cd031e01fc01b889b0a66011c01e85cf1146001401fc58910b500f600185ed079a063c03f88970f7200dc44d844b09aa144c2ec87830f0a1e3435b89bf146a003c5c7873708ba0b9417c80eb017e0e540c58be3085500de2258a60805f000c1e6818f000a173c451402d84e2000c003829c8053033c001803b04e619fa00bcb9d0232005c00185ed13a21adc03f838b0c3a00bc15d812d0796025432180fb09c1007629f86a4802f15bc054400f8892155401640038006006a005c5cf125d000e0c2800f008a01fc001800b005200740818875064e09c4289880f0426234c3f28223048e177c3c28a35002e14ec13f8549006e23b401e8441181e292201ec5550a26135401c82470bbe1e3439b878f0cfa18cc3c18525024a26b40ad86c1007a185c2b2803f00e60e840a48040802f091c28985df0f0626b45b8878d0e6e1e144ca878f0c66005c4c34045805213f2020ca79018500fe10c828f018900f628a89b10d6e086426a80a90a061404086831d0462039201bc5330b5216c411983c906620ca41ef401d8e7a015a00bc15b08962a8c2be80a71462018407382f900ba0072005c0370016005402b400b8006034403f85130052002c26a800f0b1609c413288ed0fca234c43a8893002e086429d8567125e0c2419f8cad007e153c01e873f0f0601442ef8657044a17c435a80910e7100f62a7830909aa26c401e8399107e01740cb84f6807f330c03f403780fe003c001800b005205e402b88ed04e20e7c4ab8afb0b8a14ec497844b0b5500a61398002802f086428984d508960bb401b80170aaa153c1ec80a301561ad405f8369032a06443a4400b80fe002c02b873d000628ac337400b801e000c02380d1042614cc00580cd079205bc11985a9018609cc1ce80828017084c29980cd05ad000e00d800b000600a40c2889b0256055403f4029830a002c03f80290006226c01f87f5001e059436b853b042e109c5e2403f801622bc0c28057001e002c001889b00fe00fc29d826d0ace01042a485f508d62194117808d06021cac0d781b10b5a0eec033808b0dfe2bbc4cb80c2808304ac2908619132604aa01fc00b0006226c0b280290036003c03f83cd007e10ac1f28420807f066c44b807f02561ee422582ed09aa14840b28219002e15542a780ff0156028c01b845d0d6a049439f40378786111c2f885be802f0bb422584d511222f8439f87490e8e1d0c2da83c3078a1adc350870f14fa02ac01b80bf002d00de027839706e1005e0e9810f04c1000e005801b00fe000c00481848023011c18c812b0f72112c2ec87830f1e1e143c687130d42265451a87410e6e0dec17282f305f20ce44518af1089601b4273801712d20b7a004c73d0255000e0c2800b115e040c005801b00520c6400887f5001e000c0cd816510b60284004821711450026095807f0a26177c3c189ad16e21e1451a878f0c6626c410c84d502b6225c3dc80bb006e2f2c040809f01ca079c0528195070a183c025807b0da2002422682fb08b900263c28a350f1e1a8433e815b02561ee403f811d04a611740e885551709000e005807f00520c64008800f02061fd4053844b0256144c0ad8165112e1ee442d80a10216177c4ff87830f1e1e143c6878b05e60be44d88633132a1cdc07380b706f60f4c59b85bd003a184c00181950011007631c8727007e123c03e84aa802300440c24017829a057c08980ed03aa074c05881d904ad004600588af0206015c03f800f003600a400587b9112e04ac0cd80190a76216c00882171146005c2a485f50a9e15541e08219089613540238533003a1c1c388870d057619f44cf85f108ba0e2c17c81250c2e028c08d401d8a9e155410c844b0a2613541bd8af1151602ac17280eb072a0ec414a842900ba1ad43b081b9032a32b432286a90e9a1ccc28184ab0a7a0fac11d40178782112c26a851317c20be4179821913261cfc3a380e305761c3c2f8837b002d0046005819b10b614ec014800f025601fc28980470a66225c3dc801b198617642258785002226541bd4019808e015c03c841517ba04fc47d8076802f049435a401182be054c22583cd0f0a1e0c2a485550a9e17d41e782e505f203ac1d882950852190c35a819709b9002e014801b001e01fc0b080170022006400e816100160104122858910c213b43b789cd0d090106101851d1525002e2eb800b01d22f9c17540198022003c00b801b00fe011402b80410022003c00b807f0052006c0b08063030a002c2898a1b130e1f0421a87fb144e26ac3c7878d0a920f3431987370bea006422086d518190106008800f002e01fc014801b02c20104022c185001623b2020c1850bae002c28980e917ca03845f38ac4803b018c17540118022005c00d8185002b1cf403f4011801e005c03f80290036004402283190bae058400e85cf002a1f94407892f06ae1774100878f133a18cc5b1858910ea0a1c05d8bcb05fa03940528676803b010429d81610a260c640e1801c808b01fc007801b0052005c00880570a6605840238053008a14ea029c0470a6601e427f8415027e0f741bc8305030e0a140d98069076e2b3c1ce83c90a15004602b853302c2014c008853b00c606142898987144e15240fc8c130bea16a423580b480c7175c00ac1030141)) (q (ReplayFast.packedGroup 6 0x22bc44d80050002164429d400180fe006400680030b1600942eb8223000202842ed878b0dee1e0c38980050262001c44d8553002a14b414f85cf1146077405d8013091217f456d82990b2a081446a40018006001c457889b000a106c00086dd0a7500060018007115e066c14982190bda226c0238005083606243dc8897001a00642c5802500fe0f3400e852d0b9e228c1e08a290bb20c1c3c1878f0f0a1adc38989d10042038c4ca84d904ba04b43498bf9017a2e3407e873515fe01d40558001003d001600c800d00fe0014004887500231cf42c4400984e600140018007001a00642c5802500fe154c44b87b91136216c00483a30bb21e0c3c6878b0d6e274439b86f70a462d740cd815b012e00a45a08c4f03c900262a984ff0a762d740048010800b00b40018019000a24bc46987e5004d00ce2b68bec805b09cc0164027804e173a016c00300320014003800d00fe228c00485ce805700342c58019004a226403f4015803200540064029801a000c03f84d70381009e00680030032162c012807f0aa6261c1fa8c6b03fa081439f8743136227443b7863500b208a41cd865c803300a400c80270056103c5e2402b80fe00340148003007604ac01385c302c604c42e2853b00560364139892e8057000c01d812b0032262a013c0290b86000c01d812b003200a400685c504e605aa00cc019143e00a200cc0290ea6000c0148019007604ac51585c504e62484407863f125d007603f800d00060a4c2168027003900a60018957007609cc0954021935a1adc3898c65031606d41f881b70d75007603f800d0a22135410c80030bda154c587842d040e1e6c3cf81950d0e1bd405c4019800600ec138812a802f0bb433d400f8e3614ea006c057001a008400e8135001a000c0038183003a01fc0078021003214ec01488ed0a4209944498017048e086414980ad00461634497401d801a008400180070306006429d802911da005c007826504e2224c46987e500fe13542898039003a21d4015892f061200b40b9871f147e01240588bc50986131c19583e10ef60b9411c8a490aca13e2016c00d042609c4010800305ae0ac415282a3077200b413184cf010e117c044805501ad00b6001835d073a099c11c402b87f22f1200ec5ed048e086414985df00461e0c4d686b7003a00d40da825d087202cc2a04029801a008400183b5056e01ac079840d073a151414084c905fe05cc3738262803300340018007030600841388017001e0064014813500fe23b41768521014e049a014c26504260ed419282b700d6162416b80c90b02133c0a5826e8033003400180070306084c1388017014e003c0108265112617b446987e500fe1354289801910ea00a447680390056174c158892f0c0e0c240808aab03ae026c10f823c805701fc176807300d2181c13d802b000601fc39f87470d6e1c3c02d85bd185d00ae524807e8053084c13880a700d614cc0ed85490c0e0b5c51f820b029a02c401980df0cd2264a00cc07f0a260f3400185ed01aa008412382190526177c0118783125e274403283b5056e017c20085650056132200bc00d0006001c0c1813102fe005c094853a802f000c0068007030604c400780030042099444985ed02fe01fc038821301a209c414d8769003214a4014831301f209bc0a38145002d00a62028043099a126439c8107152900660108071053623b429082651126034443a821909aa006449783c1044a021200cc0710536008447682ed0a42084c3b4817f080a134c1ca8cc70e8e1ba40ce400f801a05a4067400d80ae0064007802d0052003401b803d04e604d201ec03702b609cc4908875000601fc28985d90f1a1cdc3c28a350ba624bc5248c31139100de00182470d221e0c4d686b704e6099444985ed04320a4c01a825d016203dc00bc09d0e71003600c800f0006001c0168029115e003442d819b0b121ee444b815b000601fc26a85130bb21e0c3c7878d0f16274433e87371686313c01b8017113500de001807f0a2617643c687370f0a28d43c189d109aa17b429d815b0a6600dc451847f173612c42b283950b4e1524273403787f60f7c172845c801b000c00388af001e00b400c8029000a228c2e7800302b61a443c68737189e1e1451a8783000a003200ec5ed070d003603f84d50d6e26b412387b9112e000c0cd85ed04320a4c01a818b057606d405981bb0796194422e838b05ee003200cc00f005214ec00c8273003900be0028567125d0076001880f01a221d4002892f07fe307454e40198006001c007853b005a00a403f8897115e0e8c0cd80191136276c3c1878b0d6e274408c801d007e053c10c818b0c9611ec0968798803b01fc00189db0f1604643c28a350f06274435b87b9112e1354028801d10b62e74215401d84320a4c0c5801d0c95003e014802d000600dc007815b0896029c1a18273125e00bc12382ac806f003c526800f005a00a4068800300fe09cc43a8037000a23b4497804708122a72007c003079a063c00788ae805f029c0ad844b0bba1e3c3c2878d0c66265439b8aea801f000c1e6818f005200b401e80d50336003c2c483cd005e0ae2007c15b00fe00a400183cd031e225c3dc80370896135428985d90f061e3c3c2878d0d6e26fc33e8995001e1cdc0998b150cda12b4026804b0b7a016c35c85fd0151) (ReplayFast.packedGroup 4 0x6c0008319001a000c00c858b004a01fc2a980050012001c2ec87830f0a003c00580991242099409a8893135a203c123829306aa02ba005c003003200342c580250002001c2ec878313a2234c3f2800504ca224c5a18271001a000c2c58019004a01fc2ec878b0dee154c1cf85930ad2148c00a878d0e6e313408c86428013000418c800d0032162c012807f0aa6002400380170e362482004c00500020c640018019000e00ac068853b005e21d2003c273000b000400680190b1600942ec800f0b12000c00c807f001a162c0128001000e00142a988af001204c42ec800b0a761e0c18c85d710b602840088012802b003400180190b160094019807e802709b443c4011935a00c41aa88a2801f1e2c37b8785146a1e0c4d8800d000600642c5802500fe154c379400b803201fc006858b004a226400040098632005c0074005801a000c2c58019004a00041cf807f0aa6276c3c586f70b2615a416785230f1a1cdc3c189d10d6e001c3dc8897115e2d740cd8119189a025c326818c80030004008800910e900060008005001a000c00c858b004a00444768265112617b410c829303fe04c41238023075a002a008c2730003000c003800110b6002600c800d002201fa000c003000e))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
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
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1463 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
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
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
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
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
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
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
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
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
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
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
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
  have u89 := (R u94 (R u90 (R u82 Z1319 82) 90) 94)
  have u74 := (R u94 (R u90 (R u82 Z1331 82) 90) 94)
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2226918 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3951,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1196,Z2254,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u7 Z344 7),Z4054,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1556,Z2389,Z3469⟩,⟨⟨(R Z625 u5 5),Z4122,(R Z625 u5 5),(R Z625 u5 5)⟩,(R (R Z1761 u66 66) u114 114),(R Z2615 u59 59),Z3701⟩,⟨Z804,(R u101 Z1941 101),Z2839,Z3854⟩⟩,⟨⟨⟨Z88,Z3969,Z88,Z88⟩,(R u57 Z1254 57),Z2270,Z3327⟩,⟨⟨Z444,Z4070,Z444,Z444⟩,Z1583,Z2434,Z3534⟩,⟨⟨(R u94 Z681 94),(R Z4138 u62 62),(R u94 Z681 94),(R u94 Z681 94)⟩,(R Z1839 u44 44),Z2661,Z3742⟩,⟨(R u84 Z952 84),Z2029,Z2888,Z3885⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z4005 u86 86),(R u84 Z184 84),(R u84 Z184 84)⟩,(R (R Z1388 u89 89) u92 92),Z2329,Z3382⟩,⟨⟨Z514,Z4090,Z514,Z514⟩,Z1606,Z2472,Z3613⟩,⟨⟨(R u71 Z739 71),(R Z4154 u114 114),(R u71 Z739 71),(R u71 Z739 71)⟩,(R u37 Z1874 37),(R u37 Z2719 37),Z3776⟩,⟨(R (R (R Z1070 u69 69) u81 81) u86 86),(R u57 Z2067 57),(R u123 (R u121 Z3026 121) 123),Z3915⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4038,(R u7 Z316 7),(R u7 Z316 7)⟩,(R Z1472 u30 30),Z2367,Z3428⟩,⟨⟨(R Z569 u44 44),Z4106,(R Z569 u44 44),(R Z569 u44 44)⟩,(R u101 (R u65 Z1692 65) 101),Z2511,Z3652⟩,⟨Z774,Z1905,(R (R Z2804 u86 86) u114 114),Z3820⟩,⟨(R u7 Z1145 7),(R (R (R Z2168 u74 74) u105 105) u122 122),(R (R (R Z3077 u44 44) u59 59) u64 64),Z3933⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3955,(R u1 Z10 1),(R u1 Z10 1)⟩,(R Z1205 u20 20),Z2258,(R u123 Z3255 123)⟩,⟨⟨(R u71 Z368 71),Z4058,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1560,Z2401,Z3483⟩,⟨⟨Z652,Z4126,Z652,Z652⟩,Z1773,Z2639,Z3708⟩,⟨(R u1 Z823 1),(R u37 (R u7 Z1973 7) 37),Z2858,Z3861⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3973,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1346,Z2276,Z3333⟩,⟨⟨Z455,Z4074,Z455,Z455⟩,Z1588,(R (R Z2456 u44 44) u64 64),Z3574⟩,⟨⟨(R u7 Z707 7),Z4142,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1857,(R u84 Z2680 84),Z3754⟩,⟨(R u84 (R u82 Z1000 82) 84),Z2034,(R Z2907 u128 128),Z3897⟩⟩,⟨⟨⟨(R Z189 u66 66),(R Z4009 u86 86),(R Z189 u66 66),(R Z189 u66 66)⟩,Z1413,Z2340,Z3388⟩,⟨⟨Z522,Z4094,Z522,Z522⟩,(R (R Z1628 u30 30) u64 64),(R Z2482 u128 128),Z3617⟩,⟨⟨(R u71 Z749 71),Z4158,(R u71 Z749 71),(R u71 Z749 71)⟩,(R u37 Z1885 37),Z2753,Z3783⟩,⟨Z1092,(R u57 Z2080 57),(R u123 (R u121 Z3036 121) 123),Z3921⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4042,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u94 Z1530 94),Z2371,Z3436⟩,⟨⟨Z581,Z4110,Z581,Z581⟩,Z1724,(R Z2564 u18 18),Z3658⟩,⟨Z778,(R u37 Z1909 37),Z2808,Z3825⟩,⟨(R u71 Z1158 71),Z2185,(R u57 Z3116 57),Z3937⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3959,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u84 Z1225 84),Z2262,Z3318⟩,⟨⟨Z387,Z4062,Z387,Z387⟩,Z1565,Z2409,Z3503⟩,⟨⟨Z659,Z4130,Z659,Z659⟩,Z1799,Z2648,Z3715⟩,⟨(R Z833 u18 18),(R u101 (R u71 Z1999 71) 101),Z2875,Z3866⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3977,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1358,(R u37 Z2285 37),Z3338⟩,⟨⟨Z493,Z4078,Z493,Z493⟩,Z1595,(R (R Z2460 u44 44) u64 64),Z3579⟩,⟨⟨(R u7 Z716 7),Z4146,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1862,(R u84 Z2691 84),Z3758⟩,⟨(R u84 (R u82 Z1012 82) 84),Z2049,(R Z2911 u128 128),Z3905⟩⟩,⟨⟨⟨(R Z269 u5 5),(R Z4013 u86 86),(R Z269 u5 5),(R Z269 u5 5)⟩,Z1459,(R Z2353 u62 62),Z3410⟩,⟨⟨Z529,Z4098,Z529,Z529⟩,(R (R Z1632 u30 30) u64 64),(R Z2486 u128 128),Z3632⟩,⟨⟨Z761,Z4162,Z761,Z761⟩,(R u101 Z1891 101),Z2765,Z3789⟩,⟨(R Z1100 u30 30),(R (R Z2138 u44 44) u58 58),(R u123 (R u121 Z3040 121) 123),Z3925⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4046,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u94 (R u90 Z1538 90) 94),Z2377,Z3446⟩,⟨⟨(R (R Z596 u74 74) u92 92),Z4114,(R (R Z596 u74 74) u92 92),(R (R Z596 u74 74) u92 92)⟩,Z1728,Z2594,Z3666⟩,⟨Z791,Z1931,Z2821,Z3829⟩,⟨(R u71 Z1172 71),(R (R Z2194 u44 44) u59 59),(R u57 Z3124 57),Z3943⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3965,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u57 Z1248 57),Z2266,Z3322⟩,⟨⟨(R u1 Z401 1),Z4066,(R u1 Z401 1),(R u1 Z401 1)⟩,Z1571,Z2415,Z3527⟩,⟨⟨(R Z673 u30 30),(R Z4134 u114 114),(R Z673 u30 30),(R Z673 u30 30)⟩,Z1818,Z2653,Z3721⟩,⟨(R Z938 u20 20),Z2023,(R Z2883 u64 64),Z3881⟩⟩,⟨⟨⟨Z156,(R Z4001 u86 86),Z156,Z156⟩,(R Z1366 u59 59),(R u37 Z2294 37),Z3352⟩,⟨⟨Z500,Z4086,Z500,Z500⟩,Z1601,Z2465,Z3591⟩,⟨⟨(R u7 Z725 7),Z4150,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1868,(R u37 Z2703 37),Z3763⟩,⟨Z1028,Z2057,(R u57 Z2926 57),Z3909⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4034,(R u7 Z305 7),(R u7 Z305 7)⟩,(R Z1468 u30 30),Z2359,Z3422⟩,⟨⟨Z548,Z4102,Z548,Z548⟩,(R u37 (R u1 Z1666 1) 37),(R u57 Z2497 57),Z3645⟩,⟨⟨Z770,Z4166,Z770,Z770⟩,(R u101 Z1898 101),Z2781,Z3801⟩,⟨(R u7 Z1132 7),(R (R Z2143 u44 44) u58 58),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),Z3929⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4050,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u94 (R Z1550 u86 86) 94),Z2383,Z3455⟩,⟨⟨Z602,Z4118,Z602,Z602⟩,Z1732,Z2601,Z3689⟩,⟨Z797,(R u101 Z1936 101),Z2833,Z3835⟩,⟨Z1182,Z2250,Z3225,Z3947⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3952,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1197,Z2255,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z360,Z4055,Z360,Z360⟩,Z1557,Z2392,Z3472⟩,⟨⟨Z637,Z4123,Z637,Z637⟩,(R (R Z1762 u66 66) u114 114),(R Z2616 u59 59),Z3703⟩,⟨Z805,Z1957,Z2841,Z3858⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3970,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1341,Z2271,Z3328⟩,⟨⟨Z447,Z4071,Z447,Z447⟩,Z1584,Z2435,Z3545⟩,⟨⟨(R u94 Z688 94),Z4139,(R u94 Z688 94),(R u94 Z688 94)⟩,(R Z1842 u44 44),Z2664,Z3743⟩,⟨(R Z969 u81 81),Z2030,Z2897,Z3886⟩⟩,⟨⟨⟨Z185,(R Z4006 u86 86),Z185,Z185⟩,Z1400,Z2330,Z3384⟩,⟨⟨Z515,(R Z4091 u114 114),Z515,Z515⟩,Z1611,Z2474,Z3614⟩,⟨⟨(R u71 Z740 71),(R Z4155 u114 114),(R u71 Z740 71),(R u71 Z740 71)⟩,(R u37 Z1879 37),Z2722,Z3778⟩,⟨(R (R (R Z1074 u69 69) u81 81) u86 86),(R u57 Z2070 57),(R u123 (R u121 Z3027 121) 123),Z3916⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4039,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u94 Z1475 94),Z2368,Z3432⟩,⟨⟨(R Z570 u44 44),Z4107,(R Z570 u44 44),(R Z570 u44 44)⟩,(R u101 (R u65 Z1698 65) 101),Z2544,Z3653⟩,⟨Z775,(R u37 Z1906 37),(R (R Z2805 u86 86) u114 114),Z3821⟩,⟨(R u7 Z1146 7),(R (R Z2169 u74 74) u122 122),(R (R (R Z3078 u44 44) u58 58) u64 64),Z3934⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3956,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u84 Z1213 84),Z2259,Z3257⟩,⟨⟨(R u71 Z369 71),(R Z4059 u114 114),(R u71 Z369 71),(R u71 Z369 71)⟩,Z1562,Z2404,Z3486⟩,⟨⟨Z653,Z4127,Z653,Z653⟩,Z1787,(R u123 Z2640 123),Z3710⟩,⟨(R u1 Z825 1),(R u37 (R u7 Z1974 7) 37),Z2859,Z3862⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3974 u114 114),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1347,(R u37 Z2278 37),Z3335⟩,⟨⟨Z458,Z4075,Z458,Z458⟩,Z1589,(R Z2457 u44 44),Z3575⟩,⟨⟨(R u7 Z710 7),Z4143,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1858,(R u84 Z2682 84),Z3755⟩,⟨(R u84 Z1002 84),Z2035,Z2908,Z3898⟩⟩,⟨⟨⟨Z261,(R Z4010 u86 86),Z261,Z261⟩,(R (R Z1415 u20 20) u26 26),Z2342,Z3390⟩,⟨⟨Z523,Z4095,Z523,Z523⟩,(R (R Z1629 u30 30) u64 64),Z2483,Z3618⟩,⟨⟨(R u71 Z751 71),Z4159,(R u71 Z751 71),(R u71 Z751 71)⟩,(R u37 (R Z1888 u5 5) 37),Z2754,Z3784⟩,⟨(R (R Z1097 u18 18) u30 30),Z2086,(R u123 (R u121 Z3037 121) 123),Z3922⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4043,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u94 (R u90 Z1532 90) 94),Z2372,Z3437⟩,⟨⟨Z590,Z4111,Z590,Z590⟩,Z1725,(R (R Z2565 u18 18) u58 58),Z3661⟩,⟨Z780,(R u37 Z1910 37),Z2811,Z3826⟩,⟨(R u71 Z1163 71),Z2188,(R u57 Z3117 57),Z3938⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),(R Z3961 u86 86),(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81)⟩,(R u84 Z1226 84),Z2263,Z3319⟩,⟨⟨(R u1 Z389 1),(R Z4063 u62 62),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1566,Z2411,Z3505⟩,⟨⟨Z663,Z4131,Z663,Z663⟩,Z1813,Z2649,Z3716⟩,⟨Z917,(R u101 (R u71 Z2000 71) 101),(R Z2880 u64 64),Z3868⟩⟩,⟨⟨⟨Z141,(R Z3978 u62 62),Z141,Z141⟩,(R Z1363 u59 59),(R u37 Z2287 37),Z3339⟩,⟨⟨Z496,Z4079,Z496,Z496⟩,Z1597,(R (R Z2461 u44 44) u64 64),Z3582⟩,⟨⟨(R u7 Z720 7),(R Z4147 u114 114),(R u7 Z720 7),(R u7 Z720 7)⟩,Z1865,(R u84 Z2692 84),Z3759⟩,⟨(R (R u84 Z1021 84) u92 92),Z2051,(R u57 Z2923 57),Z3906⟩⟩,⟨⟨⟨(R (R (R Z294 u66 66) u69 69) u86 86),(R Z4014 u86 86),(R (R (R Z294 u66 66) u69 69) u86 86),(R (R (R Z294 u66 66) u69 69) u86 86)⟩,Z1461,(R Z2354 u62 62),Z3413⟩,⟨⟨Z531,(R Z4099 u62 62),Z531,Z531⟩,(R u94 Z1634 94),(R Z2487 u128 128),Z3633⟩,⟨⟨Z762,(R Z4163 u62 62),Z762,Z762⟩,(R u101 Z1892 101),Z2766,Z3791⟩,⟨(R (R Z1101 u18 18) u30 30),(R (R Z2140 u44 44) u58 58),(R u123 (R u121 Z3041 121) 123),Z3926⟩⟩,⟨⟨⟨Z334,Z4047,Z334,Z334⟩,(R u94 (R u90 Z1539 90) 94),Z2379,Z3449⟩,⟨⟨(R Z597 u92 92),Z4115,(R Z597 u92 92),(R Z597 u92 92)⟩,Z1729,Z2597,Z3670⟩,⟨Z794,(R u101 Z1932 101),Z2824,Z3830⟩,⟨(R u71 Z1174 71),(R (R Z2195 u44 44) u59 59),(R u94 Z3204 94),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3966,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u57 Z1250 57),Z2267,Z3323⟩,⟨⟨Z410,Z4067,Z410,Z410⟩,Z1572,Z2418,Z3528⟩,⟨⟨(R Z675 u30 30),Z4135,(R Z675 u30 30),(R Z675 u30 30)⟩,Z1819,Z2655,Z3722⟩,⟨(R Z940 u20 20),Z2025,(R Z2884 u64 64),Z3882⟩⟩,⟨⟨⟨Z159,(R Z4002 u86 86),Z159,Z159⟩,(R Z1367 u59 59),Z2299,Z3353⟩,⟨⟨Z503,Z4087,Z503,Z503⟩,Z1602,Z2466,Z3593⟩,⟨⟨Z728,(R Z4151 u62 62),Z728,Z728⟩,Z1869,(R u37 Z2710 37),Z3764⟩,⟨Z1032,Z2059,(R u57 Z2927 57),Z3910⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4035,(R u7 Z306 7),(R u7 Z306 7)⟩,(R Z1469 u30 30),Z2361,Z3424⟩,⟨⟨Z549,Z4103,Z549,Z549⟩,(R u37 (R u1 Z1672 1) 37),(R u57 Z2499 57),Z3647⟩,⟨⟨Z771,(R Z4167 u62 62),Z771,Z771⟩,(R u101 Z1899 101),Z2793,Z3806⟩,⟨(R u7 Z1135 7),(R (R Z2164 u105 105) u122 122),(R (R (R Z3074 u58 58) u59 59) u64 64),Z3930⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4051,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1553,Z2385,Z3456⟩,⟨⟨Z605,Z4119,Z605,Z605⟩,Z1734,Z2607,Z3690⟩,⟨Z801,(R u101 Z1937 101),Z2834,Z3837⟩,⟨Z1184,Z2251,Z3226,Z3948⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3953,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1198,Z2256,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u71 Z365 71),Z4056,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1558,Z2394,Z3477⟩,⟨⟨(R Z646 u69 69),Z4124,(R Z646 u69 69),(R Z646 u69 69)⟩,(R (R Z1763 u66 66) u114 114),(R Z2618 u59 59),Z3706⟩,⟨Z806,(R u37 (R u7 Z1962 7) 37),Z2847,Z3859⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3971,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1343,Z2273,Z3331⟩,⟨⟨Z451,Z4072,Z451,Z451⟩,Z1585,Z2437,Z3548⟩,⟨⟨(R u94 Z694 94),Z4140,(R u94 Z694 94),(R u94 Z694 94)⟩,(R Z1843 u44 44),(R Z2673 u20 20),Z3746⟩,⟨(R u84 (R u82 Z997 82) 84),Z2031,Z2901,Z3895⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4007 u86 86),(R u84 Z186 84),(R u84 Z186 84)⟩,Z1401,Z2333,Z3385⟩,⟨⟨Z519,(R Z4092 u114 114),Z519,Z519⟩,Z1614,Z2476,Z3615⟩,⟨⟨(R u71 Z745 71),(R (R Z4156 u62 62) u114 114),(R u71 Z745 71),(R u71 Z745 71)⟩,(R u37 Z1880 37),(R u101 Z2729 101),Z3780⟩,⟨Z1079,(R u57 Z2074 57),(R u123 (R u121 Z3028 121) 123),Z3919⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4040,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u94 (R u90 Z1527 90) 94),Z2369,Z3433⟩,⟨⟨(R Z571 u44 44),(R Z4108 u114 114),(R Z571 u44 44),(R Z571 u44 44)⟩,Z1712,(R Z2562 u58 58),Z3654⟩,⟨Z776,(R u37 Z1907 37),Z2806,Z3823⟩,⟨(R u7 Z1148 7),Z2170,(R u123 Z3086 123),(R Z3935 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3957,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u84 Z1215 84),Z2260,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R u71 Z370 71),Z4060,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1563,Z2406,Z3500⟩,⟨⟨Z656,(R Z4128 u62 62),Z656,Z656⟩,Z1788,(R Z2643 u113 113),Z3712⟩,⟨(R u1 Z827 1),(R u101 (R u71 Z1988 71) 101),Z2862,Z3863⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3975,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1349,(R u37 Z2281 37),Z3336⟩,⟨⟨(R Z461 u26 26),Z4076,(R Z461 u26 26),(R Z461 u26 26)⟩,Z1590,(R (R Z2458 u44 44) u64 64),Z3577⟩,⟨⟨(R u7 Z713 7),Z4144,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1859,(R u84 Z2683 84),Z3756⟩,⟨(R u84 (R u82 Z1008 82) 84),Z2036,(R Z2909 u128 128),(R Z3901 u86 86)⟩⟩,⟨⟨⟨Z264,(R (R Z4011 u86 86) u114 114),Z264,Z264⟩,(R (R Z1418 u20 20) u26 26),Z2344,Z3395⟩,⟨⟨Z525,Z4096,Z525,Z525⟩,(R (R Z1630 u30 30) u64 64),(R Z2484 u128 128),Z3619⟩,⟨⟨Z758,(R Z4160 u62 62),Z758,Z758⟩,(R u101 Z1889 101),Z2757,Z3786⟩,⟨(R (R Z1098 u18 18) u30 30),Z2117,(R u123 (R u121 Z3038 121) 123),Z3923⟩⟩,⟨⟨⟨(R u71 Z328 71),(R Z4044 u114 114),(R u71 Z328 71),(R u71 Z328 71)⟩,(R u94 (R u90 Z1533 90) 94),Z2373,Z3439⟩,⟨⟨(R (R Z593 u74 74) u92 92),(R Z4112 u62 62),(R (R Z593 u74 74) u92 92),(R (R Z593 u74 74) u92 92)⟩,Z1726,(R (R Z2566 u18 18) u58 58),Z3663⟩,⟨Z785,(R u37 Z1911 37),Z2815,Z3827⟩,⟨(R u71 Z1165 71),(R (R Z2191 u44 44) u59 59),(R u57 Z3118 57),Z3939⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3963,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u84 Z1227 84),Z2264,Z3320⟩,⟨⟨(R u1 Z396 1),Z4064,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1568,Z2412,Z3506⟩,⟨⟨Z665,Z4132,Z665,Z665⟩,Z1814,Z2650,Z3718⟩,⟨Z932,Z2011,(R Z2881 u64 64),Z3875⟩⟩,⟨⟨⟨Z152,Z3979,Z152,Z152⟩,(R Z1364 u59 59),(R u37 Z2290 37),Z3341⟩,⟨⟨Z497,Z4080,Z497,Z497⟩,Z1598,Z2462,Z3586⟩,⟨⟨(R u7 Z722 7),Z4148,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1866,(R u84 Z2693 84),Z3760⟩,⟨Z1023,Z2054,(R u57 Z2924 57),Z3907⟩⟩,⟨⟨⟨(R (R (R Z298 u66 66) u69 69) u86 86),(R (R Z4015 u62 62) u86 86),(R (R (R Z298 u66 66) u69 69) u86 86),(R (R (R Z298 u66 66) u69 69) u86 86)⟩,Z1463,Z2356,Z3415⟩,⟨⟨Z546,(R Z4100 u62 62),Z546,Z546⟩,(R u94 Z1635 94),(R u57 Z2490 57),Z3635⟩,⟨⟨Z764,Z4164,Z764,Z764⟩,(R u101 Z1895 101),Z2772,Z3792⟩,⟨(R (R Z1102 u18 18) u30 30),(R (R Z2141 u44 44) u58 58),(R u123 Z3050 123),(R Z3927 u114 114)⟩⟩,⟨⟨⟨(R u7 Z335 7),(R Z4048 u62 62),(R u7 Z335 7),(R u7 Z335 7)⟩,(R u94 Z1542 94),Z2380,Z3452⟩,⟨⟨(R (R Z598 u74 74) u92 92),Z4116,(R (R Z598 u74 74) u92 92),(R (R Z598 u74 74) u92 92)⟩,Z1730,Z2598,Z3674⟩,⟨Z795,(R u101 Z1933 101),Z2829,Z3831⟩,⟨(R u71 Z1175 71),(R Z2196 u59 59),(R (R (R Z3205 u122 122) u125 125) u128 128),Z3945⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3967,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u57 Z1251 57),Z2268,Z3324⟩,⟨⟨(R (R (R Z436 u74 74) u89 89) u105 105),Z4068,(R (R (R Z436 u74 74) u89 89) u105 105),(R (R (R Z436 u74 74) u89 89) u105 105)⟩,Z1581,Z2430,Z3530⟩,⟨⟨(R Z676 u30 30),Z4136,(R Z676 u30 30),(R Z676 u30 30)⟩,Z1822,Z2658,Z3724⟩,⟨(R u84 Z948 84),Z2026,(R Z2885 u64 64),Z3883⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4003 u86 86),(R Z162 u20 20),(R Z162 u20 20)⟩,(R u123 Z1385 123),(R u101 Z2304 101),Z3359⟩,⟨⟨Z509,Z4088,Z509,Z509⟩,Z1603,Z2468,Z3595⟩,⟨⟨(R u71 Z733 71),Z4152,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1870,(R u37 Z2712 37),Z3767⟩,⟨(R Z1046 u5 5),Z2060,(R u57 Z2928 57),Z3913⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4036,(R u7 Z314 7),(R u7 Z314 7)⟩,(R Z1470 u30 30),Z2362,Z3425⟩,⟨⟨Z554,Z4104,Z554,Z554⟩,(R u37 (R u1 Z1677 1) 37),(R u57 Z2503 57),Z3649⟩,⟨Z772,(R u101 Z1901 101),(R (R Z2801 u86 86) u114 114),Z3810⟩,⟨(R u7 Z1137 7),(R (R (R Z2166 u74 74) u105 105) u122 122),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z3931⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4052,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1554,Z2386,Z3458⟩,⟨⟨Z609,(R Z4120 u114 114),Z609,Z609⟩,Z1735,Z2610,Z3696⟩,⟨Z802,(R u101 Z1939 101),Z2836,Z3840⟩,⟨Z1186,Z2252,Z3231,Z3949⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z3954 u114 114),(R u1 Z7 1),(R u1 Z7 1)⟩,Z1202,Z2257,(R Z3237 u59 59)⟩,⟨⟨(R u71 Z367 71),Z4057,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1559,Z2395,Z3479⟩,⟨⟨(R Z649 u69 69),Z4125,(R Z649 u69 69),(R Z649 u69 69)⟩,Z1765,(R Z2619 u59 59),Z3707⟩,⟨Z808,(R u37 (R u7 Z1971 7) 37),Z2850,Z3860⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3972,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1344,Z2274,Z3332⟩,⟨⟨Z453,(R Z4073 u114 114),Z453,Z453⟩,Z1586,Z2439,Z3572⟩,⟨⟨Z705,(R Z4141 u114 114),Z705,Z705⟩,(R Z1844 u44 44),Z2679,Z3752⟩,⟨(R u84 (R u82 Z999 82) 84),Z2033,(R Z2906 u128 128),Z3896⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z4008 u86 86),(R u84 Z187 84),(R u84 Z187 84)⟩,Z1404,Z2336,Z3386⟩,⟨⟨Z520,Z4093,Z520,Z520⟩,(R Z1627 u30 30),Z2479,Z3616⟩,⟨⟨(R u71 Z748 71),(R Z4157 u114 114),(R u71 Z748 71),(R u71 Z748 71)⟩,(R u37 Z1882 37),(R (R Z2748 u113 113) u125 125),Z3782⟩,⟨Z1080,(R u57 Z2076 57),(R u123 (R u121 Z3029 121) 123),Z3920⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4041,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u94 Z1529 94),Z2370,Z3434⟩,⟨⟨(R Z572 u44 44),Z4109,(R Z572 u44 44),(R Z572 u44 44)⟩,Z1723,(R (R Z2563 u18 18) u58 58),Z3656⟩,⟨Z777,(R u37 Z1908 37),Z2807,Z3824⟩,⟨(R u7 Z1149 7),Z2183,(R (R (R Z3104 u92 92) u122 122) u128 128),(R Z3936 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3958 u62 62),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1217,Z2261,Z3317⟩,⟨⟨Z386,Z4061,Z386,Z386⟩,Z1564,Z2408,Z3501⟩,⟨⟨Z657,(R Z4129 u62 62),Z657,Z657⟩,Z1791,Z2647,Z3713⟩,⟨(R u1 Z828 1),(R u101 (R u71 Z1997 71) 101),Z2863,Z3864⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3976,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1355,(R u37 Z2284 37),Z3337⟩,⟨⟨(R Z464 u26 26),(R Z4077 u62 62),(R Z464 u26 26),(R Z464 u26 26)⟩,Z1594,(R Z2459 u64 64),Z3578⟩,⟨⟨(R u7 Z714 7),(R Z4145 u62 62),(R u7 Z714 7),(R u7 Z714 7)⟩,Z1860,Z2690,Z3757⟩,⟨(R u84 (R u82 Z1009 82) 84),Z2048,(R Z2910 u128 128),(R Z3902 u86 86)⟩⟩,⟨⟨⟨Z267,(R Z4012 u86 86),Z267,Z267⟩,Z1447,Z2347,Z3397⟩,⟨⟨Z526,Z4097,Z526,Z526⟩,(R Z1631 u64 64),(R Z2485 u128 128),Z3620⟩,⟨⟨Z759,Z4161,Z759,Z759⟩,(R u101 Z1890 101),Z2760,Z3787⟩,⟨(R Z1099 u18 18),Z2126,(R u123 (R u121 Z3039 121) 123),Z3924⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4045,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u94 Z1536 94),Z2374,Z3443⟩,⟨⟨(R (R Z595 u74 74) u92 92),Z4113,(R (R Z595 u74 74) u92 92),(R (R Z595 u74 74) u92 92)⟩,Z1727,(R (R Z2567 u18 18) u58 58),Z3665⟩,⟨Z790,(R u37 Z1913 37),Z2817,Z3828⟩,⟨(R u71 Z1169 71),(R (R Z2193 u44 44) u59 59),(R u57 Z3123 57),(R Z3941 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3964,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1228,Z2265,Z3321⟩,⟨⟨(R u1 Z398 1),Z4065,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1569,Z2414,Z3519⟩,⟨⟨Z670,Z4133,Z670,Z670⟩,Z1817,Z2652,Z3719⟩,⟨Z935,Z2022,Z2882,Z3880⟩⟩,⟨⟨⟨Z154,(R Z4000 u86 86),Z154,Z154⟩,(R Z1365 u59 59),(R u37 Z2291 37),Z3351⟩,⟨⟨Z499,Z4085,Z499,Z499⟩,Z1600,Z2463,Z3589⟩,⟨⟨(R u7 Z723 7),Z4149,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1867,Z2700,Z3762⟩,⟨Z1025,Z2056,(R u57 Z2925 57),Z3908⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z4016 u86 86),(R u7 Z304 7),(R u7 Z304 7)⟩,Z1467,Z2358,Z3420⟩,⟨⟨Z547,Z4101,Z547,Z547⟩,(R (R Z1657 u92 92) u128 128),(R u57 Z2493 57),Z3644⟩,⟨⟨Z768,(R Z4165 u62 62),Z768,Z768⟩,(R u101 Z1896 101),(R Z2778 u62 62),Z3793⟩,⟨Z1129,(R Z2142 u58 58),Z3052,(R Z3928 u114 114)⟩⟩,⟨⟨⟨(R u7 Z336 7),Z4049,(R u7 Z336 7),(R u7 Z336 7)⟩,(R u94 (R u90 Z1545 90) 94),Z2382,Z3454⟩,⟨⟨Z599,Z4117,Z599,Z599⟩,Z1731,Z2600,Z3675⟩,⟨Z796,(R u101 Z1934 101),Z2830,Z3833⟩,⟨Z1177,(R Z2218 u105 105),Z3211,Z3946⟩⟩⟩,⟨⟨⟨⟨(R Z61 u18 18),Z3968,(R Z61 u18 18),(R Z61 u18 18)⟩,(R u57 Z1253 57),Z2269,Z3326⟩,⟨⟨Z441,Z4069,Z441,Z441⟩,Z1582,Z2432,Z3531⟩,⟨⟨(R Z678 u30 30),Z4137,(R Z678 u30 30),(R Z678 u30 30)⟩,Z1831,Z2659,Z3733⟩,⟨(R u84 Z950 84),Z2028,Z2886,Z3884⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4004 u86 86),(R Z164 u20 20),(R Z164 u20 20)⟩,(R u123 Z1386 123),(R (R Z2325 u105 105) u125 125),Z3372⟩,⟨⟨Z512,Z4089,Z512,Z512⟩,Z1605,Z2470,Z3596⟩,⟨⟨(R u71 Z736 71),(R Z4153 u114 114),(R u71 Z736 71),(R u71 Z736 71)⟩,(R u37 Z1873 37),(R u37 Z2716 37),Z3775⟩,⟨(R Z1049 u5 5),Z2061,(R (R (R u57 Z2929 57) u58 58) u59 59),Z3914⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4037,(R u7 Z315 7),(R u7 Z315 7)⟩,(R Z1471 u30 30),Z2366,Z3427⟩,⟨⟨(R Z568 u44 44),Z4105,(R Z568 u44 44),(R Z568 u44 44)⟩,(R u37 (R u1 Z1678 1) 37),(R u57 Z2506 57),Z3651⟩,⟨Z773,(R u101 (R Z1904 u69 69) 101),(R (R Z2802 u86 86) u114 114),Z3818⟩,⟨(R u7 Z1139 7),(R (R (R Z2167 u74 74) u105 105) u122 122),(R (R (R Z3076 u44 44) u58 58) u59 59),Z3932⟩⟩,⟨⟨⟨(R u7 Z342 7),Z4053,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1555,Z2388,Z3465⟩,⟨⟨(R Z621 u5 5),(R Z4121 u114 114),(R Z621 u5 5),(R Z621 u5 5)⟩,Z1749,Z2613,Z3699⟩,⟨Z803,(R u101 Z1940 101),Z2837,Z3841⟩,⟨Z1191,Z2253,(R (R Z3232 u59 59) u64 64),Z3950⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2226918 ok2226918)
