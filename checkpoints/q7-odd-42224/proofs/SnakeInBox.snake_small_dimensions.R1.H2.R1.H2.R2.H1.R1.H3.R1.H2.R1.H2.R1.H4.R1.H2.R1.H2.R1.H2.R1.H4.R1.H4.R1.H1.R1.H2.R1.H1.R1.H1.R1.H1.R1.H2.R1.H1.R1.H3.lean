import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2478474 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 1450033) (lf 1612349146718330950) (lf 139648446742556)) (node (lf 10403094675) (lf 106115691405471) (lf 15906709681) (lf 139650460008506)) (node (lf 121506572230805) (lf 6510223437) (lf 3244303) (lf 121506572230805)) (node (lf 6641602578041397330052) (lf 16846119067) (lf 3187075) (lf 6641602578041397330052))) (node (node (lf 13221568645) (lf 12148170899) (lf 16712016101) (lf 138549740404776)) (node (lf 117108257235077) (lf 1728707) (lf 1024085) (lf 15302418532)) (node (lf 14966579351) (lf 121510599237781) (lf 3375401) (lf 14966579351)) (node (lf 6715398561535624495238) (lf 139103053717661) (lf 11543830572) (lf 6715398561535624495238))) (node (node (lf 22541666230281) (lf 1396149973103861782) (lf 139104127639781) (lf 12080144436)) (node (lf 118209782145171) (lf 12101532535098593296452) (lf 16846250171) (lf 2031823)) (node (lf 123708011454617) (lf 972895731106496662) (lf 3391803) (lf 123708011454617)) (node (lf 1044931881915941000) (lf 140202833862815) (lf 2031751) (lf 1044931881915941000))) (node (node (lf 1433759) (lf 1126004372998078634) (lf 69826438291503) (lf 117659958689846)) (node (lf 972861642219094152) (lf 14027432077) (lf 140204511707358) (lf 125359358771296)) (node (lf 24741763391493) (lf 136904298930391) (lf 3375457) (lf 24741763391493)) (node (lf 1062946280693907596) (lf 15504023779) (lf 126454038577176) (lf 1062946280693907596)))) (node (node (node (lf 1597573) (lf 106114751783081) (lf 1071984270166999206) (lf 102265856147496)) (node (lf 1220629) (lf 140200686117047) (lf 1071986469257216176) (lf 14362869846)) (node (lf 1302559) (lf 15101206673) (lf 3375385) (lf 1302559)) (node (lf 56627600613411) (lf 68725987057741) (lf 3506557) (lf 56627600613411))) (node (node (lf 13221666949) (lf 12550824099) (lf 16040960235) (lf 102266124582956)) (node (lf 117110136283269) (lf 6778691653) (lf 696373) (lf 16913031292)) (node (lf 53328528793625) (lf 972894631594852500) (lf 3522857) (lf 53328528793625)) (node (lf 1384489) (lf 9298167940976811344028) (lf 1572999) (lf 1384489))) (node (node (lf 92919001391241) (lf 105015642841255) (lf 15906676941) (lf 117659824472116)) (node (lf 1253401) (lf 1695949) (lf 14020102025498287898684) (lf 123159530176596)) (node (lf 1306066984232058915) (lf 5973401685) (lf 3375433) (lf 1306066984232058915)) (node (lf 58827831877675) (lf 8265145767599913156766) (lf 92369177608216) (lf 58827831877675))) (node (node (lf 1187857) (lf 33539064438813) (lf 16040943791) (lf 16644489270)) (node (lf 32437539397651) (lf 15906611405) (lf 1148555359906676926) (lf 126459138850916)) (node (lf 55528357404677) (lf 136904298930329) (lf 3539297) (lf 55528357404677)) (node (lf 7449468967) (lf 15504007331) (lf 92369446043676) (lf 7449468967)))) (node (node (node (lf 1597587) (lf 106114751766673) (lf 7047274597) (lf 11274936360)) (node (lf 29139004497941) (lf 9371806279240076607646) (lf 2056419) (lf 2031808)) (node (lf 10805829787) (lf 14295916691) (lf 3490073) (lf 10805829787)) (node (lf 56628540137507) (lf 139103053766869) (lf 3441023) (lf 56628540137507))) (node (node (lf 319495) (lf 99517816152213) (lf 9224444023324234498218) (lf 123156845821996)) (node (lf 47830433718291) (lf 117111747289221) (lf 16712007896) (lf 14362001487)) (node (lf 53328528744465) (lf 1540282755513507862) (lf 3506485) (lf 53328528744465)) (node (lf 89464347826477860678582280) (lf 69825498701915) (lf 14228185172) (lf 89464347826477860678582280))) (node (node (lf 24740957888517) (lf 104465886920854) (lf 15906480301) (lf 16644472884)) (node (lf 84628054252200188107210760) (lf 1794255) (lf 16980476124) (lf 138552693194836)) (node (lf 11476983971) (lf 5973401625) (lf 3244363) (lf 11476983971)) (node (lf 1053944579064430763) (lf 106390194929471084095537184) (lf 102264782405656) (lf 1053944579064430763))) (node (node (lf 10805715081) (lf 1564735) (lf 140203773485287) (lf 13893058618)) (node (lf 120407194820755) (lf 647239) (lf 3252619) (lf 16644882534)) (node (lf 99517413531813) (lf 1794139) (lf 3457383) (lf 99517413531813)) (node (lf 16040468655) (lf 130307766132901) (lf 13087506460) (lf 16040468655)))) (node (node (node (lf 2483200005) (lf 12953460881) (lf 136904835916005) (lf 123156577386536)) (node (lf 99516071190675) (lf 106115624206496) (lf 1859763) (lf 14228676692)) (node (lf 10671579287) (lf 1744981) (lf 3391773) (lf 10671579287)) (node (lf 100617059360931) (lf 123709890928797) (lf 10201653272) (lf 100617059360931))) (node (node (lf 1630343) (lf 99517749035156) (lf 59930162339885) (lf 138550008840236)) (node (lf 47832446984211) (lf 1630279) (lf 16980598971) (lf 15301640271)) (node (lf 106113677893785) (lf 122610110881943) (lf 3473719) (lf 106113677893785)) (node (lf 792726454291169416) (lf 140202833862875) (lf 15301640199) (lf 792726454291169416))) (node (node (lf 1302673) (lf 1414164371881812010) (lf 139104127393965) (lf 12886392886)) (node (lf 88520954912905) (lf 1925339) (lf 1720445434923302974) (lf 126458199326806)) (node (lf 1351717) (lf 6510288921) (lf 3424599) (lf 1351717)) (node (lf 59926672416805) (lf 123709890961569) (lf 13892780056) (lf 59926672416805))) (node (node (lf 14027071633) (lf 69823216705583) (lf 16040960209) (lf 125356808634426)) (node (lf 18143888236565) (lf 1695943) (lf 3522821) (lf 17047683198)) (node (lf 99517413499013) (lf 14967070931) (lf 3342703) (lf 99517413499013)) (node (lf 12819226791) (lf 1044961022799544484) (lf 125354795368476) (lf 12819226791))))) (node (node (node (node (lf 1106053) (lf 26941189365801) (lf 1612349146718330918) (lf 94569274638376)) (node (lf 14161191059) (lf 140200686117051) (lf 15638077617) (lf 1597632)) (node (lf 121506840682645) (lf 53331750395921) (lf 3326223) (lf 121506840682645)) (node (lf 8412490009117514285188) (lf 53332555816989) (lf 3219847) (lf 8412490009117514285188))) (node (node (lf 10000375941) (lf 12550856883) (lf 15638241449) (lf 139649252048936)) (node (lf 117110136316053) (lf 1859779) (lf 1024053) (lf 15436636262)) (node (lf 14966841503) (lf 119311307415701) (lf 3408169) (lf 14966841503)) (node (lf 8486285992611741450374) (lf 139103053652125) (lf 12080701492) (lf 8486285992611741450374))) (node (node (lf 2751602697) (lf 1396146674501730326) (lf 130307900350637) (lf 13087703092)) (node (lf 118209782210711) (lf 12101532535097922191368) (lf 16846119099) (lf 16913129596)) (node (lf 123708011454609) (lf 999917878962077846) (lf 3440955) (lf 123708011454609)) (node (lf 1400875) (lf 140202699612375) (lf 16912539772) (lf 1400875))) (node (node (lf 1695903) (lf 1126004372998078618) (lf 13503516619794991923246) (lf 123157516910646)) (node (lf 972865490711134344) (lf 14832738501) (lf 140204511707326) (lf 126458870415456)) (node (lf 55528357437477) (lf 136903762043033) (lf 3440993) (lf 55528357437477)) (node (lf 1062946280693858444) (lf 15772459235) (lf 16644243480) (lf 1062946280693858444)))) (node (node (node (lf 1204359) (lf 11879702697) (lf 1044962122311188646) (lf 12886278184)) (node (lf 15944596496403) (lf 140200686117039) (lf 130857723101360) (lf 15033958496)) (node (lf 4228128799) (lf 1008921229322190992) (lf 3408153) (lf 4228128799)) (node (lf 30239724216359) (lf 68725987057693) (lf 3359103) (lf 30239724216359))) (node (node (lf 13221798021) (lf 12550824083) (lf 15906726059) (lf 13087637548)) (node (lf 7822122132367603810436) (lf 5704818693) (lf 16712007896) (lf 17047249022)) (node (lf 18143888220177) (lf 990909030104334484) (lf 3375413) (lf 18143888220177)) (node (lf 89464347826477860678582308) (lf 9298167940976811278492) (lf 1597575) (lf 89464347826477860678582308))) (node (node (lf 684626317392527492) (lf 104465887019174) (lf 15906676909) (lf 123157382692916)) (node (lf 84628054144109948558278664) (lf 1679555) (lf 139105000063196) (lf 125358553464916)) (node (lf 11208532131) (lf 48934106603545) (lf 3457353) (lf 11208532131)) (node (lf 102815948431523) (lf 9371954918371161129118) (lf 94568200896536) (lf 102815948431523))) (node (node (lf 5436088337) (lf 68723570860077) (lf 17114718439) (lf 138550679928886)) (node (lf 10404368998033204142098) (lf 14832738445) (lf 70927023841377) (lf 16644866148)) (node (lf 99517145063587) (lf 1008925627905638552) (lf 3539301) (lf 99517145063587)) (node (lf 11879702699) (lf 15772442787) (lf 100066027552796) (lf 11879702699)))) (node (node (node (lf 1597603) (lf 12953460909) (lf 7047274537) (lf 13892911144)) (node (lf 46731190542357) (lf 12953567408) (lf 2056403) (lf 16913006716)) (node (lf 10805829783) (lf 14698602707) (lf 3522841) (lf 10805829783)) (node (lf 56628540203047) (lf 121510733455517) (lf 3473791) (lf 56628540203047))) (node (node (lf 1122439) (lf 12148162724) (lf 1941613) (lf 125355869110316)) (node (lf 30238650343447) (lf 125908377182341) (lf 17114833147) (lf 14362992726)) (node (lf 106113677910173) (lf 1540279456911376406) (lf 3359031) (lf 106113677910173)) (node (lf 89464347826477860678565896) (lf 69825498701911) (lf 14362402902) (lf 89464347826477860678565896))) (node (node (lf 918828891648401540) (lf 31339772813353) (lf 139104127590605) (lf 138550545711156)) (node (lf 84628054252200188107194376) (lf 1925327) (lf 2089087) (lf 139652204838996)) (node (lf 12013854883) (lf 6510288981) (lf 3178833) (lf 12013854883)) (node (lf 1053944579064422562) (lf 106390194929469984315408416) (lf 12886147096) (lf 1053944579064422562))) (node (node (lf 11879456905) (lf 34638576148527) (lf 140203773452463) (lf 116560715481146)) (node (lf 120409073868947) (lf 778319) (lf 3350935) (lf 138553901154406)) (node (lf 99517145063557) (lf 14967087323) (lf 3506535) (lf 99517145063557)) (node (lf 11745452199) (lf 130307497435301) (lf 13892812828) (lf 11745452199)))) (node (node (node (lf 78582687194285503361908741) (lf 12282405043) (lf 128108608659625) (lf 125355600674856)) (node (lf 99516339626131) (lf 12953452704) (lf 1728691) (lf 14362894422)) (node (lf 12819095707) (lf 12544200349672429617172) (lf 3440927) (lf 12819095707)) (node (lf 127005338427555) (lf 139103322218701) (lf 10470088732) (lf 127005338427555))) (node (node (lf 22541666164741) (lf 12148048020) (lf 15906726117) (lf 100067638165556)) (node (lf 100615582834835) (lf 6912925767) (lf 17114816747) (lf 15302516836)) (node (lf 106113677893777) (lf 119311441649815) (lf 3506487) (lf 106113677893777)) (node (lf 1044931881915957412) (lf 123710025195679) (lf 15301927012) (lf 1044931881915957412))) (node (node (lf 1433745) (lf 1414164371881811994) (lf 9298226494919463764140) (lf 13087719478)) (node (lf 119307817394325) (lf 1053962173398220994) (lf 1720444884026638398) (lf 16644751446)) (node (lf 24741763391523) (lf 123709622509781) (lf 3473751) (lf 24741763391523)) (node (lf 97318390292645) (lf 1013431976714764448) (lf 116558433779736) (lf 97318390292645))) (node (node (lf 14027202705) (lf 69823216672799) (lf 16040960177) (lf 126456320278586)) (node (lf 85837127663781805736280084) (lf 1827023) (lf 3547567) (lf 139654889193596)) (node (lf 125906229502117) (lf 16846151899) (lf 3482023) (lf 125906229502117)) (node (lf 16040452263) (lf 1062975421309026468) (lf 126454307012636) (lf 16040452263))))) (node (node (node (node (lf 1204357) (lf 26941055115281) (lf 1612345848116068390) (lf 98967321215016)) (node (lf 10403111059) (lf 106115691372719) (lf 130857723298000) (lf 1695936)) (node (lf 990879889489084564) (lf 6510223377) (lf 3490065) (lf 990879889489084564)) (node (lf 1368103) (lf 68725987057749) (lf 3375485) (lf 1368103))) (node (node (lf 13221601413) (lf 12282388643) (lf 136904835899561) (lf 98967589650476)) (node (lf 99516339626117) (lf 1613893) (lf 827477) (lf 2031683)) (node (lf 1318945) (lf 990910679573217476) (lf 3457321) (lf 1318945)) (node (lf 8486322021408760414342) (lf 9298167940976811344076) (lf 12214919222) (lf 8486322021408760414342))) (node (node (lf 2751668233) (lf 11437260579666835849238) (lf 139104127639725) (lf 13893009460)) (node (lf 6715326495144419672198) (lf 12101532535098593296392) (lf 9372081034554964132026) (lf 17047347326)) (node (lf 8264866511433774596240) (lf 999917328870719638) (lf 3522875) (lf 8264866511433774596240)) (node (lf 32438747504683) (lf 140202699612319) (lf 17046757502) (lf 32438747504683))) (node (node (lf 1695919) (lf 1126004372998013082) (lf 16040943847) (lf 125356540198966)) (node (lf 1269787) (lf 15906480325) (lf 140204511576254) (lf 16644833376)) (node (lf 55528894308389) (lf 136904298930389) (lf 3490145) (lf 55528894308389)) (node (lf 7449485359) (lf 15369789603) (lf 138548666662936) (lf 7449485359)))) (node (node (node (lf 1335431) (lf 12953460911) (lf 1071984270166769830) (lf 11274838056)) (node (lf 46730922074131) (lf 140200686117023) (lf 130857454665904) (lf 15302393956)) (node (lf 6375612447) (lf 14430150867) (lf 3424537) (lf 6375612447)) (node (lf 56628003282983) (lf 123709890978005) (lf 3383707) (lf 56628003282983))) (node (node (lf 73735) (lf 1482805) (lf 16040943787) (lf 13892943916)) (node (lf 1237015) (lf 6778560517) (lf 2040040) (lf 14227767375)) (node (lf 53328528777241) (lf 1761367) (lf 3391797) (lf 53328528777241)) (node (lf 89464347790445215167578120) (lf 9298167940976408625308) (lf 1695879) (lf 89464347790445215167578120))) (node (node (lf 756683911430455428) (lf 104465887019158) (lf 16980484301) (lf 125356405981236)) (node (lf 84628054252200188107210772) (lf 1794253) (lf 16980590828) (lf 126458065109076)) (node (lf 11476967587) (lf 6510288983) (lf 3490121) (lf 11476967587)) (node (lf 837765199746654370) (lf 1843297) (lf 98966247473176) (lf 837765199746654370))) (node (node (lf 82209907429036952849055752) (lf 33538661785629) (lf 16040911023) (lf 139650191573046)) (node (lf 102815008792731) (lf 15906480269) (lf 3195139) (lf 138553766936676)) (node (lf 99517413499043) (lf 1117015867454570648) (lf 3359079) (lf 99517413499043)) (node (lf 11879702695) (lf 1876069) (lf 102265050841116) (lf 11879702695)))) (node (node (node (lf 873787397950718084) (lf 106114751733905) (lf 7047258153) (lf 116559507521576)) (node (lf 46732801155093) (lf 12953567392) (lf 2056371) (lf 17047224446)) (node (lf 12819112095) (lf 14430134419) (lf 3244315) (lf 12819112095)) (node (lf 127004935774371) (lf 139103053766813) (lf 3506559) (lf 127004935774371))) (node (node (lf 1237127) (lf 12148162708) (lf 59930565189677) (lf 126455380754476)) (node (lf 47830836387863) (lf 954875284410613892) (lf 16980599019) (lf 15033172047)) (node (lf 106113677910169) (lf 12617996333166656798742) (lf 3408183) (lf 106113677910169)) (node (lf 128104447402149) (lf 53332690001951) (lf 15033171975) (lf 128104447402149))) (node (node (lf 9961593105864873607174) (lf 31339772715033) (lf 139104127590573) (lf 139650057355316)) (node (lf 88520954929301) (lf 1794243) (lf 1720445434923434078) (lf 123159664394326)) (node (lf 12013887651) (lf 53332287332377) (lf 3391829) (lf 12013887651)) (node (lf 1417261) (lf 123710025179297) (lf 13087473688) (lf 1417261))) (node (node (lf 14026940553) (lf 34638576148511) (lf 9372022478413690945710) (lf 117660227125306)) (node (lf 981871590655615122) (lf 909391) (lf 3391749) (lf 139653412798566)) (node (lf 125906229469349) (lf 16846135515) (lf 3539303) (lf 125906229469349)) (node (lf 12819226795) (lf 1062977070778040516) (lf 117658213859356) (lf 12819226795)))) (node (node (node (lf 10000343173) (lf 12550840499) (lf 16712016103) (lf 126455112319016)) (node (lf 117110136283283) (lf 1614019) (lf 137454121795762) (lf 15033983072)) (node (lf 14966579355) (lf 119311307530437) (lf 3359011) (lf 14966579355)) (node (lf 127005875298467) (lf 139103053717709) (lf 11274616839) (lf 127005875298467))) (node (node (lf 1677795333) (lf 1499191) (lf 16980484331) (lf 102266661453876)) (node (lf 118207768879251) (lf 963883583311200390) (lf 17114816731) (lf 15436734566)) (node (lf 123708011454621) (lf 999917878962176198) (lf 3522871) (lf 123708011454621)) (node (lf 1044928033423917192) (lf 140202833862871) (lf 15436144742) (lf 1044928033423917192))) (node (node (lf 1302663) (lf 1414163272302936090) (lf 1957999) (lf 13893025846)) (node (lf 119307817394313) (lf 14832771277) (lf 140204578824415) (lf 138552827412566)) (node (lf 55528357404707) (lf 136903762043093) (lf 3490135) (lf 55528357404707)) (node (lf 792728653582860428) (lf 1013431976714698912) (lf 123155503644696) (lf 792728653582860428))) (node (node (lf 1234000593027235859) (lf 106115691405495) (lf 16040927409) (lf 16644522042)) (node (lf 85837127663781805736230924) (lf 1958095) (lf 3162383) (lf 85837127663781805736230924)) (node (lf 125905692565637) (lf 14967070875) (lf 3252619) (lf 125905692565637)) (node (lf 16040583343) (lf 1062977070777794724) (lf 16644276252) (lf 16040583343))))) (node (node (node (node (lf 1335429) (lf 106114751783085) (lf 1071984270166999238) (lf 100066832859176)) (node (lf 7748434236364146507923) (lf 106115691372703) (lf 130857723297968) (lf 14228652116)) (node (lf 990879889489084556) (lf 12396644407632502292496) (lf 3522835) (lf 990879889489084556)) (node (lf 30239321546787) (lf 53332555767837) (lf 3416479) (lf 30239321546787))) (node (node (lf 11074183301) (lf 12282388627) (lf 16712016041) (lf 100067101294636)) (node (lf 117110136348821) (lf 6778626117) (lf 827445) (lf 2031811)) (node (lf 53328528793629) (lf 990910679573217428) (lf 3506473) (lf 53328528793629)) (node (lf 8486322024707295297670) (lf 8265136760400524181660) (lf 12483354682) (lf 8486322024707295297670))) (node (node (lf 92919001325701) (lf 1396149973036613654) (lf 16980484325) (lf 116560312827956)) (node (lf 7895918115861830975622) (lf 12175328519692063703106) (lf 2072701) (lf 117661971955796)) (node (lf 1335331) (lf 1777753) (lf 3547567) (lf 1335331)) (node (lf 32438613270563) (lf 140202699579551) (lf 85772107743256) (lf 32438613270563))) (node (node (lf 927837191354318982) (lf 1126002723126591642) (lf 17114718443) (lf 126456051843126)) (node (lf 32437673631771) (lf 13758931085) (lf 140203706269886) (lf 138553498501216)) (node (lf 55528894341157) (lf 136903762026649) (lf 3514795) (lf 55528894341157)) (node (lf 7449468971) (lf 15772475619) (lf 139648178307096) (lf 7449468971)))) (node (node (node (lf 1335443) (lf 106114751766697) (lf 1908841) (lf 13087604776)) (node (lf 15944596496389) (lf 140200551833759) (lf 129757943038128) (lf 15436611686)) (node (lf 86441664369572614550798358) (lf 14698586323) (lf 3473689) (lf 86441664369572614550798358)) (node (lf 56628540153895) (lf 139103322218715) (lf 3408255) (lf 56628540153895))) (node (node (lf 188423) (lf 11363464596172608667668) (lf 16846250155) (lf 116559775957036)) (node (lf 30238247673875) (lf 125908377247941) (lf 2040024) (lf 14228774996)) (node (lf 53328528777233) (lf 1540282755513507910) (lf 3473717) (lf 53328528777233)) (node (lf 89464347826474012186542088) (lf 1826911) (lf 14227767303) (lf 89464347826474012186542088))) (node (node (lf 24740957921293) (lf 100617260679318) (lf 16980484269) (lf 126455917625396)) (node (lf 84628054252196339615170568) (lf 1925325) (lf 16980590812) (lf 16644735060)) (node (lf 12013838499) (lf 53332287348761) (lf 3195211) (lf 12013838499)) (node (lf 1053937981860438178) (lf 70925010214945) (lf 100065759117336) (lf 1053937981860438178))) (node (node (lf 10805715085) (lf 68723570745373) (lf 17114718383) (lf 13087752250)) (node (lf 102814874558611) (lf 663631) (lf 3227907) (lf 139653278580836)) (node (lf 125906229436579) (lf 1117015867454554264) (lf 3408231) (lf 125906229436579)) (node (lf 12819243183) (lf 13134568226422339960868) (lf 12886179868) (lf 12819243183)))) (node (node (node (lf 1089541) (lf 12953460905) (lf 15638257893) (lf 117659019165736)) (node (lf 46731190509573) (lf 106115624206496) (lf 1859795) (lf 14227767363)) (node (lf 14966595743) (lf 14698569875) (lf 3375389) (lf 14966595743)) (node (lf 127005338443943) (lf 139103322218709) (lf 3539327) (lf 127005338443943))) (node (node (lf 1368199) (lf 99517749035156) (lf 68726792478765) (lf 16644407340)) (node (lf 47832447000599) (lf 1026932878448541828) (lf 16980599003) (lf 15034081376)) (node (lf 123708011454623) (lf 122610110881991) (lf 3424567) (lf 123708011454623)) (node (lf 128104984289445) (lf 69825498701855) (lf 15033491552) (lf 128104984289445))) (node (node (lf 1187975) (lf 31339638497305) (lf 130307497500845) (lf 102266795671606)) (node (lf 119307280507029) (lf 1925315) (lf 1720445434923434046) (lf 125358687682646)) (node (lf 8338730055520019054755) (lf 5973385241) (lf 3359063) (lf 8338730055520019054755)) (node (lf 26941055131685) (lf 123710025113761) (lf 10201194520) (lf 26941055131685))) (node (node (lf 11879587985) (lf 69823216705591) (lf 16040960233) (lf 123157785346106)) (node (lf 1286173) (lf 1712335) (lf 3482023) (lf 16913465468)) (node (lf 125905424130181) (lf 14832853147) (lf 3211631) (lf 125905424130181)) (node (lf 16040452267) (lf 1062977070778040484) (lf 123155772080156) (lf 16040452267)))) (node (node (node (lf 11074084997) (lf 12148170915) (lf 136904835915945) (lf 16644374568)) (node (lf 99516071190661) (lf 1630403) (lf 1024101) (lf 15301640259)) (node (lf 12819095703) (lf 121510599237829) (lf 3391779) (lf 12819095703)) (node (lf 127005875364007) (lf 121510330736797) (lf 11275395112) (lf 127005875364007))) (node (node (lf 2751537157) (lf 1396149973103861798) (lf 15906726061) (lf 12886376500)) (node (lf 100615985488019) (lf 1035941177349128326) (lf 17114816699) (lf 2031695)) (node (lf 106113677861009) (lf 999917878962176150) (lf 3359035) (lf 106113677861009)) (node (lf 1044931881915957384) (lf 123710025162911) (lf 2031623) (lf 1044931881915957384))) (node (node (lf 1433735) (lf 855786745484361882) (lf 69826438324327) (lf 116560447045686)) (node (lf 972865490711134356) (lf 15906513101) (lf 140204578693311) (lf 139652339056726)) (node (lf 29140078370853) (lf 119311441764505) (lf 3539287) (lf 29140078370853)) (node (lf 1062946280693907620) (lf 1013431976446263456) (lf 125354526933016) (lf 1062946280693907620))) (node (node (lf 10134659219) (lf 106115691405487) (lf 15906709713) (lf 138550948364346)) (node (lf 88521223397525) (lf 1712209) (lf 3211535) (lf 88521223397525)) (node (lf 125906229436549) (lf 14698569883) (lf 3449251) (lf 125906229436549)) (node (lf 8781505959783715651750) (lf 1892455) (lf 138548935098396) (lf 8781505959783715651750))))))
set_option maxRecDepth 524288 in
private def p2478474 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x4c008855c8557004c2d44097812e0144155803f02c213d2321c0130022161a315c1c509d9183e06785330ee517c629d851b066517560c3815b035d12ae20c83e105cb0fe41fb82e5009901b620e84aa809f013c182806c8b8b058c0d945c38c22183427645b787c612722d9c2e905ca0caa2d5c4c30b56098a2d8c4bf04c116b624d832a8b5703cc16a45a98022166a2d0c29d0655167e0058704802b16dc00a45998b8617522c6c5990b19161e2e085868b0716942c145818b5216022bdc5a30af5166e2d886988ae316cc2b845678b7a159a2aec59b0ab915362dd854c8a9717142a545478b3e151a2a0c5a10a810b6e2d682da853f00e414f4151806e054215ec2f905790afe17c82be85b716ac16d401380260b6a004c00905b5004600882da802b1a7400a45d58d5200522c6c5d50029161e35380148b07196c00a45818d0600522bdc643002915c634d80148acf1a8c00a455d8be200522a6c6a10029152e35580148a8f183c00a45418c56005216ac2d500290a7e14f801485430a8400a42cb8596005214ec29d00290a8e15180148a53160c3b840558b02015203ec54700f9006e2a3801a8a3f151c29444fd8b0e13f227ac58709e914762c3854080db159c036451b8ace1572283c5670a9914162bd85708a0315ec2a541498b1a14740a444fd8a3e0522087c51b021d01f6283807c80db1414036405589fa015227cc50100a9006e27c801a89eb13d400d40fd84d203f2076c75b01d91c1600887048f3700bc3d342c785ea0b1a1a9c3530f351dae14e876a8f6b0d2c2a74781844609323adc2130f751d6610f875a88c70bd4231430785de0c1a185c2fd0f690ad610f8758809b0a7415a403380660132025c033009507ce17b830a818f00d406340c5806a03120a8c1f302a1068e01b81a2834300dc0d041a7806e069a1e5c2fb07950ade14e82b687930bec1e442bd853e0af223ac2fd08e9069601b81a4857f0a7c15f442d83ee10b206cc03301b1040608087808aef0a2414c454f816e0cc22a2c1d303b914fe0c781ae8a2b151c2a244ef8b1a14fa0f7c07703dd03ae060824c800303ac00084ef0a290b1e16384630a9e160c2bb40c3818609323dec49509c9078617482eb03c10b7616e82e9091503b63dd84bf050608343bb80ed04be098c114842d09c511c602d80590521099623884e284bf099424a825e86ef0dd41bb82628d0319dc34083b30ce91eee1418296875b119c21f848a804300841fc4215850e0a140334209842a08221d4c3ad059a0ea23dcc3e10f651ede05683af067d1ed61f083e308e910b621681ce8f6711ac20347b1865e155c2a447af889a132a06cc071003a036402547ad884e12c23d5c30505891ea611b849b06511e9e05980af09d91e661b084ae848302dc120478f857610123b6c211040e019a2c4c12d07a515fe1b284ae8a270d643c745118b121442286c57f0a1913ee27d851289ff13fc02a457d89661b14355876d089a12cc3cc86d30d561b142be47a582ca095c281c22f0a06034a3d1c0a304691496053823489ef13dc2924705892a003c03f8705049e07e412647a182ea08ca3cfc17b04711e6625987990df11e7620b83f68f37024c3c74799896612943cbc7250ddd1e56060824e8f2714942bd850e86370d4c154831a8f230d8c257478f825a0114069478d86d212ba3c5c18b04e608fa3c4c5670a211e1e0c7823e8f0b063c20981ae8ed71dac26682e30ed91dfe1c8877e8aaf16342ab4783844609f4131478181020ddc07a477f861e0caa3bec17705660fe23bdc46507ce101a3bcc43b07c60fd2050c0a106511dde10c820d00cd1dae26884cf087a11343b5477583f607c40df477384ee09023b8c54f058d1d3e13f874e8edf0ecc26c476d896a1dae25b82da8ed30a2c14680668ecf06fc0a581c08ecb09f41264763841606fa3b0c65109521b3a3a9c7530c8e1d7e252864c8ebb0f841fa475b82da08e23acc16d046514662c385188eaf0a3c126475585ca0b8c2654753894e12a436547518512138a3a7c28100cd16262b3858883df07bc08a806684130824033474d82d608ca3a5c21f04651d2622784cc8afb133426884b50af91d1e04e80868e8b088404c82348e87087411946998d3200523a0c5b10d5e019a043c311010d19be33785a700291cfe0ba823a8e7b085c246473b883212aa39cc58b0ac11cde17184d08e6b1c1c290411d823a03d2399c35d095d1cc613b84d88a6714cc2c685088e5f015416384ff0b06153a396c24b049e047c063431d892e0c741fc472b884212aa391c3650e451ca61d084ce8e4f12cc2664725884212b2391c397064d1c8620c84ac8acb159c2b2471f861a0d0238ec221013a08d229ec4fb0a79162e2c6858a8e37086c126471987660f4238bc5910a6f15fc29b45598afe156238ac18f080514b6186833c8a0714b42c3850a89e7015427985028e270e2c1e8415182a2069a388c1370286019a386c4210e191c3e225817b07ed1c3622583f68e17078c0f0814d03a51c261b384ae8adb16342b647078b1a14ca382c015034601fc1274703800a003c0c14701884e12b207ec0fd01f6014407480e709db000402a84ed0b0613fa278c00109df13c427746ff86260d122bec391073a0b6a2aac5870aa9154600082c709de15f42a846fd82e208ca16bc2d70029) (q (ReplayFast.packedGroup 6 0xa6c149828b0f711ce61678836848f1ce412345a9857602dc2d48400866f1ecc23582bd066e138241dc71d0152163208cc329064e0b8c15b4037806a00dc127411182220a52042c085023105de0bb81c08e9b087c3a6483984ee1dba41bc2d9074d20d62a6809b0bf120ce251849f0c9920c61938325013a0a72417c1f5039d20b613e829290570a2c23784e28e2f02dc13b88270e2e1dba412c227042a2094033482985fa0bec27045118a22032a413c277048d209605f824c8233046406340e38066038a411c0df003a038a3cac60b04ae174a0ddc225053d01ce0dd8073037917ce1138794863717cc18d48218d8211042298642903f1b04226843d0c852066022835901a50a46031806505210c4e25e8312902f0a24149438387060ec41e8447388e60a2c2714815882e1d72387c4170e1d204e1d187ae83a7078c0ee843f03a51ee609d87b8900f085c0dd47bd88ca0f9c20447b98266019a3b5c4170f71062e20f820f03d205c4119823b0526087c06c828b034e06e20c3c18b030e13b23abc121018917c605b83510be11ce640384048e4707e40d0471389b21ce41e84681811613c233fc3e107ca069a33ec2890eee11f433bc75109ce125409087568ceb139c25e83c88caf044c08b86568c7b04ec09982150c7919be09687128caf1ef412645a98b520cd231ec76d052515261a0833d024201fc062430b8a76146c19842c1858210042b6854883e3123c24281f10615107e20f84ac865f15cc28d832e8c13090c29980ce89530aec19742658cfa19c413286730942129433f867908421742132c2650c7a128c253867f0cf2111c30442658952099404e80a90cdd12a633e84a90cfe128c24f863d0cf2087c0b784a3046618f22f6c21f02de08ca254c5ed084219e425286730ce21824226843d09521efc0094609899a134425a84a88bdb12b433e45a7861a1272254c6710722205a066c12d019909961328673095218f425285a70cf1174622384cd0ed612441fa45a98a3615ca2d3c2350442087c340823a8a9f109425641b3882a01140d9879301a1099640a8679094e18f4132849b0469099640a8679094e18f424f867f0ce2169c40c877f06560e742d482650c1208d4110821f047605cc16b4265902a19e4253863d04ca1f5432b42658cfa206419483670ba2011440a8679093e19fc338877f06560e742d484b50e4619dc1d085ed025a0d7433a8347016e095440980d10cf6142438385570482153c1388264903319f425788150cf2127c33f831f0f7e0c7c40a8679093e19fc33888190b52206e25a84ce9033205433c849f0cfe129c31e8755092a08d240ac8150c7a128c33f8819072212dc3ed48198ce2206c15785a9102a18f4251867f096a206433e84cb063e12ba40dc8150c7a128c33f86710efe206440d839d0b52207625a84cc90370cac24984ca903319c422084530b51204e0c785f1857617c23d4c2370f52088410f8812902f0e742d44815846a08ec38e814f0d0305fc337454f8cea1a042a7481385660a72408c35d0a591ff60fc81fb09c51ed612087fd0f69203e01380aa901b086c125476584461d923e2c7c50e35202e21084a50dd91ffe3ff880982260312403c5050a711f5e01482b6807700ec04780d28ac70894113829c816302d405884ec8a1b0954403440384aa063c201845d0fae08fa26ac50d0ac50ae62ab858b065e0ae426a47f384aa1fca403c0450826063c3c285d5048606c40b082050f352016109829a9007102c203880183f606823ffc345018a047c14a45f18be2090a3fec51b0a751fee11a823b0442087c0bd817f0a811e6637187990db11fc62fd80a50fe11fe610d82368fef095432c47f58442087c2c347f384ee1dbc38b824084eb09d413984f8862f0c5c110849c8fe317ec04d85668e1f0f8438741e9852a0a6c108876883cb029404d859a835707a40f281aa8fdf119c25d84e08fdb0fa40ce84088fd705ec11947e984ee135a059c129016603423f3c28904991f96110858286270c4c24e47e3899e1344226843d0fc312dc27a428785360a1c14a47df87ca0fea3eec6c300260024008859885571abc155465b896e12d42ec80090cb51f6e22384ca8ee3111c3b8412b808204ac06947718d76113400980090ee11f6622386328faf09c4271465b8bb212d425b865a805b00bc01680d08fab086c11a410d85420a8c24e410b8216043426c44f58c2613d23e9c45d0811164e2c98505080115560bc823a89eb002400980110a8d0a1e143877685570024155438785360a54143876c8637002427a42b985721174203409381260e1c1a9850b0aaa0c6a3e8c4cf087a1f3e22684b70f8d1f3622984410d57191435547cb8496093c08f87c980fe031a3e3c65d0026002400885828f8b093c0fc814b03451f0e10d82328f770c1418087ba8b5300242d447c18d82134421e844d0c861efe25b84ce8c87002432147bb87620edc3974149838e052234dc62d089a002434d47a7889e13423b8c0110a991d6e2be84ce8e0b191426884cf087a113425b86ab80260044004857a8d531a1426884cf096a12dc2268013002200242c046a7814a026c2c346a38442026c11a46a1899e134425a84b708b2002234ec41d09591a6e00880130a811a6638387868d071e1c39a81aa8cb7004c008858c8b53004c008866e89eb) (ReplayFast.packedGroup 6 0x70c0ab47fd82d605cc00a45a1854216823f2c3190ec11f7634883670faf1a1c25287d18e4a1a323e7c4a50dd503861d180e08f8f0b8c3628447009a00ac3ce47b78132027c2c347578e9a08d43db823287d30fa43ab46af801e1aba3dcc39d0eed00a601483f88eef0024009877681430acc05047b7804e161a274c4bd078613a20bec2b302fa0fea3d9c13f026a019a3d5c449087613b23d2c4bd0786138222bc457088613b23bbc0110b191db60048011002615323b4c4b309c501ee03d84868eaf067420546a1842e0a4a075c6a101d6161a3aac4bb0b6d1d3e1ce86c28e230b6c1fc41bb844e06ea37fc0090022004c2b846c38022002400980148d8300240c042db85660abc16d801100260a7235ec011002600242b346bb87ca127235bc4cf05d20e4427646b3888e1332357c19d0e591a86112883c86730a242728339049a094411287fd03451a1623b87508cfb0f0c37f467182960682330c46b081110be25984ce818b0c340628340867b1d5c19e4209885e055a031c0630411111603184448cbb018c3d9465780c6211a097c063025d030e03180c28317018c0c5463d80c618f2322c0630cf9190e03187b883d3018c0f445d180c61742143c063050d0e1e03183868013018c004401180c60042316c0630d41184e031876c8027018c009421580c608520f7c06303dd1766031876881db018c07645cf80c61dda2d5c0630e210dee031874e80cf018c0334325864a00a4193430b87220e7427642fd864a0c9c3aa87d685f701d403d81be85f30dec24e42f7882e1bc2169c643089618e2168c3b306150b261af87aa852316ac1314085813e08ea031c6c100c61adc2e786bb0afe1aba031c6c10b9e1aec17c82fb00c60a4435940638b9e1aec24f86c3065a195c36082fd05ee018c3428485079a109c309841d0d7a1764038865d095e0dac02283590916084c31685cf0d760b4416982c9010a19c426684d1092a0e84190831b046a04b4134864501221e9232bc6c10b9e1aec38486ae8b9f1b0403182f705fa10842424155814e1f52032c7c3101e1f52031c6c100c61c9435d40638b9e019416982c907da195c22d84ad090205543db84af04360fb40d482f900c60bec3e18235004e060c0a5824f01ae1f24148c8110d5d05560aa82930d0905563308063052205543dbc4a70c89055625c821d099e0554133465785a2113c24f86568d5f129435745cf8b9e184a3d5c0a30f511cf62118175100d1986259882882ab040411a406585a201941698661089e1dc40e78155029a129c3d545cf8b9e0bdc17e873d0d09198603282d305921b0c33081cf08b6128c2f686448cc3112c33047ab84661912330c6c3093e1aea2e7c4270d8116c628e85348adf128424f86ca812b1b2c04a85de84a7094c33444d98f6e1362234c4b90999111622c844500250e1625982e9899a0ba426742ed80861eaa16fc277047d073610e823482730e441ce87c6820f0a0c2d840538b4a19740298125027204f409d85cf0cc6041c13887690cda0bb433584eb0cd2073432f8355070a1c4c1d9856f0cc1073623481cd014e0b7c11d456f8e66128432f44698cd218ec32e80530b4a041c3dc81fd02661ddc0e684690fa2210a234c4d1090e19ac210884885db0734268881b0f9e1f72170c2b30b590b7e11a856f086107c625f882a8237123416f8486820f014c2d2865d02661ddc1494053900a211414d865d0b4a11a43f281cd0eee0a5408d81070046014c17382ed05c220d4335849f0cca19a421081f107e91f960e681050fca046c14a47e58b4a19743bb829a8fb305bc11c44698f66211c0998776839b073432f84a1107d10c610f87e4808304c402080d0839b20543ec863b107e20bc2d2865d039a04cc3dc877708d20a4c11a81f50932212c24a8430909710ec424c49f0cc9211e14d829504321da20e6c8150fb218ec41788470cd2201414d82350932125410e821f095a0734240847d0861211e106829a908b086414d47d98fb2210e251866a905f20bc05280a70136160c32f85ed10831294332482f905e20fe3ec866a905f128c31d482588760fda3ecc39507461f6440e87c6902b0e7c1c987c68fb30ba43ec4813896e0e5426747dd899e133440987d9872a1f4e21e87c6898b10f42664473843e08d2086c10d05ae0b54262440d881a101c24883e90ea211cc0d045c582da05e42cc4119882a1712062c30d0a5a15240908119000a03123ddc1850fa5195e228843f0fb916a62be8391099503ce00580f2830f0d442d440b185e61eea018c031030d00be01780b0825f002c412404f825e013a2e1c59d0b850a3e14786568b3f00142cf40f3898603ca3cec3e10f391a6e227869a8d8b111c40a41e5814e0792321c44f0fb113b63608642857f00e415f40e18d8a002441740df888a1332066c0b7069e0332038c255031e17c201fc03f09d900ce06f80e100e200ca417c6c5002600442a547b58d9e0c3436d45ab84fe099c0a681ce85b30ecc3da40f381e608ac007800505b216ac4178266907b089c2c3483784fa088c125408584fa12e4042472d806e1cb23c1c40f09590af601c82bc81870854061806680e701cc02581bc810b088c3c18085049920d61d184d08f1f0804149456f805616b227ec4110f1d06462fc80a5106905760c881c702ba101427e856e8f67))) (q (ReplayFast.packedGroup 6 0x49433381190a4e1e240da81b082331ba430e8119008a06c60d885e0836b18740228255068e034405b86d906ba1bc20d8c3670de1020638e80810152159c2f686e90362127c37941b1899e13341748173872210f435e414f8e3a1d342b38173022302a411d40ff905217b41764081852a035c33380810cf6125411a82330926035414980ff03621bcc2be84b3096e09dc0da85e1029e17ec2928133027a1b341e581110dc5053e07b8293010219ec0d886f3036a12d425b86bd01ae15f42598667092a08cc11a80ff092616f40a785e101ae199c13b80d50dc621340db871d0d9a044616c8110836f009c055839d109506d624a823501b612bc37841b1892a08cc25086cd0e3a20a424f86e8822315ac36c40ff81fe18740db84ad0de103fe12a86f10bc2036c2574081892a08d411984c101fe003c040825f0526076c0f581ce81ff130c24a8233046a009c2b3814d04be044407f82948223044407a414f85260a5410685aa81af1bc43478363043608cc11a8027095a12bc06b814f01ee02ac03f824f036a06c20a7c21b046a08cc2de85fb0fe2053c10a813b050d0d8e10d8233046a009c38e80a30ace0cd60a587330e590cbe2bf86cc81af086c11982350e8a009c06b85670e9a06c2176c23b013e159a15bc17902da159a153c6a3056a1fc42aa8566835b04b43ab411f80d61a42084c7c1098a12d418540e785360a4c09f837a81c7096c12c80e701d218aa01fc7010e1200fc39286ca807f185425386470d3a1b3401f84af0f1a1a7436683630d8e0aec19a86d30d920ecc1a3829b01b61f5432f832f103500fe10c820d0e8204d4084805d042618bc1008615066a1b4c14382950cbe0dec08f8673007e02e641180e2807f063c0b184150b5e1a5c356834706d20d8c36486c7056e0ecc15d881b104e0a9c0ae85750ae602e4230851f0a0e06b4176803e866b12bc3c684ad06c60cd414d8219041a11f424f87410da20a343b44335826a04fc3a0828b105611bc33a4331883a11ac20642b78766146c29d42a78b26136a06ac0d500fe202213cc3a103571ca42688493096e12d419585b300120ada0b2c3b3016e0d44022812d01a214242ab833080d71c0425684210d1a059434e81ab0c161a3c3ee85d30d1201c432c806b0fa906c610d87c4821f0ed407383350ab2043a0d5c4ad08421ee434641658e661aa205ac413036101ae392868d095e1aa4035827906ce174c3ca86930f8618fa035c7d10d521ccc3dc8689016a1c0430587090ba601ac3458089095a086c053841d0f9617bc34781850a26143c27e40b5816a1a2442987dd0ba619640388514816b1f7403686a880d715fc3eb405585760d4402281650822140c117852b0a6214bc2b687890a0e13dc20080cf05860b1405a82a700d606ac02a47b9894e18fa354c4a50d0d1a4e38087f70c1514f611a82790465145634e868e89af145429e823f04b2061440341f987221ee20dcc1f90371018610d80610f9509e6354863f0d26129c34641e784f209640f384d68d271a4440186930d52128c31f444589a2133c25b844490e30c8425746a9804e02742c0816f0d1a21c424f86a90d2521c619084af0d211cae21e881c8d6f05fc0b782a0818f044c06344f582ea108c0e0414f8296053c1254449872213d2062c2db089101b61ae872b00da0afc06244c5898a1ada36ac6c906ba1b520c3c4e309ca0ebc22e818690df029404d854a90db10f434d456b857e0d1222bc4a50dc10fbe21e8770878b0f14272415b8ad60fba030c061034505260ad818902910df622b8636823b0df408e460d8d4a1c0430646178db61c0430b41c7838e0962431c4b70021099e260826685cf0044055402585ce00923e4c4b50ed91c6643184d088570d3c38c42d1816e0d3c168406184361f2c03081f90f921c6a168c2d104810c1e10d830684cf10ac133486b894a1b222fac5f50bd601c42fd47578122140a2dbc0a9013a161a2a9c4c10b6d0c1e38e875680ab01542a98306889311241fa48698152027400a486789861272331c6d50cc601c437144d98b161c1c26c87729063171431c4325864a20c2432c21d0a4903161ae80c483cb08ec119821f03c920961f18824805700ac14e47d3889a1f4a431c44d0cb51d3e04f817f046d00a601482e486070bd418146af844a1aba1cbc3970e9d0b4e1f682d28863086c218486180e219920d8c045036120560bc816d0b0d0d261a484a88f7705d440a416b8f7605c40b581730a811eee301817902da151a026c7070b160b7c3dd84d6804b009402646a78d4e17f218ac31501820cfa0fbc1e105d60b740fb870a90bf212c009485d8e9a08ec11a817302e208842a0485b843a098237ec21b0df921660fb847490af17cc055484b889a13423cac84b0f29215625c84ce90a71c04305450f8a0a143a3e3c7db0f8e1b12428c17f047502661108099046d213e3a28014909b045c1e5484b8e021a42058c1c9016116562ca851b8a3621261a684a88607118c1638579060613ca423c39105b5211625186f69087027c2aa44ab857a12aa41fc18f05bd20f611c882f82de05fc2c3482982de05fc2b3474f87221d3a40dc18f09f9200e21085d08957106425548018816101c0a5880089570f84401840b000e052c255481582fe05bc2a348118f9e1b3a407c00900991f763ee84ae900f) (q (ReplayFast.packedGroup 6 0x92e17982f105de011420987b1058908be00a857f0d7d0846180838907a5013613b804c83e309dc26b41ed85ae0a4a0f0c00302660e1c16b827f0525059e25e816683b7044c3c04083814608da00ac0150c96020c372411d8be60a140d140e383e2038c08e41af8346092a09fc3ff052604fc076414d83da19c2071c38701c5041e1f282a2802b128c00a40838106177438486c90942005204fc255107d020e00a808309421b22048c7430506041c25f829309c605340ed842c810702440418618812312bc205835d0192107c10d871d046a08cc396814b10d1020e3a681ae80ff0c4423a831c80ab0c8c11b40158d161b9402a80150dc21c2443540558dca12bc11786c90dca12b402a842508ad015637286e700aa192c117836b0d9202440f0807f04661f0c24a849b04420ba41d38373094a1b84108825f0ffe10ea03fc22f0dca1b9c1b584ad058e07840488027015601fc04182eb013e1c0a175c4ad04220fc421d872706e621341e5812305290b1e36480550c961b9c11a823b092a13341f88456845f0244373872b072d024604886e680cb08cc11a80270e06060c19a806483c31b9c04886e707460e5439586c281bf037c09a8066813f1ce422782130e4e133423484b7074e0bac0f082dd0e160cc4176401580aa192c3a285ed002a027c42841c784361d3a04fc0550c96027c42741af8e3a00543fe811080ab0154372416781da0f1402b4039838e00e206fc28705260a1423540558dce0154364880308ad024626884cf096e12d422686c280ab1b9c18c8091072e037c31881670e1217743ed8491096e1b0c16d8453106a0fd42fb8055058d059e25386e081bf111431684d1099e005422c8862812312d4048843d0995024625a80df0c621ca42fb826d06321c242ee809100aa12141b18619008a059c370844106060b1c18f83e682cf059c117852f09ee10540d7818504520f82242c25706c6186202ac09104da1c94370805504ae121202ac055090b1c0430c40558b6a1ad402a86d5095d06d605181b4836f09f44168077852a07b4089807700ad000e00181b68233000c08c40d78006035a23ac0030d6d00ae001802a81cf000c073432580060c92236c0030b4111ae00187b28593000c16440638006018a232c0030cb90436001810c87ff000c32b433780060cda061c0030185062e001818a87a3000c31e43b7800619121c3c0030c850dee001856283d3000c0f4434180061ea2143c003050d0cf6001838685af000c309429d80060a72151c00305450b5600182d48597000c16b42a180060a8210ac003059507be00182148217000c0f740ed80061762071c00301d9019e00185ce80bb000c1bd40578006019a01cc26901c500de32c80530bd500d61db810b07a1003619e8340801711bc14584e6800700e4006800b0006015c2e0805d001a002c0018057006a15c42e08547006e017e038840a80bb1c242c640578b821c94006800b0006015c02f805d0e8212942a641cf87fe073a198c3ff10b101861ff806081030cc404044638cc2020221dc3ff0ad5107e1ff8662883b0ffc2fa404d809a020220dc77b010110663e38080882f2004040440d89560202205c69d01011026357808086730ffc19c43e987d2020219bc3370101101e387808087cf1d7404043e18f7a02021dac79d01010e16362808086c7107c040434b8ed6020215cc2b901010cbe3f6808086530ffc2cf43038e7602020cdc19b0101067e0cf8080832f065c0404195832a02020cec19d01010bb6236808085b3119404042c78832020215fc41b010105461ff815083470ffc0d141a787fe069a15bc40901010a9e20580808523101c040428188d6020213cc3e70101099e1f0808084c30ffc23a41a587fe069212fc3ff057d08ae20b80808453107404042118e420202103c43b090907ae022853e826304c41e940378b8200dc2d18725094e16ea01cc7010b8100d601c80350e3e0d742e040378b4a000c21880368243128c32840b9824202e208ec4bf09c613940f5842d04c2097c115811c83d7003c114811d04c5073e0fe8474836f0a6c14a821106f5046606b813b0c860dec08c40d7852a0a6c10c837a8103020432784a701ad05de0238176836b0c341af83268367111c26841b186b201143ab408181021a3a0b9c2210e8d0596231857907620edc18182c707120f4c09884f2820f0874083410189d61fca040c08101af1ba439286f0805308ec11984990051020637880810dc612941974081893e1bcc3788081095e1c0430e80d70e66040206bc0d70cce09541e683ed01921b641b581730dea05942fd80a704f105ce217838502e61c9a080c4a50d9903fe10e81cd0e860a0408082670521020604085e10de209c401f84a50dd21d1407f408181021bc20a7c21d0f41020604087250dd10206350814f0c6a02042f08745056a0adc1764081829e18d404082a70bf5020630e80d70cce09540a7863501021b3414a85bd036216ac04986e28363081c149414f8c3a02043668295024a035c3338163029e178412a81b10de21e6414980b7069608040d941b18c3a053c2f080810d9a035c3338255052a16f4149820d0c86024c2fd414f852a16f43d98119841a0a4a040c29501ae199c2de871d029e1874040823b046a20a415b849b043e18d401583290f1e046412a81b08233) (ReplayFast.packedGroup 6 0x6ce1ac85e283570e8438280a7074206cc0d543cd897208bc33c42cd859a19a21e5c4e109c60a341cb43c9871616221dfc30d06b60c9a1dec4750471048e2718123072d04de14a8137052501de03b8292826f04dc03343958016068c1c6431f89ba0c7c033848a85a718dc16986390e4a127c31942d385a618cc1df8625077a180c3a6885d072a1c740548540877b18dc169863308160ef426684cf10da0e441ca43bd83520f241df86250c6e0b4c1de80c9092a12e42be823300ca18a40ac862704ee044a1e2c3c5099d0f261698633094a18bc39483a1078b12d425b869b09a10efe16984a70c650b4e263822f05a61332032c21b00c90c0e0d4832d00e20c0c163840c876f15dc1db84ac877b18dc1de862f0e4a129431942fd872212dc18782fc877b172c3848636872b12943174387893e1baa1bbc4a10d9d0c1e144875109ce12f41cb42cd859a1d84183830b82121bda183c2cd02410b5e246848f0852073a166c61f059a0c1c36742cd8c3e1f0c0ba87ce84130fac104849c8557117415b42a186220a82147c16507190a1642a846906ee0fba105c26707ed07d621e844883bb10f40fc41d3813a02a410a4111856a04420e3c21303a607740fa829282231c742ae8179022106f624d822100190386070843d059903863ad839501c105162388144832f1c0437c4177832e1d8a023c175000e011c0bb81c7037a082c0d3406385260a5409b806284fb04dc0a182d701da0a4a116c22d053507b6144828f03d908fe37e818a845b078c0ef806f022a0ef2085c1e90516042c2a242018d9e02ac34341db81b20a6a001c27d00060a4c0ed82d6834704dc0a18056807300e43ed418181561b3a0b0c0390d6504ae0c7804503d602d42ea8161040608140c0411980b607ca073c251044a068a055c03f045a1c943a9403f815612b421386150556191c20580e705260a6c1388115007e176c013865f08e201c408986c702b20eac0f28144804f0a140f787c30faa12bc1c38143004e04ac42b836a8227063c12a81eb0e6a08fa073c0ab0ce612b421086cb084e1854207864708160aac36982010426019c317816301ce0a5414382710cbe00fc18585da81cf080408581350226176c38d830b0cbd02ae25684270c2a1084323840b0e86087408c80d7046a0564013808901ce084c0338703026a02aa073c1250526039c416805d0bb6197c0a1825510321e4c0f542ab895a10841e282ab08d600fc138829908fa1da42b786d085570aac2ed83bf07830dac25743bf8452109c30a84210d960efc31783c1008a058c20783c90cbe09543c285210e0e15b420143c98452109c21086cb07820ce425743c189660f021e2c4210d9611bc14587690783127c36843bf884e18541148213027e0a6c40b82930bb6197c14180ed051601c403c806f0d8e0eb438583a7077d0aae25683c10da212cc3938477089a10f4270830105550f06210856e877f114421f82aa877b07d402b438185d60af20dbc837036e1d921bfc22f083105960a1813702c90de6412871081f703a404580fa86af086c24e420785b2081a08bc117053108be4018038824f08bc093434d845e1542018c22f006100be117802e865308bc2864275845e09d217cc22f0e5d0bde117852885c708bc27f42a9845e13e20c0c22f0f3503f611780fc80730aa401c87608257052c0d14097828607ba01cc2f903020b8c0bd816f02ea05642be882f0c3e18dc3a285e3065219a412a803903d60bda01cc7450bc6095425c826504ee125411a822f0a4e1e2429084ef0a460d5c2df86a501121a9c095809700710ca63ea832905ed0c2e13b818f04aa1a0a17cc2a90d9d0606171816f030212dc25a849107ea00ac39b8010830312d425b82e307e2114c00881810f9a12b4417418185c612dc25a84530012004c22a822d0302153c41042e3896e12d41f68771055212dc25a849107f61344171880e855312dc25a849509220b6c17c83fb055208cc3e642f986160e7417c834c861712d425b834d07e2125415486ab09a20c2c4388234869b12d425b82db09220fd4256882085f30fc426842a9896a12dc16d849107da1dc41fa8423045a12dc25a82db0552108408442a9896e12d424883f507f2114c22a80130d81037e06f828684ff0de417c424b86fe0e0424e422f845e1afa04cc175013108be11786ad095e12b41a387250d7209fc114422f8d7e12b415485d7045e0ef4358834d0d7e109c308824b04510ef639986be87770b1c25743b985ea1fba1d5c2eb095d0ea617984d0874f11dc3d242cd8afa13320b2c05700ce0bb4246412789d6059201cc2690071043e093810e8363095c0d841eb882607aa062c2cd0189038e14180e283b704540ed436f879a0dba0a2c3cd02890e961e683aa87470f341d3439b879a0e921b6c3cd06d90dae1e6836a83e70f340f94399879a0f2a1cbc3cd07910e3e1e683a8802b0f7c00a438d87ba00521c4c3db0029050e0a18014826f04dc00a4373871e00521b4c38d00290d961ec80148283050400a436187aa00521adc35b00290c261848014866b0f5c00a4331877e005218fc3c100290c761dd801486030ee400a42f5877a0052179c39b00290bc61cc801485df0da400a42eb86c20052163c365002904f609e801485831e3400a42a98e121afa13fc2f505e20bbc20882a90581)))) (q (q (ReplayFast.packedGroup 6 0x2542ef806d00be1b5a040c2bd010101be14482bd00de0204237809301a6031c1db40d38512039a049c00f044e06ba048c70900f31294055406f851219dc183404185ae0a62015c4231049009e01580270082014e39285de808301ac257805301b60b12013c027005700ac0e34027808200ac1008355019201ac14f805301121c940c8812d0e02102c1e982c50526009c037400380061e5c2058041005601ac02982010122000c0f481ed024a0d54044872500df186c332804504aa0f4c06982930a1209c434c4003895e0324015804106d60104029802b00d60a7c06480910006102c1e982c504be0a4c01380d50126119433e828b01da01e4037831f02160bcc0bc824505cd024e08a886f0289024603581e1032d000e035802b040201040ea8003012219b431180930c01014e18e823b02f21fec11a82210a9a00ac252859a805700ac035816d00a500ae08880630e3a00ac11d40638b5a018c19541118e1205c4257853d06ba02740548709022207840f4829f0a8e07b441d857100be160a0b8c09d0152044402084950936087c10d8431064a20ec0e982d50b020b2c0c5835d0a8e1bfc1e5807105010446088816d86820f142578495064208d2088c041022205e40b6820f00d6014c384871d02e20c94418854b05aa0854165858d0a4a0d1c1ae84eb063615c4096838b07661c4c13883d3052504463a18110819b04b421584d50199044618c804104ca1d2c03580530466079438e87090476044424d80a9107604b4192854b0b3210c41a3835d09d60e2c13b8713076615c211fc0a9013a0432107c17902da0a82031c31d00c608e206cc66b01b217920dcc41d0b8d05c61108179046211b206cc0710db9018e0bc82a0808301ac020823f03d1010625782c704021294020406189420802020c06b053e010411a87fb047608840bc854c80830eac030806301b21b5c30d82c10776010425740d982f60cd424c836480c705c4031820f0536068c06c81b8838f129410040418402010415284a10bc9010617581a900820a7c1a38089008a0b4c10e823104ca06242188023038d0b4e19a8201081601c4420418984aa02dc3074041853e0102030c1970d2a188c1dd84af07561b4c17786df053e179c16983030083086c0c4806100821f2a181c66d0606129437742d3853e08d411d822102f2152a13ec5e70cda08a403680710dbd00ae0b6802a83ef07dc169405380a60b4a11fc27d05a507b60f682d283c308fc169410b82160b4a088c11105a505f60be82d28007000c16941c7838e0b4a0eac1e105a5038e0ea80e2871b210c169406583aa019207fc1d501fd0e0620382d286cf205416943658e1a0b4a1a0c74905a50cf63cf82d281e70754079418b83160b4a19ac7eb05a50cce0ea842c863f0eb4169431d8eb20b4a17fc44305a50bee0ea845a8397072c169420f841e0b4a0c1c1d5030507460ea81d085e71c2c16941df83be0b4a0f1c1e305a5091622882d2833f113c169416d82da0b4a0bcc17905a505c60b882d2812709540494041833e068a018c04100620e0412240e982ea0d0203ec0e9011601f42af8332858b20141694285850a19e2161c46b05310ad610f87d8845f068c415800b066a0c7a109c4cf05d20e8a0eec2c303ba13320fcc4b50426176c0fc82c2842708bc15a41f788b2084c0fb87a6854b0a94161c719099d0a96152843d05e6196c26642b5894a177a152c37305e61dda0bdc17b05a50a7e15a82d2852b112c16942858dda193410e828480730e1401c884706fd096613b826b0ee616c412d416582ca123c1c6831d00cd09461bb840f0ba21bda127c7ab07ce0f8416d401382fe1fd2004c0130012004414f422d8bda1d143db81cd905e08ea0b5c6a70399040e20a87830dd501d6246811b03e60bec02d807502031d9c0d34053900a014c080838f06ca12ba080c2b5027a1a8c081823b02f208b2029c805056a075418c87090e3a1ccc109824f027a0f44432805303ca1194132816b02f217142a5858d020215c2127c8710e3a0ad411d8179042a0b541d283ba845b085416a839a844b00bc328418d84ee0962017c40b005e0634392875e805f1c9401786490e661d4a09ac2d3042608b4149402f826a17341ac81230caa0ecc2548135065a18fc2e684ad084e1814038863b0e4a19342ad850509fa06140178219041a07bc0978251018e0a52017c1230caa18fc09a85cd095a109c30280710c761c94326855b0a0a13f415d841108021174017804506b2140416282ff05860a942ac85910abe13ec19684af06d6122c11280cb0112127c329843d089a1dfc3554225824a0f3c14c82710edd04d6392864d095e0d9c09a418d8776191a0c4c33d05a500be0568641030a06240c6824f04a2089c11281ef0af601a400b802e870309ec018824283d307a416940e781ce1f9a08bc28d022e139a17ec391085d048e25787250c9a18fc1ea865305fa12cc38085cd1056181409181a307020edc31d43d58e4a20ca1e9c21305a50e060d482eb07021924038808085fb18fc32984b3105611ac1ff41238e0218140918135894a191a091c65309660fb431f813502460e743d74135881612cc26982fd0b520d7432480710c761a1425641238d561ccc09140b980b204d405c43a186b614b217bc43508720bda091c46702461fba03dc07b03e5) (q (ReplayFast.packedGroup 6 0x13ac0d9803f01230c9c19f8089014e02b4028838b025a1444264408d851e0d6c23c832507120adc0cd81a28103131c1f9832b010201f2041c1030826099c010840f092a020c1fc807d062e20ba041c10300420acc3fa81208073000c3d5826703520a44153847b00720fcc20b814b010609241494083861e000c24e8375065616dc03ec4a3044900e6133829108f20bb422e82a700061eac187829500a6131c1fc82b300720dec03e83e9021a048404e823680730c3c00181a90cd206840a9849d04fe130c1ba826504d600e40f885970fd213ac14740398cd2094c12a82250106178a010c40f0006104c37b8021070a111c01c82af00f70b6403d8206810305bc118823e806702f4019407d8446219a03cc39300a101be13b84d880db0bb4243402180420dcc3df40218e56000c40f83a909d9007e24c801f004101ae053805080cb000c30f405f8f7608da02ec2f100a1015609e805080a7000c37c4051800617f2024c185055501061ad83148033006409b403d843e1aea017c0030211006e08c8488802b02a40be84990679002e110809d0679000e0058003002a127c0294003802a127c20580150e4a000c36b87330add000e00d806b0e4a000c00a802f09d60ecc01e85f910660554069403d86b200f4337401b8082006c2564041802a010439987250add01060058725012900fe02a83f8807b00f42b0402f80d600bc1dd80aa805f128400a401980ba050c06b4003802a000c392849f0ddd0056257806b002a0b1c05584a50e4a12bc00a840b0dda01942fc8019001606a416382eb012a01243a94015807e1c9400c803f00a2017c392806b00ca17e400585df0156102c00a81a900f2067c020802f00de0124036866480f3002c2ef8045035201942fc835508d2133413284b5096e1db40fb826900da1994024802f02be095c0d6406d84aa027c299835280cb204c1f784cd106a1f2202fc03f00bd014601f805100bf1c943764051807e014426887bf07dd014601f839d07220fbc392881d0ed901060af8040807f00fc252805100d602ac380805f073a1f8a02fc05f096a1f8202fc4cf03ea1332028c03f0e02188201fc00b007e179425285db03f20772024c0f7004e002c032403f83520fb400584a7005e009c2058049007e014402f81ab00ca06e202fc00b0781014606c85ff095e05541b5403f807e01aa024c06b094e012401fc733094a00fa024c0f7094e00bc01381a907da002c032806b094e102c017802703520fb400580d9094a02ac0248495096a12dc11a8233095e02a4190885f0305012617484cd099e10f41c8813900e21bfa020c12d04da06c200ac06b0016000c2f386fb0e4a1c0425684af0afa03843778623068e0d04300804502c60054017825704da06b200ac00301c215f41a086230dde002c03284a504fa0602005c7250006014411e8015084e01ac3d6821700160d8c17782c308d6085c0368041009207cc16781cf0235002e00a87ad05de085c2138051047a002c14c80dd02ee1dd403a400b802a1eb41778217084e014411e81fd00150056384805100d6102c3c88015000602ac02f86ef0c361b5c209818f07660aec1a4855b0a0a1012037c02f004e131c13283cd050a215407f846880bf01e4035401580d60bbc0a084b105360504033848301720052028c709040201ac25280df0cc9000e001806a807b155c254401b8842109c30d400b80ea102a001c00b097a20ac0b38219003613843d28301027e000a00dc00b097a12b423b80ce8007006c00584bd1056059c10c87250006102c257870100de0dac17e809280370234091840b0e4a002c25e882b02ce0864001846500d20dc401380e304ca12b420784af068e1c0430686170b3a17242f482bb00be01bc303815d016e061c03e8271021e091c0c985c305c6023c1568169007a014417b801b02b5017e00584bd1056036a005c00b018e017c259808101221ccc069c4a101550246048805f0966020420587250e0201bc069849f0c35034e04980958dae21842ef409180be12cc04087250e1215ba040c7250dda024438086210816020403780d881031c9404086ec8017017c25984ad00161ccc06a80aa8017023409184af00be12b4240847f08ee009c39284b309760bec16e80d30006045c1cb800b07fe11ac04a40d3872a137c1b0829880bf12b441580d308ee017c1e580db83460ffa02fc4ad01a6120423b87510e66017c05587d301ab128440540d38e4e033c3a884e3051a03b4033848b06120f2c399805f01a5033e39384ad081612bc380847d027e033c399805f0672034e05584a10cd5033e39280030e4e0254063c22f07fd0256205870100de024c24f86208127127c06c408d894e1c94001821901da0234271847d0959023639284b309461bb2040c73300f101b608081be80bf1e4411e806d01560eac25684a108ca202c2598727074e084a001c29300060066380861a800704fc0d48003050208a4040811b0f4a1db425d8279066e12ba001c2890cca09c42ef82550f0e14e427b818f0d3e000c091805f09461bb425684af0966103c1a38341008a04ac30440038512199413885df04aa1e1c29d87890a7213dc0c780ed00d216e434f84d3000612bc2568347081e01c40228113016a04ac36b80cf0baa034400c8203075601b40c0808d09e204a4154405f847a) (ReplayFast.packedGroup 6 0x1d142a380cf0109002601281e28003102c18586a5098e211420586910dee0004112801b0436002200dc001044a086c3d1807b0436041408080970bc6006c19684090b6e1fe406d8041057a106c019829080830414275838b025a01042b0842a805f19fc0174107820e00ba009c013005d025e04b802e803f007c017408f811e00ba091c2e1005d00ae015802e8243053c0174015802a00ba005c00b005d017e02f802e807f00fc017403d807a00ba074c0e9005d046e19e802e817702ec017411982f600ba08bc22d005d045619a802e817f02fc01740ab815600ba023c047005d026604c802e80ff01fc017410584ce00ba014c029005d03ee27a802e81f31f7c01740dd8aa600ba06dc82f005d033e3dd802e81930b9401740a1814200ba05bc2db005d02ce39e802e815f0b24017408d8bda00ba045c73f005d01f61fc802e80e705fc017406382de00ba02ec2b3005d016e1fd802e80ab0ff4017405387ca00ba027c295005d0136211802e80931094017403982ea00ba019c4ed05da0da413f812f06120a3a00dc02f0456086c19a826706321ed400d816f033a0cbc0ab82090e860bb40e8401b8b6e1f52000c2250002178c051801a80430d7c019401b805e1d140e6400180021bda004c02f04ce08ac067809700120a442d382bc80031a440398225000206a40294001805e000400d80210bda16da010c02f0cd206a415a802104de00e40178369061e0efc19586db056603e40458586807300bc115824f0176013c0d04021805e0ad4005833d0b0e0054170836906f9006e017866904ce00c427586db003616dc0b7821f04560e041da837907f209bc219832300f9006e01785bf0cd213ac1c5812d04aa00840d480c904ce01140d9803904de08ac00d826504ee013438985090a2e14842b08585076200ec07d85d50422132421b834c80730e0401740018352014c017801700d619a412a800100ba01541df808d0db6039405b825904ca0874077883c802f00bc03582b500160cf42c3803905c2018c08a4001805e13ac03582b50cd2095401081a90192099c1158381003601b4132804d0a1214842b08045036602cc2ea80010a86147429b858f05be01243f44001805e09dc1c084eb0b7e063412d81c9038a000429b85910fd2049c3984001805e039411585bf05be1dcc0c280ad015e093c0b9837105aa005c000401b805e08ac13380970702087411c882f01e6093c27680bb05b2006a029c02f04ce08ac04b80cf01ba002415b829100a6016c33882bd01b60de2039c02f0192099c112861f057e1df40ba87f5046e0414039411580f213b205cc2350476088405c40c3843607bc0618199101904460bc80a5047103e613b8255008a0d4405b8189048214d429d851d0f12096c07c80d080c701ac07882b100c5038e06680db01c5035606981fe80af000c37b405180a2015a040c0c501a900be0408003005e2042087c09b014a0b2a086c8450449042e01786ce81eb000c334400f81ea003c1994105832a16da07fc70704850386062885a81bf031406f4093804e024c2f140d581ae038203bc0d500ed015e07f805681bb033c06e80090209042613982750d0203f2082c0cf01c1040e077808c812b02541d040df81ae038a040c0030101037606f80dd00ad012e24681c10612012a063c6f704ca1b6c05384eb0e2d002624880cd018e0024148410181ee000c1158081870e1bda036c0810ded013e106806c8087010c102804e81ef00bc001837f102103d607b80f480a304cc02840a5814a014207fc13b00a1026e04d805081e30e7c02840ef81de0142076c4d30731039e269826080a7138402940e389ca014a070c4e300a5037e146805281bb0a2c02940db8786014a06cc3c700a5035e141805281ab0a2402940d388de014a067c28100a5033625e8052818f12ec02940c5897e014a060c413025502fe24d83bc808f108c02340bd84aa07aa01cc3e3007102ee00187aa8173009c1b340ab80060582049c027012502a600185be814f000c2f1409d80061a9203bc21b101a01dc12640218042103c0d4841304ce118c140834b012e0af4186809d09da1eac1bc87790eaa0ee400d82b30375027618984e902a609243914097859e031204ac2f500a5024e14f87b7071a1fd411a40218206103c256802104a102461bb86f6811f1d0c3a2882e811b0414028408b81e60992041c287012e04da03dc15500a100c61c584eb07660d3c12a80b7019a0b44337808f011609ec2b085690e0e13ec018404187660d3c15c403985fe05f2010c1030072089425180208073040c2078003082600e41058267023e06a40b7882f0b6e01ec0208369077e059415e830905220bb402b80f102e602fc20b404187ce082c133800305b6093c16c84870522019c0a682bd0662010203dc103081e104c01c83e7055e020c03d82da8107000c0818413081e00e4105816f0b6e0f9c15982a10fea20bc133808306ae092c1ba8173064e02ec060836c8107103c08180030826099c01c820b02de16dc1f382b305421fd441781a9093a092c20b837502e60af419d83268037053400d8670810309ac132407d861e169c13f8375036a178c0d98045012100e608180030f560c3c14a84330826099c08f80530042103c01c82bd0106127413f84c306ea0994135808100fa06d42f18045011a))) (q (q (ReplayFast.packedGroup 5 0xd64000825500e206a405b806b08e60694048818f098e001412f8003002e1b6c008826500da00640ac801301b602f4089852104e21c1c2778243015a0d1404380d901ca019c12e8297038603540284019800601ac11c84990fea048c02e80790031001e0008005016e019401c804d0166085c03a80d3034e00bc00e80070191007600080b70166001410b807501a6069c01c802b00aa0334187803c8037000402285390a7613dc3c480c101a1002610b80b701f602dc0ed808a800b015c00480b7000a0b0408b40198176016a002c0050012131c07a80a70036000c00c8028803702dc02781190269001600d8009016e019401c804d005602cc10b80fb0042012c002801d003e017a010c08100010026011800901ea000c0d484eb016e023c132802506ee1b6c05b831901461ed41af80af0142008406d402580020ecc2ca883880130004004838b004613ac012826f013a03d4053818f04aa009c05e80b50182076404b84c8804f00041ac82550716104c27585210a4e15b42c587890aca00d40168714804b0004004802309d602dc12f80270232024c04e80f50062013c1e986db03be078c019836f004a06f402d811b092e1522019c0b70126095408c80270016005418681070fea161c02d811b03960c8c04482650a2601bc284402d8002117c230838b09d604b401680c504220e0c17c4009816e008c26380370012029c001808d02d600a60008255031e0994036809f04ee14d429c81130a3a13dc0c681d70169004600080b700d609540c785f10db60c34022821d0472056406d878501e603bc29381730f1202b40688125006603c406e8010801302dc01381190082005c02783d30011008e011801b800202dc00d809900720134023810700fa032414e80a301d2087c01f40238052000c011806501ea029c00086a50b7e04b40d9838b09d6131c05b825f02420134059818504ca031c13b8713075e012441380ad06860dbc03f8344809304b4275838b04ee1c4c13785350a7614dc28e85650b2206340f380b10791008e00080b70232013c1e9829f022a02e40ef81e30442054401180b30a8d00a605b8085011a033c11d806b014a043c0148547042a0b5402484ec80af02ac02b40098012016a05fc0010766155c42440b7800602fa02ac0bb016e015205fc7e5017d03161828130817f042c086409b80020474075408183f6039a007c21d01ae031406f808101c2098c07180d9001d025e0008255031e03fc2c240418082126402981110545024618880be8003102c00040858442026c11a407b8f861f5404d80da8083088404d811a8067026c081400181ee0004048401b811a) (ReplayFast.packedGroup 3 0x1cc04d80da80030004186800506b208f416680450d4a16fc05b807b0436045412f80890b6e014c0a380c300d2016400680ad068a09fc076400d871609bc275812d0196142428584ef0b1614640f380fc80131b6c21580bf0ac100160018005000f045c05b400581ea015c00180010bc60014003825f0012019403886db012a0182003c00700ad002e05586f6800f01840008011014e04b41ac800704aa01c4054809d07160c6400280b700061b6c3da800b0036003c132878b0f0e0ca429085230a4e052428c8789008600ec084400b8002000c05b825f0232013c0058015001a1fd42c3811b064603e2008c007014e)) (q (ReplayFast.packedGroup 1 0x1403b80b68003000c0038003001602dc002807b0bc604b4275838b001202dc00285e3036e099400687f900020182006c005047a0b340d480b700c6) (ReplayFast.packedGroup 0 0x11f0002020c00240018002)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478474 : (runProg 6 (evenMask 217) (s2478474,get4 s2478474 0) p2478474).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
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
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h36 h56 h58 h60 h92 h94 h100 h120 h122 h123 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478474 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1182,(R (R Z2615 u49 49) u59 59),Z3979⟩,⟨(R u65 Z418 65),Z1582,(R u120 Z2898 120),Z4064⟩,⟨Z685,(R u36 Z2022 36),Z3385,Z685⟩,⟨Z911,(R u101 Z2322 101),Z3866,Z911⟩⟩,⟨⟨(R u65 Z65 65),(R u121 Z1271 121),(R u120 Z2684 120),Z3997⟩,⟨Z481,(R u101 (R u65 Z1703 65) 101),(R u58 (R u57 Z2952 57) 58),Z4092⟩,⟨(R u71 Z749 71),Z2156,Z3508,(R u71 Z749 71)⟩,⟨Z964,Z2374,Z3902,Z964⟩⟩,⟨⟨Z158,(R (R Z1364 u25 25) u59 59),Z2784,Z4020⟩,⟨Z535,(R u36 Z1839 36),(R u121 Z3149 121),(R Z4127 u60 60)⟩,⟨Z803,(R Z2220 u123 123),Z3591,Z803⟩,⟨(R Z1022 u92 92),Z2418,(R Z3934 u60 60),(R Z1022 u92 92)⟩⟩,⟨⟨(R u71 Z330 71),(R Z1495 u94 94),Z2824,Z4042⟩,⟨(R Z596 u92 92),(R u101 Z1935 101),(R (R Z3258 u123 123) u128 128),Z4147⟩,⟨Z876,Z2255,Z3758,Z876⟩,⟨(R Z1126 u94 94),(R u121 Z2516 121),Z3955,(R Z1126 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1213,(R Z2642 u123 123),Z3983⟩,⟨Z440,Z1586,(R u120 Z2908 120),(R Z4071 u32 32)⟩,⟨Z705,(R u120 Z2057 120),Z3432,Z705⟩,⟨Z921,Z2343,Z3878,Z921⟩⟩,⟨⟨(R u65 Z70 65),(R u121 Z1279 121),(R u101 Z2729 101),Z4001⟩,⟨Z486,(R u36 Z1726 36),(R u58 (R u57 Z2956 57) 58),Z4100⟩,⟨Z765,(R Z2167 u122 122),Z3515,Z765⟩,⟨Z970,Z2378,(R Z3910 u32 32),Z970⟩⟩,⟨⟨Z184,Z1378,(R u120 Z2791 120),Z4026⟩,⟨Z546,(R u101 Z1889 101),(R Z3182 u61 61),Z4133⟩,⟨(R (R Z833 u25 25) u49 49),(R u36 Z2225 36),Z3652,(R (R Z833 u25 25) u49 49)⟩,⟨Z1032,Z2430,Z3940,Z1032⟩⟩,⟨⟨Z334,Z1508,(R u120 Z2836 120),(R Z4047 u60 60)⟩,⟨Z605,(R u101 Z1939 101),(R Z3263 u123 123),Z4153⟩,⟨Z883,Z2268,Z3764,Z883⟩,⟨(R u7 Z1148 7),(R u121 Z2529 121),Z3960,(R u7 Z1148 7)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1222,(R u36 Z2650 36),Z3988⟩,⟨Z452,Z1605,(R u121 Z2939 121),(R (R Z4076 u32 32) u60 60)⟩,⟨(R u71 Z733 71),(R u121 Z2100 121),Z3437,(R u71 Z733 71)⟩,⟨Z932,Z2361,Z3883,Z932⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1322,Z2748,Z4010⟩,⟨Z497,Z1756,(R (R (R Z3104 u92 92) u122 122) u128 128),Z4116⟩,⟨Z776,(R (R Z2193 u41 41) u59 59),Z3569,Z776⟩,⟨Z995,Z2385,Z3922,Z995⟩⟩,⟨⟨Z264,(R (R Z1392 u92 92) u123 123),(R u120 Z2795 120),(R Z4031 u60 60)⟩,⟨Z571,(R u101 Z1895 101),(R (R (R Z3210 u94 94) u122 122) u128 128),Z4138⟩,⟨(R u65 Z849 65),(R u36 Z2232 36),Z3665,(R u65 Z849 65)⟩,⟨(R Z1073 u69 69),Z2458,Z3944,(R Z1073 u69 69)⟩⟩,⟨⟨(R u71 Z365 71),Z1553,Z2843,Z4055⟩,⟨Z638,(R u37 (R u7 Z1971 7) 37),Z3322,(R Z4159 u60 60)⟩,⟨Z901,Z2276,Z3789,Z901⟩,⟨(R u71 Z1165 71),Z2580,Z3967,(R u71 Z1165 71)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u120 Z1228 120),Z2675,Z3992⟩,⟨Z469,(R (R Z1657 u92 92) u128 128),(R u121 Z2943 121),Z4086⟩,⟨(R u71 Z742 71),Z2117,Z3452,(R u71 Z742 71)⟩,⟨Z954,Z2368,Z3896,Z954⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z1339 u94 94) u122 122),Z2772,Z4015⟩,⟨Z509,Z1765,(R u121 Z3138 121),Z4120⟩,⟨Z796,Z2203,Z3577,Z796⟩,⟨(R Z1017 u92 92),Z2411,Z3927,(R Z1017 u92 92)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z1469 u25 25) u61 61),Z2799,(R Z4035 u32 32)⟩,⟨Z583,(R u101 Z1901 101),(R (R Z3234 u59 59) u61 61),Z4142⟩,⟨Z864,(R u36 Z2241 36),Z3719,Z864⟩,⟨Z1089,Z2474,Z3950,Z1089⟩⟩,⟨⟨(R u71 Z369 71),Z1568,(R u120 Z2888 120),Z4059⟩,⟨Z653,(R u101 (R u71 Z1997 71) 101),Z3338,(R Z4166 u60 60)⟩,⟨Z907,(R u101 Z2313 101),Z3825,Z907⟩,⟨(R u71 Z1172 71),(R Z2591 u122 122),Z3974,(R u71 Z1172 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1183,(R (R Z2616 u49 49) u59 59),Z3980⟩,⟨(R u65 Z422 65),Z1583,(R u120 Z2904 120),(R Z4066 u32 32)⟩,⟨Z691,Z2026,Z3390,Z691⟩,⟨Z913,Z2333,Z3868,Z913⟩⟩,⟨⟨(R u65 Z66 65),(R u121 Z1274 121),(R u120 Z2686 120),Z3998⟩,⟨Z482,(R u101 (R u65 Z1704 65) 101),(R u58 (R u57 Z2953 57) 58),Z4094⟩,⟨(R u71 Z751 71),Z2158,Z3509,(R u71 Z751 71)⟩,⟨Z966,Z2375,Z3904,Z966⟩⟩,⟨⟨(R u36 Z160 36),(R (R Z1365 u25 25) u59 59),Z2786,Z4021⟩,⟨Z538,(R u36 Z1842 36),(R u121 Z3150 121),Z4129⟩,⟨Z804,(R Z2221 u123 123),Z3593,Z804⟩,⟨Z1023,Z2420,Z3936,Z1023⟩⟩,⟨⟨(R u71 Z331 71),(R Z1496 u94 94),(R Z2829 u56 56),Z4043⟩,⟨(R Z597 u92 92),(R u101 Z1936 101),(R (R Z3259 u123 123) u128 128),Z4148⟩,⟨Z877,Z2259,Z3760,Z877⟩,⟨(R Z1128 u94 94),(R u121 Z2519 121),(R Z3957 u60 60),(R Z1128 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u120 Z1215 120),(R Z2644 u123 123),(R Z3984 u32 32)⟩,⟨Z441,Z1588,(R (R u120 Z2909 120) u128 128),(R Z4072 u32 32)⟩,⟨(R u7 Z713 7),(R Z2059 u100 100),Z3433,(R u7 Z713 7)⟩,⟨Z922,Z2345,Z3880,Z922⟩⟩,⟨⟨(R u65 Z71 65),(R u121 Z1280 121),(R u101 Z2736 101),Z4004⟩,⟨Z488,(R u36 Z1727 36),(R (R (R Z3099 u122 122) u123 123) u128 128),Z4102⟩,⟨Z769,(R Z2168 u122 122),Z3563,Z769⟩,⟨Z992,Z2379,Z3914,Z992⟩⟩,⟨⟨(R Z189 u100 100),(R (R Z1389 u92 92) u123 123),(R u120 Z2792 120),Z4027⟩,⟨Z568,(R u101 Z1890 101),(R (R Z3205 u122 122) u128 128),Z4134⟩,⟨(R u65 Z840 65),Z2227,Z3656,(R u65 Z840 65)⟩,⟨Z1054,Z2432,Z3941,Z1054⟩⟩,⟨⟨(R u7 Z343 7),Z1509,(R u120 Z2837 120),Z4048⟩,⟨(R Z621 u5 5),(R u101 Z1940 101),Z3267,(R Z4155 u60 60)⟩,⟨Z892,(R Z2271 u100 100),Z3783,Z892⟩,⟨(R u71 Z1158 71),(R u121 Z2532 121),Z3963,(R u71 Z1158 71)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u120 Z1223 120),(R u36 Z2657 36),Z3989⟩,⟨Z453,(R (R (R Z1654 u92 92) u94 94) u128 128),(R u121 Z2940 121),(R Z4077 u32 32)⟩,⟨(R u71 Z736 71),(R u121 Z2102 121),Z3439,(R u71 Z736 71)⟩,⟨Z935,Z2362,Z3884,Z935⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z1336 u92 92) u94 94) u122 122),Z2753,Z4011⟩,⟨Z499,Z1758,(R u121 Z3132 121),Z4117⟩,⟨Z787,(R (R Z2194 u41 41) u59 59),Z3572,Z787⟩,⟨Z996,Z2388,Z3924,Z996⟩⟩,⟨⟨(R Z296 u69 69),Z1396,Z2796,Z4032⟩,⟨Z572,(R u101 Z1896 101),Z3211,Z4139⟩,⟨(R u65 Z851 65),(R u36 Z2234 36),Z3689,(R u65 Z851 65)⟩,⟨(R Z1075 u69 69),Z2461,(R Z3945 u32 32),(R Z1075 u69 69)⟩⟩,⟨⟨(R u71 Z366 71),Z1564,Z2850,Z4056⟩,⟨Z644,(R u37 (R u7 Z1973 7) 37),Z3328,Z4160⟩,⟨Z904,(R u101 Z2304 101),Z3791,Z904⟩,⟨(R u71 Z1167 71),Z2586,Z3970,(R u71 Z1167 71)⟩⟩⟩,⟨⟨⟨Z61,(R u121 Z1265 121),Z2677,Z3993⟩,⟨Z472,(R (R (R Z1658 u92 92) u94 94) u128 128),(R u121 Z2944 121),Z4088⟩,⟨(R u71 Z745 71),(R Z2139 u41 41),Z3463,(R u71 Z745 71)⟩,⟨Z956,Z2369,Z3898,Z956⟩⟩,⟨⟨Z155,(R (R (R Z1340 u92 92) u94 94) u122 122),(R u120 Z2780 120),Z4017⟩,⟨Z522,(R u36 Z1773 36),(R u121 Z3142 121),Z4121⟩,⟨Z798,Z2205,Z3578,Z798⟩,⟨(R Z1018 u92 92),Z2412,Z3928,(R Z1018 u92 92)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z1470 u25 25) u61 61),Z2804,Z4037⟩,⟨Z585,(R u101 (R Z1904 u69 69) 101),(R (R Z3237 u59 59) u61 61),(R Z4144 u60 60)⟩,⟨Z865,Z2250,Z3721,Z865⟩,⟨Z1103,(R Z2484 u128 128),Z3951,Z1103⟩⟩,⟨⟨(R u71 Z370 71),Z1572,(R u120 Z2889 120),Z4060⟩,⟨Z675,(R u101 (R u71 Z1999 71) 101),Z3339,Z4167⟩,⟨Z908,(R u101 Z2316 101),Z3830,Z908⟩,⟨(R u71 Z1174 71),(R Z2592 u122 122),Z3975,(R u71 Z1174 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1194,(R (R Z2618 u49 49) u59 59),Z3981⟩,⟨(R u65 Z424 65),Z1584,(R (R u120 Z2906 120) u128 128),(R Z4069 u32 32)⟩,⟨(R Z701 u94 94),(R u36 Z2029 36),Z3397,(R Z701 u94 94)⟩,⟨Z917,Z2341,Z3873,Z917⟩⟩,⟨⟨(R u65 Z68 65),(R u121 Z1276 121),Z2688,Z3999⟩,⟨Z483,Z1712,(R u58 (R u57 Z2954 57) 58),(R Z4097 u60 60)⟩,⟨Z758,(R Z2164 u122 122),Z3512,Z758⟩,⟨Z967,Z2376,Z3906,Z967⟩⟩,⟨⟨(R u36 Z161 36),(R Z1366 u59 59),Z2788,Z4024⟩,⟨Z540,(R u36 Z1843 36),Z3155,Z4131⟩,⟨Z806,(R Z2222 u123 123),Z3596,Z806⟩,⟨Z1025,Z2424,Z3938,Z1025⟩⟩,⟨⟨(R u71 Z332 71),(R Z1497 u94 94),(R u120 Z2833 120),Z4044⟩,⟨Z599,(R u101 Z1937 101),(R (R Z3260 u123 123) u128 128),(R Z4150 u60 60)⟩,⟨Z879,Z2261,Z3762,Z879⟩,⟨(R u7 Z1139 7),(R u121 Z2523 121),Z3958,(R u7 Z1139 7)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u120 Z1217 120),(R Z2645 u123 123),Z3985⟩,⟨Z444,Z1589,(R (R u120 Z2910 120) u128 128),(R Z4073 u32 32)⟩,⟨(R u7 Z714 7),(R u121 Z2093 121),Z3434,(R u7 Z714 7)⟩,⟨Z924,Z2356,Z3881,Z924⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1288,(R u101 Z2742 101),Z4007⟩,⟨Z493,(R u36 Z1728 36),(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128),Z4114⟩,⟨Z771,Z2170,Z3564,Z771⟩,⟨Z993,Z2381,Z3920,Z993⟩⟩,⟨⟨(R Z190 u100 100),(R (R Z1390 u92 92) u123 123),(R u120 Z2793 120),Z4028⟩,⟨Z569,(R u101 Z1891 101),(R (R (R Z3206 u94 94) u122 122) u128 128),Z4135⟩,⟨(R u65 Z843 65),(R u36 Z2228 36),Z3658,(R u65 Z843 65)⟩,⟨(R Z1070 u69 69),Z2435,Z3942,(R Z1070 u69 69)⟩⟩,⟨⟨Z360,Z1517,(R u120 Z2839 120),Z4049⟩,⟨Z628,(R u101 Z1941 101),Z3319,Z4156⟩,⟨Z895,(R Z2274 u100 100),Z3784,Z895⟩,⟨(R u71 Z1161 71),Z2541,Z3964,(R u71 Z1161 71)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1225,(R u36 Z2663 36),Z3990⟩,⟨Z456,(R (R (R Z1655 u92 92) u94 94) u128 128),(R u121 Z2941 121),(R Z4078 u32 32)⟩,⟨(R u71 Z739 71),(R u121 Z2106 121),Z3445,(R u71 Z739 71)⟩,⟨Z947,Z2365,Z3885,Z947⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z1337 u92 92) u94 94) u122 122),Z2760,Z4012⟩,⟨Z500,(R Z1760 u100 100),(R u121 Z3136 121),Z4118⟩,⟨Z790,(R Z2195 u59 59),Z3574,Z790⟩,⟨Z1000,Z2389,Z3925,Z1000⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1402,Z2797,Z4033⟩,⟨Z573,(R u101 Z1898 101),(R (R Z3232 u59 59) u61 61),Z4140⟩,⟨(R u65 Z854 65),Z2236,Z3708,(R u65 Z854 65)⟩,⟨Z1076,Z2468,Z3947,Z1076⟩⟩,⟨⟨(R u71 Z367 71),Z1565,Z2858,Z4057⟩,⟨(R Z647 u69 69),(R u37 (R u7 Z1974 7) 37),Z3330,Z4161⟩,⟨Z905,(R u101 Z2310 101),Z3792,Z905⟩,⟨(R u71 Z1169 71),(R Z2588 u122 122),Z3972,(R u71 Z1169 71)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u121 Z1268 121),(R u120 Z2678 120),Z3994⟩,⟨Z476,(R u101 (R u65 Z1692 65) 101),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4090⟩,⟨(R u71 Z746 71),Z2145,Z3477,(R u71 Z746 71)⟩,⟨Z958,Z2372,Z3899,Z958⟩⟩,⟨⟨(R u36 Z156 36),Z1341,(R u120 Z2781 120),Z4018⟩,⟨Z523,(R Z1813 u100 100),(R u121 Z3143 121),Z4123⟩,⟨Z800,(R Z2217 u123 123),Z3579,Z800⟩,⟨(R Z1020 u92 92),Z2414,Z3930,(R Z1020 u92 92)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z1472 u25 25) u61 61),Z2806,Z4040⟩,⟨Z590,(R u101 Z1933 101),Z3251,Z4145⟩,⟨Z871,Z2252,Z3722,Z871⟩,⟨(R Z1123 u94 94),(R Z2485 u128 128),Z3953,(R Z1123 u94 94)⟩⟩,⟨⟨(R (R Z410 u25 25) u41 41),Z1580,(R u120 Z2892 120),(R Z4062 u60 60)⟩,⟨Z678,(R u101 (R u71 Z2000 71) 101),Z3382,Z678⟩,⟨Z909,(R u101 Z2317 101),Z3854,Z909⟩,⟨(R u71 Z1175 71),(R Z2593 u122 122),(R Z3977 u60 60),(R u71 Z1175 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1210,(R Z2641 u123 123),Z3982⟩,⟨Z436,Z1585,(R (R u120 Z2907 120) u128 128),(R Z4070 u32 32)⟩,⟨(R Z702 u94 94),(R Z2035 u56 56),Z3410,(R Z702 u94 94)⟩,⟨Z919,Z2342,Z3875,Z919⟩⟩,⟨⟨(R u65 Z69 65),(R u121 Z1277 121),(R u120 Z2691 120),Z4000⟩,⟨Z485,(R u36 Z1724 36),(R u58 (R u57 Z2955 57) 58),(R Z4098 u60 60)⟩,⟨Z762,(R Z2166 u122 122),Z3514,Z762⟩,⟨Z969,Z2377,Z3908,Z969⟩⟩,⟨⟨Z181,(R (R Z1367 u25 25) u59 59),(R u120 Z2790 120),Z4025⟩,⟨Z541,(R u37 (R Z1888 u5 5) 37),Z3158,Z4132⟩,⟨Z811,Z2223,Z3620,Z811⟩,⟨Z1028,Z2427,Z3939,Z1028⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z1498 u94 94),(R u120 Z2834 120),Z4045⟩,⟨Z602,(R u101 Z1938 101),(R (R Z3262 u123 123) u128 128),Z4151⟩,⟨Z882,Z2265,Z3763,Z882⟩,⟨(R u7 Z1145 7),(R u121 Z2525 121),Z3959,(R u7 Z1145 7)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1219,Z2647,Z3986⟩,⟨Z451,Z1598,(R (R u120 Z2911 120) u128 128),(R Z4074 u32 32)⟩,⟨Z728,(R u121 Z2096 121),Z3436,Z728⟩,⟨Z926,Z2358,Z3882,Z926⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R Z1309 u25 25),(R u101 Z2746 101),Z4008⟩,⟨Z496,Z1755,(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128),Z4115⟩,⟨Z773,(R (R Z2191 u41 41) u59 59),Z3568,Z773⟩,⟨Z994,Z2382,Z3921,Z994⟩⟩,⟨⟨Z261,(R (R Z1391 u92 92) u123 123),(R u120 Z2794 120),Z4029⟩,⟨Z570,(R u101 Z1892 101),(R (R (R Z3207 u94 94) u122 122) u128 128),(R Z4137 u60 60)⟩,⟨(R u65 Z845 65),Z2230,Z3663,(R u65 Z845 65)⟩,⟨(R Z1072 u69 69),Z2455,Z3943,(R Z1072 u69 69)⟩⟩,⟨⟨(R u71 Z362 71),Z1520,(R u120 Z2841 120),Z4052⟩,⟨Z631,(R u37 (R u7 Z1962 7) 37),Z3321,Z4157⟩,⟨Z899,(R Z2275 u100 100),Z3786,Z899⟩,⟨(R u71 Z1163 71),(R Z2564 u49 49),(R Z3965 u32 32),(R u71 Z1163 71)⟩⟩⟩,⟨⟨⟨Z35,(R u120 Z1226 120),(R u120 Z2674 120),Z3991⟩,⟨Z458,(R (R Z1656 u94 94) u128 128),(R u121 Z2942 121),Z4085⟩,⟨(R u71 Z740 71),(R u121 Z2109 121),Z3451,(R u71 Z740 71)⟩,⟨Z950,Z2367,Z3886,Z950⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z1338 u92 92) u122 122),Z2762,(R Z4014 u60 60)⟩,⟨Z503,(R Z1761 u100 100),(R u121 Z3137 121),Z4119⟩,⟨Z794,Z2201,Z3575,Z794⟩,⟨Z1009,Z2392,Z3926,Z1009⟩⟩,⟨⟨(R u71 Z319 71),Z1408,Z2798,Z4034⟩,⟨Z576,(R u101 Z1899 101),(R (R Z3233 u59 59) u61 61),Z4141⟩,⟨Z859,(R u36 Z2238 36),Z3716,Z859⟩,⟨Z1077,Z2470,Z3949,Z1077⟩⟩,⟨⟨(R u71 Z368 71),Z1566,(R u120 Z2886 120),Z4058⟩,⟨Z652,(R u101 (R u71 Z1988 71) 101),Z3335,(R Z4165 u60 60)⟩,⟨Z906,(R u101 Z2311 101),Z3820,Z906⟩,⟨(R u71 Z1171 71),(R Z2589 u122 122),Z3973,(R u71 Z1171 71)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u121 Z1270 121),Z2682,(R Z3996 u60 60)⟩,⟨Z480,(R u101 (R u65 Z1698 65) 101),(R u58 (R u57 Z2951 57) 58),Z4091⟩,⟨(R u71 Z748 71),Z2154,Z3479,(R u71 Z748 71)⟩,⟨Z961,Z2373,Z3900,Z961⟩⟩,⟨⟨(R u36 Z157 36),(R (R Z1363 u25 25) u59 59),(R u120 Z2783 120),(R Z4019 u32 32)⟩,⟨Z531,(R Z1814 u100 100),(R u121 Z3144 121),(R Z4126 u60 60)⟩,⟨Z801,(R Z2219 u123 123),Z3589,Z801⟩,⟨(R Z1021 u92 92),Z2415,(R Z3933 u60 60),(R Z1021 u92 92)⟩⟩,⟨⟨(R u71 Z328 71),(R Z1494 u94 94),Z2817,Z4041⟩,⟨(R Z595 u92 92),(R u101 Z1934 101),Z3253,Z4146⟩,⟨Z875,Z2253,Z3724,Z875⟩,⟨(R Z1124 u94 94),(R Z2486 u128 128),Z3954,(R Z1124 u94 94)⟩⟩,⟨⟨(R u65 Z415 65),Z1581,(R u120 Z2897 120),Z4063⟩,⟨Z679,Z2011,Z3384,Z679⟩,⟨Z910,(R u101 Z2320 101),Z3861,Z910⟩,⟨Z1177,Z2594,Z3978,Z1177⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478474 ok2478474)
