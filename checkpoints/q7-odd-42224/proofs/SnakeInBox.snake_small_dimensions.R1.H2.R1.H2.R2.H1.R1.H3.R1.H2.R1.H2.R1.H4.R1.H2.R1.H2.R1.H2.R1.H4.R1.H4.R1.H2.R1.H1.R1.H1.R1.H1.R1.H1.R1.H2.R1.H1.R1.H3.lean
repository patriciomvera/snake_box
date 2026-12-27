import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2478545 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 126459138850916) (lf 286739) (lf 286739)) (lf 6789194545579406164104) (lf 999917878962077846) (lf 69827243663423)) (node (lf 10403111059) (lf 417811) (lf 123710025162911) (lf 3195179)) (node (lf 7969822190145161576596) (lf 35738356211743) (lf 128108608643271) (lf 3424615)) (node (lf 123708011454609) (lf 1925325) (lf 7449976913) (lf 100066832859176))) (node (node (lf 13221601413) (lf 130304007577771) (lf 6376104027) (lf 17249067261)) (node (lf 86321931657363) (lf 11437512784544503578662) (lf 53332287299617) (lf 3277119)) (node (lf 121506572230805) (lf 140200686117047) (lf 1621353597059760168) (lf 3391859)) (node (lf 24741763391523) (lf 15906611405) (lf 811091) (lf 123156845821996))) (node (node (lf 83572548509828) (lf 16040468655) (lf 68725987057749) (lf 3350935)) (node (lf 47832447049751) (lf 101717107875993) (lf 7181475939) (lf 3342663)) (node (lf 10805829783) (lf 106115691389105) (lf 9224444023324234498218) (lf 3441023)) (node (lf 125905692565637) (lf 14698586323) (lf 7986667575) (lf 1523770))) (node (node (lf 2214731785) (lf 4362477609) (lf 139103322218653) (lf 3227927)) (node (lf 10330573015638421454868) (lf 1126002723126591642) (lf 13134568226422339960868) (lf 3490139)) (node (lf 87045020344130017658339344) (lf 1459221259950268420) (lf 1067481769849749676) (lf 138548666662936)) (node (lf 819750800968704162) (lf 121510599237829) (lf 16980599003) (lf 1835104)))) (node (node (node (node (lf 1335443) (lf 139653412798566) (lf 1335443) (lf 1335443)) (lf 8560118009301034123400) (lf 48934106603545) (lf 14093884496544902529118)) (node (lf 1220629) (lf 12550856883) (lf 140202699579551) (lf 3375413)) (node (lf 1269787) (lf 69823216705591) (lf 128108608413863) (lf 3228009)) (node (lf 8265006124671624741008) (lf 5436448837) (lf 1657385143260479568) (lf 116559507521576))) (node (node (lf 7231862348606289805445) (lf 1062946280693907596) (lf 16846135515) (lf 17249050849)) (node (lf 117108525703317) (lf 105015642841255) (lf 12986944727638820388896) (lf 3408193)) (node (lf 720662262378037388) (lf 105015911309471) (lf 15638241449) (lf 3187075)) (node (lf 3020234789) (lf 6510223437) (lf 2056419) (lf 139649520484396))) (node (node (lf 95117487743109) (lf 12819226791) (lf 68725718556749) (lf 3514795)) (node (lf 100615985504407) (lf 12953526441) (lf 15369789603) (lf 3260747)) (node (lf 12819095707) (lf 106115288670369) (lf 8389501029) (lf 85772107743256)) (node (lf 56628540153895) (lf 14698569875) (lf 17181769944) (lf 138550948364346))) (node (node (lf 5436219409) (lf 97318524526761) (lf 139103053652125) (lf 3473689)) (node (lf 84122774184073) (lf 483357) (lf 1062977070778040516) (lf 3440993)) (node (lf 123705863954589) (lf 125908377182341) (lf 7449960495) (lf 100066027552796)) (node (lf 22542605918217) (lf 972894631594852500) (lf 17114816699) (lf 2080894)))) (node (node (node (lf 2483101701) (lf 102816082665643) (lf 14564384981) (lf 14093884494345342271550)) (node (lf 1946361877) (lf 12550824083) (lf 1843297) (lf 3506485)) (node (lf 120409073885339) (lf 96111964126363120197550110) (lf 1044962122311188646) (lf 3375473)) (node (lf 11208532131) (lf 7315628109) (lf 1657384043480219696) (lf 138549740404776))) (node (node (lf 22541666164741) (lf 4228259887) (lf 14967070875) (lf 1157564759124213952)) (node (lf 1237015) (lf 855785096552530086) (lf 141302345474265) (lf 3522881)) (node (lf 990879889489035404) (lf 140200551833775) (lf 7315742763) (lf 3416479)) (node (lf 55528088969221) (lf 14027423888) (lf 1859763) (lf 116560447045686))) (node (node (lf 918828891648401540) (lf 1450033) (lf 123709890977949) (lf 3227913)) (node (lf 118209782210711) (lf 1531963) (lf 1053968771944571042) (lf 3424597)) (node (lf 14966841503) (lf 1153027620231119008) (lf 8389500973) (lf 102264782405656)) (node (lf 96218610196643) (lf 48933972254741) (lf 2056315) (lf 117660629778496))) (node (node (lf 10805715081) (lf 97318390276241) (lf 69825498701915) (lf 3211559)) (node (lf 119307817394327) (lf 532525) (lf 1062977070777794724) (lf 3375461)) (node (lf 106113677893785) (lf 125358554259588) (lf 69826438324271) (lf 116558702215196)) (node (lf 10920940888539839889416) (lf 103367511432038939215151174) (lf 8389501021) (lf 138552693194836)))) (node (node (node (lf 9463472261) (lf 1053937981860438178) (lf 15101272277) (lf 1153061709118554302)) (node (lf 46731190509573) (lf 169328146415636) (lf 53332690018385) (lf 3424567)) (node (lf 1286173) (lf 106115691405471) (lf 7047274597) (lf 3482023)) (node (lf 15235080355) (lf 14027432077) (lf 974899) (lf 105564659515436))) (node (node (lf 84122371432581) (lf 7449600047) (lf 53332555817045) (lf 3227907)) (node (lf 30238650343447) (lf 855784546461073558) (lf 9445746397716005126304) (lf 3227973)) (node (lf 6375612447) (lf 9371806279240076607646) (lf 15906726115) (lf 3539325)) (node (lf 125905692565667) (lf 6107603027) (lf 8523800663) (lf 126456051843126))) (node (node (lf 1302673) (lf 26941055115281) (lf 139103322218709) (lf 3260687)) (node (lf 1253401) (lf 855786745484361882) (lf 59930162274341) (lf 3359063)) (node (lf 53330676293661) (lf 1613893) (lf 139104127590605) (lf 117657945423896)) (node (lf 127005875314855) (lf 12544182333624451366932) (lf 8523833435) (lf 138551351017536))) (node (node (lf 7674638256168252833928) (lf 1466419) (lf 69825364418591) (lf 3424553)) (node (lf 119307817394313) (lf 1024045) (lf 108203214782563847118798886) (lf 3506533)) (node (lf 123708011454621) (lf 1753287) (lf 139654017663206) (lf 126454307012636)) (node (lf 128104447402149) (lf 119311441649815) (lf 140754468946140) (lf 138552827412566))))) (node (node (node (node (node (lf 141839281831940) (lf 138553766936676) (lf 141839281831940) (lf 141839281831940)) (lf 8560118009301034123428) (lf 999917328870719638) (lf 69826975227967)) (node (lf 12013723795) (lf 3959873587) (lf 140202833862815) (lf 3457327)) (node (lf 7969822186296669536392) (lf 69823350956087) (lf 128108608643239) (lf 3457383)) (node (lf 7084274890716363292816) (lf 1925339) (lf 7449976881) (lf 102265856147496))) (node (node (lf 11074183301) (lf 130303739125925) (lf 104576584825608357357961242) (lf 141304359002305)) (node (lf 117108257235091) (lf 11437512784544503578646) (lf 12986944728738600517712) (lf 3326271)) (node (lf 88521223348365) (lf 140200686117039) (lf 15638257893) (lf 3424627)) (node (lf 2751766563) (lf 14832738445) (lf 811059) (lf 125355869110316))) (node (node (lf 92368641532036) (lf 11745452199) (lf 53332555767837) (lf 3416479)) (node (lf 10256777044239291965458) (lf 12416639145) (lf 6778806307) (lf 3162443)) (node (lf 12819112095) (lf 106115691389089) (lf 1941613) (lf 3473791)) (node (lf 1368103) (lf 14295916691) (lf 17248887001) (lf 116560715481146))) (node (node (lf 3288473609) (lf 3288670225) (lf 139103053717709) (lf 3375385)) (node (lf 10330573011789929414664) (lf 9224227823600260169882) (lf 128108474425541) (lf 3277149)) (node (lf 87046201075363972919820304) (lf 125908377247941) (lf 1957999) (lf 139648178307096)) (node (lf 1035923583082487970) (lf 121510599237781) (lf 16980598971) (lf 1867876)))) (node (node (node (node (lf 10872832132) (lf 139654889193596) (lf 10872832132) (lf 10872832132)) (lf 8560118009301034107016) (lf 53332287348761) (lf 14093884496544902529086)) (node (lf 1677893651) (lf 12282388643) (lf 1008928926708973726) (lf 3391797)) (node (lf 87421711769747) (lf 69823216705583) (lf 131407143526567) (lf 3359083)) (node (lf 1335331) (lf 6241787981) (lf 1657385143260479536) (lf 117659019165736))) (node (node (lf 1122313) (lf 1062944631225090188) (lf 14832853147) (lf 17249050817)) (node (lf 117108257235077) (lf 100617327796375) (lf 123710025212121) (lf 3440961)) (node (lf 8117288054694580748428) (lf 140200551866551) (lf 128108541542568) (lf 3219847)) (node (lf 55528357437477) (lf 6510223377) (lf 2056403) (lf 102266795671606))) (node (node (lf 95118293082253) (lf 16040452263) (lf 105180088500219139439820828) (lf 3547567)) (node (lf 118208171548823) (lf 12953526425) (lf 15772475619) (lf 3342667)) (node (lf 14966579355) (lf 141300197695665) (lf 7315693645) (lf 92369177608216)) (node (lf 56628540137507) (lf 981902380739747986) (lf 17181769912) (lf 139650460008506))) (node (node (lf 9731940489) (lf 106114751783085) (lf 9298167940976811344076) (lf 3490073)) (node (lf 101715094462613) (lf 1024059) (lf 1062977070778040484) (lf 3490145)) (node (lf 106113677910169) (lf 125358554316997) (lf 8523735143) (lf 102265050841116)) (node (lf 26940786647049) (lf 990909030104334484) (lf 16846250171) (lf 123159530176596)))) (node (node (node (lf 4630585349) (lf 102815948431523) (lf 15101272279) (lf 141304358887615)) (node (lf 46731190542357) (lf 417829) (lf 53332690051161) (lf 3522869)) (node (lf 120409073868947) (lf 96114251527134608856825886) (lf 1071984270166769830) (lf 3408241)) (node (lf 15235063971) (lf 14027432133) (lf 1007735) (lf 139649252048936))) (node (node (lf 22541666230281) (lf 7449485359) (lf 14698569883) (lf 3162371)) (node (lf 17044108140563) (lf 855785096552530070) (lf 9445746397716005191888) (lf 3547567)) (node (lf 1302559) (lf 140200551833759) (lf 7449960547) (lf 3441021)) (node (lf 6778363941) (lf 15034097808) (lf 1728691) (lf 117659958689846))) (node (node (lf 253969) (lf 3288719405) (lf 139103053766869) (lf 3162383)) (node (lf 819742003801809042) (lf 105015911276715) (lf 1876069) (lf 3473749)) (node (lf 1318945) (lf 1153027620231053472) (lf 139104127639781) (lf 105563317338136)) (node (lf 100616656707747) (lf 51132995510293) (lf 8523849851) (lf 123158187999296))) (node (node (lf 11879456905) (lf 106114751766673) (lf 69825498701911) (lf 3227943)) (node (lf 119307280507017) (lf 532509) (lf 1892455) (lf 3391845)) (node (lf 123705863938201) (lf 1630279) (lf 69826438291503) (lf 117658213859356)) (node (lf 10920940892388331929608) (lf 103367511432038939215151126) (lf 1711436586065690716) (lf 139652204838996)))) (node (node (node (lf 10000343173) (lf 1417261) (lf 14564368537) (lf 1153061709118423230)) (node (lf 5704491029) (lf 1499191) (lf 53332689952801) (lf 3473719)) (node (lf 88521223397525) (lf 140200686117051) (lf 57731273498665) (lf 3506545)) (node (lf 15235113123) (lf 14832738501) (lf 1007715) (lf 1409068))) (node (node (lf 92918464454789) (lf 91277957943850287122169894) (lf 68725987057755) (lf 3252619)) (node (lf 47830836387863) (lf 106115288719529) (lf 9445746397715736690848) (lf 3342661)) (node (lf 4228112407) (lf 1581121) (lf 15906726059) (lf 3359103)) (node (lf 95119098552453) (lf 5704933395) (lf 8523800631) (lf 138550679928886))) (node (node (lf 1433745) (lf 3288703017) (lf 123709890928797) (lf 3326223)) (node (lf 13745439023113) (lf 1126004372998078634) (lf 13134568226422340206660) (lf 3408215)) (node (lf 53328528744465) (lf 55531042086981) (lf 139104127590573) (lf 123155503644696)) (node (lf 127005338427555) (lf 12544200348022960848916) (lf 8523833403) (lf 139650862661696))) (node (node (lf 1543675923) (lf 450611) (lf 123710025195735) (lf 3457321)) (node (lf 119309428072601) (lf 1024029) (lf 108203214755541699262988326) (lf 3539301)) (node (lf 106113677861009) (lf 1884359) (lf 131407344877742) (lf 138548935098396)) (node (lf 128104984289447) (lf 999917878962176198) (lf 139105000063196) (lf 139652339056726))))) (node (node (node (node (node (lf 1204357) (lf 139653278580836) (lf 1204357) (lf 1204357)) (lf 8560081976655523119240) (lf 1777753) (lf 69826975096895)) (node (lf 14161207443) (lf 3691405347) (lf 140202699612375) (lf 3178801)) (node (lf 7969822190145161576584) (lf 69823350956079) (lf 131407277777095) (lf 3506535)) (node (lf 8264866511433774596240) (lf 15705260236) (lf 7449747505) (lf 105564391079976))) (node (node (lf 13221666949) (lf 130303739076749) (lf 14967087323) (lf 17249067233)) (node (lf 117108525670547) (lf 11437512780695877238806) (lf 12986944728738600517664) (lf 3350935)) (node (lf 121506840682637) (lf 140200686117023) (lf 128108608659625) (lf 3252619)) (node (lf 55528088969251) (lf 15906480269) (lf 679987) (lf 126455380754476))) (node (node (lf 92369178402948) (lf 12819226795) (lf 68725987057741) (lf 3449251)) (node (lf 100615582834835) (lf 12416639129) (lf 15504023779) (lf 3195211)) (node (lf 14966595743) (lf 141300197744817) (lf 7315742821) (lf 3506559)) (node (lf 30239321546787) (lf 14698602707) (lf 17248886969) (lf 123157785346106))) (node (node (lf 5435957257) (lf 4362477585) (lf 121510330736797) (lf 3408153)) (node (lf 10330573015638421454856) (lf 532539) (lf 130307766132933) (lf 3375457)) (node (lf 88521357631641) (lf 117111747289221) (lf 7449960551) (lf 92369446043676)) (node (lf 1035927981531652258) (lf 990910679573217476) (lf 17114816747) (lf 1884262)))) (node (node (node (lf 1089541) (lf 1400875) (lf 53332287332377) (lf 14093884496544902398014)) (node (lf 46730922074131) (lf 12282388627) (lf 1144037465621479582) (lf 3424565)) (node (lf 102815008792731) (lf 69823216672815) (lf 1071984270166999238) (lf 3391851)) (node (lf 2617548835) (lf 6241755205) (lf 1657385143260282928) (lf 125355600674856))) (node (node (lf 13745036271621) (lf 1062946280693858444) (lf 14967070931) (lf 141304224555201)) (node (lf 117108525670533) (lf 105015642742935) (lf 123710025212065) (lf 3473729)) (node (lf 990879889489084564) (lf 140200551866543) (lf 1925227) (lf 3375485)) (node (lf 2751766533) (lf 123709085556881) (lf 2056371) (lf 105565330604086))) (node (node (lf 95118293049477) (lf 16040583343) (lf 105181121517887267174711324) (lf 3178761)) (node (lf 118209782161559) (lf 12416524441) (lf 15504007331) (lf 3375445)) (node (lf 12819095703) (lf 869299194036617376) (lf 7315693613) (lf 94568200896536)) (node (lf 56628540203047) (lf 1744981) (lf 17181638840) (lf 1572928))) (node (node (lf 10805715085) (lf 106114751783081) (lf 8265136760400524181660) (lf 3522841)) (node (lf 119307280507029) (lf 3959791645) (lf 1044961022799544484) (lf 3514795)) (node (lf 123708011454623) (lf 116561924366468) (lf 7449927727) (lf 105563585773596)) (node (lf 57727112224777) (lf 990910679573102740) (lf 16846119099) (lf 125358553464916)))) (node (node (node (lf 4630683653) (lf 129205167038635) (lf 123709622509721) (lf 141304358756543)) (node (lf 1677893637) (lf 3422855189) (lf 53332690051153) (lf 3359031)) (node (lf 981871590655615122) (lf 106115691405495) (lf 1071983720075411622) (lf 3441009)) (node (lf 11476983971) (lf 14832771277) (lf 974947) (lf 100067101294636))) (node (node (lf 1188963496839159812) (lf 4228243495) (lf 9224371956933029675162) (lf 3187075)) (node (lf 30238247673875) (lf 828762948696850582) (lf 8302034753247350751392) (lf 3178821)) (node (lf 2214846487) (lf 9371810785588751483038) (lf 109412288176133265261609002) (lf 3473789)) (node (lf 6778298373) (lf 1728595) (lf 137454121795762) (lf 123157516910646))) (node (node (lf 385055) (lf 3288719401) (lf 121510733455517) (lf 3211535)) (node (lf 963857191877664914) (lf 105015911211163) (lf 55531981545509) (lf 3490133)) (node (lf 53330676293663) (lf 9445602264933327044768) (lf 130307900350637) (lf 1245208)) (node (lf 127004935774371) (lf 12544200349672429731908) (lf 8389615707) (lf 125357211287616))) (node (node (lf 11879587985) (lf 106114751733905) (lf 53332690001951) (lf 3375401)) (node (lf 88520954912905) (lf 1024065) (lf 61029808365639) (lf 3424613)) (node (lf 106113677893777) (lf 21878194247) (lf 140203773485287) (lf 123155772080156)) (node (lf 10920940892388331913224) (lf 103367511432038939215052822) (lf 1153060609606910172) (lf 125358687682646)))) (node (node (node (lf 11074084997) (lf 97318390292645) (lf 15101272217) (lf 1153061708313116862)) (node (lf 5704425477) (lf 34638307581975) (lf 53332555800657) (lf 3506487)) (node (lf 88521223397517) (lf 106115691372719) (lf 7047274537) (lf 3539313)) (node (lf 8338730055520019054755) (lf 15906480325) (lf 1007699) (lf 116559775957036))) (node (node (lf 92919001325701) (lf 11879702695) (lf 53332555816989) (lf 3285391)) (node (lf 47832447000599) (lf 106115288719513) (lf 9445746396616225063072) (lf 3211591)) (node (lf 6375596055) (lf 4362592305) (lf 16846282987) (lf 3383707)) (node (lf 125905692598437) (lf 5839151123) (lf 7986798679) (lf 139650191573046))) (node (node (lf 11678236816) (lf 4362477613) (lf 139103322218701) (lf 3178773)) (node (lf 48929945346057) (lf 1126004372998078618) (lf 13134568226422340206628) (lf 3424599)) (node (lf 53330676293657) (lf 55531042021381) (lf 130307497500845) (lf 125354526933016)) (node (lf 127005875298467) (lf 12544200349672429617172) (lf 17114833147) (lf 1736788))) (node (node (lf 10134659219) (lf 483379) (lf 140202833862875) (lf 3506473)) (node (lf 6789122479188201341064) (lf 1564735) (lf 108203214782563847118569510) (lf 3359079)) (node (lf 123705863905425) (lf 181426532859980) (lf 139654017663150) (lf 139648446742556)) (node (lf 128104447402121) (lf 999917878962176150) (lf 140754468831452) (lf 126458870415456))))) (node (node (node (node (node (lf 1335429) (lf 138553901154406) (lf 1335429) (lf 1335429)) (lf 8560118005452542083208) (lf 53332287348821) (lf 69826438225983)) (node (lf 7748434236364146507923) (lf 3691405331) (lf 140202699612319) (lf 3211569)) (node (lf 7969822190145161560200) (lf 69823350956063) (lf 131407277777063) (lf 3539303)) (node (lf 8265006124671624773776) (lf 1679437) (lf 7315529777) (lf 1376296))) (node (node (lf 13221798021) (lf 792728653582860428) (lf 14832853203) (lf 17249067201)) (node (lf 86321931657349) (lf 105015777091735) (lf 12986944728738332016672) (lf 3375425)) (node (lf 121506572181645) (lf 105015911309487) (lf 15638257833) (lf 3449251)) (node (lf 6778298403) (lf 8707854109071898083468) (lf 13651140118577370775602) (lf 138550008840236))) (node (node (lf 86321394720901) (lf 16040452267) (lf 68725987057693) (lf 3482023)) (node (lf 118207768879251) (lf 106115288604825) (lf 15772459235) (lf 3244363)) (node (lf 10671579287) (lf 141300197744801) (lf 8389501035) (lf 3539327)) (node (lf 30239724216359) (lf 14430134419) (lf 17248755897) (lf 125356808634426))) (node (node (lf 5436088337) (lf 91880723694654925561987088) (lf 139103053717661) (lf 3424537)) (node (lf 10330573015638421438472) (lf 483373) (lf 130307766132901) (lf 3408225)) (node (lf 106113677910173) (lf 125907840311429) (lf 8523735147) (lf 94568469331996)) (node (lf 1384489) (lf 990910679573217428) (lf 17114816731) (lf 2064508)))) (node (node (node (lf 1409359877) (lf 10994520702001000833058) (lf 123709622509781) (lf 14093884496544365527102)) (node (lf 5704425491) (lf 12550824099) (lf 1144036915530088606) (lf 3473717)) (node (lf 102814874558611) (lf 69823216672799) (lf 1071984270166999206) (lf 3285391)) (node (lf 2885984291) (lf 7315497029) (lf 1657385142991847472) (lf 126455112319016))) (node (node (lf 22541129293829) (lf 3288719399) (lf 16846151899) (lf 17248821441)) (node (lf 954846693886673028) (lf 7010591510958326464662) (lf 141302345490593) (lf 3506497)) (node (lf 990879889489084556) (lf 140200551866527) (lf 7449976939) (lf 3391869)) (node (lf 6778331173) (lf 15034097868) (lf 1859795) (lf 1490998))) (node (node (lf 112711552966797) (lf 8781505959783715651750) (lf 139103322218715) (lf 3211529)) (node (lf 118209782145171) (lf 864792845495894168) (lf 15772442787) (lf 3391829)) (node (lf 14966579351) (lf 1153027620231119024) (lf 8389501005) (lf 100065759117336)) (node (lf 10847144912193109418018) (lf 51132995624981) (lf 15571026104) (lf 116561118134336))) (node (node (lf 14026940557) (lf 106114751766697) (lf 1826911) (lf 3178785)) (node (lf 88520954929289) (lf 8389091373) (lf 1062975421309026468) (lf 3539297)) (node (lf 88521223381137) (lf 125358017388676) (lf 8523735087) (lf 1277980)) (node (lf 10920940892388331929636) (lf 1761367) (lf 2072701) (lf 126458065109076)))) (node (node (node (lf 4630814725) (lf 102816082649251) (lf 14564384921) (lf 1153061709118554334)) (node (lf 5704458261) (lf 303125) (lf 53332690051105) (lf 3408183)) (node (lf 981886983952621714) (lf 106115691405487) (lf 1908841) (lf 3457393)) (node (lf 12013854883) (lf 15906513101) (lf 974931) (lf 102266124582956))) (node (node (lf 1188972292932182020) (lf 7449468967) (lf 1810525) (lf 3195139)) (node (lf 47830433718291) (lf 855785096552431766) (lf 9445746397716005191840) (lf 3195205)) (node (lf 4228128799) (lf 9371810785588483047582) (lf 16040960235) (lf 3506557)) (node (lf 95119098552483) (lf 5839167571) (lf 8523800679) (lf 125356540198966))) (node (node (lf 148437157003280) (lf 4362477615) (lf 139103053766813) (lf 3244303)) (node (lf 963870386419851410) (lf 138001528610971) (lf 57731139018789) (lf 3539285)) (node (lf 53328528777241) (lf 1153027619828400288) (lf 139104127639725) (lf 116558433779736)) (node (lf 100617059377319) (lf 12544200349672429731860) (lf 8523833451) (lf 126456722931776))) (node (node (lf 14027202705) (lf 864788446912544912) (lf 69825498701855) (lf 3408169)) (node (lf 101715094446217) (lf 368669) (lf 108203214782563847118798918) (lf 3457381)) (node (lf 123705863938193) (lf 21878325319) (lf 140203773452463) (lf 125354795368476)) (node (lf 92919941079177) (lf 122610110881991) (lf 140754468946156) (lf 126458199326806)))) (node (node (node (lf 13221568645) (lf 97318390292621) (lf 1008925627905638552) (lf 1148555359906676926)) (node (lf 83418980732527781374738436) (lf 65425170161703) (lf 53332555735073) (lf 3522871)) (node (lf 121506840682651) (lf 106115691372703) (lf 7047258153) (lf 3359091)) (node (lf 1351717) (lf 13758931085) (lf 1007667) (lf 117659287601196))) (node (node (lf 92919001391241) (lf 12819243183) (lf 53332555767885) (lf 3326211)) (node (lf 47832446984211) (lf 12953526455) (lf 6913040483) (lf 3227975)) (node (lf 6375858207) (lf 1441187619047604256) (lf 16040943787) (lf 3408255)) (node (lf 125905424130181) (lf 14430150867) (lf 7986798647) (lf 105565599039546))) (node (node (lf 1187857) (lf 3288702993) (lf 123709890863261) (lf 3211543)) (node (lf 48929945329673) (lf 1126004372998013082) (lf 13134550210374361710628) (lf 3490135)) (node (lf 53330676293649) (lf 1459212463857246212) (lf 139104127393965) (lf 126454038577176)) (node (lf 127005875364007) (lf 119311307530437) (lf 16980599019) (lf 1753174))) (node (node (lf 10403094675) (lf 417827) (lf 140202833862871) (lf 3522857)) (node (lf 7969714099905612644488) (lf 69823350956091) (lf 131407277777123) (lf 3408231)) (node (lf 123708011454617) (lf 1794253) (lf 139654017630382) (lf 94569274638376)) (node (lf 128104447385737) (lf 972895731106496662) (lf 2089087) (lf 139653010145376))))))
set_option maxRecDepth 524288 in
private def p2478545 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19ee14c867b03dd257e1db83d6915b0acc15880c9115925760eb82b0884f109c21283fa92b70c7c18e805c92b306cc0d4878c92af09d4441433186620ccc02e495581620ff24a9c53f043125460db8213044d253e109819c929b174c30646dd809605bc09846338e5218cc00146b98e4a1ae2328c7250ca1191632286dc91cb16ac2fc85f7084e2392447c2bb111d252e1ff8401078a12324a4c8090b7e1ef24a3c7fb0b821ef24a2c26f069d1b2e17a87da86fb1b2c1be49438c6217324a0c1af0a3e07d248cc4bf0a3623ac48c84dc927f150c2fd493d84f60a9249dc46707cd222615a82b30492222249cc44107ad24de2ce83d6926b02e405a863a926706bc498c27b0531221614c85a507ad19ee442867a925f18bc496c4130b9924ae0e9886c925302f42e082a2924f09cc135805c8d0b099c34280568def055c254466d8be6081610286f68ccf1c9c333464b8c9619b232ac65500ad249625f84f692470b3441541178296045a490c04f0455191e323867a91f3157c47c48218b5a002403e8821056a0924159491f872e0e542fe46798e4e19e240fc1f5067e207c33c491d819e0ad2363c6c706f9246e02d833492331bcc33b4917819a0ffa48ac5dd0fd1244e16182b2922310340ae80e091ef020447b490f859a243620b85ce9217033415949098596241e20b85cc920b0d641ee49038c5617f2480c2c1056523fe288850d049615f2292c52509d523f604b83d881df03bc10048fb83a60ac2364c6e30c7b0df431e86c891f3013c11648f7828e045a335c6ed0cd523d620b887691e7085411548f1819a0ad2477c5bf03920a82476c51709b6138425f81b3035e1e94293877e91d7146c0e481ee91d30b6c16c85ed028e045236cc73d0db1239e144831505b923961d088e38a760e12470c42b0229237e32c870f0d41197629481bf040d027e001809f0c661ca432e48dd8b560f942ef85e111b70d8c1c248d9837e0da4276447b88f60f141fd48d781920172361c53d0b69090603a824100b918d631a86c306f923562b584730c1d234e25f84dc91a31cac31b48cf84ca0eac2c848cd8a6e15f4126824705b5232e0318061067d23260a58431091918461db83f28c1f18442c9860e918f16642cf860c918b092c120820891871ccc368c7270da12306017805d117b043419482dc805f084445e402d805e00b43c348bf85962252431c56b0b11048e3118862805b00b409187548d8b1b141be48bd864e0b6a45dc6210bf10cbe196832f00b922e610982e0914b02a423383bf07cd227e2f185e910150c6618b831890a711cc30646cf85ba0b84321c143113d085e134805c824702c4032806100be004400780130056003445c8119042e0b3445287dd05ea0b9417887e70f821e6c2f18123080a107420b87e10fbe0edc1ec86cf0c861b9c25484a7086e11cc42985f88c930cac159421781621922091c1050206059409180a100ba002c10b8269036e089a45cc05f11710abe0eb8327055d22e63b782f30f9a0b3417482fb05ee1f043f3879b0c5609bc1ab834f02d60c5c02e48b78b5e0f9a45ac5df0bc20e12459c2f105ca1e5a458c323064a0172457c441095121c631585ca8dfb21c437e46d5862a0aca324c2cd0f9a1dbc0b8810501fa101420d841701421f743ef800b076e0f6436a86490d220a6413c827b0f5e074c15a48ad83ae0172452c41b114922ae42083d891530bc43cd48a78c4217223b0c2f50ec12296054810291470bc417a87a691430a44147800a913f091402e489d898a13a2259c55b09d5060e25984bd028a060a44dc39d073617d2102c7190e6907460db826903a2081244cc1d305160ad244bc6fb0d260a6244ac62b0b99224e190861886330c6402e48918dee1c64369488f83ae223618e82b6911708fc444c14300b9221e13681d704112216323868e910709b402e48818e261bce39886f290ff0f041f346458c8a1ba243ec2cb0b9d21ee29387e490f3156c2fb46818e561a0237ac7270de921de29185c890eb208c33a487388221732438c73d0e211a5607086950e7a198a2b6c56d0aca21be02b837d0caa1cac362486d85620ad40a680d490d716bc1ef84ec90d3116c1f348678bee17e42ab881690cb119c2fc48638bba17da430c45907cd217e29185ca8dd71bb4375485d8836173a397c72f0e621b9a42dc3bf07fd2166417871290af162c30488558e761c42380c7270e01214e31087e88d3f192c34f48518de21cee39e873a909f178c2da484d8e821a66393869890970fcc424c741108f1c9c36e4845878216d2349c64b0d25210e1df83fa8d171a2c3988664908320c4348483f81460f0c1f3471f8e3e169a41ec057006e194c394864c9077012c116465b8d82190602b86410cb520e6025805c906f06540f24835882e1f7a419c68d0e6520c632486d4905f1cc4397482d858a20ae20d85cc87930f242da48298de2209e39e86fc904b1a9c411c73d0d29208600581e300fa0ad240fc7270d5518ee00180570c6e1cac32a4639800618ec31c481d89ba206e34788198e321bda358c64b0d61205e22984630709205639886ce9027000c1be86390e4a1b1a346c6450d192046398868a8d0b194c394868482ef0b54114416982ee05a402e480f82f20d4a406c45708d20e120e6c1cd0ada13e2180c0c108ea0c041f985a50545) (ReplayFast.packedGroup 6 0x9c1b646fd8a4e172a2c7c6fd0b1d1aee1b080030d7529ce2a6858a9353178422985f88f2f26a43cb4a71902a0f5a537c15d067d1bf637e84f694db0c8c2bd4a278b3a28d2441c2c914da289c4ad816711060d3a536c17504ea0d5a535c4190b91224626d889107a927a604b89e894d310642e64a678c5228ca532c3bf0b69298e0ab80e094c321344e44a5b8bf217dc2278a5a94bf116431485f894bb27b451a4a5b8aa626e252cc5b307cd295e37086ac8f7f0bac3df48438822210a10cc243043129560da8298949700440098a4a94a72944005897d851e25f2528c291021e0b7210cc1950431293e15f85cc949b09ec18182a28dab0a2436a49e9835e27a42d185a1149722ac14c4a4986ea291e35f86c693d306bc4f44a4587ca0f9c521c02506dd29062cf860a947f0af44ad8a3d85620acc0ef88d694770a2c05dc28d001502de05d80b70c750a1614282870c6d28e61af86b30c9d215630488550b1128de33386e8946b16e4239860884971444286824b03c128ce20985c8946321542c7492f857e24ba510c40d088228842f94a2f8812257a457c40d0756056c457456d8b22162c1d583a90ad928b6184828313a621344944a2b8c4e172a514c2bf0642189c1a84a27857e256c1a84a25881a24e2511c283061223bc42689ce94431ccc36883dc943f09cc41d43d987760f6209ac135027a129250ec237046607ba2b4c2550ad1286e36384c30c7111e636386bf10de11e41ba4a0b8ace182a364c34d12f2249a225c6c908951126224854f8a9e17ca482c4c3141517c62a185f1120a13ba50cc3c50b6915962b284f6834306840e281ee934b0a844d282a2942f00c40d881f4942b07d40c681f29427073c0f945698ad2162a4ffc9f713fe152c35b44d98a96151426c837d00060eec04683d8942311bc3064a0f93521e62506c30f061a1952505c1a509b9272e2c889cb07561952504c4390949281e1d4843f094528161eb838d07b1280e2ad85fa940311cc06148d1876e0eec46880c28cdf015c32a86b50c6e0eec1eb83d9071a0d8209cc137027218320b1c66f02c5272e2c8858b0752272a185c5db061615bc30549ff93ee13841ad86b693fb15ac2db860893f701fc05749f9894e161430749f78a8a130426e49f5816203824f9c3b908720f5a4f8c58f0936183a4f7c5670a8a162a42bc51d0ad6215a4f6c8550b1527ae2ef85530bf527a626f86fb0df21a4c41882990b4a23f24f3c7cd0f5e279615f85ca93c70d5c1a8827312b525a60d4896893c3104c3f040d181a20ffa4efc6a70e76183a4eec305060e18fa4edc4bf0a3613724ecc5db05fe214a4ebc6f309b92756440858a81a3034424683fa93a7176c42949d1898a148c27549cf8bb627224e6c439087e0df24e5c5670d6d214e2dc8852939316dc2b5860a938f0de428849c58c7e1afc1bb49c38a8617f24e0c47108ee21ba4dfc03302b6039a4dec03103e126ee2ef85e1137315641c249b787760f5a4dac62b0c421f6a4d9c55f1363155c1c249af887e12a24d6c5bb038e15bc150884d0c1526ae1d4886e935317e42fe85df0bc2157c1c249a5838e26924d3c62b0c521f4a4d2c1c51269268e2c889a18cf21c524cfc523098a267627684eb073a0db24cdc5bb054126662ba850c932f051c04080d6932b012c11349938b560f9a4c8c5750996150210bc271042d263e14481b703a60ad415880c9064e017401f82710401263618a82bd069a249c064898a930b09bc163834c92df084c4bd83848e7b0a444b783848e6317b421a472b898e16d2394c27f050218e2393c727074608a41cf83ea8e4f0e841ce83ea8e4b043419482d88e470a2419587218bd20b6a38cc26b04e610ae18c805d021a0b62089c42b0bda044c38bc28f05c11c362d583e88e1716cc1f5470984f60a8a381c27b0541044e2f6800b02260a4417041138226002a376c5c113091a96126898c80071a9400146a38d4a1a8a362c7250e1119ce39286728cc31c9433046bf8e4a1afa35bc72b0d8918de39586368d671cac35b40578e52015a33fc6b30cfd169e39385a68caf1cc432b46538e62194a211c6ed08451b7e37686de84771c6411d46e18e321c5a341c7190e0514d639e85348b4f1c8c2d346578e42169a29ac70b0a69194e386853488471b84211423b8d0608ea02bc65300ad18fe32b8056800718fc001498d8c2614dc2be431384c20c4a456c2c11159230614488c0860317041804985881226124c5c289056507362df81cc91e7155c479402f851200ba157c289055d221e15d8886906f090c41b4953848e254a4c4c56b130f12fc27c4985876e02f41f942df85be015a468c00311a2197a4c1c60b0b160954304858b027e098c32cc659062118de31b8002930300ec100488b80ea222a38fc73d0e3d25fe047863a92fb084c16d497b8bd60b6a4bcc0d1056525de2d6861a885310a4212861a87470e841d1822892eb06ec1004973819a10024b8c28912df17ac10a82da92db01cc014496b8bd614dc30c4197832e16d246fc2fb05d61daa337c66f00ad058602b81610cdf194c394866e8e1f06f427844fd839215ac27e431384aa098c189865991be015a16fc70f0cb10b6616f85ad05b125a60d787a292cf09ec47749658856258c094804d1141258e214842b05b9258618d8352916322c402e826b06a5)) (q (ReplayFast.packedGroup 6 0x16cc30b850507f5253e14784cd036e253a5a6c69f0df529362dd8a4c8e6304443984b358b5e13a2590c407164129b62f38a6c8a1f149c2874861877e218234ec4730d392a462dc8a908e0b16f438244358b2e10d2536c38314d929e62e08a789497027452548578b6e215a4c7c5af1669234e28e88d292ef0b044c7496f851e25ba287c2c30a1d221e15d888686670ccc4bb4821800a20824c0c27113012d2e1618abe840f0b0c10347bf85ea1efa558c2cb156126462f289909333132c4cc456587720eec0018564969306540f145658d820df41ba85648cbb054c080423d807a1974105823d03c92d1e57b80d6968b08541704b438aae17da5a0c0bd0816298a59fc049000a009c00e821d04460b7403c83a7023e0452216c151085a123259ec31505120ac24c0c1bb13012926239847114912cee2ef85530bed239e1a28a5c910f221c0eb826d1676007410148818a9a2cbc440886290db0c542f188e6810b144428985b1010a21b2546c4c50a1a23fc1c0853715192a8e262841f06f2143447f853d0a6e13a41b48aa29677016c020888696730d642a18a2092f3256c4bc805c966f0a240eb832705612cd61f283e7004a01f400548e78512239c06a82b2966711a42fe4b318bb61f02597c1b30a9a29c2596c62b1105290e5718a4307c924ae004892a88070f1c06784028a1f143c2e74b2b856a05341584b298ba61822593c3cb0b692c961fb861696470fa41f3839b06dd2976101801d041124ae145892a91f70a2c47d40d58102035242cc5490882162c42c85f28b1b14642b58a5c8b0f150c2c6415982b2110c2c34add8ba6152456e4581880e110423985d30e661ba43a085f30946160451a49d38612274a590c3b716411e9e3d386210f512c862de8473164215ac0e18a90964315ac2dc8b130e0a1c04058874105662c7e17e88d4963b0d341278aec963718842e54b198a9229c258bc5bb141a195458ac4770c1929c625f851909b9161e53884a48b0b174c2398587146a16142c1872e8b0f1cfc3a2882f0dd617cc2c384a2944f15242e98a26931316dc4c44ac7958e1b32513c5f30b6e15ac396882716251c16239856b16261c1438086df0e82289c1f94b13897e146427c40d5828e0352430c40f10c12c46249849d10a92c3e2db87350dc21cb439d85190ad6218c24c8608953b0a2c0ee82b49537010c0824a9981522b8a00dc101003604124e3c50906f5231615b85b31531081e0ec8527040e231415885b1138d231629388c503b209344e3891d8dfa076458648c583b20de454e46c385f60bcc3ec4085851a0ac41268613056a021458686c30af9081e0ec82070d4b0a3448e42078a4e173c28786fd03b21a941038209118a0764586851107f20ad415b828b05120d140058a9b0376016413b4b0d8b62132c15886130af9143e0ec8527153a143c1fc85b105691a9629385cf0dfa076458683f9056a0adc2d8828b0a1e002c3528613049a007401d80190406256c2be82770a7e08aa586c1d90a4e2a7428885b1099a0ad4158800b029a093401d805c9617009c0054b098b3a1822508c3bf081e11645224435876a16745088434960f17b41c24b05848a09240ce4a198bce2862581c79503521e0256acad505492c0649b85f295ff06bc140808b053110f621e84710949286e2608a1a95fb0b1c13a826d12b6017457dc0c9056d2be631986b506bd2bde083814102052bd611884a9094a01a409f863e95e708cc11784f895e3069c31c4aef835e1382576c17502ce0172575c06300ca1642120c32106a20d3c4bb824094db10942148a6d0c2d2ba60328061094d2b9e20885ce95cb09441044ae3877e10441f34ae18a4e0dea56fc6250b912b7628c89ec95b718bc0bc835695b30dec567463b838e071431d4ad78c5e29aa56ac1e901c5034e0a780d295a717cc419893295a3103422084a4959f0efc208884310b62a540a783e7159b10942464285850a0a924f6c9c90ad627b2565c0a907d92b260d78918958f1cec51a4ac58e762722561c5290b9d2b0626284c903c92afe29385ce957b05c4054810095770b345574ab98a92138255bc2fd02a60d3255ac5230b9d2ace20e86250b992ac6313882a91a715240d788d292ef05040a28976955f14a42e54aad85861bf2555c59b0be52aa62a484dc954f147c0d781ee8a6b083c29a4aa5850218da551c3df147616d2550c56f0ace21ba54fc529037a080a54ec5270a252a6e309824d066929c653886e68c2b033448b84010b661854159472f8be61cbc25149258a3216dc2b58924931314644c44a998c2a0ff24bbc97705652a5e15f8a290642189c0b38927069d1a5634a8708952b0ffc1fd814f00fa034a549c5851356175c305469d8d561ba438a8741067e183c429815502be15bc2b385d910de272c4d5839109450fd634e86990dbe1d041fa494b88020ffc4a585b302a225e2548c2b1056a0bf4058884b0c1d2a3e26283810aa62a364e88a7594ea13a2543c55b150d295e19f8a570b192a2e1fc851094630c142b782571462183a53fc5d714fd2a261db83f0950f06f44e84a85860a095c19f4a83877e0f92540c56b1392183c2eb89c094ff17644374a7d899616d253dc5d90c1126ae1d589aa94f302f420589290b4a0fca4edc1af13b50fd61f9859d10a50dce1b983f494ef14440c8824a94eb) (ReplayFast.packedGroup 6 0x246400a859510ea2694151876300f6183409e863a813f09ec28f8089025204240988437044e067c1148543023203642f989ed0e661cdc34b86f51572246400a85950b4221d4151807b013e000c31d835b027a108c1be48338e4217442cd85d305b620143c987f3062a147c3de89190df61a4c49980970ec6206e1658ada862f065400388b904261c640ea822500821c9c1478721032617bc004831702620224057898d1066166c2e988050f261ef428f893310362462419c1950082001c0048213044a1c6445c81930bde0c5c09880af131a075411485430e4e02243c387e10fc61f743d7844115a51d5e41985f2870f19dc0fa4317874611aa0cac0071172084c38c81d5044a1c9c0208195051e1c840c9817902e22bb418b824f12fa25bc2b185d1070e1f84113819f0452150c3ab878916fa1d2a3abc227033e08a42a18b7f0eba1d8c3ab851f088221642f9872d0e661cec37a89f712322da42ca860896ff1f745bec097088210342f987390e661a4c3688884934326842c548cd96f223324c8c213044a08a400388b9070a25bc4c88b7696f710dc3364b79857e2cf2582c51f16c2276a0c9c0071172064c4d987e6942f0e8409748758b4616541504613860621d20c9c7e70426089411487190f9a178c2fd8213044a08a438c85e3045606dc14782db047e0b840a482fd04a2064c0c88041000e22e4393818b0012118423483850a5a15042b185f70c260cdc2da83cb15be1f8c3f487870fc21d5428f8a6f0d4e1aa435586ad0e76204433c86e10c1e2bfc50b858b08e2152c4094adf858a23c256bc6330c9927c6355871513e20cfa43ac8eb10ea259a4f6c811105e24cc2f98089086e04c24a7c2f50f59089600388b9009e08944b741d583aa253a4bbc21712a1246611482270a86067c26e485190a21b2a477c5e310c921462e989c913da1cfc13086f316321f5241cc7d709cf1f543d688ef11a512d63ec826112310cbe40089330f7101de3c6879315ba1e3a020c213051e010420c88390b5e16ac16d82e1044a052403b81b712a209c4582805c80ef001c45c8213051e010420c88390b560b6c11287270b5e116c2738b85096a01dc197472783720b5c11544b588b61064312832d065617340b4813101520c6c1674077851e084c16d82e10292123c393888b047e12d403b805c8e4f084c1478229044e06441a3432f85fa10642958adf15ae2dcc19743af8ba62722197c7d90fb61f543c287d70ba6272442888d28083139c5c2828f0426001c45c80410152106c41c85af0b560b6c170822502921c9c1538229044e150c16b819f032225dc5bc832f06361b742328385075e2dfa48cc7910f76200c48c880696f3106c1a3852b0b92173c165863092ef20b439183150c610a9e0a4888b047e017403980ff020e0a9c4cb4727844a084c4a8897704e20cbc5bb4041970a01044be821305b216ac41c8007117225bc0868b75124e1c9c08d83530b8e0d32020c04104261c645c28b7489cf0efc208883885af15545bd41d184f624a2020c225170a0a3c1098007117201040e880450452089c2738191032614ac1d7838508ca0b5c1cb805b00f22bb45ba48cd85ea1f3216bc319065e0d1c16b812f028606221a3c5b5119a0d1a4cac3790a290ebe2f585370b6a0d1e28a83bf06f10896109800711720a3c027804b070a0c6419784cf0e2e17ac0a488c1066e2c1412682250a810746109800711720a3c0db8951132a013c1c284cf0e2e2c141d740418426001c45c8347036e25444ca804f00820e140e88717075f052402e434785fa2e141098007008a0d1c3918725062a0c9c02e804b132a08a40cf81910372064c31885c908220de42888787075e0e5c5bc43af842626540dc819f00960ebc5bcc07902a61f9c5bc87cd0fca1f84130833f0d4e1aa439d86f311aa2c644024347800e01145c28213068e0b3c1a18b7c970b001c45c85e308ce26cc2fd43478b962b9c1bc8007008a084c1a38631065e012c4ca8229033e06440dc81930a8614445bfcb7f17071e445c0c2f50f092dfe3f287e30f5e1f341308918868f0d1c5bec319009601e41148397075d2dee2ae838496f30bd43e84b77847e2dda5a6cb4d0a3e14744004b4d8f1a14643c748ef84f62d344774b778e320cda490c3e502420fa241cc213000e22e41478b77124206e42648b0516f20d8c1c285550e2e08ac0a4883896f313240dc83e509de11942aa838492432ddc109800711722c8c49083e508ca048438b83849243084c147800706de0e741cd839f124208a40c9888b025e0b5c2da4b778426001c45c897d12de0b642f18465009e04341f2839d0452249c5bac7cd16e70bd43f341db8a3e1f8a0cac191032a076c4ca842a96e3105c1bc4b6f8c4217745b6c5f7074217e24cdc309133522e608885ed114222e2458c12f009622c25b5c09707ad023604689b696d3098c12a89c096cf18dc5b2c671039d1c8618d872096c72bb408d831705b12d862b589d496bf09141134b5d8c1a08e43044b01902a20bc5804b5b902a221238bc5eb0e2d2d66148800a96af08441134b558bda044416e497b8a7625ea4c7c4570bf10b8e40283030f6d066e14483bf10b6210c06888c90bda211421282e30336263a0cecb2b05620674122833496a718bc20c8a4e96a306b40d18638969f0af415945058b5a))) (q (q (ReplayFast.packedGroup 6 0x1f9c17287c10512178c2da84c506de0e742fd41cf8b720bd42d583c1077e1fe417885fb13661e7a018c0a5015a002a000c2f50b6e1f940188001035e16ec3f181a9033e079c29184c513a213b41ce87e70ab6154c3ce8b03070a0da42f08a3b1089030e3fb8ae30fdd00c6130815d012e00040d181ad035e165c061843f087200c435486ab0d5a205433386e111fa038407389bf06c207b40f486b50d7218d431989dd016619bc2b8823b0a6215a2018c15d012e00040d181ad035e0cfc182830700621bbc373864b102a26fc337403182ba0cfc3028307060a180c17287c105ea025c0188001034606b40d784a703d61b5c369864b0dc2073a0f5c097075619ba0e7c15d01ce07b42c58543119a1f9a061c15d0b2e2dac36b86d10d621ba40e74031800205742cb843705e600c404b8b6b0dae1b44358864b0dd2039c25281eb018500c617a867280030bd40008091012e022401886738fce1f74330c4670edd073e25280c38c0a0cfa018c5b90fbe2b8c3ee400182ba00c413084910676079c2dc85bb0b6e17fc06c859905ca0a6417a87c10d221a3c34682f10cd620c437586470d5603844df833f01620bf418283070c0a277425286610ce610dc0618001039e07bc55385170cde1f9c2f185fb0d1625bc57383bf08220b3c1fe828911920b724b7c79d14061fb2345c7f50ab61e7a018c59900620254073868b05310e2e252838b094d23362f185fa9187192c35882b5056202c417e80e5067e00ac57248b985120ad243ac527059a21721fac47307e9216616185ce90a318a449648398c5617da419c6290b99206e5bc831510e207ec1a7478980061b023aec17113091d5e20b8ac28e970af4393c17106991c9653089668e4316744fe47178e8227c2328c8c30be515fe2a5837c8af311842fe44e780c2055401a86510c7d12c60af864085070a0c4cd442b88e6214c55b84a488470c541a843cf835e07c21d7c2c304050a1e14380b505490e5e22b8384849f18a423085f8847f15ac11f82250f3508fe12e879a844b1534597851913a904f6573837882132cac59b805c81ef104c1bc40eb827a005203bc13b01c100560c9821302121c8c11280150e4a0e042bc80f700ee001c45c872712ee03aa0c5c52b0b9d03ae2f78b8304a20bd411f40af96c229c203bc213044a0054084872500ee0bf44be85d107021c8c2bc80f70326010414782270746064415882b9049e017405781310dba05a41098227033e08a42a182f50f9e1d4c5be87d2815f001c00480eb015d01de112821302121c944bb8723002a0e040c9800711721c9c2bc80f700ee0e5c2a1822904a20bd43ea87d715ba1f6a03bc19f044e062c03b4397969a17bc5c182f5072d03de18a80f6872f21443eb4109802a0e040c98041000e22e410982250e4e0a3c08487190e42254411482270746150c0cf857901ee0bf418c8175026202241cb84b10f6d0e5e1e78397100209ec14c83af0d110e5e49986891046259c3f240f78426089438c8227032200541148397074601040038009163a093c2158aed00f204c407b80ae879f1e4c3c687890f1e1e042e985b7097e29c413d86f10df61bd438f86930e6617cc1e78930821300540c98213044a042421184e7111615fc0db89770456043450b457f832604245c044e792a22e02211c109032617bc109822505b204344bb8b8280ef094403b41098326001c45c8213044a1c9c084818b85ea062a197c33f09421642084c0071172084c112872703260424114854305ea079c5a687d50fae1eb441c8a71097e07242df82fd0de225f441385e909f215ac3ed4109800e22e410982250e4e064c128810912fa17a4211823f8faa1f5c3ed85491609042617e84e6802b064c00388b904260894393838512de133c2f582fd002a08a42a08719047e0424197857f0e46139e17a8838865f0054109800711720e1438b810d013e2642084c213000e22e41c28717021a089400a82290e3225dc0844015844a084c00388b9070a1c5c086897712de0bf40c98727051e108c00a878d0f0a1c64390807b044e1e4c3c7819f065d00561128213000e22e41c28717021a25dc21184e70e4e062c00a44e7800e22e410982250e4e2d3428f807b0fa9062e0cf82270e3206bc3ea40158846150c00388b912de0bf40c98213044a1c9c00a813d0fae214439184e6802b001c45c83850a860894109896f05fa14b40c98727051e062c38c872100f60c5400a831889631ee43de832f9632174c56286f0802b00543db8801100a259c2e98a60802b05d402f801514e21f9200ac6fb0d261bc41d787b910120cbc2e98014875f1cec4118967075e1ef2255c1af1001108e17a8192862f12ac2588616832b147c0d8835d157104f60c982f500f61f32084cb810325027e0c981dd119901ee02082250426001c45c80090e32065403d8315131a25bc05783a3026101ee03d828f0426089400388b90e4e01040c981d50e32089c18b8833032a067c114854300122b6c16580af026210dc3ab89310f5d01ee1478213044a001c45c87270082064c0ea8719062e20cc0ca87210316022409883a3070a25bc296831900be027c03d8789012e206c3a5409f8fda025c40d875c80f70bf400a87b1012e206c3a74015813e09ec28f8089026210dc113819f0452150c2f989ed0e661a5c39f86f51572) (ReplayFast.packedGroup 6 0x30e3d482f91015011607b804500f71f0417587e6808b01142f48604808b036409082cf01ee00041d680c306360d0c1a0880b0f7a0bec18c85bf0efa012c404807b008a114416a812f02520e840118a1e808b002c022810f00f20e5409740c3875a048407b86050fce0bec3b780d901860b3a10ec1af1551030e0278a510c4e186c30c897d0702002c061821115da25842bd892704420874244810d13a204bc0948465011215e42e0878b0ce61fd2061c04f0c4e0dfc2c982d90e32089c11483a308a22d8c086880f033e07042a184f115da122c2bb83ef0af216fc3fe8b7d018515e63c087b70f62121e04b867288a3013c11383a3004604c21d6c0d902420b3c07b8001075a10a618d87e8875b0eb4313861b08a210c42428429090e0b64108857905f61b2c57688b08d971da42e087728af31eec2e087f888a3186422882fb0af21da41c285bf0aea1de22bcc73d12fa002c1c2804d042a25ac287c719045111463dd83850b7e15d440343ad92fa00042cb879310161ef417d85bf0b821df440487fb14a2002c02683ad070a044416c82dd042216c4576812f025211542288089004600943f987ff144a1b5c3498933100a148c27643ad800225f4528800b009a085416d82d90e32089c2d981c1004e201433980970fe61044490412181ee0afc0b4812106cf228c3ec82f90f3105a63e087bf05ca1f62090c0f7057e1b0c00086b5051217a4195872301d60b7452888c10222043400580490a1e05a4090839b07420e5459f896d107505a607b82bf0d8603ac00082890d6a0cac2f482dd0222143c528800b11820124086802f12e2165c2cc83670c32186c2788b730f0a1f643e78097075a15e414c8691106228940b487d28af3067c0d787d513a215ea1d6c55d0ce61f520b4c169075a04c401283a689e302b457183650832122a1b3c001057e1ad436185c70b8a18941b28b730f0a1f3c2bc87d50aba0d9a1b2c0ad06ca0fb21b3c1c106ce13c2361c6c30ef60bd43b646b58d96202a07bc6d301ee1f04173879a81ef000406c80f7059e18ac48a85f716da17e4302831b12d61ad2369c00101b203dc167862b122a17dc5b685f90aae181436987c1070a0ba43c1c4570edd1b4e18d86b588520e12302c0010fd114ee4b1838481ef000415f80f70a75093e2fc8b6d0bee093c22783850aae1d9a29dc7db136a17745b785f90bee18141c285570a761e64391863385ce1f02302c42908ae0cac301c76d03370ba43e040f78bde000417882e50f82227c07b87a70f5217e45b685f706561c8c21488e281ef000417287c101ee0cac3f440f785ca1f0414485ef113e25f42f782f105e60b943e0889f05ba0b6c07b89630336143c3d389530c321ea2287c9710709066e5b784690ef903de2f7889f0bf217ec31087a70aae157c3be8111070902161f2802507cd000631a85b70fca066c00085b901b2143c20980f70f162ab4161852703b20212287c63303b2149c1618605033617fc06c86fd0d6a143c0ec86a50c62221c58685110c060fe414582b711ce002a35ac5b90ff20bd43e8865185d62de43e046338c0a00042dc878b0f220bd417d82eb05f21e143b287830efe0afc1448b79062a077c57686c88c0b066c30282c30a4e21c431986510f820b943e6465183b20b0c287852705122cdc48e86028c67066c30282c30a4e03640ec841f0b96104409e80848c0b00043c344ab8ca228920cdc5b70b7600043d787e5030621643c341838a4e1e1a000c6b50c0a079c2dc85b70b2a164c00084ab10022d34339854903062dec26e40018a0216e400086330c0a1ad436985bb03362d4c3d7419b8b761ebc2ff82bf15ce066c3bac2eb0f811b4e2ca85930fa21f540d7851f0ce6152404484dd16f62b8a35ac5bb0b72000435a8632833710445bc83150a12066a35ac7cd0fce1ebc3ef862b057e21ca302c6050c6616dc2ff80d90c6a2d4c15f87e50d17148c55a8ae7154518d62dd87ae8c6716dc3f287dd0c66148c30285bb0bfe2a341bc86350c561ebc3f382bf05d62ad43e083f90da918d600085bb13cd18ce31986348ce716542cc81af0a3e152440e82988c6b18142dc85bb0fbe1ebc49787e08c67025c2cc8633053206bc3f14633881a124404b86050b2e1a443478831103228945b5843703b618cc31585950fc606bc4e184dc8c6715e4401460580021f32301ca8b056915e60d785970b32025c14c87e70fc21a444188a248a63210414c41cf8a3e1372000c2f50fce073c2db80010fc9060e04480970185000600087e1030616e400085310a022a0c3148a3310ee145c3f186290b2a16640d787dd012e0bcc14c876f0d1e206426e85430af115a62f187c08a6327843ef41838002060c4f085018b721f7a1b8c5231519060e2dc87df00020cec0f385bb01b2060c3da82cf10a1060e00081830fc20f34314887706d6226c2f181eb85ca1f020c1c001030607ac31488770fba28441ce85fc83d71fac1df8ae3004a002c14584cd0b6a178c17287c48307000419d85ff01b2060c3f58ae305e602943ba4183878e033c1ff83fd051a00143148481146621dc284850106e20dbc15c85b510c20e4c2f180a51236060a0e7c1cf0fce11840f4c2f30edd073e3f08001800210343ee82f5039e0bcc3b784670fcd073e2db85bb0002101417a81cf07ca0f9c01287af0fca)) (q (ReplayFast.packedGroup 6 0x48c369841d05960c8412085ad0bce0cc415880590a0e122c30e41238f7603de16585cc813f1eec1658a2b0003000407b81230002027c2e640c3801e00043178627013e030c3af85bd0f4a19ca061c001001e189c061812301ef14043f440c3801e18bc313862b0002027c06187e705d61f0407b87ff0eb616ec1c387b481ef189c3158001013e03dc06187e705d61f042e785270a2e1d541c3821d0b761fa210ec5930f6e12bc3c085490cda08721c3c0cd0da9030e313862b070e00043ac841305d60be43e08289147e05ec4c680c30b721e7a1c3c80b0b721fe207bc0010c4e027c3178ab501ee048e20b875481ef2ad429184130eb21a2c391409f85960afc04f4019837a12ca007c1230032048c00786d30a4e243c3dd4057859a1d5a007c123001e006639e87ae801f1f3400c812307de0bd43dd86d305e60bc43f384170c42229c5b785f711ea17e4007876501ee1dfa007c5430a2e16542cc82610a1606bc26e86fb0dea1bcc35886930cfe1c5414c8aa7001e015c28286170aea13fc50c838480af11fc24289b10f41003e1308001070e233c2c5800f006a28743d7864d053e015c0aa833e8a171ddc07b87a28a13119c565418b814e002a091c01902461eec1628ab282470064091818a88a3105c16286150b990cae02d818683171c643dd82c5082e17341bd861482d31cac46d4123824600640b4832b03160b1420b85cd019a105c16286150a12231456f432b8c421eec162890682d3048c3dd82c51219048e3e681230032187c0c582c508a2048c30f818b0032170c16283ef02d21b0c1b3832b0512294c19880a70072142a30fc123003218843dd82c508a1048e09187cc8c0b1f7420387de86630cc451e450b82de041a091c0190c0a062c16285cf10ba0b142ff83ef02d21b0c19582890c920ac416e80c902460444285848b0c3d048e162829b02d21b0c1b381231316294446080f101da0f2c4b286dc8c0b000431086050b95006600c86348ce725242db85bb0f7118d631a87e8895f10dc22084470f622a643b44413928e16ec2dc87b2813f1d8c2dd874e8033027c00c424d807a006c081888b0046080204fc09f049a104c20e8b4b019a0b0c42c85cd06f6245c20085b3095e2b7c0fe8104882710745a585bc849b027c000875f0eb2149c2098858813f0b0c000809f0f76105c0b9c0cd12962b8442c409f858616f429381d90eb22d2c5b885110a2616c4158824d1239006600c87610ce6062c20e86b50fb616dc2dc87d70fa203340b486c306ce027c0b987a68d6b00643b086730316107435a81690d860d9c17a85b902e603ac3fc80cd0f4f040400d80a100151d8600c80010c5219cc4968833083a1d663b185b90eb11d4e284894a831700043b08752803319cc00087a700321d7c2de84170315006633987bb0f7a1f7c20b80cd0b9e252c2848adf056e22e42d98a3b0f8214ec1fe80a705ca0b9c0a8810102061e6419a888b003a00645af47bd8b721fa23d3c67300021e9c55a85230d161c8c3ddc0010ea91e9e3af85bd0f4b105c3b5c0cd06f6252a2dec5bd0b6e16e43fb475f8ec616dc3af472396e22a32345cab508361a2a110c3bf044119ce0008605858a1d52301c5e305120b744b88111070a157c23488cc8a77180c17982e50ed512ae3f882eb0f85121e17287c2881f076452e8a3a875b2a541f4436588a60e121a1c40f11b62a0a10ec59504390cce26485b4863711941b2412385ea0b941a187c9113e0a242da4045888212aa000c045075a17340918723024601141d68001125a1f82000c045075a172c293885f00020c6c3c387e30fce121c3ee431794d21f82000c0d9008a0eb400089150fd217345b685f90636107c22783170aea0e1218dc045075a29a419942418482224a091c53b02460c6c30287cd0fca1f9c2df82fb05f21ebc3b78a970f3514ee1d68001122a17e45b6812309220c6c199853b0ce61f343f487e514da16fc23688830f5d19ce1d680450a56172a29dc9150bf22db42fb85ef0aa61df43f487e505ce16fc3e087af05120cac29d4123892201141d685cb10be0c6c28b80010b32060c3f487e3035e0ccc3ee80970ce6048c14c433380021fa418d87cd008a0eb42e680d908221b4c1908a29069e0ccc03a81850f4a1f9c17582f90f821e6c2f488c08f4b245443247238e461f823c9c7e108c21dba18dc33b0c0a0fbc17882f50fce0c6c3cd477d8fce21e43cd445186760b941f787c105120cac15885070c310eb61d682f508a116f62de88088ef718bc31387fe8c4b18943f045bd8b7a1fea3b6c0d505b91cf62df87e48e47104c38c41238d1e20642ca87e70f9a1f8c26e854302451c663f285bd0fbd1b4e3d785c10fbd106620c87e08d9725644b4877e8af313942fa44f1952a2b8a069c0d307f5114630286210fcd0eb630286270f99088623385fb010a0f942af836e808b011416182c90c0a0fbc1d6836704420fbc3108b6f0bf211443d687990b7e0bdc3eb876d0a4e115c2e483850aea2c944cc44518c4217e45b782f105e61e543b385bf08ae1e941c285270aea266459285c884431144178822088a31e542e0879e87df17742f48168875b181402282c906362dd21a1c94f0f750c6e3108b6f0bf217dc2ab83970ede0bcc3e642218f5a17043e840f788ae26c2022c0f7008a04863f382f90f35) (q (ReplayFast.packedGroup 6 0x6bc0ed82610d3a184c33c868d108e250455389330b26292c0e2808f02e5067618183710fca259c34c82610a3a1a720c3c4a50b7a128a00cc291018e00620b9c78906ed04260a1833681d313141258511000e06444cf40bb8ab6141a055c04d08fd01d61ae84de80330f1c198401584222d22002c7e90f9a001400c8b4b0fc2006416080051586005401e803f00ea21740fe81ff0156031406480e900ba2c8c59b85af0b66067400540ab913202ec15a4075800a0dec257810908250056084801905820014561801502e6217428b87e3066a031406487e5047e0fbc2b584bf015606ec083818700ea01b44c0802903860d6458986ff0de6136c2a1822c82e705cc302401582120064160800515860f2c19387e3066a02c406280c90fbe12cc3f28705047e002c0e1801489670b0456187e3066a03243ef80b10156041c0c387e50e0a08fc0e1898087df002c0e98014866b0b0408188990147028c19a43cb80320014084850b02e70b040b9427795c2173a084c019000a0c9c13b803d007e042430283ee821300fc01e82c11586217405483cb164607f40ff80c50b5e16cc005810903390fbe0028019064e0b041f780b10192017459b87c109661f7a1f7c2c11132062c08080bb111109de0028019064e0b04561827707de181441680a915ee041c3f1863102de0cac02e83b503ae2cdc27287c10bb609f44ec86150fc90fbe0028019058209dc1938ac307de20b405483cb15ee041c058863102de0cac02e83b503ae2cdc27287c108e6212c4ec43ef800a0064160832707de032405882771586140402e816f020e0b040c581d3002a22a2280c1d7166e1f0427284b388e627643a286df096513963fb861f002a09a44ba800a896718443ee43ef8582040c44c818a87ab1c841f943cb81520b0408181010c2e00f451d8888866b02ac005432b815224ea193c2c10ed509de06280a1020500663f087cd003220b413b8630855b00e4005427783d600640028327000a0bcc3b782c50512178c05484670a1222f41f388b7119a09dc1e0839d068e0ab44bd8384864f0b1442e852b064e07aa0acc0a902b10c9e2f182f30ede119c28484e50bf500660028019058a250a00cc005058a0f542e7801903d6104c1e588a880330b1400280cd07de12bc19389c700360adc45c832b0286029c19a8103003a00621eac4b303d60f54209c61d08260bcc3b84413880e14121eac3d5014e028417884130f350f5616283d5115112ce1bd84af858a03344a5441381d6002a1eac2890bc603ac45e802f0ae601740b784af020d0d8609d83f2864f033454e800a855f158c307410b879a042a12cc05f1181042e209810b07cd07d612c81f484ef0a2408181010b3201c402e4245819a040c08080711111056623389930bf5042e40b877081db11c450440199116091419388b3009a089a002c0050fd100560db8217040100163f080150582001407688990f9a106c20b84050316142a002c7cd0bce12cc3f280050836005441a87dd08e603c406480c501620b0420283b70c221b6c36c8847102a1b943a089d90f820a2459b805d00be006447d88d50016277400680470d7204c421b8b21140e0d841ea4019880a02c42398611108e1d0458f40058f9a005425980190bce0b0414682b3056a075c002841b0c2e059402e80fd0652042c0fb81fd010e16bc1da899d0fca1f0420b827d0bb61f7c4ec873f0cae12fc3f14019802a0b0444c841b082e12cc20282af001600f400c87ef0fee05643bc4019855e0054160889901fa193419582b70566075c2d8827900161f042ed841b082e101432480190a0212fc41a89d90e7e195c1db87dc80332abc294820b00ea18c400c82768657050c19583348c9b005416080fd055e226414482b31112222c036800b0836105c20286490052082c294836b0a020e74116823e8c93106c20b8405037e06ec11f85018a021fb230ec2f30ee50abe00a82c111320abc30e4635807a002a30fc23f0fe91876160800b116600f430f82690376075c10042af8582185c157861d065201720b2c61702c9187e01e80a70c2e03f40b2c16500b9187614489008c2f00fc0b780fc8c2b1cfc25f8656802b1f343f08b730fd200542f3c1e3080a105c282457385120b6c158824384862d2200ac01503c7106c3ee401589661f94259841705ca1f0417885e3058a1f7c3cd83b708e60a242028015005e23040f1805f05620ad454882fd016203b42b986110dba1b6c36c8847086e20543728741094612941ea88530712055453f45bd80ce05820facae903e9166619382b704860b6a2cac4430136257a2c9c473151115d60aa84a4895f0ca402e803900d612bc00545078bc617da259c41709661f343f485070fc1142e28287dc8a0f106c3ee84050a0b1f7c0ac876e8a031fd43bb815988e60562259c4b30f9913fe2b389cc896707ac17882f508361f9c3cd83cb8bc60a2407588c10316012c0b786dd0252115c234810f0796104c1c2418b8142062a0acc3b702b112be087812888ff04c4014846906d5104e2ef8a7c87df033c3a986a48663043c043415981360562120c55f04590876053803902de03fa104c2bd001e077c44641238582076415b40c383b22bf204fc1d915fa0822007c17b02d60172000c00f01861eec0008123082e1c62000c7bb0596241c00087bb013e) (ReplayFast.packedGroup 6 0x103404b89f30bc60ad40ae80b3086e10fc50188cd0f1a150c2ab830103470e1423b811104d205ba059c3d707ba0ed42ce85b51392182c306878f0ade159c26289c106b61e32001c40d012e27cc0ae8261035a068c53786ab0d5a1abc33386e10dd62444073832f03da10dc21f88cd0a860c042c580b300050c0655083a7068e0c021b5c56b1502183c1a3c257092a295a19bca85067e03b44fc8477074e2a4c4d7405382ba103404b8811102a09fc14c832b087e1d1c3a2864b0dd6244402980e6865f081446883d6865727cc14c88850b3e231c21f860b08ee2a82001c00309fd0b7e53f886f1542130432942b588d20a9e2af85fa854710fc1d34281800a1d5213fc81116b509de0d1866e80cb00445b584a911a201940d1883c81f7025c4f9815d16d608142ce80fa84d3198c333873b0d561ba4151416f836a103404b815d01ce09a4353873b086a05ba134c15d081a025c0738911036a069c542883d006e02cc56b41778c6e193c01b40fb81f6182a029c05302ed08f6051844d0dc618f42eb860d0c1611dc2b882de8327063449a41778b4a09fc14088fd00261aea0b7c8fd006e1354327871f0213175c35b40538b4a09fc14088fd06ba18dc327865f006e014c5008ae881471764238860c80330e341c884e0800b00143f44007800e0062002c0050fc1006629482cd047900163e68019000a248c318800508360bcc178879b01461dba014c277077e210c42d8ac3029e12341bf8453148500163e682f50fce1f743e68019000a0bcc3b784050c0a0bc43cd817703d5001617984130032001401482690a0a07ac00c800505e217bc3cd8193021205ba134c1eb00321dbc454817782ee17bc0c9816f801606ec0b742418bc60ffc20085b3119210b416e402983d620d4178876f06060ecc05885ef0f36064c084818b00160fbc01440ab898e154c275409d813a0d7445580aa840b11dc2ba40fb867e12a41198a928157027452a4029837600f4026802901f602aa0b2c08f07b103ee07d816506d609a447c419d8ad608920bbc2cd078e031c2e78ae107fd05be1668ac3007a029c0268af7020e00a40b7805d04d209041b5415984d22d5a00cc0190fc105262a4851f0be60814577404195c60dec42183ff029e2b3200cc7cd00322dca010c041015216bc2d985ab07820f0c005831b009a0e1410a82db05c205241538177066e089c2a185550492067c1a384b48033008400c819d02b2028c178877e82b30bcc3b24021804200640ce841303d605640f4421d85b6087417041598bc60c0c195850908ce0f041ac85fb0a860e7405182f10f3e0e1413089eb0d961e8c28f84e10df61bd43588715065e1a72085c39d0ac1028e1958159078226ca010c005033a00643d788a505e20ad4179853b114a0efc3b387790796028c1df83cb15c60fa408588170522002c010802711e50f2e26683c886670ccc00543c9851e213a1d9c3f50e11006600c87cc874f2a8453f860a8603183c30685d915410a8e4fc833e803300643c34283811e26da00cc2f3003108760a4811482bf09842b589df067d00663b7801916e505562ed8283109a183207fc291079100e643b87e480331f740aa841303d611cc3ef82f1033a0064257826106060bc423b847103b61f8c3cd81af02be0064075800b009a11bc52680ff0162007400f803907fa23cc1d983c5070a11a42af83a682bf1a5c34d88230d321bcc32386a70e8227c44ff89410ade232c32a40ff814e003413085e308ee11c4237830301b2293438182a30162071c10e80ff02be1b3c38e811f127e272a15ac2610606259c2b5851d0d321c5a0aac1eb02aa104a11fc37901d10556181819d000a036417882b507960554203879f0fea03ac08481af047e002a084c5e301420a440878a5105c208541088109025204b4027839682ab1f7c3f181af076e09ec18182610a3e055434e86790d1a1a644238aa7128224cc18081c7038a292c574897e8797178c45480eb14060fbc234845700160dc6148810f168a0e12193c3710fc90ad6178801909620ad43cd830309420984075801901b21f8c00581db0fca06bc00680a7096611fc0a98747067e0c9c35442b5803212c4454826101d6006418187e30016076c0d780a7056a05543f28a070966054c25280ed067e1aa440886f3079512ce02685e3026204a42348457119204341c28557042a132c114854116ee158c16d860f109a0a8a257c4af0f3512c645484af81d60fbc00544a18942259a1f7c5e307dd12862b586990e82183a11fc00d04c2147c23f86fb0e8e27dc306860f064e166c2ec856f0d52137c19f835b047d11fe28f82610d62057c19f84a114610c9e37988110c1a231c2cd83270531057e13086b10cfe0cfc273894082ab1b9437786e70e761ac4379860d0c1e0cfc2ec856f02be27fc0aa8654882700143d743ef940620340e0804d11e50f4e0e48986879706bc499808f013a0dbe1e98a1b09bd0cd60e4828286632904150423f847e0df203ac1b100e90a8e13c85b312aa0a8a193c3d109bd0ad618181c90a36259c25f86970d361a6437986830e82276c26f84fb09f20ad4297835b149100660508018856b15ac307423f82aa12c20cec41b033907f6010836e833b1f843c38005033a1f32074c52301d106763d78b71082e1f743ef83b70606101413d819d0fc6))))) (q (q (q (ReplayFast.packedGroup 6 0x17bc3c387e30fbe1f840ed8261035e11cc0ae8a6f05e6207c019800c8217178c52f408596e6008406c85ff05fa0bfc18187c10216021429481e9040a299c1df8041159e0dec26283cb11b208665ac884e83d31ebc06c81e8810b00845b982ff0f82042c06c85ff06760214001841100820b3c42880bb956a2b62020c3bf0822178c144884f098a0dec020845905ad000e0008002810b00845b982ff010a1f02001c0810bfe0cec001862901760bc43ce42058bfe0cec00080030102214416187b083d3178c16182890eda0aca085c08501ab000404087dd082203460f483bf0bc6119c11082810bf62a0c1e484cf0215021618182fd01b2000404087dd0f5e07a403ec6030512178c23382050bf60b6c06a897b04320ae200ac289002a0aca020c3bf05120dec020885b1086034403e84250bda021419942e58fc2102c3ef42e38bda236a16fc00b07860a0216bc3bf08f61cac1a142b58002000a00ac0d5002900ae000802a8547070c4c4428185020f9a150c0ad02610a4e0c783ec85030214052800a84ef178c50140e587ca138c2da402185ea1d5400085ff067600141328021059a20cc3f340218eaa09a417a80010bfe0cec0028277004203943c84021867600042ff800504ca0b943e080e506ce1b0c054845b10d22b8c0104277800217fc19d8005105a18a43f3427190ea1f92134c00101021f72132c41d0002001212cc3bf10c2299c5708a948167119422a80b284af1cec411856f038e0cc2120c3b7048105562dd8154800f06fc00342178b7e085a127c4070b29083e203820e8483165c2b240af8a3202ba04fc2bb013d08f618689ac82ab0c240aa4029882200a211dc5191101085e28d83d2841f16e42c9420d8a462a3a102c5e305b907f615e83868347000438141938bc620e20c7c39f03f906362d083da83130b5c2754177957e1f920b7c6f311d9059629c84d0828f178c52d411593621e6a040c08101f72dcc072c2e50ad218a417982f1049d005614482b10ae60b642f58015043102de16285cc816b285450940b386e217ac1c240ab807e041a040c5ff079a0cec00140659092231a031c5f90bc61e5a02fc5290ab61c3a029c23509f100ee29480aa805f178c2fc400380061f32016cae901c9000e0018b72805702f41d9400d8d5e1bac353873b071608f425240038fba1f84001833d05e20bcc140815d05ca1f0420680970056199437387131222039c058876f05fa178c528840d02ba00bc0768305060e0c0c01680eb0c06002c00683ef00760b8a017c3ab15d200bc254403b8c8200ec4e589ef0afd00ee28f883c805b10343ca828905660ae416d82c304321dfc296803310de26ac4d7402b80060cf417882f3060a0c1c18182fd0502057417287c10bc6103404b800500a61d9c3b4828905ba232401583ab005a19a433386e10dd212a4253802f886e181c2c385fa805b103448889bf0162244c3b2402b85ca1f042f1828905ba00bc4be8815081a025c016819f00561d941618207056603540a3808100ba085c00588e1022a0dec01d820b0bf210cc2e183fa80a70a0417287c100060bf42f18a51000a103404b805300be1e6c07582b5001600340268063033e23cc406838502220b7409785b3031205143984063902a27cc40885e304fe0a6421b843f04f2167c2d187290bf60b6c3638543041a159c329405385ca1f0417e85e314a2103404b881513e60c14183879b01d600b4301800b001a0fbc17181a7102a0c14183840d13ba195434084d9041e18e416f843f011900b640a89f31022178c13f8299086e10fc13c859f0b4617ec55082db0a860834329886e8057103404b81af035a09da001c2f300061dba00bc35b07b9000e140815d05ca1f042f188a9056a103404b802b00061d1c39f87450e861ac4349864b0d3e20543758a85067e2444073826100c6005c1498011005a064c150402d82ba103404b80e713e624442f18064802f025c498805280070a0404b840d02ba00ac17287c10bc622a415a800304ca0eac19f86a90d561ab43578811102a199c37086eb13e6244407389bf095200b421b843f119a150c52b85910ad6159c36386c50e52148414c81a709ae059431c400382ba1034134815d081a025c408881506560a4c00180b30d2a02d405c80170d4e1aac41186670542039c0c6801102ed005e206809713e6057454282a3002d02ce001840d012e27cc2f1815d01661aac35686af0cce1bac48880e700cb019421b843f140623343db855702dd0196008840d012e0cbc032818f031a095c2b7823a8167000c206809713e6178c0ae8a85002e10dc21f8a03119a0e9c3db85570345005e0ae8a85081a025c07d83d707ba1bbc2ce80170c96183407384771079000e13081ad000629bc41289a480570a040ae82e50f82178c45482b5081a025c14d825901661d1c39f87450d62192c40a86eb150a0cfc48880e704a20984058802b00a6067c149801100ca10dc21f8a030bf223342ab82050586082c57085c304821f8c0d380b70fbd0816206809713e61e340b7c385022205ba032c15d081a081403240b382ba103405982698d521b9c19b40b390222054206809702ba0b943e08289053622a407585e30656067c1498003016623040258271107623cc2a1855b03da13442da83b516d628141b587e483db149c0ec83ae8167) (ReplayFast.packedGroup 6 0x18ac3aa83850ad62424599843f0fbe1dbc563824e810f0c1c2f187c104fa10dc2ee85e10bbe16ac2d6809705321a24348882310620cd4517800b0f5e0e1415f843f06c61f7c0678403010e052c23f4487890e1e6a245c03913c208fa243c5e30c65120e2f085df13720f2c48a800304ba17842ef85a909de17f41cd838484bb18ac12e40b7816e173416587ac88b7000c3e643cb922a000c3e685df0bc2205c31589b90bf90e4623989fc828b0efc52140d1872217e4068814507950e46227845b0796123a060c5c1018103562a480d4858f189c1c840798b7601e2006c5c1001903be16380ee81570b1c05542a185760a82240c4910c610616248818488db1244236446b892211aa20fc491083d11fe248848c88fb1244245447b89761f82230c4b90fc1117e25b87e088bb12f43f0417d82fa1f820c0c1810fc105b60b687e0889f113c3f0417f82fe1f8220ac4150fc1116e25687e088b312043f0445789061f82229c47d0fc1113622f87e0887f11743f0443988b61f8221ac4610fc110ce22c87e0883b10743f0442d8c5e1f820bcc1790fc1108e31487e0882718b43f041d1837a0742207cb1b10e2011a15ac62b0569081610285c887fb0cac1bd853706e10fd638a8588808f011c3e643ef8ad61bc437a873b0e2a260a020c04116290f86165885c81df003c0eb80ef111d02ce08780b287bb0b241ab40ab82f602aa1edc17b06cd0f664d081a8864f0dac5b8832687ab0dac5b880e887a70cfc4228008879705441a843c98576206a1e3c03f02090ed6007810485bb0c6416e41a984b606a21d9c2c7068a2bec4ab43af859e1bc459743a785920dba15ac2c9155d087617182b502d6249a004c009042603ac10e439986360cf427640218f5600843b4413988ee04e425243918b860dea048c09114c5034e06983fe848713cc121407d89e601f20e8c1d10fc9020604087e4802b13cc00a41ed83da1f92003c4f3000d0e362798572871729dc3f2423f847e1f92074c0e90fc9030e06187e4870f103c3f2412382461f92104c2090fc9027e04f87e486ff26543f2418383061f920eac1d50fc90dee47f87e486e322743f2420d841a1f921b7c6fd0fc90dae55a87e48497092c3f24367947e1f921b2c9d10fc90d8e2798820868f23d43f241df83be1f920eec1dd0fc90d0e2bb87e4867f13343f241d983b21f9219ec5230fc90cde279883683cb13cc0f243338a2a1f92198c5130fc90cbe28887e4865714343f243298a061f9218fc4cb0fc90c6e26287e4860f13cc1bd430590be1f92181c399076100b60ad802c8603025452a407f80fe045a13ac2c7056a0d4413a831885ff0af421142f58756098c2c840d58e6e1be406a42f3906224da172ca1b039d090e1658b790daa0c54144898d048603140b888e882bf18fc437815f13ed0b8e1ab835104e60c62168c5e30c5617e2002c2d1000a018a16bc2c7056902ce059812c854b0c543a542578baa10ec2f94079861a095a00ec01d00f10a8e22186f685430d5c1a8831f12ad08d602682a0800b18ac31482a3000907462628524822f10c408b4011817a025c13d80010d9a1b5c41186930c960744152829901c60384020823515aa0044030883c859f000413e85db0e3d031e1e380c707fd0ae619080c5169d0ad61ab834f02f60c62157c01b15350a8e2ee88ba850326cc3cc42778b721b6439d83d483e7098c0f941a9835207ba12ec6290c420972134c0911681097615a87da84b317ac171424784c60954437422181d61d3210cc2150a1d081e10b858311d50816208837883d7168c0e741e988222a0a060c3f307e203044e24199934e17da0b7c6090c1e08c453f4103968e040a0b2c3df1669057e0da8af0828f051c023415d887e10e41b7414796e60bcc3b7862116de000c48a85f908ae0bc408a85f682172aac26e40fb833e24c206ac5f30b36073a068c42f091d02ee3cd855f0229005e21f8016810b09ec13e87aa8103226c2ac889c80fb14fc123857a80ef06640048b2680cb0ee41eb405f8a6e0e12023c0030fd1010609b807680771b9c568402b8bd62d12014ca7509d500860758794801b02f4205847307ea24a40328a7880072dcc01080d90bfe000c134800d077e00ac01482c3159e0dec570803b098a2a1c46c88b30796086201dcb7304d2003420880d103d500ae2088629125a0b0c12c400d84d2000c0428b730042003402081eb008e1f7c17287af05e200ac3d0805f037a09dc1b1803b06c9011e29488591152017c1f082768083000c006852904d22dcc3148a6a801b09a4001808516e6008407d81eb001a081c020400d801a01063d782e50fbe00ac3f0400d8fc6178c06c82c3166e0a24495800d05e61dbc233807d11de17ec19485c30a86059402e8281108a0f0c00580ad0636011c09883ed070a054c1ac85570f36097419f816f0d51003614482c30fc60b943ef87e10fca057446a87470e86230c34182a2800703540068b73004203642ff833b0006020405d804103d502ee20882cf01750206208862914ce116454188dd0af1000e06a8b730006020206ac00d16e603540f5400d810a2dcc010800d021607aa040c0010102121a085c78706f2042c3ef87e108e60574130815f14de1f943538523098a143439d82ae821718a40a3400d810a2dcc01081eb04d2042c1728001079a)) (q (ReplayFast.packedGroup 6 0x88e111879a868b086c2b0404d809a1e6a109c2130f3509be137879a80a3086c028422b84561e6a114c2290f35013e027879a865315743cd43218abe1e6a116c22d0f3506ee0dd879a838307043cd427384e61e6a189c31507190c062f0898e85bb10b41b142d7810e21e20fdc7fb00061f4431581fa842308443cd41fb83f60b5a11cc2370472068a113c2270f35006e3d6801b0f0909862eb8a0a8467265c06b805905b907ce12d8a7283df256c1a741b994061e6a0d8c591046616220d2cb0b0e160fac2d5834682e7113c1c240dd8b76083c05f8172817306e43cd40658a3e02f405c81f30362195449a86b3034a07bc0f8826101b603743e881a5098601943fc8549039e1bec349893280cb130c49986910d1e20c440c81a50a3e24142a185450a96137c437835f00ca10dc481402d801a0c3418780bd08e615ac20386ed04ee211c33186e50e82281c0168a7f14690bbe3ee84410fcd0b3e0e487e7010e15ac51187c10a0e1df42a1825b07b106f60de879a8243152409042c5880e10aa160c47506c10426239873b0db228d4110860f0b3e167408483f0857311cc39d88270ad612fc46a827713fa0884029813b0bb60df43518310856f11142a742af96ba019c32a42ab93c61e6a154c3df0b860c6c1b482c7065628ec29e872a85430c6c1fe428d8a6e0caa0c0c33d03010a2e22085f2850b16ec1878a0d0c760a12067cabb060a0b140674275853a07cc0d8893484db0b242e6416b80b205ac0a782ae849b150c2834241897e0d6c12042458c560f22110c47114f5014e11c805284031f743e684670f360b4431941ff8b520c7c2fb8b6d0ac107ee136827483f312542c441f787860efc06b41d78862052c23e41d382760c4a034c58b00d216220dbc19f0be106460a0805c82c3162c2c4823100d301a434241238a92048a076c4710bb203b45ae8067027205820c5c51d09f9060618d832b06f60e2c29b836482fb07244698829131105464df8a37115d048e57f851f0de6073c270890515f2168c18041218ba616142c641058392100a07ac33d06e103ce4398411077e0afc1d640ef87261172064c419149d031e168819307420602061c2eb069a0c543e0403f83161dc200dc7df082e0b043ef80cd1132006c01f80c7001500fe3ef82c1007e23c418381d880371f7c160803f0036091407a80c31116008c10580c915c225ca064c0c300361f7c0a180c901de245c1e2845108fd03be061801b11160b043ef803f048a03d40118ae1041500fe06187df019a0b04154824d1475006e06187df019a0b04082801b007e28ec47881d701e60762064c0c30fbe03341608415019228ec47881d703b203bc079c05d02a20c1c4b940ef807e05f408240c98fbe105406180cd0582006c126817d05522222061c7df082e0334160890b024616cc1838916813f030c064809f0fba20b41f0862b03f219443f340c9818607fc06480f310b1027e160809f019a105c44783b4813f030c04f87e3056a06f4090409f8fbe0edc061809f058212fc0e980ef001606440db88fb16f21e6c19087e9075e1f02077c09f097e0edc160828d018a0ae444786d501de1fa400787c101420414167876f083a1b3412741d3813e1f7c06182c103761e6c59781210df22cb444a88310ede093c20e410185f21f9a077c2c1111e003c07e40c981860b040fb803f12b60ada061c0c3054209b407740c38c4e1fa4216862b0fce174c06482010386074c0eb81010186003c110828b08e6027c16089fd0e862b0c34181fa8517027c160818b0c4e18ac2168ac30ee61fec3fc87f5088e289a110c2c1019a0f1c1e54101801e0b0405588d70201080616083b3040200fc4ad80c31159032616080c912b60d1401f828a81930b0411080c901e6255c145c5c304150886061890083f71f8c4c487e881870b0406181fb0402082c07782ab05520d542e1810483f70b0457e81fb14560882012c025147508864ab816b01860b0406480fd15fa07ec13782890b62027c51d802509da0a2c2db822085171f2c17387a884432bf40fd81c304de0a2c160828910e20882145c09f0ad62c4c37f86f3165e1e6a061c28d051618d204fc0c303da030c160809f007e07fc1c38366813f21ec04f422190061f1c17787a2835b02ac18c40bf877a02fc1f941098e7606b41bb8a3502121af20d6c6010e3e06b419440318ea21d241108030865314cc523837684db09b4007406780ce1292169c1c3053a0dcc19841ad8e761b6423985a107e2166c27a8a3481c71974252406780ce128a030c0e100c2038a0c6c5c30b8e103a0b1c2bb03b22cf204cc1ad012a24c203ac42d02c501c604c835d031a01d2036c2e30bc609bc1e48945063201b403882270402082c47282d3066e0ca42da4483881a110404b8b7d0b3e14c449b42f3881a110404b81af0a9203541798b7c88f7245443341b1836226f2201c001127907ce01981f28797256c4ae8978868f0c6416d416d82da116423d423f887e17d20c0c561070611b20b1c2e3069e060418c4037947200da030c06102c5033e1a3823e810f178c48a848300061f0404381bd056a0b9c3cc4087810e0f2c3ee4087922a000c3e687871376240c1e585a9010e13a41cd8028810f121c4dd8903090607040dc819f122a17842ef85d1067a021c067436385960cd620e85cc819f) (q (ReplayFast.packedGroup 6 0x26ac54086bd02760dd42038610803715ac25f85b7079a000c12e801b0e7e1d0c3a088150de61a0c59780ab076e101c2d3827d0f82018c126843714e20a541eb40ab879a09743ef8053882e242448380b7059a085c3c2401b8ad616dc30582fd0c12088451a8003079a097402985450a9609342a687c106120c2c00d84770ad6146425f85b71492091c4d5858e8037006c1658909070e1e2a029c56b0b6e182423b860b146a014c4ed80aa80a7146425f85b70de21bd44138715124a014c43183750756196a055c56b0a3212fc5978a7109b606d40d380ab0e220582062c2310b1502ae28c84bf0b6e209c492824106ea1c7c55286bc8087015c00f87e90006000402187e70ba61524145872d0e661cd4413873b0dea1b8405584bf0a3215ac59788d313fa2724431858b08ee030e02983ab0d0902ae3f4804300ae1f9c2a4801f0ba60a2c39b86eb0e661bd4368872d0e76110400083cd01560314061851703061f7c3028195120a11cc14181390c6e0aba062c001000603642028835027211cc1278b5d030d030e43e804681571fa402180570fce007c00180ab0f9a105c43e40ab8a92174c14587370dd61ccc37a87390d261cb439d84410002000c06c81830f9a06bc0a48195039e0bec1ad82eb0f8207f43d78933011e0f440768a1a80a3101c239851f03e61c4438d81090dd6281a021c7e90006107402180ab0fd20144023842d043a1dd2058c2cb0f9902ae17c80aa8087010c3ec40ab8fd2000c16e87d880af02ac02b80b10fc6099420e87e9003e0b2c1e68327106a18ac10d825b0a3a021c2f781e708e60b3c3d783130bee1f042a185db10ad02ce1cb876e816302ac00f80570002099416583cd0fd21f8c19380b30fce0be420e87e70882101400180d901621cfc3a28743105e1bac34182eb05f60a2c22487c10ede151c0b883610f5e1c94186818b061e29240c340b38fd2174c3f340b18ad628d441a40ab80ae1f8c00f826505960f3419387870a52172c1e6818d0202027c0038529059609bc0de837d133a082c26480f903ca09241a640a9873a08e40b985f880af1fa400187cd00861fa400187cd0596007c1e68057064e1f8a02bc2cb003e02a43f4830701561f8c02b87870552032c06687af0596174c39282fb05f20bf43b783710e4d02ae16583cd0c0a16dc22087df0b020edc239826b0da2211c49c87450c22022437580b101c502a63f388bf008d007e00f87dc80d309bc1ab401f8fd2000c3e682cb083622543f381e3003e011a02cc13f00d1007e00f8043885a03da00fc01f00861fa441580518596116a021c01f0fd2000c07b87ce803f007c3ee403d81860be41b8401f803e17bc240803d0fd20484021829b0f0e031405483bc808717bc240804302e20162021c5ef090200f43f482cb10ba145c2e980430a9217cc39986f505d60bec17c87c10ede02a455e80b30f0e2bbc1ac83e90e1a16cc1df8232803f01442f784810fc600f4165836b060e210c0b5847f084e007c02cc2fb0edd01462f784810fbe00f402180510155007e054801f07d9010e21b8305003e111c3b7401f859602a40b88abd020e0f9c43f801f00860164039806b03ee04ac15288f681570b2c3f485d3015617ca028c03d05f601443b740ab8fd21cb439d826b03021f8a028c2cb0aa2150c0548171157a041c028846508aa02ac02683850252086447b40ab80a2115405580eb0166002a055c8f70252012c0214051846a296443f8993025a0b7c00488f6807b1fa41388121007a01442a882fb05d61dbc3e083ad015206b2028c5d30be609c4396873b04d61f7c02b87e2807b027c1658437088e0c1441f876f015205c455e8ae30156040c06b8997007a053409583ad073e0142090c56b0b6e174c2a484bf0a32048426d86f10dea1cec39987150c1207e42f941218a3212fc2a4856b0b6e174c1ac83050be61cb439a8737161e209c39d86e10dd6048409c84f70c12272411085890ada0dd424d86bf15e90c1621b844707da02a43b74075859201d2178c15b15d6039a0dcc087037108061788200858723bc3b7420185ee08043b742bd858614a420742a188721dba03fc07f08c105e60bc876e847310fc153422f8472162c1178231034509ae2e98390801f0af4155800f063a09ac1a74181860a0dac19e813d05420602154c3ff08020f140b5847e85430aa415042ad8c4a0cd203ac26f00e9077618d836b060a0b1c146836482f70d8414483da818b0b2c17587c105122de436a836703ba03140bd82ad020d0ef617d82f911be1fa43b48b7906c20ef40ef800e877b079c0be82430ed1048e0d78122875f1f3431587e6873b177c1d742d7873a0e841f2421b85ae1e6a063c21b018d07fe10d81fe8403086c10042a7854e1e6a03ac0750f350ed623d879a80db01b43cd421d843a1e6a1d9c3d30f350026004879a816702cc3cd41d183a21e6a0eac1d50f350ebe5a1879a8487090c3cd4235846a1e6a171c2e30f35086610c879a875b1d743cd415982b21e6a015c02b0f3506260c4879a81d703ac3cd43a392321e6a1c6c97d0f350e1e4a2879a86fb2a7c3cd437b8d921e6a1b9c9850f350dc6493879a86c70e8c3cd4361931a1e6a1afc9510f350d764b8879a8097012c3cd404980921e6a10fc21f0f3509ae135879a842b08543cd43558aae1e6a1a3c5550f35) (ReplayFast.packedGroup 6 0x3dc090410b83e61e1a059c82f0de6042a049c75500920bec0a8408d835e0724564813b0346074c20140778852059c0ba80b280e310a41a982510b16158c08940178126103428f86d70df601c4046801705c9012602480770fcd04ee25f86970d361bcc3238683040e073a03bc0a9023e03e41da40498fce012408f80a9122a03e402f8077064217e40c08425027610a40cd4049823e03dc3f380a9122a012403b4151815205420fbc1670255044e0758112815302a408041f38592047a090c34f06ae05d409040a9823e03dc48a80a9022618ca0d3c2450c65045605b87dc80ef245403b4085810a17dc4d48114833316bc1df837e826f21ec207407f8f26015c03f812e815706444fd8056815302ac2fb405f834e245408f877b0152017c09d40ab96da07ca02fc0ab034e047c3bd8915015204dc19d85f9087e017c0cc41f38a6e0d120f3c50716da0d12054c11f034e079c21487c105da24543bd80a883df2db41c241e7922a1dec0a341e585ae29120f1c4290ee907860bc8352834f069c0eec2fb0fcd06de07581b681ff03fc09b41a78202069a0e6c1110f61069e3f3811f026305e4098877482a3072c08f41318ef603ac09840b3816601720a3c7930bf104a60ed8786823f051c3e6411b81ee0d42083c2c9062d03f621482da80e7012c00e812900e6041c07e8417132d044615f81a6816703ac1c6821101660b64148811f023a046c005870b004e089a053c40d02a10076025805702520444087846b06c600740e640a182e20d341b8810d05b2084c10f8129014e028400541cd8426002a0e5c0f702e20b2c1ab835102460dc20ddc26f05760d320d6c0a5015a002a0c6c10d031905fe0968057021e06b20b6c17913c211640b6845f02fe0ec2098c42902760d4c098837083130a3c0c44113885204da008c097002101b603682230376044a078c0f1041106de214813a8023004451741b58f2617f20d6c04d0015069e155816702ea0dc40f7412b82ea017208bc117025d02ce075812b034d01262fc8b6d06aa02ca00ec04907420e5400e822c834f084416d414b8526015a09fc14b027d0486091812100b9065e19f819682d705ac2fe419585a21f320c8c04b025d0636097821f05b1062e19e828d01e9039e2a485f3056e095c175851905f212fc2c483ab093a127c0c586630de22c64009c4db052e004c073418b8a32162c25f80011046209c1178b1304ce072c34386810a6a1ada02cc56b0e5a1cd4413873b0dc207344fe805913910626109800902220b8206cc73b0db2000405e8473081603641f985631611061e1df82d70289036636c8823017a11cc00680d9080505562058473017a09dc3318268829f0ffc0a78154830b205458081b704fd00ae087802a823304640c24181823211b2094c1290edd04be097876e825b04b43b7417f889a1dba0b3c1670edd012e025876e824b04943b74127824e1dba026c04d0edd029e053876e815b02b43b7411b82361dba0bac1750edd05c60b8876e814302843b740a5814a1dba027c04f0edd05ce232876e82d711a43b7411182221dba08fc11f0edd0436086876e823b04743b7410f821e1dba0b0c5ff067105562ff847e829b17fc2be413f8bfe123a09dc61b0fd104de30c87e88263115c3f4412b865a1fa2091c3250fd1048619187e8821312143f4410389121fa207fc3430fd103e631187e881ef189c3f440ed8bca1fa2075c5e90fd1038e09c82ae81bb0bcc09140d9853e0b4a029c44500a5035e04f824281a30a3c1d9401188120042067c33d03b9033628f81f2819702e40c440378b6e062a009c013006d031e20682a2817f17b407f4009851e0022057c09f110d0016057800480df01bc18140b795620012058c385017608fa057c2cd055900e6067841b007102ae22987e8810b118c15340778fd218842fb406396aa1dba02bc1310edd014e1c783890e5d014622a876e808f09bc1a6404385620acc0ef8190803f06ec0ac400f80061e12002c01f079a1fa4001804304ba010c00287e9003e015c02984d3079a000402382cb12120e9c1bc860500c61f7c00780510ac602142f180c703fe0c040b8833306a2092418a81e1051e01da042c7e9003e015c021800500a6011c48487df00c60b2c1e686050c66003e23983b7001e087404287af0f82274c0aa809d0e8a071436f80dc80c70b2c0c1887080a7000c20e842301621732002c0050f82010c0298063086a0ba43b740638fd2010c02980050f820b9c2118003141e108c20e82cb02fe2424068845e800b010c02984230fd216dc0018005005e10d417b876e800b108c0028507089e0a0402ac2cb0439014e3f4856b00ae146425f85b70086007c1e680030036175c2ed85d90f8209741268063000a10dc05581af036a069c02986ff104e1c0440a86f30e221d0426d88630b160d6c1d586b70d0e099c02a881302de1264141405380ae1fa4001801f079a010c00d85db0f82175c2ec825d049a16dc0318005086e02ac0d7859d0ad6014c05781fb0f1502be2db8519097e02ac0d381b508e6101c448835b10260a0c36686d9017e0ae2055c519097e16dc53880af0de21be437a88270e761bac38a892515e6218c4d583ab075211dc54086b7026e1af4252840706e9018e2b585b7165e089411d86f104a6097c1d486d9104e1cec49284790d6e)))) (q (q (ReplayFast.packedGroup 6 0x1a5c33b89a5050a0a7403240578092174c02f404d800a04b402b810f009a063c005800907d50066001800f00921f8c3d887f1003616ec2e98549035e147c13d8121047a0bd402a843b088a017c06e809912662bfc34b86770e7e00644d28285038a036c1e7405f801e01243f186890d1e1cec40c8b1713ee1ada02ac0490ba609ec11e87e30a3e06bc2a485bb00de17cc059808b012a1ccc34b86770dea2694142890504e900fe1978331063e053201ac0030fb900ce20883bf15c60fa421b8359029100be3aa80030229005e33886550066098c05a400380be0ba401a8049079a000c3e6862b0fc6003c02a840d005e00fc28f89e906b6017c0ab81af0886026c13f86e7087a19944df8091026a2a84063873f0e2600043e0824d002e162c3498255152624cc32c407381ae05ea02ac05f0336012400187cd006a18ac00280550ea9017e002804900061f3401a862b073a017c2fc804b8f0607ba01ac7e7005f003c3f1802f05e60bec3aa8049079a000c3e6817105961f8c0178005035e003c22085ef05d61f040508361063201cc044806e805f0f3400d800f801e1f7402480030f9a0b74024800f000600d43e6842d000a00bc0bc803100ea008c21b87870fc606bc03780970ea9008e0bc82e300ee0d0418c804b032202ac02b82d50046089a03bc17900c2078203ac775006901be02485d30fc615242f987390e661a4c37a81eb053101860c68370806b001402480030f9a00bc3f3842d0f2606d42fc85e1017500c613783dc805f0bec002804900061f340cd842d0fce06542f18193089e0d54058401980921f8c409863704c227bc1318a0c801f012422d80b7001d00262d583c10011003e034802f05d61f0401a833b000a006404480ad006202940078021001500660bc82a1083201d2007c7e30092003c0be85d304f608f42a482a1035e00040ed83cd12661a24348868f0d1a208c39d866b0c8e206439989f7157224142f983590032112c210894d0c120c3c13a8563080601840e1840503320f9201ac2fb005f001420c842d005e0a840bc814b006a117422f80ad014a16ac005806f0312045a017c19b005e1f9a036c00507ca07940c7822a806b0f940778a44801f01240368035001d01d64c9818902fd00d6036800500ea1e44024842d08320bec150817908ba117c0378035025e10c409f4075882610cc4d480bb0bf901b6024800300da1f343f38413020d00be2098433005d01b63e6800505d601d43e04069885a0322012ca59004a2a0a033c427008b053c1fd40418a921624389829713ad006e00d803f0fba00043f185490092174c3aa828b081a025c39687390e661cd42418a21008a1cec32586f50dc2135c1ad83b9077601041788aa102be0314305403f807e1e1a02fc5e1017605ac1c2403f8092000c3e682c9007e04dc3f3403f803600fc3f3405b966e1b540dd8141025500fe02480030f9a0b24002862b070e01a40a1803f0232016c122819a80b70b24002862b00d2016c1c38143009205840c9819500da02ea01fc2c9000a18ac034838705fa1f8c28c84bf009209bc02f81750f82190c4e7873f0de60e8c092804f116a17e200ec05d04220b6200dc7870092006c00187cd059600743ee87e30a9201242e9844105161cb439b873b0dd600141378049058a20d40bb401d8036012400187cd000a09bc2f7806705f605c425583730632012c00e835f007d019e3f18519097e15243e6809f000a01242e9828b00b21eba00dc7870092000c3e682cb0fba006c1d7836e8037001402480030f9a1f8c3f383af00360154598403595060e4c0a2400585f200143f382f700fd0016033800504b61f8c024819d006a147c0d580030f9a1f9c1d787dd0f5e293c202808d0eaa025c03c82990c6609e42f18193062a01da046c04900061f34527800504b61f8c0ce80f105ce0bfc3e0407792f6079a01ac03500cf0f3410087e6806b001412d87e30092067428f80030f9a0ebc3ee80670eaa242430280350fbd001617c87e7000a0f341004005800a1f9c02480030f9a1e1c0d387ae800b1f8c0d9804900061f342a68077000901fe02480030f9a10b40bc8793036a0b442fc85df00fe0d12002c42d04f61e1c3ee8005074e1d545388097112d01de02480030f9a0ebc3c382c900ee0dba03fc91f074a01fa033c097081a1f8c0d980490a9a24c434486910d1e208c39d866b10622064370806680f306cc2a686910d1e20c432388190dc227cc0d48905019a27fc11b8b6480cf27cc26e82f1045e27fc2cd8b16806b0edc024847304b61f8c0d9827b013a023404780671282068431b86bd0c9e0ddc01a820f0c8a07d2033c3b7009211cc3f186750cee19f436c80790de61bac060815d00cd023613d81b3126619ec34486910d1e071c36c86eb0c8e07d406040778fc606cc00080490a9a08ec2b58a71033a0eac1d486f104a61b64413873b124a0884540807706ea11cc51a816f0b3a0b0420387dc80ef1af436086b70c82175c23b89fc80bf0d5c1a781750631012602482fb00bd01c608e82d880bf02a408f811b0126042c3f180490152047c02f82f30a3e152417581e30f8203ac07b812100e2059c0ba834900ba01dc07f808d039904862a4851f035e1c7438986930166111406e410b8152047c085811b8242046c0b3837101ee0d3a090c12306e2) (ReplayFast.packedGroup 6 0x14164826f0102007403f834d04160cdc0358318801b00242b587550fbe003405e8a2d146a0bf43e087470d3e04143c3801d004d00a61df841100ce13c2009c7c100260e1200ec08103ee007408e8158803700242e9801b0e4a1f0417e80a0804f0b24023401b94460022009c31506b9002e0eb807d05b1002608f800b0c5601e417b800b0092017431580530012006c1c287830bf1002e0ee800b0092002402a811f057e27942e7801316e20cac16383810a6e00a2009c101023e002c3f3804913ca10b400482bf0b9e107c3ba8049057e173c4f28055062a0d7436a83f9058d002e004811f0026002c21683a700c1004e024800900aa00e416585cf00b22dc4163808707020234009836c8017047c00587e701ee01242e48009083e0e9c02b83f7036e1dd2005c10100c61d543f3811f012e174c17587c1001602140218b3900a1002e024802b004e003c027800b00da00cc087839b025d018e00487dc8057228402a8063005601d2031c04900aa018c2f680710015018e0c4800a80b70a2418a80628083104c02e8146807b104c03c402780120154037802e803b05d40b38319003900861ff808301a5005e33080648013047c004805d0092015402d80170c561724102838b04960cbc01081968013047c00480178092015415f89e5027a173c07b808706560b1c04783830a6e023401e8027147600fa004c1010082003c00b807b160e002402a80d1001601d605f83848013002404280428083012402a805100ea01b4037838b16160de404a8a65008201ea04ac29100f5024e02e86610bf5024607c807880d701ac113401f81da007a047c055065e0cac0ef853d0299000e5608002811b062c001408b830a000a044c2bd0005021e0678002810b07040014081837a000a03fc37d000501e610d800280eb074400140718196000a037c0b9000501b607a800280cb06e400140618916000a01cc0390005017e59d800280bb021c001405b856a000a02cc3d50005015e074800280ab0c6c00140538102000a028c3650005012619e800280870e64001404184b2000a01fc169000500f60b28002805300a4001403581ca000a003c007000500be4ce8002804321ac001401f91b6000a00dc20d0005005e1a38002802706fc001400f8652000a004c36900050016294800380061f74004800f0fce066c024845b000a18ac2f18084801f0bec004c04908b6002401a8005001e02ec31589a8801f002401a8661120500263f387e30026003c28d80490b6e174c004829b0676152446982eb07dd003e00d8013001e01242e987e300120a6c017833b000206bc17585490a3e035403785f301661bac04580950e6619dc389873f0dea260c482856f0c6e2d9c00b81f101be04e200dc00f088a004c01787e300361d1c39f869301b9006e3f18549002606bc000801b001e012400f856713ee2ca437a849507e9007e004800f00920bac3e0831505120004222843b0ba60a6c19d863d0d42007c4a68b5d062204cc15f80210079007e00780090fc6004c17587c1062a0a242a4801b092a0afc5bc81c3003e09441a6802182ea010a00fc9a3154d006e0ed8013801e01242e987e300120cec002801b057e00042a480130be61cb439a8737104e1cec37086eb003e12fc28c856b161e2724431858b0272030a00fc7e30a92003c02485d30be61cdc37587350dc21ccc37a872d0e7600bc002833b0042014c09c801f00820ea401f878713ee09bc0cf81ec8083003c00284a9036216440ad8684803f007c3c3403f801e014c3f185490092174c2f987370dd61cb439d86b700a2038a009c7e30012152400780010092174c017803f0a3215ac58880490ad61f8c28c84bf001e11142a480010ba6000c02089fd10aa1d1c39f83ab093e192c379801309b9013617580190f81010600787e30a920afc24a84970b12010438e82eb009900fe01f800880a710140c185ce80a311cc0c18ae70fbd01363e0864b13ea1b5201fc2eb0f82058c3c340218092145c094813d015e076401f401f801e001402484710146129417e81530375006615d831500b500263f387af005e008419d8009009215ac3f185190a9212fc00785d30006001402c85f301ce1c4438e8713104e1cec32586f3131227244fe8b19053a124c24b829701c10026017801900421dd4002800902ce05d418c805d04220b6408e810f0f0e075400f4009805e00140268089015a0294028800900a61e2c0ea800a80a7001420881e9031e061c005812f042604341b88228801300140078049001a0bf4030834d06a617142e3800b01b20024109868901f601b2028c0890fc6152402485d3000a10dc0b9805107c6049c2f987390d2624c40cf81830b92173c1a58227042a0e12026c7e30a9200bc00780490ba6013421b85f30e5a060c06c87df03062b9c1648786803f007c00540218fce00bc01080188067059c0ba837106320174108807104510086017800f0092174c00287e305d61f0402a8021035a00cc3d9840b08e6014c21b804d02ce05d41b8805d0632084416c811d021e069411340538fc6147c2a481af001e01242e9800300de05242f9808b012a014c3998af90dea241202ac00f00921f8c2a4851f02420bd40d785d304f608f402a843b088a015c499808900661f8c57f8099001e015422280490ba609ec11e800101ba)) (q (ReplayFast.packedGroup 4 0x18ac00b400385f200060008027000601cc03d4003804e1f9c17d80270fce000c00082cb00361eba001c0010f0e00240b882cb016e0014137808106e6001c101802f0492000a000c001001a0be43f382f700810036000803d0fce0bec00480010eaa00343ee803d0fce174c2168179022200c43d7878714461c943e082fd0046078421b837104e600440b687de801b002401e87e70ba610b403484190f5e09b43c38a230e4a1f0417e82fb054201da000c33b003a00343aa8001057e009c3f382fb05d61f0400c8289062a016c00a837b0026003c01940018676000400ec2f905ee1f9c1d7801780ba17e402f804a800300243ee87af005a09ec04b840d0002009c3f382ef0ba60bec17587c1003a1e1c0e480a7047a1c9418786410c7e1b041ba80370e0e1bfc34f827f050e2d42006c009004a0c1c00682bf002e1f7c23982f90fce022443687870f82096c2ed88570a860bdc0494015802a0022012c009060e003415f8017004e1f9c17d804d05d61f0400ac3150029005e42183bf08222b9c0228067085e009401a400d80120c1c01487af002e0024006830700521ebc19d87550fbe28b43e082f90fce0ebc161400d80120c1c01487af002e0032013c62b00f1005e004875502aa1f7a006c009060e00a43d780170fce174c006401d8012) (q (ReplayFast.packedGroup 2 0x1f9c0008131000202443f38009000203dc00182eb0f8210a4089800b036d000e004800101ee072c3aa81110122000c3ee82ef081a025c17587c1085203ac08981b700fa11bc08180fd06e216c41a9808b02a600ea001c009000203dc183841110860efc07981090042007c01f400180020bdc00180058fce) (ReplayFast.packedGroup 0 0x11f000a000c00087e705ee0242002c2fb0007001417c80010122))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478545 : (runProg 6 (evenMask 217) (s2478545,get4 s2478545 0) p2478545).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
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
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h36 h56 h58 h64 h90 h100 h122 h123 h124
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3915 u36 36) u100 100)
  have u67 := (R (R Z3916 u36 36) u100 100)
  have u26 := (R (R (R Z4022 u36 36) u90 90) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u39 := (R (R Z4103 u36 36) u100 100)
  have u103 := (R (R Z4104 u36 36) u100 100)
  have good : Claims4 f s2478545 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4153,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1017,(R Z2221 u123 123),Z3226⟩,⟨(R u65 Z424 65),(R u57 (R u26 Z1245 26) 57),Z2415,Z3519⟩,⟨Z595,Z1559,Z2623,Z3787⟩,⟨Z804,(R u101 Z1892 101),(R u56 Z2862 56),Z3982⟩⟩,⟨⟨(R u65 Z68 65),Z1106,(R u37 Z2278 37),(R u124 Z3291 124)⟩,⟨Z467,(R Z1363 u28 28),Z2453,Z3610⟩,⟨Z685,Z1586,(R (R Z2671 u36 36) u60 60),Z3835⟩,⟨Z865,(R u101 Z1939 101),(R u57 Z2926 57),Z4010⟩⟩,⟨⟨(R (R Z189 u67 67) u100 100),(R u71 Z1165 71),Z2341,Z3328⟩,⟨Z512,Z1428,(R u57 Z2493 57),Z3651⟩,⟨(R u71 Z736 71),Z1637,Z2748,Z3883⟩,⟨Z909,(R u121 Z2096 121),(R u57 Z3015 57),(R (R Z4053 u36 36) u100 100)⟩⟩,⟨⟨(R u7 Z339 7),(R u56 Z1200 56),Z2371,Z3425⟩,⟨(R Z569 u28 28),(R Z1498 u94 94),(R Z2567 u58 58),Z3739⟩,⟨Z779,(R (R Z1735 u33 33) u36 36),(R Z2802 u120 120),Z3958⟩,⟨(R Z964 u67 67),Z2154,(R u121 Z3137 121),(R (R Z4107 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4161,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1021,Z2227,(R Z3232 u64 64)⟩,⟨Z440,(R u121 Z1274 121),Z2427,Z3563⟩,⟨Z599,Z1566,Z2630,Z3795⟩,⟨Z809,(R u37 Z1906 37),(R (R u56 Z2880 56) u64 64),Z3990⟩⟩,⟨⟨Z87,(R Z1126 u94 94),(R u101 Z2310 101),(R u124 Z3302 124)⟩,⟨Z479,Z1378,(R Z2461 u64 64),Z3615⟩,⟨(R Z699 u94 94),Z1591,(R u124 Z2688 124),Z3866⟩,⟨(R u26 Z875 26),(R u56 Z2025 56),(R u121 Z2939 121),Z4016⟩⟩,⟨⟨Z285,(R u71 Z1172 71),Z2346,Z3337⟩,⟨Z525,(R u124 Z1438 124),(R u121 Z2523 121),Z3666⟩,⟨(R u71 Z745 71),Z1649,(R u56 Z2764 56),Z3939⟩,⟨Z926,(R u121 Z2109 121),(R u124 (R (R Z3099 u122 122) u123 123) 124),Z4063⟩⟩,⟨⟨(R u7 Z344 7),Z1209,Z2375,Z3436⟩,⟨Z574,(R u30 (R u26 Z1506 26) 30),(R Z2588 u122 122),Z3760⟩,⟨Z788,Z1758,(R u56 Z2810 56),Z3963⟩,⟨Z973,(R Z2167 u122 122),(R u121 Z3144 121),(R (R Z4113 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1051,(R u124 Z2252 124),(R Z3236 u64 64)⟩,⟨(R u26 Z452 26),(R u121 Z1280 121),Z2435,Z3569⟩,⟨Z635,Z1574,(R Z2644 u123 123),Z3826⟩,⟨(R u65 Z840 65),(R u37 Z1913 37),(R (R u56 Z2885 56) u64 64),Z3997⟩⟩,⟨⟨Z155,(R u7 Z1137 7),(R u101 Z2317 101),(R Z3314 u120 120)⟩,⟨Z493,(R Z1389 u123 123),Z2473,Z3619⟩,⟨(R Z704 u94 94),Z1597,(R u37 Z2710 37),Z3875⟩,⟨Z880,(R (R (R Z2060 u100 100) u103 103) u120 120),(R u121 Z2943 121),Z4041⟩⟩,⟨⟨(R Z296 u69 69),Z1182,Z2359,Z3353⟩,⟨Z538,Z1447,(R Z2537 u97 97),Z3710⟩,⟨(R u71 Z751 71),(R Z1655 u94 94),(R u56 Z2768 56),Z3944⟩,⟨Z944,Z2132,Z3105,Z4071⟩⟩,⟨⟨(R u71 Z365 71),Z1220,Z2385,Z3500⟩,⟨Z579,(R u30 (R u26 Z1511 26) 30),(R Z2593 u122 122),Z3775⟩,⟨Z796,(R (R Z1762 u97 97) u100 100),Z2821,Z3971⟩,⟨(R Z994 u28 28),Z2191,(R u30 Z3178 30),Z4138⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z1072 u69 69),(R u124 Z2261 124),(R Z3259 u123 123)⟩,⟨Z458,(R (R (R u26 Z1312 26) u28 28) u58 58),Z2440,Z3575⟩,⟨Z652,Z1582,(R u56 Z2648 56),Z3830⟩,⟨(R u65 Z853 65),(R u101 Z1935 101),(R u57 Z2922 57),Z4002⟩⟩,⟨⟨Z178,(R u7 Z1149 7),Z2330,Z3321⟩,⟨Z499,(R Z1393 u123 123),Z2485,Z3635⟩,⟨(R u7 Z714 7),Z1605,(R u101 Z2732 101),Z3879⟩,⟨Z897,(R u57 Z2070 57),(R u57 Z3011 57),Z4045⟩⟩,⟨⟨(R u71 Z320 71),Z1194,Z2367,Z3386⟩,⟨Z546,(R Z1494 u94 94),Z2560,Z3716⟩,⟨Z774,Z1712,Z2796,Z3952⟩,⟨Z952,(R Z2141 u58 58),(R u57 Z3117 57),Z4077⟩⟩,⟨⟨Z386,Z1235,Z2401,Z3510⟩,⟨Z590,(R u30 (R u26 Z1518 26) 30),Z2616,Z3782⟩,⟨Z800,(R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103),(R (R Z2853 u103 103) u120 120),Z3975⟩,⟨Z1000,Z2205,(R (R Z3207 u94 94) u122 122),Z4145⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z4156,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z1018,(R Z2222 u123 123),Z3229⟩,⟨(R u65 Z427 65),(R u57 Z1248 57),Z2418,Z3540⟩,⟨Z596,Z1560,Z2624,Z3789⟩,⟨Z805,(R u101 Z1901 101),(R u56 Z2863 56),Z3983⟩⟩,⟨⟨(R u65 Z69 65),Z1109,Z2299,Z3294⟩,⟨Z470,(R Z1364 u28 28),(R Z2456 u64 64),Z3612⟩,⟨Z689,Z1588,(R u124 Z2675 124),Z3837⟩,⟨(R u26 Z866 26),(R u101 Z1940 101),(R u57 Z2927 57),Z4011⟩⟩,⟨⟨(R (R Z190 u67 67) u100 100),(R u71 Z1167 71),Z2342,Z3331⟩,⟨(R Z519 u3 3),(R u124 Z1429 124),(R u57 Z2497 57),Z3661⟩,⟨(R u71 Z739 71),Z1638,Z2753,Z3884⟩,⟨Z917,(R u121 Z2100 121),(R u124 Z3095 124),Z4056⟩⟩,⟨⟨(R u7 Z340 7),(R u56 Z1201 56),Z2372,Z3432⟩,⟨(R Z570 u28 28),Z1499,Z2570,Z3746⟩,⟨Z782,Z1755,Z2806,Z3959⟩,⟨(R Z966 u67 67),Z2156,(R u121 Z3138 121),(R (R Z4108 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z4167,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z1022,Z2230,(R Z3233 u64 64)⟩,⟨(R u26 Z443 26),(R u121 Z1276 121),(R Z2430 u103 103),Z3564⟩,⟨Z626,Z1568,Z2633,Z3801⟩,⟨Z811,(R u37 Z1907 37),(R (R u56 Z2881 56) u64 64),Z3991⟩⟩,⟨⟨Z141,(R Z1127 u94 94),(R u101 Z2311 101),(R u124 Z3303 124)⟩,⟨Z481,Z1381,Z2462,Z3616⟩,⟨Z700,Z1592,(R (R Z2696 u100 100) u120 120),Z3868⟩,⟨Z877,(R u56 Z2031 56),(R u121 Z2940 121),Z4034⟩⟩,⟨⟨Z287,(R u71 Z1174 71),Z2351,Z3339⟩,⟨Z526,(R u124 Z1439 124),(R u121 Z2525 121),Z3670⟩,⟨(R u71 Z746 71),Z1650,(R u56 Z2765 56),Z3940⟩,⟨Z932,(R Z2112 u97 97),(R u124 (R (R Z3100 u122 122) u123 123) 124),Z4064⟩⟩,⟨⟨(R u71 Z361 71),Z1210,Z2376,Z3437⟩,⟨Z575,(R u30 (R u26 Z1507 26) 30),(R Z2589 u122 122),Z3762⟩,⟨Z790,(R (R Z1759 u97 97) u100 100),(R u56 Z2811 56),Z3964⟩,⟨Z982,(R Z2168 u122 122),(R u121 Z3149 121),Z4133⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1054,(R u124 Z2255 124),Z3246⟩,⟨Z453,(R u30 (R u26 Z1293 26) 30),Z2436,Z3570⟩,⟨Z644,Z1577,(R Z2645 u123 123),Z3827⟩,⟨(R u65 Z847 65),(R u101 Z1932 101),(R u57 Z2919 57),Z3998⟩⟩,⟨⟨Z158,(R u7 Z1139 7),(R u101 Z2320 101),Z3317⟩,⟨Z494,(R Z1390 u123 123),Z2482,Z3620⟩,⟨Z705,Z1598,(R u37 Z2712 37),Z3876⟩,⟨(R u26 Z882 26),(R (R (R Z2062 u100 100) u103 103) u120 120),(R u121 Z2944 121),Z4042⟩⟩,⟨⟨(R u7 Z304 7),(R u56 Z1186 56),Z2361,Z3382⟩,⟨(R Z540 u67 67),Z1484,Z2541,Z3712⟩,⟨Z758,(R Z1656 u94 94),Z2784,Z3945⟩,⟨Z945,Z2135,(R u57 Z3106 57),Z4072⟩⟩,⟨⟨(R u71 Z366 71),Z1222,Z2388,Z3501⟩,⟨Z581,(R u30 (R u26 Z1512 26) 30),Z2594,Z3776⟩,⟨Z797,Z1765,Z2824,Z3972⟩,⟨(R Z995 u28 28),Z2193,(R (R Z3179 u58 58) u64 64),Z4139⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1076,(R u124 Z2265 124),(R Z3260 u123 123)⟩,⟨(R u26 Z459 26),Z1341,Z2444,Z3577⟩,⟨Z679,Z1583,Z2651,Z3831⟩,⟨(R u65 Z856 65),(R u101 Z1936 101),(R u57 Z2923 57),(R (R Z4005 u36 36) u100 100)⟩⟩,⟨⟨Z179,Z1151,Z2332,Z3322⟩,⟨Z500,Z1425,Z2486,Z3641⟩,⟨(R u7 Z722 7),Z1606,(R u101 Z2736 101),Z3880⟩,⟨Z902,(R u57 Z2074 57),(R u57 Z3012 57),Z4048⟩⟩,⟨⟨(R u71 Z321 71),(R u56 Z1195 56),Z2368,Z3390⟩,⟨Z548,(R Z1495 u94 94),(R Z2562 u58 58),Z3718⟩,⟨Z776,Z1729,Z2797,Z3953⟩,⟨Z956,(R Z2142 u58 58),(R u57 Z3118 57),Z4078⟩⟩,⟨⟨(R u1 Z389 1),(R u57 (R u26 Z1239 26) 57),Z2409,Z3512⟩,⟨Z591,(R u30 (R u26 Z1519 26) 30),Z2618,Z3783⟩,⟨Z801,(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103),(R (R Z2855 u103 103) u120 120),Z3978⟩,⟨Z1003,(R Z2217 u123 123),(R (R Z3209 u94 94) u122 122),Z4146⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4157,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1019,Z2223,Z3230⟩,⟨(R u65 Z428 65),(R u57 Z1250 57),Z2420,Z3545⟩,⟨Z597,Z1562,Z2626,Z3791⟩,⟨Z806,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u56 Z2869 56),Z3984⟩⟩,⟨⟨(R u65 Z70 65),Z1121,(R u101 Z2304 101),(R u124 Z3296 124)⟩,⟨Z473,(R Z1365 u28 28),(R Z2458 u64 64),Z3613⟩,⟨Z693,Z1589,Z2677,Z3854⟩,⟨Z868,(R u101 Z1941 101),(R u57 Z2928 57),Z4012⟩⟩,⟨⟨(R (R Z191 u67 67) u100 100),(R u71 Z1169 71),Z2343,Z3333⟩,⟨Z522,(R u124 Z1430 124),(R u121 Z2516 121),Z3663⟩,⟨(R u71 Z740 71),Z1641,(R u56 Z2754 56),Z3885⟩,⟨Z919,(R u121 Z2102 121),(R u124 Z3096 124),Z4058⟩⟩,⟨⟨(R u7 Z341 7),(R u56 Z1202 56),Z2373,Z3433⟩,⟨(R Z571 u28 28),(R u30 (R u26 Z1501 26) 30),Z2579,Z3758⟩,⟨Z785,Z1756,(R u56 Z2807 56),Z3960⟩,⟨(R Z969 u67 67),(R Z2164 u122 122),(R u121 Z3142 121),(R (R Z4109 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨Z35,Z1023,Z2236,(R Z3234 u64 64)⟩,⟨Z444,(R u121 Z1277 121),(R Z2432 u103 103),Z3566⟩,⟨Z628,Z1571,(R Z2641 u123 123),Z3803⟩,⟨(R u1 Z814 1),(R u37 Z1910 37),(R (R u56 Z2883 56) u64 64),Z3993⟩⟩,⟨⟨Z152,(R Z1128 u94 94),(R u101 Z2313 101),Z3306⟩,⟨Z484,Z1384,Z2465,Z3617⟩,⟨(R Z701 u94 94),Z1594,Z2700,Z3873⟩,⟨(R u26 Z878 26),Z2052,(R u121 Z2941 121),Z4035⟩⟩,⟨⟨Z290,(R u71 Z1175 71),Z2354,Z3351⟩,⟨Z529,(R u124 Z1440 124),(R u121 Z2529 121),Z3707⟩,⟨(R u71 Z748 71),(R Z1653 u94 94),(R u56 Z2766 56),Z3941⟩,⟨Z935,Z2117,(R u124 (R (R Z3101 u122 122) u123 123) 124),(R (R Z4067 u36 36) u100 100)⟩⟩,⟨⟨(R u71 Z362 71),Z1213,Z2377,Z3439⟩,⟨Z576,(R u30 Z1508 30),(R Z2591 u122 122),Z3763⟩,⟨Z794,(R (R Z1760 u97 97) u100 100),(R u56 Z2813 56),Z3965⟩,⟨Z986,(R Z2169 u122 122),(R u121 Z3150 121),Z4134⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1058,Z2256,Z3247⟩,⟨(R u26 Z454 26),(R u26 Z1296 26),Z2437,Z3572⟩,⟨(R Z647 u69 69),Z1580,(R Z2646 u123 123),Z3828⟩,⟨(R u65 Z849 65),(R u101 Z1933 101),(R u57 Z2920 57),Z4000⟩⟩,⟨⟨(R (R Z163 u3 3) u36 36),(R u7 Z1146 7),Z2325,Z3318⟩,⟨Z496,(R Z1391 u123 123),Z2483,Z3632⟩,⟨(R u7 Z710 7),Z1603,Z2722,Z3877⟩,⟨(R u26 Z884 26),Z2064,(R (R (R u121 Z2945 121) u122 122) u123 123),Z4043⟩⟩,⟨⟨(R u7 Z314 7),(R u56 Z1189 56),Z2362,Z3384⟩,⟨(R Z541 u67 67),Z1487,Z2551,Z3713⟩,⟨Z768,Z1657,Z2786,(R (R Z3948 u36 36) u100 100)⟩,⟨Z947,(R Z2138 u58 58),(R u57 Z3111 57),Z4073⟩⟩,⟨⟨(R u71 Z368 71),Z1225,Z2389,Z3508⟩,⟨Z583,(R u30 (R u26 Z1513 26) 30),Z2606,Z3778⟩,⟨Z798,(R (R (R (R Z1787 u3 3) u33 33) u36 36) u39 39),Z2843,Z3973⟩,⟨(R Z996 u28 28),Z2195,(R Z3205 u122 122),Z4141⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1103,(R u124 Z2268 124),(R Z3262 u123 123)⟩,⟨(R u26 Z460 26),Z1358,Z2446,Z3578⟩,⟨Z680,Z1584,(R u56 Z2654 56),Z3832⟩,⟨Z859,(R u101 Z1937 101),(R u57 Z2924 57),Z4008⟩⟩,⟨⟨Z181,(R u71 Z1161 71),Z2333,Z3324⟩,⟨Z503,Z1426,Z2487,Z3644⟩,⟨(R u7 Z723 7),(R u30 Z1608 30),(R u101 Z2740 101),Z3881⟩,⟨Z903,(R u57 Z2080 57),(R u57 Z3013 57),Z4049⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u56 Z1197 56),Z2369,Z3412⟩,⟨Z555,(R Z1496 u94 94),(R Z2563 u58 58),Z3719⟩,⟨Z777,Z1732,Z2798,Z3954⟩,⟨Z958,(R Z2143 u58 58),(R u121 Z3132 121),(R (R Z4105 u36 36) u100 100)⟩⟩,⟨⟨(R u65 Z415 65),(R u57 (R u26 Z1242 26) 57),Z2411,Z3514⟩,⟨Z593,Z1553,Z2619,Z3784⟩,⟨Z802,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R (R Z2856 u103 103) u120 120),Z3979⟩,⟨Z1006,(R Z2219 u123 123),(R (R Z3210 u94 94) u122 122),Z4148⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4160,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1020,Z2224,Z3231⟩,⟨Z436,(R u57 Z1251 57),Z2424,Z3546⟩,⟨Z598,Z1563,Z2627,Z3792⟩,⟨Z808,Z1905,(R u56 Z2875 56),(R (R Z3987 u36 36) u100 100)⟩⟩,⟨⟨(R u65 Z71 65),(R Z1123 u94 94),(R u101 Z2307 101),(R u124 Z3297 124)⟩,⟨Z477,Z1373,(R Z2460 u64 64),Z3614⟩,⟨Z696,Z1590,(R u124 Z2682 124),Z3861⟩,⟨(R u26 Z873 26),Z1957,(R (R u57 Z2929 57) u58 58),Z4015⟩⟩,⟨⟨Z284,(R u71 Z1171 71),Z2345,Z3335⟩,⟨Z523,Z1437,(R u121 Z2519 121),Z3665⟩,⟨(R u71 Z742 71),Z1642,(R u56 Z2755 56),Z3886⟩,⟨Z922,(R u121 Z2106 121),(R u124 Z3097 124),Z4059⟩⟩,⟨⟨(R u7 Z343 7),Z1203,Z2374,Z3434⟩,⟨(R Z572 u28 28),(R u30 (R u26 Z1505 26) 30),Z2580,Z3759⟩,⟨Z787,Z1757,(R u56 Z2808 56),Z3961⟩,⟨Z970,(R Z2166 u122 122),(R u121 Z3143 121),(R (R Z4112 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z1044 u5 5),Z2250,(R Z3235 u64 64)⟩,⟨(R u26 Z450 26),(R u121 Z1279 121),(R Z2434 u103 103),Z3568⟩,⟨Z631,Z1572,(R Z2642 u123 123),Z3823⟩,⟨(R u1 Z817 1),(R u37 Z1911 37),(R (R u56 Z2884 56) u64 64),Z3994⟩⟩,⟨⟨Z153,(R u7 Z1135 7),(R u101 Z2316 101),(R u124 Z3309 124)⟩,⟨(R Z490 u90 90),Z1388,Z2471,Z3618⟩,⟨(R Z702 u94 94),Z1595,(R u37 Z2703 37),Z3874⟩,⟨(R u26 Z879 26),(R (R (R Z2058 u100 100) u103 103) u120 120),(R u121 Z2942 121),(R (R Z4038 u36 36) u100 100)⟩⟩,⟨⟨Z293,Z1177,Z2358,Z3352⟩,⟨Z535,(R Z1441 u90 90),(R u121 Z2532 121),Z3708⟩,⟨(R u71 Z749 71),(R Z1654 u94 94),(R u56 Z2767 56),Z3943⟩,⟨(R Z943 u3 3),Z2124,(R u124 (R (R Z3102 u122 122) u123 123) 124),Z4070⟩⟩,⟨⟨(R u71 Z364 71),Z1219,Z2382,Z3469⟩,⟨Z577,(R u30 Z1509 30),(R Z2592 u122 122),Z3764⟩,⟨Z795,(R (R Z1761 u97 97) u100 100),(R u56 Z2815 56),(R (R Z3968 u36 36) u100 100)⟩,⟨(R Z992 u28 28),Z2170,Z3158,Z4135⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1060,(R u124 Z2259 124),(R Z3258 u123 123)⟩,⟨(R u26 Z456 26),(R u30 (R u26 Z1305 26) 30),Z2439,Z3574⟩,⟨(R Z651 u69 69),Z1581,Z2647,Z3829⟩,⟨(R u65 Z851 65),(R u101 Z1934 101),(R u57 Z2921 57),Z4001⟩⟩,⟨⟨(R (R Z164 u3 3) u36 36),(R u7 Z1148 7),Z2329,Z3319⟩,⟨Z497,(R Z1392 u123 123),Z2484,Z3633⟩,⟨(R u7 Z713 7),Z1604,(R u101 Z2729 101),Z3878⟩,⟨Z891,(R u57 Z2067 57),(R u57 Z3010 57),Z4044⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u56 Z1191 56),Z2365,Z3385⟩,⟨(R Z545 u67 67),Z1489,Z2557,Z3715⟩,⟨Z771,(R Z1658 u94 94),Z2788,Z3951⟩,⟨Z948,(R Z2140 u58 58),(R u57 Z3116 57),Z4074⟩⟩,⟨⟨(R u71 Z370 71),(R Z1232 u120 120),Z2392,Z3509⟩,⟨Z586,(R u30 (R u26 Z1517 26) 30),Z2615,Z3780⟩,⟨Z799,(R (R (R (R Z1788 u3 3) u33 33) u36 36) u39 39),Z2850,Z3974⟩,⟨Z999,Z2201,(R (R Z3206 u94 94) u122 122),Z4142⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1105,(R Z2271 u100 100),(R Z3263 u123 123)⟩,⟨Z462,Z1359,Z2450,Z3579⟩,⟨Z682,Z1585,(R u56 Z2660 56),Z3833⟩,⟨Z864,(R u101 Z1938 101),(R u57 Z2925 57),Z4009⟩⟩,⟨⟨Z184,(R u71 Z1163 71),Z2340,Z3327⟩,⟨Z509,(R u124 Z1427 124),(R u57 Z2490 57),Z3645⟩,⟨(R u7 Z725 7),(R (R Z1631 u28 28) u64 64),(R u101 Z2742 101),Z3882⟩,⟨Z906,(R u121 Z2093 121),(R u57 Z3014 57),Z4050⟩⟩,⟨⟨Z334,(R u56 Z1198 56),Z2370,Z3424⟩,⟨Z561,(R Z1497 u94 94),(R Z2565 u58 58),Z3722⟩,⟨Z778,(R (R Z1734 u33 33) u36 36),Z2799,Z3955⟩,⟨Z961,Z2145,(R u121 Z3136 121),(R (R Z4106 u36 36) u100 100)⟩⟩,⟨⟨(R u65 Z418 65),(R u57 (R u26 Z1244 26) 57),Z2414,Z3515⟩,⟨Z594,Z1557,Z2621,Z3786⟩,⟨Z803,(R u101 Z1891 101),(R (R Z2857 u103 103) u120 120),Z3980⟩,⟨Z1012,(R Z2220 u123 123),Z3211,Z4152⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478545 ok2478545)
