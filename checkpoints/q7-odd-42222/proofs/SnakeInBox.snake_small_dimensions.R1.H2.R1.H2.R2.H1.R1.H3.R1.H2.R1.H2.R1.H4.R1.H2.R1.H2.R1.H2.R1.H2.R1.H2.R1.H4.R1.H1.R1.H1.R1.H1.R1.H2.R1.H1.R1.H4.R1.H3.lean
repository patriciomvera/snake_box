import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s2374571 : Store4 := (node (node (node (node (node (lf 286725) (lf 846776247694688404) (lf 17114710206) (lf 2080992)) (node (lf 46730922074117) (lf 581699) (lf 3457353) (lf 46730922074117)) (node (lf 12819095707) (lf 999917878962077846) (lf 102264782405656) (lf 12819095707)) (node (lf 11342766245) (lf 131407277777095) (lf 125356405981236) (lf 11342766245))) (node (node (lf 319495) (lf 136351522816152) (lf 3211529) (lf 319495)) (node (lf 99516339626117) (lf 117661167575174) (lf 3391845) (lf 99516339626117)) (node (lf 123708011454621) (lf 136904298930377) (lf 105563585773596) (lf 123708011454621)) (node (lf 11068532859376786243596) (lf 7449960491) (lf 109964048269376) (lf 11068532859376786243596))) (node (node (lf 647199) (lf 106115557138605) (lf 3522845) (lf 647199)) (node (lf 10330573015638421454868) (lf 5167947789) (lf 3219847) (lf 10330573015638421454868)) (node (lf 24741763391493) (lf 16980386013) (lf 11274838056) (lf 24741763391493)) (node (lf 12819226795) (lf 15906668716) (lf 116561655005256) (lf 12819226795))) (node (node (lf 14027071633) (lf 140200686117051) (lf 3473717) (lf 14027071633)) (node (lf 10478164982626875818004) (lf 1744981) (lf 12483354682) (lf 10478164982626875818004)) (node (lf 125905424130181) (lf 1013431976714698912) (lf 11543371820) (lf 125905424130181)) (node (lf 106114751783085) (lf 15168323762) (lf 15034122324) (lf 106114751783085)))) (node (node (node (lf 1335429) (lf 12953493673) (lf 8658067521) (lf 17047519332)) (node (lf 86321931657363) (lf 46734143692805) (lf 3244363) (lf 86321931657363)) (node (lf 35736342749213) (lf 123709622509781) (lf 10201194520) (lf 35736342749213)) (node (lf 32438613270563) (lf 1044962122311188646) (lf 105565599039546) (lf 32438613270563))) (node (node (lf 1630343) (lf 172627486793754) (lf 3244303) (lf 1630343)) (node (lf 6641530511650192507012) (lf 12101460469257547055112) (lf 3539301) (lf 6641530511650192507012)) (node (lf 7084274890716363292816) (lf 1827037) (lf 116558702215196) (lf 7084274890716363292816)) (node (lf 8707709976289488486564) (lf 59930565189677) (lf 15033958464) (lf 8707709976289488486564))) (node (node (lf 1433745) (lf 139101174472877) (lf 3424553) (lf 1433745)) (node (lf 88520954929301) (lf 909391) (lf 3441021) (lf 88520954929301)) (node (lf 29140078338053) (lf 16980353181) (lf 14362673192) (lf 29140078338053)) (node (lf 16040583343) (lf 140203773452463) (lf 15436677192) (lf 16040583343))) (node (node (lf 10403094675) (lf 140200551866527) (lf 3359035) (lf 10403094675)) (node (lf 8117414157133615939732) (lf 1531272257522401300) (lf 1753095) (lf 8117414157133615939732)) (node (lf 1368103) (lf 15369789603) (lf 125355869110316) (lf 1368103)) (node (lf 12148170915) (lf 208915800236140) (lf 138552693194836) (lf 12148170915)))) (node (node (node (lf 89070240841860) (lf 16711590057) (lf 3252619) (lf 16913465468)) (node (lf 117108525670547) (lf 97926090784102505085681668) (lf 3178833) (lf 117108525670547)) (node (lf 35736342700049) (lf 123709622509721) (lf 125354526933016) (lf 35736342700049)) (node (lf 102816082665643) (lf 136904835915977) (lf 116560715481146) (lf 102816082665643))) (node (node (lf 79791760533807327459983364) (lf 855787295844155546) (lf 3277079) (lf 79791760533807327459983364)) (node (lf 10256524826167014998022) (lf 114912455598217) (lf 3408241) (lf 10256524826167014998022)) (node (lf 12013854883) (lf 1826971) (lf 15436316700) (lf 12013854883)) (node (lf 1433647) (lf 7315693613) (lf 17047224384) (lf 1433647))) (node (node (lf 2214731789) (lf 139100905971869) (lf 3309867) (lf 2214731789)) (node (lf 32437673631771) (lf 123709085524113) (lf 10200743943) (lf 32437673631771)) (node (lf 125905424130211) (lf 139103053717661) (lf 16644374568) (lf 125905424130211)) (node (lf 4362477615) (lf 1657395038999380016) (lf 14227767375) (lf 4362477615))) (node (node (lf 1220629) (lf 1441187619047604256) (lf 3408193) (lf 1220629)) (node (lf 2214846491) (lf 990910679573217428) (lf 2031623) (lf 2214846491)) (node (lf 127005338427555) (lf 195720318328868) (lf 17047060524) (lf 127005338427555)) (node (lf 1482805) (lf 139104127525053) (lf 1884374) (lf 1482805)))) (node (node (node (lf 13221666949) (lf 16711688345) (lf 3482023) (lf 13221666949)) (node (lf 117108525703317) (lf 125357748953220) (lf 3473749) (lf 117108525703317)) (node (lf 123708011454623) (lf 136904298930389) (lf 17046896664) (lf 123708011454623)) (node (lf 102266259726498) (lf 128108474212521) (lf 15436562490) (lf 102266259726498))) (node (node (lf 95118293049477) (lf 139100906021045) (lf 3490073) (lf 95118293049477)) (node (lf 963857191810515078) (lf 5436448837) (lf 3539313) (lf 963857191810515078)) (node (lf 55528088969251) (lf 68725718556749) (lf 94569274638376) (lf 55528088969251)) (node (lf 4228243495) (lf 59930162339885) (lf 15301640259) (lf 4228243495))) (node (node (lf 5436088337) (lf 35738356244511) (lf 3522861) (lf 5436088337)) (node (lf 102814874558611) (lf 14295916691) (lf 11275395112) (lf 102814874558611)) (node (lf 95119098552453) (lf 140202833862871) (lf 102266124582956) (lf 95119098552453)) (node (lf 35737416572945) (lf 1657395038864932912) (lf 2031695) (lf 35737416572945))) (node (node (lf 46732801122323) (lf 1441222253865205792) (lf 3547567) (lf 46732801122323)) (node (lf 10805829783) (lf 122610110881991) (lf 85772107743256) (lf 10805829783)) (node (lf 1333091880732508196) (lf 1062977070778040484) (lf 12080242740) (lf 1333091880732508196)) (node (lf 169328347742228) (lf 139104060407996) (lf 15302656100) (lf 169328347742228))))) (node (node (node (node (lf 9518817198302440767492) (lf 4228177943) (lf 17114579134) (lf 15436906596)) (node (lf 46732801155093) (lf 1613893) (lf 3490121) (lf 46732801155093)) (node (lf 12819095703) (lf 999917328870719638) (lf 105563317338136) (lf 12819095703)) (node (lf 15637815465) (lf 131407277777063) (lf 16644472884) (lf 15637815465))) (node (node (lf 581639) (lf 136352328122520) (lf 3178765) (lf 581639)) (node (lf 117108525670533) (lf 126457260597382) (lf 3424613) (lf 117108525670533)) (node (lf 123705863905425) (lf 123709622395033) (lf 10469531676) (lf 123705863905425)) (node (lf 97318390292621) (lf 1941613) (lf 12885549120) (lf 97318390292621))) (node (node (lf 647215) (lf 106115557138589) (lf 3178785) (lf 647215)) (node (lf 10330573011789929414664) (lf 7315628109) (lf 3375485) (lf 10330573011789929414664)) (node (lf 55528357437477) (lf 15101304989) (lf 109962437656616) (lf 55528357437477)) (node (lf 16040452267) (lf 16913375404) (lf 14362935368) (lf 16040452267))) (node (node (lf 1812127763) (lf 140200686117039) (lf 3506485) (lf 1812127763)) (node (lf 103914654638229) (lf 51133264076821) (lf 12886007872) (lf 103914654638229)) (node (lf 99517413499013) (lf 1013431976446263456) (lf 116559775957036) (lf 99517413499013)) (node (lf 106114751766673) (lf 16712016089) (lf 125358553464916) (lf 106114751766673)))) (node (node (node (lf 1204359) (lf 12953493657) (lf 3187075) (lf 2031846)) (node (lf 99516071190675) (lf 55530236715013) (lf 3260747) (lf 99516071190675)) (node (lf 35736342749209) (lf 136903762043093) (lf 116558433779736) (lf 35736342749209)) (node (lf 58827831877675) (lf 136904835916005) (lf 12482797626) (lf 58827831877675))) (node (node (lf 22541666164741) (lf 105016045559963) (lf 3260687) (lf 22541666164741)) (node (lf 1237015) (lf 12101460473106039095304) (lf 3211631) (lf 1237015)) (node (lf 8265006124671624741008) (lf 1810643) (lf 14362574876) (lf 8265006124671624741008)) (node (lf 8707709976289488486540) (lf 68726792478765) (lf 125357211287616) (lf 8707709976289488486540))) (node (node (lf 95668115996806) (lf 139101174472861) (lf 3457321) (lf 95668115996806)) (node (lf 10268893333) (lf 1712209) (lf 3473789) (lf 10268893333)) (node (lf 55528894341157) (lf 139103322218709) (lf 15033761832) (lf 55528894341157)) (node (lf 1450033) (lf 16040902830) (lf 16644636744) (lf 1450033))) (node (node (lf 10403111059) (lf 864796144299262110) (lf 3277119) (lf 10403111059)) (node (lf 8117414155484147122316) (lf 1531274456545656852) (lf 1753223) (lf 8117414155484147122316)) (node (lf 2751782947) (lf 15504007331) (lf 15436447788) (lf 2751782947)) (node (lf 12148170899) (lf 208915800236124) (lf 17047388244) (lf 12148170899)))) (node (node (node (lf 4630585349) (lf 16711590041) (lf 3285391) (lf 2081016)) (node (lf 117110136283283) (lf 125908377215173) (lf 3244369) (lf 117110136283283)) (node (lf 10625473221738958618640) (lf 136903762043081) (lf 15436283928) (lf 10625473221738958618640)) (node (lf 102815948431523) (lf 136904835915945) (lf 14362820666) (lf 102815948431523))) (node (node (lf 9887797112474236461060) (lf 846779546229620890) (lf 3408153) (lf 9887797112474236461060)) (node (lf 118208171548823) (lf 647245) (lf 3441009) (lf 118208171548823)) (node (lf 12013887651) (lf 1728667) (lf 16644276252) (lf 12013887651)) (node (lf 3288719403) (lf 8389501005) (lf 14227767363) (lf 3288719403))) (node (node (lf 2214731785) (lf 139100905906333) (lf 3391789) (lf 2214731785)) (node (lf 32437539397651) (lf 14027391120) (lf 10201653272) (lf 32437539397651)) (node (lf 99517413499043) (lf 15101321431) (lf 138549740404776) (lf 99517413499043)) (node (lf 35737416605737) (lf 1657385143260282928) (lf 1753167) (lf 35737416605737))) (node (node (lf 29138736029715) (lf 1441222253865320496) (lf 3440961) (lf 29138736029715)) (node (lf 4228128799) (lf 972894631594852500) (lf 2031751) (lf 4228128799)) (node (lf 783718705347707014) (lf 195719848296484) (lf 102266661453876) (lf 783718705347707014)) (node (lf 20669964324) (lf 16980476124) (lf 2031830) (lf 20669964324)))) (node (node (node (lf 13221798021) (lf 16711491737) (lf 3514795) (lf 13221798021)) (node (lf 99516071190661) (lf 1630279) (lf 3490133) (lf 99516071190661)) (node (lf 88521223381137) (lf 123709622493337) (lf 92369446043676) (lf 88521223381137)) (node (lf 1417261) (lf 136904835670185) (lf 16644522042) (lf 1417261))) (node (node (lf 94567664820356) (lf 103916399599773) (lf 3522841) (lf 94567664820356)) (node (lf 1253401) (lf 6241787981) (lf 3252619) (lf 1253401)) (node (lf 29140078338083) (lf 68725718556701) (lf 98967321215016) (lf 29140078338083)) (node (lf 7449468967) (lf 68726792233005) (lf 2031683) (lf 7449468967))) (node (node (lf 10805715085) (lf 4362592303) (lf 3375413) (lf 10805715085)) (node (lf 12550643867) (lf 1761491) (lf 11543085063) (lf 12550643867)) (node (lf 125905692598437) (lf 17114587351) (lf 105564659515436) (lf 125905692598437)) (node (lf 4362477609) (lf 1859795) (lf 16912449615) (lf 4362477609))) (node (node (lf 29139004497941) (lf 12953575613) (lf 3227973) (lf 29139004497941)) (node (lf 12819112095) (lf 999917878962176198) (lf 92369177608216) (lf 12819112095)) (node (lf 1333088032240467976) (lf 1044961022799544484) (lf 116560312827956) (lf 1333088032240467976)) (node (lf 169328347742228) (lf 139104060407996) (lf 1884384) (lf 169328347742228))))) (node (node (node (node (lf 1106053) (lf 319511) (lf 140203706269886) (lf 16644866148)) (node (lf 46732801187861) (lf 46734412161093) (lf 3162443) (lf 46732801187861)) (node (lf 14966579351) (lf 1777753) (lf 10201096216) (lf 14966579351)) (node (lf 1400875) (lf 1071984270166999238) (lf 138550545711156) (lf 1400875))) (node (node (lf 1237127) (lf 1531963) (lf 3162383) (lf 1237127)) (node (lf 117110136348821) (lf 1646665) (lf 3457381) (lf 117110136348821)) (node (lf 123708011454617) (lf 136904298930329) (lf 109961632350236) (lf 123708011454617)) (node (lf 130303739125925) (lf 7315742821) (lf 116561118134336) (lf 130303739125925))) (node (node (lf 9961593105864873607174) (lf 139101174472885) (lf 3277089) (lf 9961593105864873607174)) (node (lf 10330573015638421454856) (lf 663631) (lf 3391869) (lf 10330573015638421454856)) (node (lf 55528894308389) (lf 16980353237) (lf 11274936360) (lf 55528894308389)) (node (lf 12819226791) (lf 1957999) (lf 15034024008) (lf 12819226791))) (node (node (lf 1234000593027235859) (lf 140200686117023) (lf 3522869) (lf 1234000593027235859)) (node (lf 121506572181645) (lf 1531274456747122756) (lf 1105987) (lf 121506572181645)) (node (lf 125906229502117) (lf 1013430876934635680) (lf 14362705964) (lf 125906229502117)) (node (lf 864788446912512144) (lf 16712007896) (lf 15436775508) (lf 864788446912512144)))) (node (node (node (lf 1335431) (lf 16711688373) (lf 3195139) (lf 16913318012)) (node (lf 117108257235091) (lf 55531042086981) (lf 3293515) (lf 117108257235091)) (node (lf 35736342732825) (lf 123709622509769) (lf 14362542104) (lf 35736342732825)) (node (lf 58827831894059) (lf 128108608659657) (lf 109963645616186) (lf 58827831894059))) (node (node (lf 22541666230281) (lf 855787295844221098) (lf 3293455) (lf 22541666230281)) (node (lf 1677910035) (lf 12101460473106039078920) (lf 3285391) (lf 1677910035)) (node (lf 2617548835) (lf 1810587) (lf 15033663516) (lf 2617548835)) (node (lf 8707709974640019669132) (lf 8389501029) (lf 16644571200) (lf 8707709974640019669132))) (node (node (lf 1187857) (lf 103915996946589) (lf 3522857) (lf 1187857)) (node (lf 7969714099905612644488) (lf 5436416017) (lf 3539325) (lf 7969714099905612644488)) (node (lf 55528894275589) (lf 123709890928797) (lf 125355600674856) (lf 55528894275589)) (node (lf 35737416622121) (lf 8657936433) (lf 138551887888456) (lf 35737416622121))) (node (node (lf 12013756563) (lf 1581121) (lf 3350935) (lf 12013756563)) (node (lf 8117414157133615890572) (lf 119311307530437) (lf 1835015) (lf 8117414157133615890572)) (node (lf 3154452519) (lf 1876069) (lf 16644407340) (lf 3154452519)) (node (lf 12550824099) (lf 208915598770268) (lf 1835222) (lf 12550824099)))) (node (node (node (lf 2483134469) (lf 12953395353) (lf 3326211) (lf 17047715964)) (node (lf 86321931657349) (lf 125908377182341) (lf 3391829) (lf 86321931657349)) (node (lf 123705863954589) (lf 136903762043033) (lf 16644243480) (lf 123705863954589)) (node (lf 102816082649251) (lf 136904835899593) (lf 15033909306) (lf 102816082649251))) (node (node (lf 95117487743109) (lf 103916399665325) (lf 3424537) (lf 95117487743109)) (node (lf 711652314142883974) (lf 876623) (lf 3457393) (lf 711652314142883974)) (node (lf 8338730055520019054755) (lf 122060556353690) (lf 138548935098396) (lf 8338730055520019054755)) (node (lf 4228259887) (lf 8389500973) (lf 1753155) (lf 4228259887))) (node (node (lf 5435957257) (lf 1564735) (lf 3440941) (lf 5435957257)) (node (lf 1270031589472165906) (lf 14430150867) (lf 10469212167) (lf 1270031589472165906)) (node (lf 125906229436579) (lf 17114603743) (lf 17047027752) (lf 125906229436579)) (node (lf 3288703017) (lf 13577380159482921353264) (lf 1835087) (lf 3288703017))) (node (node (lf 46730922074131) (lf 1441222253865320480) (lf 3473729) (lf 46730922074131)) (node (lf 2080595991) (lf 990909030104334484) (lf 2080775) (lf 2080595991)) (node (lf 1384489) (lf 1603340847750348836) (lf 105565196386356) (lf 1384489)) (node (lf 20669964308) (lf 16980476092) (lf 16913186940) (lf 20669964308)))) (node (node (node (lf 73735) (lf 105565197238424) (lf 3547567) (lf 73735)) (node (lf 117108257235077) (lf 1468216364241534982) (lf 3318163) (lf 117108257235077)) (node (lf 123705863938201) (lf 136903762026697) (lf 94568469331996) (lf 123705863938201)) (node (lf 11068532859376786292772) (lf 1117020815994978472) (lf 138550948364346) (lf 11068532859376786292772))) (node (node (lf 385041) (lf 139100906021037) (lf 3326235) (lf 385041)) (node (lf 18143619751945) (lf 5436448781) (lf 3449251) (lf 18143619751945)) (node (lf 55528894275619) (lf 68725718491165) (lf 102265856147496) (lf 55528894275619)) (node (lf 7449600047) (lf 139104127590573) (lf 2080835) (lf 7449600047))) (node (node (lf 11879456909) (lf 4362592287) (lf 3391797) (lf 11879456909)) (node (lf 837756402579759250) (lf 14430134419) (lf 12080701492) (lf 837756402579759250)) (node (lf 99517145063557) (lf 1013431976714764496) (lf 11543273516) (lf 99517145063557)) (node (lf 3288670225) (lf 1859763) (lf 2080847) (lf 3288670225))) (node (node (lf 46731190542357) (lf 869299194305052832) (lf 3227975) (lf 46731190542357)) (node (lf 14966595743) (lf 999917878962176150) (lf 94568200896536) (lf 14966595743)) (node (lf 1333091880732508168) (lf 1062975421309026468) (lf 14362771508) (lf 1333091880732508168)) (node (lf 12685058197) (lf 140203773386943) (lf 2031840) (lf 12685058197))))) (node (node (node (node (lf 1204357) (lf 170428463366166) (lf 140203706269886) (lf 138553766936676)) (node (lf 46732801122309) (lf 55531042054213) (lf 3195211) (lf 46732801122309)) (node (lf 1318945) (lf 48933972287513) (lf 109961363914776) (lf 1318945)) (node (lf 32438747504683) (lf 1071984270166999206) (lf 17047126068) (lf 32438747504683))) (node (node (lf 1368199) (lf 172627486793770) (lf 3211535) (lf 1368199)) (node (lf 117110136283269) (lf 12101424440460528091144) (lf 3506533) (lf 117110136283269)) (node (lf 123708011454609) (lf 136903761928345) (lf 10469629980) (lf 123708011454609)) (node (lf 6936768500368374268044) (lf 8389501035) (lf 14362869824) (lf 6936768500368374268044))) (node (node (lf 1302673) (lf 106115557073053) (lf 3408169) (lf 1302673)) (node (lf 10330573015638421438472) (lf 647239) (lf 3416479) (lf 10330573015638421438472)) (node (lf 55528088969221) (lf 14832803997) (lf 116559507521576) (lf 55528088969221)) (node (lf 16040452263) (lf 1648378493627121710) (lf 125357748158536) (lf 16040452263))) (node (node (lf 10134659219) (lf 140200551866543) (lf 3359031) (lf 10134659219)) (node (lf 6936696433977169445004) (lf 1531274456747122708) (lf 14227767303) (lf 6936696433977169445004)) (node (lf 125906229436549) (lf 15504023779) (lf 15033794604) (lf 125906229436549)) (node (lf 12550840499) (lf 2072701) (lf 16644735060) (lf 12550840499)))) (node (node (node (lf 1335443) (lf 12148088985) (lf 3227907) (lf 2080998)) (node (lf 99516339626131) (lf 55531042021381) (lf 3342667) (lf 99516339626131)) (node (lf 35736342732817) (lf 136904298930391) (lf 15033630744) (lf 35736342732817)) (node (lf 10994736881380318601250) (lf 128108608659625) (lf 12482895930) (lf 10994736881380318601250))) (node (node (lf 40134926082057) (lf 855787295844221082) (lf 3358995) (lf 40134926082057)) (node (lf 2080579607) (lf 128107132035271) (lf 3309935) (lf 2080579607)) (node (lf 11208532131) (lf 1827027) (lf 125354795368476) (lf 11208532131)) (node (lf 8707709976289488437388) (lf 7315693645) (lf 138551351017536) (lf 8707709976289488437388))) (node (node (lf 1140957193) (lf 139100905971885) (lf 3244331) (lf 1140957193)) (node (lf 1269787) (lf 12396576851988690042896) (lf 3383707) (lf 1269787)) (node (lf 99517145063587) (lf 139103322218653) (lf 15436415016) (lf 99517145063587)) (node (lf 3288719401) (lf 1657395038999380048) (lf 17047289928) (lf 3288719401))) (node (node (lf 7748434236364146507923) (lf 35738356162593) (lf 3375425) (lf 7748434236364146507923)) (node (lf 1302559) (lf 990910679573217476) (lf 1835143) (lf 1302559)) (node (lf 127004935774371) (lf 195720318328900) (lf 138550008840236) (lf 127004935774371)) (node (lf 12550824083) (lf 1711438235534458972) (lf 15302574180) (lf 12550824083)))) (node (node (node (lf 13221601413) (lf 16711688361) (lf 3449251) (lf 13221601413)) (node (lf 99516339658901) (lf 116561655931012) (lf 3424597) (lf 99516339658901)) (node (lf 123705863954585) (lf 123709622493385) (lf 138548666662936) (lf 123705863954585)) (node (lf 95669055742114) (lf 136904835899561) (lf 125356808634426) (lf 95669055742114))) (node (node (lf 95118293082253) (lf 103916399665309) (lf 3473689) (lf 95118293082253)) (node (lf 963857191877664902) (lf 1486246156383649858) (lf 3482023) (lf 963857191877664902)) (node (lf 1351717) (lf 1810525) (lf 17046929436) (lf 1351717)) (node (lf 3154468903) (lf 68726792429613) (lf 1835075) (lf 3154468903))) (node (node (lf 3288604689) (lf 4362592315) (lf 3457325) (lf 3288604689)) (node (lf 102815008792731) (lf 1745107) (lf 11274616839) (lf 102815008792731)) (node (lf 99517413531813) (lf 15101321375) (lf 98967589650476) (lf 99517413531813)) (node (lf 4362477613) (lf 1657395038999150640) (lf 15301640271) (lf 4362477613))) (node (node (lf 29139004465171) (lf 11806492703664705503264) (lf 3522881) (lf 29139004465171)) (node (lf 10805829787) (lf 990910679573102740) (lf 2080903) (lf 10805829787)) (node (lf 10920688686960707141640) (lf 130307766132933) (lf 109963242962996) (lf 10920688686960707141640)) (node (lf 169328347742228) (lf 16980345020) (lf 2080982) (lf 169328347742228)))) (node (node (node (lf 188423) (lf 136352328220824) (lf 3178761) (lf 188423)) (node (lf 117110136316053) (lf 127008023060679) (lf 3514795) (lf 117110136316053)) (node (lf 123705863938193) (lf 136903762026649) (lf 102265050841116) (lf 123705863938193)) (node (lf 11068532859376786292748) (lf 7315742763) (lf 17047175226) (lf 11068532859376786292748))) (node (node (lf 647185) (lf 139100906021021) (lf 3391773) (lf 647185)) (node (lf 10330320810210796666888) (lf 6241755205) (lf 3187075) (lf 10330320810210796666888)) (node (lf 29140078370853) (lf 15101305045) (lf 105564391079976) (lf 29140078370853)) (node (lf 11879702699) (lf 16913375460) (lf 13422420040) (lf 11879702699))) (node (node (lf 14026940557) (lf 11732417495893935505438) (lf 3424565) (lf 14026940557)) (node (lf 1286173) (lf 1728659) (lf 12482723847) (lf 1286173)) (node (lf 125906229469349) (lf 1013431976714764448) (lf 109962706092076) (lf 125906229469349)) (node (lf 4362477585) (lf 1728691) (lf 14363033684) (lf 4362477585))) (node (node (lf 29138736029701) (lf 565315) (lf 3424585) (lf 29138736029701)) (node (lf 10671579287) (lf 972895731106496662) (lf 98966247473176) (lf 10671579287)) (node (lf 1333091880732491784) (lf 131407277777123) (lf 15033860148) (lf 1333091880732491784)) (node (lf 12148056213) (lf 17114710238) (lf 16913268860) (lf 12148056213))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbba30bc1d704e5 0x45402546198526 0x131c22e4115823e 0x117620b845e823f) (w 0x122230dc34b07e5 0xc15b840f0976 0x11c024826a8c3b 0x12562638494808f)) (q (w 0x129223bc41d08ed 0x1886230861f896e 0x1044207462386e2 0x1304213440f8006) (w 0x10460018045081a 0x119a312c4bd08e5 0xb7c1f04467899e 0x131626384c48c4f))) (q (q (w 0x18ae13a862988e2 0x1322316c41b0935 0x5140f9462f88ba 0x464093804a8c63) (w 0x18ce0a581f28233 0x80231ac13f03e5 0x48c0254637814a 0x18ee19d83ea8c73)) (q (w 0xbc231ec29706f5 0x118a046c08d05b2 0x133c261463f8c5a 0x190e16a82fa8c83) (w 0x7d4232c41d08c9 0x191e1d183f48c8b 0x42324c2d707c1 0x42325c093014e)))) (q (q (q (w 0x9e2326c15502ce 0x1ac05a464f821a 0x24c008465181fe 0x195626284b08ca7) (w 0xbc232bc62904f1 0xd441fb46598696 0x197618c86588cb7 0xbc232fc34507ed)) (q (w 0xbb41bd4661869a 0x1304243466387b6 0x199602282b7084e 0xf92333c36907c1) (w 0xd641ff46698716 0x49609285fc8cd7 0x19b6109820f0aa1 0x128a337c24507ed))) (q (q (w 0x115622a84a3897a 0x85610d82150b59 0x19c610d820f0b05 0xfd2339c11f08e1) (w 0x131c2294675877a 0x19de19d83ee88a7 0xbc233cc24907e9 0x11541ba467b85ae)) (q (w 0x8ca22ac3b70342 0x131c250467d830a 0x115e25b84568943 0x1262220c41d0881) (w 0xdca33fc4a5096e 0xdea340c1f70c42 0x12dc26542938526 0x1a1612b85948d07))))) (q (q (q (q (w 0x1842343c23d0cbd 0x131c21f46898812 0x131e0a98200887f 0x9e2345c24907ed) (w 0x7b4008468d8ce6 0xd541af468f83de 0x1a4e0c981a88d23 0x1a5613182650095)) (q (w 0xd3c34bc25107ed 0x1a6e28785170d33 0x154a34ec34f07ed 0x8fc1fb469f8812) (w 0x1a8e0c982328d43 0x12a352c35906bd 0xd6420140d781ae 0x99c134804a8d4f))) (q (q (w 0x3ec20186008d53 0x8ba07ec11701fa 0x121c15b46ab846a 0x1ab61b48378890f) (w 0x8b4117819101ad 0x6460c9822c81af 0x118c20d849b05d5 0x125e25e84968837)) (q (w 0x18840f9449b8992 0x7d2358c3730d5f 0x12f426446b38106 0x102c24282b68d6b) (w 0x27604e82f2890b 0x11a235bc2d705dd 0xb6c17d46418c82 0x58414a837a8d73)))) (q (q (q (w 0x10ac256846a8d77 0x44c01782ce88d7 0x109420584430922 0x5e40bf81b9008a) (w 0x20c0fd440b80b2 0xfa431482728d7b 0x1024360c2570d7f 0x1b160eb83b50d87)) (q (w 0xfb208bc1170c71 0x105e22f84170992 0xfca31cc6250869 0x127c21c46c78682) (w 0xadc209848a8873 0x5060a0817e8827 0xde2245c08305d1 0xbc06346c9871e))) (q (q (w 0xe541f246cb860e 0x1b361438374872b 0x10da367c4a1088d 0x5fc063844b096e) (w 0x9d221bc1db005e 0x122415b46d1821a 0x189631284488913 0x1122369c1650401)) (q (w 0x18940bf4449897a 0x124425f84248c4b 0x10642254491808a 0x112e1c883e48833) (w 0x10ea213c4270089 0x12f421a441d883a 0x10ee1d683e8886b 0x12a252c6830949)))))) (q (q (q (q (q (w 0xf620f0c1e303c2 0x126c17341e38caa 0x7de0a281f68937 0x2be05780ad0821) (w 0xcd2208c2dd00dd 0x18e413c4655868a 0x5140bf4683818a 0x79c11a82008dab)) (q (w 0x1b6616a82f28daf 0xb9a247c48f056d 0xbfa31fc1f50c7e 0xdac1f046db85b6) (w 0x11ee25d847a8dbb 0xfaa36fc0d901d1 0x117e0fa845f0d6a 0x1ad60a5813f0a99))) (q (q (w 0xca6195832905f5 0x8ba195c03701cd 0x5142b446e1865a 0x10ae256842a8dc7) (w 0x77412f846b0089 0xa7c18041cf839e 0x97e04281f483bb 0x110a22fc08508bd)) (q (w 0x110e0228425097e 0x11ae27d81450a21 0x8ca24dc49b07d5 0xb7c03744ad8d1e) (w 0x1b9606c822e80df 0x11a2373c0db045d 0x187c1ba4469899e 0x1bae14382a88dd3)))) (q (q (q (w 0xa376c199034d 0xcec22f440d881a 0x10c4215804488bf 0x10c614f83848857) (w 0x65a328c0250ca1 0x9c0b946ef8386 0x2de01280b6804f 0x2e205ac0250169)) (q (w 0x7c05840b9804a 0x5ce16282ce8163 0xc2011c0230539 0x9fc1484031803a) (w 0xa7616483c68523 0x2ba167c2d70ca9 0x76c0e740af803e 0xf1e162840a839f))) (q (q (w 0x112001c4150005 0x1094022440b8852 0x1162168044882b 0xada032c42f00c9) (w 0x133c03242b7891a 0x109625b848080cb 0x120a214c4b70969 0x12f423f442d893e)) (q (w 0x116623c8458885f 0x1052226c4790899 0x13042064415897e 0x11e62608486881b) (w 0x11223ec4bb08f9 0x127415b4045893a 0x10f6236843c856f 0x8a001c46d0005))))) (q (q (q (q (w 0x42011c2c70502 0xa4008428189ca 0x11fe26c801088db 0x42240c4f70021) (w 0x138c008448389d6 0x12362798010890f 0x4224ec4d30021 0x3cc1e3449f89de)) (q (w 0x12d61ef82f4878f 0x1532256c32d0959 0xd5419a44b7875a 0xe9c33244bb85ae) (w 0x1ac05c44bd83a2 0x50c0bf406b81fe 0xe2c1b3863c8173 0x12fe10685a881ff))) (q (q (w 0x16c2260c1d507b1 0x19bc2b944cf841a 0x2ba269c5890b3a 0x1732057c16d02d6) (w 0x9ca271c60d0722 0xec436644eb83a6 0xc4c1f244f78286 0x76c13946558722)) (q (w 0x284047848c8de3 0x1bd60f8821c8de7 0x159a37bc30f0d49 0x19237cc5650d4e) (w 0xbc0bf4065815a 0x1bee1d183f2815b 0xc1c1f283910b19 0xa1c1b946fd860a)))) (q (q (q (w 0x1bfe21784b286e7 0xf42380c2cb06c1 0x1c161d18703878a 0x1c0e20084290e05) (w 0x1c1e1b3838b06f1 0xdc2384c10d0a59 0xd54201470b8286 0x1c3e2c3857f0e1b)) (q (w 0x1b8a388c61f06e1 0x121421146e3827e 0x6840ce80330316 0x19ce33981f2890b) (w 0xe521d2c3a506e1 0x5141b947138642 0x1c5e136821c8e2b 0xe941ba828d08f1))) (q (q (w 0x42c12c8274851b 0xb9c15f82e884b3 0x93c128851c857f 0xb1416483d68e33) (w 0x7c00e80c48e37 0x31609c8370803f 0x92435e813f0ab1 0x7540ed855a8273)) (q (w 0x1c7618686a48d7b 0xf640dd849102e5 0xebc23c449187a2 0x5f2146c3a5051a) (w 0x5fa096c17f025a 0x102a1d2c02b028e 0xac0a043af8222 0x1c7e16d83e08283))))))) (q (q (q (q (q (q (w 0x158426d855d0cc9 0xd9c1c6837889b7 0x23c050849e8abb 0x3d411447218a5a) (w 0x1c9608882788e47 0x16dc332472783b2 0x16f4332472989da 0x80c0be472b89ea)) (q (w 0x135429186648e5b 0x1ca62ea872889ab 0x1cbe16f81eb07c1 0x1cc626484a306dd) (w 0x1cce0f581e90919 0x1262327c1db0c9d 0x23c1004425884a 0x4bc31e4499849a))) (q (q (w 0xe141e480270012 0x1cd61c583670712 0x1cde03e810d0d95 0xe7c06a843d091d) (w 0x18c06ac2270452 0xc3c1f2443d8452 0x1cee0e380268e73 0x1c2a39ec389070a)) (q (w 0x18bc0f9473f876e 0xeb40a2862f87d2 0x1d0e1c885988e83 0xfba3a2c38b0b31) (w 0xea438546578cae 0x1a4619f86908753 0x1d1e17880190531 0x3e405a474985de)))) (q (q (q (w 0x1d360a286808e97 0xb7435381030169 0x1d3e1ac82fb0602 0x7bc3724751861e) (w 0x6460f681908dcb 0x7160e281c70801 0xbc20e3c42908e9 0x189413c475387be)) (q (w 0x1d561b383888c4b 0xfda3abc1db0159 0x11cc13847598682 0x1d7639c85928eb7) (w 0x71c1e8475f8b2a 0x1d8e1a283f28ec3 0x1d323b2c32107c9 0x10dc2c6474d8106))) (q (q (w 0x197221bc3910dfa 0x1134056465d85ae 0xf0436346fd8952 0xa0c37484608ecf) (w 0xb5c03d82ef03f6 0xe8c3b382530a3e 0x5141a583e30d8e 0x1ba629e85970ae6)) (q (w 0xfdc37481fd0cb9 0xa0c35b465d8696 0x7cc230861f06ea 0x14041098573028a) (w 0x165c1d1853d0cba 0x19761a586c707c6 0x1974374c3930b31 0x1d0e3a1858c8cbb))))) (q (q (q (q (w 0x16623b3c36f050e 0x50c03e810d086e 0x84c29e851f0a02 0x18cc2b9821104a2) (w 0x15643b384a908ca 0x165c36383a30b12 0x10de3ac865d0b22 0x5143b4c62303f5)) (q (w 0x147c04286e90a7a 0x10dc12782530ae6 0x165c32e85910eb2 0x10de3a286c70746) (w 0x19761b7867f05c9 0x19fe1ff81c90795 0x1ba61aa86c78806 0x1d3221bc4370eb9))) (q (q (w 0xc641f24745850e 0x75405687428e9b 0x140431a84610832 0x85c29e813f0432) (w 0x15641f3826d09a6 0xf9421b834b0d16 0x75405644d38632 0x4e609c87588d17)) (q (w 0x1d742ac83b10ecd 0x140409c84610c3e 0x92426985910432 0x15cc10b853d0eb2) (w 0x165a2acc437041a 0x1ce22acc5590e26 0x16642c987438716 0x15642c687150b2e)))) (q (q (q (w 0x15cc09c84610c3e 0x85c10685010a7a 0x134c2c884370432 0x10de1a483f68273) (w 0xf42269c31d0895 0xc9c1ca45598762 0x1d9e16a82ee8ebb 0xce20a84230065)) (q (w 0xbec08280670169 0x4e42ca442385fe 0x1dae09b82008273 0x1bb2212c4250559) (w 0xfa20acc1590072 0xe9c1f446ed897a 0x1db60a28178874f 0x187c3b7c3ad06e1))) (q (q (w 0x78c1f7477188c2 0x111c08f81f283c7 0x1dd60a286d50ee7 0x18c23bbc3250b29) (w 0xdd23bcc4a908ca 0x1644143877b875a 0x16723bec1390b3a 0x164a3bfc1390ef6)) (q (w 0xa0c19b82ef05aa 0xeb420b47818efe 0x187c3be831f0f02 0x16740a2863108c2) (w 0x1ddc334477d8272 0x15cc3be85970b32 0x14f23bbc5010426 0x1dde28087770436)))))) (q (q (q (q (q (w 0x14023bec21b0a01 0x1d742c647818432 0x165a3aec5010eee 0x84c2b9875d0e82) (w 0x140409c859d0812 0x1df429e87810b12 0xd6418783008ebb 0x11c426283e88603)) (q (w 0x165c1d686f10eef 0x166409c859d0716 0xf6416686648efb 0x11d42628429074e) (w 0x195c327833d08e2 0x19823c0c1db021a 0xc6410e80a505ae 0xab23c1c75d0176))) (q (q (w 0xdba156c3d90dfe 0x30a37fc2870952 0xe94101840d00ea 0x1074226817d025a) (w 0xab416684270dfe 0x1e0c2c88307050e 0x9743c0851f0b2a 0xeb40ed877d04b6)) (q (w 0xe2c2c68597005e 0x162c2c785990722 0x5d409c859d09be 0x1032156c26d0eba) (w 0x1d7a26fc0750102 0x29433042ad855a 0x167420482ac8a3f 0xa0c17742ad8272)))) (q (q (q (w 0xbbc05182988b17 0x1dfa330c34d0cc2 0x105c30f83370b16 0x4e42ce863108c2) (w 0xeb42c882d5028a 0xf8c1c585970e8a 0x1d7409c859d0ebe 0x8342b985930b32)) (q (w 0x163209cc2ad0b12 0x164c2cc81390caa 0xab608280b48273 0x12f60ef83b30979) (w 0xf941c9839b0545 0x167c2b9c30f0ea2 0x2ec27085950b26 0x4e609c853d0eba))) (q (q (w 0xbc21d5c3ab07d1 0x166a270c2d50616 0x5141ba41398272 0x103403b81f48a7b) (w 0x9e203bc13d029a 0x18da09ec10f03be 0x1a419a414d849a 0xd2c3a4406985be)) (q (w 0x10360f386aa85bf 0x5840a8846d0711 0x1ec285415186ce 0xc2432c4161810a) (w 0x12240c6840a8b13 0x162e1d68510831b 0x158a2c6c65305e1 0xbd22cac5a503ae))))) (q (q (q (q (w 0x165e35d80a307b6 0xfba2ccc29905e5 0xa0c19b836f094a 0x165a179c2f305e2) (w 0xffa252c295068e 0x1cc41f645978702 0x167612a84028b37 0xb92329c35b0d8d)) (q (w 0xa41504425884a 0x19661c787548543 0x1aae02c805707a9 0x1aee2f382d50be5) (w 0x12ea151c0290545 0x7ac24c44bb867e 0x5461c781508933 0x1caa26ac52709a9))) (q (q (w 0x240ac46c78bba 0x124638d849082b3 0x1622376c1df0dd9 0x1d4032458985aa) (w 0x12602483ca80cb 0x1bb2010c0210921 0x1c05a44918812 0x190c21181050b32)) (q (w 0xe0417d400785aa 0x1b32082c3df07fe 0x11243ad44238d9e 0x11243ab85cc8b33) (w 0x110e22181128c87 0x1bb61ac831106bd 0x69a37fc1550401 0x98411641c18382)))) (q (q (q (w 0xb9e04182e68e57 0x8ec06d868f0d45 0xc5419382a081b7 0x1a8e0a9814c8d1f) (w 0x36e006800901b5 0x14ea398c1db0a95 0xeb4308475b83b6 0xdac09a475d8c0a)) (q (w 0x1df620485b08ebf 0x1dee0a3828f0ef5 0x1dfe190830f0541 0xfba0e3c1c707ad) (w 0xfba19ec3b3067a 0x71c13b43b38766 0x9de143848a838f 0x179c29983510c21))) (q (q (w 0x1dce3b9817e87af 0x1c2a3c0c6cf0ead 0x5c14b47838762 0x1e1e3a285ee8f0b) (w 0x17123c4c5c30bbe 0xeb43b4478b8e8a 0xa0c3404769828a 0x1384177878d80e2)) (q (w 0xbc23c7c30b05aa 0x150a3c6c2ef0f1a 0x15323c8c3930722 0xb9a3c9c3930716) (w 0x6417842e7860e 0x8fc32d42ef85de 0xd041a4852c8f2b 0x1e661ad84028f2f)))))))) (q (q (q (q (q (q (q (w 0x39e073832d01d9 0x18240a2862303e5 0xcb61fa86750746 0xcb233ac0bb0de9) (w 0x1dc4318432d8492 0xe2c3048771828a 0x183c30a86010e72 0x19d4196879b8bee)) (q (w 0x1ce4300432d8aaa 0xcb430785f70726 0x1c4c34585ce865b 0x186c1d1870b0c12) (w 0x30c102817a8c37 0x173c01783070d17 0x20c3c186090e26 0x106430f861b0bd6))) (q (q (w 0x18d423184610872 0x18041968571027e 0x17dc1c98738827f 0x4fc3cd432d8c1e) (w 0x4fe300832d0aaa 0x14e2156c2ad05f5 0x196a196c6b50dc6 0x1c17f461b84a6)) (q (w 0x196e2f8800785aa 0xe5c1c9839b0546 0x95438646b587ca 0xc2c18c85ec8dc7) (w 0x1d223cdc6b50e17 0x9b433a479d85ae 0x1e6e05d879b0ceb 0xbcc26680710c89)))) (q (q (q (w 0xbce3c984b707d2 0xdc425bc2490c8d 0x8742fa85ef0aca 0x1dcc23081d50c3e) (w 0x5142a481f103e6 0x152401785ef0e82 0xe441c580bb0b86 0x12dc2af464587ca)) (q (w 0x16842e3878306e2 0xb7c2fc455f8b9a 0x19e42b342df8c0e 0xdc41d1833f0bfe) (w 0x75410e82df0f1e 0x106430f855f015a 0x2ec0f881f308c2 0xf941c8838b0f36))) (q (q (w 0xb7a323c64505aa 0xe441c58647028a 0x191e32282d507ca 0x1e7e3a4834b0a95) (w 0xe441c586470aa6 0x191e32282d507ca 0x1c1c0866b0bf1 0xb5432382f30e82)) (q (w 0xe2c09f80bb0c8a 0x157a179c3e50722 0x171c0a281f30c42 0x11841e687108abf) (w 0xf360a281f30ee6 0xf342f782d505bd 0xe2c3cd855f005e 0x1e7a16fc3e50722))))) (q (q (q (q (w 0xb7c2a9854905aa 0xbcc1f283910716 0x1ec330852485bf 0x17142e1876905aa) (w 0xf941c8838b0b8e 0x1d3c1ac859680f7 0xe2c2f785f90c43 0xf3601783cc8c8b)) (q (w 0x4fc1f2864500f6 0x18842a5407b8176 0xbcc16f807b0a92 0x1ee1f2813f0176) (w 0xb5416fc35b05f5 0xe5415182de85e7 0xb7e2f882d5027e 0x15ae30686790ad5))) (q (q (w 0x187c3c183710746 0x180c0a281f308c2 0xb7c05d81f1043a 0xcdc20b462180f6) (w 0x5141d681f30f1e 0x17c416f86210c06 0x1c2c03d854f00f6 0xb7e18586b480f7)) (q (w 0x1e6c03d82170b4e 0x1e2c2fc407b8176 0x9de18382768c43 0x10e406180ab0db5) (w 0x20c359830708c6 0x17242f8802f0bca 0x1ec1ca86690546 0xdc425b8562872b)))) (q (q (q (w 0x11843b9861f03aa 0x17a42f18631028a 0x924196817a896f 0xcdc06183f7040a) (w 0x18fc30384390832 0xc1c3a2846308c2 0xbc25b80830d66 0x1d02061c26d0abe)) (q (w 0x5ee2f185c1079a 0xb9c08383370d49 0x171c21c862d0d96 0x1acc3b484630bf2) (w 0x30c3c4817b0106 0xf9403d813f0722 0x2ec0f8821d072a 0xec41d6856a8187))) (q (q (w 0x118430f83710746 0x179430186b3028a 0x87403d83950186 0x1e4a061c0bb03e2) (w 0x153c316879104ee 0x30c2a386b308c6 0x152a061c07b07ca 0x10243a0417b8e72)) (q (w 0x92639c85e0840b 0x177a196c7390c41 0xf8c03d82498492 0xc842f643958186) (w 0xbc34543cd8626 0xf3439a877f0b8a 0x122c141837b026e 0x118421c862d0832)))))) (q (q (q (q (q (w 0xe5404186b308c6 0xc1403d813f06ce 0x17ea09fc0c307c6 0xf8c09f85f10e72) (w 0x1e1c2e1413f8186 0x30c1f183cd065a 0x152209fc395027e 0x30c1f1813f02f6)) (q (w 0x17941c982488187 0xcd203dc0c300f6 0xf92036c3e100da 0xdea09fc39b079a) (w 0x17bc1b386590302 0xa842e182770be2 0xb7417c806c82f7 0xdec0c081510cb2))) (q (q (w 0x9dc2fd85f906ce 0xa0c0bd87390b8a 0xc1431f848b066e 0x118c316808307ca) (w 0x30c09f807b0d66 0x180c13b85c880db 0x4fc03683970726 0x1acc231862d0186)) (q (w 0xd3c294406d80f6 0x102421d407b8bc2 0x126024804a8187 0x4fe012802905fd) (w 0xbea0a8c06d0bf9 0x17cc35d83590612 0x19c07180a882f7 0xbf417783f706be)))) (q (q (q (w 0xb54184834b0b12 0x92c34e40a986b2 0xb54184878c81c7 0xa7c3a741818696) (w 0x92e03686128493 0x1a9c13181190d21 0x17cc35d8309027e 0xcd208cc06d0bce)) (q (w 0x172a09fc35905b6 0x18fc17383050492 0x8a4067813f066e 0x116c23184690c5a) (w 0x4e40fa860b0be6 0x2ec386825504c2 0x92c03681190106 0x16c095411982a2))) (q (q (w 0x4ae07480eb01f2 0xed41bc815b0ad9 0x2ec10f413f8746 0x1862036c06d03e2) (w 0x4640364151867e 0xe4c1cd82a280db 0x180439c85f68233 0x17ac3bc837282b7)) (q (w 0x18520c0c1450302 0x18242e78181040a 0x15540ad838b0722 0x17dc30785b10c02) (w 0x184c03685190436 0x51414386b082b7 0x87e1c887648303 0x1e72124c2db05f9))))) (q (q (q (q (w 0xc442fe424b868a 0x344207818c84ef 0x346114822701a6 0x25604a80890919) (w 0xffc098832f0db9 0xf940e28383004e 0x1db43678372804f 0x1cd42f781db028a)) (q (w 0x1a3c18f85c30bbe 0x34e2a485f1064e 0x5a406980270be1 0x17c2013c5a70dea) (w 0xe8c3b140d38896 0x11842ef861f06e2 0x51435881f3050e 0x6362f886690bde))) (q (q (w 0x8142f7838b0ea9 0x170c150818d0bea 0x15242f885a701a6 0x6042f74027804e) (w 0xc7c2e185df0e6a 0x152401383270d1e 0x1c7a013c6f50be2 0xd6c08283ff06fe)) (q (w 0xfd2069c31507ca 0x34c0134105847a 0x1a9a069c15b0dea 0x194a0c0c3590cfe) (w 0x9e0ad802701a6 0x34e036821b0a19 0x63612d81d104e5 0xe4c0e2c7390a1d)))) (q (q (q (w 0x9c10d80d300da 0x34c10d851281a7 0x4e2013c06d004e 0xd6c1ff40d384ae) (w 0x45c1a086ec840b 0xd6427983ff0792 0x17cc33585fc85cf 0x179a17cc02702b6)) (q (w 0xd0c348853308be 0xbe41e481170dda 0x18442d684f30812 0x182c2f985fd05ce) (w 0x9c0ad806d0a2a 0x9c28a85f304ee 0x86428c402780da 0x714286411780da))) (q (q (w 0x56e036838b0432 0x71217cc06d0a19 0x188c31841c580da 0x100413d83f50746) (w 0x13ec23580070702 0xf8c0368511042e 0x13e4071850e862b 0x12a423281f702c2)) (q (w 0x71418a850b06e6 0x144408b86550a0e 0x85c23584fb05f2 0x145a071c06d02b6) (w 0x13ec07181178ee2 0x1b40ad8511042e 0x86403685130432 0xa1406840e3804e))))))) (q (q (q (q (q (q (w 0x56e071861281a3 0x56c2f982e70bf9 0x56e071806d0a2a 0x184c2f386910bf9) (w 0x1dc4302416181c6 0xa161ac85fc838b 0x38c30987990be5 0x10c41fe86b885cf)) (q (w 0xa7e1b3838d053e 0xa1407182490be5 0x92607186130be6 0xbac0b5828901a1) (w 0x119c234862d040e 0x2140fa845b08c6 0x154427885bb0bb2 0x1b428a826d042a))) (q (q (w 0x39a068c0e3004e 0xd641b1853300be 0x17f4352833701a2 0x172c12480ab0196) (w 0x1b428a85f3053e 0x4e413d825502c2 0xb9c34a804d04c2 0x38c27980270c26)) (q (w 0x15440ad8611038a 0x1b428a826d042a 0x17cc13b80e3004e 0x494071806d0a2a) (w 0x1b40718515004e 0x272013c0e30c16 0x641bd405f852a 0x1b6391843c8033)))) (q (q (q (w 0x2760a7815d0919 0x22e045809b0919 0x2c06c832b0095 0x14e02984428157) (w 0xfaa068c23d0aad 0x55423f40e3898a 0x4bc07f40e782ce 0xd9c39e83890012)) (q (w 0xe14097873a8013 0xe2c00440ff8712 0x5e00b82988013 0x1232092c1630401) (w 0x1a4a097c15502ce 0xa84004414f82a6 0x5760f7862682b7 0x2c20b0c1ed07c1))) (q (q (w 0x1dc0f940b18856 0x1d1c3b34077884e 0x15c084807682cf 0x15e1398275031a) (w 0xa02015c02b018d 0x31e291808f0142 0xaa0b5c0db0de5 0x5ac299402b8102)) (q (w 0x4ac03740818ada 0x554356406f81b2 0x55608884268257 0x63a0b5c2870bf1) (w 0x39a062c3a9018a 0xce423c40e782be 0x58c0a9848c838b 0x44e02c811283db))))) (q (q (q (q (w 0x3a210ac6290c75 0x1d5a11ec0d90686 0x9fc1b742498846 0x1c1c382838684ef) (w 0xa1608583ae8503 0x15a0adc74302b5 0x55202bc47708ca 0x84427f41558216)) (q (w 0xe424642898436 0xcdc380429581da 0x7600e80528533 0x9e2029c1e70dcd) (w 0x1e40fa429f821e 0x34611c80d080f3 0x53a173c1e90d45 0x1024378414f846a))) (q (q (w 0x8f611d823c85f3 0xa52055c23b0155 0x6431e4295812a 0x125417440198402) (w 0xc1c14387370866 0x50c12442e980fa 0x2040ab86d68493 0x8f40f643158ada)) (q (w 0x1be1a3806e847b 0x4218fc6730c2d 0x244008432b8036 0xbbc2c6432d85de) (w 0x28e05180ec85df 0xa02196c32d05e1 0x1d5c0be813702d2 0x76c1b3838b005e)))) (q (q (q (w 0x29c049849e8503 0x29e11b86368127 0x1b2c01580750005 0x79c0534003860e) (w 0xc0c32883348057 0x74c2cc80b8814f 0xd3e11c8758865f 0x2721b9c39307c9)) (q (w 0x29401580e901b2 0xcbe017832e86ff 0xe0e11b82350a39 0xe161ed836b05dd) (w 0x54618b83db02a1 0x14aa18fc14b063d 0x7ea1c3c593046e 0x4ec0f9438d810a))) (q (q (w 0x5240fd4395881e 0x5261ca8087810e 0x146a0fdc1070d95 0xce41d943af8dce) (w 0xe0c0f383ae8767 0x15b406b8532875f 0xe0c0f3821109e6 0x80c3b5817681af)) (q (w 0xe0c0f3868302ef 0x11cc22481d9005a 0x13406b83af0e4e 0xfaa101c25500e2) (w 0x11c4262820305c6 0x13406b83af0e4e 0x1b9c299404d84aa 0x35e1c181e70422)))))) (q (q (q (q (q (w 0x1ca4101c6a70b69 0x16e21fec6650d8e 0x30c33284db0da6 0x13a2211c1e7074e) (w 0x10ae27a84ed0d4e 0xe0c03882550846 0x73a026c3b3009a 0x11dc20e8279003e)) (q (w 0xebc112804d099a 0x9e200fc25501ae 0xfac266847703b6 0x35c1d7801f05c6) (w 0x124200fc25d04aa 0xafc332404d8766 0x11240bb80be857f 0xb40ec8473086a))) (q (q (w 0x33c20641778e4e 0xe9c1d983fc85c7 0x76c13c8471098a 0x7c1c181e702ee) (w 0x95421580d7075e 0x112439680be82ef 0xb40ec8473086a 0x95406b83af0e4e)) (q (w 0x135406d80c6805b 0xe9c1d984db0cca 0x76c13c8471098a 0xebc00f8177005a) (w 0x7e12a842b01ae 0x7a016c6f90ae1 0x18ec00fc25b04ba 0x15b41088538818f)))) (q (q (q (w 0x110417180e081af 0x95406b80c7099a 0x73c00f833b00fa 0x97412a82250856) (w 0x33c206802c818f 0xb619d843f01c2 0xb423880c704f1 0x7e00f807d04aa)) (q (w 0x8442a5402d83ae 0x35e19983e0818f 0x17ca070c3bb07dd 0x1a9c29641778d4e) (w 0x89411b83870a6e 0x15042b985b4839f 0x16f2171c4e50b76 0xfa2101c5b70406))) (q (q (w 0x9e423884c5076a 0xf4200fc01f005a 0x540ce402d837a 0x19422c840f033e) (w 0xfba00ac4c3099a 0x5600a83ab038a 0xcc19c82bd03c5 0xed42668459033e)) (q (w 0xecc23c40018002 0x61400a80010756 0x80c117822d019e 0x10ac1da81e7039e) (w 0x42c215828502aa 0x95412d810d0222 0x42000c01f04de 0x13bc39086e5024a))))) (q (q (q (q (w 0x6440f386a70a5a 0x54373852a802b 0x560f383830df2 0x79c00a86e70a6d) (w 0x7c08680010706 0xce4070400184aa 0x16d42748664802b 0x1960508124803f)) (q (w 0x174a000c4090001 0x42ea85dd0d4e 0x137c15f400184aa 0x34a067c18b0312) (w 0x124439240018002 0x34e1d383b30cca 0x133423286b30af9 0x7e2e9801e81c3))) (q (q (w 0x12f435981110d19 0x80c2be85d3003e 0xecc1f484090856 0x102435380e1074e) (w 0x412a825b04ba 0x386000857f003f 0xecc24887250e51 0x117423984c9074e)) (q (w 0x1acc2ea85b709da 0x97412d840901c2 0x1324069401f803e 0x1acc22e840908e6) (w 0x177427a825b04ba 0x7c00085870b7a 0x17b412a87988003 0x34e0a18178803f)))) (q (q (q (w 0x7a070c3490d2d 0x496309801f8dc6 0xc3c10e83730c1d 0x185405d834f024a) (w 0x95c2cf826d0002 0x7c2fb8601003e 0x7e12883fa8003 0x802029c0530a65)) (q (w 0x79c2b68081047a 0xa641ea40818a66 0x11d4262842907de 0x75c1da827308e2) (w 0x4541ff83c50102 0x17cc29984f306b2 0x184420480010bfa 0x14e09c805304ce))) (q (q (w 0x35403680750181 0x10d41f483eb0586 0x11c42398469098a 0x1d6000827508de) (w 0x7b4399808f0821 0x15b40d581a90072 0x6140d98427019e 0x13242348497044e)) (q (w 0x13c42dd85d90986 0x402681cb0a66 0x20627885bb0bb2 0x199403681b7040d) (w 0x89c1f5839f0672 0x11c42338469098a 0x1b613986c108de 0x1ccc246816f0ebd))))))))) (q (q (q (q (q (q (q (q (w 0x15440ab81590932 0x33c2b683cb03b6 0x89c0c281b3084e 0x130c2648469092e) (w 0x72c04083a307d2 0x403a811100da 0x13c42dd85d9044a 0x1b6299835907fe)) (q (w 0x1b4182834306bd 0x45407781010206 0xd641ff81c904d6 0x9b427985330be6) (w 0x14c0bb8409044a 0xfa2029c6110bfa 0xed435f406d8c56 0x9342b6840903ae))) (q (q (w 0x14c30880010a66 0xa41c0804880a7 0x1d44134826707fe 0x126353873906b2) (w 0xaaa03ac2110a91 0x10bc24d8543017a 0x132419b82cb055e 0x41c02686f706c6)) (q (w 0xc3c13a827304b2 0x151426b829b06b2 0x1e4c2a7404d8002 0x13423884c50876) (w 0x1ce43a881390422 0x14c05d82e30092 0x10240298075018e 0x1e44108854e809b)))) (q (q (q (w 0xc1c03a80c70e72 0xa8a026c053009a 0x71a03ac71302b6 0xb2c25781b1053a) (w 0xd7415b8107022a 0x1c6c19b85b90dee 0xe9c1d983eb0876 0x11c423a84c50852)) (q (w 0xc3c00081db04e6 0x1d4403a802906b2 0x102417081750176 0x56a040c053009a) (w 0x10ec2f785f10e26 0x76c1398471098a 0x417080810812 0x206026817500a6))) (q (q (w 0xbc140816b0551 0x30632a85c4817b 0x8c06083070179 0xe9c1d9848908fa) (w 0x1314224842f0852 0x9cc238847308ea 0x16dc2ea87310bf6 0x10242f681750002)) (q (w 0x8e02680530102 0x4e4040c3ad0d81 0x124297840903b6 0x14b40ba875100ea) (w 0xb8405d80230a56 0xbe2011c04d00a6 0x136233804988de 0x81205ec4a906e9))))) (q (q (q (q (w 0x1ce43a8860d0702 0x14c2ff85f50176 0xec412440238046 0x306013858280a7) (w 0x872063c0270afd 0x33e19083e50736 0x15f406ac5730439 0x3be13680bb09ba)) (q (w 0x40618783730439 0x304063802701dd 0x1d4429540238046 0x1d6203ac0bb00ea) (w 0x87c29841038e32 0x1d429780530a4a 0x40c17082110a36 0x8c34c85330d32))) (q (q (w 0x14b4070802280a7 0x11c169402380a6 0x3bc2c1405386c2 0xd6c05340758046) (w 0x1d42bf40a785b6 0x1c7402940238046 0x9aa029c6a706b2 0x14c07d83ff0392)) (q (w 0x1b32029c6a706b2 0xa43a840758296 0x9c01140ef81aa 0x40e10a82748047) (w 0x45613886390e6d 0xb6c19a822b07ed 0xd0402941258682 0x1844204810282d7)))) (q (q (q (w 0x5aa081c10d0002 0x1a9c1ac826d024a 0x17f42f980230206 0x4560ed81148207) (w 0xd643a885970e71 0x152417485ee824b 0x87c0ad81250b86 0xb8405d86e90422)) (q (w 0x17c20adc1030046 0x56c06782a30ea2 0x5ae05d826d0206 0x5ac08080270af9) (w 0x40c13680bb02b6 0x43400081148203 0x56e2e2854b022b 0x5ae08086530bd9))) (q (q (w 0x8c32a821102b5 0x31c0b581010206 0x8e08085ed0202 0xa080c3ad0cad) (w 0x11e4247816d02aa 0xecc1d3817d025a 0x11cc26284350892 0x18543be82f908e2)) (q (w 0xbc08a85370d32 0x177427a800104da 0x601181db0b7a 0x42e7821f0c1d) (w 0x8442aa80230c26 0x161a000c0230c26 0x40118003804e 0x602000c0230c02)))))) (q (q (q (q (q (w 0x70c2034023824a 0x3a2081c267045a 0x69a02dc0eb00b6 0x3ae01c81590386) (w 0x45601c81c102b1 0x3ae08a80eb0801 0x2740ce80d90cf9 0x8dc0f3802b026e)) (q (w 0x9e423884530182 0x18442f381d7076a 0x2762a880010ada 0x4ec30e82bb07b1) (w 0x7cc1d3807300fe 0x47c262842903ea 0x9e432b847108ea 0x15ec2ca83b500e7))) (q (q (w 0x139c2d985630bd2 0x1fe000826d0ba2 0xe4c1cb81190cb5 0x2ec3a68319019e) (w 0x75c039411584da 0x17542768567076a 0x4542ff857f0b6e 0x1532039c21100fe)) (q (w 0x4dc07384a106e2 0x9e401582d908e2 0xc640eb821d0a3e 0x154c2a58539076a) (w 0x2ec04e80730a8e 0xbc2015c00104da 0x2942f986bb0612 0x17f41a680270b06)))) (q (q (q (w 0x159a03fc0010bce 0x152204ec5ff0d8a 0x152c052834d09c2 0x1fc00082110a8e) (w 0x158c36285e881cf 0xc7c2f741158002 0x95c2be8565024b 0x1d341cb8119000e)) (q (w 0x9b405d8319019e 0x39c10e809d022a 0x2ec015813900fe 0xae344800784da) (w 0x1fe00084090bd1 0xc641b984090c19 0x10242ff407f80fe 0xac003869f00fe))) (q (q (w 0xc641b9860c800f 0x30411b837e8057 0x408385e7069a 0x1fe2a880070bfa) (w 0x15b403f86c50271 0x4641f2407f8c22 0x177c04ec751061e 0x15f2067c0010176)) (q (w 0x1d3437b8397024a 0x41c37180cf069a 0x31e1088409018e 0x31c067c0270aad) (w 0xac2ff40c78422 0x4063802b8bd2 0xd3437b8548818f 0x1fc06385470a96))))) (q (q (q (q (w 0x1e0008007020e 0x1e5403fc0530be5 0x37c1f383d704da 0x1c2fe80010bce) (w 0x39e1088546818f 0x177a08ac69706a2 0x1ec2f086a100a6 0x1c00080df04da)) (q (w 0x46618585ec80a7 0x15f2092c3e50e9a 0x4542bf80bb0152 0xdcc2f841158002) (w 0x452096c5ed0632 0x1c0638053004e 0x75c3bb8278800f 0xed42b6810d0812))) (q (q (w 0x1c2b685330c22 0x31e0bd85e680a7 0x14c208ac1190bc1 0x14a4296831906e6) (w 0x102408680728233 0x14c00081190056 0x9b403f4007800e 0xae00085e70696)) (q (w 0xfdc25d822b0e19 0x42f3802b0696 0x1782003c0070bfa 0x405d82df013a) (w 0x14e00085de8057 0xac09640738056 0x152a003c00700e6 0x197a011c0bb0046)))) (q (q (q (w 0x8c2a4402b8472 0x17f2003c0070aa2 0x3ac39940238152 0x14cc18a824d029a) (w 0x1292039c1570336 0x1cc0a687330306 0x1fe0ab85e70a66 0x2761cc81510525)) (q (w 0xe3c1b3813f00d9 0xd642ce809d0546 0x17f400085e7018e 0x40ab807f021a) (w 0x4e40e586c080ff 0x1ce0cd831500e6 0x17f41ac859d00d9 0x1fc3ae8073021a))) (q (q (w 0x184400085e70812 0x1ce2a880070182 0x8d436b81910c95 0x1fe12a82570272) (w 0x8a039c0730be5 0x179c32f824f0176 0x1c03985f30002 0x1ce1d685e28047)) (q (w 0x27600082110af5 0x7c413680ef0bc1 0x42a3809d0176 0x27600085df0046) (w 0x2ec26e80d50afd 0x8442be826d0422 0x7bc03740a98046 0x9c054406f8476))))))) (q (q (q (q (q (q (w 0x31e00081148153 0xffc08183810795 0x79c3a883590e72 0x152411a80bb0a96) (w 0x8740548023000e 0x3ae054826d0176 0x1d4438986690545 0x8c18580bb0a96)) (q (w 0x352077c0a9013a 0x1b4428d854b0a3e 0x102421d84cd08ee 0x2ec12b80ef0a9a) (w 0x3ac09c84d904da 0x8c18580a90aa6 0x2a42a4809d05aa 0x27605d821c8047))) (q (q (w 0x151c32f824f04da 0x400380230152 0x2a61da83ee800f 0x14fa06ac3470d2d) (w 0x3ae2d5855b0286 0x1ba077c175000d 0x754069406f8122 0x34e18582a08123)) (q (w 0x40e2f580010a31 0x124208ac0070a29 0x102413982750212 0x77c0e884428233) (w 0xf840f482ee825b 0x11ec249413f85aa 0x5460f484c6829b 0xd9c33482ed07c1)))) (q (q (q (w 0xddc1f886b682ab 0x16a41a583f30cbe 0xb7c2aa415787ca 0x1c2f585f70c26) (w 0xdd20acc0010176 0x56e1dc81a10582 0x19e06480670e95 0xcf43328491053d)) (q (w 0x5424440c9874e 0xd9c36440158756 0x5b626283ec82d7 0x28a0b7c4a10e7d) (w 0x19041f440398072 0xeb42cd40a38452 0x183c37485fa82ef 0x6061da84c082f7))) (q (q (w 0x8c411781330ddd 0x4ce20084030662 0x13cc01480250601 0xa61b3817a804b) (w 0x5ea0c4c38902f5 0xe2c0bd418b8722 0x6c61c0817a8357 0x5ea0d9c36b02f5)) (q (w 0x5c40bd41b78792 0x6f6334817a82e3 0x5ea0e0c65502f5 0x15740bd41c38e0e) (w 0x71e39e817a838b 0x5ea0e7c4d302f5 0x240bd41d183ba 0x3fe07f817a8013))))) (q (q (q (q (w 0x5ea0eec44b02f5 0xdcc0bd41df870a 0x5560aa817a83df 0x120a0b5c16b02f5) (w 0x340058005004a 0x14006800b0902 0x2c002800d093e 0xbfa005c011000b)) (q (w 0x6ac1bd400d855a 0x1402540118052 0x12e00286a8804b 0x7820bdc0050959) (w 0x1417741e1800a 0x77e00281de83eb 0x1fa101c0050659 0x14195407f800a))) (q (q (w 0x4fe002813e842b 0x1dba002c0050c99 0x73c2e2421d8296 0x8960ea817e843f) (w 0xf62114c32703b9 0x1bf436641138226 0x9c106857e8457 0x84c287422d8bfa)) (q (w 0x8f62f080010463 0x15fc12783f7068a 0x8b42d485ff004e 0x8f42bf42498bfa) (w 0x17f411685a9004e 0x8f432f85fe847b 0x1a14197821e84b3 0x1c2430080ef0a96)))) (q (q (q (w 0x84c28785ff01aa 0x8b42d480270afe 0x8f412c82390bfa 0x9c2bf82490ace) (w 0x15fa06ac5f90bfe 0x87e2fe80270426 0x17f410f80c70a1d 0x3540de822d0b52)) (q (w 0x7a41f040c78bfa 0x84407f81c70cc6 0xc7415080290356 0x71a06ac1bd0616) (w 0xf740f483e30422 0x87e185831d0542 0x31c05c816f088d 0xc742e2854b005e))) (q (q (w 0x8b62b380d50bf2 0x159c11681d3097d 0x1cc42d4422d8a96 0x6cc324423d841a) (w 0x4dc3c083708493 0x4e412480930dae 0x16a420483ad0d82 0x152c10f80c7041a)) (q (w 0x3542fc831d0b8a 0x87e108823d045a 0x9d423884c50185 0xb9c0a9870900fe) (w 0xcdc32b407f818e 0xb6403781f50e12 0x24c36b8163093e 0x1b0409c80bb00fe)))))) (q (q (q (q (q (w 0x31c1d685a903b6 0xaf415c845480df 0x13ac32783d9078e 0x11c422384b104f2) (w 0x1bc2b3814302de 0x16a420483ad03b6 0x87c108854b041a 0x3542fc80c709da)) (q (w 0x178400084be80df 0x7e2037c23100de 0x187c10e407f882e 0x17f2049c63308c2) (w 0x1be013857f00de 0xae4148814d02e5 0x1b4078812c8187 0xbaa063c6c10146))) (q (q (w 0x1abc29e40d5850e 0x73c06983e481e3 0x4b600085d081a7 0x4920a6c32500dd) (w 0x1b642e941738356 0xaac15383050506 0x1ba0fcc2c7058a 0xc5c037421d8682)) (q (w 0x486090806e843f 0x1ba116c30f00dd 0xc6c03742318696 0x47608e806e847b) (w 0x1ba124c34d00dd 0xd54037425986b2 0x9be1ab806e84d7 0x1ba13ac2d100dd)))) (q (q (q (w 0xc3403742818646 0xa46188806e850b 0x1ba149c30900dd 0xd0c0374299867e) (w 0xa8e1a9806e853f 0x1ba093c12700dd 0xd9403741238246 0xaa61ae806e854f)) (q (w 0x1ba155c35f00dd 0xd8c03742ad86c2 0x1ee118807a80df 0xb203ac3b100e9) (w 0x1024064402d836a 0x6d610e866e8193 0xfda15bc0270af2 0xc7409642b9843a))) (q (q (w 0x15e410983e50a12 0x168c2ec80270316 0x4284412d856e 0x95c19742b78b46) (w 0x151438581bd0bae 0x15842ee85d901de 0x43411c858f049e 0x104159825109aa)) (q (w 0x174415a803f0086 0xae412285a30002 0x4b42df80270af2 0x15e410985d8807f) (w 0xfe01f8509004e 0x10615580610551 0x176c204820d0b45 0xb540b34043807e))))) (q (q (q (q (w 0x940ca872a80c3 0x7f407b80dd0252 0x3c0f4809f014a 0x7d41788041066a) (w 0x3e16b82990556 0x7e207bc1730bb1 0x149c2df80a5005e 0x168c2a2864f039e)) (q (w 0x84c10682110a12 0x12e42598477085e 0x15e41d68043079e 0x3dc2eb85d9004e) (w 0xfc2ed82c9058a 0x83410982b6807f 0x9c2bc803f0ba2 0x49c037403f8bb2))) (q (q (w 0x42ad404384ea 0x84428a40f789fa 0x122094c001024f 0x95c024c22708d2) (w 0xfec28b812909f6 0x6a40d7818501ca 0x36c2808153049a 0x4050808f093a)) (q (w 0x5c40f240e5812e 0x4b40d98134825b 0x122096c1a3006e 0x6b2024c257030a) (w 0x140427d8049025a 0x93434d800101b6 0x424e81e902a6 0x394050808f012e)))) (q (q (q (w 0x7e1a4801e825b 0x1024095858b0d81 0x145c09681cb0306 0x36c28080e5003e) (w 0x4050808f093a 0x734058401f812e 0x1b0407a806303b2 0x102401f82570146)) (q (w 0x6cc09a8169040e 0x124026825709a2 0xe8c0f4815304ae 0x36c280812909f6) (w 0x4050808f093a 0x434d801f012e 0x1c7a00fc09701ee 0x23c050848703d2))) (q (q (w 0x28424381b30b4e 0x102a00fc01f011e 0xfc0574049807e 0x18e01f8414809b) (w 0x104a022c03f0089 0xfc242408f807e 0x28e01f828c8143 0x1da019c03f0065)) (q (w 0xfc00e4077807e 0x15e01f8056803b 0x322057c03f0231 0xfc00a40b1807e) (w 0xfe01f80c6802b 0x55a063c22d07c9 0x179a064c5a50e16 0x77c09f40e58426)))))))) (q (q (q (q (q (q (q (w 0x46603d83f681eb 0x4a61e6822d0541 0x56c009804f0141 0x187c36a81a10a7a) (w 0x18c4230841908ae 0x4142f44013828a 0x2860b68470809f 0x1d82095c26b0bd5)) (q (w 0x10240ed82f9075a 0x5ea09ac5e3025b 0x17a402783f7034a 0xf140b18165026a) (w 0x4ac201825507fe 0x8342d282110a8e 0x17a2027c5e7046a 0xf1409682350572))) (q (q (w 0x4ac201825507fe 0x8342d282110a8e 0xc4c2ef412b8bce 0x8d41f280290032) (w 0x4ac2f181ab03ce 0x662f585e7009e 0x169420481db0d81 0x6600c8591041a)) (q (w 0x39a027c2130a15 0xae200cc5e70032 0x642f480e7849e 0x4ae12783f48033) (w 0x17a403981650385 0x6600c83a30256 0xa40e2878506f9 0x6600c85e680e7)))) (q (q (q (w 0x17a2096c1650389 0x83c28541198232 0x4fe11c82b8826b 0x4d62f580ef0269) (w 0x54e23884a10f05 0x434099825504e2 0x4620abc56303ae 0x4ca08cc15305f2)) (q (w 0x55c2b1811904aa 0x151c072850b0032 0x11c208cc5eb026a 0x3bc2a3864f02de) (w 0x14a402784090bd6 0x46411c82370bd2 0x13e2f380190ac6 0x164208cc3cd03b9))) (q (q (w 0x4ce2f1804f04ae 0x444086810b0065 0x61c1458133065e 0x6740d0815b06ea) (w 0x1d5c22384530942 0xec427381190b82 0x50c027859103ae 0x151c2f180190ac6)) (q (w 0x142c2f585e701de 0x8342f3401981ca 0x2200cc0190b4a 0x260de8129079a) (w 0x642f380338422 0xdd406183d88033 0xbea027c4290c3e 0x29a072c259045a))))) (q (q (q (q (w 0x8c403040a78652 0x42e03c814880c3 0x32088c2110c25 0x1202006c3df03d6) (w 0xb9c01c820305b2 0x14dc124824d0e16 0x84c28c8103021a 0x9543704039820e)) (q (w 0x1c603886d68253 0x92a099c29d07a5 0xa941b681358e16 0xa41bc41498c2a) (w 0x8f4118808c82a7 0x3ee07d8024811b 0x99c134811b0155 0x8ec04486e50096))) (q (q (w 0x2ae13a82a68113 0x46e091827500dd 0x56262810b0029 0x92085c2d90015) (w 0xbca091c12301fa 0x66c1e041578526 0x5a615182fc82cf 0x3d20b8c1b107fd)) (q (w 0x3bc2b840f58526 0x60e118874882f7 0x13f42b68213019d 0x61e1a286b6830b) (w 0x15a20cac7710aad 0x3dc2b1870b037a 0x68e2b681850176 0x9c2ab81fd0cf5)))) (q (q (q (w 0x158c38582310cbe 0x15b40c280bb01ee 0x11d412a8702834b 0x1024086864f00da) (w 0x6560ca856e80db 0x12c12480a500b5 0x1b43cc851d0706 0xb5409c82fd0ca2)) (q (w 0x6542b286c104b2 0x14e435e8409075a 0x3dc2b1870b02f6 0x156c2b881850176) (w 0x68c0d2856f0ada 0x16c10680ce80b7 0xa64178405b8ada 0x33e135840280db))) (q (q (w 0xaaa07bc2930ecd 0x14100417b8532 0x5861b48160800b 0x4f40c6825d00ed) (w 0x1de232847700ae 0x61616a829305e1 0x5a2007c26b001d 0x15d20b4c2d50526)) (q (w 0x73c2d04195804e 0x416082805a8347 0xa9a0d2c1dd0aed 0xf6419b81230596) (w 0x1314214826707de 0x1b0423884750272 0xa2429d875b05f2 0x10242c382550176)))))) (q (q (q (q (q (w 0x15d20d4c581075a 0xae20d4c1a90432 0x87415440d181a2 0x34402382d304d6) (w 0xfca068c1a5054a 0x6ce10e81a582ce 0x16142c3821901a2 0x15f2068c70f0352)) (q (w 0x6c405341a9845a 0x6a41ff80bb07ca 0x342053c57d04b2 0x29c27f814d037a) (w 0xc1c1438424814f 0x125417240d1805e 0x161a0d4c307050e 0x70e2c180a7814e))) (q (q (w 0x13ea0e2c2130a05 0x14c28641cb800e 0x736000851080a7 0x18ba096c12d00b5) (w 0x66c1e141d9876a 0x13ec03b828883bf 0xfbc32b84cd03b6 0x7962688505075a)) (q (w 0x14320b2c16500b5 0x119431941eb845a 0x59e0b3876283eb 0x3ea073c0e700b5) (w 0xffc15580410392 0x7ac10e826b0806 0x156207dc5150a32 0x93c02d41f983aa)))) (q (q (q (w 0x4e1d880128407 0x145a103c1e90dfd 0x642bd420f81f6 0x69e0d3805a844f) (w 0x16a0a7c14f00b5 0x93402d42398482 0x8ee11d805a8483 0x16a122c24700b5)) (q (w 0x8d402d416382c6 0x91e1de805a846b 0x16a0d7c1af00b5 0x66c0cb41ad835a) (w 0xee0cd803a832f 0x16a125c25300b5 0xd402d41938326 0xde01b805a806b))) (q (q (w 0x16a126c6d700b5 0x66c35e41e183c2 0x6460c8805a849f 0x16a129c2e700b5) (w 0x186c02d40db81b6 0x7b60f6805a8513 0x16a145c29500b5 0x66c075406580ca)) (q (w 0x5460a8805a81d7 0x16a0cdc68700b5 0x22402d407180e2 0xe601c805a8113) (w 0xbc202dc12b00b5 0x4ae12480a50e16 0xb6417b82150401 0x924052825307be))))) (q (q (q (q (w 0x4ae38582410256 0x13210ac2030cbd 0x5f41ec80bf059a 0x10d4224842900e2) (w 0x11d409c8137028e 0x193c360862508e6 0x16f40ed877d075a 0x6f43048149005e)) (q (w 0x4ac29b81190b9e 0x40c2aa85190e16 0x84c10684cf0072 0x7342d540398422) (w 0x1c610981ea809b 0xf441e282050a19 0x141c36684a30966 0xeb40ed840903ba))) (q (q (w 0x4dc0b2804d00e2 0x13ec10685030072 0x1c610985170422 0xa9c23b812905f1) (w 0xfbc08382cb099a 0x13e419d81e503c6 0x4e40f3824d003e 0xeb40ed84090d82)) (q (w 0x84427d820d0a06 0x1c410985170426 0x1c40de851080e3 0x1c610981eb0426) (w 0xa1c22384a106dd 0x360b8800c817f 0x394216829b0dd5 0x121c36682dd094e)))) (q (q (q (w 0x5441008065026e 0x7e1068039003e 0xb2c21981fb00dd 0xcec03e80d10352) (w 0x8b4006801f0a42 0xeb42d380c704b2 0x16840268307005e 0x84c01c81190012)) (q (w 0x4108853f05c2 0x1c400085af041a 0x58c085400d841a 0x3e385800e803f) (w 0x39c01c800d0032 0x10240ed8080801b 0x428b8009009a 0x83410881cb0032))) (q (q (w 0x3411a81390406 0x5da032c0390426 0x242d085ab050e 0x148419d82110232) (w 0x83400c80650b5e 0x3c00682410406 0x76c080400d8072 0x54400f8200801f)) (q (w 0xe625a82f5003f 0x17a2026c04d0bc5 0x5b2032c5170002 0x1b7c145406f876e) (w 0x14da038c0db012a 0x85c27c852101de 0x3dc29540818436 0x4c40aa40958506))))))) (q (q (q (q (q (q (w 0x71c07f81890022 0x240d5802901a6 0x70429540118102 0x83405387450a4a) (w 0x14bc27c80010a42 0x31e040851b0022 0x187c29e82990129 0x14d41d6863108c2)) (q (w 0x146c0e7852f026a 0x14a400880a70102 0x7f417b4095818e 0x14d203dc65f00f6) (w 0xa0c385807b02de 0x2b422384a106ea 0x340ea83b10286 0x14a40e78525012a))) (q (q (w 0x4429784f9018e 0x48a008c0810a36 0x9c053407b8392 0x4600882130103) (w 0x199a04ac1df02a5 0x4429940a783d2 0xf940c585ce8023 0x31e38583e70292)) (q (w 0xf1c06182bd08a9 0x193c3ab81410302 0x12c439382f904f2 0x1df40b78471088e) (w 0x408180c70c2a 0x2ec0ea84f504da 0x4442aa800d0286 0x30e30984cf0c26)))) (q (q (q (w 0x182426781730205 0x30e30980bb0186 0x184c06182130a31 0x31e09080108187) (w 0xfba068c0e10021 0x21403f40d3866e 0x924008407f8676 0xe061800281b7)) (q (w 0x2ba061c2450021 0x63419e80b104ba 0x42057c4730992 0x47400840998132) (w 0x39621b801081c3 0x3be0a286af09ed 0x83429f81cb0005 0x42080c21301ef))) (q (q (w 0x33c00140a5814a 0x40e1358002819f 0x52083c4030005 0x11140894015823e) (w 0xe9c1d98677011e 0x9e407984b1076a 0x141400a847104e6 0x23e0eb840909a2)) (q (w 0x4ec1d086c5031d 0x1aac02881a1033e 0x9e425883b5007a 0x10240eb801508e2) (w 0x1e41ca844f08b2 0x1194043850509a2 0x122028c08f099a 0x12c41da8051005a))))) (q (q (q (q (w 0x11c4139827901e6 0xe540eb8409002a 0x21c28284d100f2 0x145c04784cd08ca) (w 0x19c0c280b6802b 0xa7c038402d81f2 0x1dc008823b023a 0x1c2024c4f10b76)) (q (w 0xfa2028c23b023a 0x1d742048049099a 0x1dc408a83e706da 0x1332024c5ad0006) (w 0x95c1f4803f00ae 0x1240a581d8807f 0x1dc4011803f0272 0x16b400184090eba))) (q (q (w 0xf9c27885bb06da 0x12603285ae8047 0x4202bc1570005 0x3b40084067853e) (w 0x1024071847080e3 0x44308833b05f2 0x22a03bc2410406 0x8d412681ad0326)) (q (w 0x26c14b407982ca 0xb84096802906fa 0x81c0cc408782ca 0x6b40d781bf010e) (w 0xb840b2807300f2 0x1e409c825700ee 0x82c2d6866d00e6 0x8ca039c16505c2)))) (q (q (q (w 0x93406b808b0326 0x1b0409c81e7046a 0xe8c12386110812 0x19b401481db00e6) (w 0x1ce0b2820b0b5a 0x1de308875d0d85 0x19b402dc1db00b6 0x82c2d6813900e6)) (q (w 0x6b402e804a80f3 0x12e0c98191029e 0xcdc19d80510021 0x12c045824c80a3) (w 0xbe2025c00300f2 0x16b402883ad0142 0x1cc302866d0416 0x1dec366803080bb))) (q (q (w 0x1124251841f02fe 0x2bc007805900c6 0xeb40f1825d04b6 0x2ec0ed805d0812) (w 0x181433684f10b76 0x224008813700e6 0x82c2d6800303da 0x12c082861100a2)) (q (w 0x1460ed80768097 0x19b4025805b0271 0x12e039820b0b5a 0x8d410180510271) (w 0x82c2d6866d0096 0x1cc1df404b80e6 0x1b2025c0e70096 0x27c028c2d7047a)))))) (q (q (q (q (q (w 0x12e02585e700b3 0x7e1788753003d 0x74c0b7847104e5 0x17636085ac80b7) (w 0x89a009c1db0025 0x8dc0084063804e 0x1d5c1d2804e80db 0x13e393841903b6)) (q (w 0x1c0ba81f10e2d 0x42039c0fb0006 0x5d433a40778512 0x2ba003c003000e) (w 0x97c22e841b04fe 0x1e619d80850812 0x3da025c00d0095 0xa0408d40878422))) (q (q (w 0x161ef80048113 0x88a007c409001d 0x984001408b801a 0x26e0db8002811f) (w 0xa04fc2630005 0x9a400140a184ca 0x2de1338002815f 0xa06bc4050005)) (q (w 0xffc00140e38802 0x36606c80108007 0x4204bc0970021 0x94400840e78486) (w 0x3de11f801081db 0x4201bc0370021 0x90400840f98496 0x460748010820b)))) (q (q (q (w 0x168206ec0df01b9 0x8ac0e240df8232 0x14fc12780eb0762 0x37c2d5800d0422) (w 0x37c170803281bf 0x169c11681ee81bf 0x3a406f809c81d3 0x3e40428680813b)) (q (w 0x168414380ef0572 0x37c2ba81450232 0x1b32042c0e90a7e 0xeb40a285a10d5e) (w 0x37c2ba82290b5e 0x140c074853f010a 0xccc1174085813a 0x3a41708008813b))) (q (q (w 0xf82004c0850b56 0xf1406b4085813a 0x35e1e280e2813b 0x18a064c0090191) (w 0x169a06fc0090e16 0x18c15280df00c2 0x18c0d180c90012 0xa0c0c340618012)) (q (w 0x1be19b806e8193 0xa0c03787670b4d 0x2e422384a106ea 0x16842d580eb005e) (w 0x2403181cf037a 0x16bc1da81c501be 0x34127817500c2 0x2410980868013))))) (q (q (w 0x26406d82f68013 0x1be14c867a80c3 0x65205cc14501e1 0x92004c5ad0012) (w 0xa04fc0a1013e 0xa1c32e40df8546 0x7ca071c027044e 0x5c03840e988ba)) (w 0x41406d801e81d7 0x3dc1fb401f814a 0x3c6075806081df 0x7bc70b00dd)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,5704785945),(1,1949918),(2,8449559148646590742674),(3,4362510361),(4,1572928),(5,10872832132),(6,16711589932),(7,4612140932571649613856),(8,8117414157133414563868),(9,250083837610012928011340685340),(10,76167934828761751721713688),(11,125357748953229),(12,14228562004),(14,1697249090063535636489),(15,972894629647450140),(16,7464243679437673132342718285201424),(17,1116998269093584949),(18,11678236816),(19,53),(20,1876195),(21,139102516633781),(22,990909026815639703),(24,9740205143287027277828),(25,136904567324853),(26,79724056453164),(27,79724055724060),(28,66498779274588898083373100),(29,79174300631085),(31,21270183501184686723114299280358309894),(32,122060556402833),(33,999917878022512785),(34,1823983139865886726),(35,105565935583377),(36,1135023667216056444),(37,12147957804),(38,1026937276159164516),(39,70621727964092119063357999554605907993),(40,14295441556),(41,117661972496449),(43,14430150854),(44,14295670937),(45,38690238368585861631942697),(46,74960484942360792328003632),(47,8449581680390569140357),(48,972894630654976028),(49,1736788),(50,1135023664531472449),(51,1810460),(52,122060555853971),(53,14362566807),(54,103916399665180),(55,14497259668),(56,8117414157133011845148),(57,139098421993525),(58,13134536690777708732461),(59,139102515462172),(60,4612068860133399306246),(61,131404458631321),(63,4612172453919945162781),(64,2039988),(66,1017917982008369330),(67,136901345607720),(68,122059280818321),(69,864790645532983340),(70,139102516355219),(71,12953575611),(72,1333121018059104294),(73,68726255165485),(74,1135034664815460397),(75,99516071190556),(76,117108257234972),(77,1958063),(78,14899724399),(79,12953575568),(80,12953575583),(81,14500744178934093463588),(82,117110136283164),(83,125908175724707),(84,1711438235534327853),(85,990910678767501457),(86,10920801280799883427865),(87,12819325087),(88,7708107968794144530410048858595334),(90,86871620378770),(91,12819325103),(92,486444289657053225),(94,1945614419430506532),(95,1337628469735628873),(96,2031796),(97,106115556016156),(98,7221275663808132390701008557531177),(99,12953329692),(100,139102718173253),(103,190),(104,16980025372),(105,1711489363026616428),(106,12544240884268099248148),(107,1556591),(108,102814740275228),(109,14832803868),(110,837756402512576541),(111,1949911),(112,10805780508),(113,7821905931544117837897),(114,16980082716),(115,106115557138460),(116,28253265956),(117,564567156213797151933853761564),(118,139100905971740),(119,139102986395676),(120,37887460544837385395974921558212902940),(122,120960709206197),(123,16711852180),(124,139100904849436),(125,16979787800),(126,10805829785),(127,1044959371652825253),(128,136901345738792),(129,223),(131,1818814),(139,9297843615821868638232),(140,2040009),(145,11678261401),(146,16712007893),(147,99517144956952),(151,1117018613817319570),(153,111234678907654878706139182),(156,1523770),(158,1441222253865050129),(159,16980074677),(166,16711884953),(172,4362403865),(173,107605466447052119063502884),(174,15168135315),(176,125908175773859),(179,139103523479597),(180,14430150806),(181,129757741392036),(183,1878069770868596777),(189,122060287942816),(192,13577380167727379226665),(193,9335079440773625299144),(194,120960709206164),(203,95668988559405),(205,139102516633644),(210,139103523536941),(211,6936768498718703976492),(213,16712016101),(215,8707709976288884260908),(216,16040927431),(217,16980410413),(218,16980123829),(225,1474612),(232,999917878962102422),(239,16913375277),(240,106114751643692),(247,16711876777),(250,238051045842989),(251,1387164214124421140),(252,13577380159482451304489),(259,1031427680908894356),(263,10201563160),(266,139102516584492),(270,2072797),(271,14564368585),(274,1333090231465050120),(278,16711885015),(280,16980353237),(284,106115557138476),(286,14564368537),(311,1826975),(314,14027399313),(315,195720318328899),(320,14564270233),(322,14564384969),(328,14564384921),(329,14564384981),(332,1810645),(336,14362935495),(337,1827031),(339,120960776274080),(341,122060556402848),(342,122060556337312),(348,2072764),(359,139103120826522),(407,250085953230210760012963512345),(454,1387155418031357981),(468,1603340297994346537),(532,3481969),(550,3547433),(556,3547437),(566,109412279795844),(571,3547457),(587,3449173),(593,3449189),(602,990909029164671124),(610,3416445),(625,1135044010932404296),(629,11806492703664705478697),(635,13134536690777708666921),(783,3481957),(794,169328347815977),(801,1042421682784182024677563334681),(824,11342651444),(870,13134568224771998818340),(893,16980344941),(901,16711885013),(906,13134536690777708732457),(919,15168086163),(937,990910679572963476),(942,138555109965933),(945,16980476117),(952,68726255165481),(954,454892702644117512),(971,16980353052),(974,1026941675816788168)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2374571,get4 s2374571 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2374571 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x132082c0070385 0x1812085c097014a 0x84c3024111801a 0x36c0c285ee8227) (w 0x9b4089804d0216 0xb2c01682ac8217 0x6040b480d30546 0xabc15640d3876a)) (q (w 0xa8c1188183005a 0x15e16a816900ae 0xc2c1f280d30c0e 0x131421485ef02b2) (w 0x43413c847108ea 0x9b40898511009a 0x44430281d70216 0x1c2c02b85ee81a7))) (q (q (w 0x84c303804d024a 0x9b430280d30812 0x13410685aa809b 0xe410f80ea809b) (w 0x7e052801f01b6 0xaaa01cc04d0c09 0x27c083404d8206 0x3ae04f827c81a7)) (q (w 0x372072c0f901c9 0x3da085c2ab01fa 0x9c2c040f78132 0x9d43ce40398072) (w 0x264078411181b6 0x132078c0db047a 0x10c0694113847a 0x34e03382aa8087)))) (q (q (q (w 0xe43b885490546 0x2bc012411581c2 0x53408a40af8392 0x4543b88550822b) (w 0x6ec00e41158072 0x2440bf83d101e6 0x11c422384b104f2 0xedc204816f00b6)) (q (w 0x154400ec1d30286 0x70c02582130b5a 0x3ce05d8039022a 0xaac06682a300d5) (w 0x33607c83f680d7 0x173208ac2870171 0xa8c2fa411b81ca 0x18440a682ab023b))) (q (q (w 0x4541d1806707f2 0x38402581c30236 0x47e033804c8237 0x46c07c8611029a) (w 0xdc207cc03901c2 0xa0408f411b828a 0x184207cc0e101f2 0x18c06d80f7019a)) (q (w 0x154a066c0f301f2 0x33607980cd01ca 0x173400980ef0271 0x7d4254807504ee) (w 0xfda009c0670762 0x344308407581da 0x132068c1c30426 0x396140806701c2))))) (q (q (q (q (w 0x4a076c3b10235 0x4e01c80d101ca 0x50c0fa83b10179 0x18c11e80610506) (w 0x34401c80cd0026 0x692009c00901e6 0x33400985530f2e 0x1dc40e1401381e6)) (q (w 0x12428a800d017b 0x12600482e10002 0x22c0e18007022d 0x412066c0090072) (w 0x1d63cb80fb00ea 0x3360098009019a 0x34601c80010039 0x13a00ec01d0071))) (q (q (w 0xfa426684cb08ee 0x102401c83b70286 0x2406680d1003a 0x113405684e2803b) (w 0xbdc14183750952 0x1c0e183b1014a 0x83c06d870b07ca 0x1d400e80650c22)) (q (w 0x50c009800903a6 0x88a00ec039019a 0x13ec003853b0202 0x1e00e853f0026) (w 0x37c155807b020d 0x15409940138546 0x10842558031007a 0x4e10e8012803b)))) (q (q (q (w 0x87415540318522 0x87437d86cc807b 0x17d42f981190b86 0xe34230861f028a) (w 0x1c0e18039028a 0x1560a2838c809f 0x18c01c80bd009d 0x19605e8038809f)) (q (w 0x154230861f0e29 0x15400985cc80ab 0x742009c1c30522 0x41c0e480250166) (w 0xa8c044829101be 0x19400380390026 0x82009c063009e 0x128c0bc815b09ee))) (q (q (w 0x132422384b108b2 0x5bc0878109099a 0xcec204800f0152 0x3e1db81d30286) (w 0x2400380390096 0x2aa010c01300c6 0x26c0918025043a 0x6cc02540258502)) (q (w 0x8400982130c22 0x3ec00780488027 0x18c0098001041e 0x3e00480070072) (w 0x128c02e80c50339 0x114426684c908b2 0x4240dc80450162 0x111c09e82790122)))))) (q (q (q (q (q (w 0x50c02d816f08e2 0x84c02585bb09e2 0x1dc41d684090386 0x24003803903b6) (w 0x32c0b485f48027 0xe8c06480b88043 0x8f402880210ec6 0x3c00980390386)) (q (w 0x83a009c00f00b2 0x7e2010c0bd020a 0x16c258825501ae 0x1024010808b02de) (w 0x11600480390026 0x9c408c864308e5 0x41a024c1d30286 0xac0248255023a))) (q (q (w 0x12402b85c28057 0x43401c8257065e 0x46438583e5041e 0x22c086802b0272) (w 0xe40108045041e 0x24003800f0026 0x8c407a85f2800f 0x8402280070c22)) (q (w 0x2400780130072 0x3410a8610800f 0x1c0808080801f 0x42a003c0070aa2) (w 0x4e118823d011a 0xa8c06f80af020d 0x70c10d80228043 0x86c308402b8096)))) (q (q (q (w 0x8c308402b8056 0x14a022c21b0047 0xac00340498056 0x19c020402b8072) (w 0xfc03c81390042 0x8b426885050546 0x83c20483ad0a2a 0x340e180630002)) (q (w 0x8603180010a2a 0x12201fc3bf035d 0x2401c80070042 0x11433840218056) (w 0x13fa015c039000e 0xac00a8001024e 0x18c00080070042 0x3f401e40158012))) (q (q (w 0xa040818003004a 0x3ec10d85f28043 0x407d80310002 0x1c0048063002a) (w 0x960ac8514802b 0x8e011870b03dd 0x8c0e180870049 0x2400381750072)) (q (w 0xb3a003c02b002a 0x70c03981030026 0xf9c03b800f0336 0x54003800902ce) (w 0x2601381c2800f 0x3e006804b0a29 0xa1402140138012 0xeb419b80e2802b))))) (q (q (q (q (w 0x7fc01f4023860e 0x78401b802300e2 0x31c01c80a1013e 0x41c00380190186) (w 0x4c2f982a30b96 0x4e004800d0c22 0xa8c063828501a5 0x342f980130047)) (q (w 0x3aa006c0070012 0xa9c13781e10222 0x30c06d870b0556 0x1aa009c007018e) (w 0x18415380110562 0x31c11e809901e2 0x4c11080db000e 0x1c06380c3003e))) (q (q (w 0x454283400d801a 0x1c10c84fb0a16 0x4601c83b70386 0x72009c219000d) (w 0x12cc30f80a30752 0x3a42308775051e 0x142c31a81d50172 0xa9400984fb0a0a)) (q (w 0xe40a583b70022 0x86410740118386 0x4600680070022 0x70c01c80930019) (w 0x118430f80ec8027 0x154c2f4808303ee 0xe400680110026 0x4542e540118386)))) (q (q (q (w 0x8c2f940138072 0x179c1db8013003b 0x70c00885510c22 0x4600680070072) (w 0x172c01780bf0449 0xe430883b70286 0x15441058515003a 0x1c0088019041a)) (q (w 0x1c2c0264011801a 0x1c00880c701b6 0x36c08985148027 0x6405d82208033) (w 0x440098007018e 0xf6c07f82008027 0xa8400b82f5096a 0x6c01d4017873a))) (q (q (w 0x1d4c17b82750402 0x83400b821f054e 0x39c052818500e2 0x3400880db0026) (w 0x1fa006c007018e 0x22008c145075a 0x70a009c007041a 0x462a880390022)) (q (w 0x5e003820b0a29 0xa8c06a80150b95 0xfb426484970be6 0x1d742f3807d0676) (w 0x4400b80070072 0x3400986110bce 0x5a401682aa801b 0x17cc14982990546))))))) (q (q (q (q (w 0x70a00ac0bb0023 0x145400380270416 0x3400980150026 0x4e081817a801b) (w 0x3400382090011 0x1a406e8334801b 0x5614c82d700de 0x1c006827b0571)) (q (w 0x3604a8007819e 0x1a00bc15f000d 0x4bc003401980be 0x760d580068037) (w 0x1a00fc029000d 0x14003402382d6 0x960b08006800b 0x1a013c033000d))) (q (q (w 0x81c0034029814e 0x4400e8124800f 0x9400c800a8023 0x382005c2d702ba) (w 0x40c00580fd002a 0x4400f823d0026 0x4600b80228017 0x21411980b7032d)) (q (w 0x1b4003800501b2 0x79c00f83e1012e 0x8e40f081a6800b 0x664236800d006a) (w 0xb6c18180290362 0x28404f80b50be6 0x41c00d809b011e 0x7c081872f0006)))) (q (q (q (w 0x1e004820b0012 0x75c002805d0271 0x1024004800f076a 0x16b400085150c22) (w 0x1600585e7000e 0x3627880790385 0x13ac1e882550139 0x4423b84290aa2)) (q (w 0x2a40ef84cd0996 0x3400783b503ae 0x408180050676 0x16b4204800b0bce) (w 0x84002c611000e 0xb4c09182ac800f 0x41c00180470136 0x1454003821d0206))) (q (w 0x6d409f85ad0002 0x2c2f380050182 0x2c01380088003 0x2) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1.H3 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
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
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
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
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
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
  intro h27 h28 h30 h48 h52 h56 h58 h59 h63 h92 h109 h120 h122 h123 h125 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u102 := (R u109 (R u101 Z1891 101) 109)
  have u103 := (R u109 (R u101 Z1895 101) 109)
  have u97 := (R u109 (R u101 Z1898 101) 109)
  have u117 := (R u109 (R u101 Z1901 101) 109)
  have u45 := (R u109 Z2276 109)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u60 := (R u59 (R u57 (R u27 Z3003 27) 57) 59)
  have u51 := (R u59 (R u57 (R u27 Z3014 27) 57) 59)
  have u43 := (R u59 (R u57 (R u27 Z3015 27) 57) 59)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2374571 := ⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z1339 u122 122),(R (R (R Z3259 u123 123) u125 125) u128 128),(R (R Z4152 u48 48) u63 63)⟩,⟨Z455,(R u37 (R u1 Z1672 1) 37),Z3656,Z455⟩,⟨(R u71 Z745 71),(R Z2221 u123 123),Z3944,(R u71 Z745 71)⟩,⟨(R u92 Z998 92),Z2626,Z4028,(R u92 Z998 92)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u92 (R Z1444 u91 91) 92),Z3352,(R u7 (R u1 Z100 1) 7)⟩,⟨Z483,(R (R Z1813 u97 97) u103 103),Z3776,Z483⟩,⟨Z800,Z2266,Z3965,Z800⟩,⟨(R Z1102 u30 30),(R u37 Z2716 37),Z4067,(R Z1102 u30 30)⟩⟩,⟨⟨(R u7 Z315 7),Z1537,Z3458,(R u7 Z315 7)⟩,⟨(R Z569 u28 28),(R u37 Z1912 37),Z3868,(R Z569 u28 28)⟩,⟨Z876,(R u109 Z2358 109),Z3985,Z876⟩,⟨(R u71 Z1169 71),(R (R (R Z2802 u102 102) u117 117) u120 120),Z4105,(R u71 Z1169 71)⟩⟩,⟨⟨(R u71 Z369 71),Z1583,Z3568,(R u71 Z369 71)⟩,⟨(R Z675 u30 30),Z2117,Z3908,(R Z675 u30 30)⟩,⟨Z906,(R Z2485 u128 128),Z4006,Z906⟩,⟨Z1210,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R Z4133 u48 48),Z1210⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u92 Z1431 92),(R u56 Z3279 56),(R Z4157 u63 63)⟩,⟨Z467,Z1727,Z3665,Z467⟩,⟨Z761,Z2250,Z3949,Z761⟩,⟨Z1028,(R Z2644 u123 123),Z4050,Z1028⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z1470 u25 25) u30 30) u61 61),Z3385,(R u71 (R u65 Z127 65) 71)⟩,⟨Z487,(R Z1842 u52 52),Z3783,Z487⟩,⟨Z805,(R u109 (R u101 Z2304 101) 109),Z3971,Z805⟩,⟨Z1124,Z2760,(R Z4072 u48 48),Z1124⟩⟩,⟨⟨(R u71 Z321 71),Z1541,Z3510,(R u71 Z321 71)⟩,⟨Z573,(R u37 (R u7 Z1974 7) 37),Z3876,Z573⟩,⟨Z881,(R u109 Z2365 109),(R Z3991 u43 43),Z881⟩,⟨(R u71 Z1175 71),Z2850,(R Z4109 u51 51),(R u71 Z1175 71)⟩⟩,⟨⟨(R u65 Z418 65),Z1595,Z3589,(R u65 Z418 65)⟩,⟨Z701,(R (R Z2141 u41 41) u58 58),(R Z3923 u43 43),Z701⟩,⟨Z917,(R u121 Z2523 121),Z4011,Z917⟩,⟨(R u121 Z1270 121),(R (R (R Z3180 u30 30) u58 58) u61 61),Z4138,(R u121 Z1270 121)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R u92 Z1435 92),Z3322,(R Z4165 u60 60)⟩,⟨Z473,Z1734,Z3689,Z473⟩,⟨Z775,Z2256,Z3954,Z775⟩,⟨Z1051,Z2681,Z4056,Z1051⟩⟩,⟨⟨Z163,(R Z1497 u125 125),Z3427,Z163⟩,⟨(R Z515 u43 43),Z1857,Z3827,(R Z515 u43 43)⟩,⟨(R u65 Z851 65),(R u109 (R u101 Z2317 101) 109),(R Z3975 u51 51),(R u65 Z851 65)⟩,⟨Z1129,(R u56 Z2766 56),(R Z4078 u63 63),Z1129⟩⟩,⟨⟨(R u7 Z336 7),Z1545,Z3524,(R u7 Z336 7)⟩,⟨Z602,Z2055,Z3895,Z602⟩,⟨Z894,Z2374,(R Z3996 u60 60),Z894⟩,⟨(R u56 Z1191 56),(R u56 (R Z2881 u52 52) 56),Z4114,(R u56 Z1191 56)⟩⟩,⟨⟨Z440,(R (R Z1627 u28 28) u30 30),Z3615,Z440⟩,⟨(R u7 Z707 7),(R Z2166 u122 122),(R Z3933 u60 60),(R u7 Z707 7)⟩,⟨Z956,(R (R (R Z2563 u49 49) u52 52) u58 58),(R Z4016 u63 63),Z956⟩,⟨Z1288,Z3204,(R (R Z4142 u43 43) u51 51),Z1288⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u92 Z1439 92),Z3335,(R u65 Z70 65)⟩,⟨Z479,(R (R Z1761 u97 97) u102 102),Z3712,Z479⟩,⟨Z794,Z2261,(R Z3959 u63 63),Z794⟩,⟨(R (R Z1075 u69 69) u117 117),Z2689,(R Z4060 u51 51),(R (R Z1075 u69 69) u117 117)⟩⟩,⟨⟨Z290,Z1533,Z3437,Z290⟩,⟨(R Z545 u91 91),(R u37 Z1906 37),Z3832,(R Z545 u91 91)⟩,⟨Z868,Z2346,Z3980,Z868⟩,⟨(R u7 Z1146 7),Z2772,Z4091,(R u7 Z1146 7)⟩⟩,⟨⟨(R u7 Z343 7),Z1556,Z3534,(R u7 Z343 7)⟩,⟨Z631,(R u121 Z2100 121),Z3900,Z631⟩,⟨Z902,Z2414,Z4001,Z902⟩,⟨Z1199,(R u56 (R Z2885 u52 52) 56),(R Z4126 u60 60),Z1199⟩⟩,⟨⟨Z450,(R (R Z1632 u28 28) u30 30),Z3620,Z450⟩,⟨(R u71 Z736 71),Z2201,Z3939,(R u71 Z736 71)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z2589 u122 122),Z4023,(R (R Z992 u28 28) u52 52)⟩,⟨(R (R (R Z1313 u25 25) u30 30) u58 58),(R (R Z3208 u125 125) u128 128),(R Z4147 u48 48),(R (R (R Z1313 u25 25) u30 30) u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u27 Z1358 27),(R (R (R Z3260 u123 123) u125 125) u128 128),(R Z4153 u51 51)⟩,⟨Z456,Z1712,Z3658,Z456⟩,⟨(R u71 Z748 71),(R Z2222 u123 123),Z3945,(R u71 Z748 71)⟩,⟨(R u92 Z1014 92),Z2627,(R Z4031 u60 60),(R u92 Z1014 92)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u92 (R Z1445 u91 91) 92),Z3372,(R u7 (R u1 Z101 1) 7)⟩,⟨Z484,(R (R Z1814 u97 97) u103 103),Z3778,Z484⟩,⟨Z802,Z2267,Z3966,Z802⟩,⟨Z1105,Z2753,Z4068,Z1105⟩⟩,⟨⟨(R u7 Z316 7),Z1538,Z3469,(R u7 Z316 7)⟩,⟨(R Z570 u28 28),(R u37 Z1913 37),Z3873,(R Z570 u28 28)⟩,⟨Z877,(R u109 Z2359 109),Z3987,Z877⟩,⟨(R u71 Z1171 71),(R (R (R Z2803 u102 102) u117 117) u120 120),(R Z4106 u43 43),(R u71 Z1171 71)⟩⟩,⟨⟨(R u1 Z398 1),Z1588,Z3569,(R u1 Z398 1)⟩,⟨Z690,Z2130,Z3910,Z690⟩,⟨Z907,(R Z2486 u128 128),Z4008,Z907⟩,⟨Z1222,(R u92 Z3098 92),Z4134,Z1222⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u92 Z1432 92),Z3318,(R (R Z4159 u51 51) u60 60)⟩,⟨Z469,Z1728,Z3666,Z469⟩,⟨Z764,Z2252,Z3951,Z764⟩,⟨Z1032,Z2675,Z4051,Z1032⟩⟩,⟨⟨Z155,Z1476,Z3386,Z155⟩,⟨Z493,(R Z1843 u52 52),Z3820,Z493⟩,⟨Z809,(R u109 (R u101 Z2307 101) 109),(R Z3972 u43 43),Z809⟩,⟨Z1126,Z2762,Z4073,Z1126⟩⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u103 103),Z1542,Z3512,(R (R u71 (R Z333 u69 69) 71) u103 103)⟩,⟨(R u92 Z575 92),Z2011,Z3877,(R u92 Z575 92)⟩,⟨Z882,Z2367,(R Z3992 u48 48),Z882⟩,⟨Z1182,(R (R (R Z2855 u103 103) u117 117) u120 120),(R Z4111 u60 60),Z1182⟩⟩,⟨⟨(R u65 Z424 65),(R Z1600 u91 91),Z3610,(R u65 Z424 65)⟩,⟨Z703,(R (R Z2142 u41 41) u58 58),(R Z3924 u43 43),Z703⟩,⟨(R u27 Z919 27),(R u121 Z2529 121),(R Z4012 u51 51),(R u27 Z919 27)⟩,⟨(R u121 Z1271 121),(R (R (R Z3181 u30 30) u58 58) u61 61),(R Z4139 u63 63),(R u121 Z1271 121)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u92 Z1436 92),Z3324,(R (R Z4166 u60 60) u63 63)⟩,⟨Z476,Z1752,Z3691,Z476⟩,⟨(R Z780 u48 48),Z2257,(R Z3955 u51 51),(R Z780 u48 48)⟩,⟨Z1054,Z2682,(R Z4057 u43 43),Z1054⟩⟩,⟨⟨(R Z269 u5 5),(R Z1498 u125 125),Z3433,(R Z269 u5 5)⟩,⟨Z526,(R u37 Z1873 37),Z3828,Z526⟩,⟨(R u65 Z854 65),(R u109 (R u101 Z2320 101) 109),(R Z3977 u60 60),(R u65 Z854 65)⟩,⟨(R u7 Z1132 7),(R u56 Z2767 56),Z4085,(R u7 Z1132 7)⟩⟩,⟨⟨(R u7 Z339 7),Z1546,Z3528,(R u7 Z339 7)⟩,⟨Z605,(R (R (R Z2060 u102 102) u103 103) u120 120),Z3896,Z605⟩,⟨Z895,(R u109 Z2409 109),Z3997,Z895⟩,⟨Z1193,(R u56 (R Z2882 u52 52) 56),(R Z4116 u43 43),Z1193⟩⟩,⟨⟨Z443,(R (R Z1628 u28 28) u30 30),Z3616,Z443⟩,⟨(R u7 Z713 7),(R Z2167 u122 122),(R Z3934 u60 60),(R u7 Z713 7)⟩,⟨(R Z964 u91 91),(R (R (R Z2565 u49 49) u52 52) u58 58),Z4018,(R Z964 u91 91)⟩,⟨(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R (R (R Z3205 u122 122) u125 125) u128 128),(R (R Z4144 u43 43) u60 60),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u92 Z1440 92),Z3337,(R u65 Z71 65)⟩,⟨Z480,Z1765,Z3713,Z480⟩,⟨Z795,Z2262,Z3960,Z795⟩,⟨Z1076,Z2693,(R Z4062 u60 60),Z1076⟩⟩,⟨⟨(R (R Z296 u69 69) u102 102),Z1534,Z3439,(R (R Z296 u69 69) u102 102)⟩,⟨Z546,(R u37 Z1907 37),Z3854,Z546⟩,⟨Z869,Z2348,Z3981,Z869⟩,⟨(R u7 Z1148 7),Z2773,(R Z4097 u60 60),(R u7 Z1148 7)⟩⟩,⟨⟨(R u71 Z362 71),(R u27 Z1558 27),Z3563,(R u71 Z362 71)⟩,⟨(R u109 Z635 109),(R u121 (R u109 Z2102 109) 121),Z3901,(R u109 Z635 109)⟩,⟨Z903,(R u109 Z2420 109),Z4002,Z903⟩,⟨(R u56 Z1200 56),(R u121 Z2942 121),Z4128,(R u56 Z1200 56)⟩⟩,⟨⟨Z452,(R u92 Z1633 92),Z3635,Z452⟩,⟨(R u71 Z739 71),(R Z2217 u123 123),Z3940,(R u71 Z739 71)⟩,⟨(R (R Z994 u28 28) u52 52),(R Z2591 u122 122),Z4025,(R (R Z994 u28 28) u52 52)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z3209 u122 122) u125 125),(R (R Z4148 u48 48) u51 51),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u59 (R u27 Z1361 27) 59),(R (R Z3262 u123 123) u128 128),(R Z4155 u60 60)⟩,⟨Z459,Z1723,Z3661,Z459⟩,⟨(R u71 Z749 71),Z2223,Z3946,(R u71 Z749 71)⟩,⟨Z1023,(R Z2641 u123 123),Z4032,Z1023⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1447,Z3382,(R u71 (R u65 Z125 65) 71)⟩,⟨Z485,Z1818,Z3780,Z485⟩,⟨Z803,Z2268,Z3968,Z803⟩,⟨Z1109,(R u56 Z2754 56),Z4070,Z1109⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1539,Z3472,(R u7 (R Z317 u5 5) 7)⟩,⟨(R Z571 u28 28),(R u37 (R u7 Z1962 7) 37),Z3874,(R Z571 u28 28)⟩,⟨Z879,(R u109 Z2361 109),Z3988,Z879⟩,⟨(R u71 Z1172 71),Z2806,(R Z4107 u48 48),(R u71 Z1172 71)⟩⟩,⟨⟨(R (R Z410 u25 25) u41 41),Z1589,Z3570,(R (R Z410 u25 25) u41 41)⟩,⟨Z696,(R (R Z2138 u41 41) u58 58),Z3913,Z696⟩,⟨Z908,(R Z2487 u128 128),(R Z4009 u43 43),Z908⟩,⟨(R Z1233 u120 120),(R (R (R Z3099 u122 122) u123 123) u128 128),(R Z4135 u51 51),(R Z1233 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u92 Z1433 92),Z3319,(R Z4160 u51 51)⟩,⟨Z470,Z1729,Z3668,Z470⟩,⟨Z770,Z2254,(R Z3952 u43 43),Z770⟩,⟨Z1038,Z2676,Z4053,Z1038⟩⟩,⟨⟨Z158,(R Z1495 u125 125),Z3388,Z158⟩,⟨(R u27 Z496 27),(R Z1844 u52 52),Z3823,(R u27 Z496 27)⟩,⟨(R u1 Z814 1),(R u109 (R u101 Z2311 101) 109),(R Z3973 u48 48),(R u1 Z814 1)⟩,⟨Z1127,(R u56 Z2764 56),(R Z4076 u60 60),Z1127⟩⟩,⟨⟨Z334,Z1543,Z3515,Z334⟩,⟨Z594,(R u56 Z2030 56),Z3879,Z594⟩,⟨Z884,Z2368,Z3993,Z884⟩,⟨Z1187,(R u56 Z2874 56),Z4112,Z1187⟩⟩,⟨⟨(R u65 Z430 65),Z1606,Z3613,(R u65 Z430 65)⟩,⟨Z704,Z2145,(R Z3925 u48 48),Z704⟩,⟨(R u27 Z922 27),Z2541,(R Z4014 u60 60),(R u27 Z922 27)⟩,⟨(R u121 Z1279 121),(R (R (R Z3183 u30 30) u58 58) u61 61),(R (R Z4140 u43 43) u48 48),(R u121 Z1279 121)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u92 Z1437 92),Z3327,(R Z4167 u63 63)⟩,⟨Z477,Z1758,Z3708,Z477⟩,⟨Z788,Z2259,(R Z3957 u60 60),Z788⟩,⟨Z1060,Z2687,(R Z4058 u48 48),Z1060⟩⟩,⟨⟨Z285,Z1531,Z3434,Z285⟩,⟨(R Z540 u91 91),(R u37 Z1880 37),Z3829,(R Z540 u91 91)⟩,⟨Z859,(R (R u109 Z2325 109) u125 125),Z3978,Z859⟩,⟨(R u7 Z1137 7),(R u56 Z2768 56),(R Z4087 u43 43),(R u7 Z1137 7)⟩⟩,⟨⟨(R u7 Z341 7),Z1553,Z3530,(R u7 Z341 7)⟩,⟨(R (R Z621 u5 5) u45 45),(R u121 Z2093 121),Z3897,(R (R Z621 u5 5) u45 45)⟩,⟨Z899,(R u109 Z2411 109),(R Z3998 u63 63),Z899⟩,⟨(R u56 Z1195 56),(R u56 Z2883 56),(R Z4118 u48 48),(R u56 Z1195 56)⟩⟩,⟨⟨Z444,(R (R Z1629 u28 28) u30 30),Z3617,Z444⟩,⟨(R u7 Z716 7),(R Z2168 u122 122),(R Z3937 u63 63),(R u7 Z716 7)⟩,⟨Z970,(R (R Z2567 u52 52) u58 58),Z4019,Z970⟩,⟨(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R (R (R Z3206 u122 122) u125 125) u128 128),(R Z4145 u43 43),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u92 (R Z1441 u91 91) 92),Z3339,(R u7 (R u1 Z89 1) 7)⟩,⟨Z481,(R (R Z1791 u43 43) u51 51),Z3756,Z481⟩,⟨Z797,Z2263,Z3961,Z797⟩,⟨(R Z1098 u30 30),(R Z2699 u120 120),Z4063,(R Z1098 u30 30)⟩⟩,⟨⟨(R u7 Z305 7),Z1535,Z3449,(R u7 Z305 7)⟩,⟨Z557,(R u37 Z1909 37),Z3861,Z557⟩,⟨Z873,Z2349,Z3983,Z873⟩,⟨(R u7 Z1149 7),Z2797,(R Z4101 u63 63),(R u7 Z1149 7)⟩⟩,⟨⟨(R u71 Z363 71),(R u27 Z1559 27),Z3564,(R u71 Z363 71)⟩,⟨(R Z646 u69 69),(R u121 Z2106 121),Z3904,(R Z646 u69 69)⟩,⟨Z904,(R Z2482 u128 128),Z4003,Z904⟩,⟨(R u56 Z1201 56),(R u121 Z2943 121),(R Z4130 u63 63),(R u56 Z1201 56)⟩⟩,⟨⟨Z453,(R Z1656 u128 128),Z3645,Z453⟩,⟨(R u71 Z740 71),(R Z2219 u123 123),Z3941,(R u71 Z740 71)⟩,⟨(R (R Z995 u28 28) u52 52),(R Z2592 u122 122),(R Z4026 u43 43),(R (R Z995 u28 28) u52 52)⟩,⟨(R u92 Z1326 92),Z3257,(R (R Z4150 u48 48) u60 60),(R u92 Z1326 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R u27 (R Z1362 u25 25) 27) u28 28),(R (R Z3263 u123 123) u125 125),Z4156⟩,⟨Z460,Z1726,Z3663,Z460⟩,⟨Z758,Z2238,Z3948,Z758⟩,⟨Z1025,(R Z2642 u123 123),(R Z4033 u63 63),Z1025⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z1469 u25 25) u30 30) u61 61),Z3384,(R u71 (R u65 Z126 65) 71)⟩,⟨Z486,(R Z1841 u52 52),Z3782,Z486⟩,⟨Z804,Z2269,Z3969,Z804⟩,⟨Z1123,(R u56 Z2755 56),(R Z4071 u43 43),Z1123⟩⟩,⟨⟨(R u71 Z320 71),Z1540,Z3509,(R u71 Z320 71)⟩,⟨(R Z572 u28 28),(R u37 (R u7 Z1971 7) 37),Z3875,(R Z572 u28 28)⟩,⟨Z880,(R u109 Z2362 109),Z3990,Z880⟩,⟨(R u71 Z1174 71),(R (R Z2832 u51 51) u63 63),Z4108,(R u71 Z1174 71)⟩⟩,⟨⟨(R u65 Z415 65),Z1594,Z3572,(R u65 Z415 65)⟩,⟨Z699,(R (R Z2140 u41 41) u58 58),Z3921,Z699⟩,⟨Z910,(R u121 Z2516 121),(R Z4010 u48 48),Z910⟩,⟨(R u121 Z1268 121),Z3158,(R Z4137 u60 60),(R u121 Z1268 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u92 Z1434 92),Z3321,(R (R Z4161 u51 51) u63 63)⟩,⟨Z472,Z1732,Z3670,Z472⟩,⟨Z772,Z2255,(R Z3953 u48 48),Z772⟩,⟨(R Z1049 u5 5),Z2677,Z4054,(R Z1049 u5 5)⟩⟩,⟨⟨Z161,(R Z1496 u125 125),Z3401,Z161⟩,⟨(R u27 Z499 27),Z1850,Z3824,(R u27 Z499 27)⟩,⟨(R u65 Z840 65),(R u109 (R u101 Z2313 101) 109),Z3974,(R u65 Z840 65)⟩,⟨Z1128,(R u56 Z2765 56),Z4077,Z1128⟩⟩,⟨⟨(R u7 Z335 7),Z1544,Z3521,(R u7 Z335 7)⟩,⟨Z599,(R Z2033 u48 48),Z3881,Z599⟩,⟨Z892,Z2371,(R Z3994 u51 51),Z892⟩,⟨(R u56 Z1189 56),(R u56 (R Z2880 u52 52) 56),(R Z4113 u63 63),(R u56 Z1189 56)⟩⟩,⟨⟨Z436,Z1614,Z3614,Z436⟩,⟨Z705,(R Z2164 u122 122),(R Z3926 u48 48),Z705⟩,⟨Z947,(R (R (R Z2562 u49 49) u52 52) u58 58),Z4015,Z947⟩,⟨(R u121 Z1280 121),(R (R Z3184 u30 30) u58 58),(R Z4141 u43 43),(R u121 Z1280 121)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u92 Z1438 92),Z3333,(R u65 Z68 65)⟩,⟨Z478,(R (R Z1760 u97 97) u102 102),Z3710,Z478⟩,⟨Z791,Z2260,Z3958,Z791⟩,⟨(R (R Z1072 u69 69) u117 117),Z2688,Z4059,(R (R Z1072 u69 69) u117 117)⟩⟩,⟨⟨Z287,Z1532,Z3436,Z287⟩,⟨(R Z544 u91 91),(R (R u37 (R Z1888 u5 5) 37) u45 45),Z3830,(R Z544 u91 91)⟩,⟨Z864,Z2329,(R Z3979 u63 63),Z864⟩,⟨(R u7 Z1141 7),Z2771,(R Z4089 u48 48),(R u7 Z1141 7)⟩⟩,⟨⟨(R u7 Z342 7),(R u27 Z1554 27),Z3531,(R u7 Z342 7)⟩,⟨Z628,(R u121 (R u109 Z2096 109) 121),Z3899,Z628⟩,⟨Z901,(R u109 Z2412 109),Z3999,Z901⟩,⟨(R u56 Z1197 56),(R u56 (R Z2884 u52 52) 56),Z4120,(R u56 Z1197 56)⟩⟩,⟨⟨Z446,(R Z1631 u28 28),Z3619,Z446⟩,⟨(R u71 Z733 71),(R Z2169 u122 122),(R Z3938 u63 63),(R u71 Z733 71)⟩,⟨(R Z991 u28 28),Z2579,Z4022,(R Z991 u28 28)⟩,⟨(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R (R Z3207 u122 122) u125 125) u128 128),(R (R Z4146 u43 43) u63 63),(R (R (R Z1312 u25 25) u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u92 (R Z1443 u91 91) 92),Z3351,(R u7 (R u1 Z99 1) 7)⟩,⟨Z482,Z1799,Z3763,Z482⟩,⟨Z799,Z2265,Z3964,Z799⟩,⟨(R Z1100 u30 30),(R u37 Z2710 37),(R Z4064 u63 63),(R Z1100 u30 30)⟩⟩,⟨⟨(R u7 Z306 7),Z1536,Z3452,(R u7 Z306 7)⟩,⟨(R Z567 u28 28),(R u37 Z1910 37),Z3866,(R Z567 u28 28)⟩,⟨Z875,(R u109 Z2356 109),Z3984,Z875⟩,⟨(R u71 Z1158 71),(R (R (R Z2800 u102 102) u117 117) u120 120),Z4103,(R u71 Z1158 71)⟩⟩,⟨⟨(R u71 Z364 71),(R Z1577 u63 63),Z3566,(R u71 Z364 71)⟩,⟨Z652,(R u121 (R u109 Z2109 109) 121),Z3907,Z652⟩,⟨Z905,(R Z2484 u128 128),Z4005,Z905⟩,⟨(R u56 Z1202 56),(R u121 Z2944 121),(R Z4132 u43 43),(R u56 Z1202 56)⟩⟩,⟨⟨Z454,(R u37 (R u1 Z1666 1) 37),Z3654,Z454⟩,⟨(R u71 Z742 71),(R Z2220 u123 123),Z3942,(R u71 Z742 71)⟩,⟨(R (R Z996 u28 28) u52 52),Z2621,(R Z4027 u48 48),(R (R Z996 u28 28) u52 52)⟩,⟨(R u92 Z1328 92),(R (R (R Z3258 u123 123) u125 125) u128 128),(R Z4151 u48 48),(R u92 Z1328 92)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
