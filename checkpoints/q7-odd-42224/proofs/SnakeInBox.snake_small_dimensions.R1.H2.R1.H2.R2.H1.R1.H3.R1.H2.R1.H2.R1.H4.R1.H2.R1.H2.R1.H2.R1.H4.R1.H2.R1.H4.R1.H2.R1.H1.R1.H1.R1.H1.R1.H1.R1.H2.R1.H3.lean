import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2226918 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 116561118134336) (lf 286725) (lf 286725)) (lf 31339772698647) (lf 6376087635) (lf 3162383)) (node (node (lf 14161191059) (lf 136353804124246) (lf 14161191059) (lf 14161191059)) (lf 106115691405495) (lf 61029942616103) (lf 3375445)) (node (lf 981886983952621714) (lf 119310502109321) (lf 69826572574827) (lf 3416479)) (node (lf 1400875) (lf 5839167571) (lf 2056315) (lf 105563585773596))) (node (node (node (lf 1368199) (lf 15033983072) (lf 1368199) (lf 1368199)) (lf 35737953558553) (lf 51132995575837) (lf 3227943)) (node (node (lf 14295408787) (lf 139654620758136) (lf 14295408787) (lf 14295408787)) (lf 4362592313) (lf 62129454243941) (lf 3318163)) (node (lf 253975) (lf 1679555) (lf 62129856946257) (lf 12482723847)) (node (lf 4228259887) (lf 12544200348022960848916) (lf 1941725) (lf 12885426220))) (node (node (node (lf 647185) (lf 13422592072) (lf 647185) (lf 647185)) (lf 9224227823600260169882) (lf 69825498701911) (lf 3277113)) (node (lf 118207768879251) (lf 1613893) (lf 16712081641) (lf 3457383)) (node (lf 6510092319) (lf 6241755149) (lf 2056439) (lf 15033491552)) (node (lf 62126769446959) (lf 9076798002144061571270) (lf 2089201) (lf 12214362166))) (node (node (node (lf 139273) (lf 16107823216) (lf 139273) (lf 139273)) (lf 35738356244535) (lf 6913040483) (lf 3211591)) (node (lf 972861642219094152) (lf 98530627489893313900199942) (lf 9224444023324234498218) (lf 3539313)) (node (lf 6644129827) (lf 1712209) (lf 17114783959) (lf 10201096216)) (node (lf 3691405331) (lf 123709622493385) (lf 3195139) (lf 109963645616186)))) (node (node (node (node (lf 13020315782) (lf 126456722931776) (lf 13020315782) (lf 13020315782)) (lf 11437260579666835947558) (lf 14967087323) (lf 3293455)) (node (node (lf 1220629) (lf 131956428636256) (lf 1220629) (lf 1220629)) (lf 106115691372719) (lf 61029808136231) (lf 3490133)) (node (lf 6241361947) (lf 8560262142083443769480) (lf 69826438324327) (lf 3441023)) (node (lf 10994736881380318601250) (lf 102157552558725185994768402) (lf 8255266875) (lf 10469629980))) (node (node (node (lf 40133852274697) (lf 15436636262) (lf 40133852274697) (lf 40133852274697)) (lf 1405189058262908952) (lf 14832853149) (lf 3375405)) (node (lf 14295474325) (lf 12953575613) (lf 62129454243913) (lf 3440993)) (node (lf 6375596055) (lf 1925327) (lf 13577312605488510992464) (lf 1597447)) (node (lf 7449468967) (lf 990910679573217428) (lf 2089087) (lf 647212))) (node (node (node (lf 9961593105864873607174) (lf 139651399532616) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 33539064438813) (lf 69825364418591) (lf 3195197)) (node (lf 100615985488019) (lf 55531042054213) (lf 1925227) (lf 3178861)) (node (lf 6509797393) (lf 15906480325) (lf 2056419) (lf 15436144742)) (node (lf 62126769446929) (lf 9076798002144061472918) (lf 17114734785) (lf 13893025846))) (node (node (node (lf 663569) (lf 17047347326) (lf 663569) (lf 663569)) (lf 35738356211759) (lf 106993846205060452603936802) (lf 3342663)) (node (lf 32437539397651) (lf 7896134315035445444742) (lf 59930565189677) (lf 3473779)) (node (lf 56628540203047) (lf 53331750395921) (lf 16577650871) (lf 13892780056)) (node (lf 1532083) (lf 119311307448473) (lf 3285391) (lf 117660227125306)))) (node (node (node (node (lf 9592613174099549683717) (lf 13422362691) (lf 9592613174099549683717) (lf 9592613174099549683717)) (lf 11437260579116744491030) (lf 9224371956933029675162) (lf 3227927)) (node (node (lf 46730922074117) (lf 16107044964) (lf 46730922074117) (lf 46730922074117)) (lf 140200551866551) (lf 13208364209916567142438) (lf 3490135)) (node (lf 6241361941) (lf 745549) (lf 110621361574202983892762670) (lf 10200743943)) (node (lf 11068316686594672508940) (lf 14698602707) (lf 2056411) (lf 123155772080156))) (node (node (node (lf 13490069641) (lf 16644595832) (lf 13490069641) (lf 13490069641)) (lf 94905178124558541550665754) (lf 14832804045) (lf 3326257)) (node (lf 47830836387863) (lf 565315) (lf 66527500738633) (lf 3375461)) (node (lf 14966579355) (lf 1053962173398220994) (lf 13577312604388730732592) (lf 13422878792)) (node (lf 12819226795) (lf 1761367) (lf 1720444884832075870) (lf 15033172012))) (node (node (node (lf 1302663) (lf 14362992726) (lf 1302663) (lf 1302663)) (lf 12685107357) (lf 140202833862871) (lf 3350935)) (node (lf 7895918115861830975622) (lf 46734412128261) (lf 8255299691) (lf 3285391)) (node (lf 6510092313) (lf 663631) (lf 1859763) (lf 16644104312)) (node (lf 12953460911) (lf 136903762043093) (lf 1974497) (lf 12214632502))) (node (node (node (lf 1204243) (lf 126458065109076) (lf 1204243) (lf 1204243)) (lf 69823350956063) (lf 13134568226422340206660) (lf 3195211)) (node (lf 87421711769747) (lf 44535120453701) (lf 59930162339885) (lf 3408249)) (node (lf 15503646887) (lf 62128917192721) (lf 206716307046456) (lf 10201366552)) (node (lf 12550824083) (lf 136904298930329) (lf 3449251) (lf 131953878499386)))) (node (node (node (node (lf 319495) (lf 14228676692) (lf 319495) (lf 319495)) (lf 1107989974220161174) (lf 51133398294557) (lf 3178785)) (node (node (lf 10268876947) (lf 136354877866086) (lf 10268876947) (lf 10268876947)) (lf 9371810785588483047582) (lf 9076843046387410583718) (lf 3195229)) (node (lf 846763051944411276) (lf 745539) (lf 140203773485287) (lf 360455)) (node (lf 11068532865974057410572) (lf 46734814781461) (lf 16846250171) (lf 136349911810076))) (node (node (node (lf 24740957888517) (lf 13893173320) (lf 24740957888517) (lf 24740957888517)) (lf 9224227824150620029098) (lf 8265136760400524181660) (lf 3473719)) (node (lf 84022336846697872777953286) (lf 1614019) (lf 16175145191) (lf 3506533)) (node (lf 4362330141) (lf 7315529805) (lf 811091) (lf 14228185172)) (node (lf 8781505959783715651750) (lf 1540282755446358038) (lf 17114783935) (lf 16643981356))) (node (node (node (lf 1695919) (lf 1695844) (lf 1695919) (lf 1695919)) (lf 1581245) (lf 53332690051153) (lf 3522881)) (node (lf 84122774184073) (lf 112163609419970) (lf 15906726059) (lf 3408241)) (node (lf 2886000675) (lf 1712335) (lf 16712130791) (lf 10200907800)) (node (lf 16174686353) (lf 123709622509721) (lf 16712081601) (lf 139650191573046))) (node (node (node (lf 3422740499) (lf 123159664394326) (lf 3422740499) (lf 3422740499)) (lf 69823216705567) (lf 1603340847951945796) (lf 3457357)) (node (lf 102815008776339) (lf 12101532526851584983048) (lf 16175177933) (lf 3506553)) (node (lf 1368201) (lf 101553901350691461298454544) (lf 16712130793) (lf 139648178307096)) (node (lf 1499191) (lf 9150593986187708924056) (lf 3178761) (lf 13087801408))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 117660629778496) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 34638307680279) (lf 8255168603) (lf 3211535)) (node (node (lf 10403111059) (lf 139652339056726) (lf 10403111059) (lf 10403111059)) (lf 106115691405487) (lf 57731273252903) (lf 3391829)) (node (lf 1286173) (lf 7969930299079227113608) (lf 69826572574823) (lf 3359103)) (node (lf 32438747504683) (lf 6107603027) (lf 8523833451) (lf 10469531676))) (node (node (node (lf 1630343) (lf 819267) (lf 1630343) (lf 1630343)) (lf 66524816023607) (lf 12839366271999406604316) (lf 3309863)) (node (lf 10537345173) (lf 4362592305) (lf 66527500755045) (lf 3342687)) (node (lf 516127) (lf 1794253) (lf 62129856913457) (lf 12483354682)) (node (lf 7449485359) (lf 1531274456545656852) (lf 1941693) (lf 548908))) (node (node (node (lf 385055) (lf 126457259802696) (lf 385055) (lf 385055)) (lf 1548349) (lf 53332690001951) (lf 3359035)) (node (lf 100615985504407) (lf 46734412161093) (lf 16175145161) (lf 3506535)) (node (lf 4362313753) (lf 100344827939109294114897932) (lf 2023651) (lf 819207)) (node (lf 35737416605713) (lf 8191327264458147414166) (lf 2089185) (lf 13087719478))) (node (node (node (lf 3288473609) (lf 16643981391) (lf 3288473609) (lf 3288473609)) (lf 35738356244527) (lf 7181475939) (lf 3227975)) (node (lf 118757524684936) (lf 98531217785703672605851654) (lf 1941613) (lf 3359091)) (node (lf 10699552943005631823907) (lf 53331750395977) (lf 17114783927) (lf 13087473688)) (node (lf 3959840803) (lf 136904298930389) (lf 3227907) (lf 12482895930)))) (node (node (node (node (lf 872488965) (lf 131954281152576) (lf 872488965) (lf 872488965)) (lf 11437260579666835947542) (lf 14832853147) (lf 3326223)) (node (node (lf 46730922074131) (lf 136354475212896) (lf 46730922074131) (lf 46730922074131)) (lf 106115691372703) (lf 13208364209916567371846) (lf 3359063)) (node (lf 51129237069845) (lf 8560262142083443753096) (lf 69826438291503) (lf 3473791)) (node (lf 15704899755) (lf 14430150867) (lf 8255135803) (lf 13892812828))) (node (node (node (lf 9739988966106397196292) (lf 16107044931) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 1405189058732695576) (lf 15101305045) (lf 3522861)) (node (lf 1237015) (lf 12953575601) (lf 66527500755017) (lf 3490145)) (node (lf 6375858207) (lf 1794243) (lf 13577312605488510992432) (lf 1105987)) (node (lf 7449600047) (lf 972894631594852500) (lf 69827243663455) (lf 1695788))) (node (node (node (lf 1187975) (lf 14227767375) (lf 1187975) (lf 1187975)) (lf 35738221912093) (lf 105784551419033653416149022) (lf 3277117)) (node (lf 118209782145171) (lf 46734143692805) (lf 7449976939) (lf 3195245)) (node (lf 6510092317) (lf 13758931085) (lf 2056403) (lf 16107044871)) (node (lf 11215908654132681342992) (lf 9076798001593970114710) (lf 2040049) (lf 116560447045686))) (node (node (node (lf 5436219409) (lf 117661971955796) (lf 5436219409) (lf 5436219409)) (lf 35738356211743) (lf 15772475619) (lf 3457353)) (node (lf 50031738724379) (lf 8486430125394151096454) (lf 62129722662989) (lf 3506547)) (node (lf 10846928735012479320070) (lf 62128917192777) (lf 9372063017957162926262) (lf 116558433779736)) (node (lf 1466515) (lf 136903762026649) (lf 3326211) (lf 123157785346106)))) (node (node (node (node (lf 1105927) (lf 13423370312) (lf 1105927) (lf 1105927)) (lf 105015642742935) (lf 1810525) (lf 3277079)) (node (node (lf 46731190509573) (lf 16643981412) (lf 46731190509573) (lf 46731190509573)) (lf 140200551833775) (lf 9076870068535266394310) (lf 3539287)) (node (lf 6241624093) (lf 876621) (lf 132507192090855) (lf 10201653272)) (node (lf 11068532865974057410602) (lf 14430134419) (lf 2056379) (lf 10469802012))) (node (node (node (lf 13490135177) (lf 17046683715) (lf 13490135177) (lf 13490135177)) (lf 94905178115550791936065562) (lf 121510330736797) (lf 3359031)) (node (lf 47832447000599) (lf 581699) (lf 66528037642313) (lf 3391845)) (node (lf 12819095703) (lf 1679437) (lf 1007715) (lf 1105999)) (node (lf 16040452267) (lf 47834326425623) (lf 1720444884832075838) (lf 819244))) (node (node (node (lf 1433735) (lf 15033172047) (lf 1433735) (lf 1433735)) (lf 1548475) (lf 8265145767599913156766) (lf 3375425)) (node (lf 1253401) (lf 55531042021381) (lf 7449960491) (lf 3309935)) (node (lf 6510092305) (lf 647239) (lf 1728691) (lf 17046683655)) (node (lf 16174686383) (lf 119311441764505) (lf 1974465) (lf 126456051843126))) (node (node (node (lf 1543675923) (lf 131955623329876) (lf 1543675923) (lf 1543675923)) (lf 34638576148511) (lf 1603340847951945826) (lf 3244363)) (node (lf 102815008792731) (lf 57729796874311) (lf 13429734148749317144652) (lf 3424633)) (node (lf 127005875364007) (lf 101553310987325458780586000) (lf 25233924152) (lf 126454038577176)) (node (lf 1548467) (lf 136903761928345) (lf 3514795) (lf 136351925076026)))) (node (node (node (node (lf 581639) (lf 14362001475) (lf 581639) (lf 581639)) (lf 1107986125593821334) (lf 53332555767885) (lf 3277089)) (node (node (lf 117108257235091) (lf 139653412798566) (lf 117108257235091) (lf 117108257235091)) (lf 9371806279240076607646) (lf 9076870068535266164902) (lf 3277149)) (node (lf 990895282651873428) (lf 876635) (lf 9372026984762365821102) (lf 1105964)) (node (lf 1433647) (lf 1531274456545771588) (lf 16846119099) (lf 139648446742556))) (node (node (node (lf 9887797112474236461060) (lf 116561655005256) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 9224227824150620029082) (lf 1826911) (lf 3506487)) (node (lf 84023517438318590189256710) (lf 1630403) (lf 136904835915977) (lf 3359079)) (node (lf 6509813789) (lf 6241755205) (lf 811059) (lf 14362001415)) (node (lf 1450033) (lf 1540278906820018198) (lf 17114718399) (lf 17046683692))) (node (node (node (lf 927837191354318982) (lf 15435874383) (lf 927837191354318982) (lf 927837191354318982)) (lf 12953559197) (lf 6510338141) (lf 3547567)) (node (lf 119307280507017) (lf 116561924366530) (lf 16040943843) (lf 3441009)) (node (lf 3422871587) (lf 1695943) (lf 16712130775) (lf 100065759117336)) (node (lf 1466419) (lf 136903762043081) (lf 16711950529) (lf 105565599039546))) (node (node (node (lf 10134659219) (lf 14362116182) (lf 10134659219) (lf 10134659219)) (lf 69823216672815) (lf 1892455) (lf 3178833)) (node (lf 120409073868947) (lf 12101532530700077023240) (lf 131957302051020) (lf 3539321)) (node (lf 1450121) (lf 132506252353737) (lf 16712130777) (lf 10469343260)) (node (lf 31339772796951) (lf 6376104027) (lf 3211529) (lf 109964048269376))))) (node (node (node (node (node (lf 1204359) (lf 123158187999296) (lf 1204359) (lf 1204359)) (lf 30239992635415) (lf 6376087579) (lf 3244303)) (node (node (lf 14161240211) (lf 15033204832) (lf 14161240211) (lf 14161240211)) (lf 106115691405471) (lf 61029808365639) (lf 3424597)) (node (lf 1946378261) (lf 8560226109437932765320) (lf 62129856897071) (lf 3383707)) (node (lf 32438613270563) (lf 5704933395) (lf 8523833435) (lf 13087506460))) (node (node (node (lf 1122313) (lf 1597540) (lf 1122313) (lf 1122313)) (lf 66524279136281) (lf 12839352759550854397980) (lf 3195179)) (node (lf 117108525703317) (lf 4362575921) (lf 57731273498697) (lf 3375457)) (node (lf 778271) (lf 1925325) (lf 62129722695761) (lf 12885426183)) (node (lf 7449468971) (lf 121510599237843) (lf 1810621) (lf 1597484))) (node (node (node (lf 647199) (lf 131954818023496) (lf 647199) (lf 647199)) (lf 35738222026797) (lf 69825498701855) (lf 3391803)) (node (lf 118208171548823) (lf 55530505183301) (lf 16712016073) (lf 3539303)) (node (lf 6509797401) (lf 14027432133) (lf 2023635) (lf 1106020)) (node (lf 62126769446957) (lf 9076798002144061571222) (lf 2089153) (lf 109963377180726))) (node (node (node (lf 5435957257) (lf 16644694136) (lf 5435957257) (lf 5435957257)) (lf 35738356244511) (lf 6778806307) (lf 3260743)) (node (lf 118757524668552) (lf 98531217821735768159698950) (lf 62129722712165) (lf 3391859)) (node (lf 1368103) (lf 62127843418185) (lf 16577781975) (lf 109961363914776)) (node (lf 3959840787) (lf 123709622493337) (lf 3252619) (lf 13893058618)))) (node (node (node (node (lf 1409359877) (lf 136352327729216) (lf 1409359877) (lf 1409359877)) (lf 11437233557518980268054) (lf 14967070875) (lf 3195157)) (node (node (lf 46731190509587) (lf 139653010145376) (lf 46731190509587) (lf 46731190509587)) (lf 140200686117047) (lf 13208364209916567371814) (lf 3408215)) (node (lf 1946329101) (lf 647245) (lf 110620845065368920025317422) (lf 3506559)) (node (lf 15704998059) (lf 14698586323) (lf 2089211) (lf 116558702215196))) (node (node (node (lf 9740205138888510980100) (lf 16107724912) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 1531963) (lf 123709890928797) (lf 3178801)) (node (lf 30238247673875) (lf 106115624304816) (lf 66528037642341) (lf 3514795)) (node (lf 10671579287) (lf 1925315) (lf 13577312605488510795824) (lf 1597575)) (node (lf 12819243183) (lf 990909030104334484) (lf 69827243663423) (lf 14227767340))) (node (node (node (lf 1302673) (lf 14228774996) (lf 1302673) (lf 1302673)) (lf 1423172670715281436) (lf 105785658228184424664121374) (lf 3326269)) (node (lf 118209782210711) (lf 55530236715013) (lf 7315742763) (lf 3211631)) (node (lf 4362280977) (lf 15906611405) (lf 2056371) (lf 16107233392)) (node (lf 11216124826914795126800) (lf 123709622509781) (lf 2040033) (lf 117659958689846))) (node (node (node (lf 14026940553) (lf 123159530176596) (lf 14026940553) (lf 14026940553)) (lf 69823350956087) (lf 128658297348290) (lf 3490121)) (node (lf 10404224882845128286226) (lf 8486466157489704943750) (lf 62129722662957) (lf 3252619)) (node (lf 10847144907794593103878) (lf 53331750363153) (lf 2039929) (lf 117657945423896)) (node (lf 12550856883) (lf 136904298930377) (lf 3350935) (lf 12483067962)))) (node (node (node (node (lf 73735) (lf 1597519) (lf 73735) (lf 73735)) (lf 855784546461073558) (lf 53332555817045) (lf 3522841)) (node (node (lf 10182728842672787832836) (lf 17046683748) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 140200551833759) (lf 9076870068535266394278) (lf 3359067)) (node (lf 51131384569869) (lf 745551) (lf 140203907735783) (lf 10469212167)) (node (lf 11068532859376786292748) (lf 8043744303020015894674) (lf 17114816747) (lf 126454307012636))) (node (node (node (lf 24740152582149) (lf 17047249022) (lf 24740152582149) (lf 24740152582149)) (lf 94905178124557991190806554) (lf 14832803997) (lf 3408183)) (node (lf 47832446984211) (lf 680003) (lf 13282160193960349040712) (lf 3424613)) (node (lf 14966579351) (lf 5436448837) (lf 1007699) (lf 1695879)) (node (lf 12819226791) (lf 52232641372183) (lf 1720444884831944766) (lf 15435874348))) (node (node (node (lf 1433759) (lf 15034081376) (lf 1433759) (lf 1433759)) (lf 12685107357) (lf 9371954918371161129118) (lf 3408193)) (node (lf 1677910037) (lf 97926681079912863791333380) (lf 7181459499) (lf 3342703)) (node (lf 10625612833327407104016) (lf 778319) (lf 1126035161941164210) (lf 17046757502)) (node (lf 12953460881) (lf 123709622509769) (lf 1843393) (lf 131953610063926))) (node (node (node (lf 1812111379) (lf 136353669906516) (lf 1812111379) (lf 1812111379)) (lf 69823216705591) (lf 1603338648727339076) (lf 3260747)) (node (lf 102814874558611) (lf 12101532530700077023300) (lf 13429720636300764741676) (lf 3449251)) (node (lf 1035927981531652230) (lf 101553901283135817486237712) (lf 206716307046456) (lf 131951596797976)) (node (lf 1548437) (lf 9150593986187843240136) (lf 3522821) (lf 139650460008506)))) (node (node (node (node (lf 1122439) (lf 14362894422) (lf 1122439) (lf 1122439)) (lf 1107989974220062870) (lf 53332555767837) (lf 3522851)) (node (node (lf 10537312403) (lf 136355548954736) (lf 10537312403) (lf 10537312403)) (lf 1581121) (lf 9076870067985174806694) (lf 3342685)) (node (lf 990895282651824268) (lf 12175328519692063703106) (lf 1974385) (lf 12214255623)) (node (lf 3288719403) (lf 1531274456545771540) (lf 2056413) (lf 12214255660))) (node (node (node (lf 13691388045) (lf 117661166649416) (lf 13691388045) (lf 13691388045)) (lf 9224227824150619963546) (lf 53332690034775) (lf 3522871)) (node (lf 87421443301523) (lf 1728707) (lf 16712016103) (lf 3408231)) (node (lf 4362330137) (lf 7315497029) (lf 679987) (lf 14362402902)) (node (lf 35737416622125) (lf 1540282755446259734) (lf 9408965512754617893054) (lf 102266795671606))) (node (node (node (lf 1187857) (lf 15436734566) (lf 1187857) (lf 1187857)) (lf 1548445) (lf 1585320401457348688) (lf 3178821)) (node (lf 84122707067016) (lf 1630279) (lf 16040943787) (lf 3457393)) (node (lf 6644097059) (lf 1827023) (lf 16712130743) (lf 102264782405656)) (node (lf 3959873587) (lf 119311441666201) (lf 1144050660901912768) (lf 12482797626))) (node (node (node (lf 10403094675) (lf 126458199326806) (lf 10403094675) (lf 10403094675)) (lf 69823216672799) (lf 57731273482311) (lf 3211601)) (node (lf 981871590655615122) (lf 12101532530700077006856) (lf 1957999) (lf 3187075)) (node (lf 1908873) (lf 8855446076609906966672) (lf 16712016089) (lf 100066027552796)) (node (lf 34638441930791) (lf 6241869907) (lf 3227913) (lf 12885549120))))) (node (node (node (node (node (lf 1597587) (lf 12885721152) (lf 1597587) (lf 1597587)) (lf 34638307581975) (lf 104576584825608357357961242) (lf 3260687)) (node (node (lf 7748434236364146507923) (lf 126458870415456) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 140200686117051) (lf 61029808365607) (lf 3473749)) (node (lf 1946378253) (lf 8560262138234951729288) (lf 69826572574767) (lf 3408255)) (node (lf 58827831877675) (lf 6107619411) (lf 8523833403) (lf 109961632350236))) (node (node (node (lf 40133852209157) (lf 15435874371) (lf 40133852209157) (lf 40133852209157)) (lf 66524816023577) (lf 14832853205) (lf 3309867)) (node (lf 14295441557) (lf 11806208975238779568176) (lf 66528037642343) (lf 3408225)) (node (lf 4228112407) (lf 1794255) (lf 62129454063665) (lf 12886007872)) (node (lf 4228243495) (lf 990910679573217476) (lf 137454792966332) (lf 13422362668))) (node (node (node (lf 647215) (lf 136352864600136) (lf 647215) (lf 647215)) (lf 35738222026781) (lf 69825364451415) (lf 3522875)) (node (lf 118209782161559) (lf 42336097181701) (lf 1117024664621465800) (lf 3228009)) (node (lf 4362313745) (lf 14832738501) (lf 2023603) (lf 15435874311)) (node (lf 62125695672337) (lf 9076770979996205891734) (lf 17114800321) (lf 12214460470))) (node (node (node (lf 401425) (lf 17046683727) (lf 401425) (lf 401425)) (lf 69823350956091) (lf 7181492323) (lf 3293511)) (node (lf 32437673631771) (lf 127008023060679) (lf 62129722712109) (lf 3424627)) (node (lf 56628540137507) (lf 62128917192781) (lf 16577781943) (lf 10201194520)) (node (lf 1499315) (lf 136903762026697) (lf 3260675) (lf 116560715481146)))) (node (node (node (node (lf 4630683653) (lf 139650862661696) (lf 4630683653) (lf 4630683653)) (lf 11437260579666835849238) (lf 14698569883) (lf 3211543)) (node (node (lf 46731190542357) (lf 15435874404) (lf 46731190542357) (lf 46731190542357)) (lf 105015911309487) (lf 13208337187768711561254) (lf 3424599)) (node (lf 4093878293) (lf 630851) (lf 110621361578709332567638062) (lf 3539327)) (node (lf 26941055131661) (lf 14295916691) (lf 2056427) (lf 117658213859356))) (node (node (node (lf 10268844169) (lf 16643981379) (lf 10268844169) (lf 10268844169)) (lf 94905178124558541550665770) (lf 15101304989) (lf 3260721)) (node (lf 30238650343447) (lf 1597507) (lf 62129454227529) (lf 3195235)) (node (lf 12819095707) (lf 1925339) (lf 13577312605488242360368) (lf 13422362631)) (node (lf 11745452199) (lf 990910679573102740) (lf 69826438225983) (lf 14362001452))) (node (node (node (lf 1433745) (lf 14362001487) (lf 1433745) (lf 1433745)) (lf 12953559227) (lf 105785658223678075989245982) (lf 3277119)) (node (lf 6715326495144419672198) (lf 55531042086981) (lf 7449960547) (lf 3244399)) (node (lf 6509764625) (lf 14832738445) (lf 1859795) (lf 16643981319)) (node (lf 11216124835161333678096) (lf 119311441764553) (lf 2040001) (lf 123157516910646))) (node (node (node (lf 14027202705) (lf 14227898452) (lf 14027202705) (lf 14027202705)) (lf 69823350956079) (lf 57731139264581) (lf 3162443)) (node (lf 10404368998033204142098) (lf 1646665) (lf 62129722466349) (lf 3375481)) (node (lf 12282355879) (lf 62127843385361) (lf 25233924200) (lf 123155503644696)) (node (lf 12282388627) (lf 123709622395033) (lf 3416479) (lf 126456320278586)))) (node (node (node (node (lf 188423) (lf 1695939) (lf 188423) (lf 188423)) (lf 1107989974220161190) (lf 53332555816989) (lf 3195163)) (node (node (lf 86321931657363) (lf 131956831289446) (lf 86321931657363) (lf 86321931657363)) (lf 9371810785588751483038) (lf 8781695141208057757862) (lf 3178845)) (node (lf 121506572230805) (lf 876623) (lf 132507192058031) (lf 10470088732)) (node (lf 11068532865973856059404) (lf 1744981) (lf 17114816699) (lf 131951865233436))) (node (node (node (lf 24740957921293) (lf 13422420040) (lf 24740957921293) (lf 24740957921293)) (lf 7010609527555859234970) (lf 14832738461) (lf 3424567)) (node (lf 47832447049751) (lf 811075) (lf 132506789404873) (lf 3457381)) (node (lf 14966841503) (lf 6241787981) (lf 1007667) (lf 14227767303)) (node (lf 16040583343) (lf 1540282755446358086) (lf 1720444884026638398) (lf 16107044908))) (node (node (node (lf 1695903) (lf 819279) (lf 1695903) (lf 1695903)) (lf 12953559197) (lf 1843297) (lf 3440961)) (node (lf 10330428896601853558792) (lf 117111747322053) (lf 15906726115) (lf 3375473)) (node (lf 10625756948515482959888) (lf 909391) (lf 17114800375) (lf 85772107743256)) (node (lf 16174817457) (lf 136904298930391) (lf 16712081633) (lf 136351656640566))) (node (node (node (lf 1812127763) (lf 139652204838996) (lf 1812127763) (lf 1812127763)) (lf 69823216705583) (lf 1603340847750594628) (lf 3342667)) (node (lf 120409073885339) (lf 12101424440460528091144) (lf 16175177963) (lf 3473785)) (node (lf 1450151) (lf 101553901350691461298487312) (lf 206716307046456) (lf 136349643374616)) (node (lf 12617924756) (lf 9150593986187843141784) (lf 3547567) (lf 12885450816)))) (node (node (node (node (lf 1237127) (lf 15033172035) (lf 1237127) (lf 1237127)) (lf 9076653868811560468630) (lf 53332555702301) (lf 3211559)) (node (node (lf 117108525670547) (lf 139654083887216) (lf 117108525670547) (lf 117108525670547)) (lf 4362592317) (lf 1908841) (lf 3277151)) (node (lf 253979) (lf 1695949) (lf 62129856946281) (lf 12214919222)) (node (lf 3288719399) (lf 1531270608053633044) (lf 2056381) (lf 12482723884))) (node (node (node (lf 253969) (lf 123158724870216) (lf 253969) (lf 253969)) (lf 9224218816401005428890) (lf 69825498701915) (lf 3211577)) (node (lf 100615582834835) (lf 1859779) (lf 15638257865) (lf 3424615)) (node (lf 6509813785) (lf 7315628109) (lf 1666398938913718322) (lf 15033171975)) (node (lf 62125695688749) (lf 119311441649815) (lf 2089209) (lf 105565330604086))) (node (node (node (lf 139277) (lf 16107044943) (lf 139277) (lf 139277)) (lf 1564735) (lf 1859683) (lf 3195205)) (node (lf 118757524684948) (lf 56630687899719) (lf 15772442795) (lf 3482023)) (node (lf 3422904355) (lf 1958095) (lf 17114783975) (lf 105563317338136)) (node (lf 3691405347) (lf 136903762043033) (lf 3187075) (lf 13087752250))) (node (node (node (lf 12013707411) (lf 131955757547606) (lf 12013707411) (lf 12013707411)) (lf 96111964126363120197550110) (lf 61029942616135) (lf 3277139)) (node (lf 981886983952629915) (lf 119310502125705) (lf 62129856929895) (lf 3219847)) (node (lf 127555161342088) (lf 1728595) (lf 136905708339416) (lf 102265050841116)) (node (lf 34638441930775) (lf 8255152219) (lf 3178765) (lf 13893107776))))))
set_option maxRecDepth 524288 in
private def p2226918 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a3a1c8c3c707920e4422a49db8f36276612587ba8cef19dc18e49d789c6169a4b4c3cf12d1275621a83a886030ea418083ac93a70e2c1e783a893a305e410a49cf8a9e12724e6c38105920e7c35b847093970fcc262830780660c1a4e4c5350739271e05780ad11a526de16489b6906b1d5441a8008938b02cc10548f985be123a45bc1cb116e012230ac755106a178c47c88768bef17dc30a46038c0601224e1c2df1377118424549b5814e07da4afc25d114702a40fb413182620402341c0490cf61bf430045e38b1a1a0c40788350eaa15342f188a112be19be3cd85cd029622322f1c58d112a178c2c686831376203a2f1c58d0bc612b444f866f0d671744446466f8b1a1a0c40788350eaa15340a887790b3e228a2f1c58d0d06203c41a87550a9a178c44f859f114617443bc85f182a222322f7c1430f35178e2c685770de21bcc2f785f10d66195c36d89b50b1a1a0c40785e31092164c3fa88c7113612fc3dd85490a8209140e282a70a56098427e866f0fb11a0e2c6854d04b2270c44a88350eaa257c3cd81f701121eec2e788a111461de43ec82250ba617542b9889f111a1bc425684ed083a17bc34186b3137e0e724e1c2590a9a16340fb88350eaa002403d87bb112a150410d81711136173c45084a30ba6227c27689c18ade22ec46349bf8a7211ca4dec07b03ed178e2c688950b1a178c25884af1142172c44f49b98b9a22322f1c59f0b1a178c450858d0eaa20d42a6895f1146173c3cd87790286203a486c9b90bde1bc42ba47538196086a2f1c2c90b1a20d4434890d06661d54419875310ce15344af879b0ade1bc42f785e29377089c11187790fb215342c68755106a228c4af85930b22152c2a081f5001202fc10c80870bcb04bc07f45e38d661a0c4dc84750126023429c846308ca000c1cd85e308321794339c673063926e634186b3125926de2308470936b13b43dd445985ea0e6c22c83b69367031c1e349b1898a26be1f9857e935b0b242578478935710744d249a988c213b4239492d925a11d24d3c2c90d11269616483a29347097c10b49a1818e086233ac4ab0ae917a618e85e90ce9267e0f3821a933b031c10d499b802e00641064997884e265a345c7050d15266603e840b01f9193e30386d10c9d265e1c683ac8f0b030c02d47178f0a1c5c00441d383a6016a4cac4ad0f2519be0b884948bbf177c337831c9327140c22085b6932307244c7c3710a61263617684bf05d1262e26584cf08e12626098840d08a9261e1c083b8930b0be403282f49307118424649818b0e08ba4bfc5370b6925f643985d110d91a1637a868492f709d410549798a0614a24bbc569043125d617383ca92e719c418e497184ba25be0f381f692db028c4b5c25d03ed1f0e3e1800892d310d41c583a8850b0a0c1424967888216d2477c751106223bc0fb496585220862147c16f051e0852266c5cd100906260c88199099a06224b1c09d03ed1d8e389876300112586389876311de257e12e81f7013a00224aec0a301b924362c7859106611aee48686ba92b705bc02d4951804625424acc24b0eb1255e36d89558be21bcc2b749538ac60a5410c4951928e15fa4a7c475129b253435946658da219924a6c5ef0de215ba4a5c2e70aca0f1a4a4c6570be21bcc2b948d991b211d24a3c5590ab60bb24a2c461094611d24a1c00912830ae415d8306850b0a1402d46b78d6e1b7c343493f8a8e087249ec35906b60c2245dc8bb0d6524ee0e8805a92731b6449bc7010d6524d61848307068a0b6a499c5f10d511a261c0839e8cb31964344857092630b9c24c46178dfe185a497c0a1123124b629c839e925709640fb49298e9a20b40048259124f07ac04c81f68d4f1a9c341492587d2026c07046258dfe1892491c8cb0de1248635985ef0db214c248fc5cb0ee9206640c800886f70dec184491d894e15c248dc739109a016a48cc38f010d1ad637a86b48fbf1f7c3918008922f029c1d74915814e0fa40704913814e0ea2488c5b10e061a92487c13101f9243638286d6921709d42da490980920c7430186ff0ce1241e10b821b02660342409c73110260022216c42d0751241621583a88d571ab4355490387d615fa353c7010d4d24061c583c691ff1c0c36b48fd83d602840fb46bf8dea1afa31ec5f70c7923ee0a587868e071c1438148f98142002247bc5930aa923d637a86f291e70e3c2aa48f1891a235c37748ef83d60022476c12d0106033a475c5030a5523a621d85b091cf10d42d348e58e1218de37a863691c7079c0b882170932126c23581b70a3523861dc88df8e121bd434748dd87160f0246dc09b071e0ea2371c6e30a7d182e33485ed809217b430546898bee1bea2f9c5f30d11236635888d78e0a1aea319c7050c65235637986f50cad234e00180490bc21bfc30148d1800617942f148cf8dbe1ada466c5f70cb1232e38086829193128c42048c788c211ca462c003063a178c37686729187118425188c18ae222fe37888bd8bde1acc23948bb8e021bc245cc049039a22de30086fd0c5922d625c817102fd22ce3f087ed0fce0b241cd432d865a0022458c0b3077514160b48505091909ae05b844304d622be1dc853d041522b63e984a70fa922ae454888f094e2242454c4ad0946225a453c7d1095a1f52452c1c5054d228e0fb80990011) (ReplayFast.packedGroup 6 0x292e1a883570a5d0cde19b83350745292612e877a948f1b4c288465d857a0afc2aa40f98cee177c2f5865d03c603e416a469f86ce106c22e4697873a0cec1cf444b8bd21a6c21143fb87f617d411e86970d3e112c1c08689073a0cec2114a458baa174c44443b5876a122a521c1130739290615a82b1073d28fe42985d110bd101e203880f0b82202a203c5c50ba6227a1fdc38307f60e7213cc383082a10fc20341298b0e04a413c4123824604942da4a3d86ae0d542d84a3b856a0adc3714a398b0e111413c49638a6214ac1b38962946f161c13b8a358a0e16ca519c39f05a61782518ca2908f20b3c34a4a2f89fa1252302c6050e1128b62758672937b099c4c642a983ce085c10d8907055226f2515c5030b6128a6272846308e5289e1c184150739289628084e50a5509e613c85b4944723fc2954a2188320e72412c7ff1049287e00b801501ad28761ba85df0cf5286e2c3826712cd286610b821b026601ec0684a1782a2050c3c849cf927214aa4e3c09d0da1023e047841d073926662c38966931b161c4a8497b8b62237c1db497386da0d8c46949638a021a524a8c5030b65251e2f3866305c5238e230848e91a710fc22289089063273c1e5482d800e1b02414c3850739209600386d0904313b44d6481d80921b4c28648198dbe205e0f58962902b0d9c48447f9800e1aba3e1c0070ec51e960038716899b173c26647418306234a305c3530c160b9239cc1c50a611cd6396877b048a1dfa396c24704961e7a394c4ed0a6114662af851909251c162a583a8851f207c429873f11a502f604d80bf017a0374147802f00b50f161e183c50aca0baa1a6c34d06920eb2380c4630dc50e2621f84410cee17a41c485eb01f3119437140bd83e20e3c05e80f9010d1bfe2a583aa8dfb154c1d64497892e150c24d40fb81f60caa37ac2b907591bb62b388e28dd70d6c4a840098e9a002236fc7410dbd1b763a886dc8dd31c7c3e146d18e4e1b42373c73910311b2e39e86ca8d8f1d2436346c18e8a1b02357c71b0d5d1b961ad894686631cd419846a18e661a82328c0130ca10aee01182ba855f1cac157437d86b60df2176c35b05d90ba61ad82e885d70d6c17546ad8e6a1ab2172c35305c90b8e1a982e285c30d4c17042e585660b92171c2b305c50b8615982e086631cb41984007800e0cc2004c82d00111b7e41080088dbb20c400446d18ff20022365c81d00111b1e41480088d83209400446af8f4a0022356c81700111a8640a80088ca31ca4004432b8656002215dc2bb00110abe1578008857b0af400443218642002215cc2b900110afe15f80088bd719442f5464d8ca21932318c6510c61012635080488ccf1a8433340038da2000a34cc6ed0d8d188637686208c231bb430846638dda198a234c6ff08d11a5637f89728bc31bfc2f046918dfe1b2a32fc6ff0d31196e37f865e8c931bfc324460d8dfe18322fac6fd0be9058e32d81628023196c008462b8cb618aa302c6f50c09180638086008cff1ab4348466d8d5a19b21a1c6df068519e636f86dc8cd71b7c360461d8dbe19aa203c705080d14fe374853e8c131bac29f46058dce14fa300c6e50a7d11a63578468880f1a5420343898cfe0e221a1c6790685058e30e81628093182402445f58c0201222f3c605009100462fa80108007179c00145eb8bd6000a4a0c017138d0c761ab831c926b250449a495185762542463c4a3118d251e15d898c851f07b4147451b83ba25ea0b5c01902d502e600b80b882db00640b64389856a0e22234c2b708d1143e1ab850e86eb0d441ba42d585620b52286c3570a1914461ab8510889f0d54227444b86aa112a226c355089900b600a802c8057005401542e580360b92171c01b05c50b8600d82e086e70d441b9437786a20dda1bcc35106f102ee00b80ba86fb0aec4a3435986b20df2068c01f01a1033e00f80ce82eb00840ba445586ba11521cac2bd07290b6615c82d889bb0d7c28d446d857e11b2229c35d08a50bb615d82ec85d30aec17442eb85760baa0d9c1b309b918562c68614822f045c4cc498986ba2622476c01f11d9260e2818982942b1fbc25587e09427159417384928c0f0e0405983b8860f0b9c183423d847a012213fc60704fd17862f080028c8b1914380870694231bdc46784788c8f196c32346438e0a190a507c0cb0431283637884ab0add1b8e38286e28ce3166411c431d863a143433886ff0d9918be38186ee8c3718bc368861a941715a406682189413007c01087550ac6087a503c0c70785278e3f289e2940b00cc0724a03894e15ba500c2e7101127fe258857493fb03f411d49fb8892111c48449f987320e6a1e4c3c90091193e22e82f1076d18662a383ca82ab01240aa83c98c021bf430c43c3878615141e446078c9e012211ec6d10c0d08de11e854d046d27de3f587f508821fa216dc2b905b5248e1c089230ae50e6629c839908e927d61c0839c92b7086410b80c312b527ce05f80dc93e300cc07148e989fa23a2144c28b0512016a49dc1d5127527be149829500b527b606380e293d71a2c37749e98a6a0e6a4f3c381077527961b5853093c71c8c02d44dd89ba062a21ec387087a0eda0cfc19f04112786256856e93bf05c44eec03302fd1bce37986f50db517f637685fc9247248c1cd49338abe1454249468f9266)) (q (ReplayFast.packedGroup 6 0x1fc42e787db0b9a1fac39184bb0fde01dc24f8aa50fc20bac1b58a570afa1ef413687ed0f3e140c0e284ed0a5e1b5c36c8703126e16dc4db843b15421f9a2bec5cd0b9e1f6c2df85cb0fe2003425d87ef00ee127c55287e114ae1c8c175857d0fca2a3c555c3c3078e0e442a9813714152a96262807694af0a8456640778b7e12ec3f7800d0b961fc42e787db0b9a15fc03b87e1154a295c3de4aa589521fd4110826d0eba0f7c5664a8f81961f7a52bc1e70b9e1f6c2e687eb0c7a23860a5877e80ef173c3ed85cd00ee1faa31ec25d14ae07da2ffc2170436097c05588e10b6d12ee00685bf0b96173c3ed85ff0fc212ec2bf83f30eba088431e87bd05fe079c0b8817f042e086c0d68133052d17fe45987ed0f3e172c3f884af0bfd18f63f28221154917fe2e587f10b9e1f6c0e285cd0fd60dac27685310db224dc2ff89ad0fcd17fe31e87ea807717d42ff803a916712f42bf46a78b961fc42ac8ac10fdd18f60a88ab0818b1ef44b8877e801b03142e685cf0fb61fac00687e100ef0fcc31e400d801a172c3f884af0fd9003606285cd0b9e1f6c2e585bf0fea1fc43f587210fba1f8c459814102a2052c0a9875d07e60f7c1f587e10fd21f9c1b583810d3e1a9c2f386030bfa185c00680770d291a9e137850703822a3c2db469f88360b0c34f82058d4e0e6a03bc585082a1174352868b04f2261c03b80ec801b0e041b585830a022a54383870d119619b410282fd073e003401546c58b061b12553c381076d28b64bf8208916717343f585bf018a27dc2e787db07be18f2102c2c90fd903162e685cf0fb6172c2df82050afe0314553481589ca28b2062c5bf0b9a173c3ed85cb040a15fc0628aaa819b02ac07140c585de16fc3fa85cf0fb62054137825f018a1ef42e685cb040a15fc24f87f10fd61f9439187210fba1f8c23d850305d62b4421d89f715420f0c1e087e7019a154c10b816502de1fb402d88b308c20b2402e88d3091a139435e893714f92b46281836b04de09c424f87210fba1f8c56885b10b0616140a9890911661fb2568c70b0cf20a8c29748158b7e17342e787db0b9608142bf849f0fea1fc43f587230e421f743f184bd098a1fbc17587e10fda140c230836b159a20540e481c111662b4c386870b0d5619e429484e515a2234c16082c908ba1f9c2098ad587160e9a569c50312a216dc2c188d291670dac23084eb058a25e449c8470902b1f841b585030a5e1b5c36c8703119625442db85350876116c55088b28d8b16144844639858a0bd2062c5bf0b9a173c3ed85cb040a15fc25e80c48c6b028c0fb40c58b7e173c3ed85cd0b9608142bf84c50b961fc42df87f50fde173c3ed826d0b9a08142bf849f0fd61c8c3f082eb159a18e431a80c50c7b05443ae46398a061b1435f863d0e1225442db85370876082c05583c28c6b1f9c3f0836b102a140c136849f0e421f743f185050fda0b2456889510b6e14dc29a858308760f0c055820b0c6a18e4465861d11660bf420d806111a52b463838acf926e11d2566c7f50a061fac3f489f713260b7c386870b0cfe19ac1db8acb8a72122a062c5bf0b9a0e2c4808aa1018a11542138912959311ac2aa4ac783de0aea562c42707512b0e2c285b0902b11843f6448386e22052102c7f50e4615742ac855b06fa15e42bd87bd0fde1fa44fb826d0fd61fc44c9870f0c7a1c3433f8abf0eba1c2c33c866b0a0622bc102820909060edc29c8ac10915120e0b282df09061f84019830902fe0d840dd852e840b1fc4281853b040a1234560c4a10fd92afe05989c50a7a0ee255ec3b90a6a259a55dc2dd07791aee35d852e957313b42954ab78882117235dc6bb09152ad624586c30d7e19fc38483b7156714d454a4ab187d61d72557c381073a0edc465868c955b1adc1cd4aab897a1fba554c381072e22ca553c4c50fc12a9637687bc868f0ea41a382d8878b02ac21d83c4954713142bf4aa18ab60f4446e41af835e062a0ecc1f101ea08ea0e9c1d903a52736164846105be273434486810d0e235c30e848b0a420bd2181c2c106052a7e0f38216934705944d14a9d85c22a6e33186729533151c2a884bf09251bfe37f83470e091e1629b85b282e70a2410b821902e61e1254bc1df03c2178247fc5b111fe14a254ac4410b612a4e1d18a2705862422548c4710a720e6a547c8ff0a5d2446488845c951b1dec40b86ae951715742bf4a8981960e4c4a548e584ea07744cc88e513892a1e0758278950b1e5404e86c684cb18bc2da411f84ca047a541c09d0dcd2a060f184650c0129fe0f283850c01047e08f823094fb118c2384a7b8a12122a139c1dd015e09ca53cc539091d29de339846511a129d638a8783121129ce34a8a59146a2422538c1eb0ec529be13a85b294db14042d94a6b84ae1dea534c791013a1b7a533c35106aa1172532c1eb0dd1298e15a82b10735266e4cd871c94c30d441ab85288e87215c41187431211297e46a82a692eb15944ba44ff89fe122a139c273041528c65148a3109d61a52341c52b0a6206a4341837294bb10ec2da482d9122216427c882c94b702ac10c4a5984fa09ec3014a57813a1f7a3e1c7690b1e16443e149638a62258c1b8860288971a5c2254a55813a1d8a529c1a30b65294651d81dd0f81293e12c825d0f011ace52686b3113d29362e185c11111) (ReplayFast.packedGroup 6 0x7a456e455780461b921bec02306f90bb601182ec85d7008c17544ff801a1fca270c5410a8606c40db84e088b30e0c1c285eb0cd219dc17084fe813f155c22c880f013e2b2c3cd85db028a2232565c2571595116604f85570bde0f8e12e8aca813f155c3bc809f10ee156c4418559113611641f184c516752b36230838105be0b242478acd073d0f8e59f85570ef2116404f875506fa0f8a59fc5570ef211642ad8883013e21dc2ac889b1677212444a8b2985be0e0423084a5059211d435886b90d1619b42f983bb05f20e7c05580250af7022407044598aae156444d855b11061de41f9884905be0fc4446809f10ee0e0444a8461094a0b2423a86b10d721a2c33685f308b10f9e26283e3806624d204fc55707c60f9c1778545106a027c2bd834687cf0f8c054855707c6151442483e713a90f8e59485570f360f8c44682591673052c40743e38aae0f8c3aa854508562bea594c55716392c96434800710692be642086b710f52b2e40b8834850708fc141818a953b12a416f89aa8a5b01a4033852c93571a2c46b8acb077524c614081ed042d07462b48082806312fc2b3817105ce00c424c81d503a226aa018c171097e00c44984a0b888210fc54e40318aa2150c0b884bf0061271e27681bf0a551afe35f8709131926ae2a889aa920f22f448342e980460ba24d5c2891416016a4bdc8170da11ade254850312f5133622f8165093108ae59287a10da208ac4e385cb1676133459484ed163e07ac0fb881711fa022459c8af913561adc4d64b2582a217345924b3d82962c2a59dc7d50442202a59cc77d04421e02471c4a511c52cde16c83ac966b0c9416c4a5d94ba0f2a599c39301960f2a47cc4a508c223e2100c201091d2cc61648474965f11044b38535076d2cb610d8133042d2cae09b83ca9653201c11087d08c130eec33f8608964f205c3564b258f9e08844024af98f9608844004aaf91fa1d8a53cc38f05790d1e1a383aa917b007c010821a8db31b6429988bc938f1fec11087c4923f129423082c90d6a11d2474ca79077503460b8821a8107020c068403195f2085c0bf80310511233e1738a1311d20f02343c15902d51996137850b0b651906064895284570f6c4e3876d123e0bbc2b685bf0ef217343b78441164a29c43b88a550eae02243b7876d0eb213b43b180a10ed60e0420e814b073a2abc11586870c82233c3328af305c52c9612c875f16470974590c14b0ead29c653881f6963f05145274b1d91fa20d2588c8170d95271e58889c6963709d44cc4b19927211ca58bc15110f12c5612881f696272bcc4424b11844205445888b1315460fb412e8a16962708845894b1196222c4e2ae85cd0f9d2c4655183ed0f9e079c0fb814314d12c3e360809d0f252c362c981e904a608ea585c77d04ba2c263be88170dd118162c38a1b03ba181248fcafd123e13141108b0902a22c12584c5d707da2a2c3ea4b078b9621ca582c5cb11112c0e0e287b08d870e0422086c30a0605942ff4b01900207143d64aff901207143da46c38a0626bc36186bf01561c2410c825f13252bf62e785cb10152bee1d483a701420ae24e3c4cd0b9e1b440f589c7028a1e0257cc01d004205fa57bc4d90315271e12e89c703ed2bd652c8603088a16d2579c461094211ca578c4410d161c0c4c381ff12cd1b0e2208503135e1b0c35f867f0e122acc1dc4ab583ba09d410849af88c212842464905838a1d621d0c2b505620e82096c25304b21fcc133880c81a304b40684753879a24122ddc1ef0ea506b625e857f02e2079c10d801f035a26bc1df85ba935f05c40f3821b003e12f448389af05d216ee24c82a98a9219720d6c17103ce085c10d8133003e12f42bf80cb017e0aa42df81ad02fe0bfc4e18ab50b750bfe17f82e8956b05c40f3821b00f624fe12981f6835b079c0b88217043604cc0d6807b03ee094c14b47a58f161e92102c20508b922ce2ac88b2842b24fc10a497b85be110455a85330a7225ea132c2230ae609b4132449b8aca12fc173849a88230dfc29a8a5d08212bbe124823095db0e7c29c8470918314ec4604aeb86d6117253bc46314ed08760ea81d10512016c061821c95d3031c2b483d31201105e20b843f08b905ce2b38172921b0b244864ae78c42179a572c1710ace085a570c43709f2169a289c51308d612521a7cae1069e1cd2571c5d30fe12b863ed800d0fe61fb42e984ad0fe10d3e3ef81eb0c79046608d8119069e00f2032c06300ca14c256fc1bb02fd2b760f587de95b714f41dd442d815210b2511ca230b652b66383893708e1178604580910bc12b5e4a8850314450f6e2ad83da95a315141d5468f8d1e1172566c66b0d0d2b06055821a957b15745514ab1870e111c28182df12f52a9616083ac951f13141f3857e94af141c280890893ef0dac2548978938712f424d45bb8b7606dc14b449182ca12421edc3db154526ee25482df05f5260e355864f07351a3e34783b68e47128428189ba8d4f12844c1463b8a06270a31bc2e3087915f611185708af30f1c1e0813500f6033a25dc9510a66122a03bc63b0c6e19fc3848abc801b16fc3fa85cb0fe2173c3ed85cd0e46003403b855d0ab2156c1be85790af61a9c3de87ef13ee295c110826d0a0616dc3f0875d0e1600cc33c83090f3e0d840e2852e80ef00342df87f50b96))) (q (q (ReplayFast.packedGroup 6 0x22144db88868c0b2234217879a8b3b0594227c25f04290fb62df89b887231a8c22740578bc618542ce870510ed00c602b803086bf015c49d421d80ae08721adc057155505ce02b817283a7015c0e9400780ae001a05ec05701790a2602b82888653015c4f7431f80ae256a14dc05707210a1602b82848423015c376405b80ae016a037c3d515121b72036c06d00de05fa102c4bd1515033e21a842708621e9204fc0ab00b307b410d405780ae219404f829b0add015e02b85cd10a9015e10883ed10c2173c3ff85a906b6016402b835f08820ca442e8a730ab212f424988590f920a6422f8549019e1da418f835d107221341b582c907020814302841d0fca1e2c12a81d90d590d7625e8559120501de2208076865308442e787ff07da218435b883916d60c7e26283f3127908461f6886106b60d744288aa10ab6213418f83df07b615fc41c85cd10b2127c25e885510ba0dac281811709da1eaa08bc9b7127214a2067c5cf02a21ffa04fc0cf10ca027c3f2811710ba29cc2e7859307da16a402c80570532094c5b4411790c2033c43283ed0a061bdc33c89a910aa045c42883db1072173c10887fe822f033c43283ed10c226a442a83290f921bbc381899304da045a4d4c0cf0b9a2192194c0cf10ca15741948b7110a217341f6886110aa1adc4d888388653033c432831f8b9e1ffc3b485cd02a22152108c86109520dac4d4852e813f033c432809f022f173c3ff409f819e21941f685870dde1c0c319886106b60d741af8267137a027c2da885d14e6270c25e87c902ca124c0ee82110a9e02ac1e585cd10a2110442a40cf8df6233443080cf0ffe045c18f87c906521f943d58869838a10e61228b588653164c1298b750b4d0c7e430851d06520c7c21c87e50b26094c27d85a688731ffc3778703045a2ddc43485c310aa052c0a8878b0ed20c9e12e8b78822f218406787ff0df623343778703064e0c7c50981170fca1eac0e2824516b21f240f38b7710d2170c2d2843903ee02743564b778fca1ffc430805900ae16a44de829710ba159c5c64b5984460984153411784a607a42c9805900ae0ca40fb818b022e08fa509c7ff086a10ac3c5814b10a926a60e287aa85372e2443040cf819e2dfa141c2251389033e06785a91352214402c805706520964509829b0b2607a40fb828300fa1ab2509c35b06ba295435649a990c2033c12f86ef0e0626a43e482810fca263442e856702e209645ac49a980ae033c2d4805903f20a6c2c98a130ed207a45bb40cf819e151c2a08a130ed226a44288b7784b21bc446581f716ea02242d386ad16f6205c3c549a9819e1bc449b88610aca2174253885913521eaa5bac8610a3a0ca418f84fa906302ac10a40cf819e1f941278b74819f033c5bb87c90dde1c0c319886106b60d741af81dd1702284c3b48225138a082c42880ab079620c42a5885d0b7a263443440cf96ee1bbc31980cf1427096449386ac819f05943e4856d06521da41128b930fca164c12780cf10a202cc10681db170d033e1ad835d06be2e3c06788ed17220f2c25f854f14252e4e0ee8b810411033e1ad805706ba164c127823b0aa607c406783ca97230d6c1ae88ed07860f2c1c585d507f12e3e02c817496ef21845bb8869171a217428186ef11ae2a7c0b289af10b12e361ad835f02e2085c2a8849c971729e41a34b89895a21625c3c1af0471027e4308559013e254442e4b85895a15f25c1c06105f929ce0b884bd14e520c61ad835d06be20c25c0c27516ff171443441d1842e074410a4b7d8882261a5bdc41313ea2134215814510a9290e0878a4296f3028c4b74b7786ba0d7c2c685630b792dd62c98b6896e714d45154b7186b60d741ef8a0696df07a44514b6d81560ef2593c0bf043526862b489a090c321842e88b2696d705443b44b6983d201641948b6296cf07a45584b27964e21525b1c18b04712c9e5b1832706520c7c0a587a504ba2c9a5b2c1530bd92d8e43085d30ffd2d861648944969307745a4493d806624f25afc227054d2d660f38b5903ed2d7625189c096b71bc449b88c696b3086c03d86ac96af16a414c48318aca20c2490c4af06d6248257cc88f15f222121f6c5bf10d10f5e1f683d705d1273e4e78af296ab1c1c2d948b1870222c25a9c5990b2e13725a8c8bb12892d3e22385b4969b201440587fb101e1adc4044b4b87be0fcc1744b4984ea08225a3c1e903ed20a60458828917f22fc2b749cf8a06273a5a2c37f07392d0e251856e96830b245764b3f8b6a06ac2d84b3b80921b4a599c8fd0dd12c560ec86e88ce3166c07b823a89b313643384add850608ea558c0a316290f261e48156945f05945174a3b805e03721c4ca3b07111a0e00c8682817b001405e4a0b8566282a3a9c38b0ea506b62b381ac95270084011849694e70d6c1af849687130d541c440f9856203e251eca3d14e50e861d08a928d07292c34143fb86aa0fea467c565119d25ce1aa897294af0d5c52b448386a2120a4fdc35513f5234e1aa88d294170d545054a878b0a2ac24e6c4a9139929d63c48a748c77128431d4a838b162a1a4dbc4a5136d08ae069822a936715a44d949c38ab2270a13cc58504f1182e00d860a8b7715a42dd4a558ad22cca50ac0a915051fe60518a548a3311ac28c47f38f561fe2372ca1509fd0bfe01182fe8bb7) (ReplayFast.packedGroup 6 0x16725cec56917372e5c3654b99836a2e5c36f81b505d60d6c5cb8b6d8d961b7436386c116da204a5cbc099017e03822bdc2c90ade1bbc378868b1196261c34480ab0af52ca659486e6959f2b3c3784b95912621ec5a7884096e72dcc1dc4b938ade18bc5154925924a0aea5a6c4ab05be2d325b8cb930add1546220868b0e060ee429a85508b3b1e1c5b884ab0b392e4600e80e0969f12ac5a749d5814a27525b6c4a3169f0b7c2208b4d969a15ba02cc01f0042014402986ad00b20a5a5a6c59d0ddd2be657c87b496631e343ca8b310f2d16763458b6d0b3926be1758b4d160e200a4d1c37f076d264e28188d70e0626bc4d1899296631b0c3c94b078aba0d6e063835a95f31ebc3d386b70f6d2b1e2b380c710660d6c555c0990575246649e8832881f103c1ca4833818e037a19ec553158e26ca0dacaab067a203c44d81b5110620cc46c83f310920b7c1f58877123202ac4f3868d126e225423084a5166124662ae80dd106a07bc0bc821a90670cf441988d9813220d2419c33d106602fc41a4833867a2aac44d880f036a2e544508883111a219c419884909560b7c3dd889508c215bc37786f10d16235c49b843d11f2122c23a88c703520b1427684e90d2a1b3428741b5911a0f7417581b50bcb052c3cd433d95560cf41ef855d07e60fac48c888710f220fc43685e5133e05944428461094a0b2446c88f88c771304442863b1111247e444853f88c218ec335853e92330cf41f98aab1232247c40487fb0d6e2bf248fc91f132f0c9c47d491f87d60fcc48f883b0d6e2c1a48fc1e707e615741ef8a130b9600343728a1b0d861c2448f884492330f7c5c883df0aba1b2c05f899f120705e406e46e595f2224219ec6e5067a179605f86de867b1b945bf86e5155620142f283dd10f20fa4436838111160bbc0f3873f10a6221c36f87b1110a01c4251856f0dde1bc43818937118e251419e84e905a607dc12987eb0b0e099c5a780f88bcb079c445888705d620fc255890310f20fd416f80a703ee1b7c44289190ade1bbc37888d7126e238c4a28165058208541938253132e1792481c90316ff026436f490392061b7a52ec2a700ce06f41e4459d8e061672372c6e514ba02fc3684a5d8dca2034555880914ba200c2208b7f14e62e5601980dc96ff200c40687fb09560b7c4aa856f0dde1a2c46b8807076e238c29a8165089e16d252ecaab1012079c2b483d307ba086440082eb0ff6097c0da84ab0f0215bc20e86ef0de21c0c4658a5d07360b2440346e58dca02fc1938b7e97271aac37c46e58dca2dd61938b2f82961e62372caab165e00cc372895d11f51b963728b74972302643654b7580662dd42b784a312ba2e3e0a5879296eb1bbc3818b75064e052c4c14b7596ea2e36129896f170f02645bf4b7583ce2ac2597c6e503ce2aac1fa80a703ee2dd41938b87165e11045c4c14b0f1d2e1e43e856f0dde1c0c50d82530fdd2cbe5558b750ade1b94377868b11ae1c0c5c38b2f04be099c10a87e90fc21fb40b288f8970f1b941fa81e7014e24fa5bac8c9108612c444748c989562322372c1e7155615a41e983dd117a086417581b50dca10ec1e58a5505791b9612f86e510e220ec255856f0dde1c0c2da858714261f9a372c6e511f7052c3ca46e58dca1c2447a856f095623ea372c5b50b6e161c1ab8a130efe1f8437287210fba10745ba856e836b079c05181b48b3b1a2c46b83b70a6a14e42da859d091d2556255895497030cb40d74b7f82961c5a597c5b50b0e1f843f482df165d1bd615e86f4920707bc4814b7b930e2cae4f5857294bb0dfc29a8a5c836b031c2b488bd0432086c48181b501ba00bc15e8b2b00b52ab623082c9155a11d24aac9550e112de62b9862f13052d5623385090c022d521b1c36308b92dde3cc83eb0f190ad615982b5103611041db4b758df21aac0a986ef0e0611742da85b702820d8c28586c496e31e5416f878696d7005c00d83bc96d318bc2b94ac98852046a555c56703ce22f40b8899f042e2cb406380bf01b6074c15f8557036e0cb426e4a9b8ace05c44cf80bf018e079c5968217117a25bc129829715130afc0db855694e702643684a1383ce22f4129859312de026432e49f994361fb204fc803088205c42b3868b0e06154429a85870772027c3ed49ef8ff6270e25888068aa311040b8856712ce16c412f84fd042e15442ab469d8d3a1b54212831b0a1926e609c81470bcd199e3338622936f1104553494786a6251a4d8c7030d160acc597881a9353005c00d89e70e75269637c86ab0dde1c0c345844112ce2cbc491845d0b06161417183351535260e3c78a1b0efd0e962138431074a21942aa8331000e0afa4b2c7031435256e1648937119627e44d24953817e1b7249ec0990db924ee220899911be261a49cc34d09f524ce1c087070e1a232c33f898292070e4c065808713122952432c58f15912186050865c90bb074c405485985f2261401548558186254a10ec171043921462cb81d8909b022406e483984d2070415341d383a622d23ffc8bd06520c7a3f2c4bd098a0baa2abc49d0aae12523e4c55102e22b1c24c47ab88621e2a3d2c7a5112212c4422421f852207b410f47a5896612b4420478b800e1b7a3b4c331000e0ae2382c1ed12c912de25b89328ddb007c01183c68d5b007c01082148c2b)) (q (ReplayFast.packedGroup 6 0x293c3ed841d145624cc4cc4175801a2e2a08bc033098a272c184834500db0d64027817500d900360a5800c819b0714039c4ed15ad00360398b3d04da000c1f385cb1166045c12e878f0f2e1e5412986b7001a1e1c49d80330199045e001807307ce172c459855b07b615fc24f825d0f0e1e5c3ca8793022e29221f3c3df07e609741298a490f0e260c38586790b961e4c3cb80bb895e13b41b5873880e7000c49382bb00e60fcc1f34073924e204c2e586af0d8224840044003971a25ec59e8003101a2e2c5278253083a1f6c13a8073088224ec4cc80ab126627c43fd40739716094c3ed87a1149e200c03986ef0ade270c05d87fa86870b3c2788342817700cc24f8807126a128c500407383ba09d42c382430c66190c3818aef1302060c0c2818701d228e439287fd01a601cc55a80bb0c26052411e40738e4a1ff403987fb074300cc0fa80e480e710740a4810500920e8431188cb141a05b2001cb3d16da0c0c039825d165e0c0c039825304ba052c0018b7880e709b406988ef0ae61bbc3788633119626bc10580730156107436183b1136218ea361c9270e2e0e14588407384da15cc37787030c66269437888cb0d8601ca4d7c1db0c6a26ba361c63b0562248a039c26d02a605040a580728c7715cc37787030c6609b4220863b145901ce104807304151a7e28185b68c7709b42b986ef0e062d9431989a50d161104361826b136e16dc0a982df03521a7c31d497b92f62e364008b75171309740a5878c96eb249c373497b967a2dd44068b8b149e094c20e87db12f609d42c3880d07ea200c019844107022e2449d857315e202ac340884d07392e2e49386d097130e0437786f10d16232c4c3839d015621324bdc3dd0ff625ec527841d100e256e258856f12b61bc24bdc97b100e1bc45c3c4b10add25ee4bd8781083a201c258895a96eb2cf45ba8b6d84462db2477c93d11dd2dd659e8b7507ea0bbc5b686c317122c4612e8b108d8715cc37787030d1618cc13684410d8626dc2db897f091208225bacb3d00062db6597867584ba077e40b86dc80070ec418180d303be2db405580030cea2e1c0fb4b6d8ae61bc446586ef0c6609b428d820b135e094c47049af83b614f40fb808901320e742cec41d0e2d077e0ef80ab070b097433a863483bf15cc377863304da082c0ed896c8007094c0a5877f0006116c2ce400384da15cc37787030c66269437888cb14c604840a98073041214f40ef81e107360e74007800280e72d94039839d0a6a0e142d98613035208f2039cb6500e602ec30786130c1a08f404a81a9001e26ba001c0030c26048405d4b6586ae0d542db485d84aa21725a8c1c50f39248627681c51242208259ec303167a1efa563c1e9158d184630880ba966311045754b2985d2125a1e2c3c50b692c1e4a2880886d3120c286831d0daa0da42f64af994ae1b142d94ac98b6e16d42c28a568d3f16dc2da85070a6a1a7c362438587020e1405d4ac7927e0264374404d94ee11d201ec04d00792ac62c384fe951706a41044a898c1e02ea3d5c4270f55042e085839a945709d4509c7db03d229cc49f49ef8112264a4f4c14116c926be4f485b2934b005c00c820e932707a449f487f859e248c19f847890bb03dc56444cd83ba161c5a484cd0c0120760f488f68dcb13f40b284968d870ec42b986ef0d161c0c4d889b712ce0d4c17185830b0a2694330841b0d2919d60f585530a8e29942ed82bb0b0e0f2c21d82648c7709944bf85b70b06266c1ab881c8c3b182c31c46158c0216b4246459d8b0e09922a8c26d04ce1ef21adc67505922d42181c09f101e223419385e4836b0d84181409f836a0be404f855d1546081454582eb09822c1c4d786e5064e0d6c443886d107e21e43d88b050c7613b435e89370c290d6e260849f0aba079c57c835b02962cc21adc87d10d620f443f81178a060dac276811685f315ec5cb80e0813f0be4402880d03ce1c9c0da835b0ace2b1c0b8809f165a1bbc2b789ef100e00cc4f0885c86b70be44068805036a20242a880330ff60bac5a788030ad20d6a2a8c2f9036a0c7e5cb86d085f3079c0da8551003a00bc2bd82f90ace2b1c0b8831f133e2cb405f8a8900b515ee019801d014e2e2a17cc551036a187436185690066009417c86dd0af61b2c363844109462d342ce461d836a1874361c099017e037a30ec1b50aa200cc175835b004a1b0c17cc88b110e21b441f8879110a128c16f82c90ade0be430e86f68d8700cc5b6457b972a223a2a8c1e7036a2e5c070857b0ace05c402c8b2d03a6154425f82bb042115465cb86df03ce159c0b88b2d03a62b1c1748211093e267c0558b9716ea1b2c2a885ff8dde15ba070c0a701c2007c15e82b9075515ee0da8b970af617fc2b486df05da24d424f8b9717361b745cb856f0dce1bbc3818a1b0d1611044c3814b015603840518b8d0efd17fe2bd81b5172e2ac41768b290dbe2e6c4cb844103ce17fc361887510e6280c4c986ee8d87079c361889d115615bc37787031436284c3f845ff83ce224c437889111560e042818a030bfe1bbc0b288d70e0612342998a2a9653130c49a4ab185760d6a2bdc1b5172e2e6436f8569173a11045588899111e21c442184b10af52ac65ca8ab1094612944234ab1972e2ca42cec44103ce211c2b786ef0e06286c0a587e11562) (q (ReplayFast.packedGroup 6 0x86c59680bf0552155c24c81b709720a5c1cac4dd16a60cbc1ca855488331d1c42d8827111e21f416484b1064e15bc3ca86f1011b232c49b804d87021a241cd8093011a108420c804c8be7070c0f385cd1132159c0b8895304350e7e35c85f3073e04441cd4229897a01541eb82290c7d19664a8862f140518fe0e1865908f616a414e82c305da14242c3863f07de00cc5cb837b115615bc37889370d821af635780090cab13b4463463f8fc2094c309c92710250b0e1ec883315560b0a284c47b03860bb4193850907de00cc5cb837b115615bc377870312a20022284c8110e5e210441e878709460e042b786ef0de21c0c46585b30cca16d4284814713f6183e21082cf073508a623d84bd00aa070c2d4829d05de0bac11480b905870f642b488331366016404c82bc817312ac2b786ef11ae1a2c0fc89a90c1e2d3416f80b90a6616ac24540b98892111c16f8381095615bc377868b07761c0c5b286f90cda1bc449b85b30cca142416f84ab16c2208c3608071058602e2307c4ab0ade1bc449b865484530f5c25e81f9038608a4193863f0f32184c30788808c270f6448c460f91260b24252846110c620bc1c082df08ea2ab435884210832235c53d86948587183c3098695047a0b0c4c2437b89860dea32cc84707de00cc5cb86dc8cab2d8443d44bd838616a41eb87770eb212f43b985d10eea1dc42b381e702e2086c055851d0c761d9425f821105ba0b9c3b689e113d6279a31dc4ad0c3f15bc3788937104112f60e183d7097a18462e88774897b1ddc3ac84a70ee207142bf44a9859211e21ebc5cd0385081625e820507ae0842233c81d1326020415e436f85be140c2548a870a5e14ac245833906de119c4844609894a2b322f2c32f0b3227f202ac26d00aa1544563875a80ab099c12f828f0bca249c3ef89270d5a079c49f80a3065a0cac2c98b0d047203f402a818a8bcb097c13381f504a61f7c05f890304290a3e3ae828f132515fe27689ce8afb1d642acc9270d5d14fe0a68602899b18cc3818b49145e16ca0e1c5a9053a070a260c8df12fd070e0e1814309821e4412e88188897112c4e444c182a2070a25dc96f0f39121e3c1809d055d0fd60f586ae870b07a41bec08903ed0d8e0f482388613294c45c42018402079c59181f6851f2c3403e87628387000c3b781c304031fe459041c380061dbc5918a70831f24141534129834e1232036c585087e16d2001c003101e2234006802584ba1792006c9271069000e0018303001a0094036888a804b0c0c00187cf100a003405380250611045e0f586de804b088c1be8129014e1cd43d887910fd609b41e983e910f20ba441f8025110e045c44488690966196208bc587097215cc37786330e062d2437285b2804b088c0ee858704da1cfc40f8853095615dc37786fb0c66190c38188cd1692146c4c08aef023e19942d982a702ce02ac05a84d3031e03ac08281c301ba0a3c4848025058e0042052c50311ae1c0c25d400d8006201418187cf04da080405285cb001a22244598887022e20fc25481290fd622142c380cd0f610296001886d100a0c0c3e7826d1116088c09487eb014a0d8c019837d0f22091c2b986ef0df618cc4668b49054e059456f437d84ba0422052c7cf02521fac0ee8587044609b440f88530ae61bbc37886330e0624dc0528b4904ca16cc1d8838102ca111c27e81a905d21804243815d099e221c0b684970c3e127c34a887f08d10d8e24f84bf098615f444388890dde1c0c4de42018006201418187cf06c60f7c1f98b4b10f204a43f5810904861ec4442883f10da0e042c381dd06fa0b2413683850402221c2ac8b05038a12bc2768a2309fa124c22f86e30d6211c2100c2df094a118430086090d7a08021c2c1dd0b0e21b41c0883f110a0df458281dd0b0e09b40e2853f054e221c32986550ab218cc266437d897a130448f888686c7000c40283030f9e222c11185730dde18cc1b183b107ea2dfc01989930fd6146c05580dc86c7000c4028303014a1fac094c2530213249c36f40a590f21f3c11185730dde1c0c321863304da1cfc42980d30b0e07745a4851b0b6602ac09481a9070a1e441238231137203a43084003800602945c58243014e0c0c3df8a4f13261f6c3d0827503ba0df42c387250fee1ff41e983e910061fec22089990e1e1c3432386ab15de26040a480e701d6060c0c3890902120d8a2bdc38d1589156e258898a87cf28141a3435d94f20ea2052c00306060294036c3eb06ba172c006806d01c3029c2bd80e1071e0d1a052c003014a0df21edc57b01c10df605383098af60392052c14b0606000c1e983e906120e5c0528b770446029c4c98b78814b000c1f48435014a09740fb85dd0a9a1bf457082d886131f5c3e687c5158e1ef40baca1b02ea1c22036c3eb006613144e5830905ae01b2191c00d0ab60f6c5508901026a1154191842705b22b521acc4c500660fcc551837d12690d16493871685a3249c374417591ea15bc25887d08007000c4008b8900062dd2006c7e50dd5000e0018b3d001a1ff43fb872502ea090c1a285cb101622cc4048253149e140c3ed87a10b0e09d40ee89510e1e1c1c32388cb130208c40c18185030e039c07480eb090610744888149020a234c2f383a305a223421a2c175001a000c59e83df07e6200c3fd844104a6) (ReplayFast.packedGroup 6 0x249c3ef457f8f321df43bf88690ef510660be83d700b209c44a4841916ce1cba20cc72f00b204b40be877b038a0a9c121834484e319d43cc426f8242048c29b820a82fb016413784190e5a2524138826f025a01641538839038a1e7c1388419025a01640be854d8dde15ca0bec6330c861c0c4d28b65137218844de81dd0b0e05f45a44271883209bc0c7812d00b209c43de86fb048e23345a882a6883309bc0c7812d07ae01643eb84ff0e9e218c0ee8587048e106432986330c861c0c5a4822f146e26f40ac816d0c4226e2138c18f0a3a09c229fc2430ab114864778776831f063c2bf85210cae23d41eb80590ae61912092cb650f3e1c6409245218a7e063c2f985208a9305c42b385490a9a26742ab45218a7e063c09683d700b20a9c0e287b916d2148415341258b0e04942da453f831e15fc1eb86450e72195c47a853e8f5709543bd473980b204b40c7857f084207141538243064e0d12322c3270f31047e322811e8be70c9c39a457f831e09bc2bf86530cae1c0c47a853f09fe26f42f9457f831e1474137872d025a016415381bb083215fc02c85710dde1c0c290c1c50b520a743cf89bd0f6a2a6c04c86ae883309bc3968059025a0a9c0e28418831f070c22b812d07ae01643bb872f031e14841cf85708a431d742c387670e221bbc37d8703119a28dc2da8125048a1d62092c2a700ce04920c7c5210e5e1d74123812d031d1cbe137828f0ead11661c084588a8700cc2a147058b062d52375c5630ffd0c1e25f830680af163402b46b996ca2be21b4c35706d1150e17c89348553150c15443d194922a32191c3d106450ade15b8a76843b159c10e46978a8e1f22183c3dd060d02360f7808c8d27006c4a3468d88561eaa10fc563043d18fe2b1870486970d2c16c436f83ce2992147c7f9132509be1378243049615f2137c26f025a0f5c290836f051d15fe24f88ab13be1e921b7c05906de14fe02c85728a430f5c1cf877684df04b413785210a77090c12585588a4304b413783d700b20a3c2b8836f8df6233415381c508410a3e12988ee84df25640c7c05907ae1ddc2b886fb119a063a096c26704da0ce4137812d04ce1d74193877e825b0a3c096426f84da099c13783398eb62b1c3de427180b2229c2b8426f825a09c4137826704be01640e184570b520a74147875d0fc61f7439081e705862b943cf87e90fde07142b984a70dde1bdc0a388d70cf20ce2147c26704be0164290828e867317d433d850306de14ac297833906e514860f68ae504a6108449386c10d8e13b4461412d84da0f5c3bb812d0fad112e29a844a825b04b449e896e845304f411444e5952e082a225c6970d891086129855888330f5c3dc43a192a2118456c439f895a1dc210dc5830b0a086a114c5b30b6a141c1fd421b8a6a112a108c5691339081626b846c83cb04f429f419b8892179a092c125079105f6117810782b205b2064c9a50e3901be15882b708e101660e185d107ae01341138059108e08843eb87b903ce218c3a7882f038616a414e889d038a05f444c856702e212fc108806f042e086c59680c905ba220412f80ab132607dc1c084ff052e09744f3858703361e6444986930d1a13b4540810682fb089c3dc81c51126042e27684a1139d0166026822707ae070c25e822704421f5c0f3805903ee03c612e80df82861e6202cc22704421f5c0448059019215a42b38881113227344494059844e08843eb87b9038a05c444c80590afe224a064c1e700aa086a046c0c901e2021a02ac07b0db901360e18055009a08a41028421011a088c0e188ef01be12941f783a081bf070c06f85d10c7d037e177808d044623bc12984ff0b0e1ee433a87991126070c25781c509da288c27e810b0dba07d407280df02fa05e40608b2882170b241ec841907020e7c4d6408d8d720234252851d072e1f5c3e087c70e3a070c3e888a7158e2c2c3de8587048e079420c89e102161bbc27284eb0e0616d451b814713f5079601984bf07de0b9c49a410b8b0e0e044f086ef0de2190c38188cb126e16cc2da810b0a02111c16782d301f207940748230811b1f5c3e087c70e3a11ec5638b0b0f7a1f44259856f0dde1c0c2c385b3146e091c37c866d0de224dc465864305920234085852105ea048c0a3860a821711c4576853b0a72042c118442183860134114820507e222ca114c04d00aa08a41eb84210d871f4c11188988843108435cc63f0d1317440e1463f913a088c3ea44bd8ba22272210c4bd0446224c47784a1084112f6281851d0fae1f444538ac70f7a26343858679036a1e72252c7c50446211a210c7b9038a13b456b82531561106644082230f990e56129837b924e1b02114c04d038608163ad82230b9a1dda0dac1c51571016644c84a51125013625e81c30b520e5c14e81e704521064161804d0ace05c402c821704362cb405f82a90aae06dc14b805b005e074c1ca404d853a16a40e1820505861d1c42d882710860bb443e83ef00660dec44788a9112e15bc37886f7119624dc33c83270f2a1ed457f804d09da06d429842058586079c210856702e2016410b821b165a02fc1548557036e016c01781d3040a1b72210c89910860fc455e41078496191c31581991372041c01c88d103ca08c220cc5f305de079c0e185a9072e0a7416182e90832159c0b88059042e))))) (q (q (q (ReplayFast.packedGroup 6 0x287c38a871d011225c2062c10f00e6089c2b986fb119a04440a18487054e01640e186ef0e06019c09e8457025a06f45b286f11196190c31981e50cbe044c06a80c5061e0c642118a62818b024404485e109ca031409cc1e3030a2602089cb651482044a096cb650f3e1c642c383088223043c03982270ae61bc446586fb119a1bbc38181c308ae016406981430ba21e5c415874b10be1edc21784c102220a9c0de8067027a27bc089c21b07f616d2088c1e904a6164c12f826d161a08e426c87d5035e0742087c1c300b2043c12585d10f6d043e08781c300b217443f882450f6d043e0e18059021e17443cb410f8486070c02c85d1021e03d4004410f885e13042c981e902fa2c3204fc04d0ed6027c3c6825d16e9027e026876b0c6a070c29d87ad10de027c06685d110e5033603984ad038a297c2b8409f8e6e212c03985a9053a088c3e582c30f5a21ac5ba82530fce161c088887105da0334439810f03621bbc41d8703013e16d433281470c42066a066c07309460332088c1e701a202fc373409f8e06235c332809f11f2078c0b5410f80e6088c3e58b8710760fbc0198b970dcd0136026813903850136308810f009a14fc12182450173249c38b8b670fbd013608780b90c6a01cc02681c308ae04442b9804d00b21bbc37d86330e0623344d28b65054e019c0ab826f0a6e067c1e44111821e02e431a8073009a070c22b85730dde18cc38189a516ca1bbc37d86330e0623341378a5c821f1a2402c87b70c6a18440e18457021e142401983ef00b204b2087c05910be1d2c039804d09620b242b8810f0de21be446589370cda0444089412d825a03920abc0670b66048c0d18156817302e40e180590c7902e60e180b9027301642e888908173070c2e880b8822704e40a382c909622d840de89b90c1617f417a885906ee024c19b41118592269c0888922821f1bc446586fb119a0a9c0878113074502e631a80730386013430885730dde1c0c5b286f111961bec46686f7009a016422b85a9053a0c9c3cb87b70496051c15382c3037a02e444b8a9b025b026400440b9827201643a585f50cf601cc41580b9025a0de422586c5021a04441a14157839a186c0ab4645800a1d8a31ac25f04ce09b431a876b0fce03ec3e5463584da070c02c86350c7b17443ea463584ce097c0e1861101f601642e887f081fb0adc23a40fb8d5a0c9c1298b0d124e03ec0c780c301f9184602c8611038517ce3ae87e90baf079c4d044bb89761e62260c59304a6169a25dc24b0f7101de059844100ed0b5e16b876887af153c57d43a18a0606d206fc4a1074101ce1eb807301be03c60a8888a80ef01dc4e284c1157d037e06f83d709760f5c078807281bf0f5c06f88748b970544444457f84ba150e40b86e68a1320ec02c884489bf1a2c4d144bd83ce257a25dc8fd0db90dde2fa867b06ed0d7605986330d160d721f3c29d0455006e0b286a6802b006c00a82fa878b1c0c3198587078a146a1aecadb13890c8e47e8716860707a412888a2819302cc31981250dca083a04fc64311ae1c0c11788f90cca1a1a039c0c90b520a74181807310ea1d44053800307ca10ac1ae4073860601cc1f5809f151e038204fc3eb014e15141f3407381920c0c04f85a9053a1f2c136800307e22dd42eb88b310e621bc43884a104a613fc3d68b010b0e01ca181c77712c21d5c2e6814b0edd06b62a981f6813f03242d4829d035a0c0c43a82f907ca027a181c1ad053a16a42e68302835b03242d4876b0eee157454787650b9617343ba81ad0ede0c8c3b986b70ed9123e05087628453028c04c871683630fbc2618542825b070c2d4829d058602e4284411f8036006424740df80b212f2064c3d700b21a2444e405980b2037c11385730dde1bec31988cd023e04b424381b10112137c4b780c901be016411385730dde047c09684870362022437d88cd09be25bc2f98091029a1c0c3198229038207142bf84ba8be71f742c38a508aff15cc377870316ca18cc3788091126e1e7c3d985870a3612b41cc8a81128112ee0e284ba8453022424384df12de0a9c06a8229048a146c3ce422996ca1f7411487bc89bf090c4528a48890f099c2a8877f03ce18f208fc0df025a047c4f781b08453082c54b8537146a07920d8c059044e15cc37888cb0df617dc50f8a4100b2089c2b9814d0dde1c0c5b286f11196070c22b821b0451047e096811f04a6164c0f4825f04da2b9458a877c81a3159c068411f84a607a406f8059044e15cc37b86790de2232c37787030386115c0698397025a047c5b281b0883303d436341b183ee022454284870436196208fc2530b2607a42b685a904be09b4586811f081e1df4476879d085e07140d885a6881f25dc2b486ad0196197208fc59304a607a411c8b0d0106047c0c7856b103a0fd626f846c831f164c12981e904722c340c781f70d5a01f419641b18b26094c0f482390a3a138c26c818f115a23ac3e9418f835e08520bec23f03622bda096c14300b1049631987030f0a271206fc05907ae19d406f411f810a103a02cc05902fa047c32b88f50ae60f5c138411f883205f40c781c308ae04b41eb80590afe17cc08f812503930fd431a412580b204b420c85f30eb1047e12182a70f521e7c38c879d039207040ee85870792047c09245f3838a0a9c12182450eba) (ReplayFast.packedGroup 6 0x1dcc4e286330a990de621583e511b60f6a0f2c1eb125d070e057880908ae0d0c3e98223038615cc44d86fb119a02bc40483430fa61fbc2e0889710d21ed20d8c587121502be12c888f015e173c44c40af8f6a0f141fd83430fa608940d8825f10b6209c3a385d30b8a15cc44b88a911361bbc37886f709da23043198703126e19e4239820b0412108c2998465015e16d421f8963038e07920d8c37910e20ab40dd83430fa6216c41387470b9e17142ea85d31132226c443889703621dcc44788ab0ade1bbc37b86790e06108c207879516ce1fbc3da82750b0e28e427685b5087e258a207c56f0de2232c377841d085a103a211c507138e1ed2207c56f0df21aac37b8679112e209c3a3840f084510b613c8105144d108e512853108ba13ac0a488d2881f225c1b3837110b6209c3a388a90ade1bdc33c8a25027624220d8c89706861f4c11285730dde1bc437b8703119624dc33c840f06e2225c1a187d310b6209c3a3888f11561ed427684730a5614cc29c84650a0e2bd40d88a31082a20a2207c897111e22ac39487b4880b08942b943a781f6164c0414343874e0d0c1f3c25912dd0d0e5428343074e0f9c1fdc5d5110d0f9e0a2877286870e9c12c8342879302644f943a787920e9c2e18886879320241e483e702861e521f3c8090792015425e88708793226c1d3888710121dcc1e4809e87c7015402643c987ca0be21d3c809074e21c425e88fa874f202402a89970ee50dde1bb83a710e2173c4048055078b0d0c3b943a786ee0de647e86c686ef15b412c8373901201cc2df889a8687249c363433784961ed218cca3b0dd50c3e1118572861302a4051887100aa1dca16ac38b0e922bea163c00f05a90b0e25884af05672bf440642a58066031c4928ae882631034098423189721a5c57240c1872603041e340e78b0e08c44c080e701d21d02150c331000e0ae415e83a685230eb41a682d884ef1a2c3818b7284df09d41e242638b0e29ba128c07d0475091e2e685bf000508ce2cc8554845f0284357422187162bea10dc44107790796573816c834b09dc11781a50b65078e05086d083bf0ee41db80b70d2506862d885b703421b120ecc0730f72173c3d041a3803e2e420cdc58d0345040605486fd12d500f608d811d007a04020c7c4a30d8104f6583880682030e3c1c68100804f009c16382fc825b0e2c1e6842c82570d5c59d850e821f0774130828281e323f435740c583de283a02ac055025a03144ed80c507c601560968243018a034c0788221044e044c0f3810f048e13fc02a863e821f043c27f824507a1043e148810e8223077414140f181e204b42e18151025503c606285e301e204b4121829101a6020e0f6823b081e020a078c0f10221040e2e0879681e303140cd812d048603c409e814d02a20a942f185c3149a1f3c2b986ef0c661ec408180d50416221425684ed1181040e3d88103031e29a442e418f949a15cc378893711961bbc31981e9031e104c21b89f5073a1e2c43c837f0a7a158410481d910ca05a4443418f8e7e207c4eb8885095a063a0ecc73f10a6207c0f48413086e0e743c5837f070613244328909110e13bc58941d195020b520c7c5730dee19e429886f1126e232c3778633031e2bb419b868305a60dcc1048a970cf9066e2df812d097604b412181de825b0314096819b044e22840e6c3e30cdd066e062812d033603c42b981510df6233415386b3038a1eea0cdc0c5025a17c422b812d018a0fb4450412d828604b411385bf04e104b62e18a170b8604b40a880f1033615cc37d88cd16060a9a0dec82d09ee22420d8c5e11465067e0f388bc81e306c406280f113b203c4062879b0362090c0e881b10486067a0d8c1bd028603c406285e30f3609740d881cd03a325bc04e8834836303c406285e302a206c20cfc0f1018a178c12f87d904c2067c3fa41bd818a06f20e6c79b1142089c271825f0fb209842b987f50df607a4338862b047213640c08b2509f21eec44f81c5032506f60a883ec83631e6c30281a384ba169a0cfc1d91069063e258857511762d020bec5c308a503c615080f080ab07dc2df8054825b09742df81de82571fac12287b081e30a7c0c780f10223170c50b40f18222097c062856301e2178c1c083b10206170c2b9812b0dde1bc4321868b135205340cf8b7b13ce10ec15985bd025a05441aa81b10fd5044607885c3142e040c0d1814d076215cc377868b135218cc378812b018a09a4059817d0c0e279c30185ed05661a8c0a880b311960e041fd844d0122100c088412d84ba07a409641b381662dea0d8c0c504c6232c30185ed07f6178435181e3089a162c202860102c208ca0cfc1e704be296a0c7c18f0b862c5a0c7c18f04c2097c0cf85c3034705443e7419f83ce03142f1840e81e3170c2df80f0831f067c2e181510fd5020e041818e833f170c12f825302a2285c42886de8337170c2e085ca8257049c0958b7a8223178454b81110c01051e427814682fb0544429415d96562a9a0abc40d121d051e40d873b121104b60d98238821f07a4504810f025a08ec11c8b4703a201f45c0412d84a21e6c2df87988227089c11083e70fad043e2cb85990b36043c3aa879b164a0274190411182ba0832087c5970fb21e6c128896e818b044403982270ae61bec2fb86ef0c66050c24380c5134a)) (q (ReplayFast.packedGroup 6 0x11ec2b5400580161d44002801d0da201cc2df8834803b002c2e787508017012c02980510042246c005801d03461c4a00ec00b0096014c0288021123600740cf82230ae6007c39e86ef0c66043c4f185db053a067c0fc805300a2001412985930b860a6419b85e516c5007e005801f0baa1c9a00fc00b0096014c028802112360f341c586ed0ac21d54002812d0046007c1e181570876067c0fc829d04ca0a642c38b0d13c5007600e872680430e5c002801d0da20f8c002800b0b8620d200ec5d50017007400f80050dbe015c005802d0dce035420e80d7023200842b786f11196046c39e884d13e9046e00286e707ba1cc416487448233001436f811901a9035e00286df01aa035c08cc14b0da1035e002802d0dce1b7c06a841d004215bc37888cb126e0e6c29c818a8043008400e849f02fe075c0f640d5800a1c5c005801d003e2572016c00b003a007c009c0a701b9002e028804b00a6046c39e8645000a1b7c00580d71235002e00286df033e002c0f081db0c8a015c2b68397005a0fe41be80550e4e067c11285730de21bdc33c89371196004a016c05504b21c9a005c00b0ada191400286df02a21c9c0a2871700ae0fe408d802d0e79002e322800b01aa067c05680050dbe0544393811b0e7a08942b986f70cf21bc449b88cb00ae0f3c373801380420074002801302fe12fc26187450d7a0132009c71b144e1ccc00981bb03ae1d3408c874509da24b42398531066a0b4c15b4119895a1d12005c6450236067c11285730dde18cc02b856d0416083400583f90e7a001436f80d7828a1c5c0a88727005b09641cb8a150716012c011801f000a04645b781f702621862005c733000a1b7c322814f002604fc0d3823d0c96097c0a2871702a21c9c0cf82250ae61bec31585f70dde18cc029805100960bbc12d824113c6093400589ef01ad002e39980130092189c2fa85f9005a0004005871b055a06ec0c44241800a067c28d829a835b0b8c333816c823719142b6805707620fdc0cf80050dbe08942b986ef0c661a2c381811b0359086e256852e835b001441a815106e5062e23a87448237067c059844104360ee429e8535041a2a5424484fd0e9212fc5494057800a1b7c0cf83430c8a08942b986ef0d16062c08d80570046152c00f8541078e1cf40d6819f00a60144025844111ca181c4f1891b0b361bfc19841ad833e00142ca85990eaa23943ef418b8316067c1a18645044a15cc37888cb0dde1c0c00286df00a2008c00f8089035a1cf41e1843b028a0b5438b8561142a1d544c48455073a102412042d58112067c0fc8023003e00144808579168a1b9a0d6c089000a05144fa8a150e2d046e16a873d000a1b7c1a186450046007c1e181450e2e0544393805104b2046c2b081ad078d046e4c484550812046a16ac3430c8a001436f81510e4e012c029805105aa246c1a18645033e02cc0c582250ae61be435586ef0e061a2c31980050dbe1cac00982590b8a1d5422088e500ee086c13e827b08ba0ee44f185db04be05141bf853d0a6a0e1c11d87170752083454a840b0866122419884c906d10b561a18645000a1b7c002819f044a15cc377868b05a90dce2e2872685ab0154303872708820a6a0c5c0050dbe0d0c322819f044a15cc0c583730e790a6e2e288348317008c00f83c30876104c3778703000a067c029805100960ddc37380550e4e0a6c37685610eaa11544c485d303620cbc3a689e303160b521bbc023003e0f0c21d86f1126e1bbc3818633033e014c028804b12022b542b28561058201343aa8455131206c419789e3031625fc2da85b7041214cc260848109c611c43a2418b8a82151c029818a848301440258053033e06c44f1832f0a82151c208818b84be062c120437388261bbc345819f00a601440258005016605141b987171236116c1dc837f142a0ea214dc0510046007c2a285c505350dce22d86068687007400f80e2843f029c05741ed8e8a12b43a6419f8e3e014c0cf822d03da158c028821f052e1ab210fc71f003e008410a825f0e3e07b42ae8751033e158c3aa85870ace013432c85d30e9907b638f836f1179067e38f819f0e3e007c01080510096014c4f1821f03da159c2ae834305021d5400286d106ee1c5c4af837286ef1d5400286d106ee052c36f43778ea201341b9842b0346191411384c109c6230c3a241a387ca029c0d14373800a0f8c37343438d5a1c7a19bc05304aa239c11c84d903150c26259856e85ab15942b0804d0d3e1d520e1c033038506861b584171662110420f81490276295c0d0852e8507295c0d0852a83870f744f640af87160f4c1d4404d815e20240268887050621c402a8773038607a40a582d4809b02bc404804d05070a0c057880906860ddc36187d30612221c2e185d10f6a226c44b826d019a223a184c1c304a602bc40481e90296228c3ca4283815e20241b98309086a0a0a184c1c304a60cdc3ca80af10120c2420c811a866f02bc19b880886e702bc404887100aa1dcc0e181e90f6a092c16ac96d0f290a0e19b87948387070c44c80af06e5070e05788090fde070c4438283009b21c402a804d0b86226a141c0af10120d0c3e9842b04c207741bc80a70ee60f143778633050621f41e682d4878b0d0c3e980af061e20221bcc0af10120d0c3e9822304c207743a9887d06f2) (q (ReplayFast.packedGroup 6 0xade15b845b0ecd0ade15b87fd04b2249c35042b782961e2412e88170d41076e2308742828f076c4338457078e1d9c0a38837056e094c3f182590ffa1ea412181db10ce0bb40e284b314961b5c370868b119a2d643e381e706aa0d4c0b880d1042202ac1de884e878f0c5c0208047008a0c3418a82b704ba29d412c81430ff90bb62df8862856f0bb415b886285db076c20c42b783b6219c2c68147106e1704217885f0966103c2b784e30df2113c2d341db83b6218c03985cf0ff9076e0a3883703b60adc42f86a103d62e1c377870316ca097c17387c704da174c3fe42b789620d541ab83510f5213b447f86d90a51076e18b8315061a011c02280410e85051e0ed812d028d076e1fa87fd08a6062c08d88670f8e088c5b482ec828f051c15b884f078e0fd43fe845303b6212c22a84670ece0c5c18a830d008e011402083db13aa0ea453a846d829610aa1edc38f07b5119e1aa8353044e05442b9842b0dde137c1d443c7828e076c42583f50ffa028415042b787ea1ff40a381db109611542d481a307160f1c46e813508ce1d9c15b80a1060d0ade2bd82b70751119e05380af0af60ade1e6842a83b70fd43fe815d872e0f8a0a3c3f50ffa114c1aa835306a2076c42580550ece0adc0a383ef07ba213c1c0815d0d1e088c20e87c7064e1e2215bc3f50ffa076c42580550ece02643504147828e07ac350414790ce076c42581470b1a155422f885710ce0fd43fe84530f520adc22bc5c110bd0ade256846709da2c620a3c3f50ffa01543b38453062e0c541868047008a01042a7845702ba051c0d182b710be215c23386db11ea2e1441987c688cf12b41ab81b50f5105761aa835302b9115e2a982230f8e034405f82bc83b7219c1fa87fd08aa119c053857b03b611b442741db83460e2c0ed845688db114c1fa87fd08aa029c1aa835306a211b44b787c7044615cc37786f90d161aac1db837f0752104c22e842a88db0fd43fe8317062a0c3402380450082097453a814b07ea1ff422a846b814e0dde21588db06ed119e4338767085e116e1fa81510ff9115e16b83aa88ab0fa41f081510ecd114e1fa87fd08a3218c03984198b7e219a1fac3f50b9e218a1fac5d310be0fd4211856f0df21064227c6ab0826299a1fac317062a0c34023804500820fd220cc5d310be0964377844f0e06138c20c85a6889f0c5c18a830d008e011402086f70cf229841fac4ad0e850a0e5308282834b09241fa40fb8b0e0692041c0fb0105075e26181d681830f7406043f788ae0fda226c4570bb90f3622b845480070f3400143d987b2000a1eac3d500050fbe1f780028897114400143e587ca000a215c42b00050fc61f8800288671744001442f8b86000a216c5cd0005108e2ea800287c30f84001441986aa0d5c2c0858d0b62219a208c1570346015a207c4b312ae29820ebc1d713b90bb61368b64809b09d4176401d809a0072205c157034615e2204c1ef164d0fee08d893087f314cc45f43ed89fa0462120c12d048107ce0f38a3b0512274406e411783ce0342084c927014e0fac0fb855305720eaa001c00311160424402807307d9042600185cf111503060d180c08007045c40283f90212094c3f587b1110a07cc3e7800310d20c6646a8b848007045c1fc8a4d000507ce1fc810903e61b7c0fa8117017e0c6400141a7879e069a1fcc117100a1dbc02a886d07f609743c881430edd045e12c8109148a221408b84ed0f61045e12c83f90f9e1dbc11284ad0aea1bc449b88cb07f621b408b8a6901122bb416982cf0e7e207c42986df145211cc038853908ca2884462411784b2045c0fb43fb91fa1b7a1fcc25912de079c3d886df110a01ec27680d113c222ec58943f58272039a152c2a5003e2ba2142c25511cd08ee142823a809b0134017828885570aac1af80c381860852052c8d70a06129c16f849101490f5e317891c878b205c00443c38d16235c47443c1924e0022110c8fd00110016002822084df001413743a5800a0f5a154c00505510df6002846686f3001453c4377800a1bd210ec0050439074e00281d286e700144304031800a00c21afc00506bd0d960028afa82e700140b94343800a197215cc00505710afe00282be865700141954337800a250a196c00506590af600282bc864300141904289800a0a22194c00506510a16002828480b7001402d41f183e20022073c24901cd0cc61e783c08543001414e83070ec616a4001832106560cb4150809e860f001402a86e7065a0c1c37a81510d190c1e02a83068543115c1f2868d05410c1e50a81430e2d029616f84ab0a062a74055844f0149009e1b28026846311ec1fa404d8462013209ec47b02790bb6266804c8193032402642eb8a920132102c47b04090346068804c85cf2b9402642d5874a013210ec21d0099074e0e9804c856f12dc026429b860e013214cc557009900c6018804c84cb25d40264241919e013211ec49b009907b6289804c83c32a64026417382e601320edc5190099069e4a5804c83470b9c026419f8a2e01320b8c1710099062e2af804c82af1594026413189720132096c4bf0099046e2b3804c8233127402640d7892e013206ac4950099015e24c804c80a7124c02640518a2a0132025c47b08d900b6235804c804711ec176402188f6131a00fc47b05d5007645a804c8017) (ReplayFast.packedGroup 6 0x214106816500161c0c1dc8535152a13f406b849f04f609f45b586f90d561bec0a780490da6188c1ed86490d260e1c29c83b1056a1bdc33c86f1126e18ac13a826d020e03bc25b81a114ae0cfc1a083f5049a065c22740ef893e1434265847302622242005c0010882002c11280b30ae61bbc319868b0e0602141dc83bd041a14d42448a94810b14f410183b8801716a42b681f90762002c000827504da097c07786ef010a15ba077c0ef070216a42b681f90762002c000827504da097c220868b11ae1c0c4c389b703fe080c10385730de2078430a8085894602143f641e18a66121454a413b95c61f6a077c00104da09d42d4856d03f20ec4005825f00ee02162c9804103d22c3411c82310aaa021415e40778fce1d7402080a711fa01da05bc03312290006000831c8083094c12c87da800300041118225008209641c080ef08820ec405b86810d4a1bbc2b78a030956128c09d87070e1a19fc15a8987136e07ec23e87050c02161c2c28235083a0e6c22e806908b504ee12c838108822c6c4b385b7046a16142c1850b08fe107409d868f073601a419a8742816f00041118225008209641c080ef08820ec4345870315e20ad45b58987136e2c6c2db80b7046a142c23f841d0ade1bc437c88cb0d560e6c22e8069066a1152077c1e10b0e03bc18e83810002088c112804104b208d420e85d30f4a15bc37888cb073a27bc55441e181de0c740008223044a2bc4377856f0082174c3d240ef8002088c112831d00820bbc1cb8441076204b4077868b0e062bc415a89b7163616dc2c2858305ba0b8c27e82590cc2035c11a8351083a0ccc0f081f7011205e44fa82db060a1a141b0849481df1a040008223044a0c74020838104b203bc2c38235083a0e7404481f703d601da11ac0b90eae0a3c3ae40ef8002088c112831d00820964377856f0d4a1a04177838108820ec44b3870f0e0e1c34323867f056a261c4db80b7016a07ec17186010cc2196c30b82c7082a106c20e835101de1354231823501721dc2163c39d073611742378335058d01061c087250fee1d7c5c58a4f04a610743d087db0b0e077458d8af10e1e1a040a48647073a024c02044b789662dc4598431d863a00041128223096e23f425d82590ebd12ee00080a111fa088c266880704a61f6c58d870911ea2e1c25d87fa899b096447e431d8002088c112831d0e1223d42b784c98da2124416583790ec60ae436083ab09620fa4409431d963601dc25b82cb814e1d8a03bc9930fbd00fe403825906f61dc2000c54d00ee11041d886330d161c0c4d282b5115e259c2db897f016e14d42c2858309fa08242b983b702ca06a437c82dd091219b435580d706d2127c22e803f061a01240ef84550bf2188c19d82fd005600040b6403f88821c0c4b385730df21aac2c28633134a0ec434582b50b6e160c45780b712fe08240d48535076e12241b4845d02ca13f416e80d7093e1bdc33c866d0df618ac05a8b1b007e019c030814902a6017c17e833b06620c741a9835505da1934298869b0d92109416482cb09ea23440ac824d03210fee034845c807f00fc22083b10aee1bbc37c86f70d161c0c3558679056a259c2db80670a6a16142c183b706d20b8c22e86610cc60d44367833f0a6214321ccc3e505f10d7e05083208477161c2b786ef0e06259c3c785b5087e16cc27e8a390df219b438a87830cb205c451b85010d72182c1b4823d0c721e1a0f9c5c50f36108c2b786ef11ae1a2c2e9879703e615a408d878f0d4e11040b28831130d07ce0ea86a702ca2a7a0eac171153d074e0b883fa81e702841b283ad07c20b62006c00d0ef203cc43b81d3101e2c7412e85ee83a7096458e40f3801a1de402a880f08462b2c0a2879a804b0d7c0ea80f30475003646c802510922814012884907de00343cd81f3167107360f38171165a074a006c25d001900960e688a1004a21dc44a82c9096213243788937001a09743dd879b095213b444f8399083a10ca254c4b1095113260e688a1170e22521d1c13102e207b21ccc8cb126e0e6c1cc83a2898f232c49b8a90839b00340e68259101d009600680a706f207cc40784bf068e00941f244bf814e12ee01983e901c907ce12c800c812f026405f81f2811b02fc04b8a3b011a016a22dc33508b512e60f388548897052c22544b790021246248876a895f01ec373449d940613b45ad449b813e089c06640e981d203ac22c419f833e014414b449988e6231c22f81a4892f18bc2d844958d521172249c11b0811124612c8b7487af0f5c4a8448780e6089c04f4481881a0f3223dc257102d06960f3811b0aa901160ab838b0089010602081a4834301040d0446780822052073c04101cd116e0208a1c88b3010446240fd808203f222bc0411171115602086c488a701044f4427f808209fa0aac04102a911460208458889f010445b441980822bd2207c04115a500ee020803a87eb01044b143db808229621e3c041121103e602080f886af010451843558082177a1a9c0410bd10d4602086948663010433b4317808217b218ac0410c0501260208048861b01042fa42ed808219ca15bc0410bcd076e0208940828f10c41d640478eb201543d0404583460cc2020c3f50ffa114415b8a3f028e0fd43fe8317062a0c34023804500820d5c1a98351094e1ea40e281db0d75)))) (q (q (ReplayFast.packedGroup 6 0x16ec0b78099009d01de04b8021018e15a405d83cb026e026c1e980770dce0cac04683cd0e2e0ca40518a3a811b0234010809b07a60f8c063856901760f2c225800c817700842b485530a960e4c1a1409b812e008406380e3006600bc19e821102de05c405d805a80ef025c01080c707b20cf4108816f02e2026c02d8077017704dc00f8a06813700bc07140978bae0082046c0210ad2031c00481e701a2267c4bb8a7302de20cc1ee801f0da2013e41983d9018e0e4c046808714aa04bc20684810c7e03fa010c04f00421bac01783c90d95021650186f30175013e0f786ca80430084193878e80430024401888301a6027c17c801d82960f92009c81303de00243fd88c901a6004c01786eb1092027c15282f9107a0f942b780bd0dde25943f040138792204a004c00902f603dc017828901b2036c06380bf015605e4027805b0066007404282b90d960cb440984ab05be15bc377868b135613f44f381b90dce063456889308013025c0048085002600740c7894d0d821af45b081d7102500260bb800904260964156400980420a3412f8165010a007404b800d031e03bc2e98008804303740bb811480270084009813a809f0a2c0614013802605dc1554013829e05fc0b2809b003a0a943658813010a013c0558012829f026c1f48336804300840a7815587d20be20a7c021098621cc4378085003a27843788937118e13b43d64021804204ee04b86e680430074042856d013604ec41a85c9004104ee04d801d003e2ba409d86cb073202145a7801c827720ec409809b817e026c06e405f80be0f92042c13b029e021404b8812829f157400e80330386131454783f3004624d209dc0970db9021604280c701ee038c06e83df127902162e78084822b07d4156408592a603dc07180f701ba24f407b83eb010a0fc207bc179005e0a2410a408581ba17642e3855d133e0594006801d05de022407b86b7010903de04b86ca81cf04e407340ef8a0619642b7853311e1021642288730c12224203bc03307de038a02fc56f0c5e2662027c2df09560f0c2ff401d843a00740b8811b00be013c0f382e7012e0844146832d057e137414c405f83ce05ca013c001004e108c3c0402780be1d5c05982250ae61bbc31986f90cda1a2c38a8783000209b41ae8125041e22bc16e84890352112422380c90866127c3cb814d062a295c349802709c9017e00080d3006a1e0438b809f07ca10ac46d403584b20d12012c3ef1409002e11281b280030004136827501de017c03b8a130002097c1368275001600d42b786f90d561bbc345805f0de2232c13d813b0882093c2e9802500fe0fec1c0839b0c9e077a012c5d3049e164c0128797083a01fe1108872804b0ab40f8802480ef1d7c034c5d30ee9017e01a856f0dee19e437c86ab01de002c000827b04fa09d413684410b5215b428e814f00ce0fec1b884130a621134271805f0b26093c2d3405f8f3e13b43f6403f80fe094201ac0ef0016000413a826d04be110401a81ff007e18a434086a500be01dc586899300fa132202fc0410702017c09d8b0d1326022403e87f90b3a27d202fc235083a11741ce8a430a4e1494044810d0332264c3cf403f893e11043458703130e0ee41de80770a6a0b7454a84fd01ae164c02081e9161a264c11c807d065a06ba01ac0ef0016000413d827d04ea09b412f8441076215cc37786fb0de21be437b868b0e0618ac49b86ab0cf20ad45b58035152a160429985350b0a160c1db803f00ce017c1fd806905c619841a8833b067e107c2968477010a04ea034c3fb0826017c0a484b1096604ec04283550d9213cc034408588260cfc034c7b3032a06640c082430b4e08dc3c980f7037900fe349845505e6055201ac441000215cc377868b010a2dac1d882b50df21aac319849f01de002c13d827d04da13f42d681e1041a00d401f84b300d21a4c21e81a080d31104005849f0ae61bbc00085ad04da09d413e827b0d16021431984fd03c2083401a803f0a3e148c37d862b00be01a41a781990f3d01a62b98441000209b413e827b00161bbc34580850b5a18cc24f84fd03c2083401a803f0292017c28f8523095a1bec315825f0b2601a40c081150332090c1b141158302164c3d5836280d31bec31581950f6500fe22086ef0d162dac1d882b50df21aac37d862b039e143436786cd0daa198c34c86910cbe0c5c02f83fb007e01a4258811507661b8c23481610f66065419f84f2822b1be435583fb00c219b4377868b154e10f417b833b020d01a637c86ab07f61bc449b86ef0d1612d41718aa7076e10f40838539067e0cec23b403f8daa0c5c367866306d20db431b4035800211042b986ef0d162dac37c86ab01de09ec13e826d0626140401a845d00d20c3433d8375096200fa01ac00104da09f413d857308821bbc3458b6b0a02073c2d680850de2133c300838109a6002c24f84fd03c21bec0b184cb062618cc10680b507620ad431581fb0326065408a869d062e00d42f541cf80ce0c3431681ce83f71edc2e987a083c305941038abb01ad053e22086ef0d162dac1d882b50df21aac381814f0d26077c21e8ab30343140452b848302ab117420f8154829f1104377868b16d60ec415a86f70cf21be4355870303420552083c45d02921092077c44101661014377868b077a0b7431982250002) (ReplayFast.packedGroup 6 0x18ac38180e3063605040a980f3025600ec312843f0b0a16d414f82a304ce235c23081890322057c0ac86e311c60ff4178845c81ff088c1138b0b003e03f63b58757086a0402079c14102a60c52071c4b10ade038415882c508c21bbc46b811f01c613a425889c081e312c42b786f1126e1bbc345846111ae047c07082b1058a0b7c245843d11f206a407180e789d2231a071c4530661038623084b1129d036e20a839a818f06ac0944003800609ba027c8070b3e1694002804103c6013c27684ad06f20eb416080bb942215ba051c3790931013e40584070866028c3df804f0962128c3fd811b06f20c040e6404f81461efc0f385870176013c160813d08ea1b4408d845f11e502ee49b86f10176200c4e987fb058615ba05dc9370de21ac438189670ade097c25182e681471fdc39280011006274c1c580af0ff60eb43af82c30ade0b0411286ef0de21be43198703027e24dc33680e6811f071c4c740778ef200043b6406b8a060b84334866300ee25e4295806b06ce0c5c13e840e80ef139c2778a0b15860bb202cc0591002096c2a1405984ba016421a80e102010166451803d83d61b42002c03d000a05141e8404d8de2232c49b89bf011d011e1c982bc800b001421187a0807b00143d082590af900e61348a8a800b00e414e8047000a10843cf40398f5a00e43db8433000a1e7c181814b0ef500e63d680390b4200f428e84fb06920134080877a809b1eb401c85a1007a031c3d3851d09f60d240a5814307c2245c3ac403d8072028c28e80050f3e0a742b684d7064a16842d181e909b20de447b85b9089a03cc3574039800a1e7c2c982850ef611b42604005800a052c3bd804d014600e43ce8223007a1d642b986ef00b218cc05d87ae80b302a421a896907161e9c1d68b35018d00f612e8435072e00f2026c00502961dec14e87ad008e09740e44005800a10ac3d683e3085e1eea002c0e3085e1eec2c380a300721e741308223053a01643d680db0f4e0f5c02c87ad07c2161c05180390f3a088c09683a5000a1ecc3d78b850dde18cc02680bb0a8a244c3ac403d80ee1e9c1f487ad060602a421a80ff0b4e0ebc1d483490079039e0d88b490052098a070c47b0571036631082b6818f031c05180390f3a01dc3ac82250f6627fc3cf82530b26169c37780d90f5e03843dd85c5085e05443d040e180721e743ac80b30e061a2c31980a3044a1e8c38c8001084610cc3d087b709f609b40a68333115e04941078447089206a435c40d9818e1e7c12985930b4e0bbc1c5822f0521031e01c879d014601dc3ac82250f6627fc37c866d0de224dc37787030c660bbc3d1871904e602ec3d7838b018e1eec5a48263036209bc0018029058208bc1d64029835212c42ad897305fa0bd401480d881b701dc3ac80390f3a028c11287b313fe1bbc31980bb0f5e0e2c17787a102861dec52480a9075a0d2c08e40d98912182a063c5c50f42050c3bd80a90336170449c40bb80721e7405182250166043c28d80bb0f7501de3d980c70f7601dc05dc5c50f4101de05d80d9018e1eec01c879d014601dc21740d9818e1eec2c680a301761edc259821f0f5e034c01c879d0f461c642d3842f0b8a138c5c3836b0f421bbc37886f90dee088c319868b126e19b433c826b1322279429481c1056e0c5402485fd0da6029c06c82c1059a0eb454b802b06fe26ec28884d10e0103662388a7d08c21442063c0a305de087c3d780390f3a000404540bb843e1ebc05180390f3a10cc00085c10f75022e1f280e08097022c07e4039809600e4063804b028a02ea063c4230095006e173801b042d030e23085030e4611c4178852881330b04027c3790759012e06d87a7018e1eb43d080a3009616342c987bb0f661e7c258826701e229240a1875905f2017c00f404b818e1eb41bc87a1018e1eb406d87a70146012c3dd8099023615a425587af009e1d6411385770dde1c0c073879f04a603c2027c0a3014e013a04cc7a1018e1eb406d804b0f761e9c0f380a30aaa02643ac80a7025e007c027cb4f009d02660f380c70f5a15543d080db0f4e02643d080c70f5a0814061843502861dea061c0d90b4d0266051822703ce155422f80c306e60b543d983ad09620452025c1e7014615b42b185550232012c0618099025f079c15481710925012e2b1812f0eb2029c25c86af00961022097c0a3023215b4069842f07ee158c0f38373068d04663d381190ac6079c1b981e70d5e190402585ba8233079c2b1855508be028c061837307a60b543d98759075a12c4113811593fe0b0456740db8f42031c3d6815501b503fe2a5858f0b220b5c0a387f281ef10ac1f0837906c903be2d985b70a660ed2073c9bd1436038e21987b681b71d6407880d982862922063c04703ce1e840ae87bb0dd600bc2ac86af03ea27ca061c3650862109c3f9802d034902f60168232817729ac54640a38f7216fc0ec87ba807300243ac4037807200dc0ee80e681370514211409987ee10ba025c38f097a079c2b1858d13261554025832f09b603fc0f28213019605f42de4097857e046203bc2230486094c12e808d012e01dc2568b8e812f07140a58a48811b052c3cb40778aee1bec4668b5911c1013e1f2837680430b7401189e702362b0200fc021018e15a404d83dd009e007c0b8899e809f008404b807703de)) (q (ReplayFast.packedGroup 6 0x1df2013c0db0f32062c0ab879b004e1e3a024c049148d00fe014822d01fe00a401a8781049e164c06d879903d2264c38b803f010201f41438add0f3602f401381570f1d01c62c48700805301c43c080e70efe01c4014878080e3036c3cc839707c61e6c01a85c10f2e01543ab877f00e21df418786fb119a0412038c18b02e2102438b4035806a1e040388735006a1e0402a822d01dd01c603880350f02025402a826101f901c601a878101b61e6404a82230ae61bec46686ef0c66015415380710412077407e4071806a1e0407681530202147406d8799012a088c0a0871502d203cc0388456820300d43c080db0f32025411185730df623343cb8101020b21a400241018efe00d43c080ff80aa03ba07ec77f01df094c11a40ed806a1e041cb83e3085e1e6a04ac77d006a1e0403cc0550eae079c1cb83e30f361bac01783c90e2d01c630680db0f3215cc3788937119600d43c080550f061e4c38b88c3128a01c403c82d3012a289a01ac03501cf174c3cb4035806a00a43bf40358f2617143cd80db0f32128c211856f053a1e0c38a80e70efa00d4000835b00b1036e2e787810ada01cc2df879a811b023443740c785a603fa048c2d3012224b2050c0a101830c1c3b1408d823e201a042c1eb0d8101fe21583a9069a04ba03bc07f011a021403b81450f2d0236211807f901601dc046807f10e6202c1f186b280ff030403f877481830f94235407f901601dc0a1879680ef03043ba80771016015412e807e818309741e0408592521dd203bc257078901d635f86a680d7055c0608033025a0cda034c01f0f7d003e1c1843f0b0a0c44094856f0a0e1bbc37886f90e0609e446586ab0246043c51380db15d60fec15b865b0c2e003c082807511a2074407640678b0629b202ec75701661e3a015c771018a174c2e285cf0eea1de43bb805d005501960f4881d046208fa031c54102b1017617784ad02761c4409b875f00ca140c230806303f201742b4876d13c211040ad86ef0dee235c38182770cf203bc0938067018e09fa032c1370ebe16a409d80650eb601dc0ab815900d21d7412781e906fa264c3b1802d00fa2b72032c11b00b9018e256813b0eb6000414e87110ec2280c02cc4610a061bbc37b88d70e0619e43918505010a0b8403586690cc618c423385290a560dc40e5402b82761d9418486f70cf200ac08089f680571d9409d875b06121bdc33c86f90d5619b41b584ad00020a74388876100ca09f413d802b087e105c22e8757082a0162015c36b00c614042d7802b17060682032c13b0eb60c2437b86790df21aac33686f1126e1bbc381836b095a00043b0806d00ca14cc2c180630b5600ac17a847101fa0b92015c2c505920b341a883530cc217ec34d82e5020e00ac17d40638a5214bc23386630bfa0b9417a82fb059a018c01540658eb604ec18486ef0e0601b437b86790df219b41b584ad00021d842da85b3088a141c0af82f505fa0b9430580fd00c9057e16481610ed501a600280c50eb604ec388876102c21dac034827509da12b40af856f059e28420b0c259155d05662e987750ee20014062875b0b261d742c6877904ea1f0c199813b0e221d840af81590eed057e27684ad0ade1bbc37b87030cf228dc51c806d0d72071c1fa415d8c661c0c5a485b302ca0fb20acc5bf0b9e1de40a6c1370ebd031602e8777018a16fc3bc40c580ba1ddc09b85cf0ebd017609d87110ec205343af814f0ed605743ba80e70eba03141cf856f0dde1bc4381893702b21de451b8a390ee2075412f828900da01741ab8314818b05343af80c50b8a1de2062c15d0eea04ec50186ef0e0605343af80e70eba056c4c6876d04be03120aec14d0ba61d7a0adc4a70882161c5c94159829a17143af414f829a1d7c12c814d0ebe0f9c47e82ca829b080409d40c5818a1d8a0a3c0a1059504ee21784230ef204ec3af4137826e2c8c09dc771027610cc3ba413b800a13b403984ad0ade1bc449b809f08561d8c23c848f071e2a9209bcaaf013d04be1f0842b166d04ae0f181f68253125c2b74125800e0aea08fc0550ee1014602880d68233091c3af406786e2019c10d411583ba09d44c0410f967e0fec18a40b181620a0a014c0290b9e1e62080c4ed000903fe23082c9059e1142014c793005217143cd4035844a00d2014c0290845000e1c58002815b24dc4d6402981fe1df40148035806a1d5a014c0270f1e09d42c381dd0f061c54112840507ae1bbc37886f90c661c0c09f89370cda146c10481b104c602b40b284fd0a0208f43c3802905920b34162838881ff12b414e8a4f0e2e171421188fd0f361e340f984ad04be0a2402e823a81fb198c23340f18b8a0032073c28101c7094c1d3407989d213c41a8403b829612c42b780e105820b24078803b08c21bbc46b80c702a2010c16682b1023e18cc07f80fd003e2c2c0b4820f041201e454b8a8880771184258856f0dde235c08f80f3096215bc37788d708c2047c01d86210282054c15b403b896215bc37c86ab08c21bbc46b811f01c20ac416482c501e200ec24582f101c6123416686f1126e0404371810f01ce0d42071c65f01c60d442c1842508ba05042298390821f10041fe845c8203056c54b816a81c7100c1ff845c810b10fc561403b810a12c42b780e1058a0b3423086ef11ae047c37c86ab0df6) (q (ReplayFast.packedGroup 6 0x7c01c80570ff601e4042801d09da0c2437889370952015202bc039003e0014068800d00f2015c042c1450ebd015e029801d095a13b401e805581ce013e0278b8a807b00cc177801d083a15bc37786fb0de21a2c31588cb098e0b0414d880313ea2e2c1218089012e00f2029c49d003900f60a4810d01ba06640cb80ab033a046201cc09f003d00d624e800c80470c2c0118304803f0014006801f010a00d43af8407022613b4256803901ce009c028896f0f7e00f42024039806a044c20380850ebe007c00280d1001a127407c80390f7e048c4b74039895a13b420286f70cf2023c20286f70cf21bc449b88cb0dde1a2c3198225095a13b43fb88c10c7611cc04887fb08be1194096811d00ae014c0b284fd041a271c0ed4035810a003400f856d000a034408980cd00ee016c02a803501b62c2c2768b8502821bdc33c810f1322230c5c286f1126e1bbc31988c11452266c01c4055819a01dc0e2811301ce0154046875b170a1bec466843904690216042809982262e2a042c01f000a00340898229017225bc1228b0b04c2036403cc0cd00ed007e00280d1003a044c03c8099010a01540738051003d0216089808514e10266089801d001a029447780e71242026200fca71003e07da052c10911dd02661ac8612812f0484221898680930b3c263403980720122046c0f30189021604e80c080f303f4066889c80b700342568076807b1bc449b809908f100d601a896e8077059c22c402f87de00cc18f40258452009200ec03d101900360068807084600740068807161e0214495401d803a05143b8401d801a201c12c837a801b0034449807301f9003614e801d011a00341ca87ec801b00ec002800d0fa2088c13080a4801b0a7400e8079011a079c0798097003a0a74046807901fe003402d802f07921b0200ec03b003a050c3b8401d816e029c01d8379003a0ea205bc42b029600ee042829d0076044c0fb4097816e086201dc22900a2023200fc0d303d60302009c08300e60a7401d8227024a0534053837900260fa4094401381060494089825308da01cc041829d044e05340538379043e0eb41d482c107ca025c00f82d9064202fc08b801301c225544fc409780e6088c2b684a50f7a05d43e6403b812e00ec04180510226009c05ec379075a0d2c05e403b8076001403980a59292092c0a582a70866071403b403b84da097c041803b022601444b7855102622c3201dc26704da025c01d8143067100ee133825f00e600140f382e701c623243f087ed007615c421981430dde01dc05285f2826303d4374412f804e01444e94097812e04bc041403f879e01ac01f412f853a05440a683e9014e04941bc81298b4a0ea2092c8fd0541025e07b8082800f0494003809681b7036c3af875b04461dda093c2590a41043e25681b482071b440b885ba80470f740114045887602ac132403f871600fc022840b026a15ec08140af821e02ba08cc3810d260eea01ec03d0232293a091c6d100f6045a01ec03d023e046621681450231047e04e86d0815f02bc412403d807a07da08ec2dd034622c44014027886a009a089c25d004d044612b8026813b0274013410f886e009a07ac0f5004d041e2d4844c820b16a414b41038b520f32080c5a909b90036149800c81ff0a5400640fd8b7e003207cc18b001903ce2b1800c806f092401b402187620082032c59300c903be24880e681db079c17340db8226036a041c3e30105039e041880081b71efc11582251019036611181c514be2e1206ac43300ed0346217800c819f03640b640cd8b820032041c0830afe009a041c083013f00340a5842e810721bc04f87e704a6020c0678433000a01dc24380cd0496150c01340cf813e1f9c06782550a85033e0a580268107027c3f382530b26097c13680830f95027e04f82450009027e0678151013d033e039897d04ce21bc24d800480d70fa4035400f882a003a064c225080a032437740bd823a009a05bc0bf0d8102be214802681530e342c881a4814315142a7858702b9025613a8110810305c408d890680fb06140c3845880f3201c1f1886e80bf0b2416782d301f1017623184e908e50146054802680530f74035402780521e34013829d149e0c8a013c7810f2601743cd800501b61e64028805f004e128c37b8679074210cc3cb405f8f02017c0a8875680bf1e4c01380db0f321e04002802900761e1c25f878c80bb036c3cc8793004e118425180510de224dc23980050f2613b4081405181b61e643c98b43004d00d605380a0804f00a43c6832304a61e04014878d006a1e5c098877f004e1df408d81e705ce05c406883a3039a04cc0cf80cf01aa035c1d283bf05fd009e3c980290f1a036c3cc822304c207742b986ef0c66082c055802709621e1c05b805d007f0e2c0d3402780521e34098802701b61e64111826103ba15cc3778633041205940f680cf007e029c1bc80af07521e3c1f4805f05d201443cd403f8eae054421940358f2600d43c080db0f3200a43c683230486292412984ed038a1dfc01f877d0236079c173817104be01e432b86db16be14ac0a784fd0926084415f829880f3079c068813300521e343c080db0f321ad447a80a30ae616341138297029e06dc175403f86322d6201ac0db132a1e62014c035007e1df4014807903a61e0203cc03f00f2) (ReplayFast.packedGroup 6 0x50006108c00180090046007428e805b001a2e1c1b586f90cda005400e800d004613b4004801f170e1bc412c80ad0a3a016c1b586f70cf214a427e8937002e002c01c88fd00020afc00d80a907ce05c408d80a306be163c003400b803a003401184ed00122e1c37880ad002e03bc000801b07ce12bc08b4001801a008c276836b0a3a007402d801f170e1bdc33c8531037614a42808021011e1bc449b806f0df21aac33686ef0e06005c000813f0c3a015a001c01f0026008c00e851d00b60034276856f0de224dc00880e70006079c051859f0255000e00f801d001a008c28e805b0012004c00584ed001e04ec2b7801101ce1bbc177856d0f7e036c00181e300310086011801f003a147402d803f0019006621587db098201fc1c786d0800718cc04a80031005005e37b86790de224dc37788d70046007c00e851d00b6003427680c28023007400680230a3a016c30f8008801f0bbc02280268017007c00e856d00461474083400980160024211400b8012007c00987fb00161efc008800f03ce007c009801d0046147400689e10dde1bc43458937002e03b408b812d02e2046c099801910062864010899301ae06dc0824019825a104411e802d036e040200bc023003a19540064011803e004c01787be8017007c00987fb0012002c007c0f701cd002e006801d0046007c28e805b0ada07e400780db0ae21bdc33c86ef0d16002409d80130ff613b401a812d023a0044401800b0166032422485af13ce09ec29581c70d25004600e80230a3a016c2b886f1126e1bbc3818023003e007428e805b001a13b423983f908be011a007c01f00261fec00483ef0066003c07380a701c9003e00f80131716010413a81dd0b0e090c3fd803300120fbc01287250fee008c00e851d00b600341cb804f025a00a44018381126a15bc16e86ef0df61bc4321868b0e06015403888cb15022bbc07d8037154e02d430780eb01d227ec02f809300c20042004c017001e0964011801d001a13b400480190036079c1f3802b16ba045c03d808080572d7408b80310075006e12c8b330f950066006802309da007428e805b04b200242b786f1126e00ac00c801b1616079c1f3809d16ba0202015c02b0eb6018c2a284988033007412c800900460034276801900362c2c1f3809d16ba00c4409401b803a008c28e805b001a13b4026856e803300ac2b4875a80130024168400f802e007c0098023003a147402d800d0ff61efc0f38019029a003c0738b1f0255003e011800d09da147400e805b003e15bc37b8679011e1bbc38188d70d161bc400987250fee003c024801b100611040588b7c8037079c00f80130fee008c00683b10ad2006c12f806705da198c17087230205006627681551716039c52780530079005e028805904b2007c00e8001002e0064025886a8033096400c873711fa194201fc507138d0066011801d001a13b45ae81f90046007c00e851d00b6003427681570056101411286ef0de21bdc3198703027e24dc33c8473011e117c232837d00321f8401f87e680332d2451b80ce802f01640288259003e0074011851d00b615bc37786fb0c6617dc021801700321c4455a82250e420e1450f405180b20964493801f003a0004157865110261b2c028802880b3007c00e800103f2004c011851d00b600343fb87250ff6200c02e814d080a016401f804301cd01762768b8b149e014c035803d01cd015e46983c71592105c12f81110559011e1ea8047048100d600e803500450146011801f003a147402d800d09da230c0858af3037e071c35886b511ae1c0c36d86a712f207f41b3840e80870074006802309da147402d801f0ade1bc449b806f001e1bdc33c808f00921bbc38183f914520d5c51e80430831012e47e86ca803b007c025801c809f0034011801f04ea01d400c8050803b007c0278073003a026c09340558c66190c3458ab5022a04e41dd8183035901460068023094211840ee801f0b0e13b44c6807501be1c1c38581670c0219ac063404f84e2007c025c0730b9e0072022c2c90175009e04580e68047035403b8027028a008c00f805501de011401cc25902c223f40a3837900720ae400083ab07a61b2a022c01f0026008c0778055009e0532011c5d3004e051400f8397010605345c5801f072e020c02a80270082090c00f83970106003402287fb098600cc0118029100600043df811b0399008e00f8587072e020c00687f70e4a01143fd841d08c2128c2b786ef0de21be43218a83126e012453f86ab027a0b04169802300fa0d8408a8ab700d1011620e895a8077032c40940278ba6007c009811300aa015c0138b09023e25ba013c01f0002200c089803b01ce0144013812f017900ee01d801f001a1014378893711961bbc0008803044a1c9408f80450ff612c44ad82c900920244486841500950116345811d008a264c3ed40458e0618cc13a81b10a360284022403b823e003400f84050de2128c0248461126e232c37787030c660004401822503f2044c39287f716ba017404884e300761f6c0f484c1015e1b441c980f5161a021c03284e102662d5a01dc58704ea29fc5a4806d0075015e2e9801f002602640a6405580ee007c03985d30565012620d84f1009100e601c836f136900e600487ca803f03c4068800d000a))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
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
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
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
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h16 h44 h58 h59 h62 h64 h82 h84 h90 h92 h122 h126 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u80 := (R u16 Z758 16)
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
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2226918 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4070,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1349,(R u37 Z2287 37),Z3382⟩,⟨⟨(R u65 Z422 65),Z4144,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1580,Z2601,Z3707⟩,⟨(R Z651 u69 69),Z1859,Z2808,Z3875⟩,⟨Z1023,(R u57 Z2067 57),Z3105,Z3965⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4090,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1400,Z2347,Z3501⟩,⟨⟨(R u90 Z476 90),Z4166,(R u90 Z476 90),(R u90 Z476 90)⟩,(R u16 Z1612 16),Z2648,Z3756⟩,⟨(R u16 (R u7 Z710 7) 16),(R u101 Z1890 101),Z2862,Z3907⟩,⟨(R u7 Z1137 7),(R Z2142 u58 58),(R u128 (R u126 Z3198 126) 128),(R Z4002 u86 86)⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z4108 u114 114),(R u7 Z306 7),(R u7 Z306 7)⟩,Z1499,Z2388,Z3585⟩,⟨Z523,Z1712,(R u84 Z2691 84),Z3789⟩,⟨(R u16 Z768 16),(R u37 Z1914 37),(R u121 Z2935 121),Z3926⟩,⟨Z1191,Z2217,(R u128 (R u126 Z3292 126) 128),Z4036⟩⟩,⟨⟨⟨(R u16 (R u7 Z339 7) 16),Z4125,(R u16 (R u7 Z339 7) 16),(R u16 (R u7 Z339 7) 16)⟩,Z1554,(R u57 Z2490 57),Z3644⟩,⟨(R Z596 u92 92),Z1787,Z2748,Z3832⟩,⟨(R u1 Z830 1),Z2011,(R u121 Z3037 121),Z3946⟩,⟨(R u57 Z1251 57),Z2260,Z3319,Z4053⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),Z4074,(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81)⟩,(R Z1363 u59 59),(R u101 Z2304 101),Z3388⟩,⟨⟨Z440,Z4149,Z440,Z440⟩,Z1584,Z2613,Z3713⟩,⟨(R u16 Z656 16),Z1869,Z2817,Z3883⟩,⟨(R Z1049 u5 5),Z2086,(R u57 Z3123 57),Z3969⟩⟩,⟨⟨⟨Z159,Z4094,Z159,Z159⟩,(R (R Z1418 u20 20) u26 26),(R u126 Z2365 126),Z3527⟩,⟨(R u90 Z485 90),(R u128 Z1636 128),Z2653,Z3760⟩,⟨(R u7 Z723 7),(R u101 Z1896 101),(R Z2880 u64 64),Z3912⟩,⟨(R u7 Z1148 7),(R Z2166 u122 122),Z3211,(R Z4006 u86 86)⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4113,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1508,Z2401,Z3599⟩,⟨Z531,Z1726,Z2700,Z3810⟩,⟨(R u16 Z773 16),(R u101 Z1937 101),(R u121 Z2939 121),Z3930⟩,⟨Z1202,Z2221,(R u128 Z3299 128),Z4040⟩⟩,⟨⟨⟨(R u16 (R u7 Z343 7) 16),Z4131,(R u16 (R u7 Z343 7) 16),(R u16 (R u7 Z343 7) 16)⟩,Z1558,Z2511,Z3651⟩,⟨Z605,Z1813,Z2760,Z3839⟩,⟨Z935,Z2026,(R u121 Z3041 121),Z3950⟩,⟨(R u121 (R u90 Z1268 90) 121),Z2264,Z3324,Z4057⟩⟩⟩,⟨⟨⟨⟨(R Z61 u18 18),Z4079,(R Z61 u18 18),(R Z61 u18 18)⟩,(R Z1367 u59 59),Z2325,Z3425⟩,⟨⟨Z455,(R Z4154 u114 114),Z455,Z455⟩,Z1592,(R Z2619 u59 59),Z3722⟩,⟨(R u16 Z665 16),(R u37 Z1875 37),Z2832,Z3895⟩,⟨(R Z1097 u18 18),(R u121 Z2102 121),(R u126 (R u121 Z3137 121) 126),Z3973⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4098,(R u84 Z186 84),(R u84 Z186 84)⟩,Z1470,(R u126 Z2372 126),Z3551⟩,⟨Z500,(R u37 (R u1 Z1666 1) 37),Z2661,Z3775⟩,⟨(R u71 Z746 71),(R u101 (R Z1904 u69 69) 101),(R Z2885 u64 64),Z3916⟩,⟨(R u71 Z1169 71),Z2170,(R (R Z3232 u59 59) u64 64),(R Z4010 u86 86)⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4117,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u90 Z1532 90),Z2414,Z3613⟩,⟨Z541,Z1730,(R u37 Z2714 37),Z3823⟩,⟨(R u16 Z777 16),(R u37 (R u7 Z1962 7) 37),(R u121 Z2943 121),Z3934⟩,⟨(R u84 Z1213 84),Z2252,(R u128 (R u126 Z3304 126) 128),(R Z4044 u114 114)⟩⟩,⟨⟨⟨Z387,Z4135,Z387,Z387⟩,Z1563,(R Z2562 u58 58),Z3663⟩,⟨Z626,Z1819,Z2772,Z3859⟩,⟨(R u84 Z952 84),Z2031,(R (R (R Z3074 u58 58) u59 59) u64 64),(R Z3954 u114 114)⟩,⟨(R u121 Z1280 121),Z2268,Z3333,Z4061⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4086,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1390 u92 92),Z2336,Z3469⟩,⟨⟨(R u90 Z469 90),Z4159,(R u90 Z469 90),(R u90 Z469 90)⟩,Z1604,Z2644,Z3743⟩,⟨(R Z699 u80 80),(R u37 Z1882 37),Z2843,(R Z3901 u86 86)⟩,⟨(R Z1102 u18 18),Z2126,(R u121 Z3149 121),Z3977⟩⟩,⟨⟨⟨Z264,Z4104,Z264,Z264⟩,Z1495,Z2377,Z3577⟩,⟨Z514,(R u101 (R u65 Z1692 65) 101),(R u84 Z2680 84),Z3782⟩,⟨(R u16 Z761 16),(R u37 Z1908 37),(R u57 Z2926 57),Z3922⟩,⟨Z1177,(R (R Z2193 u44 44) u59 59),(R u128 Z3244 128),(R Z4014 u86 86)⟩⟩,⟨⟨⟨(R u71 Z332 71),(R Z4121 u114 114),(R u71 Z332 71),(R u71 Z332 71)⟩,(R u126 (R u90 Z1539 90) 126),Z2437,Z3619⟩,⟨Z574,(R (R Z1761 u66 66) u114 114),(R u101 Z2736 101),Z3827⟩,⟨(R u1 Z823 1),(R u101 (R u71 Z1988 71) 101),(R u121 Z3027 121),(R Z3941 u86 86)⟩,⟨(R u84 Z1227 84),Z2256,(R u128 Z3308 128),Z4049⟩⟩,⟨⟨⟨(R u1 Z401 1),Z4140,(R u1 Z401 1),(R u1 Z401 1)⟩,Z1569,(R (R Z2567 u18 18) u58 58),Z3675⟩,⟨Z637,(R Z1842 u44 44),(R u126 Z2793 126),Z3863⟩,⟨(R u84 (R u82 Z999 82) 84),Z2036,(R u128 Z3083 128),Z3959⟩,⟨Z1341,Z2275,Z3351,Z4066⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4071,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1353,(R u37 Z2290 37),Z3384⟩,⟨⟨(R u65 Z424 65),Z4146,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1581,Z2604,Z3708⟩,⟨Z652,Z1866,Z2811,Z3880⟩,⟨Z1025,(R u57 Z2070 57),(R u57 Z3116 57),Z3966⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4091 u114 114),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1401,(R Z2353 u62 62),Z3505⟩,⟨(R u90 Z478 90),(R u16 Z1614 16),Z2649,Z3757⟩,⟨(R u16 (R u7 Z713 7) 16),(R u101 Z1891 101),Z2866,Z3908⟩,⟨(R u7 Z1139 7),(R (R Z2143 u44 44) u58 58),(R u128 (R u126 Z3199 126) 128),(R Z4003 u86 86)⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4109,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1500,Z2389,Z3589⟩,⟨Z525,Z1723,(R u84 Z2692 84),Z3791⟩,⟨(R u16 Z770 16),Z1931,(R u121 Z2936 121),(R Z3927 u114 114)⟩,⟨Z1196,Z2218,(R u128 (R u126 Z3293 126) 128),Z4037⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4126,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1555,(R u57 Z2493 57),Z3645⟩,⟨(R (R Z597 u80 80) u92 92),Z1788,Z2753,Z3833⟩,⟨(R Z833 u18 18),Z2022,(R u121 Z3038 121),Z3947⟩,⟨(R u57 Z1253 57),Z2261,Z3321,Z4054⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4075,(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z1364 u59 59),(R u101 Z2311 101),Z3390⟩,⟨⟨Z444,Z4150,Z444,Z444⟩,Z1585,(R Z2615 u59 59),Z3716⟩,⟨Z659,Z1870,Z2824,Z3884⟩,⟨(R (R (R Z1072 u69 69) u81 81) u86 86),(R u121 Z2093 121),(R u57 Z3124 57),Z3970⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4095,(R Z162 u20 20),(R Z162 u20 20)⟩,(R (R Z1420 u20 20) u26 26),(R u126 Z2367 126),Z3534⟩,⟨Z493,(R u128 Z1641 128),Z2655,Z3762⟩,⟨(R u7 Z725 7),(R u101 Z1898 101),(R Z2881 u64 64),Z3913⟩,⟨(R u7 Z1149 7),(R Z2167 u122 122),Z3225,(R Z4007 u86 86)⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4114,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1514,Z2404,Z3602⟩,⟨Z535,Z1727,(R u37 Z2703 37),Z3811⟩,⟨(R u16 Z774 16),(R u101 Z1938 101),(R u121 Z2940 121),Z3931⟩,⟨(R Z1203 u20 20),Z2222,(R u128 (R u126 Z3301 126) 128),Z4041⟩⟩,⟨⟨⟨(R u7 Z344 7),Z4132,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1559,(R u121 Z2525 121),Z3656⟩,⟨Z609,Z1814,Z2765,Z3840⟩,⟨(R Z938 u20 20),Z2028,Z3050,Z3951⟩,⟨(R u121 (R u90 Z1271 90) 121),Z2265,Z3327,Z4058⟩⟩⟩,⟨⟨⟨⟨Z88,Z4080,Z88,Z88⟩,Z1384,Z2329,Z3427⟩,⟨⟨Z458,(R Z4155 u114 114),Z458,Z458⟩,Z1597,Z2641,Z3724⟩,⟨(R u16 Z668 16),(R u37 Z1876 37),Z2833,Z3896⟩,⟨(R Z1098 u18 18),(R u121 Z2106 121),(R u126 (R u121 Z3138 121) 126),(R Z3974 u114 114)⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4101,(R u84 Z187 84),(R u84 Z187 84)⟩,Z1472,Z2373,Z3572⟩,⟨Z503,(R u37 (R u1 Z1672 1) 37),Z2664,Z3776⟩,⟨(R u71 Z748 71),Z1905,(R u57 Z2923 57),Z3919⟩,⟨(R u71 Z1171 71),Z2185,(R (R Z3233 u59 59) u64 64),(R (R Z4011 u86 86) u114 114)⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4118,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u126 (R u90 Z1533 90) 126),Z2430,Z3614⟩,⟨Z546,Z1732,(R u37 Z2716 37),Z3824⟩,⟨(R u16 Z778 16),(R u37 (R u7 Z1971 7) 37),(R u121 Z2944 121),Z3937⟩,⟨(R u84 Z1215 84),Z2253,(R u128 (R u126 Z3305 126) 128),Z4045⟩⟩,⟨⟨⟨(R u1 Z389 1),Z4136,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1565,(R (R Z2563 u18 18) u58 58),Z3665⟩,⟨Z628,Z1824,(R Z2774 u62 62),Z3860⟩,⟨Z961,Z2033,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z3955⟩,⟨(R u90 (R u82 Z1319 82) 90),Z2269,Z3337,Z4062⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4087,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1391 u92 92),Z2340,Z3472⟩,⟨⟨Z470,Z4161,Z470,Z470⟩,Z1605,Z2645,Z3746⟩,⟨(R Z701 u80 80),(R u37 Z1885 37),Z2856,(R Z3902 u86 86)⟩,⟨Z1129,(R (R Z2138 u44 44) u58 58),(R u121 Z3150 121),Z3979⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4105,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1496,Z2382,Z3578⟩,⟨Z515,(R u101 (R u65 Z1698 65) 101),Z2681,Z3784⟩,⟨(R u16 Z762 16),(R u37 Z1910 37),(R u57 Z2927 57),Z3923⟩,⟨Z1182,(R (R Z2194 u44 44) u59 59),(R u128 Z3246 128),(R Z4016 u86 86)⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4122,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u126 Z1542 126),(R u16 Z2439 16),Z3620⟩,⟨Z581,(R (R Z1763 u66 66) u114 114),(R u101 Z2738 101),Z3828⟩,⟨(R u1 Z825 1),(R u101 (R u71 Z1997 71) 101),(R u121 Z3028 121),Z3943⟩,⟨Z1235,Z2257,(R u128 Z3309 128),Z4050⟩⟩,⟨⟨⟨(R u65 Z415 65),(R Z4141 u114 114),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1571,Z2594,Z3689⟩,⟨Z644,(R Z1843 u44 44),(R (R Z2802 u86 86) u114 114),Z3864⟩,⟨(R u84 (R u82 Z1008 82) 84),Z2054,(R u128 Z3084 128),(R Z3961 u86 86)⟩,⟨Z1344,(R u37 Z2278 37),Z3352,Z4067⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4072,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1355,(R u37 Z2291 37),Z3385⟩,⟨⟨(R u65 Z431 65),(R Z4147 u114 114),(R u65 Z431 65),(R u65 Z431 65)⟩,Z1582,Z2606,Z3710⟩,⟨(R u16 Z653 16),Z1867,Z2813,Z3881⟩,⟨Z1028,(R u57 Z2074 57),(R u57 Z3117 57),Z3967⟩⟩,⟨⟨⟨Z141,(R Z4092 u114 114),Z141,Z141⟩,Z1404,(R Z2354 u62 62),Z3519⟩,⟨Z479,(R u16 Z1620 16),Z2650,Z3758⟩,⟨(R u16 (R u7 Z714 7) 16),(R u101 Z1892 101),Z2871,Z3909⟩,⟨(R u7 Z1145 7),Z2144,(R u128 (R u126 Z3200 126) 128),(R Z4004 u86 86)⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4110,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1502,Z2392,Z3591⟩,⟨Z526,Z1724,(R u84 Z2693 84),Z3792⟩,⟨(R u16 Z771 16),(R u101 Z1932 101),(R u121 Z2937 121),(R Z3928 u114 114)⟩,⟨Z1197,Z2219,(R u128 (R u126 Z3294 126) 128),Z4038⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4127,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1556,(R u57 Z2497 57),Z3647⟩,⟨(R (R Z598 u80 80) u92 92),Z1791,Z2754,Z3835⟩,⟨Z917,Z2023,(R u121 Z3039 121),Z3948⟩,⟨(R u57 Z1254 57),Z2262,Z3322,Z4055⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4076,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1365 u59 59),(R u101 Z2317 101),Z3413⟩,⟨⟨Z447,Z4152,Z447,Z447⟩,Z1586,(R Z2616 u59 59),Z3718⟩,⟨(R u16 Z663 16),(R u37 Z1873 37),Z2829,Z3885⟩,⟨(R (R (R Z1074 u69 69) u81 81) u86 86),(R u121 Z2096 121),(R u126 (R u121 Z3132 121) 126),Z3971⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4096,(R Z164 u20 20),(R Z164 u20 20)⟩,Z1447,Z2368,Z3545⟩,⟨Z496,(R (R Z1653 u80 80) u92 92),Z2658,Z3763⟩,⟨(R u71 Z742 71),(R u101 Z1899 101),(R Z2883 u64 64),Z3914⟩,⟨(R u71 Z1163 71),(R Z2168 u122 122),Z3226,(R Z4008 u86 86)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4115,(R u71 Z320 71),(R u71 Z320 71)⟩,(R (R Z1523 u26 26) u62 62),Z2406,Z3604⟩,⟨Z538,Z1728,(R u37 Z2710 37),Z3820⟩,⟨(R u16 Z775 16),(R u101 Z1939 101),(R u121 Z2941 121),Z3932⟩,⟨(R Z1205 u20 20),Z2250,(R u128 (R u126 Z3302 126) 128),Z4042⟩⟩,⟨⟨⟨(R u71 Z367 71),Z4133,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1560,(R (R Z2537 u81 81) u114 114),Z3658⟩,⟨(R Z620 u5 5),Z1817,Z2766,Z3854⟩,⟨(R Z940 u20 20),Z2029,Z3052,Z3952⟩,⟨(R u121 Z1274 121),Z2266,Z3328,(R Z4059 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4083,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1388 u92 92),Z2330,Z3439⟩,⟨⟨(R Z461 u26 26),(R Z4157 u114 114),(R Z461 u26 26),(R Z461 u26 26)⟩,Z1598,Z2642,Z3733⟩,⟨Z672,(R u37 Z1879 37),Z2837,Z3897⟩,⟨(R Z1099 u18 18),Z2112,(R u121 Z3142 121),Z3975⟩⟩,⟨⟨⟨Z259,Z4102,Z259,Z259⟩,Z1473,(R u126 Z2374 126),Z3574⟩,⟨Z509,(R u37 (R u1 Z1677 1) 37),(R Z2670 u20 20),Z3778⟩,⟨(R u71 Z749 71),(R u37 Z1906 37),(R u57 Z2924 57),Z3920⟩,⟨(R u71 Z1172 71),Z2188,(R (R Z3234 u59 59) u64 64),(R Z4012 u86 86)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4119,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u126 Z1536 126),Z2432,Z3615⟩,⟨(R u16 Z547 16),Z1735,(R u37 Z2719 37),Z3825⟩,⟨(R u16 Z779 16),(R u37 (R u7 Z1973 7) 37),(R (R u121 Z2945 121) u122 122),Z3938⟩,⟨(R u84 Z1225 84),Z2254,(R u128 (R u126 Z3306 126) 128),Z4046⟩⟩,⟨⟨⟨(R u1 Z392 1),Z4137,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1566,(R (R Z2565 u18 18) u58 58),Z3666⟩,⟨Z631,(R Z1839 u44 44),(R Z2778 u62 62),Z3861⟩,⟨(R Z969 u81 81),Z2034,(R (R (R Z3076 u44 44) u58 58) u59 59),Z3956⟩,⟨(R u90 (R u82 Z1331 82) 90),Z2270,Z3338,Z4064⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4088,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1392 u92 92),Z2342,Z3486⟩,⟨⟨(R u90 Z472 90),Z4162,(R u90 Z472 90),(R u90 Z472 90)⟩,Z1606,Z2646,Z3749⟩,⟨(R Z704 u80 80),(R u37 (R Z1888 u5 5) 37),Z2859,Z3905⟩,⟨(R u7 Z1132 7),(R (R Z2140 u44 44) u58 58),(R u128 (R u126 Z3187 126) 128),(R Z4000 u86 86)⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u69 69) u86 86),Z4106,(R (R (R Z296 u66 66) u69 69) u86 86),(R (R (R Z296 u66 66) u69 69) u86 86)⟩,Z1497,Z2383,Z3579⟩,⟨Z520,(R u101 (R u65 Z1703 65) 101),(R u84 Z2682 84),Z3786⟩,⟨(R u16 Z764 16),(R u37 Z1911 37),(R u57 Z2928 57),Z3924⟩,⟨Z1184,(R (R Z2195 u44 44) u59 59),Z3263,Z4034⟩⟩,⟨⟨⟨Z334,Z4123,Z334,Z334⟩,(R u126 (R u90 Z1545 90) 126),(R (R Z2456 u44 44) u64 64),Z3632⟩,⟨(R (R Z593 u80 80) u92 92),Z1765,(R u101 Z2742 101),Z3829⟩,⟨(R u1 Z827 1),(R u101 (R u71 Z1999 71) 101),(R u121 Z3029 121),Z3944⟩,⟨(R u57 Z1248 57),Z2258,(R u128 Z3315 128),Z4051⟩⟩,⟨⟨⟨(R u65 Z418 65),Z4142,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1572,Z2597,Z3690⟩,⟨(R Z647 u69 69),(R Z1844 u44 44),Z2806,Z3866⟩,⟨(R u84 (R u82 Z1012 82) 84),Z2061,(R u128 Z3095 128),Z3963⟩,⟨Z1346,(R u37 Z2281 37),Z3353,Z4068⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),(R Z4073 u114 114),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1358,Z2299,Z3386⟩,⟨⟨Z436,Z4148,Z436,Z436⟩,Z1583,Z2607,Z3712⟩,⟨(R u16 Z654 16),Z1868,Z2815,Z3882⟩,⟨Z1032,(R u57 Z2076 57),(R u57 Z3118 57),Z3968⟩⟩,⟨⟨⟨Z156,Z4093,Z156,Z156⟩,Z1413,(R u126 Z2361 126),Z3524⟩,⟨(R u90 Z482 90),(R Z1628 u64 64),Z2652,Z3759⟩,⟨(R u7 Z722 7),(R u101 Z1895 101),Z2878,Z3910⟩,⟨(R u7 Z1146 7),(R Z2164 u122 122),(R u126 (R Z3209 u122 122) 126),(R Z4005 u86 86)⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4111,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1503,Z2394,Z3596⟩,⟨Z529,Z1725,(R Z2694 u114 114),Z3795⟩,⟨(R u16 Z772 16),(R u101 Z1936 101),(R u121 Z2938 121),Z3929⟩,⟨Z1198,Z2220,(R u128 Z3297 128),Z4039⟩⟩,⟨⟨⟨(R u16 (R u7 Z342 7) 16),Z4130,(R u16 (R u7 Z342 7) 16),(R u16 (R u7 Z342 7) 16)⟩,Z1557,(R u57 Z2499 57),Z3649⟩,⟨Z602,Z1799,Z2757,Z3837⟩,⟨Z932,Z2025,(R u121 Z3040 121),Z3949⟩,⟨(R u121 (R u90 Z1265 90) 121),Z2263,Z3323,Z4056⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4078,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1366 u59 59),(R u101 Z2320 101),Z3424⟩,⟨⟨Z453,(R Z4153 u114 114),Z453,Z453⟩,Z1590,(R Z2618 u59 59),Z3719⟩,⟨(R u16 Z664 16),(R u37 Z1874 37),Z2830,Z3886⟩,⟨Z1079,(R u121 Z2100 121),(R u126 (R u121 Z3136 121) 126),Z3972⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4097,(R u84 Z184 84),(R u84 Z184 84)⟩,Z1469,(R u126 Z2371 126),Z3548⟩,⟨Z499,Z1659,Z2659,Z3767⟩,⟨(R u71 Z745 71),(R u101 Z1901 101),(R Z2884 u64 64),Z3915⟩,⟨(R u71 Z1167 71),(R Z2169 u122 122),Z3231,(R Z4009 u86 86)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4116,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u126 Z1530 126),Z2408,Z3610⟩,⟨Z540,Z1729,(R u37 Z2712 37),Z3821⟩,⟨(R u16 Z776 16),(R u101 Z1940 101),(R u121 Z2942 121),Z3933⟩,⟨(R Z1207 u20 20),Z2251,(R u128 (R u126 Z3303 126) 128),Z4043⟩⟩,⟨⟨⟨(R u71 Z370 71),(R Z4134 u114 114),(R u71 Z370 71),(R u71 Z370 71)⟩,Z1562,Z2544,Z3661⟩,⟨(R Z621 u5 5),Z1818,Z2769,Z3858⟩,⟨(R u84 Z948 84),Z2030,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),Z3953⟩,⟨(R u121 Z1277 121),Z2267,Z3331,Z4060⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4084,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1389 u92 92),Z2333,Z3443⟩,⟨⟨Z467,Z4158,Z467,Z467⟩,Z1603,Z2643,Z3742⟩,⟨Z685,(R u37 Z1880 37),Z2839,Z3898⟩,⟨(R Z1101 u18 18),Z2117,(R u121 Z3144 121),Z3976⟩⟩,⟨⟨⟨Z261,Z4103,Z261,Z261⟩,Z1494,(R u126 Z2375 126),Z3575⟩,⟨Z512,(R u37 (R u1 Z1678 1) 37),Z2679,Z3780⟩,⟨(R u71 Z751 71),(R u37 Z1907 37),(R u57 Z2925 57),Z3921⟩,⟨(R u71 Z1175 71),(R (R Z2191 u44 44) u59 59),(R (R Z3236 u59 59) u64 64),(R Z4013 u86 86)⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z4120 u114 114),(R u71 Z331 71),(R u71 Z331 71)⟩,(R u90 Z1538 90),Z2435,Z3616⟩,⟨(R Z570 u44 44),Z1749,(R u101 Z2732 101),Z3826⟩,⟨(R u16 Z780 16),(R u37 (R u7 Z1974 7) 37),(R u121 Z3026 121),Z3939⟩,⟨(R u84 Z1226 84),Z2255,(R u128 Z3307 128),Z4047⟩⟩,⟨⟨⟨(R u1 Z398 1),Z4139,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1568,(R (R Z2566 u18 18) u58 58),Z3670⟩,⟨Z635,(R Z1840 u44 44),(R u126 Z2781 126),Z3862⟩,⟨(R u84 (R u82 Z997 82) 84),Z2035,(R (R (R Z3078 u44 44) u58 58) u64 64),Z3957⟩,⟨(R (R (R u90 Z1337 90) u92 92) u122 122),Z2274,Z3339,Z4065⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4089,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1393,Z2344,Z3500⟩,⟨⟨Z473,Z4164,Z473,Z473⟩,(R u16 Z1609 16),Z2647,Z3754⟩,⟨(R u16 (R u7 Z707 7) 16),(R u101 Z1889 101),Z2860,Z3906⟩,⟨(R u7 Z1135 7),(R (R Z2141 u44 44) u58 58),(R u128 (R u126 Z3188 126) 128),(R Z4001 u86 86)⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4107,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1498,Z2385,Z3582⟩,⟨Z522,(R u101 (R u65 Z1704 65) 101),(R u84 Z2683 84),Z3787⟩,⟨(R u16 Z765 16),(R u37 Z1913 37),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3925⟩,⟨Z1186,Z2205,(R u128 (R u126 Z3291 126) 128),Z4035⟩⟩,⟨⟨⟨(R u16 (R u7 Z336 7) 16),Z4124,(R u16 (R u7 Z336 7) 16),(R u16 (R u7 Z336 7) 16)⟩,Z1553,Z2488,Z3633⟩,⟨(R (R Z595 u80 80) u92 92),Z1773,(R u101 Z2745 101),Z3830⟩,⟨(R u1 Z828 1),(R u101 (R u71 Z2000 71) 101),(R u121 Z3036 121),Z3945⟩,⟨(R u57 Z1250 57),Z2259,Z3318,Z4052⟩⟩,⟨⟨⟨(R u65 Z421 65),Z4143,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1574,Z2600,Z3703⟩,⟨(R Z649 u69 69),Z1853,Z2807,Z3868⟩,⟨(R (R u84 Z1021 84) u92 92),Z2064,(R (R Z3102 u92 92) u122 122),Z3964⟩,⟨Z1347,(R u37 Z2284 37),Z3372,Z4069⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2226918 ok2226918)
