import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2398907 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 10994736874783114616866) (lf 14967070875) (lf 3244315)) (node (lf 29139004465171) (lf 12550856883) (lf 1876069) (lf 3539287)) (node (lf 50031738724379) (lf 12819325111) (lf 62129722466349) (lf 50031738724379)) (node (lf 55528894308389) (lf 16174948497) (lf 1728691) (lf 55528894308389))) (node (node (lf 13221798021) (lf 90673421238057828838834188) (lf 139103322218715) (lf 3522857)) (node (lf 99516339658901) (lf 1499191) (lf 108203214782563847118798886) (lf 3457383)) (node (lf 8117288054694580748428) (lf 55530505150469) (lf 139104127590605) (lf 8117288054694580748428)) (node (lf 125905692565637) (lf 12544200349672429731860) (lf 8389615675) (lf 125905692565637))) (node (node (lf 24740957888517) (lf 16040583343) (lf 6510338139) (lf 3424567)) (node (lf 30238650327059) (lf 31339772813353) (lf 57731273498665) (lf 3416479)) (node (lf 14966579351) (lf 15436792007) (lf 131957436268718) (lf 14966579351)) (node (lf 127004935774371) (lf 103367511432038939215151126) (lf 16980476124) (lf 127004935774371))) (node (node (lf 10805715081) (lf 132503030800529) (lf 8302034753247350751392) (lf 3342663)) (node (lf 84626873552489231146975240) (lf 33539064504349) (lf 16040960235) (lf 125356405981236)) (node (lf 123705863905425) (lf 15705260236) (lf 1007715) (lf 123705863905425)) (node (lf 89462576903014139050622984) (lf 15101272279) (lf 3547567) (lf 89462576903014139050622984)))) (node (node (node (lf 10872832132) (lf 102815948431523) (lf 53332555817045) (lf 3522845)) (node (lf 46730922074117) (lf 12550824083) (lf 13134550210374361710628) (lf 3277151)) (node (lf 102814874558611) (lf 12819292319) (lf 68726792233005) (lf 102814874558611)) (node (lf 55528894275589) (lf 6107603027) (lf 974935) (lf 55528894275589))) (node (node (lf 1188963496839159812) (lf 1062946280693907596) (lf 123709890928845) (lf 3375405)) (node (lf 117110136316053) (lf 93696104730989123407855654) (lf 131407143526567) (lf 3211631)) (node (lf 2080595991) (lf 15369609413) (lf 9298240007368016167084) (lf 2080595991)) (node (lf 8412526040113556504708) (lf 121510599237843) (lf 16980599019) (lf 8412526040113556504708))) (node (node (lf 95118293049477) (lf 26941055115281) (lf 6376054815) (lf 3359035)) (node (lf 100615582834835) (lf 1531963) (lf 132506789404901) (lf 3359103)) (node (lf 18143888220177) (lf 14027382921) (lf 132507192107217) (lf 18143888220177)) (node (lf 100617059360931) (lf 9076798002144061571222) (lf 925793) (lf 100617059360931))) (node (node (lf 7674638256168252833928) (lf 3691421747) (lf 6913040483) (lf 3260747)) (node (lf 84628054252200188107194376) (lf 68723570860061) (lf 16846282987) (lf 1523770)) (node (lf 1335331) (lf 14832771277) (lf 811059) (lf 1335331)) (node (lf 92919941079177) (lf 14564368537) (lf 3211535) (lf 92919941079177)))) (node (node (node (lf 10000343173) (lf 129205167022243) (lf 53332555767885) (lf 3391779)) (node (lf 46732801187861) (lf 11363446580124630417428) (lf 1062977070778040484) (lf 3375461)) (node (lf 981871590655615122) (lf 12752126112) (lf 139104127639781) (lf 981871590655615122)) (node (lf 99517413499043) (lf 14698586323) (lf 7986667575) (lf 99517413499043))) (node (node (lf 11342520453) (lf 11879702695) (lf 123709890863261) (lf 3375413)) (node (lf 7822122132367603810436) (lf 93696104730988573316399126) (lf 9076870068535266394310) (lf 3424627)) (node (lf 86441664369572614550798358) (lf 15369543813) (lf 9298240007367613317292) (lf 86441664369572614550798358)) (node (lf 30239724216359) (lf 990910679573217476) (lf 16846119099) (lf 30239724216359))) (node (node (lf 148437157003280) (lf 132503030849705) (lf 123710025162911) (lf 3522875)) (node (lf 118209782161559) (lf 138001260044443) (lf 15638257833) (lf 1245208)) (node (lf 10805829789) (lf 1044949476048404616) (lf 1085498367919587536) (lf 10805829789)) (node (lf 819750800968704162) (lf 1777753) (lf 3252619) (lf 819750800968704162))) (node (node (lf 10134659219) (lf 3959873587) (lf 6913024035) (lf 3391829)) (node (lf 720660063086346376) (lf 68723570745373) (lf 62129722712165) (lf 131956428636256)) (node (lf 11476967587) (lf 15906611405) (lf 2023651) (lf 11476967587)) (node (lf 1044928033423917192) (lf 6376104027) (lf 3326223) (lf 1044928033423917192)))) (node (node (node (lf 11074117765) (lf 59926672416811) (lf 68725718556749) (lf 3309863)) (node (lf 117108257235091) (lf 12148162708) (lf 1892455) (lf 3506533)) (node (lf 85837127663781805736280084) (lf 12752126112) (lf 132507057823917) (lf 85837127663781805736280084)) (node (lf 125906229469349) (lf 14698569875) (lf 2056315) (lf 125906229469349))) (node (node (lf 11342651529) (lf 12819226795) (lf 9298167940976811344028) (lf 3506485)) (node (lf 30238247673875) (lf 1107989974220161174) (lf 9076870068535266164902) (lf 3187075)) (node (lf 10671579287) (lf 1630279) (lf 13503521126143666995246) (lf 10671579287)) (node (lf 10847144907794660253730) (lf 990910679573102740) (lf 139105000063196) (lf 10847144907794660253730))) (node (node (lf 11678236816) (lf 11879686289) (lf 53332690051105) (lf 3211591)) (node (lf 819742003801809042) (lf 1126004372998013082) (lf 16175145129) (lf 125355600674856)) (node (lf 10805813401) (lf 181426532859980) (lf 1085497268139327664) (lf 10805813401)) (node (lf 57727112241189) (lf 53332287332377) (lf 3449251) (lf 57727112241189))) (node (node (lf 14161240211) (lf 12282405043) (lf 15369789603) (lf 3359063)) (node (lf 972865490711117960) (lf 4228341815) (lf 68727060930661) (lf 1884262)) (node (lf 1351717) (lf 16174948557) (lf 2056403) (lf 1351717)) (node (lf 25841543503907) (lf 16846135515) (lf 3375385) (lf 25841543503907))))) (node (node (node (node (lf 1204357) (lf 10994736881380318601250) (lf 14698569883) (lf 3326235)) (node (lf 46731190509587) (lf 12282388643) (lf 57731139264581) (lf 3342681)) (node (lf 50029859659795) (lf 12819325103) (lf 68726792429645) (lf 50029859659795)) (node (lf 55528088969221) (lf 132506252353681) (lf 1126035161941164210) (lf 55528088969221))) (node (node (lf 1122313) (lf 90673421238059478307602444) (lf 123709890977949) (lf 3195179)) (node (lf 117108525703317) (lf 34638307581975) (lf 108203214755541699262988326) (lf 3539303)) (node (lf 990879889489084564) (lf 55531042021381) (lf 139104127590573) (lf 990879889489084564)) (node (lf 125906229436549) (lf 12544182333624451366932) (lf 1007675) (lf 125906229436549))) (node (node (lf 42334217805837) (lf 8781505959783715651750) (lf 6510338135) (lf 3473719)) (node (lf 47832446984211) (lf 31339772813337) (lf 62129454243881) (lf 3441021)) (node (lf 14966841503) (lf 14027382981) (lf 131407344877742) (lf 14966841503)) (node (lf 100617059377319) (lf 103367511405016791359471638) (lf 14093861976347205419070) (lf 100617059377319))) (node (node (lf 11879587985) (lf 16174686353) (lf 1013431976714698912) (lf 3162443)) (node (lf 84628054252200188107210772) (lf 68723570860085) (lf 15906726115) (lf 1474612)) (node (lf 15100813465) (lf 6241755205) (lf 1007699) (lf 15100813465)) (node (lf 89464347826477860678582308) (lf 14564384921) (lf 3178761) (lf 89464347826477860678582308)))) (node (node (node (lf 1089541) (lf 129205167038635) (lf 68725718605909) (lf 3440927)) (node (lf 46732801155093) (lf 1482805) (lf 13134568224772871192612) (lf 3318163)) (node (lf 120409073885339) (lf 105015911309487) (lf 132507057873125) (lf 120409073885339)) (node (lf 95119098552483) (lf 5704933395) (lf 974903) (lf 95119098552483))) (node (node (lf 1188972292932182020) (lf 1062946280693858444) (lf 139103322218709) (lf 3440941)) (node (lf 99516339626117) (lf 93696104730989123407855638) (lf 135805726941383) (lf 3285391)) (node (lf 4228112407) (lf 13758931077) (lf 8855504637150434525356) (lf 4228112407)) (node (lf 1368103) (lf 121510330785989) (lf 16980599003) (lf 1368103))) (node (node (lf 112711552966797) (lf 62125695672361) (lf 12913153249393756520478) (lf 3391803)) (node (lf 118207768879251) (lf 94905178124558541550665770) (lf 15638257893) (lf 3383707)) (node (lf 53328528777241) (lf 14564253833) (lf 132507192107185) (lf 53328528777241)) (node (lf 127005338427555) (lf 9076770979996205891734) (lf 3187075) (lf 127005338427555))) (node (node (lf 1204243) (lf 3959857203) (lf 7181475939) (lf 3293515)) (node (lf 88520954929289) (lf 33538661785629) (lf 16040943787) (lf 138550948364346)) (node (lf 2886000675) (lf 15906513101) (lf 679987) (lf 2886000675)) (node (lf 792726454291169416) (lf 15101272217) (lf 3244303) (lf 792726454291169416)))) (node (node (node (lf 11074084997) (lf 1053937981860438178) (lf 68725987057749) (lf 3457315)) (node (lf 46732801122309) (lf 11363464594523139899412) (lf 1044961022799544484) (lf 3391845)) (node (lf 981886983952621714) (lf 1556656) (lf 139104127639725) (lf 981886983952621714)) (node (lf 125906229436579) (lf 14295916691) (lf 16577781975) (lf 125906229436579))) (node (node (lf 92919001391241) (lf 12819243183) (lf 139103322218653) (lf 3391797)) (node (lf 7822230220957683957892) (lf 105015642742935) (lf 9076870068535266394278) (lf 3539315)) (node (lf 10805829783) (lf 125908377247941) (lf 1957999) (lf 10805829783)) (node (lf 56628540153895) (lf 990910679573217428) (lf 1135045110511911098) (lf 56628540153895))) (node (node (lf 1302673) (lf 16174686383) (lf 123160269373598) (lf 3350935)) (node (lf 118208171532435) (lf 855786745484361882) (lf 16175145189) (lf 1277980)) (node (lf 10805829785) (lf 1044953874094915720) (lf 1085498367919587504) (lf 10805829785)) (node (lf 1035923583082487970) (lf 53332287348821) (lf 3285391) (lf 1035923583082487970))) (node (node (lf 10403094675) (lf 3691405347) (lf 13060772241828668530722) (lf 3424597)) (node (lf 972865490711134356) (lf 1564735) (lf 68726792478821) (lf 1835104)) (node (lf 11476983971) (lf 14832738445) (lf 2023635) (lf 11476983971)) (node (lf 1044931881915957384) (lf 104576584825608357357961242) (lf 3490067) (lf 1044931881915957384)))) (node (node (node (lf 13221601413) (lf 59926403964965) (lf 68725718556701) (lf 3375401)) (node (lf 99516339626131) (lf 99517749035156) (lf 57731273482311) (lf 3539301)) (node (lf 85837127663781805736230924) (lf 1441952) (lf 139104396091597) (lf 85837127663781805736230924)) (node (lf 125905424130181) (lf 981902380739747986) (lf 1024123) (lf 125905424130181))) (node (node (lf 756688309946753156) (lf 16040452267) (lf 9298154428528259072156) (lf 3522869)) (node (lf 47830433718291) (lf 1107986125593821334) (lf 9076870067985174806694) (lf 3219847)) (node (lf 12819095707) (lf 21878194247) (lf 132507192090855) (lf 12819095707)) (node (lf 10847144912193109418018) (lf 1761367) (lf 16980590828) (lf 10847144912193109418018))) (node (node (lf 2214731785) (lf 16174686381) (lf 6510338081) (lf 3227975)) (node (lf 963857191877664914) (lf 1126002723126591642) (lf 1925227) (lf 1376296)) (node (lf 10805813393) (lf 1794253) (lf 974947) (lf 10805813393)) (node (lf 57727649128487) (lf 1549291054346977304) (lf 3482023) (lf 57727649128487))) (node (node (lf 7748434236364146507923) (lf 12550840499) (lf 15772475619) (lf 3408215)) (node (lf 1269787) (lf 4228341791) (lf 62129722662989) (lf 1966192)) (node (lf 24741763391523) (lf 132506252353741) (lf 2056371) (lf 24741763391523)) (node (lf 32438747504683) (lf 14832853147) (lf 3408153) (lf 32438747504683))))) (node (node (node (node (lf 1335429) (lf 96218878664867) (lf 16846119067) (lf 3375389)) (node (lf 29139004497941) (lf 12282388627) (lf 13134568226422340206660) (lf 3359067)) (node (lf 10404368998033204142098) (lf 12819325087) (lf 68726792429613) (lf 10404368998033204142098)) (node (lf 55528894341157) (lf 1728595) (lf 2023543) (lf 55528894341157))) (node (node (lf 22541666164741) (lf 792728653582860428) (lf 139103053766869) (lf 3244331)) (node (lf 99516071190661) (lf 65424633159703) (lf 108203214782563297027211302) (lf 3228009)) (node (lf 990879889489084556) (lf 1459212463857246212) (lf 130307497500845) (lf 990879889489084556)) (node (lf 6641602578041397330052) (lf 12544200348022960848916) (lf 8255266875) (lf 6641602578041397330052))) (node (node (lf 95118293082253) (lf 1450033) (lf 6510338079) (lf 3506487)) (node (lf 10256777031044749778962) (lf 31339772715033) (lf 62129454227497) (lf 3473789)) (node (lf 1318945) (lf 14564253893) (lf 1974385) (lf 1318945)) (node (lf 127005338443943) (lf 9076798002144061571270) (lf 1024113) (lf 127005338443943))) (node (node (lf 14027071633) (lf 8855234388183685070992) (lf 1013431976446263456) (lf 3195211)) (node (lf 84628054252196339615170568) (lf 33539064438813) (lf 16846266603) (lf 125356540198966)) (node (lf 15100813457) (lf 6241755149) (lf 1007667) (lf 15100813457)) (node (lf 89464347826474012186542088) (lf 15101272277) (lf 3227913) (lf 89464347826474012186542088)))) (node (node (node (lf 4630585349) (lf 102816082649251) (lf 51133398294557) (lf 3178785)) (node (lf 29139004465157) (lf 11363464596172608782372) (lf 13134568226422339960868) (lf 3514795)) (node (lf 120409073901723) (lf 105015911309471) (lf 139104396091627) (lf 120409073901723)) (node (lf 99517145063587) (lf 5839151123) (lf 7986798679) (lf 99517145063587))) (node (node (lf 9731907717) (lf 4228259887) (lf 123709890928797) (lf 3457325)) (node (lf 117110136348821) (lf 93696104703966975552176150) (lf 135805726941351) (lf 3482023)) (node (lf 6375596055) (lf 15369674949) (lf 9298240007368015970476) (lf 6375596055)) (node (lf 30239321546787) (lf 121510330785941) (lf 16980598971) (lf 30239321546787))) (node (node (lf 918820095555379332) (lf 11879702701) (lf 123710025195735) (lf 3440955)) (node (lf 100615985504407) (lf 94905178124558541550665754) (lf 16175145191) (lf 3408255)) (node (lf 53328528744465) (lf 14027366537) (lf 132507057856689) (lf 53328528744465)) (node (lf 127005875298467) (lf 9076798002144061472918) (lf 3195139) (lf 127005875298467))) (node (node (lf 1812127763) (lf 3557187619) (lf 6778806307) (lf 3342667)) (node (lf 119307817394327) (lf 68723570810925) (lf 9224444023324234498218) (lf 1736788)) (node (lf 87650737709102135901454371) (lf 14832738501) (lf 13651140118577370775602) (lf 87650737709102135901454371)) (node (lf 1044931881915957412) (lf 1008925627905638552) (lf 3260687) (lf 1044931881915957412)))) (node (node (node (lf 13221568645) (lf 1053944579064422562) (lf 53332555767837) (lf 3211559)) (node (lf 86321931657363) (lf 11363464596172608667668) (lf 1062975421309026468) (lf 3424613)) (node (lf 1286173) (lf 1556640) (lf 139104396091621) (lf 1286173)) (node (lf 99517413531813) (lf 14698602707) (lf 16577781943) (lf 99517413531813))) (node (node (lf 10268844169) (lf 16040468655) (lf 139103053717709) (lf 3424565)) (node (lf 1237015) (lf 855784546461073558) (lf 8781695141208057757862) (lf 3252619)) (node (lf 12819112095) (lf 125907840311429) (lf 7584211047) (lf 12819112095)) (node (lf 56628540137507) (lf 972894631594852500) (lf 2072701) (lf 56628540137507))) (node (node (lf 1433745) (lf 11879686313) (lf 122610177982622) (lf 3547567)) (node (lf 118209782145171) (lf 1126004372998078634) (lf 132506789388457) (lf 94569274638376)) (node (lf 123705863954585) (lf 1044953874766020744) (lf 1085498367919390896) (lf 123705863954585)) (node (lf 1035927981531652258) (lf 48934106603545) (lf 3326211) (lf 1035927981531652258))) (node (node (lf 14161191059) (lf 3691405331) (lf 15504023779) (lf 3490133)) (node (lf 972861642219094152) (lf 34638576148527) (lf 59930565189677) (lf 138553498501216)) (node (lf 12013854883) (lf 15906480269) (lf 2023603) (lf 12013854883)) (node (lf 1044931881915941000) (lf 14967087323) (lf 3211543) (lf 1044931881915941000)))) (node (node (node (lf 11074183301) (lf 59926403964941) (lf 68725718491165) (lf 3408169)) (node (lf 117110136283283) (lf 99517749035156) (lf 56631493189671) (lf 3359079)) (node (lf 121506572230805) (lf 1613893) (lf 139104396091565) (lf 121506572230805)) (node (lf 99517413499013) (lf 1744981) (lf 8389615723) (lf 99517413499013))) (node (node (lf 1155085) (lf 12819226791) (lf 9298167940976408625308) (lf 3359031)) (node (lf 30238650343447) (lf 1107989974220062870) (lf 1908841) (lf 3375485)) (node (lf 14966579355) (lf 21878325319) (lf 132507192090799) (lf 14966579355)) (node (lf 96218610196643) (lf 52232641470487) (lf 16980590812) (lf 96218610196643))) (node (node (lf 3288473609) (lf 11879653521) (lf 123710025212065) (lf 3260743)) (node (lf 963870386419851410) (lf 9224227823600260169882) (lf 7315742763) (lf 1409068)) (node (lf 15100813469) (lf 1925325) (lf 974931) (lf 15100813469)) (node (lf 57728185999399) (lf 123709622509781) (lf 3514795) (lf 57728185999399))) (node (node (lf 1220629) (lf 12148170915) (lf 15504007331) (lf 3424599)) (node (lf 32437673631771) (lf 4228309039) (lf 62129722662957) (lf 2064508)) (node (lf 29140078370853) (lf 16175079633) (lf 1859795) (lf 29140078370853)) (node (lf 32438613270563) (lf 14967070931) (lf 3490073) (lf 32438613270563))))) (node (node (node (node (lf 1335443) (lf 102816082665643) (lf 1810525) (lf 3490077)) (node (lf 46731190542357) (lf 12550824099) (lf 13134568226422340206628) (lf 3539291)) (node (lf 102815008792731) (lf 12819292335) (lf 59930162339885) (lf 102815008792731)) (node (lf 55528357404677) (lf 5839167571) (lf 974951) (lf 55528357404677))) (node (node (lf 22541666230281) (lf 1062946280693907620) (lf 139103053766813) (lf 3309867)) (node (lf 117108257235077) (lf 93694038668630720082395158) (lf 131407143526599) (lf 3539307)) (node (lf 990879889489035404) (lf 14295867589) (lf 139104127393965) (lf 990879889489035404)) (node (lf 8412490009117514285188) (lf 12544200349672429617172) (lf 8255135803) (lf 8412490009117514285188))) (node (node (lf 112710479126669) (lf 26941189365801) (lf 6376087639) (lf 3522871)) (node (lf 10256777044239291965458) (lf 31339638497305) (lf 1621357445551800420) (lf 3539325)) (node (lf 18144022470681) (lf 14564335815) (lf 132507192107241) (lf 18144022470681)) (node (lf 127005875314855) (lf 8191327264458147414166) (lf 1024097) (lf 127005875314855))) (node (node (lf 14027202705) (lf 1466419) (lf 1013430876934635680) (lf 3244363)) (node (lf 84628054252200188107210760) (lf 68723570860077) (lf 15906726059) (lf 1490998)) (node (lf 8264866511433774596240) (lf 14027432133) (lf 811091) (lf 8264866511433774596240)) (node (lf 89464347826477860678565896) (lf 123709622493337) (lf 3162383) (lf 89464347826477860678565896)))) (node (node (node (lf 78582687194285503361908741) (lf 129205167055019) (lf 68725718605853) (lf 3359011)) (node (lf 46731190509573) (lf 11363464596172608782356) (lf 1062977070778040516) (lf 3228003)) (node (lf 120409073868947) (lf 860289795624386718) (lf 132507057873069) (lf 120409073868947)) (node (lf 125905424130211) (lf 14430150867) (lf 7986798647) (lf 125905424130211))) (node (node (lf 10268778629) (lf 3154468903) (lf 139103322218701) (lf 3522861)) (node (lf 117110136283269) (lf 93696104730989123407757334) (lf 131407143297191) (lf 3359091)) (node (lf 6375858207) (lf 14295801989) (lf 9298226494919463764140) (lf 6375858207)) (node (lf 56627600613411) (lf 121510330671253) (lf 16846250171) (lf 56627600613411))) (node (node (lf 918828891648401540) (lf 11879702697) (lf 123710025195679) (lf 3473723)) (node (lf 118208171548823) (lf 94905178115550791936065562) (lf 132506789404841) (lf 3441023)) (node (lf 10625756950164884652048) (lf 1044953874766020804) (lf 132507057660081) (lf 10625756950164884652048)) (node (lf 127005875364007) (lf 9076798001593970114710) (lf 3227907) (lf 127005875364007))) (node (node (lf 82814444134824463330082835) (lf 3557187603) (lf 7181492323) (lf 3375445)) (node (lf 119307280490633) (lf 68723570810909) (lf 1941613) (lf 1753174)) (node (lf 11208532131) (lf 15906480325) (lf 2056439) (lf 11208532131)) (node (lf 8560081976655523119240) (lf 1794139) (lf 3293455) (lf 8560081976655523119240)))) (node (node (node (lf 10000375941) (lf 1417261) (lf 68725987057693) (lf 3227943)) (node (lf 99516071190675) (lf 12148162724) (lf 1062977070777794724) (lf 3457381)) (node (lf 15944730714125) (lf 12752126112) (lf 132507057823949) (lf 15944730714125)) (node (lf 99517145063557) (lf 14430134419) (lf 16577650871) (lf 99517145063557))) (node (node (lf 11342585993) (lf 11745452199) (lf 139103053652125) (lf 3473717)) (node (lf 17044108140563) (lf 1107989974220161190) (lf 9076843046387410583718) (lf 3449251)) (node (lf 14966595743) (lf 1026937276964839556) (lf 7449960551) (lf 14966595743)) (node (lf 56628540203047) (lf 990909030104334484) (lf 14020088513050138345532) (lf 56628540203047))) (node (node (lf 1433759) (lf 132503030833321) (lf 1843297) (lf 3178821)) (node (lf 118209782210711) (lf 1126004372998078618) (lf 15638241449) (lf 100066832859176)) (node (lf 15100813471) (lf 1044953874766004360) (lf 1085498367650955440) (lf 15100813471)) (node (lf 1384489) (lf 53332287348761) (lf 3350935) (lf 1384489))) (node (node (lf 10403111059) (lf 3959840803) (lf 15772459235) (lf 3539285)) (node (lf 972865490711134344) (lf 34638576148511) (lf 68726792478765) (lf 1867876)) (node (lf 8338730055520019054755) (lf 15101206733) (lf 2056419) (lf 8338730055520019054755)) (node (lf 1400875) (lf 14832853203) (lf 3277079) (lf 1400875)))) (node (node (node (lf 13221666949) (lf 90673421238059478307651620) (lf 123709890978005) (lf 3457321)) (node (lf 86321931657349) (lf 12148048020) (lf 108203214782563847118798918) (lf 3424615)) (node (lf 720662262378037388) (lf 55531042086981) (lf 132507057627309) (lf 720662262378037388)) (node (lf 125906229502117) (lf 12544200349672429731908) (lf 8389615707) (lf 125906229502117))) (node (node (lf 24740957921293) (lf 16040452263) (lf 1826911) (lf 3408183)) (node (lf 47832447000599) (lf 9076653868811560468630) (lf 62129454243941) (lf 3391869)) (node (lf 12819095703) (lf 15503909063) (lf 132507192058031) (lf 12819095703)) (node (lf 100616656707747) (lf 103367511432038939215151174) (lf 139105000063196) (lf 100616656707747))) (node (node (lf 10805715085) (lf 16174686377) (lf 1013431976714764496) (lf 3293511)) (node (lf 1253401) (lf 33539064504365) (lf 109412288176133265261609002) (lf 116560312827956)) (node (lf 10805780625) (lf 1925339) (lf 974899) (lf 10805780625)) (node (lf 57727112241161) (lf 14564384981) (lf 3522821) (lf 57727112241161))) (node (node (lf 15944596496403) (lf 12148170899) (lf 15772442787) (lf 3490135)) (node (lf 32437539397651) (lf 4228309023) (lf 68727060930605) (lf 32437539397651)) (node (lf 55528357437477) (lf 15101206673) (lf 1859763) (lf 55528357437477)) (node (lf 58827831877675) (lf 16846151899) (lf 3522841) (lf 58827831877675))))))
set_option maxRecDepth 524288 in
private def p2398907 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1aec2e6400f8caa003a310c6550c41184e32a862e8be71adc2f945df8d82177a308c6c10c9501be346806e8c1f1a3433f45eb8d5a17aa305c6ad0d410fce36583f282db1b2c0b6456d8d6615b22f9c6b10ad9137e35384de88e71a3c23943f38d0a0fca2f7c68707e50d66335835882db183c0b645eb8c2605b22efc61102d904c6305813080df17cc03740518bde01422eac5eb00a1003e2ef800e8003175400042078502081a38cc4c10e311aa61ea86a88f53164c3d4477785021dda3dec4d910090c36138830c8eff09f43bf47ab8476201a08ec11d0f79128623484a08ed3164c19f84b08d530e1c05f83c085b30b6402845f580021eac2fa45cd8b9a0002328c6550ca11926365864880c7018c3b445e38d96178a332c20905a918062d782d48b9f041400085cf0c0114e61ac85390cca1aec35446b98b2e035c15c46ab86e20dcc1144657807203e2306c2810b5e082c16a436986d20dc42aa45ed82ea160a2f3c0510bce1ae430643cd80aa014c18743c7878e15cc1e645cb8b96195a16cc6ab0bd90b4e16c857b05a5209e13487cc904b0fe41fd82d68877045421d48238522187c0f14821870e0e8240fc3870ce520762ab855906e2206e2708360903305640b18438902f0074059481587ee0fd41e2481386da0da41a7481186120c1c02c480f8fe61764146472d84d21cb23b0c25d0ec1203606880f690170e1c1e1443d89a6123a21cc43d06b610e23dcc0310f7120262cb8582900f13ac109480584c200dc0f94803807207ca2f2c6b50bc9200612a83128fff0a3c2f883a08cdb19b41ac47fd851e1cc4070472f84f60a720f3c181098a079a319c3d90116104c074872f0c65187623484c10f96187424347fb84d20ab23fcc57307611fde15a81e905351fd614d858107691fce2b285690b6e17fc243446f88de11c438347f188260e822b1c56307411fbe13487be8fdb02f405c87128ecb060438ec269052119c6171871c8c6718cc33882910ad60e8230fc7650c3d19ce2db867307411b1605f859105551a5e12c824d00b117fe36286968bc317842ff45e98bd201423f5c73101d11fa6234849e8fcf02a414c470f8e1e0a4a089c13d0225176e2ed861e8fcb071c15b47e383320a5a3f0c4c90921199e33383588e8f1cbc338461d8d261872357c469070e16341d187470cde1b2c357445988b2038a09cc07702711f7e244856707451f7606882b88fb7022c1d147d9848a0c420f5c25f0ab103ae07581ea8cd313642ac41bf837e0ada2e9c3590ba619a23ebc1b105ea0aa23eac23702e6085209cc139022517f634685fc8c6b0cc424945d98c6a18dc2ec85db0d861a5c3e9c5b70ac2121a3e8c2df04d61cb23e7c4750b260cfc26584b68f9b163c0d982a88f9713040d981e28f930b5416985b1027204423e3c7910b761f161b687928f87022c14a46798d9619e23e0c28106020b5a3dfc2ed05191ef603987bb87f604423dcc19b03e11ede03180588f6b14342a847b3889a0e541e247b1819a01623d7c7170d79094612880588f5b142c23b848e8cc7098c1298058846b018c11a80588b97172c33183588f571aec2e647918b8216f4286851b0f211ea619f87790afa12da3d3c38707811e962d182ca8f471c3c14647a18dc6060437b46738d86181e35b8672861b162c17c82aa840f081c02c8107061a0b5a103c2070c0d1e7e196848e8f3b0cfc1e7479b88f212423ccc66506b1181e18582d48bbb1774303479784120b6a3b8c3030ee11e0e09a87828f2b0ddc23347938b521e462d583608f1f07cc0b781f48f1b0c0415c478b8be20e8a3c4c25103e51e1e2f882928f0b0a2414380088f0708e402c478188ea123a3bfc191052d1df61b7836d0b711dee2fb865d8d5619723bcc33f0b260f2a3bbc2b90ade0b5a362c6ad0d891dd618d813506251dce38784888ee30c1402c476f83861d9e3b383070edb15d415e476b837e0a0c15a4769846604d402c4767860e0ad23b2c5db0c6d18262f086088ec71b14316c6ad0c591d8612780588d271b0434941a983ea07cc0b781a88ebf063414b46eb85e20b94375475d8a3a16ea3adc39107650d9e1aa835306ce0cda3acc38707451d5e177841b0b6d1d5619f84b68ea709fc04b82988ea309540ca81ea8e9f148c2dd474d87d2026407a46238d76188a3a5c27b05b51d2613d82968e8f0e1c2b643eb87d61bca34ac6b70d291d161f186ee8e87097c2ab474184fe0a6230dc7170c3518f631e86cb0bf11cfe02883590bd21aec332473d856e0aec09f80da8e7710ac1d9473984fe027414c469f8d6e1a7a323c5e10c8d1b2636586c88e6f1b3c320c6b70c8119f636786b70cf918ee2f0863a8e6b0e3c1e2473381ca1cc6319872f8d8217ea2f8c6750c71178e357856c8057014401585e70d72178a2ebc0510bae17c2396c17d05191cae1768729830a0a32393c4ef0b6d1c9628c819f09211c8e0c0828c8e4309ac2db828f0e3f1c1436146758bba19d238ec26b051d1c6e115822902e2085235fc6c10d7d1c662c7846902fe06cc24384a10d221a76365869c8e2f1b2c31e47158006001c0d34713800201442e686bb0bd1174600085cf8ba2173a388c4870e1f18dc386c6ad0d2d1c2e134828e8e131b04338470780020d642e786b50ccd1c162ec86348e071b043194701832a0a5a37fc32d0761) (q (ReplayFast.packedGroup 6 0x1cee01980f08e470b0c43745a785821c8a298c38f0e7514a6294835d0a6101be175806e846f159c11b43f18b4e0fc2459c57d1199114e2cb84528d1f0a1c347473385861cca447c4cb111d1d9616087648813169c204416d84ee05b2087c5b1021d226e2c588b28fc311d43f0469988ea1a6221ec517087903562cb80d49133234436d46b3899a226228ac5151135144e28986b284e7009c012827291af1b142b6c6470ad9235602d802a913b0fd422a46218c42078a06ec89d01b9234e28985ba8bff17fc2db467f8dda0e3c377428986060b6c0b88212821f043c144800700060d7c33f82db0606084a430c2550db91ee63dc8861056d1d561808281056d1ae6408803704ba07ca2b8c4d10b2a071c19f8571096e097412786b88ae3071c26885710ea91ee626b87b88ae315fc2b881c709a222ea21ac43506c1234616386e2919f16a428885ba8d7315fc40886b900b10c2e14081c306160ada466c3b10766007c0388008919710dc2e046e5830a13f445b46e18dc60b0c37346d98db21b8416086e49193001400881f1003e07d4249823108ea0752463c6bf0b6d03561cb80d5079d0aee15d813f056d23160a183ce91870e1c20d80870ce523061cd85828e1f13f40c2870f116d22fe1768185052522f60f6801303e506fe14181be91770adc0f9803710211d7e13e875e86df0dbc19b48b98766027400448b788d212fc24348b589c2150a459c27105f20ac2458c03903e922be01b81f4915b165c22186ee8e770f7439d48ab8506073415d48a981e6004407b48a7802a0cda37ac41b10a91bc637a85c50de11db613d82d6856b1db415a48a58a3614341b048a385ca0b32450c32f0fe911b6235846c857b0974127881100b2033415e474d81921d32432c59510c9227e06680f6913b03e409980f48c2f185c2ea489b89921e02246c1810919085611582250a1e0852449c15b1125226629d847b0ed1225e12f81ec912b14ec23d84b29127054402c48918246047c1b9804e911f11d43e786030ed122362b085b68e670f5405f826901161ccc35d488b85e60c4a389c1b1035a1c4a2f4c14101b109ce13985e891130fd440e45738ae60ed2443c4c50302078a0f8c011003a07c2442c015004207c23f4c4bf0b0e14d43f44871858a21c2441c3cb078a050403880d891030db419b43bf870e0efa43fc38f076121f6050829890f7159c2454837830220da391c2690e4521e612e831a90ef16a42dd4875870e0e841df88738e1219ea438c08b08b21d92437c08b0d19127e045849e90db09f40c982968f8f052c07145cd8a2a16ec3e38577091d128e2d48582846f15741c3838b0946173432c833a82e708dc0b9486b83120a42332c2870cc9216e362885b0ca505ce0b9821284a309841284869832a1d22433c279056d1e36140878c893f0b1c0c0849f0ad2159c3c58290893f060424f41758aea15fc25884bb09a205d40e8486590220adc15c81cf0f61213627a884c90c70a0c430c285001109ce13982750b99217e0bf861c90bb096c18d47478a0a20ca301c23f03a113763a380e4820b0b3403682cb059a137408286030cd9216e307864490b303541cb87788eb30f543ac485784fe09f4004485587aa2082429c0fd028e0462428c35f0a811fc61ec87f0909f0e6413f858288130404204484d88d620ca425c01d00111f5e13887d685ef09c405e82f688db199c23685d090931334423c59508fa07342594845833e0a5a3efc6930e120c8c0c187de908704a4166484188ea132c248479d8b261e7241fc679078520ee18d883b06290bde17b82aa8c2b09ac35d45f585fe0bf42f4444184f20a621d1c62f06c70e841b183a287e7173430a43f18712040420683f307120fc41d044098712102422083f28bcf0e1c1c585f5018d053e2f3814e907b067414f483b8612198a41cc38908120e8221ec32908791a6619484cb091d192e0938019034d16fe2d485110b7d127e244869b0d3218ec33a82910ad61f6a037c17d058e1f0c31b862d0c720924111821f0086010403740b786360c54184869680df022c13581fd03f607fc333866d0ba2175c1c580ff016e01ba229c453079509b6325826d06760a4424f860b0c6d20de23484c1090d20d6290851106c120ce0bf848681b701c406d48318cf217e2229c0d708a60f12417c3d9010e10541d0482d84f20a5a415c4b1096e20a611f8540900f163c0d984c1100d116605f838707b218c431c86790bfa19d422c480788d2128a22cc65308b20e82402c7910df51f0628e85c088e31ad436e44458882111439f416d83fa11c40b64799804a0792124c249007e088a365c5a90b5614841b046c18156026c00446bb81160a3a35bc0b506191ad62de85c10b5216ac359c52706c11ab60d886ac8d6307ec38946ad835a1fb2354c53509fa1c6231ec0e50c7a0c32353c6450c1e0f0a132c05304c91a962c582a88d4315e41d9468f841218041b0468d84d21a14147868b8e0618fa137c10b0b621f02136c26d04de174233fc5b10cfe0b5a343c24d04b21dc402c810705a51a1613482aa897309a415444b5896a15c425c467f821e0022335c2290cbf143c1b046538b221aa2000c6530001180e329860286b31a2c1ac40518d16014232dc68b0cbd11ce35a84728cab1ad435246178d6a185a325c6b50cb518be35d87988b9b) (ReplayFast.packedGroup 6 0xada425c19b11911a36030868c89431304250455b8b12212a141c2830ab5185e2c886168e77057c39d468580c21a1225cc061097118362ca860c921b159c1d248d98b2a1be2457c0d700b120fe28e88ee8d7709a435d4831821604823f2c631070e0f5441f477d8efa0cda128c4d904a222bc02c40cf819e03da019c03301f1065e0cb86da8f3711a426088328e3716543f246d5832e1b54360c19d11b1064e0c9879a8d571b0436943738dba1b4c33586c086d31aac1b9836904761c6a405c80b10620392485c5ad0b7924261c585e290d70c7c1d3464f8c5a193a3c5c1ab1135181e07a80b511350e7e34a860710f60e7a049c09306461e2c43545f181260c8c43585f1074d21ae049886a920f1d7c4028905853e0a6413f819691fb0b5447e82da892f0cc424b48fd8276044241ec0a5107912860d984a086cf06cc352435386ce00841a94183830623f2481c19d05392406402829891ff024438546618cc20cf2410c10b1041180e25b84b102de180a47ec323091123ee0d18193001115860c2829488070f4c37640a7814e002219ac5650ac20cd21cdc4030735234623484c10e8d22f62f9864c9157171c37e4821884e048a32dc4150122208230cc65b0c31212e22183be908716544554805812e029400447f18be20a520cbc18d032e0022082c84302091f7e3af829910960a5a306c47d0c191f6e009802106a1156e003855a8f67027405780088ecf1e540e7876680c301842c386f88a0322942dd40ed8a02010c111406180c21b442c486ef07c6161403086d10b161b9c2c486ef01a203b43d980f7006a2042076c15f102203b43d947b984c6156215ec1c7057a07ca076c15f02a603b402c81cf05690ade43182b700111ece15c82b510c6073c454879582be054c02c473d81a21e3239ac6dd0a3e197a391c5170a160d82388c4370da5063e0cd818f00111ad604f8095001119fe2a880670aa518360e684b68bd700d402c45e981461b4a2dfc25f062516360e381bf0f7110de213843706c10ede377858d0df10ece0e388bd10c50d161d98345076d0cce19983608abf10f41b0455d84c60e0440e44258b7a23a421283608ab7073439e45318a360de42a8452582de074228ac1af0bd5128e2f483c4866b1c4414641a18a4a068419a849686d720941b040618b161b9c2c386f900c21b6c2c485710ddd09be1d8801f076501862c480610dde0f7c1b5826f0df6162403086ef0b0e1be42c284538d66133419f873510260fd41b0436b8b0a01842c386f90b121bbc2c586e7073a19fc13786fb07be1acc42c833f06d61cd21ffc32f069d0dae1d983b1003e0c9c431800906c211f4148c3ff0b0509be2e2858900c2162c2c385850dfa0e7433f86e70dde1be41ef84530856128c1d8406988f616bc4684061858e16242c3855d0abe161437c86ef0dda022c03486fd00c21bcc1ec826f0dba05f414886390c6e19d438687df0fb6101c18e85150dee20142ad836a8a2b11d42df8515067e132c415426f8dda01a437e85870df20a2c13786ed00d21bf403086f307b2022c163855d0abe0a4431c86750fbe101c3e085238b921bea168c4c5090d018603486fd00c20b4436e406181160b1c2af817d052201a437e858b0dce162437785870df2161431b870d00c21bdc37786f911f20cfc1f084cb039a1ecc42c8009106a0cc43c0406183ae037c2ad858500c21bec1b5c4fd098a20ca168c6b5085e10841b085a911a509be0bc87a10a462102034c53105c60bbc17686e90da61b74034825b040f171437d40698b161b9c03485c70de501a6180860d04de0d84025866b02ba10c4093812500e6002400e8011044a08ac168836b00d2081a298c08b0b121bbc2c386f9058e075c06f855d0abe161435d86390cea1fc437985c50df6018619f83e1099a1acc1be87b30e460d841aa832b06da1e54030803a894714c400f8859067e0c9c00487b306c20a0c23e84a28e4713341be834e88a71be437786e70cfe1bb419f87230e6a114c1ff83f50b060ec41d9801f10c523e637c86ef0f9e1bda47bc32d07711c8e23e857d067e0f7c3bc873508a60fd445946618002198230bc0bf0e450a2614482d68623056418841bb8c2e06ea47ac39300111cc607287310ec923c60be82948fbb165c3ee472f805217942ea419f833e1cba352c2710d4907960c082c103c9209e1608826918313540cc88968e5b0b0439640ef81de004401d48918c2218fa3cbc1810f4620da378c66b000a01640838890855f06cc41142a7855e157c153468f867e230215bc1cd056d1a1e16086e68cd719ac1048687063519ae002879704121a1c347866b11e216d40ae86f091e71cc407148f1800a1e5c47885130df923c6104868f0d0e08a2477c5ad0b7523ae04586d08d1f00143cb804b11d61a3a476c6f70df613e437e48eb808a1dc2335c2290a3e19aa378c5c70de123a62dd83710b791a9617c86a491cf09ec14c4435884a10d23cbc10b0b621e143cb47df81160e82044c0890fbd239618182d291c7198c18948e18216049246fc12311be04ec18a48df8cc60c6a0a6c14d004e039a107c5af0606083c16a48dd84be0c6a46dc50b092123660c880088c0316c408582d68bef139c30042d98a1a16ea063c2d90bee031a468c20b0a1e14ec27648cd882a02441c383d30ffd21be2d784e705b9))) (q (q (ReplayFast.packedGroup 6 0x17ac1bf83548fef0df41f2844d067e1acc193834e8fe70df4054816301e6119c0a0841f0cc620723cfc4cb08ea1e7a3f6c42f0b811f2e1be8558851b0a3421585bc826f117c233813702ca1ed602c86630a7e155a3aac3eb02c6119a2c7c2e5037106d62c781b48737163c1cd433386b60cca379c2c311e51aee26c875481970f8c065445785861aea146c3e505190fb622b83ec82cf115c0b3443988ae10e2232c4650de5118623086f288c7118c379445f88be1bca233c4670de505860b086f282cb0594379415582aa1bca0abc1570de5113622686f28847108c379442188421bca20fc41f0de5058e0b186f287bb0f7437943e187c21bca1c1c3830de50dfe1bf86f286fb0df4379445d88ba1bca228c4510de5113e22786f286f70dec379442988521bca218c4310de510be21786f286ef0ddc379442d885a1bca219c4330de50f9e1f386f2885710ac379415d82ba1bca1f2c3e50de51a6629d87b48a43148434c428d8af216a42d5828c8f6f164c19f84b68e530bac394475584be200a258c4b1105613843c04343868e0d0c1da45d98fe61762075c795038603ac3b745258b260cfc44141c191b21d520c6c18d0382133c44b415f89ae18d2019c15f006508c611885248e7709e43b7873b0f2a20443fb80f0857b134401c82bc8ef3071c12f87bd1022244a397c4750b0517662ec82928d630b141b3443592361ba2183c30707e7054c33140cb867e032a1d8c3df0ef10a3621a83b0837306f4358414981d203940a487ec81731a9418681b901720fca099c26b05c20a3206cc0d9027e04cc18b45618ee20b5a183c83b06260c1c3ca42ad85d61582116c2e1052504ae18a823102661eda02ec1b3058209a403082ad104e04ac3e581e5045a0174397420d84b224440a9869682ef0a1c10681768cd7001c104866b11f914a610b8528857f236415f491784620742358c2e50d6122a643180d1115123c617588f0878b0f7c1e247c7810a1f1a45ac02301c1187e26c83810c3d128e04282ef0e150f2e25183ca8ce710fc2e145638ac616da2b2c5650ad619ca24cc49911691be648b86f89227244c37c450d8a1a1be2212c4250df1235e46b86f88e371c6c37c46038c061be2421c8430df10a0e14186f8876f12641db458d8b1a1be21d9c3b30df11d9e3b386f8856f0adc37c460d8c1a1be215ec2bd0df115c62b886f880d301a437c479d8f3a1be23b4c7690df120ae41586f88f031e0437c488f911e1be2359c6b30df1225644a86f88fc31f8437c417582ea1be2432c8650df1216642c86f88d331a6437c484190821be2424c8490df1211e42386f88f531ea437c47cf8f9e1be23bcc7790df1072e0e586f8839f073c37c41c5838a1be2257c4af0df107060e086f8839b073437c433f867e1be229fc53f0df114ee29d86f8894f129c37c447d88fa1be20e3c1c70df1164e2c986f8899f133c37c44d189a21be2265c4cb0df1133626686f883a712640e941d58932075225dc4bb0df112d625a86f8896712cc37c44b7896e1be2258c4b10df112b625686f8895712ac37c44a989521be223dc47b0df111d623a86f8868312641a045438932150a264c4c90df11cc616287308817142c2a841af881606ba47fc2e111fd186619e861903711d762b7875c925b01cc089492b92220c5412e87708e4f106c393492980720344406876f0f29249e180828105a920361f1880c84b30c6c18a82590ee11dde1808776924b09ac171828c9237248c0ad88930ee2246a491c315063624861318770916b0e0402a84d90aae22d433440bd817a051c071491f8c7e1b1248ec27b11ce1d24182811d036e0a2248dc2530625246618d831506121d8243ec57b10f919b60a5866c8fa71a4c35f87d2922f133429d855282271004089491580c209ac2d185e29227133c1d9871a81970e5c06583ca8bff17fc46842d98f220b642d4843492230c6c189815f0ee11ac62d182cd0f4a03f407f86b08bff14142ff48c7918e18fa23fc57d08fe0ec243bc4d30b991dce3b982928d2b0e042ab468f84d6061416f828c8d0b1dc42fb421184220b52286c00708fa1a3a168c2930d2a15a416844778a1a21da0bdc35b06be14ba07ac24b02f5037606e80f4825b04b43424425838e1c6c2bf84b686670ccc23b42d985b2109237ac0870de919a61c0866890d70dd41b04411882221aa487c43f10b5187e01b835083c3187c0f045cf89160c8c2e7490386c2143e28786dc903723a440d85ba835f0e241d0417b898a05fc0f1416d82f606bc0b64119882a0462479c08b0d760f5405f88f291b718c433c86528c431304468817f0c421a6a055c0ab120521ee27581728fd721ec1d24277887e194a0dec27703fa1e920bbc1bd02ed06de2d787ea836b0aa415581b7036a1fb2229c4530df1125e0c988fb092e00221d8c3b1064f0c9c1b047eb89ce0b6a336c085052b1fac14a45178a1213dc33644778a2e123a137c26f1171029e23b88da8133026405341c983920ad246bc47509921f84247860d0e7b0084004456d8b4e1a2c413439b88d215b43e640c7825201b4063407980f20e6a32dc10f11f5165636d86d1120e1b8a15ec5950579114e1ef84528943163c25043d387a6196a2adc3d30ab50a0e2ca82828b2f165c39e426d80c209b2464c59111ad16362ca858c88a7164c22942b78b2a) (ReplayFast.packedGroup 6 0x1b5617c803d03721b4c21181248327064c3e786ee832702d405f86d102c6064c1f580f2832702a405088050dda1b4c39381928cab171c2e644f7890213dc263c5090cce195426346b58d7a1b1c32486130372088a2e6c4bd0dfa17342af86fd0d96148c0e1455f8abe171c35a46b9835623e235ac4bd0dfa1ad42e686fa8d6b17242afc1b30abe1ad41b085c5119e1bf235ac5210dfd157e23a84bd0df6157c1be83248d5b0bac466467791f60a7a332c3d51015194639286dc8b1b11f4004458184d60b8446645738d961d3a2b8c78f03a905560aa8464896309c417c87a4816f02dc36e43958b460be41b387370b850b5623a84b08417096c36e41a18b0215e41ca839705aa1994004820b03420d8229bc6e30da61bb437486ef05c2028a26fc37d099a20aa24cc1630629125604282ac884b0e2c1c4870687bb0b942d188a3037a03fa1e0c3c103ae0f221e0c03307810f2614588990da10f0614583b78dc21b421d9c0330dcd0e4641c8706842316bc1438210836b075c14f829904fe1b52015c02b05fa06d2197c57708f616ec474852a849f093c495432987d6058c07c4311865e02bc1da430b8f6a1e0a184c3e510050af61f28390856b11d42498495099214b213ac2751211099e365872e84ab0c5412a831280cf058c1f58329062a0c6c184881100ce24f444e8466825704ac189425582ae198a128c15d085a1e0a0e9c3dd10fd07360e6847d099a1eda0e3c1b30ff5070e21085bc8373010401f818b84e206e2072c6db0e721d7c0cb87b3053d032629b81ff09be19443d240338db600cc072818b01921b6a0dfc6ff0df5062e1898499102103ae07588f3063105be16f81850ee503ae0b2831881cf0f5428288c281cb1b6c12f80c981ca1bea019c0c90db600cc07586dd01ce1ba446c81c70ae2134437786b910ce1c6c15a84250dc6099c2c08863016a00c40f8888502de163437b416f85be018419c86d1030a05bc47586ed0fca0a4a0b7c54506860d5c29183e481cb172407240eb89a2095446c81c7076622ea064c6db0ef21bea051c3d301221e1a04bc4d9012d00ce01986da81330ad415c81d311b1025e01c83eb0791008630f802104a101ce08080fd0e7d00ce019815900e6028c35640738066075c0758073032e1b8c0c786f7057a11a449486ef0dda0e1c04b86b502de062c35d86dd0df61b943488099060224543744099857a075c0758073032e1b8c0c786f700661bb404b86b503161b740b786bb0df61b94348867912521bbc1c383b70ed603240df80b5080622b41e040978066056401c874d05a603343b0831110220acc3de85228067075c0758073032e1b8c0c786f7057a11a449486ef02f21b4c04b86e900661bb41c38091045a2454318403383ae03ac03981970dc609ac0c786f7057a0e74019807d013205bc0c586bb0dba1c3c37d403387d21ab4019816303861aec291409780e603ac04b873d001219dc00e83e9006615cc185467781d601cc18086d303ae065c01c88170cee1d363b7879501e119de49486ef0dda0e1c0eb80eb00e6065c37182bd076e02d4064840308860f4c43983c0819300e40b183eb0f61025e140830101d601cc0b887c90ed501ce49486ef007203ac0bc80970e9a032437186ed0ede1e5444f80f100fa025403986d307a619dc31d822d0eee1ba2116c26b0459227e01c83eb01ed03ae48c824f01d51ec618c889f0ec100ce3ca80330f6203ca04cc0990dd91c3e16f870e927f218c43246ff8b8a1bf20b0c4290dfd05560b0815500b124f60b0837f08c924361be846291bf028446f478387ca1c4e1be84668caf172c23142d387d6195a086c10d05a50e361be855081870e3406183c0849f093c3ca419b8246005c092415f8336057a248c47509211ab601c83e901f107060b1831881cb24643c181570ec20c4a02dc0e300b60392073c1c7038101fe0d681490d5a01fc07381470e25023e0478323121a060a3ddc2d505b60c143dd493b8f0a15823fdc0610ff524e62c0827f079524de0d58894926b0664053478989b20df41ab473b838a1e2204bc09701921cea3d4c1ab016a1ea2499c77105a924c6210842f06c111460ab845108c9126613084988f0720440b2891881ff03fc080870684570c4c18a81570ec1017e115822700be1e0a40ac593067e2052454c3e108bd1fde0ab816500b10f261be8354854702d4151867307911f760ae83168e43168439043fd89b21f2a1f1c03703dd0f1e12c831302ca1dc20e5c1cb039f0fac06887cf067e0f1c0e783e2865303440b180f7115200d440887dc839713341f5837d0d66164c19f882b0f9e223c1aa832903960d842f5881502aa0ff23dac37d0b9519761be84cd07c20cfc2e5882b08ce0d5440988a68b9705940ab87b487230e4420f86fe878b0e3c2c9833f078a13343fb445984f223642c1440b8cba1a22192c53b08150bd60b28263062d0a3e2e58324829f0184135828f0c621c5c17b84590d8a1bcc39982f500b7016c0a747f1891e124418e81790fe20e9a365c7930d9615dc3f6843d0a4523ae47586ec83a705bc0e9492f86f6119a003c003000e0692489c165102123f6331831884cb015c13248cb91961b4a183c30710750ff6227846085230ff414848f382ae016244bc37f02ca1192415c33f07c20d3a401c37d069d0f8e1f1845100b2)) (q (ReplayFast.packedGroup 6 0x170c21f844306fa172c232831708c60f941e6888100760d4200dc25b0b160ce403686ed05b202741c986fd06860d142e385590852107c32f400b836612f40ee81df00021bdc26286fb008e003c37482f904e21b7412d858b035a06c40d586c100d215fc2ba827d10ae1edc25b84b3001620f437783390a7e1b4410a80bf0d8a01b402480170036191437686d30fea17f41e883e5029a01fa034c6c10dd20be4034877f001101b61c380bf0d8a0f5435340698dd209c412d8005107a1b4403486ef067e12d414e853f002e0852034c6c50c8a17f4005800501560a74369807d0f6605241ea86ec801f1b7410686d1001e171c41f86fc801f01a412d837d0b96156428e851f0dfa0d8400786d300da1bb420f878280db0e7432e841b010e06fc377404780021bdc26286fb03be077425e81b30356075c036807b008e1b4c0ed80e70da2171c0aec37d0ea9039e37b80e70dde1edc0cd85c70cb9039e178859b01ce1bb42e3830a808f1b8c0ed82510b6a045410b804702ba1edc19f857f08fa12d4355853f053a224c325425182b2237a0aec6ef0b6a085c36880bf06060d94374830d0b8e19140ae8251121a183c13b86ec86cb09ec2b082db04c60e040ad8559024a05ec273886a860703ec21a859b04e20be4173830d11220b32023c58b0aee15ec2b7887d0f6e12dc25988950da21bbc19c853f017e224c1818123053a049c2028715003216cc1b08009008e1bc2181c07d015a199437641db8f221bf203dc06d0dc6000437b84c50df6076c0ec81dd036601ec36983030dfa11dc21b430386060be421a43038dee101c48d86e905ce0c0c3b181a486071bdc282859b04e20b9c0d282230d7a00f438b8649061a0b3407d85c702ba094432e811f0dde028405f86d0837314ec1b0407b880e000437b81db03b201ec37482f905ca06e437e85050d6a06920dcc07b0dd2168c17c80010dee131437d858b097a06cc0d582d90dda06e42dd85770ade1e4c3db84b709661fb437783390a66110c2ad82438cfa170a0dcc0010dee131437d82d900f61ba417285a305f209c4203858b03b607640ee81b3036213bc45283ef08420fdc1fa824303fe0c0c1248223008606e429c84450c221b342e143038dda168c138858b0c5218ac38b830d016a1e7437783870806178c241839e84871e94327821e80f701b4371821700021bdc26286fb04f601ec17886fd0b5a23bc452891d104901ee03686e304f60454203821700021bdc26286fb03b6076403d86810cf6184c35f81a50dfa16b447784ef114a087c08781f70f7506962cd85050b6d01ee03686e304f6101c10b80010dee131437d81df03b607640ee84bd036606c40d5807b0dda1f9c16c84530da21bf4377859b0a0a16dc36385e10c260924111821f008207dc03f83d7083e10a42ae83610b5e24ca03dc6e304f604541ce807b0dde06941be85cb124506fe05f83d509ba21520d2c39d088610e42ad865306721b4447784b50a96244203dc7b7067e19742bb847d096a10e43d5881b021e1eea036c21700021bdc26286fb03ba12f40d981ab04d201b437e807b0dde1edc19f86b30aee15fc23e84b50a661eac0cd86ed0cba1e4420384370da61ca417580910c6218e432486c90bba069437482db07f6206a0d2c58b05f2168c0dc85c308b6046a0cdc47d0afa0f7c1d88453116501ee0d984bd03ba000437b84c50df601b437e807b01870b64376407b80021bdc26286fb036612f40ee806d0dfa09a40ef81ad073a0e1c03d819b012605c435686d302b2110c06186810c761a3c3b286e900fa16b441085008187162c2ad80c30cc105c61be816307d605c20cdc3d108060df40b181718d3224c4233407b873a1b4447580bf07aa1cc2036c6f704d2166c282872b05da171c318870506fa19e436185cb0b6e101c3c1846708c61bb432e83eb008b10fc37786530da100062e685b5000206fa007c5b102ba108c08581250336011449d40018b9a157c0d981db03b207740d581d70caa0004374800f0dba096c1e3400f8dd216c42cd84bd00da0af4007840708460fec36982f10b6e1b1c31d86130fde087c37181f70e95003e376800f00f61d24371407b84d21efc03d870502ba1b0c3ab86d2801f003c10b83650cb61b8c0d2807b02e2172c3fb85490a9e0c0c121407b84d21efc17686370e0a18b436182230eae00f403d4365800623ec00e80190dc609a43df87050d861d5c369815d1061003e10b800f0dc609a43df82ed0e0a1b0c2db840706fa064e2e5855908c6113c331407b91c21b4a036c54507de13da007c65b0921000632a85cd0b36157c1f781b308ea077c0ed81d903ba12f40d6827105f2064c35e86c70e2e192431d8613061a249405a86e30e4a1b7417382cd01f601b436a822309de145c3c0849100020c7447d800f04fe0e6403e807a832719542e6855f0366076c0ec81dd097a06b40d881ab098e064c36e851904b61f2a0c9c717061a192417c82710a8a166c1f784810b160b9c0c987a5059a1b8c0ff8129124a18dc31683bd0a12088c1b285b6877b1b2433385390ba611cc2e18689122a0ef422544c785f209c432a85450b9a166c2af83ef036611d424081db03b2077425e81ab0c5218c449286e30e4a1b741738193061a18fc30887a5059a07fc07d86d5098e088a36ac2f903721b54387c15d0da5) (ReplayFast.packedGroup 6 0x1760c0805c83170b940c54261854a0a8a010c261004103262d280c887d30fa43f943958b0e0e52036c59100d9159e171872089470f5446142c38586128a0a9c41502a50f161e2865c85971acc16540ed85d603b2034c3eb00d1077617781dc839f132c0e7455f8aea24e229dc2c70abd13260ca853a838f0b040e3414986ba05221cbc287072d027623a809c864b132419244d589aa24d2261c4cf0e75017e031805e857323d445c41f3851607ca157c4c30dce1bb43718091055d04ae13c886702560ae2184c469090e122c25e831d0611065e0cb829e8acb061417687ef06671c7c0d2432d89de14142dd86fc855f09a4343817d04960aba0a9c0870296046a007c3eb06fa058c00740cf877600e43a288b10ec2054c0674161857a0f9419684d30f5a0d84199857d02c1137612f84dc8abf0214478453b90c206fa29cc6010da514de2bd829c824f049c369452f8b2209c42f9452d8d0e1b6a1cfc86d120101fe1cf875300fe0022118c2530a5a0c4a0bac7950636152c25a817504620a5a296c53f047a12d2213c2df084d14ae371827b0dfa242c477882511490dae2d682810602242c474836a8a4f1a9434588fe86ff0dfc1ab412382461b4a28fc3e1089a119228ec5b70f5e0d9a28cc83b1226095228bc3810f710f5e1f0837d08a20f5c33186d30ab2106c17784ef00f616dc38f88f08a271b441e483d90f8d12563718899092913b618386e6884f0b042d3868b0d490b9e17386e883970df4065833f07c2072c1aa8467007620542ae43cf86fa0c9423a843d00360d821dac4270da50cbe19783cf076906764268706802306740da8011002e093c43087d5037d113e2bf858d0532007414b42d585da1cb2165c4cb0b260cfc16a420185960b341008101089d11ee0c082f309061bf423d853b0a261dc43748925098e18c40fb84cd0e2e13b425c856f126d144e1c182630aa9131e17184c71249142638788fc8907120c0e1c5ab038513de22688a888e7021c04286de83e70b1c2394097899e0df404b80390aae12bc0f944e783fa07fc38344dd82c60c6a263c6310c9212c2248c25f07f9120e23b88a50fda0d82239c0330dc1116e23584f5090d01ce16588a303f601ca045c08b07aa0e1c2b287fe815b02b4369414d869e0d540a688a6869703cc1a580f088af187c02c42ad81220ab2229c63b0459113e1ac8626888b218418d41e588ce2274232400d801a0792216c42d0da510e64968462886f0bbc20d80910bb103b6125817d01d910661f280cb0e250ef61de841882671ba40c0813287370e6c12a43b1871e0ec203ac4750d9620b4220845900ea23ea21ac37d063611443314419841a16ec2d481490f2510160bf850505e21f4a1f9c8db08ad0f7e1f0845087af198c3ee43cd85f215b21d7c3cd062d053e04582c3029d0e6e3b88165124502260bf85a3098211a40d982c506ce0be4138863f0c860e6c044860b046e07f42ef43a18a060c7c20c888d09150dbe1b7892112210dbe18a83f31221008602986690c3e00841b7401f875e007c44040838716020c1d040af815e067445043cf833a064447a43698b520da2197c1910e7905260a486dc842f085c19741a183421b7215ac21705690f1e1e386dc877b20fc36e405f80be1b72132c21704c90e7e41e86dc872f19ac36e4007842e001a1c9c21712390da646986dc86cb1d7436e425984b21b720bdc21702f50d1610b87148687144c36e430b842e21ea0cfc19f0db90a2610b8288821f085c087430590021b72181c7010db905ce10b817284b7211436e42578d2e1b72128c2170f55093e3a886dc8353085c0d44205840a1b72126c24d0db908a610b852c844f085c2974225842e14aa024c0490db9082610486dc834f085c0d3404f842e013a109c2170425086e11486dc8097012c36e4219844e1b7210ac51f0db9083628e86dc8323064436e419d833a1b720f1c2570db906560ca86dc83bf1c2434983a10ace20ca0eec08505861a320edc8690db907662b986dc825f093c488412d825e04b20dfc2250db9068e17385a104e206cc3e6863f0c86184435f85db059616dc10d821903c5066e07b807101f105c60b1816f90ba1b720aac37d09a615620a6c32b0ef90526293825b06d21f02086c8110625039e13885e281970df426685ca815709ac0b7409d8346132c31a407f8efe1b7203dc5190db901a61be815480cb2364377880d01a2032c01788430011011e182810c80370df41f585cb001f05741fa846480170be42e1400183be07640ee84bd036606ac00086f7098a1bec02386dd04b6002c3718269001e1b4400d86fd0b8e0df40b183eb02ba2224232401b84b61f0428e817105b21be42a98559086e14fc1bc83810f2a0d8402c831707ee0fd4182813f0f3a14da007c6e304b6037c42e800f0dfa1f0428e83130df2156409a843706fa01940b3400f84b6222c42e8145001e1bbc13486c50c7e1c0c49285c7078e1ba2007c7b703361bb4319865c8017000437b84c50df6011c36e825b03be077425e81b303560a840eb800f0dd2002c3a986d100361bbc2c987b7067e0e5c0cd84b50dda1974299853f07b201a418b830f01a62312034c5a305f2162c0a288930da6021c31e80e9016a17e41e786c90ce5006e00186e90b460be4138825b0b160a8406f86c50c821b3c00d84b50a66)))) (q (q (q (ReplayFast.packedGroup 6 0x139420f8015099a12cc1be80cb041a0f94232802d0aba001406983ab029200ee1f4803a805b245c016414d831a138c272801504f205320c6c371046105be37482e90a39005628c86e706e213841b0841f0dda0a941fc83f502de025c2038015038a1b4200ac39b0dd213bc24186fd05e2168425185b70d7a1c5c13884e1044e120400a82f90d4a1b6c3e686b882df05bc1208254812f08f40d1837109c2025c1b083f9002905be3fb816e802b13841b085470a96120c0cc81ed047e07d42a485430b96063425684a902de089c15a884f002a002204bc23d0a96151c0e881a3076e070412086bb007215c404b423d841a068a0ccc199044e0652118c41f06c1084e387831a841b13641be8742803f0fac01c82d3003e1e220f5c2a506c107460d181d70065068e0d1812b82c6095418d82530256198a0e2c16306e2120c007843b07ce0df423241a38da205d636d82c50a321b9a0a6c45910920ea41d688f507560a6c009814986fa13341ab413f87360dc4241839d08760fd409f866306362064077413f87361bb424180ef00ae01a209dc2550a320e6c06c86ed06e213bc20384830e1e0c6c0b782530cc604ec095813f01c201f437e86ef01aa166c40f413f853e047c00c804e8257050c03440ef89de038e37e86e905d2035a070c6ef07aa1b4206ec6fd0dd2068c36d40d980aa014c18782f481af1bf437786d10b36128a016c5570aa60c4c11e802c81ab0b9c37e40a58dd20b7c371404786be015c1098046804303842d585bb041a008407085ab0b7a0fdc052831b062604d406c80d50726035c29f84a708b20c3a06bc2d90042029406c80d50dda0c6c189813501c216ac2de83b5080e0cfc19c84cd0906155c2468347069200b408a8811047a1d4c22780dd096601f406b40d986360c4c09a84cd01b2155c1a484c30059036629f84af0f7a016206ac48305b203842d580210b7a0ed4052833f06be035418386d106d6036206ac021067e21dc16c848301aa244415f40a581c216ac2de83f707f60ed41068021067e0d7c16c8877099a120c12f826304a6198c2a580a501c603bc46c82be81df038c07784b30afe158415d80d481df034c0b981d1124e036436840e3816215fc2ba827904fa074425940b1852e0a641a2801d01610296331825304be03842d585bd07ee0ed42038021067e0ce416c8483060e0dbc3ca8315027e0d2c03e80d50dda02943a980090b1a09f42c180d78b0a1bbc221840310e903560a486db0d0e1b8a010c0e10b560b6443b84cd090600841b2859311b216ec2de83b5046200b40a683ed06de1e5418d825f0a9605d425a814903560a5436c402d8702153c121402181c216ac1af82d9099a16ec2de820d076a0fdc1fa802d02e6008406980d5124e038c3ce80d70566238a071c483060e1b4443b83ed029a0e04408812b01b322640a440d5899a08c40e840d388fa17b2010c02d05b221dc0e280d300420162069c25f03d616fa016c0e10b5616f41fa83f70b760d6c16c8877099a120c25a853f0a9615240a6802d0ef21aec1f6879d01b2000c069833708ad00b607085ab10ee0b6426685bb096a15240a683d1096e11f429f85bd07ea0fdc1da8407090603bc18386d107da052c06a879d001202d445787db005a20b41a8889908e60c7407185fb0e120e9c37640ef81c216ac26685bb096a16f41fd84b70afe08341af847d0a7e084c16d854b01de090e3ba805883d704d418d41498dda1bbc37485810dc503be029830f0625038626680ef0486000c070847706c20de428d85310a2e17040f5853f06da0d4401d830703a216ec2bb856f096d0386266847706c20de428d88cb0a2e17040f585590aa20db410584ab11d215ec2cc85ad01c103be280847d10ee13342bd856f0b3216b42d4836106f2146c46581490a2e0a8c0f5855101c218341a78351096e180c07781ab0a6e0cae37b82958db61ba437384270dc5038629982d909060ce419f84af01c1090e16c84cd0906002414a857308ee0d841bc851b11960cac28b81eb0ab21544105853311d215dc2bd856f0b3216b425b833901c3090c408812b01c1090e37686ef0dd21b9c2c484430ab60be412142bf8dc61bdc37686db0da21bbc43886e681c321dc16c84cd09060c1c40886d1057e0fb40a5889908e602d41ab802301c217ec38184950ded15ce2b9837908ee0d822b9c4cd09061a641b0851b065607ac2ac8551122e12bc18383ed069d0a5643b82d9099a120c359833f06c20de428d88cb065615441a8834f0fb607ac2ac853f004600bc1e8820b0ae61edc0e8882d00661b4444c84730dc61e840a582eb052915ce2bb881a8adb09a438e829305be0f020efc3bd0b7a16ec20384ef03bd133e0ac831a83d7133c0f543c18dd20dbc1e0448d899a1a521c6c4cd071910ce0c087a309190ee620f875a872f17a421683b8841308241cb810b05b510162038405085901e62c1807905ad059e017809f01f1045608a81668163045405840b3822a02ca026c1150099044608a8110823f047c3694125824a1b4a090c1210da510c621986d2884710c436942a588461b4a0a8c1510da5012602486d2813f027c369415b82b61b4a0acc1590da5025604a86d28137026c36940a181421b4a025c04b0da5042e08586d2820f041c369410982121b4a151c5bb0f8a1702039c2e500e5) (ReplayFast.packedGroup 6 0x11437183b3006609a404186ed008602341db85c70aca101c20c408d80561bec04686da80871bdc37180450056166c1d9826901061bb401986db0df614142da818500c211a404680430da208241db80850c6218e431b83e5041a124434e86c90bc617f4386853309c200540bd838506120c9c3c187f906720d043c48145094a098445a408d8b8e1372041c50501221d5c38f88be805700ac06186fc81031bdc0c288370102114c34d40818102023413585a305d61bdc0c288370d221a6c324816d0c26027c2e8824903f6163c17d85d4807f0f3437b402b8dfa1b8c02282eb0dee061437d848300421054234802b098200fc37483c1055a18e431b85dd0cea1c341e9879b011e2134377850701561b441ec8153105e020c10e856b0a2902ae06f859702b21b9a01fc6f7098211a40488185045a02ac3188637063e0c8c0b6891508121c341c5819c80571bdc37d84830dc60114010841501220bac0c286db076600cc134856d014618c431c86ef0e2e17f42ee80cf0da21b841ec80bd02a617c4336803f0055033e26c825f025e1d1401c86bb019e1ba40d481ab003a181a022c045034e1bec37685c7034b1c3c0fa4035806a24fa022c6e3034e069437d80450dce171c387883a808b1bec17686f70a0a0b0416a82690b8e159431887970e1e101c0ae83c50cf20114486421384ee1bba0d3c6fd034e030e06186fa834f1bf437d848304261b9c37e81a503ae1b8c37b86fb00420c1c26086d107920f6424f831f0646069c37b84690dc61ba405287d104d61e5c31884f502da109448a422189061bea109c6fd034a0a840eb86fb004206cc0d3832a820f0c5c16b81070cc507d62168782834b069437d86db03db1c3c46e41a591561b8c1d986fb0db6097c01986f7030a120c01084cf05b211a436883b70dda23ac0f683d90c6218e431b86750e1a104441c81a5034f16b408b41a58c921c5c37182690dee061403086e9014a168c17c830d059a041413a81bd05ee173a008c3690db6065418187490022215a000c2e10302018416084b90fae00040d68433090e0cd418f846b0401056604884c10eca18c431c86370e2e19d42ed870d011e017209cc7110b7903c6136866680270564050829911ce0a7c13e81a7002600640788127023e0fec09c4083882a021c041839080871b8c175818508d21bf436882090a0a105c0a580850c7218dc38285dd0cea1c34361811b03ea122c2db804100860e740d242098dc60ecc37e8033076e1fba0fac8eb0dda0f64209856283db1b8c1d983b711d61c7208bc5bb0f220ed4452409f8442045c1674095813e025400441258862049c21c8124829f1ba437786e30dce1bb4052814e83d716ec47484e10449074647788e90449071648786ee83830c541898157046906962cf859d051d068e214892e8333060426284f9086d063603f86d082270df408983fc83170a9c2b480010e8d007e00f815c8227005422f40f986fa13341c68015026d03ce03e812280ef10b41f385e9072e03e40798123069a01dc089846082e3138c270876882df0a1c104415f87c211520adc4310b8105462d6890b072623ba0a6c0b7122603ba0a4c463002a155209fc1070a1104f62b0810700b1043605b815102b6095c086413b86ea0132077c313062a09343fb40dd82ca21e2069c2790161025e10d821900320132045c16308c901ce00a852880d304f422a405785f2062c1908072805b1c2c47883b2802b120c37e809709de101c1be80150dc600b403d872309a6058417683f507f20fec00786ed11d61b442b3808b0dd21bbc1f0851f112e11443fb87710cc6155c2cd823b07ae0b7436d857f02be1e12016c4830dfa0054371809709de101c016841f02f6003c475820b0ace0f1c374402d8dee120c37e80150dc6025c1b884ef080e1cd41b0818505da1384407820d0db613041e286ef005a1b4404586ed085a0ccc24a402d880e025c24186fd002a1b8c39a856509d9005624186fd012e0dc400a802d0076015c10680690db61bdc28c86e70366034c39a843b0c421c3c3ec40d389de101c1fc83fb054a1db42cd816e80d30054285837109de120c1be803b09a61bb42ab82530fee07ac21d83f50a3e01a41cd80e280af00ec376837d002a015c26985570cc6018c0a1846507c204fc09d4057802a0834016851900ae1b6c26086f680af101c2778015041a1b6c1cd82f3005a120c02b81710416084c37e859b0da21b9c37486b105d2231a02bc39b002a083401680970906101c069403b802a00b402b83e5041a0df42ab82530cc61fdc228834107fe00ea02bc3e506fa153406e84650632050c20f8057071e115206ec41f002a0834016809706e2101c0b28903097a0e6c241825505e60372075c2791011015e1f28311083e0054106802d08ba03bc1a084550076015c0a1854d01d503be1f2843481bb2044069c0dd0dcd00b6016801506e2120c1be84cd0aae082c06983c502f610ec09d40d3899a005401686ed06e2120c28584750ed20e6c1e7836101de0a92016c015041a133401685930aea05340c6850f0a1600541be80cb07ca155c232866307d2050c09e886f0db61b9c241842d0dd61bf43748097080e034c00086a50dee18fc35f81a481a709c417c80970da21bdc3778405123d00ee20f837d07ca1574232803b06a900b60a6818d09c6)) (q (ReplayFast.packedGroup 6 0xdf406c841f085200542aa809709d60d8202bc2f905d200fc0ee80b5017e0ec437740518086012e1cd86fa8093002c01d40418d4205bc0204045880201a200fc01f0087002c2e2803b80761bf2020c127024601240848008807710ac238403980960d8200fc01f0db500a61f280af034a082c3c182b90fee05940c88205037e086410a804c803f1bec0148163003d00a637d800b03c602241d980330da2039437186e104d20df40d283e509b2124408982ef010a005439a84190f0611340a286ef068202fc1aa80230ff9004e01085228017002c2e2800b0dfa004c2e4828c80271bf4014803903ae00ec00585450026070c02086e90b5a09ec48588ef03a21a140db8053023a04441a2829c80831bf4009800b0a8a00a401c86ed0076075c02086e70086085c16485a305f209c402286d1058a021c03686ef07c20cfc2c98051035612ec0f5857911060f2c1a2853680a3002c37b80f50c361a92022c16309320c6c1328233061d010e00586a90ded010613c8067016100a637e804500761b8c175800b0072092c37b817f0dfa13f4376809100ae18ac10f81f7002601cc01486e700d600ec04880290dee002c27e817f05d6092c02b862b0446010410f824901da19342d1826b045a07ec0ff81fd0b1e18c431c86370c7603fc17d86750bb606ec39f85d7110e0e2420683f10bde1a0c163844707b500a637b800b09fa05fc175824b00ae18ac1118041043e0924076864d098a0b04396826910460cd421986310c6e06c40d687170bb61c340f3884d0086080c31286270c4617942e8805106b217d401480c10206051c096813080e7002c12586f702fe13f437182eb0dda024402b862b043e07dc157808100d71ba42d6892680af1c14168403980721bf4022c013051900e61d9858b00661b6c37e803b0016151437b86ed00720a2c4838595010e004c11582f302a21ba42d1827105ca01cc10b80450dde0e1c1ea80bf010619bc42a875906c6101c20683230b7a15ec3ef806b08da22f402b40838b161c5c3248679113612c40de83c303f61862036c3d5070e1bdc362885b00da232431f8447067a11ac38483a30cb101162688035008a15e42dd407380760b941d982710b46021c36d890700661bdc00584fd08d2032403986ef070e0f5429786af0c9a0c8c18f83dc80e71bdc234827105ca002c27e80c9097e0eec1f0805b0d2222dc2428179030e0c7c14b83dd0abe193419c869f0fd1016e37b84690a6a09c42d1858b0c921a743648083059a1fa42e1838901fa0cec205844a80731bb401983b30db61bf401d800b0dee1b8c0c282eb04d2024414986310c6e1c5c38686e509a2004c02d83b702c60fac01c812f05a6227c0cd86e9016602d43c581f080b71b6c268803b05d60ecc0058545011a1b4402d86ef07c201cc374821701ba1da43b881c0811b058c097889f0d6e1ba2039c5270f520c3202dc2690dee0e1c1f986170e661bcc1ea809308920bf446a403b8016171401d404589a20f8419f85250f6e0a7c0f483528077004c38786fd0862056c2de890b0f260ddc1ba8124806b1da40b888290f6d00be36d875f008900ae017803480271724005c6fb0026002c37683e50056032c20c80f90346107c0dc402b811a004c00586ed034a0bc4015803b0db60f941be809f01be166c37b85050b6a17fc4688407081e1074348878308be1a740ab87f70cc6016c22a817b077215543d980db0a66090438c81c90dcd016e1be83e508be0eec1c781d3089a09bc193847f09b614f431785550cb2139419d80eb100e1b9a005c01306fa027c06f808d0b361bdc28285b500b60bc420d80d70b6e0f141f084510d7a161c2ff86630d921b6c1d98113041a10fc1cd853300161ba202dc01306fa027c06f808d0dee146438786e70b1607b436d8175015613341e286ef01c202fc0398657087e194c340867b0bc2191c349830d0dd2016c0c582aa80b71c3c17982fd05fe04fc079805a80e7004c04685b500e6108c15281b9071902ae37b817f00260df404685050b6a1c6430e8533048a155418b8149002a05ec0a1815f08cd027e009812b0da100ee009848300560df4106849100760f940bd84e10f06117c193815703a61152046c0130113088437e40838b46039a02bc2e509ce12c2009c6fb0b8e004a022c6ab0e82065a009c0130da200ac37e82d901860f64022814b00ae075c04180d30dcd020e37b802109820a2c02280870b0e0b140d980890dd214ac2d682f3065a077c42f863f0bf6091c15480e9017a09ca02bc6fd008a1b6c019825f06360c4c0a88135061e015408a40458f22045c2d4871080271bec00988aa8087015c37b4013802600ac01080c306de0c1c37486e701be0a2c2ca81b305f209c417285a30b0e1bdc23480430d221c5c324869d04ea178c15882cd100e0e1c07e833b0ef60312021c5a30dee037c14585950982161c234817f0f36060c22d8507065a0f742bd864d05321a7c2f9880502d208da009c02b120e004a015c02b0b361bdc28286e3008a0bac37d804303ae02342e380830da2125438286c30b6e1d5c04f40838df61b8c022802b0086171c046859b0dee0c1c373868704d21594041809f880e1064376408f87ce058c0d1800f037203e2046c6fb0b361bdc17588d10bfe1a6c20384170c7614ec0ae86d080871bec015859b0dee) (ReplayFast.packedGroup 6 0x160c03e8041124e01e43b48073061602a2025c863050200ec374803909de159a022c0d10ecd010e04988d9008202041408597060201e2003c8d9050a001c053807f07320122014c0710881006e1be807d026e195c1f0804480270a0418085388003004c000800d8126070c02485ba800b028400640018036001404e885700010016025807d0dce00a437482f904e2010c36d86d1058a1bf402086ed00261bfc37d800506fa1bbc42d86c5087e18fc32b87090dea0a92014c02900971bf42e2804a80531bf42e2807d0036010c02d86fd00821bb400980810df600a400282f1021e035c277806280b716c41af827b00b6042c14487488087010c00dc6fd00da171400d804b8df6004c040837d011a01341b0401b8dc6012c2e286e905c6004c37d84cd00361b9c17c80410dda004c3688617000a1bba025c5c50026012a036c6fd0b8a1b8c37e86fb04be004c26886e700821bb400f837d01621374176801500d61b4432b84f7087e0fcc377400580fa01ec00280bc803f0df4105801f0ab1004e00988aa80b70dcc02d40518126025c09c404389a2010c3af890504fe01440044035810201f401a405380a60e0c0f2406980da001c03440838b8a002c37d4041818a010400980c48083027c048808300820d82062c6fd0187081c37e85c700150306274854080030e7c00040bd8396000205cc2cb000102de1e7800080eb01d400040b583b20002058c155000102be12d8000813b027400040ab831e0002054c1a10001029e1338000813f1e7c0004097919e0002049c6cb0001024615e8000811f073c000408d864a0002044c4d50001021e3f88000810b21dc00040838a420002040c475000101fe420800080fb132c000407b911e000203bc8f7000101ce3e7800080db1f84000406b8e460002034c8d70001018e24b800080bf029c000405d91f6000202dc19f0001015e460800080a3212c000404d887a0002024c8350001010e3f1800080831444000403f8926000201ec4d3000100ee19880008073123c000403788f20002014c6510001007e03d8000802f135c000400d80021d4c33b400b82c20006000800d00161bf42e483bd0df500460e68282801b171c000c001001a1bb2000c00b006e0044000800b0b3600a41d986db006621841db801f036a065403e803900a2106c37482e90b6e1af436386490c1212c40fb84c9043200f41ba8017023601340a283ae807300a40088001006600bc1db402980221b44000800b058a00ea008c0010016058c03f86e3016e1114296400180160044000816304b10006005800100520434373402980160004008807f0dd201043d086e304d6168c0b186f705f200a437e82e3124a131c01f86310c6e1c140fb87170c921c34361830d0742171437d820b062e010c2db84ef020a11ec10d83ef0071010e00880290dfa171437d840702b900a6005805b0003002c008807f0dd2010437181630dee04cc31886370e2e19243868001016e1b9a000c0410016004403f86e304d61bdc17c802900021bf402b82208083002c008816300b900a637b809111fe106c31885670c9213cc281804880230104008870f0016096436880110e1e002c37482f904e2010c01480150e6a0df4231851f038900a6374805f00161bdc105837d0052156435184cd0c8e0d9a021c2070085017e008870f0016017622286da80b710c4238405180161b6c02881db0dc5014636886db0b36171416186fb0e0a1b0c3ab84ef092100460058011078e03bc031825880231bdc37480110086106c02886e30122066409985670da218c431c863709de13cc28186750e1a1bd437b818100161bec377820b078a0df423484c10aaa060c48a8533071203c2028c6e900860ba420d80110b46002c0c68051094616dc37786bd00761c5c005818d001a1ac432e820680a3002c37480430b6a004437b84ef09e6140c476820b0a32036437380510c9a1a7c01440518016063417485190dce014433786f50dde106c043860510a609c417c820b0b4612c416681f70202025c2e9837b0d12155422583c50a660e52028c27105f2162c2d1800b0e2e19243eb86a5035a0802021c00b006d0106005803b829a1b9a01bc6fd06d224c423840118dee004420d80370dc6024433885670c6213cc281864900920eca01bc2e90836168c00586db032a0ecc430801f0b6e1af438b86490d4a12c40d581f7049e132410c8031006e04ea00fc00b09de007a008c6f700161b44043801105c2185431886390c6e1c5c32486750e1a010437e84830df6010c203885500a2149c258822f02d6015c01d80b903120c8c3f540578dee13ec278804880a302dc22286d6809309ac17085a300160be429384b1045e0142021c00b08e1010600581570fee059412b86fd0082108421780430686025a021c00b047203ba020c00b08e21bf201dc2f900b5004637180110df900a61be85550ab214cc25084cc803f0654430830500be0c6a006c00b00520f9c0b1800d085a17a40208076801b00a4005803b0b8a1bec1838029003e0f9c005803b0b8a1bec02187a10dc6037c37b86e7009218c431b87170bb61c340478469098206cc02e800d091101460b5820080930bbc2d3404381521d4c197829e805300a40d280430df500a6005814d0092007c00580430da21b9c02886e900ae1b8c37d820b0052))) (q (q (ReplayFast.packedGroup 5 0xbb4030870f00160df437688eb0f8618c431c86370e2e19d42ed802500121ba413585a10022101c00a8855004202c2008c0010cf2119c23183d107c210fc0d786ef077e1e9c1c380bb0bc60d8c237849b093a1e62004c03d00260a04004801b00220d82012c00106fa1b8c36886e7104e071c17980bf0632008637783df0cc5001e10380330db61c3c005837d092200540358463089a001c0a7401f840e007601e801e802f013c08f40118aee0132004c301050208442d7820f0bee249c09e82510cfd001e08780ab0002042c087835f002e001c02380090ec200c40f781d502e62392003c10b0b620d7c00b803702ee0a1c09e825d07c605cc16d40018002001c03a807d11561bf400880b7040d004637e859b000e000413c80af00320bc403e88ab00821bb436880110a8a13fc25186ef07c200d442c80628023001c04e801d0002006403e88ab0066075c02086ed11b2020437d837d009a023405e801106c2038c004884f07f213bc0c9401d800e000446c83010f1a00a415b4019905a110404d805c800f00fc01580010066006401084830df6092c37180410dda0094374800709de01241f7806f003a1b42003c0010066075c0158019000e01f4010809311b20104040807f0b7200e4210803b0e7a218c286860c804b024c140805a80431b8c0008033005605f400c80410dda008402186e9014a09ac01f80a30089008601580010066006401086fb04961b8c0be804103ae1bb415080810da223ac1e483d9007e0bac29d8415029619b403e86390c6e021c01380250bfa177433a862d09de144c08c882f07a6087c09485e703f2031a01fc051003100ae05a801980321bf42e3801d800200ac1f5816301ee03340cd808f00fa00742bd886500aa012c01d8009108e014c060401d87d60004015816303360ca403e804101020164059803b003a00fa02cc00100560ca40b1808f07d601f446c804102ce0254431893f108e1834286805500a62142022c0010dde0114032404b87d617ac1bf805880331bf437180010066075c02086ed0da20f2400c859900da05f417687c30c721c1433a86c300961bd43ab86ef09de13fc19f80690df5012e2bd807080370c0408340198dfa171c37180010066075c1e4804111d601f4376808100e6218c025803b080e106c01f870f0032007409085c500361bea039c6fd0dc601b417686d100821bb4000803303ae0f240be87c30c7219d42e388eb00fa23640408583070a01c420d86f5074a1bbc18e84df007202e44158377045101c62e385c500fa000446c80810df60df4026808d06c20a94148865680db171c03e801f040d016e180808111b2) (ReplayFast.packedGroup 3 0x15c106823f0a8500162e2859b018622ac00186d10df61b8c3768473003a0df417781f3005a18e438286750d861bd43ab86ef09de0f8422886630161000e00180051156000c37e86e300020fac00f80070b8a1bec0ae800f06fa00f440e82450cc611441a083550046019c000817d0dce1a1c0d981e105a9001e36d84dd040d000e37e82071156001c37e86d1003e0e6c06a800100321b9c00f839b0dd209c401e802f00121bb4387859b01b21ac417c863f0c8a184430782cd01f6002c211801500c6000c04d801680170df4233846307c2084a004c3e5085a02b403b400791561bf4103801f0dc61b44003817d058e)) (q (ReplayFast.packedGroup 2 0xe45583eb000605741be803d1026022c1fa843a800b171400080c3000a1bb436888ab00061bec00e837d007a001c17880090dde035c37a84ef0cde02c403185510cf2094c331827f0fee150c1ae835f00be10ec486800b0282050c04c86e6801300f41be83e108a2198c2ac801509ee01aa003c0010112) (ReplayFast.packedGroup 1 0x1800d0001000e2e486fb010a000637e88ab000a020c2e2800111561bec00180090681)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2398907 : (runProg 6 (evenMask 217) (s2398907,get4 s2398907 0) p2398907).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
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
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h58 h60 h63 h64 h92 h94 h100 h122 h124 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u96 := (R (R (R Z4076 u32 32) u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have good : Claims4 f s2398907 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R Z1046 u5 5),(R u101 Z2317 101),Z3445⟩,⟨Z446,(R u121 Z1274 121),Z2541,Z3724⟩,⟨Z609,(R u96 Z1580 96),Z2769,Z609⟩,⟨Z879,(R u100 Z2056 100),(R u121 Z2944 121),Z879⟩⟩,⟨⟨(R u65 Z71 65),Z1101,Z2358,Z3515⟩,⟨Z478,Z1341,Z2616,Z3789⟩,⟨Z700,Z1731,Z2796,Z700⟩,⟨Z909,(R Z2140 u58 58),(R u57 Z3112 57),Z909⟩⟩,⟨⟨Z264,(R u71 Z1175 71),(R u63 Z2385 63),Z3575⟩,⟨Z505,Z1396,Z2651,Z3875⟩,⟨(R u71 Z749 71),(R (R (R Z1817 u67 67) u97 97) u103 103),(R (R Z2856 u103 103) u127 127),(R u71 Z749 71)⟩,⟨Z947,Z2193,(R (R (R Z3210 u94 94) u122 122) u128 128),Z947⟩⟩,⟨⟨(R u71 Z365 71),Z1227,Z2483,Z3651⟩,⟨Z567,Z1506,(R u101 Z2729 101),Z4028⟩,⟨Z802,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u57 Z2923 57),Z802⟩,⟨Z991,(R u100 Z2254 100),Z3339,Z991⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z1054,Z2330,Z3458⟩,⟨Z455,(R u121 Z1280 121),(R Z2565 u58 58),Z3754⟩,⟨Z631,(R u96 Z1585 96),Z2773,Z631⟩,⟨Z884,(R u57 Z2070 57),(R u63 (R u57 Z3011 57) 63),Z884⟩⟩,⟨⟨(R (R Z163 u3 3) u36 36),(R Z1126 u94 94),Z2366,Z3527⟩,⟨Z482,Z1363,Z2633,Z3820⟩,⟨(R u7 Z716 7),(R u100 Z1750 100),Z2801,(R u7 Z716 7)⟩,⟨Z915,Z2144,(R u121 Z3136 121),Z915⟩⟩,⟨⟨Z290,Z1194,(R u63 Z2401 63),Z3589⟩,⟨Z522,Z1447,Z2674,Z3880⟩,⟨Z769,(R u100 Z1851 100),Z2888,Z769⟩,⟨Z954,Z2219,(R u64 (R u63 Z3272 63) 64),Z954⟩⟩,⟨⟨Z386,(R u57 Z1239 57),(R u57 Z2490 57),Z3666⟩,⟨Z572,Z1510,(R u101 Z2740 101),(R (R Z4062 u60 60) u124 124)⟩,⟨Z811,(R u101 Z1933 101),(R u57 Z2927 57),Z811⟩,⟨Z999,(R u100 Z2264 100),Z3384,Z999⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1067,Z2340,Z3479⟩,⟨Z459,(R Z1312 u58 58),(R Z2589 u122 122),Z3775⟩,⟨(R Z647 u69 69),(R u96 (R (R Z1653 u92 92) u94 94) 96),Z2784,(R Z647 u69 69)⟩,⟨Z895,(R u121 Z2096 121),(R u57 Z3015 57),Z895⟩⟩,⟨⟨(R u100 Z183 100),(R u71 Z1161 71),Z2370,Z3563⟩,⟨Z488,Z1367,Z2641,Z3837⟩,⟨Z728,(R u100 Z1754 100),Z2805,Z728⟩,⟨Z922,(R Z2164 u122 122),(R u121 Z3150 121),Z922⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1215,Z2415,Z3596⟩,⟨Z529,Z1493,(R u100 Z2683 100),(R (R Z3957 u60 60) u124 124)⟩,⟨(R u96 Z787 96),(R u100 Z1867 100),(R Z2906 u128 128),(R u96 Z787 96)⟩,⟨(R Z964 u67 67),Z2223,Z3322,(R Z964 u67 67)⟩⟩,⟨⟨(R u65 Z415 65),(R u57 Z1248 57),(R u57 Z2503 57),Z3708⟩,⟨(R Z593 u92 92),Z1520,Z2754,Z4149⟩,⟨(R u65 Z843 65),(R u101 Z1939 101),(R u121 Z2936 121),(R u65 Z843 65)⟩,⟨(R Z1020 u92 92),(R u37 Z2278 37),Z3390,(R Z1020 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1080,Z2346,Z3505⟩,⟨Z470,(R (R (R Z1337 u92 92) u94 94) u122 122),Z2594,Z3782⟩,⟨Z675,(R (R u96 (R Z1657 u92 92) 96) u128 128),Z2792,Z675⟩,⟨Z905,(R u121 Z2109 121),Z3105,Z905⟩⟩,⟨⟨(R u100 Z187 100),(R u71 Z1169 71),Z2378,Z3569⟩,⟨Z496,(R Z1390 u92 92),Z2645,Z3866⟩,⟨(R u71 Z742 71),Z1765,(R Z2829 u39 39),(R u71 Z742 71)⟩,⟨(R Z940 u3 3),(R Z2169 u122 122),(R (R Z3205 u122 122) u128 128),(R Z940 u3 3)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u96 Z1222 96),Z2439,Z3644⟩,⟨(R Z540 u67 67),(R Z1497 u94 94),(R u100 Z2692 100),Z3993⟩,⟨(R u96 Z796 96),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R Z2911 u128 128),(R u96 Z796 96)⟩,⟨Z974,Z2236,Z3333,Z974⟩⟩,⟨⟨(R u65 Z431 65),(R u121 Z1265 121),(R u121 Z2523 121),Z3716⟩,⟨(R Z598 u92 92),(R u63 Z1566 63),Z2764,(R (R Z4159 u60 60) u124 124)⟩,⟨Z864,(R u100 Z2049 100),(R u121 Z2940 121),Z864⟩,⟨Z1024,(R u101 Z2310 101),Z3432,Z1024⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z1049 u5 5),(R u101 Z2320 101),Z3449⟩,⟨Z447,(R u121 Z1276 121),Z2544,Z3732⟩,⟨Z612,(R u96 Z1581 96),Z2770,Z612⟩,⟨Z880,Z2057,(R (R u121 Z2945 121) u122 122),Z880⟩⟩,⟨⟨Z141,Z1102,Z2359,Z3519⟩,⟨Z479,Z1358,Z2618,Z3792⟩,⟨(R Z701 u94 94),Z1732,Z2797,(R Z701 u94 94)⟩,⟨Z910,(R Z2141 u58 58),(R u63 (R u57 Z3118 57) 63),Z910⟩⟩,⟨⟨Z267,Z1177,(R u63 Z2388 63),Z3577⟩,⟨Z509,Z1397,Z2654,Z3876⟩,⟨(R u71 Z751 71),(R u100 Z1845 100),(R (R Z2858 u103 103) u127 127),(R u71 Z751 71)⟩,⟨Z948,Z2194,(R u63 Z3237 63),Z948⟩⟩,⟨⟨(R u71 Z368 71),(R u96 Z1228 96),(R Z2485 u128 128),Z3661⟩,⟨Z569,Z1507,(R u101 Z2732 101),(R (R Z4031 u60 60) u124 124)⟩,⟨(R u96 Z803 96),(R u37 Z1910 37),(R u57 Z2924 57),(R u96 Z803 96)⟩,⟨Z992,(R u100 Z2258 100),Z3351,Z992⟩⟩⟩,⟨⟨⟨Z35,Z1058,Z2335,Z3463⟩,⟨Z456,Z1288,(R Z2566 u58 58),Z3756⟩,⟨Z635,Z1590,Z2780,Z635⟩,⟨Z891,(R u57 Z2074 57),(R u63 (R u57 Z3012 57) 63),Z891⟩⟩,⟨⟨(R (R Z164 u3 3) u36 36),(R Z1128 u94 94),Z2367,Z3530⟩,⟨Z483,Z1364,Z2637,Z3823⟩,⟨(R u7 Z722 7),(R u100 Z1751 100),Z2802,(R u7 Z722 7)⟩,⟨Z917,Z2148,(R u121 Z3137 121),Z917⟩⟩,⟨⟨Z293,Z1195,(R Z2404 u39 39),Z3591⟩,⟨Z523,Z1469,(R u100 Z2676 100),Z3881⟩,⟨Z771,(R u100 Z1853 100),Z2889,Z771⟩,⟨Z956,Z2220,Z3318,Z956⟩⟩,⟨⟨Z387,(R u57 Z1242 57),(R u57 Z2493 57),Z3668⟩,⟨Z577,Z1517,(R u101 Z2742 101),Z4063⟩,⟨(R u1 Z823 1),(R u101 Z1934 101),(R u57 Z2928 57),(R u1 Z823 1)⟩,⟨(R Z1017 u92 92),(R u100 Z2267 100),Z3385,(R Z1017 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z1072 u69 69),Z2341,Z3483⟩,⟨Z460,(R Z1313 u58 58),(R Z2591 u122 122),Z3776⟩,⟨(R Z651 u69 69),(R (R u96 (R (R Z1654 u92 92) u94 94) 96) u128 128),Z2788,(R Z651 u69 69)⟩,⟨Z899,(R u121 Z2100 121),(R u121 Z3039 121),Z899⟩⟩,⟨⟨Z184,(R u71 Z1163 71),Z2371,Z3564⟩,⟨Z491,Z1384,Z2642,Z3841⟩,⟨(R u71 Z736 71),Z1755,Z2806,(R u71 Z736 71)⟩,⟨Z926,(R Z2166 u122 122),(R Z3155 u127 127),Z926⟩⟩,⟨⟨(R u71 Z320 71),(R u96 Z1217 96),(R (R Z2432 u103 103) u127 127),Z3613⟩,⟨Z532,(R Z1494 u94 94),(R u100 Z2685 100),(R (R Z3977 u60 60) u124 124)⟩,⟨(R u96 Z790 96),(R u100 Z1868 100),(R Z2907 u128 128),(R u96 Z790 96)⟩,⟨(R Z966 u67 67),Z2224,Z3324,(R Z966 u67 67)⟩⟩,⟨⟨(R u65 Z418 65),(R u57 Z1250 57),(R Z2511 u33 33),Z3710⟩,⟨(R Z595 u92 92),Z1553,Z2758,(R (R Z4150 u60 60) u124 124)⟩,⟨(R u65 Z849 65),(R u101 Z1940 101),(R u121 Z2937 121),(R u65 Z849 65)⟩,⟨(R Z1021 u92 92),Z2299,Z3408,(R Z1021 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1083,Z2348,Z3508⟩,⟨Z472,(R (R Z1338 u92 92) u122 122),Z2597,Z3783⟩,⟨Z678,(R (R u96 (R (R Z1658 u92 92) u94 94) 96) u128 128),Z2793,Z678⟩,⟨Z906,(R Z2112 u97 97),(R u63 (R u57 Z3106 57) 63),Z906⟩⟩,⟨⟨(R Z188 u67 67),(R u71 Z1171 71),Z2380,Z3570⟩,⟨Z497,(R Z1391 u92 92),Z2646,Z3868⟩,⟨(R u71 Z745 71),(R (R (R (R Z1787 u3 3) u33 33) u36 36) u39 39),Z2833,(R u71 Z745 71)⟩,⟨(R Z943 u3 3),Z2170,(R (R (R Z3206 u94 94) u122 122) u128 128),(R Z943 u3 3)⟩⟩,⟨⟨(R u7 Z339 7),(R u96 Z1223 96),(R u64 Z2445 64),Z3645⟩,⟨(R Z541 u67 67),(R Z1498 u94 94),Z2700,(R (R Z3996 u60 60) u124 124)⟩,⟨(R u96 Z798 96),(R u101 Z1891 101),(R u57 Z2920 57),(R u96 Z798 96)⟩,⟨Z977,(R (R Z2248 u36 36) u60 60),Z3335,Z977⟩⟩,⟨⟨Z436,(R u121 Z1268 121),(R u121 Z2525 121),Z3718⟩,⟨Z599,(R u63 Z1569 63),Z2765,(R (R Z4162 u60 60) u124 124)⟩,⟨Z865,Z2051,(R u121 Z2941 121),Z865⟩,⟨Z1025,(R u101 Z2311 101),Z3433,Z1025⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1050,(R u101 Z2322 101),Z3451⟩,⟨Z452,(R u121 Z1277 121),(R Z2562 u58 58),Z3733⟩,⟨(R Z621 u5 5),(R u96 Z1582 96),Z2771,(R Z621 u5 5)⟩,⟨Z882,Z2064,Z2999,Z882⟩⟩,⟨⟨Z155,(R Z1123 u94 94),Z2361,Z3521⟩,⟨Z480,Z1361,Z2620,Z3795⟩,⟨(R Z702 u94 94),(R (R Z1734 u33 33) u36 36),Z2798,(R Z702 u94 94)⟩,⟨Z911,(R Z2142 u58 58),(R u57 Z3123 57),Z911⟩⟩,⟨⟨Z287,Z1182,(R u63 Z2392 63),Z3578⟩,⟨(R Z515 u3 3),Z1402,Z2660,Z3877⟩,⟨Z758,(R u100 Z1846 100),Z2859,Z758⟩,⟨Z950,Z2217,(R u64 (R u63 Z3266 63) 64),Z950⟩⟩,⟨⟨(R u71 Z369 71),Z1231,(R Z2486 u128 128),Z3663⟩,⟨Z570,Z1508,(R u101 Z2734 101),Z4044⟩,⟨(R u96 Z804 96),(R u37 Z1914 37),(R u57 Z2925 57),(R u96 Z804 96)⟩,⟨Z994,(R u100 Z2260 100),Z3353,Z994⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1060,Z2336,Z3469⟩,⟨Z457,(R Z1310 u58 58),(R Z2567 u58 58),Z3763⟩,⟨Z641,Z1591,Z2781,Z641⟩,⟨Z892,(R u57 Z2080 57),(R u57 Z3013 57),Z892⟩⟩,⟨⟨(R u100 Z180 100),(R u7 Z1137 7),Z2368,Z3531⟩,⟨Z485,Z1365,Z2638,Z3830⟩,⟨(R u7 Z723 7),(R u100 Z1752 100),Z2803,(R u7 Z723 7)⟩,⟨Z919,Z2150,(R u121 Z3138 121),Z919⟩⟩,⟨⟨(R Z295 u69 69),(R u96 Z1210 96),Z2409,Z3593⟩,⟨Z525,Z1470,(R u100 Z2679 100),Z3882⟩,⟨Z776,(R u100 Z1857 100),Z2898,Z776⟩,⟨Z958,Z2221,Z3319,Z958⟩⟩,⟨⟨(R u1 Z398 1),(R u57 Z1244 57),(R u57 Z2497 57),Z3670⟩,⟨Z579,Z1518,Z2748,(R (R Z4137 u60 60) u124 124)⟩,⟨Z833,(R u101 Z1936 101),(R (R u57 Z2929 57) u58 58),Z833⟩,⟨(R Z1018 u92 92),(R Z2272 u124 124),Z3386,(R Z1018 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z1075 u69 69),Z2342,Z3500⟩,⟨Z467,(R Z1314 u58 58),(R Z2592 u122 122),Z3778⟩,⟨Z652,(R (R u96 (R (R Z1655 u92 92) u94 94) 96) u128 128),Z2790,Z652⟩,⟨Z901,(R u121 Z2102 121),(R u121 Z3040 121),Z901⟩⟩,⟨⟨(R u100 Z185 100),(R u71 Z1165 71),Z2372,Z3566⟩,⟨Z493,(R Z1388 u92 92),Z2643,Z3854⟩,⟨(R u71 Z739 71),Z1757,(R u63 Z2811 63),(R u71 Z739 71)⟩,⟨Z932,(R Z2167 u122 122),Z3158,Z932⟩⟩,⟨⟨(R u71 Z321 71),(R u96 Z1219 96),(R (R Z2434 u103 103) u127 127),Z3620⟩,⟨Z535,(R Z1495 u94 94),Z2686,Z3980⟩,⟨Z791,(R u100 Z1869 100),(R Z2909 u128 128),Z791⟩,⟨(R Z969 u67 67),Z2227,Z3327,(R Z969 u67 67)⟩⟩,⟨⟨(R u65 Z422 65),(R u57 Z1251 57),(R u121 Z2516 121),Z3713⟩,⟨(R Z596 u92 92),Z1564,Z2760,Z4151⟩,⟨(R u65 Z851 65),(R u101 Z1941 101),(R u121 Z2938 121),(R u65 Z851 65)⟩,⟨(R Z1022 u92 92),(R u101 Z2304 101),Z3424,(R Z1022 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1086,Z2349,Z3509⟩,⟨Z476,(R (R Z1339 u94 94) u122 122),Z2610,Z3784⟩,⟨Z685,Z1712,Z2794,Z685⟩,⟨Z907,Z2117,(R u57 Z3110 57),Z907⟩⟩,⟨⟨Z247,(R u71 Z1172 71),Z2381,Z3572⟩,⟨Z499,(R Z1392 u92 92),Z2647,Z3873⟩,⟨(R u71 Z746 71),(R (R (R (R Z1788 u3 3) u33 33) u36 36) u39 39),Z2836,(R u71 Z746 71)⟩,⟨Z944,Z2183,(R (R (R Z3207 u94 94) u122 122) u128 128),Z944⟩⟩,⟨⟨(R u7 Z340 7),(R u96 Z1225 96),Z2465,Z3647⟩,⟨(R Z545 u67 67),Z1499,(R u37 Z2710 37),(R (R Z4014 u60 60) u124 124)⟩,⟨(R u96 Z800 96),(R u101 Z1892 101),(R u57 Z2921 57),(R u96 Z800 96)⟩,⟨Z979,Z2250,Z3337,Z979⟩⟩,⟨⟨Z440,(R u121 Z1270 121),(R u121 Z2529 121),Z3719⟩,⟨Z602,(R u63 Z1571 63),Z2766,(R (R Z4165 u60 60) u124 124)⟩,⟨Z875,(R u100 Z2054 100),(R u121 Z2942 121),Z875⟩,⟨Z1028,(R u101 Z2313 101),Z3437,Z1028⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1051,Z2329,Z3456⟩,⟨Z453,(R u121 Z1279 121),(R Z2563 u58 58),Z3741⟩,⟨Z628,(R u96 Z1584 96),Z2772,Z628⟩,⟨Z883,(R u57 Z2067 57),(R u63 (R u57 Z3010 57) 63),Z883⟩⟩,⟨⟨Z158,(R Z1124 u94 94),Z2365,Z3524⟩,⟨Z481,Z1362,Z2632,Z3809⟩,⟨(R Z704 u94 94),(R u100 Z1749 100),Z2799,(R Z704 u94 94)⟩,⟨Z913,(R Z2143 u58 58),(R u57 Z3124 57),Z913⟩⟩,⟨⟨Z288,Z1183,(R u63 Z2394 63),Z3579⟩,⟨(R Z519 u3 3),Z1408,(R (R Z2668 u36 36) u60 60),Z3879⟩,⟨Z759,(R u100 Z1849 100),Z2886,Z759⟩,⟨Z952,Z2218,(R u64 (R u63 Z3267 63) 64),Z952⟩⟩,⟨⟨(R u71 Z370 71),Z1235,(R Z2487 u128 128),Z3665⟩,⟨Z571,Z1509,(R u101 Z2736 101),(R (R Z4047 u60 60) u124 124)⟩,⟨Z806,(R u101 Z1932 101),(R u57 Z2926 57),Z806⟩,⟨Z996,Z2262,Z3382,Z996⟩⟩⟩,⟨⟨⟨Z61,Z1064,Z2339,Z3477⟩,⟨Z458,(R Z1311 u58 58),(R Z2588 u122 122),Z3769⟩,⟨Z644,(R Z1605 u127 127),Z2783,Z644⟩,⟨Z894,(R u121 Z2093 121),(R u57 Z3014 57),Z894⟩⟩,⟨⟨(R u100 Z182 100),(R u7 Z1141 7),Z2369,Z3534⟩,⟨Z486,Z1366,Z2639,Z3833⟩,⟨(R u7 Z725 7),(R u100 Z1753 100),Z2804,(R u7 Z725 7)⟩,⟨Z921,Z2161,(R u121 Z3149 121),Z921⟩⟩,⟨⟨(R Z296 u69 69),(R u96 Z1213 96),Z2412,Z3594⟩,⟨Z526,Z1472,Z2680,Z3883⟩,⟨(R Z782 u32 32),(R u100 Z1865 100),Z2901,(R Z782 u32 32)⟩,⟨Z961,Z2222,Z3321,Z961⟩⟩,⟨⟨Z410,(R u57 Z1245 57),(R u57 Z2499 57),Z3707⟩,⟨Z587,Z1519,Z2753,(R (R Z4144 u60 60) u124 124)⟩,⟨(R u65 Z840 65),(R u101 Z1937 101),(R u121 Z2935 121),(R u65 Z840 65)⟩,⟨Z1019,Z2276,Z3388,Z1019⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z1076,Z2345,Z3501⟩,⟨Z469,(R (R (R Z1336 u92 92) u94 94) u122 122),(R Z2593 u122 122),Z3780⟩,⟨Z657,(R (R u96 (R Z1656 u94 94) 96) u128 128),Z2791,Z657⟩,⟨Z904,(R u121 Z2106 121),(R u121 Z3041 121),Z904⟩⟩,⟨⟨(R u100 Z186 100),(R u71 Z1167 71),Z2375,Z3568⟩,⟨Z494,(R Z1389 u92 92),Z2644,Z3861⟩,⟨(R u71 Z740 71),(R Z1763 u97 97),(R u63 Z2817 63),(R u71 Z740 71)⟩,⟨Z935,(R Z2168 u122 122),(R Z3183 u58 58),Z935⟩⟩,⟨⟨(R u71 Z330 71),Z1221,Z2435,Z3632⟩,⟨Z538,(R Z1496 u94 94),(R u100 Z2689 100),Z3982⟩,⟨(R u96 Z794 96),(R u100 Z1870 100),(R Z2910 u128 128),(R u96 Z794 96)⟩,⟨Z970,Z2230,Z3328,Z970⟩⟩,⟨⟨(R u65 Z424 65),(R u57 Z1253 57),(R u121 Z2519 121),Z3715⟩,⟨(R Z597 u92 92),Z1565,Z2762,(R (R Z4155 u60 60) u124 124)⟩,⟨Z859,(R u100 Z2048 100),(R u121 Z2939 121),Z859⟩,⟨Z1023,(R u101 Z2307 101),Z3427,Z1023⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1098,Z2356,Z3512⟩,⟨Z477,(R (R (R Z1340 u92 92) u94 94) u122 122),Z2615,Z3787⟩,⟨(R Z699 u94 94),Z1729,Z2795,(R Z699 u94 94)⟩,⟨Z908,(R Z2138 u58 58),(R u57 Z3111 57),Z908⟩⟩,⟨⟨Z261,(R u71 Z1174 71),Z2382,Z3574⟩,⟨Z503,Z1393,Z2648,Z3874⟩,⟨(R u71 Z748 71),(R u100 Z1799 100),Z2839,(R u71 Z748 71)⟩,⟨Z945,Z2191,(R (R Z3209 u94 94) u122 122),Z945⟩⟩,⟨⟨(R u71 Z362 71),(R u96 Z1226 96),(R Z2482 u128 128),Z3649⟩,⟨Z546,Z1505,Z2722,Z4025⟩,⟨(R u96 Z801 96),(R u101 Z1901 101),(R u57 Z2922 57),(R u96 Z801 96)⟩,⟨Z980,(R u100 Z2251 100),Z3338,Z980⟩⟩,⟨⟨Z441,(R u121 Z1271 121),(R u121 Z2532 121),Z3722⟩,⟨Z605,(R u63 Z1572 63),Z2768,Z605⟩,⟨Z877,(R u100 Z2055 100),(R u121 Z2943 121),Z877⟩,⟨Z1032,(R u101 Z2316 101),Z3439,Z1032⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2398907 ok2398907)
