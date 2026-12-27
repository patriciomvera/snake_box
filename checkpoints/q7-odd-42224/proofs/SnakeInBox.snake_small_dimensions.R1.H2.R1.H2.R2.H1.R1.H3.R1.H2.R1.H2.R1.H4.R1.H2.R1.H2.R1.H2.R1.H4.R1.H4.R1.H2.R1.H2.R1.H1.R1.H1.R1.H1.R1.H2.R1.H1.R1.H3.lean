import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2482639 : Store4 := (node (node (node (node (node (lf 1204357) (lf 92919941079177) (lf 1794253) (lf 1702429936701104186)) (node (lf 10403111059) (lf 16040452263) (lf 977398781112287384) (lf 3309863)) (node (lf 87421711769747) (lf 12282290327) (lf 531485236149411878) (lf 123156577386536)) (node (lf 106113677893785) (lf 140200686117051) (lf 139104127590573) (lf 138551351017536))) (node (node (lf 40134926016521) (lf 96218878664867) (lf 1513271052884049936) (lf 572024230805094494)) (node (lf 99516071190661) (lf 91882494582086001678942224) (lf 123710025195735) (lf 3309935)) (node (lf 88521223397525) (lf 1531963) (lf 62129454243881) (lf 126455380754476)) (node (lf 1351717) (lf 35738289045536) (lf 132507192090799) (lf 131954818023496))) (node (node (lf 95118293082253) (lf 59927477723173) (lf 6174711828) (lf 141304358904001)) (node (lf 1252047977422454807) (lf 132503030800529) (lf 53332690051105) (lf 117657945423896)) (node (lf 3468267126628559306774) (lf 68723570860061) (lf 128108608659625) (lf 139650057355316)) (node (lf 99517145063557) (lf 125907840344261) (lf 508967238281003056) (lf 125359358771296))) (node (node (lf 5436088337) (lf 1433647) (lf 122060287959238) (lf 3178765)) (node (lf 17593863929864) (lf 33538661720085) (lf 1876069) (lf 117658213859356)) (node (lf 53330676293663) (lf 69823350956091) (lf 62129722662957) (lf 116560715481146)) (node (lf 100616656707747) (lf 5369307144) (lf 9445818463007429755056) (lf 100616656707747)))) (node (node (node (lf 10000343173) (lf 128104984289445) (lf 14027432133) (lf 68726792364093)) (node (lf 29139004497941) (lf 35737416622125) (lf 68725987057749) (lf 3178801)) (node (lf 120407060603027) (lf 101717107974313) (lf 130857454854310) (lf 138549740404776)) (node (lf 123708011454621) (lf 140200686117039) (lf 9298240007368016167084) (lf 1753174))) (node (node (lf 92918464454789) (lf 129204227498147) (lf 132505178579089) (lf 572022031244836926)) (node (lf 117108525670533) (lf 132503030849709) (lf 123710025162911) (lf 3219847)) (node (lf 87971467575444) (lf 12819325083) (lf 7584161893) (lf 100067638165556)) (node (lf 55528894341157) (lf 141300197744801) (lf 140203773485287) (lf 123159530176596))) (node (node (lf 918820095555379332) (lf 97318390292621) (lf 14497259668) (lf 141304224555201)) (node (lf 118208171548823) (lf 8855301943827363070096) (lf 53332488618016) (lf 131951596797976)) (node (lf 14966595743) (lf 35738221912093) (lf 132506789388489) (lf 109963377180726)) (node (lf 125906229502117) (lf 125908377247941) (lf 141303419363565) (lf 139653010145376))) (node (node (lf 11879456909) (lf 7449485359) (lf 122060220711062) (lf 3244303)) (node (lf 101715094446217) (lf 32988905898004) (lf 7248584740) (lf 131951865233436)) (node (lf 53330676293661) (lf 69823350956079) (lf 139104396091627) (lf 126456320278586)) (node (lf 127005875314855) (lf 57179973951496) (lf 974951) (lf 127005875314855)))) (node (node (node (lf 11074117765) (lf 8560118009301034123428) (lf 13758931085) (lf 563017030879117372)) (node (lf 86321931657363) (lf 35737416605737) (lf 1567320846287667228) (lf 3350935)) (node (lf 981871590655615122) (lf 101717107875993) (lf 130857387475110) (lf 102266124582956)) (node (lf 123708011454609) (lf 140200551866527) (lf 1957999) (lf 1966192))) (node (node (lf 92919001391241) (lf 1053937981860438178) (lf 132506252353681) (lf 140754603065534)) (node (lf 7822230218758660702340) (lf 106114751766697) (lf 140202699612319) (lf 94568200896536)) (node (lf 2214846491) (lf 35738222026805) (lf 7047258153) (lf 109963242962996)) (node (lf 99517145063587) (lf 141300197630113) (lf 1144046262788374758) (lf 138552693194836))) (node (node (lf 1433745) (lf 130304007577741) (lf 1761367) (lf 1157564759124213952)) (node (lf 963857191877664914) (lf 1482899) (lf 123709622460577) (lf 94568469331996)) (node (lf 12819095703) (lf 68723570810925) (lf 1080992019110461640) (lf 125356540198966)) (node (lf 1368103) (lf 954875284611965060) (lf 141303419363537) (lf 139653278580836))) (node (node (lf 14026940553) (lf 7449600047) (lf 123709622509769) (lf 3227927)) (node (lf 6789122479188201341064) (lf 101167217803412) (lf 129757943210180) (lf 98967321215016)) (node (lf 87046200935750735069642768) (lf 69823216705591) (lf 139104127639725) (lf 1572928)) (node (lf 1035927981531652258) (lf 119311039013061) (lf 8523800663) (lf 1035927981531652258)))) (node (node (node (lf 13221798021) (lf 8560118009301034107016) (lf 62128917192777) (lf 2097405)) (node (lf 117110136283283) (lf 62125695672337) (lf 69825498701855) (lf 3277151)) (node (lf 33537319477269) (lf 106115288604825) (lf 57731273498697) (lf 116559775957036)) (node (lf 11476967587) (lf 1581121) (lf 1648386740367253550) (lf 117661166649416))) (node (node (lf 900803498022609028) (lf 59926672416811) (lf 1080987069898653840) (lf 141304359002353)) (node (lf 47830836387863) (lf 132504104607917) (lf 1144037465621446814) (lf 105563317338136)) (node (lf 2080595991) (lf 33539064504365) (lf 62129453998121) (lf 125356405981236)) (node (lf 125906229436579) (lf 1153027620231053472) (lf 1974385) (lf 126458199326806))) (node (node (lf 2214731785) (lf 8707655931444491223180) (lf 64877494984726) (lf 3211529)) (node (lf 13745439023113) (lf 1532067) (lf 1153045214564909216) (lf 105563585773596)) (node (lf 1318945) (lf 1564735) (lf 16040943787) (lf 139650191573046)) (node (lf 1324087980348211239) (lf 15436677319) (lf 9445818464107210014896) (lf 138554572243056))) (node (node (lf 7674638256168252833928) (lf 11745452199) (lf 123709622493337) (lf 3227941)) (node (lf 7969822190145161576584) (lf 64875347238934) (lf 129757741613220) (lf 1376296)) (node (lf 106113677910169) (lf 96114251522628260181950494) (lf 139104396091597) (lf 123158187999296)) (node (lf 468400752277372964) (lf 8560226109437932765320) (lf 7986667575) (lf 468400752277372964))))) (node (node (node (node (lf 1335429) (lf 128104447402149) (lf 1925325) (lf 2072701)) (node (lf 1237139) (lf 16040583343) (lf 1008925627905540248) (lf 3326247)) (node (lf 102815008792731) (lf 105015642742935) (lf 64878166204454) (lf 125355600674856)) (node (lf 123705863938201) (lf 106115691372719) (lf 130307497500845) (lf 139650862661696))) (node (node (lf 40134926082057) (lf 102816082665643) (lf 1513271053890756624) (lf 572024230805094462)) (node (lf 117108257235077) (lf 91882494649641645491191824) (lf 140202833862875) (lf 3342703)) (node (lf 88521223397517) (lf 67624193466427) (lf 7047274569) (lf 131952938975276)) (node (lf 29140078370853) (lf 35738154827808) (lf 140203907735783) (lf 138551887888456))) (node (node (lf 95118293049477) (lf 2213825486369090469900) (lf 696340) (lf 141304358772929)) (node (lf 100615582834835) (lf 132504104607889) (lf 53332555735073) (lf 123155503644696)) (node (lf 10805829787) (lf 35738221977645) (lf 132506789404873) (lf 102266795671606)) (node (lf 125906229469349) (lf 125908377215173) (lf 508967238280806448) (lf 126458870415456))) (node (node (lf 5436219409) (lf 3288719403) (lf 122060287959190) (lf 3195149)) (node (lf 88520954929289) (lf 4026966052) (lf 7248609381) (lf 123155772080156)) (node (lf 35736342732825) (lf 35738356211759) (lf 68727060930605) (lf 117660227125306)) (node (lf 127004935774371) (lf 57179973951496) (lf 1007735) (lf 127004935774371)))) (node (node (node (lf 11074084997) (lf 128104447385737) (lf 15906513101) (lf 68727664902236)) (node (lf 46731190542357) (lf 62125695688749) (lf 53332555767837) (lf 3309873)) (node (lf 120409073885339) (lf 101717107974297) (lf 1071984270166769830) (lf 139649252048936)) (node (lf 106113677861009) (lf 140200686117023) (lf 8855504637150434525356) (lf 1835104))) (node (node (lf 92919001325701) (lf 129205167038635) (lf 132506252353737) (lf 141304358887647)) (node (lf 117110136348821) (lf 106114751783081) (lf 140202833862815) (lf 3342715)) (node (lf 87971467575436) (lf 105015911211163) (lf 62129454227529) (lf 102266661453876)) (node (lf 1315106069726691365) (lf 106115288670369) (lf 131407411994799) (lf 125358553464916))) (node (node (lf 918828891648401540) (lf 95119232770189) (lf 118761551593620) (lf 141303419248833)) (node (lf 118209782161559) (lf 1499317) (lf 123710025179297) (lf 138548666662936)) (node (lf 10671579287) (lf 68723839311917) (lf 132506789388457) (lf 116560447045686)) (node (lf 125905692565637) (lf 117111747289221) (lf 132507192107185) (lf 126459138850916))) (node (node (lf 14026940557) (lf 4228243499) (lf 123709622509781) (lf 3260687)) (node (lf 119309428007061) (lf 32988905898004) (lf 59380608049188) (lf 138548935098396)) (node (lf 35736342700049) (lf 69823350956063) (lf 132507057873069) (lf 131953878499386)) (node (lf 127005875364007) (lf 114912455614661) (lf 974935) (lf 127005875364007)))) (node (node (node (lf 13221601413) (lf 8560081976655523119240) (lf 15906480269) (lf 68726725247036)) (node (lf 117108257235091) (lf 62125695672361) (lf 1826911) (lf 3178833)) (node (lf 981886983952621714) (lf 106115288703145) (lf 1908841) (lf 105564659515436)) (node (lf 7084274890716363292816) (lf 140200551833775) (lf 69826572574823) (lf 2064508))) (node (node (lf 110512261177481) (lf 1053944578930204834) (lf 1080987069898653896) (lf 140754602934462)) (node (lf 7822230220957683957892) (lf 97318390276241) (lf 140202699579551) (lf 98966247473176)) (node (lf 2214846487) (lf 35738222026797) (lf 57731139051561) (lf 116560312827956)) (node (lf 125905424130211) (lf 869299194036617376) (lf 1080995317913796782) (lf 139652204838996))) (node (node (lf 1433759) (lf 130303739076749) (lf 7919616087) (lf 1157564758318907584)) (node (lf 963870386419851410) (lf 1532087) (lf 141302345441441) (lf 98966515908636)) (node (lf 14966579351) (lf 68723570810909) (lf 1080992019110232232) (lf 126456051843126)) (node (lf 30239724216359) (lf 1026932878649892996) (lf 132507191877809) (lf 131956831289446))) (node (node (lf 11879587985) (lf 11879702695) (lf 123709622509721) (lf 3277083)) (node (lf 7969714099905612644488) (lf 1499191) (lf 129757943210148) (lf 100066832859176)) (node (lf 88521357631641) (lf 69823216705583) (lf 139104396091621) (lf 109964048269376)) (node (lf 1384489) (lf 128107668971721) (lf 8523800631) (lf 1384489)))) (node (node (node (lf 7231862348606289805445) (lf 1400875) (lf 53331750363153) (lf 2072812)) (node (lf 86321931657349) (lf 35737416572945) (lf 69825364418591) (lf 3318163)) (node (lf 51129505521685) (lf 864792845495992488) (lf 57731273498665) (lf 117659287601196)) (node (lf 1351843) (lf 35738356162593) (lf 1648386740300070958) (lf 123158724870216))) (node (node (lf 1155085) (lf 33538393350181) (lf 1744981) (lf 141304359002337)) (node (lf 47832447000599) (lf 132503030833297) (lf 1144036915530088606) (lf 1245208)) (node (lf 4228112407) (lf 33539064504349) (lf 7047028777) (lf 126455917625396)) (node (lf 99517413531813) (lf 9445602264933327044768) (lf 62129856946257) (lf 131955757547606))) (node (node (lf 3288473609) (lf 1062946280693907596) (lf 122610110881991) (lf 3227913)) (node (lf 18143619751945) (lf 1532051) (lf 1153045214564843680) (lf 1277980)) (node (lf 35736342749213) (lf 35738356244535) (lf 130857723322538) (lf 105565599039546)) (node (lf 1324114368627277863) (lf 15436792007) (lf 8892402629997261095088) (lf 139654083887216))) (node (node (lf 10134659219) (lf 12819226795) (lf 119311307448473) (lf 3309861)) (node (lf 7969822190145161560200) (lf 64874877337622) (lf 1062977070777794724) (lf 109962437656616)) (node (lf 123705863954585) (lf 106115691405495) (lf 139104396091565) (lf 125357211287616)) (node (lf 468400752277372936) (lf 8560262138234951729288) (lf 8523849851) (lf 468400752277372936))))) (node (node (node (node (lf 10872832132) (lf 128104984289447) (lf 1925339) (lf 68727732019293)) (node (lf 1269907) (lf 8781505959783715651750) (lf 14967070875) (lf 3195179)) (node (lf 120407194837147) (lf 855785096552431766) (lf 531485236149411878) (lf 126455112319016)) (node (lf 106113677893777) (lf 106115691372703) (lf 139104127393965) (lf 1638472))) (node (node (lf 1188972293469110281) (lf 129204361732267) (lf 132505178579145) (lf 572024230804963390)) (node (lf 117110136316053) (lf 97318524526761) (lf 123710025195679) (lf 3252619)) (node (lf 86322065875085) (lf 549473243426676778) (lf 7047274537) (lf 138550008840236)) (node (lf 55528357437477) (lf 106115691389089) (lf 132507192058031) (lf 139651399532616))) (node (node (lf 112710479093893) (lf 3984712917445207425036) (lf 6174711828) (lf 141304224686305)) (node (lf 118207768879251) (lf 7084346957107568115856) (lf 53332622934048) (lf 125354526933016)) (node (lf 10805829783) (lf 35738221977629) (lf 132506789404841) (lf 105565330604086)) (node (lf 125905424130181) (lf 117111478853765) (lf 508967238012370992) (lf 131956428636256))) (node (node (lf 9731940489) (lf 3288719399) (lf 118761685827734) (lf 3162383)) (node (lf 119307817394327) (lf 4026966036) (lf 59380608049188) (lf 125354795368476)) (node (lf 53328528777241) (lf 35738356211743) (lf 68726792429613) (lf 123157785346106)) (node (lf 100617059377319) (lf 6979919880) (lf 999542) (lf 100617059377319)))) (node (node (node (lf 13221568645) (lf 128105521225897) (lf 14027432077) (lf 68727664902204)) (node (lf 46732801155093) (lf 35737416622121) (lf 68725987057693) (lf 3195197)) (node (lf 120409073901723) (lf 106115288719529) (lf 127558852591782) (lf 98967589650476)) (node (lf 123705863905425) (lf 140200551866551) (lf 9298240007368015970476) (lf 1867876))) (node (node (lf 110511187370117) (lf 129205167055019) (lf 123709085524113) (lf 140203773386943)) (node (lf 117110136283269) (lf 132503030849705) (lf 140202699612375) (lf 85772107743256)) (node (lf 86321998758028) (lf 12550758555) (lf 62129454227497) (lf 105565196386356)) (node (lf 1315106070263595045) (lf 141300197695665) (lf 140203773485231) (lf 126458065109076))) (node (node (lf 148437157003280) (lf 130303739125901) (lf 14295793812) (lf 1157564759124345056)) (node (lf 118209782210711) (lf 1532085) (lf 123710025113761) (lf 139648178307096)) (node (lf 12819095707) (lf 68723839311901) (lf 128108474212521) (lf 117659958689846)) (node (lf 125906229436549) (lf 125907840311429) (lf 141303419363561) (lf 131956697071716))) (node (node (lf 10805715081) (lf 4228243495) (lf 119311441764553) (lf 3293455)) (node (lf 119307817394313) (lf 12416622741) (lf 130307766132933) (lf 139648446742556)) (node (lf 53330676293657) (lf 34638576148527) (lf 139104127639781) (lf 138550948364346)) (node (lf 819750800968704162) (lf 119311039013063) (lf 974903) (lf 819750800968704162)))) (node (node (node (lf 11074183301) (lf 8560118005452542083208) (lf 1062963875027648652) (lf 17181941996)) (node (lf 99516339626131) (lf 35737416605713) (lf 69825498701911) (lf 3195229)) (node (lf 1286173) (lf 106115288703129) (lf 62129454243941) (lf 1409068)) (node (lf 8265006124671624741008) (lf 140200551833759) (lf 62129856897071) (lf 2080894))) (node (node (lf 110512261243017) (lf 1053944579064422562) (lf 1008921229187940496) (lf 1153061708313116862)) (node (lf 1237015) (lf 132503030833321) (lf 1008928926708973726) (lf 100065759117336)) (node (lf 4228128799) (lf 35738222026781) (lf 7584161865) (lf 117659824472116)) (node (lf 99517413499043) (lf 1153027620231119024) (lf 1144046262788374702) (lf 123159664394326))) (node (node (lf 11678236816) (lf 792728653582860428) (lf 64877494984726) (lf 1157563658807279808)) (node (lf 1253401) (lf 1499299) (lf 1153045214564909264) (lf 100066027552796)) (node (lf 14966841503) (lf 68723570745373) (lf 16040960235) (lf 131953610063926)) (node (lf 56628003282983) (lf 127008023060679) (lf 141303419347177) (lf 138553901154406))) (node (node (lf 14027071633) (lf 12819243183) (lf 119311441666201) (lf 3178785)) (node (lf 7969822190145161576596) (lf 34638307581975) (lf 1062977070777794724) (lf 102265856147496)) (node (lf 106113677910173) (lf 69823216672815) (lf 132507057823949) (lf 116561118134336)) (node (lf 26940786663461) (lf 8560262142083443769540) (lf 7986798679) (lf 26940786663461)))) (node (node (node (lf 1122313) (lf 163830319906859) (lf 62128917192721) (lf 17181941996)) (node (lf 99516339658901) (lf 62126769446953) (lf 1576312652513853470) (lf 3342687)) (node (lf 51131384602653) (lf 833265998702641304) (lf 7584161895) (lf 123156845821996)) (node (lf 11476983971) (lf 35738289143856) (lf 132507192090855) (lf 125357748158536))) (node (node (lf 147336437301261) (lf 59926672416805) (lf 753749) (lf 141304359002305)) (node (lf 47832447049751) (lf 106114751733905) (lf 1843297) (lf 109961363914776)) (node (lf 6375596055) (lf 68723570860085) (lf 132506789404901) (lf 131953475846196)) (node (lf 95119098552453) (lf 1153027619828400288) (lf 62129856946225) (lf 138552827412566))) (node (node (lf 5435957257) (lf 1062944631225090188) (lf 122610110881943) (lf 3293449)) (node (lf 17593863946260) (lf 837769598329962642) (lf 9445746397715736690848) (lf 109961632350236)) (node (lf 35736342749209) (lf 35738356244527) (lf 1941613) (lf 1523770)) (node (lf 1324114369164197927) (lf 1646665) (lf 9445818464107209818288) (lf 139654889193596))) (node (node (lf 10403094675) (lf 16040452267) (lf 123709622395033) (lf 3211559)) (node (lf 1269787) (lf 531458844581478422) (lf 1892455) (lf 116559507521576)) (node (lf 123708011454623) (lf 106115691405487) (lf 132507057627309) (lf 126456722931776)) (node (lf 468400752277356552) (lf 8560262142083443769480) (lf 8389615675) (lf 468400752277356552))))) (node (node (node (node (lf 9463472261) (lf 101716168335497) (lf 15705260236) (lf 68727732019261)) (node (lf 1220629) (lf 1450033) (lf 14899962010) (lf 3260715)) (node (lf 102814874558611) (lf 106115288719541) (lf 130857454854342) (lf 131952670539816)) (node (lf 123705863938193) (lf 140200686117047) (lf 9298240007368016167116) (lf 1736788))) (node (node (lf 1188989885655154697) (lf 102815948431523) (lf 132506252353741) (lf 572024230268092478)) (node (lf 99516339626117) (lf 106114751783085) (lf 140202833862871) (lf 3187075)) (node (lf 720662262378037388) (lf 549473243426676762) (lf 57731273269289) (lf 139649520484396)) (node (lf 55528894308389) (lf 141300197744817) (lf 140203907735727) (lf 117661971955796))) (node (node (lf 112711552966797) (lf 3984766962290204688396) (lf 14497259716) (lf 141304224686273)) (node (lf 100615985504407) (lf 8855301943827497320616) (lf 53332622835744) (lf 126454038577176)) (node (lf 12819112095) (lf 68723839311925) (lf 128108608430249) (lf 1490998)) (node (lf 99517413499013) (lf 125907571875973) (lf 508966138500743216) (lf 138553498501216))) (node (node (lf 10805715085) (lf 4228259887) (lf 999917878962077846) (lf 3211535)) (node (lf 88520954912905) (lf 3557064724) (lf 6980149284) (lf 126454307012636)) (node (lf 35736342732817) (lf 69823350956087) (lf 132507057873125) (lf 125356808634426)) (node (lf 127005338443943) (lf 57179973951496) (lf 1040503) (lf 127005338443943)))) (node (node (node (lf 10000375941) (lf 6789194545579406164104) (lf 15906480325) (lf 68727664771132)) (node (lf 46732801187861) (lf 62126769446959) (lf 68725718556701) (lf 3277119)) (node (lf 837756402579759250) (lf 106115288719513) (lf 1071984270166769830) (lf 100067101294636)) (node (lf 123708011454617) (lf 140200551866543) (lf 9298240007367613317292) (lf 1884262))) (node (node (lf 110512261111941) (lf 837765199746654370) (lf 132505178546321) (lf 140754603065566)) (node (lf 7822122132367603810436) (lf 132504104607919) (lf 122610245099679) (lf 92369177608216)) (node (lf 87971467526284) (lf 104466155389082) (lf 7047258185) (lf 1474612)) (node (lf 95119098552483) (lf 141300197695649) (lf 140203773452463) (lf 131955623329876))) (node (node (lf 1302673) (lf 97318390243469) (lf 118761551593620) (lf 1157564759124345024)) (node (lf 819742003801809042) (lf 1482915) (lf 141302345441489) (lf 92369446043676)) (node (lf 14966579355) (lf 33538661785629) (lf 132506789159081) (lf 123157516910646)) (node (lf 8412490009117514285188) (lf 125908377182341) (lf 132507192074417) (lf 138553766936676))) (node (node (lf 11879456905) (lf 7449468967) (lf 119311441764505) (lf 3326223)) (node (lf 119309428072601) (lf 101716973625493) (lf 130307497435301) (lf 94569274638376)) (node (lf 53330676293649) (lf 34638576148511) (lf 130307900350637) (lf 139650460008506)) (node (lf 1035923583082487970) (lf 114912455614601) (lf 8523800679) (lf 1035923583082487970)))) (node (node (node (lf 13221666949) (lf 8560118009301034123400) (lf 1712209) (lf 17181941996)) (node (lf 117108525670547) (lf 62126769446957) (lf 53332690001951) (lf 3211615)) (node (lf 18143888236565) (lf 101716973658265) (lf 7047274597) (lf 109962706092076)) (node (lf 11208532131) (lf 9371806279240076607646) (lf 69826572574767) (lf 116561655005256))) (node (node (lf 756688309946753156) (lf 1417261) (lf 1080978823225868432) (lf 140203706269886)) (node (lf 30238650343447) (lf 106114751766673) (lf 1144037465621479582) (lf 102264782405656)) (node (lf 6375612447) (lf 68723839311931) (lf 7584161833) (lf 123157382692916)) (node (lf 125905692565667) (lf 1153027620231119008) (lf 1144045712696983726) (lf 125358687682646))) (node (node (lf 1187857) (lf 1062946280693907620) (lf 7919558678) (lf 3350935)) (node (lf 18143619768341) (lf 1499283) (lf 1013431976446263456) (lf 102265050841116)) (node (lf 8191210140627843104918) (lf 95509714816837451367415836) (lf 15906726059) (lf 138550679928886)) (node (lf 56628540153895) (lf 14362935495) (lf 9445818464107210014928) (lf 139653412798566))) (node (node (lf 14027202705) (lf 16040468655) (lf 123709622493385) (lf 3195173)) (node (lf 7969822186296669536392) (lf 64875347238950) (lf 127558718357668) (lf 105564391079976)) (node (lf 123705863954589) (lf 69823216672799) (lf 132507057823917) (lf 117660629778496)) (node (lf 26940786663433) (lf 7969930299079227113608) (lf 7986798647) (lf 26940786663433)))) (node (node (node (lf 22541666230281) (lf 163831125229611) (lf 1513262256791027728) (lf 2089087)) (node (lf 117108525703317) (lf 62126769446929) (lf 1576329145188270110) (lf 3285391)) (node (lf 51131384569877) (lf 864792845495894168) (lf 62129454243913) (lf 125355869110316)) (node (lf 1368227) (lf 35738289143840) (lf 140203907735787) (lf 126457259802696))) (node (node (lf 86321394720901) (lf 59927477755949) (lf 6174711828) (lf 141304358904033)) (node (lf 1252030385236410391) (lf 132504104607913) (lf 53332690051153) (lf 116558433779736)) (node (lf 6375858207) (lf 68723570860077) (lf 128108608659657) (lf 138550545711156)) (node (lf 125905692598437) (lf 117111747322053) (lf 62129722499121) (lf 139652339056726))) (node (node (lf 3288604689) (lf 1062946280693858444) (lf 122609976533143) (lf 3326217)) (node (lf 17593863946248) (lf 1482805) (lf 1153045214162190496) (lf 116558702215196)) (node (lf 53328528793625) (lf 35738356244511) (lf 68727060930661) (lf 109963645616186)) (node (lf 96218610196643) (lf 6979977289) (lf 9445818464106941382832) (lf 96218610196643))) (node (node (lf 1220755) (lf 12819226791) (lf 1008925627905638600) (lf 3227943)) (node (lf 155033153011739) (lf 12819292327) (lf 64878568865895) (lf 117659019165736)) (node (lf 88521223381137) (lf 106115691405471) (lf 139104127590605) (lf 131954281152576)) (node (lf 97318121824421) (lf 8560262142083443753096) (lf 8523833403) (lf 97318121824421))))))
set_option maxRecDepth 524288 in
private def p2482639 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xabc32088cb02060cbc16c82310c6119d602686650d4e19d24d7c57709e926b61a989788a0b164c28246778d5219da233c3d508cd26ae05a80f4935307440eb88ff0e411a7e39088ff0e3d19ae34f866a85eb0bd422b49218bce24824d3c1a70e3d26960218884934717ac2f6874c934315f42ee499f86b20ee24cec3810771266e2a185a30bbd26660d384e4932f00741fe4995818a118a27ac1bf09e9264e4c583b29323032c07a498f892a114a4c6c51d0a6a1e7a48ac5e7122919be026866f0d221a7424e48218b2220824acc08712b203d24c5c385070601524c4c35911f9261e0d481a30e05237e321853d11bd2046408853b0a461c124c2c5130c861abc29d85250d7a1b1c21588dc9023204437d4855857a21524c1c393072a01524afc0cb01f1013e027803112bd260615e83bc92ff16a4203497d86320ef24bdc03100f125e604782e492ef158c3c849758ac6184a4b9c03100a925c620c85c692df0714002496d86a2201a4b5c54909e123ae01788ea92d317ec3074967816a118a2acc2bf077508c62ac823092cb17ec3124963808205fc097496184ca0bda4afc0f901f601ec069495d83d2256e01a821692b302d422b465b8d4a196a4abc2e109c921762d185068faf0c3442e47598fae17dc3ac40e780da0024073803892ab17f44a9c48d0c1d254618982f0929f0224070494d8aaa177a4a5c55d0c35252619882e4928f11b422443e788360f9a4a2c33d10c9250e19b86889283026c0488004927f00d41fd493d8912110249bc01d126d24ee0d382e692730cf4172493783a207ea49ac0bb0bf20be2499c2b7054e0152498c5910bb924be14b83a28ccf199c026492d852e249a495c291074524a60a78112924f05a41d149258a7a13ca491c4190991247e19a891e924317b43ac491f82c60e7a48ec52b09d5246e04784449233059448bc02301c124562f487d69227150427940e381c6083a488c3330739243e023825e86db074c1b682f6921b09e40ce8234848b1584122490b878e13da484c339100d23462a088d0920f23840e28905842a13cc27b840f001a0f42429c1c510a5240e07a80f900122282480c53908320f9a47fc3d50a7e143247ec5f703ae0bda47dc5630d1123e61da83bd0716200247bc541042123d604682ea91e70d4417148f183160af418c83ba91df01341bc866b0d3e1a3a476c55f0c1923ae0e2821491d301cc02a48e7839606dc00248e5878614fc27b48e38792101a470c1c5079e13da46fc5a30a0e18bc25383d691bb168c2ef88cb071612ac31a48db8b3a141a46cc4a108c1235e063805491ab068417148d386ce0e72468c1b309e5233e1568054919b028c22548cb85860abc02a48c9885e0152463c579080d2316039827700a9230e065886a8c4f164c24a862691830cc417148bf87b6151c1eb48bd890a18da45dc5fb0c1922e62f985930a42140202dc05b00b20e8245bc14f090a12da02ec3e500ba0f7a45ac17300a918a604684428c4f18a42f18626916717fc19248b18be60dc417c48af8c8a214244fc223113d22b613f821691570f0c27848a98c7a185a453c35b064d2296199876c87230e3c1c880549147129c31948a185aa207a44fc10300a9227604f844886ff0df41bf427b892a18920a3c14704f5226e1528054843f087c12148998306225e215847d09bd225631d861891270d0c198871091230e241c58054911f085c0cb8218911b079402a488b868e1b2a444c343068e1c92443c2b5037e0862442c2db11070b64002427b84f60152440c1c910ff1604279487d8bd217ac38283d50dfd21ee2b984f290f30ad42bd85e090ef06ec15a821890eb103c30a48738bd217ac36383d50d8121c60f4821490df169c02a486d8b4618c2435c3d508c921a62fd85650c19219e0028093089521962fe860e90c70f0c27b41df83be084a430c51709cd217e1c3863086ff0dfc02a485d83ca216e1c1830490b309d40a3805490af0aac0f2821690ab0aac02a485383660012428c57b0c2d213e1ea850c888b122c222484d856206ec189820e9097212c15882b50efd212e38982bf0e4521262c08616908f11ec04980f68d0b1aa43424845862e0c64396484381260012343c63b0ef119ce339869f0d0d210637d879d0a961e8241fc315062e1bda41ec54d062e070c10a483b857e177a41cc56d1039026604c8004906f0b440024835891605a4262483385e20b4441348318a821422417c2d1105b0b3c002482b82960204067482982c60e8a413c1b9039a0012412c099104702b400248218926188240fc2d7000920762bf84069037157430648198126112240bc449088e024c00b8004902713dc40984f2902b123c3074813881e0f42408c5250f3d203e00e80de901b010412f4657809a195c337480b82f2062c02a4809891a1312403c1a305c520160d482e2900706740f84801830a01523ffc17d032201523fec3250c1a08e41ce47fb8aee072427947f9834e0b8a0ccc25f04b6066411a47f782da0e7a3fac1c30fe106d60e381b500091fce18983b48fe3152c160821900e21782344c5fd0c190a8602682a10cca1a9c34447ef83120ee23f6c1b1038200123f5c54503d2085a280c1d70a011fa62fc87e78176115a3f2c3c3088d1f8e3f187cb0a3a1f323f1c5290a2e1f4a3f0c7510a521d523efc2970739) (q (ReplayFast.packedGroup 6 0x6b252fc0870885094e12986f894bb0e1c4514a5b860e283e1de8a0f076d174e1dc85d3119529661c38307076d295e021801a84a7094c3c94a558bd213fa1b7c36f05f1094e3c382530c31294e0d2853709c929462b98614949f269c27248c7903a231c3e64a4d88e2275251bc57b146d292e2f58454949310ac26d4a478e4615cc38f4a4594821c32521c5ed0e5128ee149829d0e25094e129875c945704ec06e425384a61aea512c331064d288619a8169073d22f604a8323814e0012129c8bd0886021c0458323144228ec512831f04a629045154253948619143748723025e094c30d4a438f8a1c742bd861a94830d844884a3b94761dc451fc6490f1528ee29b808707320d8414e831f146a068406d81fc944328ec51e85370d0e0a7451c8a3f025e186c18f8a2104a6104c0088057009528fe371863b0dd9288630d831f0aba06842e385c10ce607e4137841f8cca1a4c20f432394420c8a514c57b0e290c8e19187710d3f18f43ca43238116021c0b68a410d3e14c4191469f873228a41d182910d3d28a61cc83330d3f28a418f4323810e022c520816d07320c8c148831f03421a7a514ca290c351a7e30d831f0aba139451443238732022c04383a307420ccc191861b063e06840fc81fd03a2008c34f4a29947e28a431c8722948305b41cc8537053a28d41d183230666186c4f6831f034207e40e8869f8bca06842ae85eb0bd2139451f87170d3e1c6a51fc1c904a604bc372431f85e20b2c18f4a3d8c7a19243e446878d0e1e0a51dca3b0fb619143e44a3b8c7618e43e24a3986be057451a4a378b021f3251ac29d074128ae3bc86450efd289632486470f89047608e844093f314fc4fc48bd9442289451589490e8218ec31c87370e7a05b429b829d07460ccc19a870d0da60e841ac835b0e520b5c16a861b000a15742b8858500861704203812b0b2222f2519c15d06be0e7a518c28d06ba0e72515ca2b145928be51787830c721dfa517c63d0c8e1f6a516c7410c7a1cb2515c90905ce069c514863d0e26289c3bd4a298e4e1f44513c5810c352896046872e9447057409e80dc9443179c50fc5ff0bc9287609a81370c490dce2ff83730b2e188a50dc5810e2928662c88508942f071c1784a1586c21892509c36113f528460fa84e6941f0e144654a0d8b2617bc31040b180fa02c2505c0b501b925ae1e0896a94131484503c5930b8128162b6861a94070d8448f4a01877a0edc1c28932934f068c4d349ff8812101a4fac5ff06c227d24fec5ff13e927ee2ff88e693f30f5447f8507050216d40f68555032e13ca4fbc41709b527d62f8827a91cf17bc47349f38a66139a0a6c14d02aa121a4f8c03b025d19ce011853903f908762c28571080d03fe07f8673043927be2b0891c92230a4448849ed804624024f5c1a509c927a614b85c6936306940fe493f8be60bda34ec5a90a0d052e3e085310e0102060a5808101a503a610980e90421081e079820701e912764b2839f073a04dc24e805f0cae1a7244dc2b311351aae158831907651aa6208844c8d4f103c2264029805201e2352c2a7056e1a6e1bf805502060cba34ac56b080d092e320824a8d2317e449f46838d221a0a32fc6910cbd013634d804c8cbb1a6c32e467f8d4a19fa33cc6a50cf119c635286708d1b1aa434a466d8d521a32331c6a90cc5199635386648c031aac300404d8cda0132332c665009919a6334804c8497092c4d848dd8c862372496c349125923ee1a588fa84970ae412544f58a8213d24f3c51709c9221e2a5888690af0c3442b483d806a20f2401c279100508c613e823093cb0e1c32083ba93ab190c4e0c4a709b104064d681010db526761ea8506927f02ec22a485987aa24fa335c66b00990cae2c88636849719044ce410184961dc416f843b10b20cac4f283b3061a27541dc864313ce17ec3ae833d127218341718087011a15740d089c1025e04a448782570082010c08049e78ede26fc36649e587060e144c58041025604bc03e80b10226000c00a840513c9275619588590eba251449c8489011a1b0a195c2d30497092c42c832a913f079c142432b8eba24e404686ba849721643b8843b05be0cac1d9831d113e27540de81af04960014083832e93cb08d412a49638052083a195c32b06fd21663b88859061e0ecc4c5896313c7026c45048e78b26188a42cc77110b20ee44738643124227863ca82218bf61792080c101044201524efc5310a6e1f32473c9db0f1504060828101080e001447389dd8452095a110c2250442101c084800493b7122421e49d9892618da305c4890c1521663b8835910b217f419e89d71271216642c875c93af021c09480fd064d274620b83de939717f419e860c90b3272c1bf407380e6216244fc9d1134a227a195c04106562756097812b002a041c05849d388e2135244fc89f025e04ac12a810b020e155c05884070012102c03c49d1934a097a2e9c4ab09b6174c31a42a985760aa402a49cf83a20bea44fc12b113e09524e6c5830ade101a4e5c04112c60cac04381a105cd0cae095832b04a9272615e82ab076e05d402a49c786a60b924e2c03501f522fe45f8508938717ec30549c18d5e069c36249bf867a26f604682e49377069c3e649b98aee13ea4dbc5550c6126c64d8899c936b0d4c19e86d693670c741de49b18702) (ReplayFast.packedGroup 6 0xd143c04b0b8bf6254a584c347160f0a741ce48e98bce0d9c3124143828623a2287c54707aa143a582c70f1607068c3794b018aca2bfe0d484e495fb0c6457dc2bd0556262c02a8af9818e0c12423c0c3108d2bde065846f08c92bd61a98af381120b92578c18b13152bbe0d488f295db046408f84c895d716bc1c4863090e30c4443846cd87aa1b32574c311018e03e2573c67f0cd12b96015800490db18e443648798c8a21e2571c53d09e11fee29e87fa95c315e430d4adf8b3a267256ec2bf06260842487c2b5121d2b6e3238618900305d44004ad985a21fb256bc577037e13ca557c35106aa1cac36b8313038629e2464c99b159e2322462c387076e0ed455788c495ab056406e4ad38a7a2172568c4a70c7e18ba567c5a30c5e05543184acd8bd6114a565c49308a52b260eb8502958f0ad42ec4ac582da0e8a561c7110aca1d9a560cab305c92afe2fb87e6957b02ac22441f583ea0e7255dc5f30a1a074417b41f585ee07d41714ab9853605bc1d140d382a6034a55bc15901e12ad604482ea9567021c2244ab18abe2662557c1490c652ab6004801504292aae0de804304be2aa612a855704692a9e04b80a900092a960b28808954717bc54e4aa18a2a141254fc5f1153b164c27f4a9b8926118254cc34b07392a5e20c84c6819f1194230815300f6033a54ac345073d2a4e24984c68cc31994330803c952302942244a8f8146112c00680f6951b0f14466491981122462545c4190a721712543c5610b812a160c2898094ef15a420348438146210a53ac29d0ce529ce05a849308c529b61e7844c94b7070c4a8487b8a9621ea52cc365149305841cf49a9868e0cdc39548cf8582233a4d0c5ff0ed926161b382f892d7069c27348df888e112446ec01707a521ce04180d29053067c0f6482181121f2619d82e48853262c1dd42bb857610a44d046cd894e1182363c5ad0c6119e615c83b88ba70a040f6449d8ac61832183c3230da90b1619186dc84e70a744144095812a1d72129c5750ace101a04ac253012a1e1c53b86ba849f123c4b440958f0e094c2fe824f0a6e14ec298851304e6025436286bd0d921fec358833f058a296c35a85ed15021b0c4c28a490cf2237c36642c58c82192c36686c3055f12244b440958bfa14dc292853b0a62144c3c882c5060e127441082af0d8e2934306855d0ba613c427981cd03721f2436e800507a20254208812e8f9313cc0dc81cd12d61e2c2158a490bc2175c24982c30b22012c31086ed150a00122e9c5e70bd61f22157c5fd0a262964439833f0c1a157415788110f8610ac52485d30c5a175a157c5a309e614242ec81b9055e07b2439c7170e421c7421588dc90431e740a58a5b085629243a884df092611c434887b6893b17f4244849d1042182c2ae860f067e1c5c39085a309e221741f585d6904317f438f833f0c1d0c1e28982b907720ef41ac83070ff61e743e58751104217b40a5842b149223742ef849315121f42410c7cb0ea217b4305855d0bb216442d186230fa10b16298853b0a6e1e44320864b058a1e2c24ec5fd0912127430786c7867e1c5c39382cb0bce1c3c1b8893505ee26a438d449d8e3e1f4419f8968858b144c53a4273849e14dc292853b0a62144c1298a7304e61b1435e86c70d921ae43fd86b1058a12742d1885d10e60f5436084531222124c1ac8634858b1ae42fe82c5093b290436642c58c7e2a04361427384a6093c536849d04e617f4298853b0a4a14dc539860e84e714dc3c88489150e15742fe853b0a2609cc16287730f061de42158a490bce20842eb4a898b221882162c71514821e52139c55d0a4a144c3c5878f0b4614242eb85d9086209cc1624a878a6214ec292853714e61a223e4c7c90f4a1efc215847109bd1276129824f0a6e1272542c095025d2a0e2fe8a818912183a536c5310a76149429b8a730bfa144c306855d14da29d63fd878c94db1f343d08a6d0fa529ce19b833f0ef61dcc3be877f0e2615dc536c1c91471203615b880c849f093c3ae48df89262592127c6bb0f0e093c53a825314e6093e12786ba8cf30d641b885d30d9904c61af8131073d093e3c382530cf22a041278a6d087a17f424485e50596237a536ca4d08862a042b285fd14d929362fe83411029093e2fe85630886021c045824e826304c4193436f816e0dba46fc5ed0bd2293449087510eaa1d3c3a983dd11bd2a062fe860d06820cfc2218a6d810e093e38a86db049e1794519c5ed0e8d19e621e8253150219e43048a6d0ee229ac5188a330522290448883a306b6110c06d81fb009a1a0435081dd0b322952536c7150886021c536878d09ce068418f467985be19e43b84a8184a617f430683370ee129fe15c810094fb0a341b4839c94f7010c0974a7985e20b44167832294ef29cc53ac9bd0e5d29ce19e872e94e30cdc19e872c94df192c3c5468b86e2188a151c04d0d160a8a127c24f025d127624e877094db072418f449d8bfa0cdc518860f0912110c3c587910c7e1e542f38361073e035c22b849c94d70a6c0b583a2849f0104183898b049d29a614385c094cf008c1f2424f85e2093c1d94a658c1210f2531c5e70bc929362f689a312421d3c526874894c3157c271443f8c1210fa51cc53f09e519e619b829d0bfa23b451c83a302d628c430685630886036c0fe86690cf2))) (q (ReplayFast.packedGroup 6 0x2ffc43e8c1b137a1eac60b81a71181306e19885ed0a66305c046893b0ea230661698766982f1d2c5fac2d30ec121f6301816d10fa2f8c4de87af0c7224ac5fa4c158f4e1ebc1ea8ad290fb0d0c2708629178914ce37c887d0a66304e3bd8c11834e303e29884e68a6721f42998be7170b17b458e485d8a86217243ec5330f1621f43b84b69878614fc23683d507f60fd45c28b6890fb05b443e85ed181a1e8c57a8bd4981b14ec5334bd58e921b74542c2d505ae00141e78a84963b0d1c1988b8f129f0b4c3b6487d8bd617a443e8bd10f7121f6270853f115621f441083a3053a0a445e3487d868e2f443de48218bc614fc40d88aa8a6714cc37c467386621bd2299c87d17fe20844a787c10ef21e6c0d38c0b0a6619cc3e2494f97fe21f44108771181605b416f89df129e2c745ea87cd1376139a5eac29d14ea0b841d1494f93be25ac3ce48218bda20843bc879b0e9e008c16a82d7000a0f3c4a78a850dc520862f68bd50e8a0b4c16a82d70eb600141e78821150a1b625eacbd5181718e430c4bd58bda2e545ea87a10eaa2c7416a82d71813021c602ca6d00092f560b6829d07460d0c5e1c61b144e15744b88716972b14ec29b87a0956718e4528487d972a1bdc38085eb10fa05b437f846d08ca02d45594b9585be2f0c23685e9180a2f445ca8bd4980b2f0c236886b016a2f446048c05180e1f02604c77b180f069c5ea4c0582da2ace55980dc978717a42f587b90eee1ed40b68bc30f6e300e0d38531129613925e1c4e10a7e22ac5e18c01868624aa1dfc3bf080d2ffe2f3879490df260c3198631096621ba5fdcbfb0f452ff62f188ec918b231442f4bfb962a1f3a5fcc8510e2d2fa60d08be883db065c0f64bf78b4614225fac7b11093212438c4bf386b2228a5f8c987134e1bba5f7c493152d2fb65f58b630f0d2fae4de87b097d315742794be785c62f960d3878c97c70a741d14be18aee22aa591c5e316452e3e5c78756979f1bcc3a88bcf0e952f7e444878106a21c4a5eecb0d0dd60d1c36c48f790a623da588c54116212f6e223801708910e9e42a83a7019a0c1246ec447089221d446e4b1190a623ac5884bd980e201dc10b4bd79296138a441c07f11052f56224808705cd2f4e19e88ec97a311b43f24bcf834e02341734a538ac2294a4a7c163129d2f361e38004979711245e4c01711412f1e51b87250aee1f625e2c719144e1eaa5e1c7b70b021c6a589c36116252f0614b8333177f0d6c1ce4bbd82da24ba5ddc08f12912ee61a187de976f05bc5dac29f07452ece1a782e497630ac40804baf808604b2139c34d04e52b9e18781810765047657381dc8233046408e4bad81420bc25d5c1c310f52ea62468ba786aa25a25d2c16f0cad1a860de86a097470d4c5854ba1837625425cfc46f08c12b762a581c315b92e7624486129737277c3834a078e7214c437847058e161c14503870697331eac04686c4972f02741784b958f96069c39d406f8abe14b4271403780de00da5c9c52909cd2e461a385ed03e9136e26d878a971f0d1c3a24b8d868e22ea4ddc70713761cf25c5ca350fb12e2639e829d0de12dfe1548b7e8a671c0414e87c48a5716e4299852b0e052e1e10e861a8a731cf4473873a8a6714cc29685390f3914ce3e685330f4113ae2af84ea970b0f14054844a87cf178c306402180420f9a293c52703ae17e42814b83825204b4033804a927f0dc449f481d940a207430d437d86fa0cba183c2f1059e0c1a5c0c5df081617625bfc69504b52df6085812a96f715a430e46a18086097a026c04d0d412de62b384f296ef0b6c0024b75844609525b9c185007e04ba5b8c3670e8d19d63e883670ea105c633a8170936314cc4d84b2d819e11224c2c5f3130928660e88a188d2b15f434a4ad7845615ac2ce855a8b1f042c2434589863200c407842c98b12100c2c742c7858e014416445f18be2263a4e4c30d13912aae29e8ad6920f000c55548eb91d6241a571c47511852abe1a0895493bb0cfc557490f8afa243a4b1c56f13b90ace15989628a331464271402f8a9a00ba56fc6411659291e2a18ade947b15cc5714687947a1a1a51bca37148d2dbe323885093bb06dc4ee4b6d825e04a4021810700090d761ce83a306ba05bc334419d833a07ba5b5c51909cd2da6038803696cf0f0c225451f8832147c1ef4b6588320f7a5b1c34713792d860f48b56963f0af458f4963837a258a5afc55d09c52d760f4884f8a8e213a475c54d11d52d6e2a3850896b3025c0024a85815211324e4c9c9150a262a5abc5410a192d562b6861696a70d644fe4b518ac61f3a180c30108d12c46588803904292c9e2b08b26939327241da4a9f8a3e2a7a5a7c01709ed2d360f185088837106c0b784c8969714642814b49877a0ed41c48800968f15840d48b26968b0b5c0684b43807e049a5a0c165091a132259fc2110016085a59ec1bd04312cee2b188ba805f00bc59cc1c504312cde2fd88e6966b16442e14b33869621a2598c77d052e1c82597c37113f5026604c8448965b0e24595c5a70c612ca62af8b278a2a1392592c5ef15412c8e2af860a964300d410c4b1f8066086258ec16d122d2c6e2518632951f2a3c002400981ea002407c4b19891e110258bc2d500092c56299896a96270cc41cf4b11842201bc10a4b0f811e022435f4b0d86a6) (q (ReplayFast.packedGroup 6 0xdc06a85e30bd6268c0f48387061a0b4c182876305ae1b8c3cf80d10f6e054c319863d17a61ef2346c7710bd21e3c2f6874717fe1a342d180370a8a282a346c5ed0e8e00dc3e4868d068e178c41087c511da1b8c3e04821806e2d741a385e702da24e451183a3073e29ac3c8479990420f5c5ab468d8ee217a45ff80370d1a1e6442f87d50c72294430b87cb0af62014390485f806e2ffc3cc85ed10be1d3c3ab886d06b21fda42fc03710be2ffa505c1e90a1126365c084068f3317b42f4834506860cc43cc869712fe217e0f487c38a8a2fda3ccc5eb10be268a346c5e90bce1e643468a0b0faa1f0c3e9816d156226341d18b1b16612ac62368ac0941717b401b8a0b0e9e1f1c3e281e9109e1e6c29a86e317ae1f02505c5ed0bce03540b68a0b0eae1d5455887490a6a0e8c497870f1637289c535839e956311b41ea8b2c941705b449c8a0b07460e7c3c98a230bce29ac5eb87cc94d7099c0b685eb053e29ac09f866b0d32127a535ca97098e1e742df84e2944729ac3e6852f0f41282e5ae8036927300dc371c54111c22282346c7990bda17a45ff834506860cc434b897f0d1a0b4c3b2468d97fe1e6449c85ed068a0d0c19886970bd610ec01b85e714161a341708a8514d6139c60c46978eae1d0c36a870f0c3616142b886e3080d1a360b68a8505a61d7c4918a971446127c34b84918d1a1242542c2d30ed529ae29a85290f39282e198854111c222844428742927305b401b846d14160f542a3893908c21a7404384ad077e113a505c3310bda17a43a9897f85a61da249cc46d141621aa3ccc5eb0bd200dc4d187b90f7a1eec0f4885f12720f5c3cc8b570a6a2f5c3db49398bd60b9404389390f6e24ee2948bd692730f0c226485f8662274a3ffc8e309ed1b8e256858e806f00dc37c464991da1eba01bc0370dc62ffc321864910be0e1c1c485ed1346129c3ff84d908d62f3a42fc0370dc62ffc32188a30f9317ac3c44649806e1b8c3e4864901aa217c21d893907020e243ff80949273192401b86e30f92217c04689c70bd6190c45186330dc212ac0c482e506a20ee4499871a90bf17b442f8387134624ec3a5485f8bd6190c451885f0f4e0f2449c8087089924e64d185eb1272274a49dc46b0c86228c1c487ff13a91f2637186490bce24843e487b3011a0b9419e884985a61dba3e4c5e70bd61efc3e489208c9300dc37188490c9122a619d86ea90fb190c30c485f8c8617ac2f489a30f720e1c42f8b1b12fd212632185ed0bd622543ab8a5d0f7919262f387dd0c9218623e4c46b1796111a371c6290dc51df629d85310f391b9e19e82e28dc72ffc01b86e30f521b9c36f8af501121ec449d82e50c7a1eac1a788488dcf00dc2f487ad0bda1d2c58e87af0a6e1b9c3d581a71562139445487b08dcf00dc2f487ad0bda1d2c58e87af0bd61e9c06a86e713da1e5a373c8ff03d6200416980948dc717a443e86e30efa2bd437346e38dc621f45ff85ed0bd200dc3be87530f960e1c2988b010e422ac43e9864115be200433c477d97fe17b43be8747006e2c743c8479f8bd6268c58e87ba8efb21f4371853715621e32371c87d17fe17b401b877d0f3e1d3c371808905a61f243b2479f8bda17a457a86e70daa2c7416986e9136a20845b1477d8bda1df4542874e8efb2ffc2f685eb0bd200dc535877d0ea61ee43e983870c82217c319859f095a2f443cf8b69010e238c2264b6985ce245c0d181590cf21c823bec5ed006e1df4542875494d717ac2f48a6b0f7227b45e8879e94d721f408a80d514d62d8e2f689ed17a929ae2f58b691042268c19e89d385a61d8a43ecbff10fa274c5354b1d8c82168c42f4a6b98221f3a454c55d115121f65ff85ed006e21f44e987570dd6022416987c90ed9274e4148036933715fc30b487d8bda20a45428756905318f430c477d95be19042d1853d0a12217c41445338792160c27d4037806e1bdc3be86fd16c600dc3be86fd011a14cc5ff85eb0dfe17b437986f70e1218ec451838d17091df601b853317fe17ac37f846b0dee22543848347158100de2998bff006e1df431487748efb17ac3bb84a70bd21df4235846107aa30343b940378c5200da1faca270e1d00de2998bff01aa0fd443e8347006e274c4cd83470bd21b343d685a315a1266e2f585e914d6266a4e9c5eb0f761ebc366c46b158100de1a385eb0bd21b3431f842b006e129c4e940378bd217ac366863f006e266e3fc87b68d9b1eec3d786cd0fa521f61fa85ed0bd617a42998bff01aa21f44cd86190f621ef43e7846b180d1b3623b86cc933721f44cd8a6b094e18643d887570faa1f64235853d0b46118c31a83030a1129ae1eb87b915a61eea4cdc87d006e266c60a87ac933711c43f240378f4e1eec23b803690fb18ec31f87d887eb17b42f4829d0a6e0fd41a38b0907460b94535813501b604760fd826d02390fd62998bff112a17b42f587b10f7a11ac58e8ac0806f0f0c215854907fe0fd401b8bd107b500de472899b001600da299c53310fa1ea43bc808d182e1f1c60dc34705c9305e3d4808d0e02305c49d87c0982f26f45f6c343144e1c7243ec53310fa1dd437b808d17da24f43c04bed811a2fb449d877a97db023417381a3144e1c4a43ec5ed0a6621f437e86f3011a0b4c5c2c9490de921f643e8533170a2fb243ec5ed0a66) (ReplayFast.packedGroup 6 0x1a5e19885ed001a1ad40a5c2d30d6d01de2f6885b00ee1d1c5ff87c9094e032c231411d91c6101c2c184f8819b15bc27c83cf114101de03b8c130bda1a5c4dd80cd0e9e2e3c4ab40cd93761a5c066807710b607cc46e814b019617b42f4811d10ba1f4c5fd49bb819a01dc42d85ed1376300c3a849bb94ba2f9a42ec1f317fe0b7c1ea82e310ba26ea52ec33115c630640d389f305a61d7a34bc0770bda1a5c5f38a3b91ba2e3a34bc0770d2e28ea0a5c14b12d61f0251dc2e5010e0b8c22481a70f551a5e30180cd17fe17b41a2834306621a5c42d8a71113a1f12066c0770bd630443db40778bc601dc3e480cd0ef2297451d8a810f0128ee3e480cd0ef2216c2f6874515c628ec3b94a5d90b617b43a28ae30ee6237451dc5e7147628be5178618947714ec20c861b0aba160451d85c6819b01dc2f680cd0e9e0fd446189578fa61d5a461c1f30bda0b8c5138b0487eb0d0c1fa8b8e819b01dc3e4885b019a1e2c46189018fa61e4a461c78b0c06032c27085ed0bd20474171880703421ea65e38925144e1c8a3cccb950c721e6208ec29d0a6e2f8c172815902c205bc04380f3003a047458340cd90b61f2446e8343068e13845f688c3019a2f1c30d40cd86860a7429b8bc280ef216c2f680770e8a2ab43ba407789c2216c5ff85ed14ba2a2c3a587a912ae01dc3d885ed0e96032c57187971202033429e87ae80ef032c3d48ae30f2e240403b87ae92030a7417283a3010e0564079801d1201255e1a18bc512ad2a2e42d8bff0bda2a2c5604ab18eaa01de2d186390ae601da556c8cd11412a2e1a3834506860cc434b889d14e30b4c4244a5d8bd61e9c2f58ac1068e0d0c3de8a270e35216e00686ba83d70c3c40581eb10b5295e2df88a094170c440f48304919b0f3c46649c983d22bf24b9c4b300a9248616185e0922b07a457e821691ff12b431b48eb879e072c27c488b8a8a2b1a43ac4ad0c5d01de29e8a3d133a175c2ec887500ee10d243fc09b14ad21f60df887e90df150423a83d5006a23fc43583fb03c603145e6484f88de22723f7c0f501f603244b947eb86c60a3c1ce47d582fe01523e9c5e315011f2e46787ea8f5b07a402a85af117d1e662d1853d0ae621bc2eb875980ee17622e1c09b00090cae19585c28ea70a7454546cd8eb217bc2f987528d0f0d1449345bf80560c440f4830510be2ab4287c07301e10e9e2a088ea81b700ac00480f700e60054107403791161ae2006c00d01b617a42f683a70c8600dc0a98a5d0ea500de06d800d074e190c2f6803701aa1a1c253850f0f321b342f6803701b60e9c006864301aa1a1c253850f0f3216fc57986d48f33190c253850f10fa1d5c19e835106a61d0c38786d507020ac43f746878c861e644d143a78bce1eb43d9803701b62484169876f001a0e9c3438ad48f5b179c01b80db12420b4c3b7800d074e26f4343c33b13921bb2325c30d03d20b5c5ae8b10874f2484186891503d20b4c3b785eb0f7e0b5c1cc84bd0bc6192c34383a70fb61f7447b833d11da1f423ccc1e9070e0c34287830509562d122dfc46b03122752287c3870c65036e28780db0bd21e6406d800d122a054c253846b08c20f642df863f085613522dfc0db001a24542f488950faa16fc3e5850f17fa1f4a2dfc0db0bd2003448a8153094e143c2df8799937a1eb22dfc46b08c22f441ec40db8a1e036c2df85ed0d9b26f43a545bf81b6143c00686cd1345036e2878a0b17fe1e6406d89bd0ee9036e01b81e914e2213c55885a317d61e44568853505ca0f9c1f283df01b616fc1d14ad1937a1e5a558c037001a29c44188ad117d62ac42f182e511da02343d74ab181aa2e641724a718bd62c6a45fc8bf0a211e665ff8a0b0a1e00dc0f48ab10bd6178c3de87990f6e29c41eb8b2d91da1eec2a285a30a1529c62f587990f6e2d6c2d18bfd0f75282e5058a70963726f43d34a718bce143c5388ad58bce17ac3df8ab18d9a0032538c9bd0f65143e2878a710bda2e3a538c50f1242282e44a800c8a1f143c46e497f85be25fc53883470eb525fe505878091bb0b7c46e8a71068e253e169875a91bb253c3c0450f801a179c44a850e90432084424c34506621b5a287c78306622122006c03717fe00342f485ed11ba143c3d68753011a0b9418688c50faa0cf44bf450f8bda1d1c55888dd001a2ffc01b80d503d20c3416b8b1d15aa26f42f585e30f621e9c3d7850f11da2c443d54ad5806e2ffc46e830d118b18f44624ab1801a17b401b8bff0bd623743a381e9070e0c341698305016a231431e8649011a29ac1d38ad5076529ae3de833d0ec519263d8833d0ec1143e47f850f0f56168c32448dd91ba26f4006878694170cc43b6494f8662253a4abc775068e1ec249cc1a109cd23762f6800d11ba18a43a548dd801a18a43e248218eb60cec36c47c58eea0cc45fa400d801a1ee62f4878e8d1b15b427c41538bd217ac3dc400d8bda054c3468bff0f8a00343a340cd8bc60b8c5f4860c801b00dc06a81e9070e2d74186830505ae0b4c05a80cd1622215458e8a2310420b9417180870342083c226800d1141208619e83b30ed61d9c0ac855f12ae03723e2c5ed0d1a2ffc3e2803717fe1a340a985ed10421e4c18681e9070e0c145ae863d0c66117446e485f83d22cfc45048218a82238445087c590521d5a0a9c68d17fe)))) (q (q (ReplayFast.packedGroup 6 0xb4c39540ed80ee03b4287c7950a1e1752310c49503d218842c888be8a1f0c4406582d714160b541ac839f05ca0564043828d95ca03c2076c0770a1e0a343e2847b07ae0b4c2f1861901da194a146c43b08fe00d42a3828d10e206f4450450f862207a406582d714160b4c16a825b000a06f404d802b0a1e083a03bc77100ee1e2a3e4c15b02ce19a23e1c98f0f791ee61a3879280ef01dc3cf87948f5b263c3c4479f88ea17562f88788851b0d0c38a407785e601dc2ea828d0e821cfc36986ed891a0d344b4428d97ba1e7c38587a50dda1f740b48809091a249c1cf813f08360a3455788ee8f3f1b6c5d187928e370abc37545d580ee1cbc38d878708de0f5c30c861b0ca615742ea85c90af615cc28581d10f3e2fc438186fb0a5e13923cfc7150efa269c14881f88f331e6430c471b92361b6a03bc0770f3e0b4c2f1871b0f921d0238dc7950f0e11bc38d89690eba0d8458984c112c91c6e3de89f50ed91b1636287c30e151b16362878708de1eb438d89f50e211e7e3dc87410e160b4c3b789090f3d1ee603b82d30f721f26395873308de27d439a47b985a601dc3dc87c38dfa1bd423789f50dfd1ee6169879f0f5b24243ae479f8c32186c329855d0b7215ec2b98a370efa293a3ccc61b0af6194a362c72712121dba361c2b30de2291439542b385661d7203bc0770f290ace2ff836116260acc31243f586621d7203bc9e300ee0fd234ec8890e7e0d2c38643cd8de20d1c384407785aa0b5c03b42b3898210f212dc8930e560ccc386407785a60f3437c800500ee1cac0a58361148222cc1ce870d04360a1c021857b04b501de21d8be705c6068403b82b3029519ce203864b808a04ba1fac2d307ea178e4d4897f0e7d0fd61578792879b0e541e6873106621d7a1e6c43b02962b8415983cd06621cba1e6c72b162a1d9a1cac6730de10ace51e857307a20064492414b8ca61862076c1e90a8a143200dc3cd003501de02283cd003603b4097400d801a1ee201bc0f701462282006ca33001a2ffc3e484a710b6032c2398462801b17b43a3807705662ffc00685e310ba07a401b8387061a0c14065864b0d961b1458e814b11da1b2201bc85d00ee0acc5ff803701960c4450582d7072a0b541d388a311861de43c080050ef61dd40158b230f961dfa01bc85d03d20acc5ff800d0bc61b2c01b83f50d8a23b43e186c887eb0acc00686cb0d861e643e986be823b196c012c3e500ba009203bc2b300ee2ffc2f5800d0bc61b043de86ff062204741698a6b074e1e7c47687b6823b17ac03b86ff03d20acc3de800d0d822ffc2f18777068e04741c6876307ea0f5c5ab8b2d0f6d047600685eb0d8201dc37f831117fe047450587bb018e1eb401887ca856717b41598bff1346003435a80770de61a743a2863d15d60c6440587c1071621541de47c191e225cc319469d856617b45ff89a300ee1bcc43a8755001a1ad434e87490e9e1f0443783590fc21d4243ac5a30a8a18e456788cf170221d453b85d890df14bc5b247e18a8221f43878bb915611f062f68bff1346003435a80770de61a743a4886d0f821d543f08b648d3b11d41ea80350a8e216434e83fd0812101c25684608f8321b43aa886f0f521d22159cbff10b61a5c42d8bff0f921f041ca885d062207a416b82d515c60e9c46e88c3000a1dec01589830f960acc3bf87131203158427148c383d20c445ff8393071a0e541ac88c3000a00ac3e5879091bb144c5fb8a2291872ee4461833111820e740d08287000a00ac10748c38e22015415980049147032c2378a8e874f07a41d388a090bb01dc37c47c190b61f24065807714161c0403b8bff10da032c505870715c61bec3d4c53516c90fd601a854710e20684460411d8bd601dc37f81e906222ffc50582d50186031c00287ad074e0acc3db871b019b14a42b08afe80ef047403b8bff019a17b400689a30d6a11cc0c789d4823b01dc5ff8387001a17ac0668643023a0c3c0c783b6823b190c1c388a30d81033651987a900ee2ffc1c3830f0f820334065830503d6074458e8ae3172a0b9404380f1003a07ec14383b2819b17ac1fa87bd0f6a1f042f180cd15021e9a066c5eb07ea1ef42f187c100ee2ffc3cf88ed0f6e1ed41c387a905ca021c24e871b05c6183c0d0848d019a1b8408e818115ce04a408289328f831ea42f5807707ea2ffc1c3830f10ba032c57182d303d6231432483b3050e0c140e88b1d172a230c0fc81a705c21f0449e87ce918b032c2378902918701dc5ff8b1d0f5217ac1fa8387061e21740658ae3172a07ac1d98287060a074416988c30c9207e41708442918711bc556485d85a629aa3d4c00d17fe01dc2f686b507ea1b2c0a586c30bc62c7436488ed0d8a1e6454086be8f3300342f686b505ae0b5460482e482970cf40a54697861e23121facbff105201de00680770f920fd423986ba87eb1dc43c5807707ea1a5c42d87c908de24043c346978d2e0fd45f3469787ea230c2708bff0c060fd43e480770d2e11d43cc82e3100e06843d4878b0d632d943c2469787ea00344038a270d610fd62f68a3b0f9201dc34b847507ea17b442e8751162a1d2242ec3f5066221740d38c1890bb0fd434b87c900ee11d419882d30ebe27cc3b343f58f9201dc34b8475068617b45ff84e107ea1e645f6885d053a2f0a42eca370c35) (q (ReplayFast.packedGroup 6 0x21fe1a1885b85c606a43c647dd8e521f1e18b81bb0f6b2eb441742a5854a2dd2183cad9060d1e6e0b48349073d0c1e1688306839f1e2c0e787708efb29cc312422184421e4a3bcc407140a1c7a24dc169069a0e7a0fac0190009073e0fa849b039e2a4439747018e4a0cdc38845c38b861b6a24dc07705be126c38086f3079a1c243a7c5fb06ce25a449288e88e031d1c3c9836714ed126e0fa8077039e227424d86f30d9e0d9c2e1449b839e07d403b889d0e8e0d9c3e9849b0b8705a454a449b8f321b420fbc0a1142d07d60fa877082871e042fd860b0aba0abc4dd8bdf02860b642e141f58f0e09ec36d85d50df21e1c0fa829b06ce073c0fb82cd0936124c25fc96705f1126e1b38965134223a20fbc29b14ba07d41b381cf03ee126c166870109261d3c25f84668e9f29743b4896711611c061b388e90bfe0be43a78768897f02d417c449b897e0b343af849b14e622c225fc77d059a12fc24dc8e90bfe1d720fbc07714ba0d9c0fb849b059a1da448887210e0220ba0fbc367144e0b3452f853b06ce0bdc0fb843c83eb07d42ea471d84de0bda0fac71d03ea1bf437888a30e1107d638e829b00ee073c0fa878714ba0d9c0e787790efa1cbc451896b0f9d07d618d836703ea1ccc53b87b083eb1cbc1b388a30fa607d44c2872512fe02d416c82db0fba001407a8043039605640b988dd17151c7638e86f88ef31e3c17c874f816a21aa39bc09b175d1c7614d836715591c06016887e89370f5429f89f914fa216a0e7c78b156e1e2c3b881cf09361b3c13d86fc8a1f05845d2449b839e01dc24d86db0a1e0d9c3ab834d149d143e287834d0f25126e0e7829b06ce1b6c0b483a105222a3a209c43d0f0d0a6e03b8746839f01dc06a811514e211bc563874f0e021de43da8367039e1f1c4b28a7709361cdc1668765066e0db414d41cf958e1de43808a7108f61e6c29d809f022a035420981cf0e6e21bc3cc871c958f29c455bc46f0ba9073e1788875059e113400c8799039d104e04f847b01de186c097887508261134558c01307a529c6538878a94ef0d1c0fa4a7194e21be20a1c2d905b600140e5804304ba097c097812d0446050a538c77114e201dc5b84a7194ee2ac404e82f1059a20bc0e38a710e292ac63b88ab10f0d07de1f283df03ee130c1d04ab1955a230c3974aad8e5e1f4c547c7990e292a2e085812894fb143428381970ba50186030817094ef29dc3b849ef80be27ba53bc6f900ee2dc403b831b059a03bc0758a7114d61c52538c9110eb929ae53d882e94bf1d7c4888716897f10f425f83de94bb14945644a4f8e960abc3ab4a4586ce0d843a14a4196d61f4203bc0770f2921fe1e381cb10fd28f652f80fa90e300ac45048538a82214c4384a3b8f561ce448d86e4946700d41e1854d07f5285645a800493eb06a443049e3931e1eda4abc93701f101de3c580770ee122de09d84548fbb278c15988b70dbd0ace16c894080ef0b2c1698077022a1f843ee40778db61eb403b889d0f0e0b4c03b80cb0566255a4f1c9e30dda1cfa4f1c34513c5222608188888d8b0cd436249f392921d724f7c063098d278e585879293ab1cfc34e82ae93771e044bf82ae92af0b4c231872b0926255a4d4c5170a05269e49586f880ef01dc3ca49838fb61c9e5a387268f3f0cd419886d28d8700ac45a82a5037a0794107407780ee1e2a310c39f073a017c144817081db1fb41784077859601dc0768621092612543bb80cb08ea0f64234462181da188405a80cb08aa1dda310c0ed0e5a1b0c23786210ee91b0e22987768c431b0c18882d50c420d6418281e505ae00143cf88b58056026c4d388b501e1188631086248f3f246c36c40ed8f3e26a4076879f00ee0f642ea84690926260a4d4c47b0f0d269e018817f01e1260e23782d312ae1d8245bc6d311461baa3eac1730fa91e7e3cf88b6911b223418248b794be01dc36188b7087611fc065831105ae0b54169843d09161b4c00286d7109200ac1b08ab7073d22de4f1843b08fe032c1ec88b705ae0b540028311005603c40ac817f02e601540f2830512e70d641cf49578bfe285245bc0cb05ae0b541698469000a096c45b8bae8d870b2c361492589820e7a46ec5770552097a0cec27903391b0e3b886c30f150a6e1ce839f053605c2361c72f0f2a175423787870f2a1b0c461c79311470d1c15746c38d861dc2444c173024d21d630d86190ae6194a361c6c30f1521be1a182910fa6068c4958a7d06d607f442ec05902e11b0e3ca86c30ba9216e2b9854909e51b0e16987990d851f861b0875c8fbb05a4510839f0d8b208439546c388de1b0c36287328fa70d0c148839c8e3712545254077859601da2dfc34d049d143e1cf81690e361b7a13dc48b087903b606585d480ef01dc076872d0f061de413d86d90b7e143a310c5ff129d16fe237891b0ee909ee07687790f0601dc13d850f8eee0b4c3ad85ff0c4109ee18881e9019611d416b8a0b05aa1dcc00283a7013600ac2df877b01e21514039877f041e06840de89ef0e2503b63c5807701da143c3a086d305a61cac2ff83610fa609ec39a47d382d2032c237847505ae0b543998731000a122c2df854512461cf23e5c3350f89143e28782d3104103b603b80ed0e821f2c065847505ae0b5439880050b7e144c2a28b650e791f2e39a89f50f8b) (ReplayFast.packedGroup 6 0x24fa362c14b06d211540ed86d50d6a060c3e58bb90cfa1c3a09bc1db029612f42dc8369003e0a7438881368a6f208436941378d8a0a740ed8455029612f42dc8369003e1d0c29b85ff0c4a0dcc1d0813713ed1b1614e81db029612f42dc8369003e1b14388c53713220e844fb813382660be2362c1db08aa21bc0a541db9126275c0ed867f866a0d2438886c483b7275c3ee889306d20e741cf87eb052e076c388887d0e55076e4eb87dd0f9219fc50981da8e231adc37a87c70e21275e4498369053a0e7419a875c8fbb224c22a83690d6a1d0c19a839d053a0a5c379870f10fa1f724c8c1d305ed04e609c82f89127148443ec34512f11f2e166872888ab0b4c51c83f508a914e62a0887c88ab0da40a584bd0a720b4c51c839d053e0a3c1cf81590d76224c18887cb08aa17fc4eb894888ab052c25e839f02b217dc0b8813308aa0b943b1808708e626423e5c7cb0dad25760438a8a91270b4c29c814b097a16e41b4801f14720b7c4ae889306620e5429b896b144e1d9a4aec39d160e0a3c37a87cb8bee17fc31245398d762a1c2dc801f0f962a7c1b48399073a0a1c14b85390a26147429a895c8a7314e404789f28a7316e4165872b0bfe188c29c85910b7a07a441884e30e712a1e3e58a9f06d22a1c1ce4a9f85961b12543c5b9053a1bd41658bbb171117de1cf839d00be2a1a20fc34b083d14062fb850090b3151c42c46c587321b1248ac30d1229107e1a6841e952b19145fc4a8f8c8a186252bc54114ad146e0e28b4e812b07cc04a45018a36140242cc47510b12a362fa8452950311ec5464a7b8bea2d2a362c1150d8929e629e8be08b13062c2c44a73801a0be2532c00d05ed178e1cc85e28a570f742954a4f88222ac2522c2cd0de125765228a270622144c3f1895d1445291614383111662257438b47cb948a0d1416687ca948b25e42904a3985961cba08cc119074121be36a82db0d6a060c25e8537059a0b64394800510de026c53d870e8ef31de43da871e93ef01844a585c6927f01842e347698a6e07ea327c715144e1e321b5c1631529007e00f879283b7076c49f401f8f22193c1a3836b0c9e10ec00f80d50b85007e1b3864f003e1d1c1b08b8d0abe205416986b70ed21d9c18883a6902b164c33ac51d09fd193e397864f06d60cdc46141bb83761c52327c01f06c216fc5398521148a1cac36b8711061206ec53c4521859a1cba1b5c5fb06d6188a20fc399066e178c3808a4f0dad0dae540860c803f1e4c00f879106d22c2437c436986ce0d840eec747035b0b4c3ae401f8f261e4437c81dd0bf6148430f83990c9e052c25e829d0cea14dc00f8a350c4a0e740ac849314ca27da00fca730a6e138414e836706d20dac20f81ad053a007c53285c6883f29cc13980d508762f8c0ac8443012a1b6c38a8087083d07762fd81dd0de22b1c31182cd05961bd43798337177e16f445d41dd8bf6148430f83990c9e052c25e829d0cea14dc40a8a7303ba188c312839d0742165c249833702b2287442e89f703fa16ec0d08a390d661cac38686d30cfb0b6433e4a398aba0cdc5478a39059a0f7c3af4a8f859a1da20eeca730bf620541b0836703ba1acc395870d0da6277e16c81830cfb250420f41dd85962a7a0d6c1fb03fa077433e8677035919d614e89df15a219d453087388ceb0cdc2fd829d13be187c1cc864f029619d431283a1092605644fb855f151d27de4fb85c68ceb187c53082cb0ce92b462fd860d11a60e742af875106c23062290c7930f2217ec29086f111ce2b1e1b08ab7859a1bd2290c5930a4213fa556c36711cd2a7e1668742951f0b343b34a87826e05c2540c5bd0739107e16c8b6c803f007c011841e94fb00c407d4a77852e2a1a539c34b167520561a6881494e300540024a19834a2c9a0dac7ed036a1bba43ac93f1432188a36cc1b909e5052e3c5861f073210ec36c872f0c3e0e640a589db137621d43c98a8f02da1fdc11d83a086470b4417882cf06461baa52fc01307a121d630f839910e9052e30f83990876052a50bc1cb11b922f62bb85e08297052c45e49d5804614ec0fe48bd93b61e4a0a5c14b0f15228e45e86da8297052c45189bb86c2230e166875c8297052c43a816d07420e7c547823f0ae613a6274878c91471b6439745738ae6186a43ac0770d7521162c885da8f6b15fc30d474f803a084a376c5850c351b6603b85c38f0e18a435d41cf800a02840e682f080ef1e5403b878a8287150427b40778ee201dc0e78143088b0c5c05288a28287050c397429b8eaa1d3454f87488287050c14d8077113a0d9c2e14143956e01de0e7807710ea050c3a587750f621bb436f874f068e0d2c3998a4f0e31050e43a81cf0db21e0422281428db309ec36c88c30e5e0c5c50b46d991862752222c9ad0e5a21145d4871303760bc4043844482871ed43c085fb0db226ec157860b17be0d442ae82d905b600140a18043037a1dec12f855f1095293e18b81bb172d285e39781bb05e2021c04e893d0dd527564ea86eb0da217ec1a58a8093ab275450b809d05e227540e081b10f260abc1a58b770e01285e18b89d493f3159430549a1883227a24c2c10b0e6d21d63b88875124a073a43ac72f0f331e6443a496780c6132243ac87510fe1c523dac8450f6a1cb2492c3170f6b2b643da48e9813a0c5c451cad905e1))) (q (q (ReplayFast.packedGroup 6 0x159434442398a5213aa098c5fd064a04c41ce860d04c608e415044d78386152c10c44218bd6148c281432b872218da0a2c747036a051420f82cd0d39051638a8897028a0e641958655084221dc1ad875d0e5e20143c6854b11c22212210c32b0ec90e6e0268598865718fc23584a7114a05643c8856309ae105c3ef835907360caa0a2c793028a1d1a0dac7e90f1105160a287fd0d3a108438a81b50f15108638a88770b720d6431886330b22168c24986d506ca17b42fb83a30f1e0a543c584c70cca13fc34985230841229649787908ffb051438a834b0ecb22940b687fd059a1d92452c34b073e0d6c4614145912e05140c9c1930e8d1ff62fe835b0ff917de1b182891531064e4d187e70f1105161cc80d5028a1a740c981590bed064e5f9839e828b11ac55e846b094e118c2fb84d5028a064a44bc01f0f0d22562ba85e08ef315bc279470f91c20012367c35b073d17de23589c08b7f153c0df83c3137111662498458872b238c3bc419380ea064a176c1b3042109a63c2851f0f1d06d65de8790832b0a5c53b8b510b81007e00f87950bee065407f870f072a1b5a0cac5bf0d9e225436a826901fe17dc1768897146a1b3c44a82d1036a22941d0828707320354221808705e2065418f46a18d420012452c0ff0e2a225e199875c85db0bb4367444181161102367c8970f261b3c07f4899939a13e244bc0ff0f72148211fc23b047e139207fc01f01fe1e52436c86d0f1d224e02a83911655204e530879081ff204c07f487981761e22409c16304d20e7a07fc0ff102521de3fb878a907320e446385690f9903fe44a80fe90df00cc1fc40ff81fe16fa193c5750a92175a07fc2cb0f26230c3a385fd04d217b41b782f7064e0c941ce860d04ca08e407f48138f1609a43fb47dd852e1e423e5c63910a11f1e2e284c70b222762387c3350db51c0616587468ddf0d6c3ab42ed98161e420cac82f05da06520b5c16b17691b560b6878a8c5314b40d281f8832b241c021805100a6065409742698c5209a233ec135145509a6134872e85530aa42ee4269859609a2310c5fd0bc909a6461835b0e8d0576247843c8297157c02fc52909c5007e31085bf0296179c36a839f02ba05641ce805f0bee19f400f8137087603542fd88bb0c461574134809505422ccc3c686f90a96070c27946d58bee1f82368c2cb0ead188633e87928297179c0a581370c421e4c2fb86cf866e1d7233ec5e7029604dc310c6190c8a1e422fbc2cd0b7f10ec06a85798b861cba20fc70106d30d2c4524323859a0c8c38483370de90c8e0e18317083e0c8a0e9c41114bd04ce09b879102662a3c3e5417185a61bd20adc5fb14c504ce3c983690f9612f42df85f682330c5c2a787c6811f1e1c3c6808f026e0da43e586bb03a61a0c08c8133151e056c0b886e90e46060c36a873d066219f43b541718c421c1a0adc34306662a3c0ad40ed862e0b440b8809d01d905c616686d682b71cf4166876a826704642bc83690f9612f42f3839d073e017c099896102e104663418369011e074c09b87cb02320d141a4867f02b6191416687dc8c4322bc377415b859a1cf208cc57906d2023c0e9813702b6204c3418369011e074c35d87cb023219141cf8159112e1e1208cc11910f20e7a2fbc5fb0bce259431185f70739056e2f3839d073e059c0ad8961054115e6047874683a704dc3e584bd0d0615e431081d30f2222bc38a41d38a62179c0d2829103f20e840fe81d302662172310c137151e1d522bcc7470bce14c408c8a1105ed023e3c686bb0d060da43e588130af23044047862110ee0d0c54a842b10de1b3c38786d090ef201443b8a948c4314bc322885109ce06a438a45798c8a12f444982cb0da6060c428870d0c42096c30e8b7b0af2101c4ae84428c43179c1cf8621143a17fc3e248938596191408d839f06921f7243cc52f051204743e4411b8886046c21e411982320e7243bc645073e056444b48758a9e177a2fbc2690bed21be3228898902704dc3c847dd90a21c32047c08f08851f2e2f3861f073201dc0a586be8f8f00d443b477d852e1c1a211c6650d26108a3bcc57509e11cee2f988748e231c4422447218bfe1df4458471797b60262388cbdb16b11c3e2a788788d8b153443146ad8a46145c3ce46838bce08822cbc6830d4504de09b80d50876170c39785e7059a14de50f875c88ab2e4c3c643958116110a1b9cb4f1025076e2f3801e826f179c2cb813706e61d7209bc14b06d2165c36284bd03b604dc1fa839d073e0a7c0998170826f0da42cb8137029612f422a81db0a6e1ab435d83950e5e1b5604e831705a206d417846c5872a0da40a584bd08aa076c2cb86bb0e8617fc1b986250bee0cc43948317060d0e561b4814b097a11540ed81370b2e14dc35d81830dea17fc35686ef06e618942fb8395013a29aa356c237052e0e74199825b0d6e23a437a453787321ab436a86d70d9e17fc5e086250da20dcc2fb87c70a6d165e35d814b0b72007c1b481370e22060c2cb85130a3a14a429a873b0e1e19f4390871f0e2e1b143bc473b830608dc5dc8a45059a1cec39c8731103a1b163da803515162df44a0809b0366078c02580690425165e2dc801f0e22052c35d86c506d2076c25e859713be1c52387c67d0ddd165e14b83a112961c3c2cb85c08e23076c36d470f8266) (ReplayFast.packedGroup 6 0x22ae29f88aa95cb0f545724b3b89b201d426a49ff885617821fdc3fd13fe0fea58ec4d509be05240c88055119616942ef4b1588fa063c26f47218be61c8256fc5ef08a529fe1cc8a7e952b0e645d84a8788022a1a1cac401072904e62f9813881c70c6407144fd863213f2433c47b10cd198e1878662938306044e0495b8a9e256a53ec31914f9276623a8b1c8317062c58a49af861e2a52212c30d13b10c9e212832691530d0c4024799864222a23c5c54b135d19363238798897b12f43264651897a194223fc4bd08fd120e25e84828ca712f43294655897a195221ac4bd086910e625e8438886712f421944b7897a12da25ac4bd096912e625e84b889bb13743c544d989b21e2a26ac4d50f15137e26f878a831b06343c5419183221e2a0bbc1770f1505ee0bd878a82fb05f43c544a189421e2a0c7c18f0f15132e265878a88d711ac3c544d389a61e2a239c4730f1511c6238878a88fb11f43c544d189a21e2a218c4310f151336266878a899f133c3c5442d885a1e2a215c42b0f1512a6254878a895712ac3c544a5894a1e2a251c4a30f15129e253878a884f109c3c5463f8c7e1e2a0c1c1830f15061e0c3878a88f311e43c546458c8a1e2a31dc63b0f15190e321878a831306243c5447788ee1e2a125c24b15be20023ccc6390c8a1e6259cc3d50a19256e15f895a8d431b6c38a82d905b615ac35049e185b21c4239dc3710e751e663b889e10f321e4a4f0c00d13c1266611087948a5b157c296899896630c540fb4b2d8926055a071c80b03ca038c3eb47f385621fca067c3d5019d2c862a78b208c23159419f85fd091e184246cc1e311b12b3e2a6890a94fb062c53e48c995be2b3c46588c896570d4443449158a8e00d448a4b278aca2c42138c2710b31219e1e186c503660714433495b8632256a352c5a30c6104ce35289330492040c09946638cc62c8e0bc88ca963b0f542324af18b4618ba507c80b01f100de01b83d915ed0cee19d82e28cc7196457883b48cb30c3c507403d804e00f43318658912f0a4c44b4241848208ec2e0468b8b260034345485d86860e8c0d1885c96370cec17448b1817622c24c8ca5f132205e44994b15857a25ea164c23705912c460d489e696172bd43644b09891a184a575c8a101960c3c004441587961052573c2d90e852b96236846090df153c217886e9227148c551478f92261e3a4d2cb5b0f1d236646c878e89fb26943c74325864a1e3a134c4fd04d11cee39d878e91b7236c3c74ae3969a1e3a56bcb610f1d14e629c878e8287050c3c7485390a61e3a4e4c9c90f1d054e27e8152906320c43c743a7874e1e3a42fc85f0f1d222e445878e8d9b13f43664a0b94161e3a0f5c1eb0f1d1b8e371878e90b321643c74915922a1e3a52bca570f1d22fe45f878e833b13f40ce470589fa1c12233c4670f1d23de47b878e94f329e43c74ad595ae1e3a569cb570f1d1fee3fd878e95572aac3c74abb95761e3a464c8c90f1d26764ce878e948f291c3c74acf959e1e3a568cad30f1d227e44f878e902313f440844f589ea1e3a468c8d10f1d2396472878e90d721ac3c741e783ce1e3a0f1c1e30f1d0f561ea878e8b4b16943c745af8b5e1e3a2d4c5a90f1d16762ce878e8b5716ac3c741e983d21e3a2a2c5450f1d15062a0878e8a8f151c3c7453f8a7e1e3a2a1c5430f1d200e27e880283df13f40f745b389fa16ca0f8c4fd03e11446288878e8a17142c3c745098a121e3a286c50d0f1d141e283878e8b6313f42d847e389fa1f8a2d1c5a30f1d0f6e27e83da8b6f13f42db455189fa15421ecc4fd07b114f629e878e8aa713f42a94ac78ace175a561c2bf0a96178221bc3b9076e0ac418e440d881a10da55ec07d12512ac642e83a2955320640024a118bfa284254fc35116752a5601a80cb12be1f5c4054937861e0ecc1438933018e03c449b8304951f060418c803508ea03ea49ec4890abe24f427282e10c25039640580e50fad28ce23d8a328d0f0a743434a8782162e0a535c035063208624afc47512bd297e1de83b7056e0dfa522c29d158928ae0b68a1f868624ba4f2c30d057e279456f880a943b00ac59c42ed83c20bb2509c46f0891197e32f86a294230cfc24e49f7852607e24f9c48f068225a24efc2cf05a2209c411437386e60bc2411c82305e127661de83b7070a21524ebc7d7101603c2406c56509c50df6499805500822aa4406413386fa04aa07fc0ff0265270604f812e90bb0e740fc81fd026a09b442e48d9806a151c10a4037806a11bc18880cb006d01de006846111b212b403b4929890a24a24d2c54510bd119606284649347123443b4991877a0ed40c5837e92bb062c1de49078216269409648a9920e26d445449078e7e0d0436948e9817629ca463c00d0bd61cd245ec52915fd22be1b887208d1717fc3454897834607e243bc56306aa184a3fec42f0bbd1f7e09a885c8efb17042e3859500c11a661fc84170b891a3e0d4833905c50df6400822306f919ae0b48349074518a620084050b1513161498628893f152c45e437982da131409f866b0d1e1a6424f85eb0efa0cdc1bc477d8cd61a3c30785fd06f31f9c1bc4131852a04c23b2c77b0e26069437b46d586b623f2349c5650a6227aa332c2910ef9107e20f87810e260cfc3ad44eb8c1e184c2fe8ac2864b209c4724263867e)) (q (ReplayFast.packedGroup 6 0xf6c0f0851510aa085c2a883f7082e10e42008403000a06f410287270c7a132424584890dd508161c185b1050a0b4c1194203816606cc01482e9016a0784188851510aa085c28981e9036317a40d0845709ce1eda0d7c1af092a29020d7c71b0f49039601481970622063c51e402981ca0b5c01440e583c2065c21d80e512b611fc34440e5816606c40d981af01ca0784188851510aa085c0f4855108fa0ecc1ac838706f610a4102820313fa189c3b5420393061d02014c0e503c20c4428a8855042e065c21d81e9016600144c981c500520fcc23f84310aa1078618880b303fe078418181e510160eca014c011005107860f2880b03c2065c282808704061094155894106f60d640e881e9099e13ac323820889d707a40e8835906f6133c27584fd0c221f62275c5e909d518464da85fb12d2239c5c644fd86f6133c34484fd136a0aba27ec0b303421bac58d876c899f0e1c3ca42ab83c22504165837b070e0d640f487410e5617fc473873d0d12191c3cc8a830e7d08262f4820909d61daa104c5ff11ce1e42101c0b303ca202c26741978622080c42b880b032e082415580050596030c3998505010e024436f861109fa0c12308c0b303420dec58d876089fb02cc267c1ff09f90aae101820910ae202c05981e90622071400c80150022141410580c70196215402a83db042e00a418188f1099e11fc43786988413065c42b880b01660c4410480150a0a031c42a82ab042d065e0598311032e2bec4474515870a2be2104c6110009080e0f480b3062208242a7854d0d32080c4238b1688531f443e689fb0ecd0ba61888514840707a40598209135e153c2a6869904061e9c3d787ab05d202cc0d081e90622279c59485610f621c6416981af0ec2001434b80c30f662d4c18242e9862207a405982090a9e153434c818f05d2030c3f68005035e10a234cc1c1037a2a04214c7af0f561ccc5a38718841302cc10481e906221a6416b86e9038a005400885510a0a279406587b30f4e12540c78b6d01f6262c214897a8dd302cc0cd80048d33184434c86e90e3e0012393c387062218cc1dd84b5031d1c7e0f480b303661c7c2a846e98d3207a41ec8af70f1218443748479000a063c059820903d20c440d9855116da29bc4c587258862137a374c49503d11a660598311002a1a640f480b3038a1544374871f93ca1e52386c26f0b311ba60f480b3038a0f6457b81a1092a21843db4699831e11e407d46118186024c28245158fae283a282c31113ad08060598311040200c44c5830489d7147428242e9806a11f407c42ab86060eca105c80b062229f446b80f4840b1eec3df89fb0ec5038e28e8aa281670c4443880b3041e038c17f83b283d7244c3d140b390e20b5416982d7059607a4188885515fa05e41c280c7040a2ba407881eb179213dc4a08843010e0aac42a82b1057e0a1c059801704161cf439587390e1a1ccc36985150c2218f439f420b8556215415882bf050e0e6410582e90ece1c7c3d583390a2a190c31e84eb0f9d145628e869885d32d1c28a871905d21a663e086330c620f6c25585910d3211fa174c6430c7a24f439241eb90aa05e44388311018e03c40438afd040a0ac415f82cb03d2228400b84f705d217bc0f542e98fb61d0439387d083d70b2c57e81d1057e07a40f5873d164a1ce20f5cafd03a20afc169839903d6082e3b5884b0f9a0ce40d482e883d71e3455081e9862207a44e481eb10e2083a0f5c9c9062207ac105885e89fb0c441d941eb8342214c4e484fd122a11543d08b8f03d60f5c56b87cd139207a418882d705aa00140158939041d07ae18880cb05ae231416582d50fae07ac3d7873d000a2bac45a847312361ba2462c0cb03d623125c7c3111446148c1d3417b831a05ec02a4b8d891e1ba251bc01f0876023c07f84e1068628dc30b426584ca0a825c5c1e31671119e59c846703a202d452b4b8588ee10ac26f4b7d8d660cf436549c588f22062391c47d138904ce374872302661daa5bdc319057e0eca5bbc0ad14d92b3e094800f025528ce0e28ace913b1ccc35986f10e6228cc39c481d806a11ec07d4411812600040c0889d13821134094847b0822042440e83d296eb11442f687ac96db29bc0c783ba90a319344284689861a0afc3448a6f07691a26537868896d7109c1e84b698aee222a5b1c35305c5233623788cc94f70b440fb882c94af003417d48238c9a194a214ca6f085116ee2b286128a330b4416787ed10450ab6546845714f613fc28c805d07be04f413785bb073508562a7842b07fd070e0e18317000600ac50e82cb042a0ab40f8485394ae030c4294b618a4613fa0c3c18700a9073e18a82cf05a2073a204c4f10812175a5aec1e300092d6e2518af0892b125456f468993160644212433f867e1a22524c35f1491051e12f825700ce051a2c3c401080a161a073c0e7077925962f38964920b05f40c88054907b070c2a0883d12092d662b289e687fb10ac1fe4b5788621372563c1d70a4a17a428144d183120ee2214c43109a210a24ffc54f13fd297e52f83b503220dfa242c485096d1ffe5bc87fe8b3b167456346a997061aa40964307860e1ca25a8c0ff0f0d07be0cb81ee969f109c26f4b4d83d220c25a5c5350df5198e3af8b650ed519663318658968b007c35d44eb891213aa59fc42709a9) (ReplayFast.packedGroup 6 0x262c1da4577852e24bc5dc815906b2136c31a84171669102629e8575081115462ae857b13d61c5215dc2bb0e2914ae2a1899c8393072438a451f839a14fc4854505944e1c52280c6190ae6194a27ec5770e29120e2158482837f15340df8a6a84db1904464407f80fe0b720fcc42b162906de0db8714807b0d1c55c81a3052213f41488347158a2ae41ce866b04da09ac0d181f90a7600f227ec3470746058433588c1043f199c3428661043d00f601e824289d7003431044dd837e1c52038c5df170210d45ec805100e2126644781f0892f158c2e0448b8a6a25c2242c497116d0bd62f682f50841120e0bd84dc88d30dc4459446193721c5221cca010e2910761c0863085730ae438a4279871e18c42c885010b5d09061208744845f08c411782790a1110462ae861687ff11ac23043b186ce1e521d4c00915ee1bfa183c6b5060e0c5c39443878a5e0e1c2714307860e1bca100c201004a197434043978fc21e521c3c56512961e4a19cc46b115d061e0bb8186855710ac5b542418f062dd43bb41098eb210d2067c04b0f0a18643c38715019e0824322861b0efe0be43bd810903d30b3c0f441098a52157457f872c819f1dc408487870e2a191c06782ab04821e4430d855d128e231c4148339117a278c3e84339918e28b44c7873485570f0c2268241815222843a3423b83661b12067c6470f0e20a40848715019e0f0c226861b0e5e021c2ae82e50f220b9c0d081a30476239428e86c50e09033e17986470f0e042438a82ab019e1cf43e687bb035211b442788610705033e38a8787021220a415580cf0c8e090439780cd0f6d0906179846d128e213c1c180870fc6164c480873905ca090417340cf85e628bc3a087bf0fa22d1c2368947109e033a155c8290e2a2dd43978a2f019a1f420afcb750d8104263c382cf070e0f1441b41058f4e2dd43a5404b80961e1a034c72916ea1cd2032c3e501b2115a025c3f70ee220a40258065109e027c208810500d229b43a08735000a2dd416a8728820b0f7404f89c1149e1132032c77100960fdc032872f00d328143da80ab02bd01960348065020a1cba034cadb0e7a01a4082c2ab070d01a63648b9b14ce1c1a025c77107ee0ffc025861a80cb106420e404b90521a9c1d48a0514da2e0c22688e3150e04240028065109e270402582d50102162403487630ede2dd43a140698e2a0ce438a82e3100e2c1437f8b750e15019630c86a7075229b45c18a05089a238c0848005020a2a1c27784ed0c8e1c541d8812f00960144034806505aa0b7c414839707660c7410981e30a3e1e421d8c3dd0c32113453684ef09da06141d783b100720864214c75d0672108e40386f88753186432386290b1611342aa855707ba18643238829149e0f4c097812d138200040ba880107520ec40a7811305a61e44224882b0832120c23483d9113e107629583de87ff1dc41fb87150c3618642ae86470f2214d420c80870b8e0b9c11d82e487fb17fc39d43f784121dc21c3c0ab08990dde19c82e482bf101c5bb86a9021220b205bc15f06ee02da1c1c0cf089102b61e280ad08950dee235844885f311dc3f2429f86c61c720a0c16106ca0e8209cc057053e05bc20e83910f8d018e1b282f8804f009c3b4405b82d20e841cf805b00c62bb407040b7816e04e424c814086c302942274305803e023a181c06308450ace1598a8a8603075c52b42ff8b5218da174c0f1016a29ca0a7c14f09090aae05582cf12a20b440fa42058bfa206c10242758c76266a137c64d14a1096e2d186368467232c4cf420b94de27fa104ca3f0c31081637381a109f1080e31d8616840313fc281826f03b107a623b8716836310ac26a41af8a8e2e2a0cbc3ff08da0f6a01bc54f006d036e31d861881430ad45904037806a11f41fe400985ae0b540028789019600dc0d78197062200ac00488b5036205640b480f1010e028417286d280131e2401580db08de00240d7831101aa07941c98275041e07140f0c08f0f2906c60d787890362002206dc78901b600240ac81af0363065c4b940db8f12032c1888902806f22843c484730012032c18882ff01b500263c480cb062200dc23988a108c60024254818d111900de3c480cb14160c4418281d1006e17a44d4403783621e240658a0b006e0c4418281e5059600d44af87d5114228cc51d41b1835e1e240658a0b059600dc188830503ca0b4c16b819705aa1e141ec8301092606c40028733116a039436f41b1942a20d436986d7000a1b94541802b038a0b94375808710f603c43c88159152d06be0058770832f24940d7800b0e5a253c0d7831101960b540058321067220840cb8712835f0c4406582d5035e0c84165879f032e096a0d7c2cb0622032c16a82d30e56096c424819785ae1b0c0024117904604dc51b40c39626030c08b894881cb246c3c340c38bfe0d8451240b380562cf2014c64d0c31002e0f480b3005200d400581b30d5a07a40148201016a032c059800b036606c2005c0b300520804061800b000900a6059802901960b5c28282d514e100a6059802905d2030c1018a71040600a417480c3016625bc014831101f60604101819701ca0ba406180b503c207a405981a1040a256c4f28005038206bc39a891b0dc108160148a7d062203ec0c08159041602cc17480c3040607d40cb80e503d2))))) (q (q (q (ReplayFast.packedGroup 6 0x88c0e5870504ba042c2c1840683fb06040c187d503fa056413c41fd859a056411b824103f908de3ea8173041a05641668407008a08dc120c69d134d08de1118236845b08340c18173013603543ca808f089211bc25c858f080e0f2c226420d8faa06040ac82cd0b420904106822d0ece0b1c3b8869d134e1d9a1d8c00d14850b1e0f385450a1108b610682410faa08b42d0855b058e079c41882c9054b010c15242c7859a060410687d5045a16842ad818302b209e42b7877105371a7433283a284f30b4c166829b0caa1dc41638b890e7209e41d142c78ee20b1c22d8279859a1e441e6829d04f20ec41d0445b8ef60d1c3e742c7858e1dec3e68be30e050b1e3fc879102961c2214dc7290eaa1d5c3a8852d0de508363ea822d0b42156c0bf818102b20b342b685710ad20834163829b07220a140e8845b0f22131439c8c010e0513164978343098a1bc222dc77f0ef61bdc38e852913ed0a6e2b481830302194c30c420d8faa08b42d0855b0ada09040bf81810136035401581e7117e1444284884f041a1e540478770841b0e44195889f08b6117c10680f684831f5411685a10ab605fc0c08159059a09043ca83910d8e0a6c31c856d0ae21e4425a860b943e1cba25bc343074512d63968b470ef50a6e3ea822d02fe09043ca83910136060c0b984050b420cac25a8a130d8e156c0c082cd05350a960de82a48537157420286550ad6094c14d869d096e1f3c588873e896f1cbc5938b9d0f550a6e396878115de1dea120c7d5045a16842ad855d080a060c0c082cd01aa090414d860b04a6023c25b460b8536157425b81db0f0d12de3c087750bf6182a14dc56d0ae215a4047877b0e5a2d1c3bf4241880a05cc0c1861f096e1f5411685a10ab6060416682d315020f645cf82410c3215a432942418c3e1574202829b0ad6094c120869d0d9a1ca458887508d9b2dd445d87bc8537187c14d8b750eee1efc55687ba8b431f540c1818105a616842d585ad0d9a1e543298619044120d60d08238815702ac36d413191f60d6c0988bbe90572d6c3ca482996ea1bfa1fdc475006a153c52383d500ee0fea410c5fb13f12006577879282a3060c36d408181020cbc0a888728ff725fc4f08bdc8fe712343f6c44f013f027c36d47e58e221b6a36ec3430db91f861e3885883bf06cc0ef470d8502084a36ec34f019e1b6a14fc5ed053d06260c486da8daf1b2c49a87bc86771d740d3833a8d4b0e6418c883f0de116ee1a088648aef153c3fe437d8b722b44210870d16c10d861e1847b06c10dbe1a585ba837f0ac40df41af835e2764002436d856a27fa151c4a30aed07e653781f884db0d6453483b280af0bcc0f9879501aa190415c8ac70fca015c5a4831d0d4a0e2c4488389074a01041be82ef025d015e13685a30c8210741cc85ed0b72015c448863509262a9436e86d713aa0dbc1b689ef0545015e2f685b900ae1f8436e86d713aa0dbc1b682a28fcb190417980d503421a941c5838906fa1b6c3f0caa509262bc21bec5a30c82107415c81f311f20df4167831c8d4b19043524627836e189a3edc34b12551f462d281e710611f2e21388948f8f232c26844998446095a05ec4fd09e1018e05e806283fb042c16d82d90e0a001201ec03d03f9085e24c82168f7f1ef42fd87be845308a42ad47c18a962de23d9c4f90aba182a3d2c1c9143613e238ac7450e96007c35a41c785a2071c00245b18b621c520dfc1bf0e2908de5bf8714816702cc38a422f846e08ba067c237019d012e11b804a8143028438a479f96d21c52154c2a90e291e6652f87148f1723ac38a478390a21c520a3c1470e291de64c8871483ef07dc38a476f91361c523b4c7f30e2913d627a87148ecf2b5438a476594fe1c523acc7fb0e291d0653c87148e77222c38a4437886e1c5239bc9370e290df61be87148e4f241c38a471f970e1c5224fc49f0e29107e11b841e828b08dc0a2471d846e1d92152c2a50e291c663bc87148e2f1e2c38a47138f961c522dfc5bf0e29046608c87148a7314e438a46ed8dda1c52385c9850e291c1e50b87148d3b08dc34e47058e6e1c52375c8dd0e291ba611b8bde8a6714cc38a46e595561c52370cba10e291a5634a8714843b087438a46df939a1c52369c9630e290b1e11b82c68d87243c38a46798cf21c52360c8810e291aae35587148d5b24cc38a46a996de1c52080c1010e2908c611b82308d33221c38a4697909a1c52020c0410e2908961128714849b093438a425184a21c52124c2490e290a9e1538714845708ac38a422984521c522c6c2370b1915c62b887148adf15bc38a458b846e162a021c0430e29089e113871485630ac438a419983321c5212ec25d0e29096612c8714808f011c38a45838b061c522c2c5850e29095e12b871484bf097c38a456b8ad61c522bec57d0e2906f60de8714838f071c38a41cb83961c5215ac2b50e290ade15b8714853f17fc47e829f06ca0e6a342c47309b116ce14185b28d032a5438a46258632014c0bc87ee895311bc40b422384461c5212ac2550e2908ce5378493095208cc312466194f61c5203dc0f900f603ea314c7150d2a0aa2313c8990e2918463de87a317a21ec22d8c2d1166220b22c0c55d0b0216c42e045ff8a4a17b427f45b185261c521aecbb714920d7414786688b1328642cd8a768af7) (q (ReplayFast.packedGroup 6 0x51600680df0f1a007c3c3860317a21e144cc800d068e05b41d182870fee0d6406f878d0c06076429d85230df21b942d18b4d028907661f283df0046105c37c854b03b223fc12985da83b3164427f85a281bf0d1c0068603003e1e1c0a58791048a1fdc0b683a3050e099c0ec80df0f0a14bc02e84e304421794302837883b30d643c8800d0f121eb422987e90f2a124c12d800d0a2e13fc281896b04e2165c0ec40df801a11b406f851710c213fc28184e312d606842c881d10aba1be42a785db0426105c1f78a9b098d037e236854315ca0f544358493016a131c06f8417132d0916006834702961e44577860318360b8c11085e5011206840d387950bfa1b6c37c875d056a1a8436184070946163a120c4570f1108c6253879480770afc537803a80970224046804b0db507060e08950845b0ac412a41098212175a112c479089104be09786da841b169413f850a825304a436d41fd885e24820cbc19707f107862b7878a838b20e412987d88307137c26d8471030506561a888ba8307124c142414f8d2e0ac4486825482830dc4390413985620eca078c14b0f19033e043837a811f08942ad40818c8a1862022c3050f0d00fe28b85250e0500ee0c7897c80371a945b640118a2e2d7a003c2db05b20014169809b0036050400880070566192c0678407087601140478183048e1e5409c86470a42065418c802b0f2200fc0a783b301e228cc1438855016a0204444821b00761c6c3db81a90489065637c86470f22068c5028454829f026c547803e82731864003408f80221dc2022c01107ee001a01fc31900560ecc07880fb10aa032423f4007800e006c04d803f0b1e19ca01fc09b003605040038011007e1e5416982cd049500fe16c81c50c6e08c42d6877116e61a6a008c2d3059a05040a7872f05b204e410680070036026c06a858f025e01140088013007e101c04784f90ace155419582410f29023e2c7812f008a101c01f808f0f2a071417f832b0b22167c3f181950f21053e16c8139041a006c04d80d50566192c06d8407140a078209cc01b013604e42268013025d04e600d81390566026c325840707320b3406a814f0f2a023c5aa88230e5d053e166801b02720acc04d864b080e001c16981c503fa0bfc31b86390b220ec433a879082730e6400381410036026c166872f0272053c3ca81c50c6618dc32a85cd0b920e64374880505c60684279878c829f0e643748b5082730b4c16683990e5e0034003801b013604e43ca874716ea0d9c3c4846f097d04e62c781c50c6618dc32a85c90ba2167c20380450829001e0a0801b01360b6c16c82cd05a6053c1cc822d0e5e09840e28279041a04e400383990dd2216a003c09b008a0044009800709f219544db858c84f30b340a78399028208b439786e910b6050411682cd029e1cbc13082790f221e1c1cc86e90f26124c2b18b9d094e0a16566878884f30b4c166814f0732006c04d82db025e001e00380110026034c27b854b0635098611682d3029e124c3ca874706ce25943c9424187321ba43c88747052e234a116c09b003604bc04d801b029e0504159864b080e0b3400880130d1a05fe43f872e829f050400d809b05b60b341698771045a053c120818316e604a409781030216011400384bb00aa101c23980f3016a117c130820902fd098653787c682ff1e543c882790bf6158c0bf86f106a218320bfc56302fe25b414987291412098213cc79502fe1d5c39f8709060209862d589cf0a21092e0bf82208307060c1bf4241829e1dc400d809b038a12ac32184d1083a09dc5b98054829f0b4c16d809b00361dc411681410a42090456783290206042c196814f04962dcc0978055008a001c0088013080e034c36385ad075a156c14282c90f22074427b8513112e1be2120c09b00361dc4159864b080e0904123c1c50c7a07f2120c14f159d08de1a88422845b0c6401580d2841b11e438841fd936e185a069c0fb01e2117406941c58722060e1948b4282ff00342f987288283010c09cc09b003604ba03bc76f037a095200dc7d502720a940a0818100361e34166872f0dd2201200dc181059a050439786e902b21dc44528173030605040c0820d02720b34397809b0056071400d840714661ba43ea87d1119e152c1ec8a1d09e62384077855d00ee163c2498787173a2b343de401b808a006a0a0c139041a1f540c1818102b20b3413c86190c3615740a0872d0c9a1dfc329817f0f6a28cc203877317de163a0bfc72d0ef612d40d4891d0b5e079c4d287728283083413c8159059a050457081fc8283083430d855d04f204e40bf81830302026c1668407021604b401d80110026050443d8a3309ee1e442808513052e0e44197821b045a0d0c123422d93421cc20a0c20d0c3609e40bf8173028107f63058790827308340bf8173013607f411b82790272186c53686a7028308b40a0858a827308340fe8279046e180c3ea826102fe060c0b98159022a0354120822d011e050409c8665096d09e638586ed080d04e61668a0702721ce20a0c639112504e616682d30e521bc4190873d17122f8c09c81410cce195c33686a30b120d5a120c23703fa0b340ac85050ae6199425b872e846f06043b841fd83021dc40b982cd03fa08dc12080430e0d090634e84230e5d08de0fe82cd041a1f540ac829b0086) (ReplayFast.packedGroup 6 0xe7404087dc81c3029425686ba815b011405680e106121462070c793015a03840f4804507320bbc28b8519062e1aec5b8823f09710bbe0f480450ea22dd423640e183d2011416580e1088a1aea070cb7102da151c1d082870a3212ec043882505de03840f1874e897720bc1e2844c815b02b40f444b78a521e42056c7930bce263c05643818fee0ccc25c40ad896e01141cc80ad0dfe14c430c861b0aa20e0225cc6190c3628a41c044b7808a12dc236c7b7015b11b4056882e81330b3c04c44b783d22dd41658750896b0e642dc84b3870218620f4c1e9008912c623d8a90895b021c0558163122d12ae527812e894f1e14297878c89472cac3c6449f869a2d42248c23106b90ffe11883fe890717f43ae447f86aa22ea22fc0810f2511761a6861288b71574309428385060dd410b803108a511560c483bc88a70ca4190805488a3153c2158a6f107510be05c842d9056101a20ec4cf06ad0fb6049844c87d70fac1f68446870711b41c14415882e1322206c3b50772202c18e43f9863206041de43f78a861ff211fc16d0fee08fc1d043f580ca1cba1f7c46b0462118a1f2c04102550f8623c83cd813e11221e5c09f14250efe2ae856309ba13ca1d6c09701520012156c2ad068d03ee083800480f300b404d80fa806700cc216804100f10e9e1ae85b306ad0e5e1ea87e70eed0e5604d8393812200120bbc4d9167605dc02a406b80d604ba1c8c59106b90e3e4678874871b15ac154438b85c20d1a1c4c59104fe0b1a08ac42b170a153c26a8149035a233c4a683be815f04540574049822a0122088c1150221043e08a810e824f049c36d412b82561b6a096c12d0db505de0bb86da82e705cc36d417582ea1b6a020c0410db5010e02186da8137026c36d40a981521b6a053c0a70db5048609086da830b061436d418183021b6a048c0910db5025e04b86da813b027436d4047808e1b6a085c10b0db5049609286da8207040c36d412382461b6a083c1070db50e0630f865286fb187c25e43798c3e19421bac61f0b6d0dae30f85b486cf18dc3ca435d8c5e1e521abc6330f290d1e3188794868b18d43ca434389561e5219cc6430f290cc62d48794865b12c43ca432b871e1e52194c38b0f290c861c48794860f0e4c3ca4305895a1e52181c4b30f290bfe2d7879485d70e043ca42e18b4e1e52164c59f0f290b1e2d18794858318b43ca42b38c561e52156c38d0f290a963208794854718e43ca429b8be60ce2147c5f50559035e03280d6850b0dd44b0427f8bea2d82031c5f900c509e623e848284eb0c1c37941c38a96070a099c2b9026509ce2fd862284e30c5c41e426f800e2c1a116c1bb045909ae160857684c30c341d3420b857e082a0a3c53d0b3901ce0398146848f0ad424f41c589c20712122c30f0a2901ae035840c84871e04101c0810f21061e4b8893e82d7002456b845107ad037e0c386da80cb01943c9816b0f2209bc06f416b82d601945dc825a82d7007c06f824702b2058c122824304c20e5c0b580df000e18ec13a820316aa101c2ae82a284c31e1c36d8a050f6a101c54580a91105096e09d8792848f001c49782458276090e032879282d7001c17280070fee2b14147816d148a28ac0b5806501be007c3c380890a0a1c2426e82430d8a1e8c54b813f0922199a121c9230d8a1e8a0d6c4a30f29037e0d6878d019a1e4406f80290f2506b63c6813b0359076600382e4835b037c3c9413b8c36017e51487910aba017c327400786860d1436d87b9000e045c1fa861b043a0b645538726822f2d143c340db81b61e52003c331000e1d7207fc63b0f29001e1a280070db5030653a87a2817f100c1ca403f8f0e0764397800d045603fc30f803f022e02fc1a181a90e8e1e342f28ab30f2224bc3f58bc10a1e180205fc117007e1cbc11580bf0f0e03fc48d86db003e1aec2218747159a0b8452c8713000e1e443ae835d06b619c40608a72822f1e1c397891b0db6007c4608116807f1cbc01f88c1035900fe115872f017e00fc09d850517ca1be209dc787003e1aec5668008807f1e1c00f80ff0d760d0c1218161180224bc1cf879106b204ec559886d14960024381803f130e139a121c343003e03fc35d82f30c3e246c36d8443159a021c00486f90fa63004148890903462ae4477815904d627c4121422b83b21e4a05fc7870e5e076405f891b0db6007c08bc6bb000e1d7207fc399022e1e5205fc787066203fc05f843d0e8e130436740bf801a0cc4524801f05e61aec115800906ba19c405f8456845710f437c84c117c503fe3c3833101fe1e543c8879306621934115880515661e32115ca290c2d07664ed8786828b200c12c40d98d7e2bd439940d78522217201ec1a30079033e115855a817318fc3ca406581be0d1c006801f0f0e1e340a2806505f21e1460d80cf0f12115c05c80d701b20e8c1cf83e104ce0c0a032c0df068e05ac03286db02c60224139836b074624bc175867d04ce06ac33b866680cb007c3c38145001a13ac3ae834713c211dc23587850f1214d403282e4828b007c3c380df0f1a0d1c0b681450f222f8c37c84eb0eba0b640ec82db0e1d07662a682690a81051600683470fee05b41d1826701be1e3400f8787028a1e243d684850fd21d1c0ec83c3040a06b20ecc7950f121e141eb837d15a21a8c291805d0cad))) (q (ReplayFast.packedGroup 6 0x61a029c05308e608c43c6839107f61e4405c81b10f090fee3c683910046014c1fd83170f0a141425543fb8e5e033459383910f220fec3c24505891e21da255c151013a1c8a029c7930f1a008c25587910172014c1c8878487130b1c3c2842b071112ae294880c80a710ac0298037071e0f6c1634491858e15142ef428f851e10f608b8770851f1e340118793051e10f422cc0b906b510f63c3815d046211cc0a884d8831b06345ab428f851e02e43c8814b0f250a3e147879286db157c309428f82961e441478517043a15ac2be842c851f052c3c884e30aba0db410e8789051e1e121f7c1bb062e0da21c8c52f10190e26029838e86f7003449a80bb06b211641a2421d858e1cea011c6f90ee2008c02d86ba823f029411240238f1a1dc4011821d023d0c2e05c808105c20e240bd8b850f450876298829d14a61e4c07f86150aba08742e081ad0721008e01182cb0e8e080e2f682cd023718843ae40238236008c3c6814b0f2202e43c6820308f20cac0bd84aa84070cec397411b8f0e1dc4011830b0236047e10187928237047c08d8be2823f110c08f843c86171e1c0ae8022860f0b84183427985921242061c38d07dd03061a0875a80a7014c13c40238df2030c3c6830b0ee20a4434986bb00ca007c3c380c1010202e439f80ab06f61ef42f580230f4611dc2158acb09a90c2e0618771168a1e1c28280b681831e340618771168a036c287830b0d761e1c3ec873f0156112418f847703420302185c531000e069c3c880650615143e3c680c30ee22d143c3805b0a1e1b2435980ab106a0c7a287c52d0f21142e05380048a0b02ac16781c7063d0c1e18383448033006402a44ab8172137c26c843106860cac02a438b85c218a207ec08d11ea10fc27240c381860e2c061845f01b603f406187d914a61e3207ec0c301fa0e2e06d870881fb030c22f878d018603f429881510f220a743c980ff0c3a15742b88585080e06b426d84170b8d0c2e14e8ab081fb036c3c040c38f1a03f43c3835b02a202e45c280c28493231c12483b081fb1be43b88151078a027425581a105e20c2c1c582cd0e8e10f43048605025203f4453875c8957303c3c643ef8576101a1e2c78d18221cba1c5c38b0f1903ee16c80fa872b01bc3c6438b8a62138a195c32b0715085615283f7073d034619c800b02fa24143eb82d7083a08c4068411586da00d408a821484f30d0c13c424981960fba113c3390312133c18683c482470afc2a28339095504860c4833905d60eda00cc2d904460cbc16d812302420014226801904a9049e0c083b30d5a040c197822704920e540934501877a139e1db83290d59134e158830d0765030e23c809f018513461ab83b906861ab2264c46f0281119e2aa899c849b042c1f2812b06fe0934197423588e208c42334077800608d403b44c585d60d1a260c2eb06ad12fe0d6841c8383070441b44bd9196257225dc2c109b512e61dc84cd0bb912d62c885ff058d011e023812e895b14742c9849685f717b405d82fa89570b1c2ef8431073d10e621c8175030a1ab42bd44a7830a0152241c3b5076e0a9c482446d83222602222c2a30c3109960038b9114ca09941ce43f586b2114c26784310e52136c26f823108f21cd449a86b287c30ce40c7803108a60f161dd885506860d5a1d0c4cf068d0e7e229830886d30274178435b82961e4219bc34310a9098e118835682c7120c30741318dde1db202dc01f0f0e0fd416782d1000a209422683c514da129c1fa82cf003e1e1c41282d1000a29b43c683f50596007c3c380d5059e0b440028bdb02620b344128a6d089a0f1419b83e1074207d4527826302c6203402d875701720d6c3fb416382c60e7c1d1835b050e1d5c4a1855d04bd098e166839906d2098c18f43a187321954235878d088a0e843ab44459286157c3c843e18262007c3c383f5059e0b440028825089a0f14536860300b603fc1518a230f222f5c5b2879c826318643c983f5059a04c43ae433791860fd2131c2b516be097a0b1c15902c604ba098c3f5003e1e1c16782d1000a2094536878d0bfa0cdc1fa813105a20b3c1cc801f0f0e209422681f501aa001453683c5149e0c7c4768791056a206c12f41318c320fd416882cf0732007c3c38825089a07d406a800514da0f1452782cb059a107c1f0875d063e07cc131813087c30e6420f876d0eae0d6c48f839f02b204ba098c1310ea10f4e163834687431b5c3b6835b0f010e06279858d06620cd6283849107ad008e01189b086130b1c152834685df133c19c83ba8137010c04d812e835f1f840d7428580862212022c79300b6011439740c389561fb2022c78d008a12d43c888a90f05011603286bb008a0a141f082d901850a1602280650d76271423c823f800a07a6051844881c3021c17240c381861d7205bc3f50d7502b6540888480b71e4c05689bb00b60b3402280b7015618642268449149e134c09740b78eba02dc35d861b008a02ac22684490d4e293c1e9812f003203bc17840b787320e0202dc9bb015a1e4c02282cd00b602dc07081e914421d720f4c081089211e435d8163140628d43b540b78ebe288419a8081160e1e8202dc1e9047e16e404081690bce28841cf83a1059619fc3a1805b016e0a14150423f873212cc38f80450802237c23c86bb14061d720f4c3490f36) (q (ReplayFast.packedGroup 6 0x83619484bd08a505b61528658823302d408c4155816e1e4a077c09f103902de2b28355161102863b8878d0142099c01180b7014224b4011878d02da02dc05080ef02aa08342b28792841b0d245848792836b09ec3c341558f220a8c0da8b450f0e0554208806282ab0a8c2a782c707a60d74135815500aa0e3c1f5820c836b09ec258878683630c0c1ab417f915a085a0b6c17f014102de3c680b70142111408ec7910332240205bc0a100461e3408e87910ee206c43c98565016e06d4132816d0a2e20320b6c2c70a560d2c35d83e702da0d2c3fb833f07460a2414a82cb0e9a1214477426587220a820dac34b0aca2e743c380ab07221e144a381b50d7506c63c9878d004602843b881b104ca1e1c258878d0142099e1c3878484cb12241b741b191521cba08ec0a103621e3208cc1d105f9028605081c7051e0282078c09f080e042c142812c81431dc402d87930ee203bc011878d01e208ac05086bb0a2e144c08c8169091a1e4416382b50582157420a85da823314bc13240a184561aec3c8811d03e6099405082670e5e0464150c2cb0e91099e1a681690746126c133848d054102861a6879105c60684177878501421d1a177c34d091a05a41d1849b04ce07cc150ca5912ce0a82050c311014109963c281dd88f60f3208ec6bb03e607741f7811c83bb12340b4834d124e126c404841b04ce04fc150411d89c61cbc08e8605001a179208ec41b03e625140ee800714b209941b1811d0cd10b06246845c81df03bc37c428f92761e32077c0ef0f1a0a3c52981c6851f04ec07741c7888a1e42067c331019d03be02986f90f261aec1e28771051e008c16680ef091a0d340b140ef8f1a1a4c16780a50892113423d8a4f025e071c0778368851f08ac011424985fe0d1a058c33904920cdc19d406f87ca02c40974023804601bc19c8618833312dc3c6406f80de1e4a03ec2b1067501be03780230f1a01f418680d105de0afc1ad407d80fa01bc011833901e21e4415f83b50f1a008c03780f10f2201f40cc85650626048c4f381a90e5d066601182bf0672066448282e106150666011831306320ce421b419186720eec143885506860d142c8849682270ac43cc407d851e008c229819106720fec03e802305d61e343c8875d0bfa0d04476407d851e008c229819100de0ca419c878d00fa102c42a84550a520c4c580872e80fb008c19c806f05d60ca42298321051e06441fd804110aa0f94097807d022610142c38198809f064423c804e851f008c229833900de11b401182310582114c0c8806f05d61e3419c831306320a3c1c4875d0bfa0d0447687910862114426f848115e60fd21c4c78d004601bc18c831304620b04229819105d60ce415d83890f2210c42288aef09be0fd424043898aca14a419f8b010e550aee02083e5157a04ba147c31906260b04229819105d61adc3598b7d0bfa23b43c88aef0575092619c8356809f0c64027406f8f261be4124806e81bb0bac3ae406f8df201bc1ca828f00460ce420e80dc851f01bc1ca80dd05961cbc3c6802300de0e5406e8339099e0d0c356833b034e0d4c55a40dd80460ce41c480dd068a0e2c482828e8717164417082ff0bfe1d5206ec339068606b435683b9120a133406e838b0ea9037619c83430d5a0ee42658159067608c42168449010e21e406e442d82ba1e1a1c4c02306720ca422981910712030e3aa843109b610c40d682c101850e26229819105d60ce41c4840b8f220fee21884da871317b4310849304621a443b1406f8f261be403782498d261e32037c06f04921aea19dc1890771092601183390492120c18787468493133c3a3406f8f261be43c6869300de1e4a10ec331068d01be011878d043a01bc16682490d6e0d042fe86af067223b436484b505720aec482832106170d1425c81ad0d290aee15c833907720ca415d845284930ce40c783150a0101be01183390f1a01bc12486af0296063c23c879105ea13640118339169e06b420382c9068d0bd60c783390e4a114a124c21d0f1a0c2c397406f843a01bc37e89ad0de101be10e80230f1a0bd4037838904920cea1c4c18f0d7e26b4359433b86720ee217ac78d00460bac17a430b834e2d8a17ac33b0f0e2934395421d8046087419c830b05ea120a185c33906521ab422a82f5862a1aea15dc43105760e3426d81ad080d0876011878d03120ce410e86af05ea0ee415c835a85eb062419c82eb0652114c19086ad02ee0ef210ec189067201bc10e828f8772092615c8790843b0624179833905d60ca422983210d5a0ef418e8177808204bc1f2809101d624a40bb41178672063c18784cf076d045615c89b2819b0c3c21c402381b61dc402d802280c7145c271405380b61dc2011c6bb00a6008c3c6811700c61cbc08a80cd0f2202e410e875700120c2c156868f0eb908760668791017206a45808b590a5e0e2208ac11700c6014c124879300a6008c3c6814b0f2202e408a80b9056a07cc147821d0922102c2b5842c851f145c1008784822f047c02940638ee205fc3c9878d08b21cbc3b8805308f2008c3c6814b0f220454031823107fe09e459f83d90859045623c811480c71e4415a83d70f12045c28b80630f0a0bd402e8264822f20ac163854511b62632029c0db0ee2045c14787870f1a014c22f8791036314a4480418786ca) (ReplayFast.packedGroup 6 0x1b6400843e58dd600421e9c82700210f3e4718010879b2f4400843c991ee00421e3cadd0021094e1298010878b1b4c00843c390c60042017c02f00210f0628d8010877b2eac00843b793ba00421daca5b00210ebe5028010874b118400843a191c200421cfc69900210e5600c88408723159c008438f8ade00421c6c56d00210e2e27b8010871313b400841b3836600420e6c1cd002106e60dc8010870f1524008437b878e00420d5c01903550dbe2ba801086db160c00843638afe00421b0c3c900210d6e2778010866f0f3c008432f89e20042195c4f300210c2e27c8010860713ec00842fd89fa0042177c54b00210b0e1e08010857b0f0c00842ad8a9a0042151c7f100210a8619c84be84c309840084295802214f416383610a0e0b4416783d7119a0012147c0a5062a0a264198010839f073c0084285802211bc18c809f0302189407a87ef10aa03140f388f684fb0044455853f0e82008a0f6c1ed002109ee008853d017e236c217426b80221504470882e8443004405581ed85a20b3c6024199802214f416382a5073e1424283835d00a20b0c1fb81ed07ae0c143ff415b93be0042058c6f10e56011617580b080331384008c01900221dc41108044803300643c6815b0d5206645eb423985961cbc116c2d3044713ac3ae415b82b61e4a110c5fb14c60042099c1330201083614286ad020604aa0dec79101bb037437c41bb87de1be20d4c5910551056e0ad8010834f0dfc33c41a595ce00120c5c2cd0ebd060e020898a81830d34060416384121e4a0a7c5e70102088207dc59104e502de02a8223065d028613e837480331e3400c85610b7206642714023933a119c59c828106d500663c8878d01421594008847f01f6028400c8023016e03743c68565029e0694274414f87221bea07dc78d0142004407d835510d103ee00c842b016e29bc0c4818281bb29bc18982bf08a902de07d80a18f22117c00cc7910142006405b878c81431e3401180190aca03740a78163014213a20b1c02301561e1a0a7c01901f71e340088b330ee10376008878d10420062050c1a1034a03f417840238e5e008c251801080471e4400cc075002201143b840118f1a008c05080110512006406e80fb0a62298438080570f21052e22983a50223010409740fb8142004400c828900461e3407d81110332204c088c0fd054a0ae403383b505d62abc37a40fb81420a2400c878d01f6066440940fd86261be207dc2a5051d03760088019014216c435d401980321cba039c12f0252010c07d401980e6006457a828880331e341448011014200640938199024e204a00cc78d00460a2403980a10022052c06a80dd03e6069c298831d0dce03f4088814f02ea06141d7805502c61dac00c87ae82c70b841d0414f8222133c1dc82a51509044615c8a8481bb1e4415284eb01ba05640ba8185074a015417083450926131c20b8111061a0ab437a4111830a05d402a82e105720a942ee857d071a0e941a287470292101c182837b0ec5037615c82a501ba0ee2056c26b056e09ec356407385120044050878d015a044439781a716c6069c039812704721b22093c2a5057209aa039c1a70dce08e403982a50ed60bac093411182221aea08cc2eb054a12d41a3411182221cba067c0cf01e104463c680ad0a62028418783b109c61e3414480ad034e0b8c30385e4815b02b40dd86bb0512180c00880a100461e3408c86f10562018c0a7875d05d61aac40581790446221416d832f037a04442c38256829f0a243c680230142018c3c8848d06820db208cc48d06a60db43c88353091a0a943bc816281f30eec1ac84530062083c08c80f881df0b842ec40ad8512180c00880a100461e340d481bb029e0a943c880ad0d7e1abc15880ef0d6e17f45be88ec81df0bac00c83b2815b1e442af818b015a17f45e940ad83021e4410680ef0dea0bac05683b30df60a1c24540ef830203ba106c6fd0ec20bac355418b83021bc439980ef8d56027c0778453008e10cc020818a837706ec35d401985d605d40c280188377028418c86f883531e3414480110142008c0d481bb029e0a943c8893d0e5d06ee24481bb0d661abc4a2893d05621adc0a48790837712241cc86a5030204044a2893d026506a6144801101421e3428b852f033208340d487650e61053e039826b05621aba039c26b0302139a036c453076d019e0dd82b106261da41de82eb08a601cc033806d045a155c0a74289852a1e4a10ac3310a1106a616382b90429047615883f8802304743c68a530021047608e878d0d26004208ec791014201d656d879280231be414a80110f22047401189a30f2500460d480a10626004415282c70a8a0afc2ef839f00ea0ef208ec0a103521e3414482a502390a5605082658d3e1862124c2eb098a09242c88497050e0ee410bc175094d06a639781a910021e32106c185073d06a60508adb03321e340d487910ac213920aac6fd00161d2a031c2a5041900463c68011042e008c3c680a104ca00440aa87910ac2018c3c64155854a0554147c6f905130c4c13582bd10aa09ee2298175076d09ae1da826b07790046050869f0c2e00443c6426b830a114a0e0c2cf11460702133c2bf029109963c689f50e5d052615282eb06560ee41ab8149094d02260448bb2842f06945ac8792841b08341da8b23076d)))) (q (q (ReplayFast.packedGroup 6 0xf3a062c46f060a03c41e58819019e121a04cc015018a11e40f48099001a031400a8479012e10ec22480870e5e1b7417240cf88c6032408740c58baa005423781e9105e066400680cf002a025c21d80c50dba108a0ccc00d012609ac3978029096505c6286819f02e1050600a82bd08f6111a074c61d0019024e04982650019024e0068209001a025c00a843b012603a40cc81cf00d21b7440340e9812600340cd8097002a10ec23781cf01d21b7440386f302821bd2074c72902821caa049c19b001a025c21d81c70dba079c1c685d508ce00541358adb08de024c16e8449036603a20f3c1c711aa117a049c0150126284a0e3c467002a09ac56d806908de071c1c68449088e12a41ad80e995c6078c1b5827701d1071e00a846f08ba205a0cdc00d012e10ec1668209019e01a436e84f9100e066641486f2819f005423780f0818b1ca43958b7509921cd204bc13b0019020e38489090ed900363c9823900190046557875c801b003404180bf0f261a0c00880cf0106003400a84790ff6025c00a88f3018a06840bd84f30237079c23040c588ce0e8400a847f012e11e447982e50342021c27984f508c22b8c1eb8005018a081a067c6830022033c041800d02361e4c04b879106a2066a08dc01500db063c19c831908da01b204bc41d012d033e041800d09f202fe11b87928107003434180150e5e1e4c14a80658f22158c19f88c28023003434180110f26019416f86e90106066405f87910ac6033a05fc015058e107405f85070a120f5c237819f045e0b74049899508960c14248840706b6156a041c06512da13ea032c0150e5e1e4c3b884b104d60a5433287850f22158c24540118f260034341801100ca0d44041811b0f22066e4038a110de9066600a82bd08f6128c3f9845a82371e444d18467002a11fc14283d70a0e13cc0d088f2810700540cc80638632018a008c00d0d060bac1848065046e0d44233879100222c242338015063211fc0c0828507660f5c22a850703fe13ca032c015051e1cba006c79300ca1a0c00a800d010611e43fd8ac081e30b6c16c823e8107019434180830445033e4e5875c810700343b880070335003600a800d031e011c111407f835a1362023c33905d61342006c50100fe020c275800d067a0d4c3318015013e060402380cf071e03c2067c0cf00290036006811b033700540cd855d06da0e3c309848d01e1066e25c888482e314342e985068107005423d8439036e072c0028093086501fe00a831908ce0e8426682b109da0864108803103ce078c2298055101600140428083065a055a032c72f0e8e080c3c9404b87961eb200ac6bb033601943b8804b04ca005435d879305961cbc032877104c21be44b686bb002a012c165872f00ca1dc413086f9038a128c03f836d071e0a84203409785f209e203fc01504c2012c03f8171012e2bd400a80a985aa0b5c0544171887206dc0e5881e82130cf41024097821227b43d1407f8e1201fc25c88a080ff15744e581708097005435d804b012e138c37c81c70e5e01fc0e241c785960052025c6bb002a066c032877104c21be402582f90389012e00a86bb033601943b882610df2012c0e2cc0d0f09066e51c8014812f0b5402f84b9103d012e02584a300a715740ca87928097003413e80970f85005617787930096005406d404b8d760bbc3c9804b0412014a025c6bb0e8e0bbc3c98b750f120e0c3c2805b0ee22b6c3d48790802b1aec21d813b0096005203fc43b0dba01fa025c6dd00fe0b94032804b04ca1dca03fc8d5087100560e3801500fe09ac02d82650dee27b43b9407f802a13f40e34015802a0b44192401588720af422680150336221403f41098fb20a94163841d081204241ae8507038a0c141eb4501854a0b1c24d819882bf057c35a44fd8f521cc227dc6f909f3119c1d0888485df1d1c2f686bb0c421d7416682d90e5e0b6c57a80a9800a02a4274427b85de1e4213cc0bf017209ec217827907ad13de19c80ac89eb119c13d850709e7119c22f838b0aaa0d842c644f186a213be4bb88ba89d713ac3c844ed87160fec1e744eb972a2d2a021c043025d0efe16d83fd0ebd025e21c81b703960af400282f91746025c2264011877e00420d7c1af00210e061c08010817f02fc00841e183c200420e2c1c5002113a6536801082d705ac00844e795860042272c7c10021138e371801089c31ecc00840bd817a004226ec7cb0021135e3d2801083bf077c00841cb83960042266c4dd002106fe0df80108997160400844c78d8200420e4c1c9002112fe29c8010897b13d400844b98f160042204c409002112de2998010836f06dc00844ab8c220042253c51f002108ee11d8010894722ac0084205840a00420e1c1c30021126e3cf8010892f15cc00842f985f20042248c7ff0021051e0a380108033006444e448590a60042138c2710021120e519801089032874008447f90ce0042233c54100211186418801088bf1e3c008437386e6004222ec8d1002111663ac801088ab2b4c00844518a7e004221cc8e5002110ce5b3801085db0bb4008441d8a7a004220dc6270021050e0a18010882b1b9400844118dbe0042205c4d700210c961928010848f091c0084327864e00421fdc71900210fe63fa801087ef1c5c00843f58b7e0042191c32300210fae383801087cf) (q (ReplayFast.packedGroup 6 0x33c16980e908521cba074c13b01d20b2c00640e9801a037e397822d0f25036639f849f0e59033e0b58035090903164bb8612817f17c439a40a79236005204cc2d30129022e04a86af008726fc37a402386f6072c181401581b21ec2006c023002a036c00a800d00460824021408586c61852021c081013100563c980a7002a0b3400a8023011602143c8804300de02de417806b82a2026a021c0a700460054045806b00860b3c45180c5063d010e021800d0f0e024e24782cd149a110435b4043867202143c8817509d6010c50882490eb9010e167818905a2010a035c015001a119c56c806b062e09c416881e3000a129c1b9406b801a008c00a808b00d61e1c38a815d0125029e006842c812717b4074846715b20e2c207808501261634198821515c6141c0e880a707ae08c41b3835905ed029e2538836812702dc06f82d1059e010e00280a7008501ae074846715b20e2c207808506720c4c0338381163e01ac2c6408b8f260054049808b001a1e1c24f8a4d059a1d6a045c00d002a024c0458355049e1e1a045c0cf0b62123c2fd89c30c1e293421f808b02bd024e04980150046003405f80eb0ee20d2c5a840eb802a024c011814d017f062437c80c5001a0b3405f40c58372073441b40bf812a0c541b440938f260054233808d001a1e1c0a080e90aba055c45d4085858e107405c808508560c9c0a3842e802b1cbc00a879306a625e4067404785fa024a00fcb0f138d0056011801504961cbc023831b017e03ac3c884eb0df21d1c00687870ee2007c003826f17c61fac1b287850fbe01841f140bf87621d1c228800d046a170c0a8847d0ee2001c17289590f11011e397824b002a02fc023406b88a60872023c02303120ce40628047015a0c74058810309b611f4035410383120ce405884d880e70b64039809b072503ae20e808480d703ac03540b183120ce41a182bb0d5a114c19d407b94de045203bc20d0201014e537842b05720bf42f040158046119c00a824b00a601dc06a872f00f61ba43c980850f221dc43a382970ac61e1429a892f0bee061c5dc4085858e02e419a407b8f2602c43c8872f01aa07cc03d897f010902c616380b9093501ee39780b701be01ec00384150f2203540f980858f0a14d417181ab004a197433d407b801a01ec3c34077821e014e011824b06720114091879100a604743c9806f94221d72029c0230496048c3c8801503e6003403780770f26011402940778e7e2844058406f8046011419c80b701be003421b80850652114c1c7804100ee01ba079c5e316a101ee00681010ede040c09581d304a212f2029c3b700f21e1a00ac3b10046005405b80df00a61cbc03d810f08fa00d40d7897f05ca021c07980b5048101ee16c82db09060012029c023002a02dc06f80530f26011401983b70e5e033c03cc9bd0d7500ce19c82b100fa00cc2294015801a00543978771009b001c5a84015801a008c0c48053002a1cbc026874b0eae1ad434083511379014e0c4831908fa00d403d8079000a06cc46c404d88ce01343c88a6f0856082c123855d163a11c40ca87bd0d7622c43b6404d88ce01343c98a9f0d01013600687610d7e0dc447487a707aa2aea00ac015009a014c397404d8046005410587910f26158c0ca872e802b005405184108047008c00681b480470434096811b0046050c09d84450f2205c43a286f302ea1d2416687530e860ccc488835f1462166c5db804c82e3046c011810d025a11143c88143027605c43328bc102ea13ac166875f129625c20bac4a7105d05c608d877082870b7c00681f302861c5406a8274828700341de8791097e1e1c2f687a90286007c5e080ed02bf0b3435b4143924a1dcc35c82d1094e0e5c00281e308a904b608d800d00bd046e01182650219042e1618302818b0b1c20e82a505fa0ae42ec40b785fe046a011c00d0046043424b80998f0e1e4409b877080bf00fc3b84023821a008c2f387ad15b61e4405b861b0aba017c04c84eb0f0a10642e382930df102de233808d859e0ed416883c10009008e0868171011a1d1c2f38adb016e1e44062845100461eb2062cadb09d61ac205bc38d06c6179c3d68adb0f221ea423383fd035e0c64203875f077e031442a80b6811b04340b8805f071a0d8c067815f0d6a1ca4203808d12360ddc3a1810b110a0b9c0d08b03025a050a0afc10d02e2017c1c68363019e2dd40ba806902be101c48d808d05ce0ddc0d081a30ec61bfc0858143110a04b600b8013025905d60868adb02e2026400687910b8613f20b8c61b0219055e1a58770829b00343c3814188b2076c3b8410f801a10f2086c00d045503c61aa85b081d32b6422f40cf801a1e1a042c00d099a0ac404284bc81930d4415740c5829a05e406484af021a055a05bc46709022d741e440a3821609340c2817506fe02da04cc4510045025e006857881270e94042c1d304bd0056266845e801b003400a82d505ae024c002400d828202640068445010a13ac3c880c507ae005404981710c360e241f68005033e14442c884cb0df1024e05184e8810b02640068141018a0f5c2338507066202141e7832f06c6101a042c099001a119c1d080c502820f5c22a81e30a0e164404984450f22025c0028085090e0acc074855d0ee20a5c2e085350f09031600a800d013203142378447075e) (ReplayFast.packedGroup 6 0xafc1dd807105920a0a00ac01500d2011c04c807701121b2a023c7910e5e0054034879306a2201c11182670df100560088069002a10ec029804700ae026404989ad014e246436540578876133c2e1808a80a7005421d805301190056034807b0132005458587d8802b004403d806900ae02640538015054a028c04989190d75029e3d18af50d79028e17e8011061a09ec2668247054612dc21a40998e7e1cf435982a5155e2a943958493098101ee03480570f22133c03d408b8e7a01ee15282fd05720ee40ac821705c217741a284171525015e034807b011a015c3c8808b0126246436586b5155e046435b40938e122bd4357408b85fa09ec266832a80af1cfc39e86b30e522d04152805705fa022a046c0690f22049c18e827b00c7018c023407b80221e5c39887a30d7a1e843a48af500ae1bec1ca806280d300342f7881500f601a2045c41709ce1bc2034c00d0bde2054034808b0e5e03243c9408b80d2022c397879307322e8c2448181128a04ca045c069087615e2023c0110f220afc0234069801a022c3c3808d00d2024c006801107b22bdc05f800d00220f6457b8495075224244e94093801a00441ec8af7017e024c5d184950f79024e1878181013e03341be82b9076604444c5406981261cbc0088099174601a204cc0a90119024e0198787011a09ec1868791057e0bb416b83a100090236006824b0117004456d82690f2101ee56d879080d31e8c36589190e11011e266879104f6011a031c00d057e004417e83f7099a097c19b82570082200c01c82128023004413280330f222b6c008403381c60032008c793002210b40194043920a0eac24c402f8596024c3a58043059a1d82016c00d14de17bc26a84df092605f44658a890bbd004617c80110f25006615e802e802300cc00880190962123420940198066006401680e50e5d00b6016835306821f12016c2bd091a254c30985fd0aba0c2c0d08b630f890066006802d02a600643a38a5d001900660168011006600640458033002206fc1aa848d005a018c03489ad0209006600683db01aa0f7421d82bd00320d4c584855d11aa0c2a016c02d0f2500be1c380bc805b0044019802f00661234016831501e225a4046879113461982016c475006601ec04c830f0196228401680f7010e2c643c34099811600342f48525012a1ca448d874a812b2b24006408d854a0e1c309855d03fa114c0d880ee81171bc448d86fc80f700cc24681bf06aa01ec031c063018901ee5d481be805f11d425881e91142251c043847f138e0432008c79300221e4c019802f155e01ec35d8af50f8901ee086807795ea1aea017c03300a608ec1568033091a01dc03d830d01d60d544ba8791057e00bc40f407b857a123403d86b306a60b8c30981a10aba0c0a03dc00d057a059457a8b410e6a1ca420b80bb101e065a03bc79300ee00461668011006501de0198077003e1cba03bc033128e021c4e3872e80a7029c39740338066073c3c980a30066014c03c800d014600cc029852508fa06241cc81dd00ee0c3c3c3872f02020a1c3568245018e255a03bc747014600cc0298065958e0032029c05303f21e44032806f008a1be2032c05303f2062400687910b26158c28e84f1166e1a941364053801a07e43c8847d03120e640df81dd0de21bf40808077054e0adc35686f502060cf42fe868b11761bcc2ae830f13160914063819d03de03d412e8a0d024a2cb2019c0a300661e4c165808b00a601940068189085629bc1c387470bfe16442eb85df1196136c252825280a7022c029879103920234166807a811b003445c874681170234384808b01ba1e442b1808d067e2ada045c1c90596023402982cd0e8e1e4437a804300f70ce40c480b10206136c1f983f10715010e597800c80671e4c0518033008601e64b6872e8087062417c872f00860e6403b80948087014c17c81890f5e026400681f3063a1d2c45c84f68067028c397803300860d4437c82270d1213ba021c03303120e6406782f90d5e1bf403b804280a70e1c0294033806601ec1a8807880f70d4403d86fd057a11dc070844e80f70d440c4807b0f22158c45d860d008a17f41728761010e025a03dc20b085629bc2ae839106de136c2038195035900ce0c4839905f200cc03b8681011500ce17c86fd001a062403d87910a3a17a454e803280f701ec17e820a8147028c0e78108821f042c0a485cb05b60b6419581f5065d042e15284c48213028c3c989db021207743d841098212042c4b681dd0e65042e08582f303ba0552085c10b0f22043c23f8786821f158c37e86f1057a11ec1a887f30c25042e0c0810b03ba1bf2085c00d070e0c6401a8b7b057e05fa084c00d030206fc0ee87330dfa149408482d30c920b94043812f03061cda084c00d037e077437e8ac70e9503be46580ef00a903a617e838707ce008c00240cf855a0ac4266830d04222c7c0f2898b042e134a051c79313b6028a046c2ad0119028e051878681571334156836d0215028e05182bd01561132051c0a30f261cbc15e82d302121d72051c00d01d20f7405186cb0eae1c240eb82fb0955028e07480a3079a04340c9896d0d5d028e07482bd021a042406781b708360c2c051875c821b00343948ac70de103ae15684cd078503a611d80cf875a025e15e844c801b0034165800d012e))) (q (q (ReplayFast.packedGroup 6 0x102c00583130022039c1da4015802a2abc00580110315003e019879100ea003c0e7800a801f00b400780178016249437c400f801e00ec37c85fb002e0d5424e401780161b84167800b104a00ba007c0170f2229bc01d85fb0016004400786f315b20b34189827b057e1d0c1a0860d149a15743a583f90bb200e4181400f8f2200ec00b800f06aa011402186af0dea27cc1b8893500621bf2021c01714de09ec15f800b06262b642fd80110c1a183c2ae848f07f2176418180390f0d003e01d80170016072400782fd05720c4c12b821b00861bd41a0846880870bf400581c90086011a01dc00b007602741da86f88077005c3a3803b0312002c02781c1001a1abc55f8062809f00342fd804511ce002c1ac83710dea0c4c09c4045859a002a01dc017037a002a018c29b0dfd005600880150df5005e00581cf005a002c00b83150036123401888770b62002a018c00d00161be400fc2d10f22070c4164017801603f400d848d003e21dc2fd800b01fa006c0e4828905a200c40578787002e1382018c15b0015007e00580fd003612343c88ba7001f002c0e482fd05720b3c144825f05a2003c002401b80160b4416783d30a160bc200ac00b00220ed416782d10589002e00a800b008a045c00a8045031e002c19c801b003e00ec01882310d0900ee00a800b0672006c30c875680630044104800d0f461c2429387bc803f0054005806d0089006e0068015008a002c008801b003e16e40188553046e00ec17582228077063c19c803b06a625e43c382e308f201fc0d084ec8077003428e818f06720cec14386ad06860d142c885c5082e136a018c03100760bac037403b801a0c6428e80568063003418c83e103e6063c19c801107b200c434082b106a60eec1ac84530076013c0aa403b85ca021c174401f8036007c11b818f0672014c194845301860034029835900760d4c47e801f0f220bd44bc84790df9014e006803b06a600440c7833900a60154034849304622a343a64069935a1d2c23c84d880ab00340eb85ff0b220d140d682310686104402a87a100921eea02ac2a90862109c02a808f080d014e00f818f06721e4417e89790dfa11e403f8b4f080e0b240f08229155100ee0c78339015a00ec1758453064205da01dc33900761e4200fc18f067209ec18c8791003e156200dc01b021a0ce418c805300d211b42294069801a0c6400887310a46015e0c7819080a7003418c8729067217a401882b1099a044c029872a809f0ffc02740538632063c19c80f9149a11e4399401b801a1ca4008873106721cf400d86f103ae12d40248735046211cc17a834480931084006401b831e07cc13d82bf003e006a022c01502c600540058339008a012406884248093004400e86f8808b1cbc03b872f0016088c00a8045063a048201dc2b90675007e15f833908a610c425d85de801700540b1803b00160054006801f0b26149452a401f80f2007c39783530f2222ec2ae818f0446011e00682b914de17a433c81a706b210c44988272803f00342fd85e90f22003453782b9003e0cec4c487468077002c016c0110039007e53782b906760bf45378359070a262c3118431035100760e286ba8017003400a802d003a038c3c88081001600ec384400b801a1e443978a6f0016063c008801f10221bec56f849313a2136a00fca6f04f60afc18c8b6d06b200342f481950aba03ec2ec400b80661e4437c800d05720bf4537827b048e011c0058319099a02cc26e8431042201240a2401d802a014c00e8209001a00440f5401d80a6007454f801e80a71e4400a814e803b00342f488150039007e006801112261cc200ec0150f220074034807d0df20ae417e801514de004413d83f7048e13342ec8431003e00e6006833709ca00e43868374803b00343c880110e621bc4291801d008d00b600680e30e5e0054029802d0f22020401d82370e1100b63c480530f221cbc02b86f904f60d3c00a8081005a2bcc365402d803e0054235800d0bf600443c2852313a200b202bc0150f221cbc37c818914de09ec02b85c280a7003400a879114de0bf415c807b031e022437f827b099a002c18c85d900a60eea044c00d031e1e4453780810bd211cc04487090bf614dc0d382330319022600682b900220f6413d84cd063212042328211033e001203dc07b0e5d01f60068791010200443d187090a46007203dc00d00d200543c8807b0a461be400ec00d05720bf4537827b048e13342ec84dd082e10c41f4801d073e084c1868803050207c412c8003009101ee0408011014d01a63c88015008e1be2031c00d0bf612b44738a0d05160a6409f866e80af11ac26c87e5094206cc248405389ca0a0a023ca6f048e10c413d811d00fa262c0314015802a0034020c01104d100c600682b1099a0c640c086ab08a600c4020820f1006095200ac01500d2099200ac069002a011c0b68790808f005403480530e5e1e44023807b00ad020e403870880f70d3c211405780d200543978053054a011c17e82b90f2601a41a982e30342088c17584990819011e00682a500220c6413d82bf008e01c4170880a80a71e4402980570302011c03d8223010501ee08581490b9e043a02bc79103020a9417e82b9024e0ee419484530082097c1f581b7000a02440a5405383021cf40868047801a0a94008831904f6) (ReplayFast.packedGroup 6 0xe0058793000a001c0088297006200542b1834b1532000c00987da802b0054005c005000e002c3c94015800e00440028297000201141d1839d002a04d400080070022001414b803105960b3409885630099005600280030f25004600380050002008c5088014801700bc43b40078f22125c00082cb000e002c38480650ead002e0078005002e002c0258011125600843a340118df2001e00c8000800b04ec00280070002005c008870900ca1b4200bc2cd00010056166802c800b00041688037059e015c0024011805e16ec3ae40078002017416782d1000e16e400884c709ae00a41bd80048023000400b801d0f25001e00081c905a20b3c3c882fd01d20c2c029800507ca016402f4001801e0004008804101b6001a009c5c10b8e04d401d8042800f003c397804f0002003c008872f0026001c00a879280271cbc009805b0f25004e00f8012802b005400d4017816e005a00ec9db0039017e04d801680bb0fbc00b405b935a007202cc173002d00fe06980168023004401f405783ee005a013c015004d015600a827480a700440e940518e46005a006c6d50019013e43e801c8017002c20f404d802a1df4006404b80222d42023c0ed002d01161918016808700540304041826e007201ec925002d00ee2ca800c807317a4006402b8056005a01bc317002d00d600883d08067075c00640318a3a0032017c48f003900b6005875a8053154c006402580161bda011c00b0f01007e0088017001e00fc0a8807280271e4c111872e80070074244897480030044005800100261e42000c00305ae0044007803f00021a74011872e80030044001800f007e007c3c880010172009437c80310e8d009600883f70556091a00fc00b0022005c02680f301b2041c0a880910251000e0018009810e110c00e40038022002c3c880130022000c3c88025001e00fc34e8009003e1cba004c011001a005c01f869d16a202e42f4800906220b545468493060e115c0bd80b505190096008800b00061cbc374800f007e008e011801f8106007c37c4023802201343c880230f26004400681f3009a17a43c287470a4613fc2fb80250cbe1662011c017001a02e4215847d006e135411883da8007004400587910006004e040803f00521cb2001c0df0022002c3c882fd0006020401f872d0c9a185a001c00d0bd2004c0168023000600bc37c80310eae18840d240318f2202e417e84b5006610ac1c385d6805f0044001802d005e2214079402f80160074006801706361cb412186f70e8a00bc4d6830102a226aa011c013005a1e44018800500461be43a38033801a1e4405c898900a9008e17e8387004500c60058011002e004c0168031009a036403580048063003400586f7158e1d12017c01700160034239847d0dee1d143b985270eed004e008879105fa09ec26682b507ee00b400980050556091c2ed80b9005e00c405583c5080d00c6008800d03a60f4412c8403014100be008800d002e100420283d106ea00d40ef4013802e0034266802b00260514109402d8016004402f401d8f0e004600b8011023e0072010c00d0522149454c81350bfe075c2fb81fb00b20e6a00ec01d010e003c0ec872e803f00340d1852516c6035a00ec017044a004600b8011014a07b2008c01d003e008400882930cd6003a008c021003e0074008800f02761a1c39f4021801a007c00e8525001e0a743978007074605840b780210346242444b81d5043d0086008825a803b1be400f8017003a003200fc791003e00a4397401f8f260046008801f00420884016829d02d20d341d1402d8016004401682208043005c0108011003e00bc0b484b1059a123455789230ebd00be005802d859a1d6c06089548043005c00f80110c060084191802d001a0a5c2b1851d0c260e8c26189e8805b06ec00b4021802e002c37b82cd07de28443ad401f801a004400f800f044212341a68aaf12d22ae416582cd053e1d0a00fc0110df20066006801f002d004600b800d002217a428e8019013e12340078169069a0e8c30985bd09fd007623f826880330044006809704d1004600b800b0022027c043860300321cb458682e480330d34172872e8023004400c800b001a14943b8872f052200f200cc00d002200642f48525003a00844c784ff0a06115c54681d5027a0e6a00ec01d0f110046007802d00221cbc33588f3047a0b02008c00f005a004400b8015001a17a40ee87850a4600bc1004025802a0092017c00d0a4617a41a58a590bee13fc02e839a805b1e4400e878900321be4006852305fa09ec15a83df082e211413f40198f2200643c2401d9426005a008c00d0016005c30185ef06f200445d4804a80231e4400886f88037003428e82970ac624bc54c81350ef9005e35d801580b6003a008c00d0b7209ec17e824707ee133415a83f506c213942ec843500a20dd2007c7710017002c1658747001a2b1c00b800f002a004413287568023004410480150f2500460068ac7001a01040068015001e002c008879115b60a9438480fd04f60f1c15f807105c20b3c0f840158e8e00b40078011003a00342dc800b0022005419c801b1422072403386af0aa61fa41fd86ff04620e9a00dc0450eb9005600580fd002a10640178aaf003500be00580fd00362d040af402d8022007400787910df20a9415f800b0626)) (q (ReplayFast.packedGroup 2 0x1fac3b187c90092196c013400980020b2c0018001001e00140058349000e00c414b8927008203fc37c8ad9073a0d6404283a302b20024168803700a20d1c1ab8591007e1704015855d006a0c2a005c00105961d1c003800b006200e404a400b80020b2c003800505be01540058bc1008e2ada005c03d0049) (ReplayFast.packedGroup 1 0x1059a0b2c3a38005000e003c14b80090082002c1a48927000603fc1ce835904c60e8c0b38033001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2482639 : (runProg 6 (evenMask 217) (s2482639,get4 s2482639 0) p2482639).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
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
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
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
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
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
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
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
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h33 h44 h58 h64 h89 h94 h110 h122 h124 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := posOk (f:=f) (i:=33) ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mpr h33)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u33 (R u1 Z7 1) 33)
  have u9 := (R u33 (R u1 Z16 1) 33)
  have u17 := (R u33 (R u1 Z17 1) 33)
  have u7 := Z300
  have u71 := Z301
  have u25 := (R u89 Z1235 89)
  have u97 := (R u33 Z1659 33)
  have u37 := Z1871
  have u101 := Z1872
  have u38 := (R u37 (R u33 Z1874 33) 37)
  have u45 := (R u37 (R u33 Z1882 33) 37)
  have u53 := (R u37 (R u33 Z1883 33) 37)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u89 Z2938 89) 121)
  have u125 := (R u121 (R u89 Z2941 89) 121)
  have u113 := (R u121 (R u89 Z2943 89) 121)
  have u105 := (R u121 (R u89 Z2944 89) 121)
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
  have u3 := (R u33 Z3911 33)
  have u67 := (R u33 Z3913 33)
  have u39 := (R u33 Z4081 33)
  have u103 := (R u33 Z4082 33)
  have u60 := (R (R u33 Z4097 33) u124 124)
  have u34 := (R u37 (R u33 (R u1 Z1666 1) 33) 37)
  have u35 := (R u37 (R u33 (R u1 Z1672 1) 33) 37)
  have u41 := (R u37 (R u33 (R u1 Z1677 1) 33) 37)
  have u49 := (R u37 (R u33 (R u1 Z1678 1) 33) 37)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2482639 := ⟨⟨⟨⟨⟨(R u65 Z21 65),Z999,(R u101 Z1891 101),(R (R Z3129 u45 45) u53 53)⟩,⟨(R u65 Z424 65),(R u71 Z1174 71),(R Z2273 u124 124),Z3505⟩,⟨Z626,(R u89 Z1381 89),(R (R Z2616 u49 49) u179 179),Z3992⟩,⟨Z796,Z1583,Z2797,Z4077⟩⟩,⟨⟨Z160,Z1050,(R (R Z2034 u38 38) u39 39),(R (R Z3232 u64 64) u191 191)⟩,⟨Z480,Z1205,Z2409,Z3824⟩,⟨Z679,Z1447,Z2654,Z4012⟩,⟨Z864,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2836,Z4110⟩⟩,⟨⟨Z287,Z1094,(R (R (R (R Z2140 u41 41) u44 44) u58 58) u170 170),Z3299⟩,⟨(R (R Z515 u3 3) u9 9),Z1227,Z2439,Z3952⟩,⟨(R Z728 u143 143),Z1510,Z2677,Z4033⟩,⟨Z904,Z1750,(R (R Z2881 u64 64) u184 184),Z4147⟩⟩,⟨⟨(R u7 Z343 7),Z1129,(R (R Z2217 u105 105) u123 123),Z3372⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z1305,Z2541,Z3972⟩,⟨Z768,Z1557,Z2766,Z4056⟩,⟨Z945,(R (R (R (R Z1840 u34 34) u35 35) u44 44) u164 164),Z2911,Z945⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1009,(R u101 Z1932 101),Z3178⟩,⟨Z452,Z1184,Z2341,Z3545⟩,⟨Z632,Z1422,(R (R Z2642 u113 113) u123 123),Z3997⟩,⟨Z800,Z1588,Z2801,(R u33 Z4087 33)⟩⟩,⟨⟨Z179,Z1056,Z2053,(R (R Z3236 u64 64) u191 191)⟩,⟨Z484,Z1212,Z2415,Z3868⟩,⟨(R (R Z701 u94 94) u110 110),(R u89 Z1485 89),(R u60 Z2658 60),Z4017⟩,⟨Z882,Z1642,Z2843,Z4133⟩⟩,⟨⟨(R Z295 u69 69),Z1105,(R (R (R Z2166 u105 105) u110 110) u122 122),Z3306⟩,⟨Z526,Z1234,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3956⟩,⟨(R u71 Z740 71),Z1514,Z2685,Z4038⟩,⟨Z908,Z1755,Z2887,Z4152⟩⟩,⟨⟨(R u71 Z363 71),(R u7 Z1139 7),(R (R Z2222 u105 105) u123 123),Z3385⟩,⟨Z586,(R (R (R Z1313 u25 25) u58 58) u154 154),(R (R (R (R Z2566 u34 34) u49 49) u58 58) u178 178),Z3976⟩,⟨Z774,Z1562,Z2781,Z4060⟩,⟨Z952,(R (R (R Z1844 u34 34) u44 44) u164 164),(R u60 (R u57 Z3001 57) 60),Z952⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1018,(R u101 Z1938 101),(R (R Z3183 u58 58) u190 190)⟩,⟨Z467,Z1193,(R (R Z2354 u38 38) u45 45),Z3613⟩,⟨(R Z647 u69 69),Z1428,(R (R Z2646 u113 113) u123 123),Z4001⟩,⟨Z804,Z1595,Z2806,(R u33 Z4095 33)⟩⟩,⟨⟨Z184,(R Z1072 u69 69),Z2057,(R (R Z3259 u123 123) u125 125)⟩,⟨Z490,Z1219,Z2424,Z3941⟩,⟨(R u7 Z707 7),Z1501,(R u60 Z2662 60),Z4022⟩,⟨Z892,Z1652,(R Z2853 u103 103),Z4138⟩⟩,⟨⟨(R u71 Z321 71),Z1118,Z2170,(R Z3313 u124 124)⟩,⟨(R Z541 u67 67),(R u121 (R u89 Z1271 89) 121),Z2479,Z3961⟩,⟨(R u71 Z748 71),Z1518,(R Z2694 u124 124),Z4044⟩,⟨Z917,(R Z1760 u97 97),Z2893,Z4157⟩⟩,⟨⟨(R u71 Z367 71),(R u7 Z1149 7),Z2254,Z3425⟩,⟨Z593,(R (R Z1340 u94 94) u122 122),(R (R Z2588 u113 113) u122 122),Z3981⟩,⟨Z780,Z1566,Z2788,(R u33 Z4065 33)⟩,⟨(R Z969 u67 67),Z1855,(R u57 Z3011 57),(R Z969 u67 67)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1022,Z2028,(R (R (R (R Z3207 u94 94) u110 110) u122 122) u125 125)⟩,⟨Z476,Z1198,Z2392,Z3754⟩,⟨Z664,Z1437,Z2650,Z4008⟩,⟨(R u65 Z843 65),Z1606,(R (R Z2830 u39 39) u53 53),Z4106⟩⟩,⟨⟨(R Z189 u67 67),Z1080,(R Z2061 u103 103),Z3292⟩,⟨Z500,Z1223,(R Z2433 u103 103),Z3945⟩,⟨(R u7 Z716 7),Z1505,Z2666,Z4028⟩,⟨Z899,(R Z1656 u94 94),Z2859,Z4142⟩⟩,⟨⟨(R u7 Z339 7),Z1125,(R (R (R Z2195 u35 35) u44 44) u171 171),Z3352⟩,⟨Z548,(R u121 (R u89 Z1279 89) 121),(R Z2484 u110 110),Z3965⟩,⟨Z758,Z1553,(R u101 Z2742 101),Z4049⟩,⟨(R (R Z938 u3 3) u17 17),(R (R (R Z1814 u67 67) u97 97) u103 103),Z2907,Z4163⟩⟩,⟨⟨Z386,(R u71 Z1167 71),Z2262,Z3491⟩,⟨Z597,(R (R (R Z1364 u25 25) u28 28) u155 155),(R (R Z2592 u113 113) u122 122),(R u33 Z3985 33)⟩,⟨Z790,Z1579,Z2793,Z4072⟩,⟨(R (R Z992 u28 28) u148 148),Z1867,(R u57 Z3015 57),(R (R Z992 u28 28) u148 148)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1000,(R u101 Z1892 101),Z3158⟩,⟨(R u89 (R u65 Z427 65) 89),(R u71 Z1175 71),(R Z2274 u124 124),Z3506⟩,⟨Z628,Z1384,(R (R (R Z2618 u35 35) u49 49) u179 179),Z3993⟩,⟨Z797,Z1584,Z2798,Z4078⟩⟩,⟨⟨Z161,Z1051,(R (R Z2035 u38 38) u39 39),(R (R Z3233 u64 64) u191 191)⟩,⟨Z481,Z1206,Z2411,Z3825⟩,⟨Z680,Z1451,(R u60 Z2655 60),Z4013⟩,⟨Z875,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2837,Z4112⟩⟩,⟨⟨Z290,(R Z1097 u150 150),(R (R (R (R (R Z2141 u34 34) u41 41) u44 44) u58 58) u170 170),Z3300⟩,⟨Z522,Z1228,Z2450,Z3953⟩,⟨(R u71 Z733 71),Z1511,Z2679,Z4034⟩,⟨Z905,Z1752,(R (R Z2883 u64 64) u184 184),Z4148⟩⟩,⟨⟨(R u7 Z344 7),(R u7 Z1132 7),(R (R Z2219 u105 105) u123 123),Z3373⟩,⟨Z577,(R (R (R (R Z1310 u25 25) u28 28) u58 58) u154 154),(R (R (R (R Z2562 u34 34) u49 49) u58 58) u178 178),Z3973⟩,⟨Z770,Z1558,Z2768,Z4057⟩,⟨Z947,(R (R (R Z1841 u34 34) u35 35) u164 164),(R u57 Z2919 57),Z947⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1012,(R u101 Z1934 101),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z453,Z1186,Z2342,Z3550⟩,⟨Z635,Z1423,(R Z2643 u113 113),Z3998⟩,⟨Z801,Z1589,Z2802,(R u33 Z4089 33)⟩⟩,⟨⟨Z181,Z1058,Z2054,Z3245⟩,⟨Z485,Z1213,Z2418,Z3872⟩,⟨(R (R Z702 u94 94) u110 110),Z1487,Z2659,Z4018⟩,⟨(R (R Z887 u2 2) u17 17),Z1649,Z2845,Z4134⟩⟩,⟨⟨(R Z296 u69 69),Z1108,(R (R Z2167 u105 105) u122 122),Z3310⟩,⟨Z529,(R u121 (R u89 Z1265 89) 121),Z2468,Z3958⟩,⟨(R u71 Z742 71),Z1515,Z2686,Z4041⟩,⟨Z909,Z1756,Z2889,Z4153⟩⟩,⟨⟨(R u71 Z364 71),(R u7 Z1143 7),Z2250,Z3386⟩,⟨Z588,(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z2567 u34 34) u58 58) u178 178),Z3978⟩,⟨Z775,Z1563,Z2783,Z4061⟩,⟨Z961,Z1845,(R u60 (R u57 Z3002 57) 60),Z961⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1019,(R u101 Z1941 101),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z470,Z1195,Z2382,Z3689⟩,⟨(R Z651 u69 69),Z1431,Z2647,Z4002⟩,⟨Z805,Z1597,Z2811,(R u33 Z4099 33)⟩⟩,⟨⟨Z186,(R Z1074 u69 69),(R Z2058 u103 103),(R (R Z3260 u123 123) u125 125)⟩,⟨Z491,Z1220,Z2427,Z3942⟩,⟨(R u7 Z710 7),Z1502,Z2663,Z4025⟩,⟨Z894,(R Z1653 u94 94),(R Z2855 u103 103),Z4139⟩⟩,⟨⟨(R u71 Z330 71),Z1121,(R (R (R (R Z2191 u35 35) u41 41) u44 44) u171 171),(R Z3315 u124 124)⟩,⟨(R Z545 u67 67),(R u121 (R u89 Z1274 89) 121),Z2480,Z3962⟩,⟨(R u71 Z749 71),Z1519,(R Z2698 u124 124),Z4045⟩,⟨Z922,(R Z1761 u97 97),Z2895,Z4158⟩⟩,⟨⟨(R u71 Z368 71),(R u71 Z1161 71),Z2256,Z3446⟩,⟨Z594,Z1341,(R (R Z2589 u113 113) u122 122),Z3982⟩,⟨Z785,Z1568,Z2790,Z4067⟩,⟨Z970,Z1861,(R u57 Z3012 57),Z970⟩⟩⟩,⟨⟨⟨Z87,Z1023,Z2029,(R (R (R (R Z3209 u94 94) u110 110) u122 122) u125 125)⟩,⟨Z477,Z1199,Z2401,Z3756⟩,⟨Z665,(R Z1442 u124 124),Z2651,Z4009⟩,⟨(R u89 (R u65 Z845 65) 89),Z1614,(R (R Z2832 u39 39) u53 53),Z4107⟩⟩,⟨⟨Z247,Z1087,Z2117,Z3293⟩,⟨Z503,Z1224,(R Z2434 u103 103),(R u33 Z3946 33)⟩,⟨(R u7 Z722 7),Z1506,(R u60 Z2667 60),Z4029⟩,⟨Z901,Z1657,Z2862,Z4143⟩⟩,⟨⟨(R u7 Z340 7),(R Z1126 u94 94),Z2201,Z3353⟩,⟨Z557,(R u121 (R u89 Z1280 89) 121),(R Z2485 u110 110),(R u33 Z3966 33)⟩,⟨Z761,Z1554,(R (R Z2748 u113 113) u125 125),Z4050⟩,⟨(R (R Z940 u3 3) u17 17),(R (R (R Z1817 u67 67) u97 97) u103 103),Z2908,Z4164⟩⟩,⟨⟨(R u65 Z415 65),(R u71 Z1169 71),Z2264,Z3495⟩,⟨Z598,(R (R (R Z1365 u25 25) u28 28) u155 155),(R Z2593 u122 122),Z3987⟩,⟨Z791,Z1580,Z2794,Z4073⟩,⟨(R (R Z995 u28 28) u148 148),Z1868,(R u57 Z3106 57),(R (R Z995 u28 28) u148 148)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z1003,(R u101 Z1901 101),Z3166⟩,⟨(R u89 (R u65 Z430 65) 89),Z1177,(R u101 Z2317 101),Z3519⟩,⟨Z629,(R Z1392 u123 123),(R (R Z2619 u35 35) u179 179),Z3994⟩,⟨Z798,Z1585,Z2799,(R u33 Z4079 33)⟩⟩,⟨⟨(R (R Z162 u2 2) u3 3),Z1053,Z2049,(R (R Z3234 u64 64) u191 191)⟩,⟨Z482,Z1209,Z2412,Z3854⟩,⟨Z683,(R (R Z1469 u25 25) u157 157),(R u60 Z2656 60),Z4015⟩,⟨Z877,Z1638,Z2839,Z4113⟩⟩,⟨⟨Z291,(R Z1099 u150 150),(R (R (R (R Z2143 u34 34) u44 44) u58 58) u170 170),Z3304⟩,⟨Z523,Z1229,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3954⟩,⟨(R u71 Z736 71),Z1512,Z2680,Z4035⟩,⟨Z906,Z1753,(R (R Z2884 u64 64) u184 184),Z4149⟩⟩,⟨⟨(R u71 Z361 71),(R u7 Z1135 7),(R (R Z2220 u105 105) u123 123),Z3382⟩,⟨Z579,(R (R (R (R Z1311 u25 25) u28 28) u58 58) u154 154),(R (R (R Z2563 u49 49) u58 58) u178 178),Z3974⟩,⟨Z771,Z1559,Z2771,Z4058⟩,⟨Z948,(R (R (R (R Z1842 u34 34) u35 35) u44 44) u164 164),(R (R (R u57 (R (R (R Z2929 u25 25) u41 41) u49 49) 57) u58 58) u185 185),Z948⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1014,(R u101 Z1935 101),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z456,Z1187,Z2345,Z3599⟩,⟨Z641,Z1425,(R (R Z2644 u113 113) u123 123),Z3999⟩,⟨Z802,Z1592,Z2803,(R u33 Z4091 33)⟩⟩,⟨⟨Z182,Z1064,Z2055,Z3257⟩,⟨Z486,Z1215,Z2420,Z3939⟩,⟨(R (R Z703 u94 94) u110 110),(R u89 Z1490 89),Z2660,Z4019⟩,⟨(R (R Z889 u2 2) u17 17),Z1650,Z2847,Z4135⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1112,(R (R (R Z2168 u105 105) u110 110) u122 122),(R Z3311 u124 124)⟩,⟨Z538,(R u121 (R u89 Z1268 89) 121),Z2470,Z3959⟩,⟨(R u71 Z745 71),Z1516,Z2689,Z4042⟩,⟨Z910,Z1757,Z2890,Z4154⟩⟩,⟨⟨(R u71 Z365 71),(R u7 Z1146 7),Z2251,Z3388⟩,⟨Z590,(R u89 Z1317 89),Z2579,Z3979⟩,⟨Z777,Z1564,Z2784,Z4063⟩,⟨(R Z964 u67 67),Z1849,(R u60 (R u57 Z3003 57) 60),(R Z964 u67 67)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1020,(R Z1957 u110 110),(R (R (R Z3205 u110 110) u122 122) u125 125)⟩,⟨Z472,Z1196,Z2388,Z3743⟩,⟨Z652,Z1432,Z2648,(R u33 Z4003 33)⟩,⟨Z809,Z1598,Z2813,(R u33 Z4101 33)⟩⟩,⟨⟨Z187,(R Z1075 u69 69),(R Z2059 u103 103),(R Z3262 u123 123)⟩,⟨Z493,Z1221,(R Z2430 u103 103),Z3943⟩,⟨(R u7 Z713 7),Z1503,(R u60 Z2664 60),Z4026⟩,⟨Z895,(R Z1654 u94 94),(R Z2856 u103 103),Z4140⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R Z1123 u94 94),(R (R (R Z2193 u41 41) u44 44) u171 171),(R Z3316 u124 124)⟩,⟨Z546,(R u121 (R u89 Z1276 89) 121),(R Z2482 u110 110),Z3963⟩,⟨(R u71 Z751 71),Z1520,(R u101 Z2729 101),Z4046⟩,⟨Z924,Z1799,Z2896,Z4160⟩⟩,⟨⟨(R u71 Z369 71),(R u71 Z1163 71),Z2258,Z3469⟩,⟨Z595,Z1358,(R Z2590 u113 113),Z3983⟩,⟨Z787,Z1571,Z2791,Z4070⟩,⟨Z971,Z1865,(R u57 Z3013 57),Z971⟩⟩⟩,⟨⟨⟨Z141,(R (R (R Z1046 u5 5) u17 17) u53 53),Z2031,(R (R (R Z3210 u94 94) u110 110) u122 122)⟩,⟨Z478,Z1200,(R (R Z2404 u39 39) u45 45),Z3757⟩,⟨Z668,(R Z1444 u124 124),(R u60 Z2652 60),Z4010⟩,⟨(R u65 Z849 65),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2833,Z4108⟩⟩,⟨⟨(R (R (R Z269 u2 2) u5 5) u38 38),Z1089,(R (R (R (R (R Z2138 u34 34) u41 41) u44 44) u58 58) u170 170),Z3294⟩,⟨Z512,Z1225,Z2435,Z3948⟩,⟨(R u7 Z723 7),Z1507,Z2674,Z4030⟩,⟨Z902,(R Z1658 u94 94),Z2863,Z4145⟩⟩,⟨⟨(R u7 Z341 7),(R Z1127 u94 94),Z2203,Z3357⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R u89 Z1282 89),Z2486,Z3968⟩,⟨Z764,Z1555,Z2753,(R u33 Z4051 33)⟩,⟨(R (R Z943 u3 3) u17 17),Z1818,Z2909,Z4167⟩⟩,⟨⟨(R u65 Z418 65),(R u71 Z1171 71),Z2267,Z3500⟩,⟨Z599,(R (R Z1367 u25 25) u155 155),Z2594,Z3990⟩,⟨Z794,Z1581,Z2795,Z4074⟩,⟨(R (R Z996 u28 28) u148 148),Z1869,(R u57 Z3112 57),(R (R Z996 u28 28) u148 148)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z1004,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3167⟩,⟨Z440,Z1182,(R (R (R Z2325 u105 105) u110 110) u125 125),Z3522⟩,⟨Z631,Z1421,(R (R Z2641 u113 113) u123 123),Z3995⟩,⟨Z799,Z1586,Z2800,(R u33 Z4085 33)⟩⟩,⟨⟨(R (R Z163 u2 2) u3 3),Z1054,Z2051,(R (R Z3235 u64 64) u191 191)⟩,⟨Z483,Z1210,Z2414,Z3866⟩,⟨(R Z699 u94 94),(R (R Z1470 u25 25) u157 157),Z2657,Z4016⟩,⟨Z879,Z1641,Z2841,Z4132⟩⟩,⟨⟨Z293,(R Z1100 u150 150),(R (R (R Z2164 u105 105) u110 110) u122 122),Z3305⟩,⟨Z525,Z1230,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3955⟩,⟨(R u71 Z739 71),Z1513,Z2683,(R u33 Z4036 33)⟩,⟨Z907,Z1754,(R (R Z2885 u64 64) u184 184),Z4151⟩⟩,⟨⟨(R u71 Z362 71),(R u7 Z1137 7),(R Z2221 u123 123),Z3384⟩,⟨Z583,(R (R (R (R Z1312 u25 25) u28 28) u58 58) u154 154),(R (R (R (R Z2565 u34 34) u49 49) u58 58) u178 178),Z3975⟩,⟨Z772,Z1560,Z2780,Z4059⟩,⟨Z950,(R (R (R Z1843 u35 35) u44 44) u164 164),(R u60 (R u57 Z3000 57) 60),Z950⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z1017,(R u101 Z1937 101),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z459,Z1191,Z2348,Z3610⟩,⟨(R Z646 u69 69),Z1426,(R Z2645 u123 123),Z4000⟩,⟨Z803,Z1594,Z2805,(R u33 Z4093 33)⟩⟩,⟨⟨Z183,(R Z1070 u69 69),Z2056,(R (R Z3258 u123 123) u125 125)⟩,⟨Z488,Z1217,Z2421,Z3940⟩,⟨(R (R Z704 u94 94) u110 110),(R (R Z1497 u94 94) u125 125),(R u60 Z2661 60),(R u33 Z4020 33)⟩,⟨Z891,Z1651,Z2850,Z4136⟩⟩,⟨⟨(R u71 Z320 71),Z1114,(R (R Z2169 u110 110) u122 122),(R Z3312 u124 124)⟩,⟨(R Z540 u67 67),(R u121 (R u89 Z1270 89) 121),Z2478,Z3960⟩,⟨(R u71 Z746 71),Z1517,Z2692,Z4043⟩,⟨Z913,Z1758,Z2892,Z4156⟩⟩,⟨⟨(R u71 Z366 71),(R u7 Z1148 7),Z2253,Z3390⟩,⟨Z591,Z1328,Z2586,Z3980⟩,⟨Z778,Z1565,Z2786,Z4064⟩,⟨(R Z966 u67 67),Z1851,(R u57 Z3010 57),(R Z966 u67 67)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1021,Z2011,(R (R (R Z3206 u94 94) u122 122) u125 125)⟩,⟨Z473,Z1197,Z2389,Z3752⟩,⟨Z653,Z1434,(R u60 Z2649 60),Z4005⟩,⟨(R u65 Z840 65),Z1605,Z2815,Z4105⟩⟩,⟨⟨(R Z188 u67 67),Z1076,(R Z2060 u103 103),(R (R Z3263 u123 123) u125 125)⟩,⟨Z499,Z1222,(R Z2432 u103 103),Z3944⟩,⟨(R u7 Z714 7),Z1504,(R u60 Z2665 60),Z4027⟩,⟨Z897,(R Z1655 u94 94),(R Z2858 u103 103),Z4141⟩⟩,⟨⟨Z334,(R Z1124 u94 94),(R (R (R (R Z2194 u35 35) u41 41) u44 44) u171 171),Z3328⟩,⟨Z547,(R u121 (R u89 Z1277 89) 121),(R Z2483 u110 110),Z3964⟩,⟨Z754,Z1525,(R u101 Z2736 101),Z4048⟩,⟨Z926,(R (R (R Z1813 u67 67) u97 97) u103 103),Z2906,Z4161⟩⟩,⟨⟨(R u71 Z370 71),(R u71 Z1165 71),Z2260,Z3489⟩,⟨Z596,(R (R (R Z1363 u25 25) u28 28) u155 155),(R (R Z2591 u113 113) u122 122),Z3984⟩,⟨Z788,Z1572,Z2792,Z4071⟩,⟨Z976,Z1866,(R u57 Z3014 57),Z976⟩⟩⟩,⟨⟨⟨Z158,(R (R (R Z1049 u5 5) u17 17) u53 53),(R (R Z2033 u38 38) u39 39),Z3211⟩,⟨Z479,Z1202,(R (R Z2408 u39 39) u45 45),Z3823⟩,⟨Z671,(R Z1445 u124 124),Z2653,Z4011⟩,⟨(R u89 (R u65 Z851 65) 89),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2834,Z4109⟩⟩,⟨⟨Z284,Z1091,(R (R (R (R Z2139 u34 34) u41 41) u44 44) u170 170),Z3298⟩,⟨(R (R Z514 u3 3) u9 9),Z1226,Z2437,Z3951⟩,⟨(R u7 Z725 7),Z1509,Z2676,Z4032⟩,⟨Z903,Z1749,Z2875,Z4146⟩⟩,⟨⟨(R u7 Z342 7),(R Z1128 u94 94),Z2214,Z3359⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1288,(R Z2487 u110 110),Z3971⟩,⟨Z765,Z1556,Z2764,Z4053⟩,⟨Z944,(R (R (R (R Z1839 u34 34) u35 35) u44 44) u164 164),Z2910,Z944⟩⟩,⟨⟨(R u89 (R u65 Z421 65) 89),(R u71 Z1172 71),(R Z2270 u124 124),Z3501⟩,⟨(R (R (R Z621 u5 5) u9 9) u45 45),(R u89 Z1378 89),(R (R (R Z2615 u35 35) u49 49) u179 179),Z3991⟩,⟨Z795,Z1582,Z2796,Z4075⟩,⟨Z997,Z1870,(R u57 Z3118 57),Z997⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2482639 ok2482639)
