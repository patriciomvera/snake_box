import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2478241 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391859) (lf 57349) (lf 57349)) (lf 88253503491431971867082756) (lf 1794253) (lf 110016824868412175078228012)) (node (node (lf 7379382255801213173892) (lf 10200907800) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 128654538793122) (lf 1531270608053633044) (lf 141303956185305)) (node (node (lf 30238650343447) (lf 100067638165556) (lf 30238650343447) (lf 30238650343447)) (lf 135802102669463) (lf 68725987057693) (lf 3326223)) (node (node (lf 6375596055) (lf 138551887888456) (lf 6375596055) (lf 6375596055)) (lf 680003) (lf 59930162274341) (lf 3227973))) (node (node (node (lf 1089541) (lf 3473789) (lf 1089541) (lf 1089541)) (lf 25841275035683) (lf 7315496973) (lf 131407344681134)) (node (node (lf 1302663) (lf 92369446043676) (lf 1302663) (lf 1302663)) (lf 16040452267) (lf 122609976533143) (lf 141304224653533)) (node (node (lf 18143619768341) (lf 13087719478) (lf 18143619768341) (lf 18143619768341)) (lf 136901614280873) (lf 139103053717709) (lf 3178785)) (node (node (lf 18143888220177) (lf 123159530176596) (lf 18143888220177) (lf 18143888220177)) (lf 97926681079912863791333380) (lf 13208400242012121219110) (lf 3178833))) (node (node (node (lf 188423) (lf 360455) (lf 188423) (lf 188423)) (lf 127005875314855) (lf 1695943) (lf 1007667)) (node (node (lf 10805715081) (lf 138548935098396) (lf 10805715081) (lf 10805715081)) (lf 401425) (lf 136903762043033) (lf 1720439936224313406)) (node (node (lf 972878685320454294) (lf 116560715481146) (lf 972878685320454294) (lf 972878685320454294)) (lf 1024059) (lf 53332690051153) (lf 3457321)) (node (node (lf 1008894837821505680) (lf 138553766936676) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 12027736546106338197510) (lf 128108608430249) (lf 3318163))) (node (node (node (lf 40134926016521) (lf 14227767303) (lf 40134926016521) (lf 40134926016521)) (lf 101716168335525) (lf 1008921229322190992) (lf 16712130791)) (node (node (lf 46730922074131) (lf 138549740404776) (lf 46730922074131) (lf 46730922074131)) (lf 12349513892) (lf 104576584825608357357961242) (lf 3449251)) (node (node (lf 6241361941) (lf 15301640259) (lf 6241361941) (lf 6241361941)) (lf 4228341815) (lf 1859683) (lf 3473719)) (node (lf 1017906985415508131) (lf 110514274869385) (lf 16040943787) (lf 3408231)))) (node (node (node (node (lf 548883) (lf 3408249) (lf 548883) (lf 548883)) (lf 125905424130211) (lf 1794243) (lf 1957999)) (node (node (lf 86321394720901) (lf 10201096216) (lf 86321394720901) (lf 86321394720901)) (lf 90673421184014633310388236) (lf 119311307530437) (lf 1153058410315186392)) (node (node (lf 10256632915856606773254) (lf 109963242962996) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 1107989974287311014) (lf 105181121531399715726917660) (lf 3277077)) (node (node (lf 12819112095) (lf 1753295) (lf 12819112095) (lf 12819112095)) (lf 1728707) (lf 1603340847750348836) (lf 3260743))) (node (node (node (lf 4630585349) (lf 3383707) (lf 4630585349) (lf 4630585349)) (lf 56628003282983) (lf 14832738501) (lf 7449747505)) (node (node (lf 1695919) (lf 102265050841116) (lf 1695919) (lf 1695919)) (lf 1450033) (lf 9076770979996205891734) (lf 16980476124)) (node (node (lf 1261025489527685140) (lf 116560447045686) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 1116994424628740264) (lf 8265136760400524181660) (lf 3457315)) (node (node (lf 6509830173) (lf 138552693194836) (lf 6509830173) (lf 6509830173)) (lf 125908377215173) (lf 128108608413863) (lf 3375445))) (node (node (node (lf 1237127) (lf 12214255623) (lf 1237127) (lf 1237127)) (lf 6715398561535624495238) (lf 53331750395977) (lf 13651140118577370775602)) (node (node (lf 14027071633) (lf 102265856147496) (lf 14027071633) (lf 14027071633)) (lf 3557187619) (lf 136903762026697) (lf 17249009888)) (node (node (lf 1269787) (lf 126456320278586) (lf 1269787) (lf 1269787)) (lf 368669) (lf 1585320401457348640) (lf 3391789)) (node (lf 3422855203) (lf 8486466157489704943750) (lf 136904835670185) (lf 3440993))) (node (node (node (lf 79791760605864921497911300) (lf 15033171975) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 8560118009301034123428) (lf 14430150867) (lf 16577781943)) (node (node (lf 46731190542357) (lf 548908) (lf 46731190542357) (lf 46731190542357)) (lf 34638307680279) (lf 14967070931) (lf 3383707)) (node (node (lf 990879889489084556) (lf 16643981379) (lf 990879889489084556) (lf 990879889489084556)) (lf 4228309023) (lf 7181492323) (lf 3277117)) (node (lf 55528088969251) (lf 128107668906121) (lf 7315742821) (lf 3359083)))) (node (node (node (node (lf 1335429) (lf 3506553) (lf 1335429) (lf 1335429)) (lf 125905424130181) (lf 1679437) (lf 909415)) (node (node (lf 253969) (lf 13892780056) (lf 253969) (lf 253969)) (lf 4228243495) (lf 118761551708356) (lf 1153058409375531192)) (node (node (lf 118208171548823) (lf 14362771508) (lf 118208171548823) (lf 118208171548823)) (lf 1107989974220062870) (lf 139103322218715) (lf 3375385)) (node (node (lf 14966579355) (lf 15302516836) (lf 14966579355) (lf 14966579355)) (lf 55530505183301) (lf 130307497435301) (lf 3457353))) (node (node (node (lf 11074084997) (lf 3506559) (lf 11074084997) (lf 11074084997)) (lf 56628540203047) (lf 14832738445) (lf 202317522141232)) (node (node (lf 5435957261) (lf 10469629980) (lf 5435957261) (lf 5435957261)) (lf 3288703017) (lf 119311441764553) (lf 7986864223)) (node (node (lf 119307817394327) (lf 126456051843126) (lf 119307817394327) (lf 119307817394327)) (lf 105015911211163) (lf 6510338139) (lf 3211559)) (node (node (lf 6509830161) (lf 16644751480) (lf 6509830161) (lf 6509830161)) (lf 125907840311429) (lf 9076843046387410583718) (lf 3490133))) (node (node (node (lf 13745036271621) (lf 1597447) (lf 13745036271621) (lf 13745036271621)) (lf 22542605918217) (lf 6510223433) (lf 16510632146)) (node (node (lf 3422740499) (lf 11274936360) (lf 3422740499) (lf 3422740499)) (lf 3691405331) (lf 123709622395033) (lf 3227907)) (node (node (lf 120407060603027) (lf 1695811) (lf 120407060603027) (lf 120407060603027)) (lf 1564735) (lf 141302345490641) (lf 3391797)) (node (lf 6644097059) (lf 44535120453641) (lf 1925227) (lf 3539297))) (node (node (node (lf 92919001325701) (lf 15435874311) (lf 92919001325701) (lf 92919001325701)) (lf 8560118009301034107016) (lf 14430134419) (lf 25233924214)) (node (node (lf 46731190509573) (lf 1695788) (lf 46731190509573) (lf 46731190509573)) (lf 11437512784544503578662) (lf 1810525) (lf 3326217)) (node (node (lf 120957017759884) (lf 13422420040) (lf 120957017759884) (lf 120957017759884)) (lf 105015575691422) (lf 15772459235) (lf 3408193)) (node (lf 24741763391493) (lf 8560262138234951729288) (lf 59930565189677) (lf 3375473)))) (node (node (node (node (lf 1335443) (lf 3375485) (lf 1335443) (lf 1335443)) (lf 1026913085091496068) (lf 5436448781) (lf 61030076833839)) (node (node (lf 1187975) (lf 125354526933016) (lf 1187975) (lf 1187975)) (lf 12819243183) (lf 122610110881943) (lf 1007675)) (node (node (lf 6715326495144419672198) (lf 136351522422836) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 101717107875993) (lf 139103322218709) (lf 3490073)) (node (node (lf 1318945) (lf 16644694136) (lf 1318945) (lf 1318945)) (lf 55531042086981) (lf 1062975421309026468) (lf 3195211))) (node (node (node (lf 13221798021) (lf 10469212167) (lf 13221798021) (lf 13221798021)) (lf 88859811120685952352403462) (lf 647239) (lf 974931)) (node (node (lf 5436088337) (lf 123155772080156) (lf 5436088337) (lf 5436088337)) (lf 401453) (lf 136904298930391) (lf 1720442135784570974)) (node (node (lf 119309428072601) (lf 13087752250) (lf 119309428072601) (lf 119309428072601)) (lf 104466155389082) (lf 123710025195735) (lf 3326247)) (node (node (lf 88521223381137) (lf 136354475212896) (lf 88521223381137) (lf 88521223381137)) (lf 8412634141899923931268) (lf 128108608659657) (lf 3195229))) (node (node (node (lf 40133852209157) (lf 13422878792) (lf 40133852209157) (lf 40133852209157)) (lf 1333091880732508196) (lf 101553310987325458780586000) (lf 8121147447)) (node (node (lf 14161207443) (lf 123156577386536) (lf 14161207443) (lf 14161207443)) (lf 3557072917) (lf 9150593986187843141784) (lf 3293443)) (node (node (lf 981886983952621714) (lf 1753155) (lf 981886983952621714) (lf 981886983952621714)) (lf 516143) (lf 8302034753247350751392) (lf 3522869)) (node (lf 15235063971) (lf 1477220814650114056) (lf 16040960235) (lf 3457381))) (node (node (node (lf 110511187435657) (lf 16912449543) (lf 110511187435657) (lf 110511187435657)) (lf 10994520702001000833058) (lf 46734814781461) (lf 3080313)) (node (node (lf 83418980840616371454885892) (lf 15301640236) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 105015777091751) (lf 51133398294557) (lf 3211535)) (node (node (lf 6375612447) (lf 123158724870216) (lf 6375612447) (lf 6375612447)) (lf 175926021586976) (lf 15772442787) (lf 3522881)) (node (lf 55528088969221) (lf 876621) (lf 8389501005) (lf 3482023))))) (node (node (node (node (node (lf 155653) (lf 3473779) (lf 155653) (lf 155653)) (lf 88255274378863047984037892) (lf 1925325) (lf 139104127639781)) (node (node (lf 7379454313395251101828) (lf 98966247473176) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 3288703013) (lf 12544200348022960848916) (lf 141303956185273)) (node (node (lf 30238650327059) (lf 102266661453876) (lf 30238650327059) (lf 30238650327059)) (lf 105015642742935) (lf 68725718556749) (lf 3490067)) (node (node (lf 86441664369572614550798358) (lf 14227767375) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 811075) (lf 1603340847750594628) (lf 3293509))) (node (node (node (lf 872488965) (lf 3506557) (lf 872488965) (lf 872488965)) (lf 30239321546787) (lf 14027432133) (lf 131407076245678)) (node (node (lf 1433735) (lf 10469343260) (lf 1433735) (lf 1433735)) (lf 12819226791) (lf 9076798002144061571270) (lf 140754468831452)) (node (node (lf 13745439023113) (lf 109963377180726) (lf 13745439023113) (lf 13745439023113)) (lf 136901614280857) (lf 121510330736797) (lf 3211553)) (node (node (lf 2214830105) (lf 125358553464916) (lf 2214830105) (lf 2214830105)) (lf 117111747322053) (lf 13208400238163494748198) (lf 3211601))) (node (node (node (lf 319495) (lf 1105964) (lf 319495) (lf 319495)) (lf 100617059360931) (lf 1827023) (lf 811091)) (node (node (lf 11879456905) (lf 11274649640) (lf 11879456905) (lf 11879456905)) (lf 11879694480) (lf 123709622493385) (lf 141304224751841)) (node (node (lf 972878684850667656) (lf 14362820666) (lf 972878684850667656) (lf 972878684850667656)) (lf 434221) (lf 53332690051105) (lf 3506473)) (node (node (lf 1008894837821472912) (lf 136354877866086) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 127008023060679) (lf 136904835899593) (lf 3342687))) (node (node (node (lf 40134926082057) (lf 14228185172) (lf 40134926082057) (lf 40134926082057)) (lf 92919941079177) (lf 1728595) (lf 16712130775)) (node (node (lf 46731190509587) (lf 12080021548) (lf 46731190509587) (lf 46731190509587)) (lf 1482916) (lf 14967087323) (lf 3482023)) (node (node (lf 85837127537679366701088780) (lf 15302418532) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 4228341807) (lf 6913040483) (lf 3506487)) (node (lf 1351717) (lf 119310502125705) (lf 15772442795) (lf 3424615)))) (node (node (node (node (lf 9518817198302440767492) (lf 3424633) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 125906229436579) (lf 1925315) (lf 7449960551)) (node (node (lf 112710479126669) (lf 13087473688) (lf 112710479126669) (lf 112710479126669)) (lf 3288719399) (lf 121510330785989) (lf 1153058410315186360)) (node (node (lf 100615582834835) (lf 12080242740) (lf 100615582834835) (lf 100615582834835)) (lf 1107989974287310998) (lf 105181121517887267174711324) (lf 3211543)) (node (node (lf 14966595743) (lf 15033172047) (lf 14966595743) (lf 14966595743)) (lf 1859779) (lf 130307497681093) (lf 3342663))) (node (node (node (lf 4630683653) (lf 3408255) (lf 4630683653) (lf 4630683653)) (lf 56628540153895) (lf 15906480325) (lf 202317522370640)) (node (node (lf 927837191354318982) (lf 10469531676) (lf 927837191354318982) (lf 927837191354318982)) (lf 3288719401) (lf 9076798002144061472918) (lf 140754468831452)) (node (node (lf 1261021641035644936) (lf 14362787894) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 1116994424628641944) (lf 9298167940976811278492) (lf 3178789)) (node (node (lf 2214797329) (lf 15034138720) (lf 2214797329) (lf 2214797329)) (lf 117111478853765) (lf 9076870068535266394310) (lf 3391829))) (node (node (node (lf 1368199) (lf 12214919222) (lf 1368199) (lf 1368199)) (lf 8486285992611741450374) (lf 5436448841) (lf 2023651)) (node (node (lf 14027202705) (lf 11274838056) (lf 14027202705) (lf 14027202705)) (lf 3557187603) (lf 119311307448473) (lf 3162371)) (node (node (lf 87421711769747) (lf 136351925076026) (lf 87421711769747) (lf 87421711769747)) (lf 1024045) (lf 1585320401457250336) (lf 3522861)) (node (lf 6644080675) (lf 1646665) (lf 1049465172316979368) (lf 3473761))) (node (node (node (lf 84122371432581) (lf 15033491552) (lf 84122371432581) (lf 84122371432581)) (lf 8560081976655523119240) (lf 14698586323) (lf 16577650871)) (node (node (lf 29138736029701) (lf 1597484) (lf 29138736029701) (lf 29138736029701)) (lf 34638307581975) (lf 14967070875) (lf 3178761)) (node (node (lf 120957017759898) (lf 16644595832) (lf 120957017759898) (lf 120957017759898)) (lf 105015911309487) (lf 6913024035) (lf 3326269)) (node (lf 55528357404707) (lf 8560262142083443769540) (lf 8389501035) (lf 3391851)))) (node (node (node (node (lf 1597573) (lf 3539321) (lf 1597573) (lf 1597573)) (lf 125906229436549) (lf 5436448837) (lf 7449927727)) (node (node (lf 385041) (lf 116558433779736) (lf 385041) (lf 385041)) (lf 7449468967) (lf 120960574963908) (lf 1024123)) (node (node (lf 118209782161559) (lf 123157382692916) (lf 118209782161559) (lf 118209782161559)) (lf 101717107974313) (lf 139103053766869) (lf 3408153)) (node (node (lf 12819095703) (lf 15435874383) (lf 12819095703) (lf 12819095703)) (lf 55531042054213) (lf 1062977070778040516) (lf 3490121))) (node (node (node (lf 13221568645) (lf 3539327) (lf 13221568645) (lf 13221568645)) (lf 88858040197222780681601030) (lf 15906480269) (lf 202317387923504)) (node (node (lf 2214731785) (lf 13892812828) (lf 2214731785) (lf 2214731785)) (lf 26941055115281) (lf 136903762043093) (lf 7986864191)) (node (node (lf 101715094462601) (lf 136351656640566) (lf 101715094462601) (lf 101715094462601)) (lf 12752216234) (lf 6510338079) (lf 3227943)) (node (node (lf 87046200935750735069642768) (lf 16913186940) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 125908377182341) (lf 9076870068535266164902) (lf 3539285))) (node (node (node (lf 22541129293829) (lf 1105987) (lf 22541129293829) (lf 22541129293829)) (lf 26940786663433) (lf 53331750363153) (lf 2023543)) (node (node (lf 5570224147) (lf 13892911144) (lf 5570224147) (lf 5570224147)) (lf 3959840803) (lf 136904298930329) (lf 3252619)) (node (node (lf 120409073885339) (lf 1597519) (lf 120409073885339) (lf 120409073885339)) (lf 4228341815) (lf 141302345490593) (lf 3424565)) (node (lf 87650737709102135901454371) (lf 44535120437257) (lf 7449976939) (lf 3375461))) (node (node (node (lf 110511187370117) (lf 15436144742) (lf 110511187370117) (lf 110511187370117)) (lf 1400875) (lf 8043744303020015894674) (lf 25233924214)) (node (node (lf 46732801187861) (lf 14227767340) (lf 46732801187861) (lf 46732801187861)) (lf 11437512784544503578646) (lf 53332555817045) (lf 3178765)) (node (node (lf 1302559) (lf 13893173320) (lf 1302559) (lf 1302559)) (lf 516145) (lf 15369789603) (lf 3440961)) (node (lf 55528357437477) (lf 8560262142083443769480) (lf 8389501029) (lf 3408241)))) (node (node (node (node (lf 1597587) (lf 3391869) (lf 1597587) (lf 1597587)) (lf 1026919682161262724) (lf 6241755205) (lf 7449960495)) (node (node (lf 1302673) (lf 126454038577176) (lf 1302673) (lf 1302673)) (lf 16040468655) (lf 119311441649815) (lf 2072701)) (node (node (lf 7895918115861830975622) (lf 138550545711156) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 136901614297257) (lf 123709890928797) (lf 3522841)) (node (node (lf 2214846493) (lf 16912449615) (lf 2214846493) (lf 2214846493)) (lf 46734412128261) (lf 1062977070777794724) (lf 3244363))) (node (node (node (lf 882795696314450053) (lf 10470088732) (lf 882795696314450053) (lf 882795696314450053)) (lf 100616656707747) (lf 778319) (lf 974899)) (node (node (lf 5436219409) (lf 125354795368476) (lf 5436219409) (lf 5436219409)) (lf 3288670225) (lf 123709622509721) (lf 1720442135784570942)) (node (node (lf 119309428007049) (lf 109963645616186) (lf 119309428007049) (lf 119309428007049)) (lf 483381) (lf 123710025162911) (lf 3375401)) (node (node (lf 123705863938201) (lf 138553498501216) (lf 123705863938201) (lf 123705863938201)) (lf 8412670172895966150788) (lf 128108608659625) (lf 3277149))) (node (node (node (lf 40134925950981) (lf 1695751) (lf 40134925950981) (lf 40134925950981)) (lf 1333088032240467976) (lf 123709085556937) (lf 974951)) (node (node (lf 14161240211) (lf 125355600674856) (lf 14161240211) (lf 14161240211)) (lf 1387137825643986964) (lf 1794139) (lf 3326211)) (node (node (lf 1286173) (lf 1753283) (lf 1286173) (lf 1286173)) (lf 516127) (lf 9445746397716005191840) (lf 3359031)) (node (lf 11476983971) (lf 1477224663142154248) (lf 15906726115) (lf 3506533))) (node (node (node (lf 110512261177481) (lf 16912539772) (lf 110512261177481) (lf 110512261177481)) (lf 102816082649251) (lf 51132995510293) (lf 141303956300009)) (node (node (lf 1237015) (lf 15435874348) (lf 1237015) (lf 1237015)) (lf 105015777091735) (lf 53332555767885) (lf 3244303)) (node (node (lf 2080595991) (lf 125357748158536) (lf 2080595991) (lf 2080595991)) (lf 1597507) (lf 8634112179769926238370) (lf 3547567)) (node (lf 55528894341157) (lf 876635) (lf 8389500973) (lf 3506545))))) (node (node (node (node (node (lf 286725) (lf 3252619) (lf 286725) (lf 286725)) (lf 88255274414894044026257412) (lf 1794255) (lf 139104127590605)) (node (node (lf 1155085) (lf 100065759117336) (lf 1155085) (lf 1155085)) (lf 7315267629) (lf 1531274456545656852) (lf 141303956054201)) (node (node (lf 84022336846697872777953286) (lf 12080144436) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 135802505322647) (lf 51132995575837) (lf 3178773)) (node (node (lf 10805829787) (lf 14228774996) (lf 10805829787) (lf 10805829787)) (lf 1614019) (lf 1603340847750594596) (lf 3211591))) (node (node (node (lf 1409359877) (lf 3539325) (lf 1409359877) (lf 1409359877)) (lf 56627600613411) (lf 14832771277) (lf 7449976913)) (node (node (lf 1433759) (lf 98966515908636) (lf 1433759) (lf 1433759)) (lf 16040452263) (lf 8191327264458147414166) (lf 17181941996)) (node (node (lf 18143619768329) (lf 12214460470) (lf 18143619768329) (lf 18143619768329)) (lf 136901614182553) (lf 139103053717661) (lf 3244321)) (node (node (lf 53328528777241) (lf 126458065109076) (lf 53328528777241) (lf 53328528777241)) (lf 125907840344261) (lf 13208400242012120989734) (lf 3244369))) (node (node (node (lf 581639) (lf 12080021511) (lf 581639) (lf 581639)) (lf 127005875298467) (lf 1958095) (lf 811059)) (node (node (lf 14026940553) (lf 98967321215016) (lf 14026940553) (lf 14026940553)) (lf 3691421747) (lf 136904298930389) (lf 17249042680)) (node (node (lf 7969822190145161576584) (lf 123157785346106) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 434205) (lf 53332689952801) (lf 3522857)) (node (node (lf 1335331) (lf 138553901154406) (lf 1335331) (lf 1335331)) (lf 7896134315035445444742) (lf 136904835899561) (lf 3375457))) (node (node (node (lf 79790579942186610048679940) (lf 1753095) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 128104447402121) (lf 6107603027) (lf 16712130743)) (node (node (lf 46732801122323) (lf 12214255660) (lf 46732801122323) (lf 46732801122323)) (lf 12349513892) (lf 14832853203) (lf 3514795)) (node (node (lf 88521223397517) (lf 15435874371) (lf 88521223397517) (lf 88521223397517)) (lf 4228341791) (lf 7181475939) (lf 3522871)) (node (lf 24741763391523) (lf 128106595147913) (lf 1071986469458690218) (lf 3457383)))) (node (node (node (node (lf 1106053) (lf 3449251) (lf 1106053) (lf 1106053)) (lf 99517145063557) (lf 1925339) (lf 909419)) (node (node (lf 112710479093893) (lf 109961363914776) (lf 112710479093893) (lf 112710479093893)) (lf 4228259887) (lf 990910679573217476) (lf 1153058410315055288)) (node (node (lf 118207768879251) (lf 13893009460) (lf 118207768879251) (lf 118207768879251)) (lf 1107986675685179542) (lf 105181121531399715324264476) (lf 3227927)) (node (node (lf 10671579287) (lf 15034081376) (lf 10671579287) (lf 10671579287)) (lf 1613893) (lf 130307766132901) (lf 3408201))) (node (node (node (lf 4630814725) (lf 3441023) (lf 4630814725) (lf 4630814725)) (lf 30239724199971) (lf 13758931085) (lf 202317522370608)) (node (node (lf 1187857) (lf 13087506460) (lf 1187857) (lf 1187857)) (lf 3288719401) (lf 9076798001593970114710) (lf 8255299679)) (node (node (lf 1261025489527685128) (lf 123157516910646) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 1116994424494424216) (lf 9298154428528259072156) (lf 3195173)) (node (node (lf 53328528744465) (lf 15302574180) (lf 53328528744465) (lf 53328528744465)) (lf 125907571875973) (lf 9076870068535266394278) (lf 3424597))) (node (node (node (lf 1630343) (lf 12482723847) (lf 1630343) (lf 1630343)) (lf 8486322024707295297670) (lf 6510223437) (lf 2023635)) (node (node (lf 1204243) (lf 13087604776) (lf 1204243) (lf 1204243)) (lf 3959873587) (lf 136903762026649) (lf 3187075)) (node (node (lf 102815008792731) (lf 138550948364346) (lf 102815008792731) (lf 102815008792731)) (lf 1024029) (lf 1585320401323032608) (lf 3457327)) (node (lf 2886000675) (lf 44535120453701) (lf 1117020816129196200) (lf 3490145))) (node (node (node (lf 92918464454789) (lf 15301640199) (lf 92918464454789) (lf 92918464454789)) (lf 8560118005452542083208) (lf 14295916691) (lf 1117028512710705334)) (node (node (lf 46730922074117) (lf 13422362668) (lf 46730922074117) (lf 46730922074117)) (lf 65424633159703) (lf 14698569883) (lf 3211529)) (node (node (lf 990879889489084556) (lf 16912449603) (lf 990879889489084556) (lf 990879889489084556)) (lf 105015911309471) (lf 7181459491) (lf 3350935)) (node (lf 55528894275619) (lf 7969930299079227113608) (lf 7315742765) (lf 3178861)))) (node (node (node (node (lf 1204359) (lf 3187075) (lf 1204359) (lf 1204359)) (lf 810740302977712260) (lf 6241787981) (lf 909359)) (node (node (lf 385055) (lf 14362542104) (lf 385055) (lf 385055)) (lf 7449600047) (lf 120960776315076) (lf 1007723)) (node (node (lf 118209782145171) (lf 125356405981236) (lf 118209782145171) (lf 118209782145171)) (lf 101717107974297) (lf 121510733455517) (lf 3424537)) (node (node (lf 14966579351) (lf 15436734566) (lf 14966579351) (lf 14966579351)) (lf 46734143692805) (lf 1062977070778040484) (lf 3539273))) (node (node (node (lf 11074117765) (lf 10200743943) (lf 11074117765) (lf 11074117765)) (lf 88859811084653856798556166) (lf 1695823) (lf 1007735)) (node (node (lf 3288473609) (lf 116558702215196) (lf 3288473609) (lf 3288473609)) (lf 3288703017) (lf 119311441764505) (lf 7986733119)) (node (node (lf 119307280507017) (lf 138550679928886) (lf 119307280507017) (lf 119307280507017)) (lf 12752216218) (lf 6376087583) (lf 3260711)) (node (node (lf 88521357631641) (lf 125359358771296) (lf 88521357631641) (lf 88521357631641)) (lf 8412670172896167502018) (lf 9076870067985174806694) (lf 3359067))) (node (node (node (lf 40133315338245) (lf 1597575) (lf 40133315338245) (lf 40133315338245)) (lf 26940786647049) (lf 5436416017) (lf 991351)) (node (node (lf 82814444134824463330082835) (lf 116559507521576) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1482805) (lf 136903761928345) (lf 3260675)) (node (node (lf 120409073868947) (lf 14227767363) (lf 120409073868947) (lf 120409073868947)) (lf 516155) (lf 141302345474265) (lf 3473717)) (node (lf 11208532131) (lf 1477224663142154308) (lf 7315742763) (lf 3391845))) (node (node (node (lf 110512261111941) (lf 16643981319) (lf 110512261111941) (lf 110512261111941)) (lf 25841543503907) (lf 1744981) (lf 25233924214)) (node (node (lf 46732801122309) (lf 1753132) (lf 46732801122309) (lf 46732801122309)) (lf 11437512780695877238806) (lf 53332555816989) (lf 3326221)) (node (node (lf 2214846487) (lf 116561655005256) (lf 2214846487) (lf 2214846487)) (lf 516129) (lf 15772475619) (lf 3473729)) (node (lf 29139809902597) (lf 8560262142083443753096) (lf 7315693645) (lf 3441009)))) (node (node (node (node (lf 1597603) (lf 3416479) (lf 1597603) (lf 1597603)) (lf 1026919682362613892) (lf 7315497029) (lf 7449927727)) (node (node (lf 1433745) (lf 136349643374616) (lf 1433745) (lf 1433745)) (lf 11745452199) (lf 135804250415255) (lf 8389501021)) (node (node (lf 7896026205551489900678) (lf 102266795671606) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 136901614297241) (lf 139103322218701) (lf 3522845)) (node (node (lf 2214846489) (lf 16913129596) (lf 2214846489) (lf 2214846489)) (lf 55531042021381) (lf 1892455) (lf 3260747))) (node (node (node (lf 1105927) (lf 11274616839) (lf 1105927) (lf 1105927)) (lf 127004935774371) (lf 909391) (lf 1007715)) (node (node (lf 9731940489) (lf 126454307012636) (lf 9731940489) (lf 9731940489)) (lf 401449) (lf 136903762043081) (lf 1720442135784439870)) (node (node (lf 828750302635278472) (lf 12482895930) (lf 828750302635278472) (lf 828750302635278472)) (lf 483373) (lf 1008928926708908190) (lf 3408169)) (node (node (lf 123705863938193) (lf 126459138850916) (lf 123705863938193) (lf 123705863938193)) (lf 1630279) (lf 136904835915977) (lf 3211615))) (node (node (node (lf 22541666230281) (lf 1105999) (lf 22541666230281) (lf 22541666230281)) (lf 1333091880732508168) (lf 123709085524113) (lf 974903)) (node (node (lf 115459056910483) (lf 126455112319016) (lf 115459056910483) (lf 115459056910483)) (lf 12349513892) (lf 6376104027) (lf 3350935)) (node (node (lf 2214830101) (lf 15033172035) (lf 2214830101) (lf 2214830101)) (lf 34638576148527) (lf 9445746397716005126304) (lf 3408183)) (node (lf 15235080355) (lf 1477224663142137864) (lf 15906726059) (lf 3539301))) (node (node (node (lf 110512261243017) (lf 85772107743256) (lf 110512261243017) (lf 110512261243017)) (lf 129205167055019) (lf 1531274456545771588) (lf 141303956299993)) (node (node (lf 17044108140563) (lf 16643981356) (lf 17044108140563) (lf 17044108140563)) (lf 135802505339063) (lf 68725987057749) (lf 3260687)) (node (node (lf 6375596059) (lf 126457259802696) (lf 6375596059) (lf 6375596059)) (lf 565315) (lf 1876069) (lf 3178821)) (node (lf 55528357404677) (lf 12175328519692063703106) (lf 7315497005) (lf 3539313))))) (node (node (node (node (node (lf 286739) (lf 3375481) (lf 286739) (lf 286739)) (lf 99517145063587) (lf 1925327) (lf 130307833233612)) (node (node (lf 9887797112474236461060) (lf 102264782405656) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 7315234853) (lf 121510599237843) (lf 136904835801273)) (node (node (lf 10256524826167014998022) (lf 13087703092) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 855785096552431766) (lf 105180088500219139439820828) (lf 3195157)) (node (node (lf 10805829783) (lf 1753167) (lf 10805829783) (lf 10805829783)) (lf 1630403) (lf 1603336999258325028) (lf 3227975))) (node (node (node (lf 2483101701) (lf 3359103) (lf 2483101701) (lf 2483101701)) (lf 30239724216359) (lf 15906513101) (lf 7449976881)) (node (node (lf 1695903) (lf 100066027552796) (lf 1695903) (lf 1695903)) (lf 16040583343) (lf 9076798002144061571222) (lf 17181941980)) (node (node (lf 18143619751945) (lf 13893025846) (lf 18143619751945) (lf 18143619751945)) (lf 833265998702641304) (lf 139103053652125) (lf 3326241)) (node (node (lf 2214830097) (lf 136353669906516) (lf 2214830097) (lf 2214830097)) (lf 112713432342661) (lf 128108608643271) (lf 3342673))) (node (node (node (lf 1122439) (lf 12080701492) (lf 1122439) (lf 1122439)) (lf 127005875364007) (lf 1712209) (lf 679987)) (node (node (lf 11879587985) (lf 100066832859176) (lf 11879587985) (lf 11879587985)) (lf 3959857203) (lf 123709622493337) (lf 17249042656)) (node (node (lf 972878685320454280) (lf 125356808634426) (lf 972878685320454280) (lf 972878685320454280)) (lf 1024053) (lf 1585320401457348688) (lf 3195179)) (node (node (lf 2617548835) (lf 138555109113976) (lf 2617548835) (lf 2617548835)) (lf 8486430125394151096454) (lf 128108474212521) (lf 3408225))) (node (node (node (lf 79791760533807327459983364) (lf 1753223) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 6789194545579406164104) (lf 5704933395) (lf 16577781975)) (node (node (lf 29139004497941) (lf 12482723884) (lf 29139004497941) (lf 29139004497941)) (lf 1499191) (lf 14832853147) (lf 3547567)) (node (node (lf 87971467575436) (lf 15436636262) (lf 87971467575436) (lf 87971467575436)) (lf 4228309039) (lf 6778806307) (lf 3195197)) (node (lf 29139809902627) (lf 119310502109321) (lf 1941613) (lf 3539303)))) (node (node (node (node (lf 1204357) (lf 3473785) (lf 1204357) (lf 1204357)) (lf 125906229469349) (lf 1053962173398220994) (lf 7449960495)) (node (node (lf 112159850864772) (lf 10201194520) (lf 112159850864772) (lf 112159850864772)) (lf 7449485359) (lf 120960776315090) (lf 1121531562716496056)) (node (node (lf 100615985504407) (lf 116560312827956) (lf 100615985504407) (lf 100615985504407)) (lf 9076653869361651826838) (lf 123709890978005) (lf 3277079)) (node (node (lf 12819095707) (lf 15301640271) (lf 12819095707) (lf 12819095707)) (lf 46734412161093) (lf 128108474179749) (lf 3424585))) (node (node (node (lf 9463472261) (lf 3473791) (lf 9463472261) (lf 9463472261)) (lf 56628540137507) (lf 15906611405) (lf 1657385143260282928)) (node (node (lf 1140957193) (lf 109961632350236) (lf 1140957193) (lf 1140957193)) (lf 401455) (lf 123709622509781) (lf 8255168575)) (node (node (lf 1261025489527668744) (lf 125356540198966) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 1531963) (lf 1826911) (lf 3309861)) (node (node (lf 6509830169) (lf 15436791910) (lf 6509830169) (lf 6509830169)) (lf 125908377247941) (lf 8781695141208057757862) (lf 3473749))) (node (node (node (lf 1122313) (lf 12483354682) (lf 1122313) (lf 1122313)) (lf 1384489) (lf 53331750395921) (lf 1859795)) (node (node (lf 1543675923) (lf 109962437656616) (lf 1543675923) (lf 1543675923)) (lf 3691405347) (lf 136904298930377) (lf 3195139)) (node (node (lf 102814874558611) (lf 13422362691) (lf 102814874558611) (lf 102814874558611)) (lf 11658900732827557789724) (lf 141302345490653) (lf 3375413)) (node (lf 3422871587) (lf 40136939708425) (lf 1117020815994978472) (lf 3514795))) (node (node (node (lf 110510650499205) (lf 15301927012) (lf 110510650499205) (lf 110510650499205)) (lf 8560118009301034123400) (lf 14698602707) (lf 2039929)) (node (node (lf 46732801155093) (lf 647212) (lf 46732801155093) (lf 46732801155093)) (lf 11437260579116744491030) (lf 999920078253867162) (lf 3227913)) (node (node (lf 120956816408716) (lf 16913031292) (lf 120956816408716) (lf 120956816408716)) (lf 105015844126878) (lf 15504023779) (lf 3375425)) (node (lf 29140078370853) (lf 8560226109437932765320) (lf 68726792478821) (lf 3285391)))) (node (node (node (node (lf 1335431) (lf 3219847) (lf 1335431) (lf 1335431)) (lf 1026919682362613922) (lf 7315529805) (lf 7449960551)) (node (node (lf 9961593105864873607174) (lf 123155503644696) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 91277957943850287122169894) (lf 119311441748167) (lf 1007707)) (node (node (lf 118209782210711) (lf 126455917625396) (lf 118209782210711) (lf 118209782210711)) (lf 136901614297269) (lf 139103053766813) (lf 3473689)) (node (node (lf 14966841503) (lf 16643981391) (lf 14966841503) (lf 14966841503)) (lf 55530236715013) (lf 1044961022799544484) (lf 3162443))) (node (node (node (lf 13221601413) (lf 10201653272) (lf 13221601413) (lf 13221601413)) (lf 88859811120685952419553286) (lf 663631) (lf 974947)) (node (node (lf 5435957257) (lf 14362574876) (lf 5435957257) (lf 5435957257)) (lf 3288702993) (lf 123709622509769) (lf 7449862207)) (node (node (lf 119309428007063) (lf 12482797626) (lf 119309428007063) (lf 119309428007063)) (lf 12550750362) (lf 12913153249393756454942) (lf 3309863)) (node (node (lf 123705863954589) (lf 126458870415456) (lf 123705863954589) (lf 123705863954589)) (lf 7822338331541218279556) (lf 136904835916005) (lf 3440987))) (node (node (node (lf 22541666164741) (lf 13422362631) (lf 22541666164741) (lf 22541666164741)) (lf 10920688686960707141640) (lf 6510223377) (lf 8121147495)) (node (node (lf 10403111059) (lf 14362673192) (lf 10403111059) (lf 10403111059)) (lf 3557187621) (lf 9150593986187843240136) (lf 3285391)) (node (node (lf 981871590655615122) (lf 14228676692) (lf 981871590655615122) (lf 981871590655615122)) (lf 516151) (lf 141302345441441) (lf 3506485)) (node (lf 11476967587) (lf 12101424440460528091144) (lf 109412288176133265261609002) (lf 3424613))) (node (node (node (lf 92919001391241) (lf 16644104312) (lf 92919001391241) (lf 92919001391241)) (lf 58826892337187) (lf 51132995624981) (lf 25233924214)) (node (node (lf 83417800140907063963435012) (lf 15033172012) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 11437512784544503480342) (lf 68725718605909) (lf 3162383)) (node (node (lf 4228128799) (lf 14362935368) (lf 4228128799) (lf 4228128799)) (lf 4228259873) (lf 15504007331) (lf 3506497)) (node (lf 55528894308389) (lf 745549) (lf 7315693613) (lf 3457393)))) (node (node (node (node (lf 873787397950718084) (lf 3441021) (lf 873787397950718084) (lf 873787397950718084)) (lf 1368103) (lf 7315628109) (lf 131407411994799)) (node (node (lf 1695889) (lf 138548666662936) (lf 1695889) (lf 1695889)) (lf 12819226795) (lf 118211661586583) (lf 1711436586065690716)) (node (node (lf 1253401) (lf 12214362166) (lf 1253401) (lf 1253401)) (lf 101716973658265) (lf 139103322218653) (lf 3359007)) (node (node (lf 6509830175) (lf 14363033684) (lf 6509830175) (lf 6509830175)) (lf 97926090784102505085681668) (lf 13208400242012121219142) (lf 3342667))) (node (node (node (lf 73735) (lf 11275395112) (lf 73735) (lf 73735)) (lf 100617059377319) (lf 1712335) (lf 1007699)) (node (node (lf 10805715085) (lf 136349911810076) (lf 10805715085) (lf 10805715085)) (lf 3288670225) (lf 119311441666201) (lf 1720442135247568958)) (node (node (lf 972865490711134344) (lf 13893058618) (lf 972865490711134344) (lf 972865490711134344)) (lf 483357) (lf 1843297) (lf 3424553)) (node (node (lf 123705863905425) (lf 136354743648356) (lf 123705863905425) (lf 123705863905425)) (lf 12027628456416746422278) (lf 136904835915945) (lf 3277151))) (node (node (node (lf 40133852274697) (lf 1695879) (lf 40133852274697) (lf 40133852274697)) (lf 1333091880732491784) (lf 1008921229322191048) (lf 7986798647)) (node (node (lf 29138736029715) (lf 136350717116456) (lf 29138736029715) (lf 29138736029715)) (lf 1507509) (lf 6241869851) (lf 3416479)) (node (node (lf 6241394717) (lf 15033983072) (lf 6241394717) (lf 6241394717)) (lf 34638576148511) (lf 9445746397715736690848) (lf 3424567)) (node (lf 15235113123) (lf 128106595147973) (lf 16040943843) (lf 3359079))) (node (node (node (lf 6198790635083801870468) (lf 92369177608216) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 129205167022243) (lf 1531274456545771540) (lf 141303956299961)) (node (node (lf 30238247673875) (lf 16912449580) (lf 30238247673875) (lf 30238247673875)) (lf 101717107859607) (lf 53332555767837) (lf 3293455)) (node (node (lf 4228112407) (lf 136352864600136) (lf 4228112407) (lf 4228112407)) (lf 581699) (lf 59930162520101) (lf 3195205)) (node (lf 55528894275589) (lf 1695949) (lf 59930162339885) (lf 3359091))))))
set_option maxRecDepth 524288 in
private def p2478241 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x44c1864b1b8ade199c1e185b90b612bfe33085bd15fd2c6632f822b05e10bd6020804305e92c5e1158258962308ac12d421d8a262c4210bc2170022087258ac4e702ad2c4e2e2821104d92c462358492961f15bc1d485b90b2d2c3629c846f09452c2e235848c8f2f15c42c946cd8d9a1e5c1fe4b098ac61612583c8170d9d2c1616084570c652c0e1e485c107892c062ec8621054e0a841994aff87862a7457ec64f0b612bde32e83570c222742572c0b501660de2360c19109d614f235fc6c10c6a1afa3d6c63b0c821af214dc6550ce90156152829b04dd014e40687ac80a319741b082f280030084029800115ee0154028887f016a02cc57e82e305be0c54463865913fa20fc466835106a62324199833503ae2b9257ec05300022bee4508af98692230a57bc00100a6041657988c480ab014c000804f01f601544678051020a21fa57ac34711c10416579810511892bce1a188c295e30ea42c94aef8c2218aa576c66b06152abe1e184ac953f0d2c440400180a2000405980b5155e22743d8888305be0c4c54f888495d7083c1714ae98ae61652573ca750c651e663cc83fc955f2aac534c8830f630d0c440475b93761ba61a588f6800329c402a800112120d0c476400195be29a407d80b5016602b401380250052013c3d88ae714d22b7c010804f0052009401380ad016602d407d87b10002240c0a183191202196409f8907108e24340da8ab90156053c00f827b155d00065348adf009e00a40128027015a02cc05a80fb0f62014c02880930122050c18c89010cb20b341a983790ede1ba43ad800105e12b9e25f891094cf1b2435347b186861ec418c8a6711c92b960a7801e95c71494570c469091d1ec63d88143097e219a3d8c33b028612fc4a187b115b227644c480aa93b305341b683348f6327643d587b10dbe1b94404875705b618ec33a49d9897e2b3c240892b0c72276236ec6dd0f3d2b7e55d8add914a2b6e1a188a2958b061455c4abb868a2a5a557caaf06652ae619a833703122aea534ca7101f601540278a6912fe0c94562814294d303ec05a80b3004e00940278a6915720c644998a6712312ae602780fb15712b6611f836b060d2b5e4848ad5868a22ba534c32514d12b4e1a588e095a3193c2474acf899612fc4cf4acd8cb219d2565c3430676239a564ca251031294e13781d504e11f7e52987de958f08fc0554ac5898225da561ca050901299e162835705b6299c1bc4ac1868e227a55fc6650d1d2af61a1834711fd2aee14f80aa957300140a14ab7841209b255ac34311f92a560268a94956715bc2c949d98ce627645434ab18dbe202433a4aaf86a227f2556c34911011a8e21584290d452aae19082de9553083c16e4aa789a61a4253cca7907e20fcc1d284608f131fbc3c44aa58cae2a6a551c6e3101d2a861a488f6953f19641ab89fc953b0f0c33384a895372a1454cc9db0ce52a5e1a488e2952b1a3c549c6610cc60f22544ca8908452a465388908951f0d244764a8d8752165a545c23b06192a261f983f107461182543c2c505b52a162b185869507007c540c385070e0fc23ecc7d90ff21eba53fc29914fb06240554a7b8dc61d5253cc43f08820fca38ec6e70e39276e4ed87d494ef18cc2c48a758fe629ce40e87d494e30c7c16f42ed840e0b72082c8df020a29a2175c46b091d000600082ed05d627f2211c3f307e2108c1dd46e18a9a1b843e44a6f8c9e1242536c9e906f129ae370880b0ce527f61bc877993fa1de23a4c81d0e9129a626a814294cf275c3b84747902e1d1a4abc957003d2996192831f12311a46361869094c7218c4c280aa94c311b406e47d7901a1f5a49cc939109e007a082c323063e237a002c4d5097e26c2000c0050006000408282330e1e1cd63f7873494bf0c5c332868c94bb19842db868894b728943e24a5993d61cea52bc19102ad295633184b30d19294e41487f094a30d8435e4a4f825229363ad88290e21292e04b83fd0df2292640b87988a5710342954a4786120c340c9811a948b11a4521c38d0921290632784890b2d28fe28d848e947b14943534a3b8a32123a51cc6610b6e1a2a51bc7770f9b1f3c3e64a35899a1a3a519c81b103a1f1a518c469095128be4fc87f2945b18b435c8a2b944a1fc2505c379104f282c41347e3901a1f8a3b2c6e70ec928a62e28594944f13fc0d48548944b20a44134a23857a0de2510c7e3101a20b250fc80d101528762b785bb0b59286e4f788069433063406b8118942f18443164a158a4a1aa2509c82d0ebf20343af4a1184820c242d885b30aea0a9c3104a0f88d61942506c1af06f1282e414876e8eb31b9c3ac4a0988d2128a503c751103a1c4a502c9fb0ead280e236848e8fff1ffc3244a01812e01a437b88150dd527fe3c58701812e1b7438049fd8cee1b9c40949fb8dca1ec24fcc81d103527de266868c93eb27ac40349f386421a2a4f8c7d313df20a43ef49ed8ede27ae414875a93d3202c4f3c80d0ee51b4e00580970d9e205c37c46d180161b4c36849e58ff21f624f1c6e70ef1278640e87aa93bf002c1fe86d1100a1e6a3a9c6e10ea5277640d89db903a20224ecc80913af20743a849d5837a06dc05549d39276251c4a0839308f9102e205801e93a308ac4e7c5a10c8a0bc24e6c2310c2616824e5c3a9091927264a5833d11f9) (ReplayFast.packedGroup 6 0x1fda3f7c8770fdd1fae42587ea8fd3211c3f4480d90c6255a3f2c8670fc91f3e43987ce8f8320ec3e047b990de1ee23dbc83f0f6d1ed642187b4900b1104581440f90be103a3ccc85d0f311db601e876c870f01341c3437b90a60dea401c2a7151120062208a92879311041e443c588820f121e3c441078d0f0621c83c0877f10e41df43c186fe0f021dfc37f077d103e42a840e803b007420740138026103a00dc01b081d007e4af801e8ff325bc00f47f79116007a3f7c96b003d1fae490801e8fd3241c00f47e592b6007a3e7c967003d1f06456801e8f73258c00f47b7919a007a3dac8eb003d1e664a9801e8edb214400f44098812007a1c3c387003d0dee1bd801e87130e2400f4385870a007a1c5c38b003d1b6e3b686da8ed71db43b547398eda1ce2393c76d0e4d1bd63b686f48de31db437840978f82025a005c7c100151e0e3e087828dab1fbc36a4733900a1cca386c8050e191e1e40287868f27205c3cc46cf902e1b3a3bfc8170f711dee40b877e8ecf205c3b34707902e1c1a37bc8150ded1d163bd87448e971dec3a5478f901a1e3a381c81d0e051bfe40e86fe81ab1f3c06a47918f9e1e4a14bc7f9052d074e3fc81d28e9b1fe43fb47298ff21f9238fc7f90f21175e41485d68df720a437d41839052060a324c8030c911c0e40086488baf1fa42eb46ff8fd6175a270c7b709c11bee3da84e0852f1d3414b41d38e52074a0c1c71f0305035638180d4812f1bfc04b46f78dee025a36cc6fb012d002e36c800a8dab1b5400546db8db6002a544c5d90c412a065408a8894230c4c5084ac786322b1a5b0c04116c115ae1c1856a960311145804ac5814e2b12211ca810845280601f8a00952b0e1c54a49cd8cbe27325c4c66317112dbe2358b6e95ff12f457f4b03870e2c0a028c2cd00a108e602182388467010c1194235808608d211bc043046d0e861be83a08a6f10ec29b439f86fa0e7a034c03f00d1019e01f806680cb00fc03243c1808a0f021dfc045077d116621b84588213010408441078082041a5dcc43f17712a4e1c38a92876f0e141db4083808e020a03fc04700fd0206023808088c310fc230445f887e117a08dc049023504660248118823b012408e424b8096092a124c04b04910936025824c8a7b110c29e4473871211ca1dac38507690ee61c283b88c4311143104623888a188a2bdc38b0af50f261c383c8878b0e1c1e243c7870e0f1a5ccc2a117311b0622186c09433012450c4be38c222f862b185a097bf199c1e185aa97bb1c3c37ec6fd012d2c1e0058b070e152f6e1e18942949314dc1fec3fd14921ef2367c6cf00152f661c983d8903713f440d4a7f901e27942c440c7818e29fa40dc81b0d3d1ffe41487fe97af193c2d64bd597262f4e512880697a319ac08b830a979f044c2524bcd85b22d1c0a34bcb81562f26024804b060d2e7649f8b9c970b193c2f249dd8d260a6c4ee869e8ea303bc3a8881d101219d431d8639170a0b6a5e3c47908f91b761fe86dd0e4d1c863908096978b15bc33385b4978718242da47218dee205439044ab8c222522252c4a50c9a12aa396c731102e1cb25e0c667078612aa5dfc6cd0ef92ef6027813e9777087c1158b1b11f51bf63f786fc977310942304bb783ee23e25dac2c516312ece273833487770e141dd44798c8611e42c34bb1821a129a5d7c445088216ca563c30b0612043c5634bad821604f25d5c6090d752ea627284e309452e9e1c683ea974b07ec0f788da9747012c02685b2974318fc23e4b9f8ade16aa5cec84f01552e6e07d852f094d2e662f08280972f08442ca4b95829e05aa5c9c6930d791b2e40a86cb00151e06402878097230a2c1784b8f8c62202e405880d0fe91bbe40286ee971b13542e4807d07e92e2e25484ab08de14f25c4c4b9094d2e1e4f7873a970b281423f4b838926125423484d88f3f1e7c1fe4b8186421a3a5bfc6c70d192df60fb825e96f70a0419c4b798ac62c5c5a7858496ef179c3544b7589622b8a5b9c525091d2dc623484b1091d2dbe28984ee96db146c5b5c4c309292ac622983da94fb0c3418582a314f9206e558881a96d3193c2da46e188a219e4370880a96cf03bc0974b6589aa172403e83f08c17182c4ef456b8ad215ac4ef471b87e616cc027871a96c718fc23f4b61820203fc3694b4d83ee2a1a3d5c39316991d463a887ab14f70b6c323847e8e8329ec3a04b5f89721a3238dc21f04b91c5640687148dcf1b9c38d46f98df2025a5aec5630b3d2d6e2de868895472a8c3a046e38dc61d025acc0970f42205437b4b5784820c2239fc80d0e7d1c6651b854c8dcb1c6412e86e50e85279e12f837913ce1cfa5aac451035e0f741bc87d993ce1e3a3eac4510a991b7e3ea86df101219dc31b86390b0e1f642404b53822a0c323cdc79b07f91f563d587d516852d463a087f90e2d2d3e539873c969b158c2c14b4b822612a25a4c3930b112d1e027825e968b06bc09440f381e613fc5a04b438b0e190c2404b418726121259fc11306152cf61c684849677133c59cc5c30d112cde031812e966b0c74599c4d30d192cc6089831906152cbe0778480965b195c33b4b2b886605c2594c23b061107c60f8825e8f3b1eec36bc3fd0dae1e721aec22706ba0bc2593c67902522c964088b238f9e1c62590c9e70e292c7e22883da963b)) (q (ReplayFast.packedGroup 6 0xfc0954c87990e12a2650c6090b55327e3b78a250d7d32763088bfc993714cc0844c9986b20d6c36c4c9794e61e3238dc71b0d4d31863a28c60992b18143018c3c992717d43194c3d921a30f2648c1f30b093186630825e991f06bc0d188b8991b249c00e801300361faa60fc2bd035e307c1bc4c8b8cc630c238dc8430e362474631890297fb114431887fd0fea1fec3738bfc8e37210c38d4c8994ea18b2643c1170a7a128a635cc6b0c6131a63e687fa982b03a427f847e8e371b0c63482bd0e3619843328931125a06bc1aa8a0b18451c6e634871b18293216151824a98ff15bc2db85948e371c6c413cc6312211c6e38d8826984b078c63e482798c6209a611c69918b530262e184bd0d1d209e15e89170cb6184434c83550d76209c611471b857a1b0c6048c7f190e307c61285bd0e3531fe0f18c7d1225307e3bb87cd0ee61e3c38a8c1e8e370af43618c5f097a0f0c18b8913035e0d541bc87730eea1cfc3a6871a984b078c63e8908981330243618c8918fe1a0c2de8c2498ff321463f4c89857a018c12f86e30eea321e1aa8c238d860de40d78913062e308a642c2bd18be12f41e18317122624540d7835506f21dc43b98a730e7e31e263fc2bd121225e418b81af06aa1a3c1bc87730e7e096410f830d0612045c24d836f054e16ba604c6c30ade16dc6418c7f1812078c2cb838d18fa244c1aa8c2c990716dc2b78c5f097a0f0c58d85ab00960bfc1238245153a1884238840b0bb232061d6859298ff318c4844c7d862e0b72604c2bd0d86018c12f86e30eea0d546044c15857a1b0c49681af0d320d541bc876f0ee61dd43bb8a250e2a1cfc3c7874d0f9a316c60a8931124624ac2de84bd07861c6e5bb871a98f716ac2d882a50c411c6e31686330c12111c38d4c7984b2097c10f804f0b620fc42b0838d0b0d31de1e1856f163616ac1528621049217640ea859498d3221c19d8c6898eb039407a89de94ef0ad42fb845114ed31ce1c9858698e313cc27d879e98d331a4441455d888e1572637ca730fe6285a636c45308923122635c7fb0f9a1532634cc631109319e306879298cb15bc38f874d0c6618c42f386090b2616ac1c683bd07a9318e18b82de98c3078c16e4c5f897a31762de868e98b7196c30886ba98b3197c62a4c578f1e1fd262ac22b0ac6168a629c4bd167131461c98b4297e3004c5f84c4f888e18ca626c5bd0b592fae0098bea9897179c3554c498a6214cc5254c4780ba06b40974c458a8a18ca621c06304bd31065b484ac9837004c60d4c3f88ce11fa61ec01d0036004c3f44c3b89f6153261cc65d044e18541788a130d75210e421894b0676210c48c82e718330cac16f48439086306461bc33b1299306619d8c189087210c61ac94d067a23fa619c5f7169130c62de8c2f897a1a22616c063057a2d52615c9bb097226ca614c3790ee61cfc6014c199282221c35386c3128a06bc32e8357057a0de43b787730eee27ac4f78a250e2a1e3c3e68af7182a252449d866112c616f432087ad0d7614bc4a18609097a3062613c64f0b55309616f890898470b7c4894c21889a292a421c84314f2308c610890298470cf44718c2182e200d41714bf98cc22d6a421ca7910860ffc04f808f02e1210e4218bf911ce2504443835705621a9c3618945035e0de43b987770e2a1e3c3e68c1517e92fe65fc8c0f867a22025fcc3530d4e1b0c604876f0ee61ddc4f587150f1e1f34607833d11da2fe447b8c1f835e305260dc01b003a1ed25fec78f0f9a3052421cc1b17fa210c19e884e9837220419e888697fb1a9c3618bfd1835307657f89089837239c4a08945056206bc32e835706f21dbc3b9877713d627bc51287150f1e1f3457b89490cc2305449d85bd12c619043d686bb0a5e250c3048c19878616ac60bc64f0945258e17882f312c6250a60ac06308a22cdc609c3dd182311ec2a64bfd86a630243b789eb17fa303e1a982cd1632197402882f101f6087c19e88f515fe23ea5fec35318121dbc4f58bfd17f130362f3863298130cf447b8c07835e288a5fec65d06a60b3402882f101f6087c5fe86a90bce302432784710712301c2ee860303c2078c19e88ed11f2302e03182bd16922d3c12f4c09920e1b040b54c0788de11c41c48b2b00393016471833d1205300e12f8c0183c60b8a5ffc4330c0d2ff619e88f497f725045fcc33d11e52fde1b0865d059a01445f282f097eb24ec5f9c4bd12852fc600e801b12712fbe00e801b0f812fb60318b1e9077007441d4be5844e2f925f5c01d00361fba5f4c7a90f8a2f9e242854d071a111c1fa4be584462d82581c2b50c652b16319873f0fe92a5621c89ff07812a4e2de88bc95130ae43194a818bce161253cc96711460cf44544a118cc2198c4d7496f8b6e15bc4b5c5970b2a10ac1db4967867e0d24473496381f6087c57f495f83e6097a4adc65d05e1255e46888cb0da5254e4ae898b10d21b4a3ccc2af0bd6292a1bdc37b0f321b4a490c14f0669241e25284a70cce0f1a475c5710ca1233616482cb0da122b62168492911710bc215849290c7102419a485f8be6236a42ac8a103ee22ea428c2c505e520fe16282f08b5f16bc32585b288130554204483b8036203241bc385092520a653c8a80903b19a4508481781422b1240ac4411529007e435801e8ff321ec3fc47f7906e) (ReplayFast.packedGroup 6 0x1dd26d9c9eb05e136c633184b3141136be3c283be9b570a746d54ac381d62b0c097871313ae278416d802d165d36b60ff82da9587009c0148ac29b57076c1404da98d3225326d3c2c506ae0bca6d2c38d07d9368e32d822b06ae368a305c60b06f1368e1bc85a10c171ca43ba456b8ad6182a6cfcda30fb6367c3d986e71ad1367e1c980e9090a120462884f90c8607e46cf4da3964635a2655c1f7195619143218ac395860b6a6d0c9eb13de2bda6cfc5831b3b07a46914cab83ee32aa6cdc5a10b3e08a44ff460b8b46167c112860a93ff27fc1df4d998c821aea6b2c5f11ac9365e18a830c9b2b19ac0898a309b2709fc0f04d9183e60ad42fb8b789b1f0b3c16886ce9b1b07cc5bc4d8b875229bc2cb4d89945618aa6c3c52f144a1a4c1ab865d0d7936163a686329b070d1c6c0c2df120535fe18b812d01f60c3463e821f03c6095a6bec485197e0e3c5254d7b8cc216c42d582a5854a09226bcc66309721a226bbc3930b06190c23e4d6981d2068c59b4033896e0f0c1f583f302e200cc6b44d75945618c26b9c2130f6930263318c089ae304542388a9c9adf24242de89169adb0b341b08b191426308a6b5c979078626aa6b4c0bd00fd359e23384809acb15946484d5b9ab6335c6b1c34b11cd35865e986bc9abf05d40c0854885a70b4c2b387029abb0a4c14782589a6715942c1435d859a0d721afc2cd02020d7a307c6cb1a650ab6156860e9ab70d0466b4d5984b2355e10f83089aab1e6c2b386d09aa720e44558a4a9aa31e4c3d38cdf1495353e08081289a9b1e6c3c383be9a9719a42bb82450b592d0e53989e1073a07e45a1479d86c21aea283c79d0a0d140e28185f90d3d352621b843b0a8d351e1c0837d08f9341668283a085eb0bd44244d45966e04bc24280570741350e21b843d0c550a462b382909a8315bc2dc85949a7f328c67e8a4a9a7b23bc42088e9149534ee4c7896110da292a66bc15119ad336666c88c89a7311bc3284aaf8cce2aba69bcd350da207c602b81f09a6b0794111825897cb0bc45f282f29a671cac102415182a230d2698c1ab0db1329e653812c9a5f15cc1c54d2d80ae07e412f49e993d20a6a695c25f038e0972694c23904b9183e307862c994f329c12e435f86be0bca66eccc119ba17d43c94d2784720962692c0e101fa2c9a691c5f50bd216043cf86db08ce03842404d218c5a18cc1498b5996b2116268fc99d003a004c00d87f882a305445fd4d1d8a5e1af268cc60917bd20ee4c2883a82a30544353471b8566097a0d0c05d034204ba1b2c05d04bd054638d836502a11e9e1b483670df10a460f4858482a3221c0a8890301de1e9a0a8c8870536204c3a2874b13c61e9c07480e101da0b8c454817102d6021401a81e311520b5449e8937109a24fc15e8c4304b2346412f893b05220d6c02e86f90ece1b3c1a781c5039a089410c8939051205444a447a78536204c3738cf9101e1d3440489e1100e289449e8937109a19bc15e86c90a7e1e9c536819d16ee1954319862d1a1a183430a86f919de1e4c607c6970d791e9e14d88130dce33e4407874d101227843a2893d109a2ddc1ac82bd0c6618b4686861106b60d5c15e8c990e021ccc3d3845900c6310c12e81c704710d961b28c0e9a37078c12c4c678c66319c22b86f89a2f33b423f8d038836340a67bc259004e09721b2c71b19ee0d9432a867510261d1468b4d1984be049c1bc415182a232b42f3856f196e006a68bc355057a0b8c53681e3024e097a670cce1059a247a68ac4f30a91344e29f866f0d913446020803f02590d961b2871a9a1f10dc21e86309a1b1054209848494db0af453686789a170e241c586509a130ab431886330526160412c4d07886e10ec2a54d0580ae00b412f4cf1889a13ec2a343658caa1a6433a88071026202451289e30dce2784651836506aa1af467a8ced19e1106e23f841b0901340e36b87bb0a1133be6768cee99e3195434c8cf09a03057c23f4cff99da14da67ec38106fa120267dc6670b7231da67cc05d035604ba3dec7bd0a6d0d9634c8ce506ca04a267bc33d0676238a67ac2bb03560de2679c19d030204a2678cce30cde33ac1b18cef8dfa1efc29b4ced88ca137423f4ceb8a7e1b22674c46509e614c437d4b0788ce2c1c08443658d3206041b24ce78dee1be43be86cf08ce11fc240841b074133960bb81790d79338e21e843b0d7133861c083830ffd319e319862d089a319a1b1c69906c6337e30a86ba99bb33042c483990f251c6e38d8cd799ae232266dc38d0075333e4698cce99b30cec4624b5f8cc62d7a66bc33d1185335610f8bc299a717d43cd4cd186aa1af2667c013003a006c3db484386aa308a38dc8430e36271c49a8c63199531ae2288c6a999b31a43184ccb986e246a664c73304711c6e38d89c8998f14bc662c6110cb61ae2661c54b0c521afa660c5e90aca161265fc46509e611fa65ec6310a8a1afa65dc60d0bd218b21b2c3650d7932e63e68742996f0e942dc8592945b18445164cb58ac21612659c58504b2158410f85ac996328ac3164caf809e04ba656c6030d511c6e421871b1252318c65689409077004c41d4cad8676243a5dfcbbf073d1c6e565871a9957161c3ee87db0eb227ec16d8647165d32a624d830c994f087c652c0fb06212fbe0098bee976f07bc5db4ca38082))) (q (q (ReplayFast.packedGroup 6 0xd641a88111123a370c4f9868f128a24fc427884d126e24f42ce86110cb60f1c6ca852f128636c425289410226045c4438309193a087c46485c5047e251c05589d30ac60e4c0568c490b4217a43f08a731a6536561e5884f0b3a0f1c32d861108a20d641ad884d126e24f41bb86b90d2a1a5c4e68a4b13a6251c2e288c9057a35fc3fd87cd1286152c67881af1b2927360d882c1199a152a1bbc831105e1f343a6854b06ee18c2305cdc313e61a3c4a2884f109a24dc49e860b119216fc2e485c512920f1c49d89470c22196c2b184511286273416082af13a62c7c418882f0f9a1ca43a685a10c56087c2f48df718920e341c98547128213c46fac46909192c7e3088c5b0d7e1a5462449d388a2158c2fa839115de29d42c149cd9276114430886310fe21ff43f98a2513c6278462d86bf06f218fc29785431b62274a305c111123a370c4f9868f128a213c15e860b128e16dc2e18949078e24ec30889431afe1fc43fe8a2513c61afc506852f179e221a305c2bd022224746e189f30d1e251434d884d126e24f44e6860b0c22185430689490b7a24ec2288da506f21dcc3ba87770f1e1d343e686330a9a152c2fa84dd0a662c7c6a84deb8d2e292a6d2cdc3128a044448e81af110e06644a18d81822605026a8cc49152a2f361c883d48c170af44a286bf0a5e250c305893b08a235fc3fe87f513c61e3c5068379110e066408984a5028a0ef402783da8c1714cc15e884d127a0f2c2de89490cb6158c30586310fe21ff44f789e31b3606c41bc460b857a115c2a2860b1b35273615e8833105620bc4f187590e8a29cc394874d141a0de44438199033e06a40d889cd0c6235fc223893b0b7a252416f865b0ac6240c6f581f716fa161c0278da4939b213449b893d0c2218544a486d90df216f43b3893b08a218cc2fb834f03ee2df45e6805b119a0b6a088cdc313e61a3c4a2869b109a24f432e8357022216742db85bd0b7e251c49d88c908a20af44e68833105e278c3b28df50e9a0de407d86310c66067c0d481b110a218542fb8c0f8df21d9c1a749cd857a251449d8451128e0d5c32e884d126e24f44e686150c1a35443b089eb0e9a1dbc31983790bea067c0d88c49181e292a6a8c60d057a11441ab865d109a24dc49e8dfb0d7a14cc2988d511bea03ec4288d809aa3114432e87950ffa18cc2fa8d51163f1e6c030878707822c7a6fdc60d0c2a0af41ab865d109a24dc49e86410d5a1a5c17980fb1bea1f443fe854b0c66067c0d88df98bea292a6fac9e3141a0de44438199028127364a2893b08a20d5c32e884f0c621afc35d87f10ffa1fcc29789430c8218fc4f589e313c20bcc1bc80fb0a86241c23489d282230d5c32e89f30d1e25243088df502221724464822b0b421f9c3f18765105a2c643208c5a8223252430883571b8627cc3478945109e24ec1e38451128637e44e681111b62221c29781af0d7e296c2a54df98c2219743f387e30eca20b462d86bf0c8214bc17980fb094927364a0893b08a237d430883570cba213449b893d139a168410f822b119217144a383931bee316c35f86410c7e1a5429784a501f60bcc3ae876113d6278438f876f13a60f7427d8ae5189137de4158831105e29cc3c8874d0b0e0f7431881e304cf013c15482669beb0d5c31e856318b6251c419882f0b8a1d943948af7119104466e18469146236c40888df39bde14f26f8c5750ca137be289848e9bdb1a5c35c4d95910e36544a04deb9292213c1de83c70b3e170c2b189469bd30eac2484c2188ae30826f3c9ef0b3d377e0fb8b0898eb13cc27d8c749bbb00e41db44ab895627de15c88e6895712ac4f9c663128512ae6ef893b13ee23245658903064237944a48dc3128a11444f985c5128e12ac31887f314e6250c52a89411bba1eaa255c9f711922b2c48183210956379633085bf0d151f7e3ef8630946f28dc1bc4ddf93ee23242e48dde9aff11443184c318bee18b24fbcd7f123a370c4a28c3112821a942f389f7128e36f46c8c5130d4d27de47382bd03e636444a4866116b624ec22886330ffa1d146df888713ee0c8c6e9cacb12052d6e33084c916b5368e2b18da2986329e46e98de5127630c44a3442f885e1a9a618cd7f123a239c6c889490cc230c44a14de58d4a179c15e8dc3128a1144634863311521fcc6e989e114e6251c6bb8de389e21a9a6f0c9e108fd35fe6bf8ddd8bce1a926bfc6651b8625146ee868b063a221c6bf893b1bbf30bc4a14ddd8cca3774443831d1bae1a326eec2bd1b8625146bf893b0b8616f44a389490ac6285c6edc7f314e616146ecc1e303ee31f44814d7f835e199415e845100c618cc3fe86e70e8a04bc6df8d7f05b2240a6ebc4c112851f7e3ef859e9bab16140f181f705ba240a6e9c6a70a2e36f43524c2f8cc630ba655c3931955374628f86a69b87370c6e7c51f14f132ae0778caa98d313fc22881a918d137360d782bd00c6114409787170e2a1d343b987c90c620de435b854a9b971b0c6bc4dc98c960774347826904da132406180809b470af43088da2993b0af40d78c9c9b8f0c845544b3386462cca6e2c5191b871b0c3534b5184be2d440964c698a9a31a43194dc18e3e1f2a6dfc2bd188536f649f86030c0a2fc26ddc6c714b936e624985910d5136de1a383411205360e1a08d82970317245c04db58e9a) (ReplayFast.packedGroup 6 0x325e6c786f8942708ac5098c5a86ef0af41bb4a5b8d7a296c2a44c7988d212cc3318db1146206542478b8989c614f2509ca1305ed0dde609891d06ae304c48e865d18f225041bb824f0d0e37e40318c791282304c48e8b8904562524330821f02222534349811f0d1e0c9c64b879510661aec30485b30b5a0ef41ec8a6f871a29ba64bc7451b0d2e266fc8c13123a04444a6825d1b421cec39f80fb144a1dcc4a18b93141a11a42978b89128931e66fc80630d0e304c48e8111129a24dc49e8dff0d2619744a18663192e09746d0873b0e7a1d0c39f89eb144a278459187910ee60bc435d8c7919ea0b3c30a8b60992f250c3318c13123a1974088894d0d2637e4031821f0456252464b85fb11cd325e65886090b6616b41de85610ade251c1c983d9192e160a658ccb10d75368612e8a5905ed31e66fc80ed072a04ac1ec84811bba03ec1de84630952250a62bc0e101da1b3a343cc13123a0d5c3434b7998ae0f72343cdf916f225242de893b00c6304c48e82bd0d0e31e44818d87980236fa343cb7912920af4088894d0b6e251c2f98df91826247439d873f0ee61fd41bc8a0d0c66360c0cc8945088e1a0c3438d870abd2de6609891d045637e415e8b791276018c12e8da10e752de615e8c13123a04444a685c3128e17cc7028b791802240a703cc5b0c2232c2702c1f716f1380e3318cc89c0317143474dff98260d5c48e4dfd8c9a12426fcc887022225346fc83231b6d37ee2f985889bf304446c1894c9bef19842db868e9be7199418d8deb8b8a1a2a6eec111129a12144a184fd097225126edc35906b6292a6ecc38d0925375e2e48dd589921a3a6e0c6150c1a292a6d2c5750c4136562288aee9aeb289462d4d578b7e16ca699c2a706dd334e6f087c6999312f42e4868e94671a7c5198546994307dc12c4b5d8cb618445ae4c9d98b61aec650894898270444609894c98fb09746958cc898f32df412e8947045616dc4a44c258c9e192c5a54c139b6e0c5c6c149638cd2091418844ab88a2152a088cdc3128a12ac088868512c6250c609891d06ae2b2c4818321064623244438c1f185a29144a04a4f949e2142609cdc3095604444b189430d0a251418d8317063a232448188871b9a03bc073894115c622a2608ca2d0f912fce35f8a2b1afd258e49d84ab022219fc34286831b8625144268937127a250c565890306420c8c18b88c9110e247415e81af0cba0d5c1bc876f0ee21dcc3ba89eb13de28944f08a730e7e1d3457b8bf31292304463b89631282251c32087ad059e31e469686bb0a6614c4691861518cd30462348bf5895236c40ca8df297e70ef41e189490c222f4662d863d0b3d2d563148c210d2a1aea516c73f0e2a04bc16c825e93ef12945c5819717a127ce2b784030c06213e63f8ddd0b251f7e37b86f3010d0f5e4f182b906f10c3e1bc8db50c5d08ce0d784510582017c1bc87730eee1c543c787cd025e30441eb4111895604443408dc313e62514119830f035e375c44346af86b218541578d750d7d0c3e187845117e9182e34a8dea879f1e2c3c387011932185435f430f8a961f143e887c90f9627ac51289e30e8a1e3c3a6830f0c1218444a4860b043e0f3c46482bd04b20de431981e306ae179c48e8c7d18fe240c324c1f7128d182e42785ad0b5e15bc1de894717e624ec1e283d509660e4c4a043cf843e090448e865d06ae1eb4178430f8a960c3c3e543778966250a119c4ab02221a044f98943098212f4259888712762504119838d0726251c1bb89490ade164c69c8dbc86ef0e3c49e8937109a370c4a281af0c161abc228865b13ee1fc43fe837713de278c1e789cd0b3e15a46244233927a24dc4268dc3128a12ac0888943097a24ec25989410982221c0d789f30d02182c35784510a6214cc3ef8c9d04660c3e3a689f68467196c22881af109a24dc49e87750f9620bc4e6854d0db21be427d87330f262c7c34a856906a20d5c48e82330b4227bc3f889f684671c5c10f8233061e073c07d864908ee04a23efc93d126e213435784510a661f7c3ba89cd152a0f543c787f513ef27dc31849cd86b20abc1bc47df8e3e1d341ea8631055e2a52357c4510a66184430a860d152a312427d838f0a9a37041ea460b88a206bc160805f06ee18c430886b712920de45aa8775072631944a343778ffa1fd43fd86e70f1e1f34609812e8223370c4f98945109a24dc49e868f0222247430586af1276170c2de85c9128e252446485630c22196c15e83770a62273422b87df0c620efc6ed87870bd2334a4e6c2bd0cb618442b1835906b632646cd878713de0efc3f887df197630821bbcdc313e61a3c357893b0b92232415e85bd1292196c30885c3128e158c305835906b60d44088891d128a213449b893d06ee273461086950bd228b24e6c65b0d2e1ae441787291aae16821bbcdc3128a273415e835906b6213449b893d0c620ddc3f986b914e61a5434b8df91ba9273622b89cc93a718cc3f0c4f116ed1abe3058dc3128a27cc34787e1129216dc4a385bf1192044448e86af057a11441a88da50a961f443a28dd918860964443821f061e044c4a146af857a0d641ad884d126e24f435786b71afe1fc43fe87f30fea1d14539878f13a601845be825f184a240a4e9c4510df235443a385651aca17a42eb8279852209e23f0c3cb0c16)) (q (ReplayFast.packedGroup 6 0x3a260dd8b949d0f1bf438781089d0b0d5c4974e839906268a378c6f10f151c8639081b29d030d5c49a4e7f8ac6197411585a30fce1f8c3b2882d1cfb1eb458c4a4d825a293417b4e7b88d228240ca8e47001e0462135c0c104d5369e32e8da69cf330042c34e5d82a605ba712c15309dd2d5621b8b549a43010c6904bdb80ba2f6a68bccfd1a2d35361bf8d4c909f19844274c978022325a53bc1f314ed37261bf8e5c960f0e045834baf8b7e2eba0aac01502a9015633480549b2715e46c94dc1888211142d74ce799fa339a6bece251af934866878d2099df10ec6774bdb88ae2f6a68bc43b1a2d353621d8d4c990719a46414c9783b23722636c03f192d0e5e1be8396984310ec63649d1887a37023b6c43718411b4e02186d28cbf197c4e8437b8eda0dea624c43b189101d610880749cbb10ec72e4e0d86fa3832583c041160d354e4588d5282a3093c0a84c878cd6321a4abc83d12ad29f61348a7c975f0c6c5d74e778636388a02ac31b00a92d2e3358b4a9aaf19846ab4ce98d2e33a265bc56f196d2a560228a94902f026c40b4b538cd62d4a729c66b1ca5314e3318c52983723c460d4bf1927e2fc25f5c99917d509b6025826c900b01344024801809a20021e4c04d07910f1e02683c6929700cc4a54e758c960a7c15385e49ce7076c1254e71857a096264bc05d192d39be0958cf9192f015c64b4e6d8e0231c2735c54108f939a610682e09ccf1f4c2c34e6587521242414c3250b9201f40a3882901920fca590cb21025138ce10c82e289431dcc1bc4499894212641f644e9832e13a429e486383ae0a020aac1550032003c20688631c660cda731c64b0b292c5658a86a880eb171c1d680751c7e166a6c4cd890d7d39865bb862c9cbf19ac6994e5d8a62353272dc3a90f2f171c3cb4d518c061a92519c4510d2617cc34f8a33103e208441185330f1e1d343e6862b0a9a183430a81ad1aa139662fb8e5514ea2bba523c269148d213e2b785ab18f6100c2ec884e878b01341e24e57847e0dac1844e5583f617dc5844c5f8cc6317a729c471022a12b25d7c665175e1a3a728c453036215321cbc391072e277a727c1970959393644f83471105392e36084ac94a70934008808114a53926103820d0711391e248848f08520ee2134c04900960c32061c26901860b0a03ac075075a0fba722c241061934ce06b8d3280db09042d6806d061128be2f984fd0c5a28bc34f4e438cb60d6430e86ba9c83179c3174e3f884e1182669c1a909fe334a348c4cf0d21381e34985f31c0d0eee21583ba9c7b18242d74e3b857223d271cc2b911e538de15c88fa9c6b0ae447c4e33853e0a02718c5dd050138be32e87a70df214cc35e4cd399a61522716ca53049938a62f986931c5138ae32d8be29c531a7c32d8611103227bc5f04e2587020df42414da5835e2cda699c18d02352e8e265849484db16a41e3421b8022092a06ccd6b112e268446c8cab1369030e13480c304d901b618681931a650156120805500da0c242df868f043609041538da50b62013406c421b848216fc6ab8ba301b30f1426a8a4680db015416f85bf0d1e09040078015003201b46ab85ad1c4a15bc10d826c80db090418482a7061a03646d2865080ab09045a985bf0d1e2ebc03680550482389e6d28ca9995216c25d7c2411952355a036c5bf0d1e09046548047048216fc5d78d570b6215dc18683091a16064c153806d015538961f183c497df22cc5f740db8cc215bc2db85b118f616ac12285d90bc2194463f85930672036c01c83889c471984710c5bf0d1d358632a829b06ae358270fc469095e28ea70ec2490cd2092a70dc9990c0618145f545b38cce17041e185b29c330a7c15181e09c2f007400d8013081e342a70acb630d3d190e24086430b05382e31d86451c1619da27ac4f50a621522709c4510a8d35562b28d549c23044c33584b5146105860ae81610a99383e12c8aa30ced3836365877d073d382e4ed85849c13161c2c2841d073d38160198679129537fe39986d89bf307dc2c44ddd9636250a6c1c16b02ce10c40474cf5816a02dc3194cc9816e02cc2a54c7788a2280262fc4b30d1d304e23484b3091d0446331826f04d200c46648080806700cc4648111129a360c1908db68f330b042fc879897b706b415f812d0c661d3438b46d3844e088c36946878cc2317a1bbc38d009e0fc2019cc13123a0d5c01983771276304c48e8111129a1a4c5ed868718b6288457b4bdb82222534349803306ee24ec3af882d18b61a1e5ed89488aa720cc41787650e522bda019c37712761a1c4a18663097a1a242a9803308d236c463c8a138a9e123a2a9cc13123a1974088894d0d26198c3ae882b0d762e4c304852f0946129432780fb0b560bdc115894880672504609891d0cba04444a68693049e250c33186871bf20ddc49d84bd0d1229cc01984a3095214bc07d86bd106620c43b287cd05ee0bcc64e822b0c8a25144a4855118ee0fac4a3838d0be6160a019c9411826247432e8111129a1a4c12789430cc61a1c6fc811f06ee24ec25e8689142614bc35e8833106220bc3b287cd0e5232744a2854f0aa2154c57b834d129200cc4544c9d835e33d2509c9430c9e04444a686931826198c3438377127612f448e84a501f6197464e8a13106625243b285b1043e0bda67ac4fd0a91) (q (ReplayFast.packedGroup 6 0x2cfc4ca866107761a0419d894b066630bc2da864f094626220b2cd8d121a310477c89891de2224422084431b62261429f8c411b1a24340778e3f080a111415e8dcd0d8e25cc25e84a5190e03ec3278463168a3b9c3898717132a27843a6861102ca3982608c1af057a018c60884aa9df32634361834713393bce14882389de3110422184c1179d38fe1ff8405080e2fbc6c683451219386610582131b6b11b41c44d8d91e236341a5899c9b1b318c6c682ed132a19bc05480a7124e0dc46b688631295363662086c3131a23c415e824f0882110c4c885f718c6249c6c68995077616f44b98a77130a36c44c44c97905a32f2630c32305bd3106630898d13120af4135890d0882110c6d88985192e12f426089731122018c60f81af17fa0d5c35b892709560c5c6204c978cc61104221868d09460c5c1918a7e98c309ac48684410886318418b83231312198c25c8c8994fe128a630c26b05be2432620cc610fa130be0ed824894ff1104053844314fd2e7e6da8630971b33a43fa8c6685db16dc1764b3f86ae0af4202840707fe18441a38bb5068a26743af8bef03ba20b465e898c94ff12942388118948f315c37c4a29862a0b7a400c8f10686200448649f58cd62cfa4adc51f0d55218e0548407066620a614081d705c5200605480a7080e0b7c171831506e2218c199467d8882110c22284bb094a03ec177821f04562654333867b982e16d2325c14f12420bec06e462383621c022f2c22b05dd0d86166836089171104221844516320bc41798995043e03ec1044489860616d222fc39314fe19da1faca730f550eee22080a9088a19842d58dc10aee0922176c441088a19845cf423d858a0d5c4ad42098cce31020fdc9f50ce5065e29385170039059627885251d4e261203dcef105da08f4153807b0cca193432581fb02ca08241fa8e190c0a180c1b8801d032e145c71241fb866a0ccc0a981d703b609fc13d801d085e19fc33d80c282cb01ec40086630cca193432581dd05da00440b286a90d4e179c33d867d03f61234215860704fe0cdc0a6845e83f7179c1dd89ad102e07ea1ddc3bb07d6108c0628e3e82cb059403d86630cca192c17685270a2e007413f83370bca05342f3845f86e238640f18efb1dea184458487d70fea38ec316407b85da01ec3548527054e3bcc2bc827f0bca059419943f58ae628a203dc1dd00f60bb4153c90d04d70d0c47841dd8d8637420b2c2a70c4501ee0ee8ef304fe0ccc19b814d0af2194420682ed002200642f3860300f611cc1dd826b02ca0dc404e8e3f1df632242e48c2f171a12f435083f484d70044047809d06e2059618d8e031df901ee0ee8ef30c0609fc19b814d066615e4328840d002200642928469147a01ec04780bd02ca02741b8831b0476291c266814680f711a41e485e704d638fc22f807b01921724264848b07e109ae23483c900223be41dc848b091217241f9882900f6070a0eec2ed080210bc29386c30d52179c30284330856109c77c865103ba07640ef8333066e0534135848d0d0a1a042668c9684d73bf400b85c9171a05c40e180c704d53be617680191df23bfc6eb8e0308e53bfe77b84691dfb322477dc8f906862452644c1fb0c22322415c8e3911da1eac3eb87f51b2a23da644c62d0fe629cc77d8c8911e61eac4764efb921e1eac48441fb91f6245c71b89a5136e25f40fd8b4915cf11445734ef985da0c6c19286830d0a0fd42348ef7935a3bd440bce3b102d3bd647d8343122d205e4888611191223d21fac01908e605c40b7881703861b0450c80c1094a0fd41e34ef3802200740a985171d593bc6176861e991317dc6448e549ddf08242e280c2945308245144eed9caa1f5c3fa8ee98bee0ae450b423d8aee198411e85bf1b8216b477483210636139430fc61f11fd1396330857709ca1942774c6610aee08f42df85b10b5a370400c8ee9102a19447588497148e139658084e49dd308f433085770b7e16c4774868f1dd7133c25c83c49dd323fc3638de50c3f0d0c48d44e58aee1aa42728527003a09fc19b85e50c3e0ccc0a683709dcf16f45ef42ed86420bb2772c17f02513b8e46e88df0c220a6c770c80b0c593b7e14d89c298df31bc5844edd934603bc44c42f783f20e746fd42ef85ee18ec1774edb93c6283276cc6150df93b5e2ec86510b6a0f0c2394c4d8cc2313276ac3c312213b4e6378dde9da3191431b82f09d9f0f7c2da4ecd8cca0c7458e4cbd8ee61fd465e83789d97033c3694ec988d219424edc9db15092a6654c8b089d8f16f440185ac8917122c0b84ebb9d762712762c34713653b0e15e88c49d831b1c3444ebf857a236275ec8831212310c4624e4d86f206bc7264eb59d6a26ca75dc347122d3ae662d89169d6f2bd44624eb5868e2442759c3a30a461232758c4c109aa0f126f2c3211bc910be21786a49d5f01845584ead82d605bc05f808e86c30d844ad452b880614aa755c5130a423232754c4c913950ede2e383b69d4f03bc23f4ea581da2d0a751c0e1187d3a8634b85310d7218942a34e9f995a1aa43028c8c9d3b19e45518c4294ef0e4c53b4e9b9b92167a74cc3930c8505b60a9816c9d2f082c17142958d7a0a5435c4e95835a01740964e9383c6357270ac9e113f23852748c9e114f53a3e0a983349d1b17741994e8b811205c25d8c4711761) (ReplayFast.packedGroup 6 0x369431685e70d52110c4e3424d835e18e475387b300a6278c3e4864a81d7037c0d7863909e20d1407580ef1d4e1ecc02989e30dce1f24097854904aa142a075c34701be07dc127865d0cb6195421a80e705b2373422180eb0a4a22dc45e8855190622ba06fc34301bd039e49a89290a4a229a06fc2bd068e110407380ef0cba196c32a83531b7e093427880df086a110c0758525115e22dc45e88a7190622ea075c9a50e86267a06fcdbf0882037c07380ef035e03ac15e86550c6e2df4650803f00ba0d1c20a839b141a1dc43bb8a730f9a161c660854d0a92104c706822118910e6e35a85490f8e1f2c539874d0736343c3c08c988c971524285c6b506f109366df853f0cba196c32a86530a1615f45be8ca1009e087c32589a70d920932325c8f5182626944ba88b5125216f425e83c30b620fc4211864f006e321c25184eb02dd142e6df8259043e192c2858c13134a1d0e4ba8e831251192e4e189b112fe2c6c4df43538882037c07380ef035e03ac15e873d0e861cfc59187cd0ee61fd46838379068e1ad42a4854b08ae0d4a285c99f12ee26b4264844587521252220c1af01d60af429f824f0cba196c32a811f05aa18ec329833b05b6252c3ab87550ea60d0c59189fb0f9a1b8c3b98d111b4a04a46238d0706f203ec1a8835906b6326438687330212001c11c8ca119ce1104196830b1265110e4d989c5126a260464189c0888323d447984690966129c360833481d718ec02b80eb025e281c16d4435934e22fc29289c6882b25a44ac88ab12aa25b4203c4b315c50ffe4d488c10a46145468f43fb8a4a144c2908bee87f326cc60989a8873718dc7044353882a0d6c1ac86b3035e3444539865d0c6e326437e86f70f021c343dd87ed0212142c09683fb00c60e7c2c386010c590bb6238864a8587193c1e184b11412321c2718ad0849b0d1c1a289c7147a22fa104c393165d020604082091332196c32e89951052249a104c655010302044cc82090ce905962df8661064a28d2088c31b157d02061cd899d02ca110422189891b62198c4c28081064a1304701868d1c021a3c4b986c3132216fc4c6899508a2184404f85f711e1027e3d58a750c5502064c48663073626740b2844501022ebc18d89951c0625cc04f898d01531b0c5af409f8c22027c44840818102179c4488441088626246d889850cc6254442d8435124e0d5c05484bd12e612e44c681af08a20bb4308862b1b120c3c3f887fb0a660b041578a250f9a1c0458f854d07f231c2054c44108863222040c9890cc60594220844306a6020418d8685191102061cd899d13120d4c361898d02ca380c4b982ed0b3a1844040839b133a1b0c4c681651c0625cc4488663013f11440d781650152101c47882b9014e0d441aa8b29127e0a04199408187362674361898d02ca380c4b98451112206bc054809f124e0d5c0408a7f0d02029c1548a530221029e5cf8378810305947018663088202a4053809f088612b425181190d02003c00c8081049a0b0c13742ed88a222442208443131236c44c281af0cc60594222899505da20a46ab85bf1322249c10f85ab07260d5c32784ad01f60bbc52687610ec627ac02f871f0f9a1dbc1ea84ab139a14cc54a435387361a944ce426b8d861a32104c26b121a218c459892707fe24fc40389eb06a60b34178821f05e603ec5128843132a08244c443ff91660e6c4ce83ff0d5120060148a0087ff179c1ff880f0e9a101c30388f1057202a4053840706e20ccc6d58801142e2652400c80102c922ce1cd899d02ca101c1ff83130d520b74107860690c709ac4868863127e0cf447848639026278c47882b9073626740b2886306a20de41a488b30a3e26340d78a711121310636486a497e306a43704bcf8d9228f2598c66b1661234e01c83b88e5f009c500420180161cbc100416582ca234a524c6c71bd520a60b288d3048216fc6e048018b763702245c1e3087f0e342c444058be6206a0b2c16507370d2c47842098882110c2228208805f059c0178082854f0c2472f830683f7179c1444165880a02a420383ff02ca0d441aa8bf1066609ac414890c82cb26740fd8927054e14fc0b28999057a254421a8405080e10fc22183ff0caa0e6c448867914da201c409880f033206740d581a3144a1d143a68bef0a3e15644c484b712e6018c12e8d2b09161aec31686310d7e19f634a8697082e2922245c85b086a184430a8dff04710e6e153839b097626221ddc15d1a010e6e4c4844108862f3a153c2a7073624fc19d8a2912190e6e40082a782ca266415e898d112219e440989e3141a0d44202840707fe0d545f88863054d07ee0b28999133a19641dd890d0cfa1b240fd898d06ae05944cc8659057a254442d8435188226143398a6d100e202450f81b1033e28944f08cbd0c2a18344c486a70df2122c27886470f5a363c23e839b189131064c681651332101420383ff147a2fbc38bc1a914d919f61ab8717100e27ac15e881313c60de40cc89ef15ee26543a282e7087e110c33e8559188213441718165057a093c0f18259043e3704354858d0b9d31060b28b3f849e306233ec405080e0ffc28f8bef0346224433e89888e2f05945668998877705944cc86590ce6201c4f582c506ae122c4c44165849e110405480a7088611143378c411b1a24340b2892706e2))))) (q (q (q (ReplayFast.packedGroup 6 0x31e04080c6927f0204563492781022f2a486c08114f923c60408b8a9167020455c481d81022072055c0810155224604089d490c71b04253485f8cde20a242dc345068e2302427c1dd11451ebe29288a28d6303bc5a2463b8a5e12aa054c65501522ad229dc6c91bc5116e289852117d502a6054865d054102a632d80a901b30d0c47d40a98ca60364054865507f220a4220c24106362ebc2df8e571c4d0fe61a188f4815302a457940d98cba0364150c34311c9036e2b78cad18f50366054865b0ca6036c46e831b01b209ac2a840d98102196c06d89b701b2269407780a911ba0c6c329845b135e18e4701897d078e08244fb87b301f61b9c5a2424d818a032c13740db8ca6196c32e80a907f2093406d80d91cee235422082a10a3e1d4a220c0a91cee2bd2150c8cf0c7218dc3618a5d11b608241c987af13ca312c2c1424d8152036473b88d111aa236415084f10c723a9c02987c90f661b9c4f180ef015218ec0d789cd168a0934561812f0a9a357c1608c76854302a473b80d911aa18e431b82a1088216dc2de853b04120e4c3d789e50b06217c42788e0854302a473b80d911aa194c32d865d07f21a2434786c706762324150884f0ade194423786b0909f233c31c863711b608241c987af13ca1d065bb85828d6327cc66782fb8c0a1aa2150c3c30d62193c2ba8a9d09460bfc17d86c10b5e0ce415086208d630f0c7738c7b0b62178417f82f906721b045e040d98cba1ac406c87410a361d561a288a68e83036432e80a9118e196c49885bf0ca61a2435884750d8e1a6c1a280e681b31ac432d865d01520fe4234865301b20f2c3a088dd078e0c6c6d88a5509c6153c64347418d6202a473b87410a361d4e1a288a08e8339dc329865b015219741fc80d90d621d0427884690152196c32988d1119620f446c8a3311c2144c2908df1199d1d06234853b02220ab446d46b18cb619740548c1307f1177e1a389348aa30d1c4e2453b8b7e16dc46d40d98aa2110429d8c5f0d12044406c88ce8aa323744be831b1bad14ee2208c5f02220b0c467445b91ba26f418d8e00888316fc2de88ce87f3235c4d78e7712550b0e16183c307f1105625889ca87f328c417f85b086ef11bc71243538c6e07be2fb8c9081bf12cc76040a9868e02a206dc5bd1af216f425c868f01b312e46b880db0b7a036206dc08109720f0c58685bd0b5e2bfc2d885df009215dc1c58013074e116c1f540d981020f0c6b8804b048a091c17f8d0b178214ec2a880ab00de0fca054c0df0cba196c32a86370c761054054887b138e26cc4e2893508820af406c81ef05b61d043aa89810dc627941e1833b1296036c2de89c116fa0ddc2c340db878637dc58d82f901b507be07783f881b307bc47f40a9882a037c32d86530d6202a44db86c301b20d4c4de8b3b12fa1d040f788fa86a7196c05480d901be26dc36186370c7607dc16d875513ca312c2c240d981de0d4a054c0df049e197408f863b01521d4c4278df510b626844968ebf01de218c4da80d903ee32ac16d89790eaa16f41f886e3168d218e641856f0b6e165c4bc81e30e81216e05480df0ea6213c6fa86c31916297442d834503ba22ea3a0c63b05b61d046df485b8d8618dc31d81f710b625d4077834505b622bc3aa89e50b0a179c4ad485b99560d1442ac1dd1169213e06f865313561b0c52e8689068a26b42de88b712ee32ac51e899e8153037c05487538ea612e41cd475393563bac26284cf133e25dc65589ad0d4716dc42740a9871a037c31b8653015226ac3618a5d0d1226b42de81f70b0e25dc075cb4f1b7d02a606f824f0cba047c16a80eb125a0c9c05440eb871a037c31b863b0ea603bc3518855190603ac4da485588ea18e4329897900c632ac4da8b2f0ade16dc4f987af18f61c7c1de83d88d4711d43618c8b14ba1a8c1da48298676252a3a9c38d01be18dc3a986c31916297470f897513460af403181f716fa2d3c2c34757867625123a9cc1313411d0e70f89a68d63195455a441581be195420a84410d6226e428f850a8d63037c1cd84b90a3e192e1a288b6888330ac4e34415882a11042eac34311fd110628f865b0caa1104285c345117d110632986c30d1211041a28a93115d11060318443057a1102221c3451179110631b8a5d0882097c39e834514e61a9454088ba8883093c1a28854882b037c1cdc34311ed0ab62b78650852f0d1445c40eb83ee0b6c3aa89e50b0d037e06f834701d5037e15e829701be07dc0f181af0cb619544e189a7137e2c3c4bf8c1108a21ad435880a681d70a5c075865b06a60a5c07580df03ee14fc32e811f0ca60e6c49789ad13460ab42348dcd0ca20b0c4bd439b83de078c2db856f18fe165c21583f90c0623cc5078c1a86a726bc60989a4855b3b7460989ac852f0af40d780ef01be079c0fa81f70c72093427d84f306a61dc43b987750eee278438a874d0f9a33f45978d111b4a04a40978c471a0e0e84128877d0f021b343658c9901fa339c30d82970baa0ab21a9c1af01de037c0f381f503ee0de41ac835b06a61f443e387cb0dce27843a68d111b4a311c6878ce686a706bc1bc86b506b60d643598655068e03bc07580df03ce07d40fb865d0cb6341c2a5839b0f661ebc373874d06a50e6e077865d0cb619545fe845719ce21d4438884910ca215c641886c86a7) (ReplayFast.packedGroup 6 0x8561e38e0d0cd619bc4ec8f0506d6085463a83c7001a02ac1da808902ce00ec3608153076212b4009864f0c0617342ca42159b7a0852782c31106660a741254dbd806a059c0b881530a4e36f40094ecd9d9a0b82781c9b31e030d2c47a402f945200ba77fc7cd0fa93bf61208669061a3bee08989109df3201c338402f805e3bec77c89109df700bc1fc8ef9863209043348b1c805f00bc243c39b122500be01784bf122200bc25f83f8805f00bc243885b90b6246c1a688a49c4f2a4c481833f1149121e0178e270cd23a0c452866f1df2121c4874ef9921206a427f86e09dcf1b6464c82ab06f1121e2438a669cbf0ac470744878a2614842438df10ca2103c009801d00360e2a017c02f1dce397c0178a81068e12d44d94ef189e2384a773c90f096a244272fc02f1c4e19bc72f8bcf121d397e713866f0686397a76ecbcf09ad397e5e788f298a311441ea4c05872629cc4f081f718a100be0178a7f957a0dbe48d83318696238a176cbc7138109165658c04805f00bc1b78e2683c329fc3f4408d811a05c2017c02f0272389c337847509ae044c33482ed066215dc12281e10ca2085c24b8bfd978a1b245fe43318cde19d440489e1066231d63f483430f6931462c38bc718a215942b38c74978f0e4c53989e1178e2d02198c00d1cbe02240b884f10a2e149c0098575066236f610b8db78c0631021cac39508f9336e0cf8548999736dc665402f9c4e19bc23a84d7022600ba1b7c36f12120cec49d436f8cea202453989e10cde1b2435386a509e2145c2f38d7706de245419d894686df325419d8dbc805f19a41348131061a0c2c09e8247048a336c1b7809b031e00ba66dc36d015601ac05e8cdb1a153b3604d8189027a00c40414c6993721b2415e8c690bce0d3435289c69c4f28a471340f381e6014c3e487d49c4f389c73d4eb3868a22d2741c34515b539ee1fc89109c2f183463841318262385a66dc14f02cd0cc633486511cbe118c035808919b611f20f0c24503c2258c6c983311c790ed60dc83b49cbf38fc729c9d901550ed6035808902e200ec29383b49c7f19a4123836b062138f6040816a9c4f1304710cab51231385e0dc890c9c1b11c408a80dd0d82394a704c207041a1fba6ffc34b11f937ae170820d1c8d375e18b8b7e90c711c408a886301b92b062bb8ac087df00c401c83ee97fb2c0435246b3835e02a44628ec3183e1acc5fe4dc18152244224dc3bd09360f6c027813c9b4b053c06e46f187aa0f741e086f100c93226009801d191136362bb85b49b1311a4253852f091e13c42a44d81837204fa054c655015135fe54a83da9aaf197449a4d018cb62712655ce1b1a81322600d87f698ef06e40554c4b8e9a101a3dcc013003600743dc4c378a2a0eba615c5bd09821a225dcc609080d1b7636e81b2882b1b8c3a68259082a18b2560c2450b612ade11d8ab693f70844044803a93a723ac1d7407980f2134a3edc0790155134e0dc8146880f0af46bf40a989a602a432e8932815316a45d280a9173e194c2608407064a3882203c5a9080e19741a38935068a077445345a98cb6197449844078cba231c203865d125a2e9431c85b70b7a24bc49181f7068e0af42288345126a30ac1c98ac10fb61f5c4fd87f513a611f2203c4070cba231c32980a9173e2e94260868f0d121974496884b0d8e0af434d8bb9125e07dc608892308a20d14615839315821f6c3eb87910fea0f542d48d7e985724a40738c12982313041e18aff0b5e16c408681330aea15dc54183f307e218841d38bcb813a11825dcc65d01522e7c5d284c10ca61a24363856f16362f2a203c65d118e18dc10f84070b6e16f4497892303ee0d1c15e8259126a1cf45398ac10b0a0d140738b76880f02a45cf8ba50982194c344821f0cba231c36382bd1772248c608892f03ee328439e8a7315820d144948407114d304632e821f177202a45cf8ba50982194c34486c70ade2f2e328846908de27cc64683450c0a229c53a86a89773231c15e80a9173e2e9426086530d121b1c31b83c319f624bc0fb8ca10e7a29cc2c38585071a179c35483f107d601e45dc4ba58cba24aa5cfc65d11092e2e038814295eb16fc2e483c6958318dc63944d389a62ad22d4c3bd1c79134e2d48b8b15ea134c5604b4f969e317a269c4d310b60d1c0dd8d8113652e2e2d480a90ca61b0c57a8b5f04d6134c44a4ac181522b025a3c4c107f116a62d4865b01b116a657a8653168e0fe426081130d1e25442d4830c969f38442d48ecc968f02a43d84b3b892e194257ac0a9063a1ec2563c46905592b0e29386a8900b16d440285ac957f12dc2e083c3182e16c255cc347186d2a4e1a2833b11512a061a389a894ff0cec49c4a7d8676250253ac5170a4e3232529c5170a4e2faa51ac6030b310ffe23a83fb07fd28ce2b783a915e2087430186051339283e11f80aa830f05ac0b78187017e070a503c46909623aca4fbc4710ca1275625783af1be92676009801b003a1f924ccc01b0026007400f43af87660ebc2078995803600741c24991952a0f624c6c9a10a3e22d20bfc17f025905a62788168882b078c20a498983aa09224c2c4691cf612a24b9cba5176e230a20ac5e70b29065e2348414810302040cb44e5810213924adc0811c2d254604089f680270204009401b8102006a00ec0810039)) (q (ReplayFast.packedGroup 6 0xc543358863022604fc039804f0796242c4228b4b184a129409884630d8213a40798311122a087c2b1825d0b460aec15589fe8113013c1e581130cd60f945a584a509d20c4410f825d05760aac4ff8088829700bc18a8113123219d4403866b026b23c4063c3bd011102f62988d1480cb044c33583150b3a01942858e27017a0db40528311042e092a05ec1130cd600bc47883bd017901960178065018e044c05e8ab48263044c3358b4b094a0e2427481d50621031e2ce803b022619ac1de8b4b184a23c42528463014a026c0da86c109d204fc188804f00e6087c1258e7303aa0ce406386751051031e409880913c2031c079c597071a0e9423e808f02d10196017859d007619ac089831500ca0f945a588f1094a029436084e9062239cc19c8244818f031c19d86491191031e3a2833b04b62322032c02f02260c5409f81b500c902f633a8089100d019633588f1077a19ac03240898c2219ac4f78a250b3e169431e821f18b60d44188406580ca19c455a40658c22167440389ef144a167c31e8c5b048a29fc1a88f048077044c33583c7169623c425280a5013606d4274813f0622086c041402f826213044d58a29018e04c426080bd005e00ec4d784c1122204d408584d50cca130433783191e3a25dc45b81a909fe01940f08b290fca084413882a908a2184466687d480cb130445b81a90b8a03cc4d6403b8262130401789af018e04c405e81350216012426a8665098219bc18c8f1d0296078459487e5004225dc43289870cca0c64127811f061224fc10f80ad01120844138803b055208fc1c68c9908a21844377863100ca2de211fc2a908a2184431887f113de28942d0863d18b50786181826f053207847778b130fc9052e4bb86810b8a26b42288611013e179c2f986a51365031e09880bd005e031c0a5823e81e71354260866f1e3a25dc45b84ff01e508fe2608f0a82970c64332830b06a20c3411f8015001e133426a83050eae02ac09e836d0296013c131826500660374327846312d60b1c19d8916858f00cc26a84c10cde205c1638910902f1a6478e8977135a158c1c987030ffe1e3441587a907ba39ac35e40c7817a0c6409886651516130401787e500e226bc05e8319027a04c43328a8b098209a418580c70fca130440b82710b8a078240bc4c1042308440f0c817135904c605e8acf026202f448981e1022626aa03ac3ad13f601d23abc305141d078614b886b03c21d5a56cc34d138904c609880bd159f0c6416f4a0f836a02aa0f0c319060a2b64507836d015504c60f08acf1792078405e802f078e04c475a4a0f86320c144ec8a0e826304c463b4cf1867624425e4c1e1159e07845e48f0b18ef12d47594bc9805e0f1c05e81311db920de1c48836860b01dc6cb41e183c20c1425f8eb490b706d463b430583c211d405e802f078e135c098885a83c3078400281e1097e3c2c05e81e117920124087802f097e26bc151830512223c2419a81530d921a942178e8d13390a8e5968807143e27bc512886505462444784843b07960c6472b80ab015a1844678835119320c243c3821f077e1692678c6111c7632f2151c807144a0c6467880ab1cae0a8c4a14cf1815a201c4088a250f9a256443289870c22331467886bf0d2a1a5c6ed4bc983c200140f084bf17923c2a6cbc1b902792f260f084bf005e26bc05e81e100fa0c6409e80bd03c212fc18c81b9036a2f2456c80ab002a003400b87e4979319c44038a251086250a507cbc9141e0c1a68ec6110d7d08ee231863f1a3a12b20f0c02f017a078411d8f211231334635d8e430c2e31221dac63d0d5a168211dc0bd063211d426b81130cd60c3411d821f005e0f1c70681e1076a01c409e8199121a02b405f844319a22b5a221c443122d33463388807101220444f789e10f9a14ec2a4854d0a5e14c42998449095a118c23e838d079a0e4c01d85a30b4a08442b4861d1a75078623a84d7078e0782151c69919a104c6089866b063209a4185830d0262383411d82a3027a01c403b83891c9e02aa0f0c1130cd60c64134830b061a04c4706823b054604f403880771ca60782642cc851b2d3ca6535882c9e4f26cc1a688b6817b28a405e4f15898226aa05ec0bd1e2a246426089109e4b0c34642830a9e470d1c4c04f21868a22fc78fc4c1116d3c5605e8f149e3b26c4266899e9e370a747394f198d9e14cc37c4f178982267a78ac3f90686130447e4f1386ea1522788ccc904bd02f605e8a7e9e1f182c3ff454790221f347288807144a15242a386bd0d7e067c224861d0c1502f605e8113122202f408983f8816702cc3904f0581023c12786c2171e093ace759890e9e17192c4884f098676250a783c33d0686240a040c33304fe02045334dbd9b26243a3edc0470fb502f605e8e7a9b270d0c479413b8e1a326205ecadf020a19ac09d830d005e0c2c151824b0cf2204c3a2866f048a19ac098830d06160a8c10f826913b202ac09e804f017a096c12e8171056236f45db88e282772b7c09d81390cde0914335808b042f0c440ed83328117276400b866b05f20dac05582171b2638f40408153011605c210bc21703b219442378dbd02e232b4045c08b003936f66db8080827704ec56f4c75952622921dac7c1068a1fa210ac8e30692229209dc02f097e04ec09c84b5042a09121d8c51702d5) (ReplayFast.packedGroup 6 0x23f419e894b09d3053c218c16702d60cd419b843109a70a7c047845f81360dc211fc02f065204dc11f89c3135e269414d84bf101225f426989bd05c6078c22f8bc70bce13c427e86a91389134e1718213041623ec3e7833d0436252211fc02f047e0f9608f83e5097e001449582a311ad110e1ab826e87cb248c467897f05470d5c151423f805e0ca409b83cb047e135a1f0c2e3074b084c10587b68673084c3f5426586ae0d5448e423f805e047c132864d05c6078c11f83a50606235446f833911b50e961ab8e85126624a419ccb2d0726276a181c3030cf2265c4b48875134e26fc49983930ac6161c3e987dd13d627bc51287451632197c58882cf05a21eb430e805b00c23c62181c80904de29cc494892f058f0e4c542423f83c2090c109820b053209bc33c823e853323943f5833d01ba053c48e426587960f1c01782650532235446f88db165a0e4c159c563101229cc73c42a384de19d214cc02f042109be4098745100e28944f789eb04562c642f2865f1da2168c16887ad008210f430e837f0a66041c385870f1b1e09b637e82bb19ed099612182e303c6084c10582630fde1fac3da822b1cbd098e2388e4b01b9090e17188c30426082c19e87b70436232211fc2e311fa084c105833d0fde381410dc4711b49085e11583790ee61cfc68d82e28423184420387f10fea27ac4f78a1f15ee2cb449941e186a20d5c1aa891d05c6084c10589210fd5062e723803909210326376806680e30c6402381e10075011e03e8071008e0b84103820f1b6a391a03ac71f101d00ee0a182e11cd201241038e49070a1242017ca29005e00ec03a8e77005e00ec03a83190cca08447008ef680eb00bc01d821100ea26aa03cc6c9036901d603a8eb5042e00ea03ac02f007601d473d82410cd20c64089818b16a62a2c5c5838680eb01e403a866b1e1501e603a866b00f203244d841b98d92051635386a51d1a294a064c66b122219ac4d7866b053620245398e5511e901e603a866b135a299c28b85271b6e267203ac0791e1600ec03a8319005e044c0c583bd061a087c0a289190192245a0a2c03b063201e4089802f061a087c03a818b077a142c22180c98ac619cc50d85a280f300ec03c831904d200bc1088bcf122226c44d7899f1e122764151407980760c6401783c703163c2c01d8319005e0f1c0c5826912223c2418c8e5713b202ac03b84d280eb00ec18c8269005e01d403c8217079206e403e83190b8e2adc1f983f1075a2a0c08581450192243210bc319005e01920dcc8bb068a245203cc03b063200bc1e3818b1e1501d601d831904d200bc0dc8075122a0cec4a38e5713b201e405542118632019203ac31900fa07842e38ab7150601941e4807483c3042c0a141b9805e00ec18c83c7031626c44bb89af1c7618442288b8f165906d6353842f0d4a145c3018c950686306a01dca290076121a071cb870b4900ee514803a8183152c2288974807700ec060802f1cf60c745a780e2818300ec332831d005e1a3c0dc80c10b7a235c332831d0421030646b88dd0cca0c7434780c1036a00cc1de83c71086170c41781e111b506e6017803b063a06e4332868f042e199418e868f0b7a37dc4cf89ad12ee29dc47a42178b7a199418e802f0423044c0da826d061907863948b5c837339ec332831d0d1e044c06081b500660f1c1f2869906aa05140cc833b1d86282c75c41b58cca0c740c5c11312a100ee5148487145200ec710406b8b7228ca01dca29048a28a401d806b0ce600bc40887cd03520d1448b89110cd2044c0c58d89121d062e40887cd0352289c27f852f178204fe3ea890881e311d4078406b80d62b72098c47508d203c66f880f1091d022e36084e9066901ae0178a7f00d6019473d406b9cf62764335811310c604c44788e3f009a02ac0dc813f00d60e1c0458962807700ec1cd8a29122505ce1598f1082d30b7c75b40f3869a22fa060c66b02262544792830d06160f1c121836d0fb6050a01dc03b018203ca0a5c2df123103ce16f802f00ca2442060c02f00760fe4032c66b0226050c0a080c1121900ee01d83151c4100ee03283150b3a00bc01d890f01c6244201dc03b01e62ae2071c11301c503ce01d806514fa2f3c54940e38cd628c423483c7094e123c24884e307c214f40c5813e80770c5401d8efb062a00ec032890f005e038c48d8b2d100e27bc51289110b3a19ac5188469077a0f1c253852f17260d44188821f0b46158c732891481c70c5401d8065121e167401780e3179e052a071c66b10c628c42348651009a0f1c253848f0922138c29083ab070a15e461e403b80ca0c5401d81131e160c540798a7e807700ec0178b2d100e038c0a5c3151e1503c61fd88b481c7167433580f11e1900ee03280f30b3a00bc762866b00763c34335836d01c60134478413584be06645de413193b219ac01d88f11e0a013407140f3862a2f3c6de40f186da04d2071c36d06d602ac3ed8d80818f152c05d837880cb019418a8e7a81130ac447a4065862a00bc335811300ca2114482890b118a246433a8807101220444f789e10f9a022445281a909fe289c27a854d0a5e129c2528463077a11fc23e80e301e2104c2b54089805e0c540898065123219d4403880913c2204c3a289ef118a242c422859d0076052c050809b02e606d409f8089018e))) (q (q (ReplayFast.packedGroup 6 0x107e4af8eb109aa130416f899f06ae24444bb895910ca261c15e845112d626bc351841f135a1a0460286a50fe630324b5c357176a1844625876092bf1304495495191c224fe1a588c280b7001416f805a90af2a14176405b80b604123eec3bd18a1016e002802f00b60d5c3ee82df12011f7601783570fba12fc49547dd86ae24cc4948347126a0a6c4048925123e21244918c05125e299c6db8a7480b7001416f805a8fb7043410d405b80b612fc73d405b9b7a016c71044d79ca2357c54a83d907aa094c22483790c16151435e449b83ee0bd615e8066800720443e6800280b700bc02d821109ae00143ed829b10221f3440489f9100e289417a8845120a242448d869309fa2e4c35d8e510a6214cc203c6930a06274217ac29b101e1d344088791100e27ac40482c5068e3c8c41f82f512da266c10f8c05138215bc3338a6d08a2101c0cc849b17851f6e0178211053620443e688130e8a1d644f1880713d6202408f87db1212215c4a7897110a220fc03c897b03ee2d34533806701ca03d427882bb1abe1b4a3edc29b1012056c08f8079065221142d3c905122a14ec2c6c39313c22f1c5a0847d03d207e423383e58daa1c2407b43298536202453989e106861b2435286a70bce23e42788d7684230a84480405b805e016c1e584bf042109be209847c84230f944d7405b805e016c017811f04de19d44e1821112fd09be1378ef4800739446af86f90db224fc3868003020d016e4988211124500160028f15023e0014017892d065204dc02d84bf1355125e53385270a2e125a1d8c15307610a962d885ab03aa0a9224bcdb71331096e05c872080b7135c4c5895d10d223644dc8675100e204c3a2826d136e199c1ab805b04b6125c4bc89b91342163415689b48b1b19d44048a730726105632882e30ac2078c2c3425b8cce26e433a880913c2201c512880f0476096c4dd869317261aec2978609184e12b212dc66712f22684364825b136a0e4c6f1847c84b723642b785b10b563afc10f86090829016e26b898b12ba21a446c89b90cea201c409874504da26dc33386c900b6125c2d3865080b7199c46c89b912f219d44098745100e28944f583570b1a26ec3498b930d7614bc30484ad0c9e16d4171821f03c60bc4177825904b6357416782d103020aec02d89528b1b173c171858d0d4909b64f789eb06ae08ac58c856b0bca197c16782d103021874083870b0e1e09b43674005800a13041918e7a883f2444495898710ca25644bb89ad180a1d743f9883f043e2ee42d742638ade35ec2d8801103aa25ba11fc3571255001600288d7097e233c017832911be231c11f82630b3a234446588d506ae0a6c404880713d6289446d8c0105db0e4c5398589178e161c20f84f30c7a15942b38ed10f361aec14987330469098e00288df005e231c1ab823f04c60ca214cc33d1295023e0b886a90866023a0f0c8090fba3782002c02f065200141ab835b06b224cc4958849123e249449484bf0536248c40988090e8a078474288e514e60ac40f98d6512be2f1c0308e6c827324ec19e88ec800b00bc1948139053200144bf82ed137e269c285ca7711f90bb617182130416142a14cc23f005e0ca43ed8299023e0bb426b899f135a0f2c171829b1012204c3a289e310ca261c0f180898112019a377c39d0b0d019e1bc8e0f04be067c0d882270db21bbc033802516850bb614c8139097e0bb212ac39307aa0f642a2854106f209545e349399ac22e4c31e88ff138226040f98c7285db0b8c1768975134625444d1898312aa21840f1867910221e444048a7310261d144f18807144a167410c88f30aee0754158895f1aca24e41bc8e0f00c214c42998545044e292c54a8bcc92a3255443082e303c619e440887cd0f222024539881313c6201c512859d006a05c40b388f309e2139c158834b1aca39441bc8e0f1352067c10f82270a4e2a5441d8575127231242a28bcc85db0b8c33c880905da078c33c88130e8a278c4038a25043207142bb81d511e20ac41bc8e0f04be067c0d88043044e24e421d85430df224fc02d802500521b7c4bd493f901227846a3880713d61b3c6c7846705e6033c23f49398cce1afc3048651092e16d2478c679101229cc409874513c6201c51288f9108223bc47488ed102e19242c3863d1ac10bb617181e313c200d40b8816709e2139c478893906960bb44c0493991f22f1c47648f189e2199c29380130aea37c4231849708fa205c1588e0f043e173c2d8481791f20e4c47647dd90221f346a48807144a27ac3d6854905e20bcc0cf81b11d951f6e017829904c704e401782e30426082c13188f50fca0cf41a589431366134e490814f14ce059c19b852709a5098e09b86670ade0a6c40389eb144a1f6c29787dd102e1aec3048263070e086c435cc350682358a40bc6930ca211c43fc47dd8cce15bc3ee86bb0c122cec131c66704c612b45e2804b07111f76333856f0c821a641788651043e11c424b8bfd12711f6e333856f0f5a1afc17886090ca2087c24b8bc4853304dc4958929097e248c14c892f07260a6c4048a7310261d144f18807144a249448f88490af21d5e60086498a6614c41c98a730b0e2f1c31e856509f6150c35d879306f2357415d86f88af31af431e8e7885330b8c109820b053211c43f5456b93d6289473e450b8fde) (ReplayFast.packedGroup 6 0x25d249cca2513d6294a2e9c5330a6214bc33988110f9a1e4440989e3100e28944f5880906ae0e5c17882f3044e2a4c07d8e51094e118c38143978ce620245398807144a190432282cf05a2382c35d85870ba60e5a381c53306ae0bc41138a9309ae0e44624860b0aca1c0a478c67310221f344048a73100e28944f587ad0d7a0bcc31e80fb0b0a126c2f389751de21aa2202c2a31349088e5418bfa80cf041402d8357000a047c14d82a3100e27ac512806711e210141948a7d0a5e294c111440591e20a6c4038a2513d6047c1518357127214bc1118a53138a10144de422385360a8c111898112f610163498404844714cc21d852f06ae201c4f5895f10221e444098745144a088c17882ef0c820b4407d86bb020e129438783bd1d5e0b8c74986fc92730a6c4048a73100e28944f582a306ae2e4c3d689c505e603ec24d893891e30a6c4038a2513d6047c151835705ea2a2c4788a7d0a5e294a545c29b100e289408f82f506522a2c4c0834112752a2e299829b05460d5c545822390221e4440489e11026278c1138a931a8e088a53ec9c506822522194c357172636a46b042f58fb60b8c105821302731fe41a587b480cf0a6c4038a2513d6047c02d82a3020a0d5c002813900ce0f2c19488f10a5e10ec17a8a53878625c45e042f58536201c4f582a3137a0d5c4af88130e8a278c40482e303c60bd2478c3571ac21eb435f869905e20bcc3048949043e03ec33383c316d22a72194c3cb06ae0a6c40389eb12be204c3a289e3144a202408f82a305c6078c478843b06520f0c24d897181f6169a194c1e3065123c61e583570536201c4f5895f10261d144f18a2510120a8c3d686bf05e610f407d849b06530bd44de406786ae0a6c40389eb12be204c3a289e310120ca44bd8971023e0b8c0f18067056223b2111c43b10221e4440989e3044e088c549839486530a6c40887911026278c4048357023e0b8c0f1832911e20dfc12a896091e314cc0f18357053623c421d88130e8a278c1588d3506f209642a1822707290ca61ab829b100e27ac4af88130e8a28943d686bf05e20bcc21e8d5d044614ec0014139805e047c1518005027233ec1948949067a23ea194c7db14a504e608f8a7d150604e414d88110f2220244f0881313c60a8c1ab8329087614cc545822704462a4c6a383949527150c2a083790576094c6bf4395900e27ac4af88110f9a20244f08e5100061be41798d8f0c8e0e52545c8130e8a201c4f5836111ce0b8c1588d1a950715bc33387db0ca20b8c1058213070e0e240258bfc94fb047c15183c712fa0ca429784a5021a294e1718a1b8416084c3e74329853620443e68328820b041473d43298a76384a082ca7f020a0ca4710444386ae08ac5da85630eba1d843af8a730e5220b46ef85870b46168468e85d307323722194c05b06ae001408f8675100e110c4f58a2506523bd433383c30b4e03ec5e08a9d0a5e193c3d686bf19aa0bc22d3c66705de0bcc10f86410f5a1aec29786090cf5126e5e0808b15390ca66de805b00f2047c19483570cea201c4f5895f10261d144f1880912e2242424d897a86530d5c33a880713d6257c404811f0652169a02dc02f00b61d5e49a85798696239202dc02f125624a44638933053620443e6880914e6204c3a2874b100e229c492891f109215e41a8835b06b209943ed805b14360b8c19a8333125e078c0a4827303ae33a43f5802111ca0ac46b2825f0eae1624144839913f702bc3ef47578bce17fc354879f149613c407980b70a9915e6017892b1252231c499829b101e1d3402d875713f624c467d892f0af21b243528a6d057a179c62245798536202453988130e8a201c5128925123e212435e86bf0d2a1a5c171857903c60e646ae879f146f03cc53649fb805e24cc14d8807144a27ec497893305c6078c54c85e7188128ce158837893f7286c421891c8eaf00bc495892912660a6c4048a7310261d144f18807144a249448f8849124627ec5198757125d28ce472833d123a286e3ed833905c527ee35e8699123a1f6c1718339125e0e4c2bc405b805e0842002c00513f6016c25a88d7005e016c26684b5000a22dc50d892a94470af451b84aa94370d5c0d48a6d1361283e630891280b7016c00289fb954222e226ac2bb034e0de220ac39314ce13c423e84630829016e002805b15f508fe63088c480b70014017805b09aa130478f823f13f5282e630890093f727ec4cf49ff8352288a4fdc1a909fe27ec3bb87cd0faa25da4fdc1a906f20d146308ec293b715243e8862393c6288a079c19f0c45016e002802f00b6276c07989c693b7276c38b8357069a24d24edc29b10221f3440489f9100e28944538839115622d446083570d2613f45c986bb1e4e14c429984bf133b22bc728840680b7016c4d8800500b622fc4d384bf18d225fa340c1a906ae29b202dc00500b60d5c3408717116d25be5d086ba8d03016c1ab87170d01257e020804305dd1a0633a88130e8a201c02d811f107222c4455826d097e177e45788a3117a199c45a8a771176299c2b7865108de121e29486c9085d016e01788a7069200bc4724005800a016c25a8f028673082c19c441f8bbe240202dc005099a2f3a01bc0370771001602d800505be121a02dc05b0982235c02d8005005e130420f82df1d69098e33085b704c5)) (q (ReplayFast.packedGroup 6 0x324c52542639ada0d5c08f895f00a203ec630852f094a0ef448b8bc1057a2414484891508a20e4c1ea87950f1a278c1314133806635b450882bd0a5e0d5c21181330ec227ac3b783790a8a318426bc917121216dc632413380660cf40994423981233ec0f0c323122d04ce019805101f612941e38df70646238a06cc01101e6016c0338357000a00bc08f8c61108a24144888ec30266245406c875d13d609543b781e104c70de42a1858c81b3318448a891101b2078453b88e2826724443318ec306ae04cc3b089eb0ede0de42a28255122e16dc67d8c65121109563af882d0ec21ca411583b518b504ce33180d9122e15bc2db8cfb0ca227cc2378c3d192a2b0a06cc3570b3a2c6457b86410fc620b475c401181e6019c02d885f068623d41248357068614bc02d8005005e198c3ed826301b209541e1849b0d0e16f425181330c9e108c0088d7a84ab0d0c4768249057a14cc298843b06ae114426b875d0ec227ac3af871f0ede20b465e83790c2a18340d88a9507aa09541c78d3a89af0af41ab834312be23e4474806081b3092406c436196ee319a131c663057a23ec2db8cfb04c60d843b089eb0ede0de42a28c6511d90d862db856f0cc620fc10f85ad09ca2c041c38593007231fa124c2bd06ae2ed4308875f192d03ce02d8067000a03cc01983570d321af4419876506c2087c02880fb059a2c644af89e3057a0cec1bc819909ae092448844d786460502124c2bd120a242c48b82ed183903ce033805b000a00bc0798c611222135c4858905108a0af426982ed03c3245c42389091ade0f0c24d81e10d0e04cc21183f307e200441d38bcb0491135e4858905108a3b0c269891719f60bb448444d386ae18442a986be85db0d5c511845117e6067c0d886af0c22183454a870108a231c470987c50f9228943c786bd07aa0e3c30540f3805e001402d83f905da03ca221c041007e010c6d040f386ae0d0c4b988f901e623b422188fb093603ec02482bd10a207843b0821f0dc63282079c357068623bc42088e9072630143b8875d0f1a1f1c4158bb51b4e20fc35e82270d2a135c63880f31445121e1ab82bd144611447098bf3033e06c435787c50f8e183437e89eb13c21c3c6d38d7d01ca041a176c66306ae0d0c17688ed19f62eec47d8703107d0bb615e8357068623bc42088e912d6288c5f9845111f6067c0d886150c1a16dc3808c6518e21f2c709406780ce016a030cc05072611443c687f307ba18c41ea80610c2a184454a42438cc62dfa0f0c6630d0e16f46084067805e3184108405b805e016c0d48067119620f446388d511be0d5c27f8675100e204c40889eb144a278c3e68379144e13d42a6853316aa0a2c147810d9b320bc2033c06700b604161a488fc8113188c409406780b61a04017815b12660d3449a871706a209945338bb3090d016e002811f00b60d5c03388bf114220e445588b50536201c4048811144a27e43e6808911821a4c27e8b930d763c9c151852f0a6214cc45e89391339022603388b7000a016c03388a115be22d445f829b101229cc4f0880706ae047c15188bd0cce022445d81050a5e24e420a88ae820b22fc14d880914e622ac1ab8d610c7a18fc377853b03c10226033811f00b6228445f82a3117a00bc67d85de80cf019c46b80671e06019c4cf8067020a016c4d8811f021a090c4d682e308760d5c14d880713d6257c409874513c62564512880903c61924044424386ae0a6c40389eb12be20245398959144a1af43d686bf0c7a18fc34a82f1087a089c4d686ef03c228dc638410d805e0a6c40989e306ae0b8c105821311ea1f94158833d06f2250c0cc84d280cf041402d806711aa237c33a8807144a27ac40488cb11a20d5c002810d11b60bb429782e303c6168c46e89390485168e2b18675101229cc4038a2513de2a141c9839907c2316a285c1b1056e0de21f0c6950d5a3a6a176c675100e28944f58809119623441ab86bd0f5a1afc34c82f3119203ec17181e30c22237424d824385da233a086c3e1021a090a0f7c4a5021a0f82033c06703de0c0e6ff89c683df00bc02d835700ce269c0828005023e23c44df81ef0a5e0c0c3338bb10a1625fc1e1893909461cec171864f08de078c47e82b10d920964352842f043e3b5c30343038a6614c429789bf134e21d44b48357138608ac2b183030f0a1d743b08a730e5216842d18617180216142c3841d1a991e162b1822b1632179416880fb020e129438583bd1b1e168c4f886ee83df26fc0178357134e21d44b48997023e1e144e1850b12fe294c3ae875f14e620b435e863d03de23f2529c9c9078626fc1ab89a712d2265c24d88fd01f60ac417985a705de191416888331056278c5398379033e06c437786d28f0b1a6c16a83570456158c2b58e7f0fa6294c1df87850f161d9c3778d8f16321d843af8729105a168435e861d0d3203cc10b82b1069d1bbe0fc86ee94a70d5c181cc01060523c64e487db04460b8a381c75f105a3472111c20b04261fba033c10500b6019c11185d3935210161a588f28447047c20286670b3a260c4aa886106ae001411189a30ce6201c4098809102227ac51289e30f221f342e98941059a1a6402886bd01f614bc5e084a5094e25d41de84631d5e1c0a2e9c673100e199c2ce898312aa21841ab82e303c623c429789390ba6) (q (ReplayFast.packedGroup 6 0x1c3c38386fd01ee0a4c015896e872b0d5c14d8807144a10ec4f5800505de0bcc32082cf0f5a1aec29982931012278408f8a6709e2351c1ca8a908a8b03946b340958db61b54367870f020e02540488d5f1c5e1a54638443b887a10ec35f454386fa0e0c2c38960833f0d5c14d880713d6257c40887cd0f22204c4f185430a66067c2554543820e1c2c387870d0d9e1e24116822f07821b645728ab08007364c1a18135000a047c47a84bf11da0d5c47e829b100e27ac11e88ef11d2369c5128809049e127c47c881709a607b40ff8002893f0d1424f88a2800720443e6879111de210412780030d921a9c22884f11ca21bc2001c80914e608c43d587e10005134e5398856893f299c28b85271b6e306a20ac5f705722b9c6194135805e001409a823f94e2240209ac02f05410046103820d0fd500160178005002224b446c823f122604d44dd841513720c8c29580d9136d105646c869306ae21a44c5811f057a19cc4038813144a278c3a28b930d760de40bc8615069a127c3904135802208fc4898c61002223dc008813504db1b241a48a3d117103661ab80d8826b04d4008839b141d036606c84d2826b00443ad8011023e262c4ae8869005e24b446c89b91342098c4db8005026a08fc489826d136a105400889aa893f2b946014415937219cc4048a7313c2201c51289eb06ae0f54333841512f104d6008811f13162574434802f125a23644dc8263136e001413689b50ce6201c40989e30e8a26ac1ab849711ee0ac40f9813506f1125e51289eb01f6127c2d3426d91ee0d2424b88b884c72cb440388130e8a09b211fc011073502263318c1309220ea41e38db1095206545c44011811208fc00882628a5719845bf40f398c2246a008c0050112004411f80f306dd08fe55e8011802208fc044401180220224131801107f10a8e6f883fa84870ccc121833681e3306c65688f8802302246308011000a2b8c044866308d200bc078890106ae0a8c3b78429122e304c23484f58a2614846f88c3c885327ac2b58b9b0bc90a8e45281a904933b0c1bc40f1805e0014008808903de09241a28ae3117a11a433180f083df2b8c3aa408981123c0c04488d7011226c40f7835701120044339881313c62f3c4ff88b683df0224017892a811302244a8808900220014017830308d2047c3ab82a303de056c0d4834d138a199c247849109e214ac2148d1f09c6128c1e186e1130107be53f81ef11820d2c451448783160b8a0f7c1ef0ce6047c1518807144a27ac234835705c6062c17a83d5953a0f0c4b842f5938a0ace1a588fa83df0bd4435413191fe0d04473408980220f54002802f0112231c46f88c506ae11a424785130a42333c09884f511b904c62348491071a04c446d82b3165904c62ce8469091e13c4248883d119623441d488cf078e19cc2a3852f03dd0226008800507aa00bc0448ae308d224cc48c88bf06ae06a4247845b026226fc24389c309eb199c6f844e5867e252a243c8bf0352368c4994217813a0dc2098c469091e116c4758667138623f41588216811300bc0088005023e121c1ab82a3026219cc0d4808882632b8c098448795c6110e4538423869223921eac3d51d8a0f543258bcf00210f5655e8011000a2b8c3a98345005e00440028ae30eaa047c45f82a3026322f4333813085db16dc2b78661054a31ec3018c7e847f2bcc11f425593a2182c35d405b855e029a008c05b0022095411f42cd8d7e1af434b89d084ab0044579413f88ce041a060c0e5187d019e16289eb0ffe08f4118860a8023016c002801100ce0d5c060813f13fe267c3ba86630e9a0d1448783230d1e095415e89a50b7a37dc4ba89a308a218cc2fb88f2827f030429781a909fe0d1412a8c6106ae245c4888ec306f21dbc3bb89390f9a04fa12ac35701b103061ab81a904aa27fc3b787770ad61f344d28661068a243c191868f0b7a030212ac4ff06ae06a44ed40678022019c02d4243831e055a0f0c2bd18d504ce30882bd0a660de4053876f08a2115c22689ef144a366c31e8cd080cf00bc03340f38646090a033c3451415018615e8611193e0de2008c05b000a019c00888b500c222dc1ab8adb114a0c8c06c88bd1bee1a1c45d88af14ee228a06cc25507aa190458c4061802222d4033805b15b6229445b8323115622c441c82bd09a622f434382ed115d004602d801100c226a41a380d880c30044033805b01e601841318061000a198c299853108760d5c15e86c7059a1a4c27e83d5026607844228905122a17cc517869f0c2a20843a68c6687ab184462d82551442197a166c91b03c30c8c3464061868e26cc1a385330876001415e82490d8e198c4b68879138a29744e08c2b00c22602079c01100ce016c1ab800509a61b1c0798c611236245c34984fd172620ac4fc8a5d0d3e17cc48a413394ba078434640f39d8a134c08f866301e6154461582bd06ae110c15e835702661dbc3b88775144a1d345c98d0f12da2704602898082670af41ab834706f225b44cd89c11302067c03040f38cc6134c52e8b39138a264c438897d09fa121a06ccc61121d0046008805b18c236f2008c05b00ce001401780f300220364099826398c22442099c033059a0d5c34c8c39057a14cc298843b0266098c3b089eb0ebe1d343b7882d06f21aec0d885450c1a31844228905122a) (ReplayFast.packedGroup 6 0x3ec16288f5020223bc42088e913ae278416d8cbf046613c427d86a90bce08ec04982c108ae0de4187876f0c2218344f58c7105e21ce407b423b93a209542c682cc846723bc420847f0c7e08ec62d86bb077a23ec30a860d078623b41198d7c8187230c42088e9035e0cec01980ef05ce199418d89d904d2395c05580ad0aa6278404881e3018623ec30884d3106620bc4f186e70e520de409780950552013c10f827117c2171471a44d391de210447481af09a613c427d86a90bce165a061c31b0b7e090406145978c222c7c35f858d855e1504187456b939a0de412a85331985134e23f863f11ea316c35d84d311f5154e477884111d21dc43e3882b139a0de405e8cc30a6609545aa8c3a812306bc07789d713c20fe416d854509f620cc41886e70f9a2d14048812e8aa30d0c477884111d206bc07782bd1b9a2834476876f0ee21dcc3ba877713d628944eb89e10e2a1d343e68b45025e311c02b854505ae2edc0f3855117ca23922a8c2e70a8e13c435485e70c5a184447d8c8311e9151e07a8b0708fd151665f82db14f619043d684fb0d76142e29989d089a718245d744cd8db6385a25fc0030f61127e3058a4b13a2159437f446189f609521fcc9d71d2101e603c8abc87e7001c08443e5804e03bc0fb805d00c60f860f38ce6859303bc65f81af1d4e03d431f80ce84cf2b9409742098d2a27ac51282f10d76185c11a41ed8d2a0d5c30d86bb1066278c3b28b9106f101e603c8ab4819f033c35d407980f20e6a063c63f0d2a345a04ac12f04ce0de2048c091012901e61a28343114614ec03c40c1804e02ee0e38b60812b191c16482cb165e00a436786cb0e161df41d083d31936152a048c64705920b2c1048b2f073a1b3c376870b00d202440844079800619d440489e10702204c37383ad10221f344f18807144a27ac07a839703da0d5c11e8da700ce02ec0d78893018201e404a40bb81ea02ea04ac2c51a922264063809483db0d0c479867510221f3407a83431012278440986e7000601e444088f9035e2d9c35887511d4e009c0f68b0680f30b5403c438187020df44aa8b2f11110eb602088610d6220d21cbc6970a623c4c35e432586a20dcc6ac428f8b86166c2ca83ad1a5d08b61d4822d161d0a2e1d482e3045b386424840058c2227bc5128bd08007000c002822d14e2244a116c003073505962b88a34819715c43018b96811711ac6f740478526182a01dc5bb0b2d000e0028a71000500be3638a54800729fc0018005005e08b414584cd064a0594045824d01962444023803b08da0b841078dea85170014001822d14e22f3c10a422d8006001411684cd064a09341fc40cb864a133403e85c916ca0fcc1d180ca849b022c234866317e908b6001834506862f3c45141b5886a299a001c003000a29fc0da82de83ff0d2447f41b5863e29fa045caf51029000e045800500063c5c538899f0116001400183251c46269448786631c0638044ba89a308a2396447940cb88c202740658e2d049906c62fb8451151104d64888e031211027e4578e03116d022e0018005064a0b7c0028003064a06d4711808b122e244419286110cc6380c7008909122a114404f85f711c5022e1fc800310be00140018135064a198c3478af50b7e380470182c506ae022c07d8851068621043af882d08761d744f089eb102e23e447d854518b618fc0d8408b8952022c25241b589822d1c48841b191d21d3c3d487d3033e11f427884fb09e61aa46aa85e70b05000e0028003029729c46de40f7838e08d2001c00314e20012001c135000603da05dc3790176153207bc53b01ed040e5128905108a0d5c32087ad19a214bc49c891681ef0d5c48c829b1026278c471850b069220443e6880913c2201c51289eb120a211408f80f501ee0b440a58103122903de17880f705e5052e32382cf08fe11f41ce83e4820701e410a400380062ad207ac53319b5033e1bc854d051e2d52063c0f5073a067c502848481770a2c5aa4095812a041c1168bdc8007000c1fc406783620de405d854c800704d414d880713d6369c07d8357144a10ec11e895f10221f3440489e110261d644f189ef068a0b140018005049e047c06783cb02960d0c47c88e90676239c24d88fb0ac608bc0cf809501ca119c081841b00ce1ffc0d883e1018d067e07a8dac8297201c4f5823d043e0d5c512843b1b4e257c40887cd1012278458d834311d2228c47d81b5045e299c35084f10a2e149c0608c1b012a1e5c07a8b3c819f0d5c14d8807144a10ec4f5823d1b4e20244f080cf068623e440b88e911da151426981ff033d033e1a1849e8007001400180cf14e2243a067c003000a033c5388910819f04d40018005097e033c09fca650295033e002813f053620443e68807144a27ac4048357049e047c1cb8a710876257c4f0890511c6242448a839309a607ac0fe809508ce033c240439794e20d5c14d880713d6289417987ad0a62191421d895f101229cc4718909122a0e5c1c982870b050e5e4848397122904fe002813f042a0e5618f8aa8827f047c0ad83950a760d5c14d8807144a10ec4f5895f10221f3440489e11a8e357c09f80f705e2191c16782d108fa11fc0158094827f20443e6881313c606c47288379056e23b207bc43b01ee11fc31f813f0d761c3c14986fc81ef10ec06781070e16)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd5c1aa89010066199419a86c105ae245448884bd10c60c3c2de83c30d0e126c25182ff15f90c3e19a89171e1a31bc0c685e716290b5e48981af049e13fc1348ec301d224442e18665049e244c25e8c831e1a03ec5a88129009e1c4c38a89e10f922f9a164c0010266244a154c203012a093c0008913121624144228ec3055213c427d84f305920d441ab835506b60d6448080330cca1aa42f38e8d066a0ccc0a982731b563254188891501f62f6c633849f0fe50b261278ec3035e242c4828845141a307c3b787731212289439f8061122e35bc76a8259043e16bc30480a70a821afa154c0030002244c04a81af049e080c13483cb1d8604cc1a8835706aa2404019866512420cd419986c102a6238c13889150bee31bc48b8d6f05520a3c34342a988e634cc6f889631c7e0a02147c665097a0f0c5e08ac109460bfc5cc8bd684e3211c2e18c950d520a3c29381d7187a1fa42f18c8084d33b0c4848ebd19721f52099c24f1d8606bc4858905108a283460f876f0ee21ddc4848a2513c21f3405e854d0a92111c22684570266030448889171ade18fc25e83c3174e11f2119c35106ae0d544808903060e0204199830b053a3872104c67510221f3440489e110261b9c4f1880713de06bc485884501d213fc60a8d690342289c09484851d4603d42a6846312123b9c488852f01f6104c3c087870e1a2abc6a283bf0212315448b42038002244c04a89190006093c19686751026278c12781af12223b0c1bc835106ae383c480821f0cd60c220fac207041a1fda0f6ca19030d079e3358862838f036444d416d869221f204ac001012a000c44b888302da071c555887e838f0b8c44c81c70bee22020e3cc631132220420a888d057a093c44280d9113619842de81c7054a15842bb858504321f5c1f787f5189d071e1e1889482db000404a8003110605b46e3887e82db000404a800311060b8c109820b0fee0b7c18b888501b2226c2b786610ca211c444a40958006225c364816d1bc602520b6c35106aa221c19a86a50d4e10bc2738e8d1911025644e8675101e1d3440887cd10122784409874513c6201c5128a1f106a22240338095197e11fc242863f0d76316c06088950c12226c1cc841d071e22640b6888d0ade21fc2e08bde812b227433a88110f9a204c4f1806701ea202453989e1100e289450f88351112071c44c8479198211f41cc82cd0a6231244e88094838f227433a88110f9a204c4f1806701ea203c3a68745100e289450f88351112071c15e816d197a3a844e885fd1101071e441887f041e0b8c441416d81ea0af412c8cbd0c660a4c30683970ed903de2fc89d080db15bc03640c18d76142c35e40bb999204b205ac3f319cd027e02b812e8003000455e4095855e32f2030c13300c1024631e86970b0e16142fa8bbe800300046c9407989e21f5202dc6a7085e0252000c001073501562e481108013145c0b6400180020dcc1a1835906b60d5c1a88079097e06bc19d803301de000c02a87130f8e1fcc1d68b45025e02f468380fb00b632643868009012102565d9852880130024084405b88ae332402d854c81232394332830b06220ccc18d8dab1186174402e8d3d0eda30ea02ac343068a0154451405b89e21adc72086a880ab210403c84bf067600cc0008351000627841c0835700aa02b422b89e101de239433289d9066a0ccc0e1815300b6024427886a91d1a306c6d5860506120c6c4b94091835e11fc2a684630fa2194437385e3168a36ac652405b866a054c07783f909e21aa47468b2b183501561a8835906b60d5c19d803312422784077869b11de2394380866506662764139805500b6230c03d831b1cae0c2c140811b0ba2380c6388d7d11d9016e0778dcd03ee07d41f0405593c232fc4eb83f905b613c427d8c710c82191435489d10bce1bfa000c079097e06bc0778345068602d441c88b111560004419882b105e278c3ac86e70eca1ca44e68379168a04bc15e82c10122078c16b802700aa02ec453405586f20af4450812f009e0aa418d8055012a09c445e821f0b8a18445f088ba800306bc45588b1107200043b887c706f202f416080f6800306bc45588b1107203bc4eb89e1197e016c45382c5149e03fc543809f01260b0422b83790ede1dcc3bb89eb0e2a1f34178812f188e15340e3800109f61b44367879b0e62082204fc0ef035e293c08080ff058a32fc0f382330ede1dcc4f5871505e204bc0e380270da21b6c5b086cb03da1cac3cd8c7104d2080a02dc1af01de016c16083790ee61c540978c4700be228418d809e80b70b9c07789e1197e275c45588b1107206bc2a280c111420c6c02a88bd0c22316c35f863f0d2a027c299841b1496114402d42698732121205ac079016a12fa05dc0bb05e102460778a870121099e60686a8846703bc65f843b035e273423081af139a10ec07782c908fe12143e8863f005a1b9c35d86bd025e18342998d7d1401079e21d82bd03ea030450689ed17c903de2b580c389f611342a640c181de32fc21d81af057a07d40f38a0d0ee61dd43bb87150e9a1f345a2854709e213ec35485e7047618b407e84cc816b0d0c47788e9035e03bc2a880c311ca0b1452788f50cc608cc4eb80f705b620cc4f186e70eca27341bc812f05e202d40604233835e1dc438982670aa503de07781af149e) (ReplayFast.packedGroup 6 0x1dc453982df06420b8c631891f114e231c0308275183e24c433f868312460e3c35485e716020f44659892e87a30ce40aa8e9e871f29d42ba82a5078624aa09dc02301ae04ec1ab81c398c6239209dc023012a035c09d838f03850e860d78c4705761c54250438f89e21aa42f381af0582115c1bc8d850ee90dde25e89388387025406b8023027606bc0e183790ede1dcc4f58a250e2a344421d8c6309e613ec27881af0d52179c472837705e60404474823a86ef190447480c086cb0bcc5f280fb12b2253c24d8964856f0b0422b871906f10a261be8029057a27441c7806884ef14cc07a8a5b0f8e09ce4f08b628277070c09d42378a9a02f43b787710ee628944f087150161074e020803f008629320e1c2df064206e615e88c2827706bc1bc876f0ee21dcc3bb89eb144a278438a873f0f9a03d42a684570a9a02f4688843b016203b463182df1a8e0c8447288c3010e02bc37c412388760952058cd11090a2d8c686837d018102be113825702460bba043cd8f17c9008e1bb835506a202540d780d70006080c09d80b109fe008c042c1b91295008e1b9867509fe13c401188130e8a0d541ab8351035e021413282df06260d944644085815a204c3a586e7039a0ccc35482e3010a02bc74681d7025a36ac14080fb014a070c0b888a7116e19ac1884023835e19d440887cd1a0e202453989e110261d2c373880709e613ec27f84f106b20d6c1aa835706a232643868087025e34fc01181cd04ca074c46481fb86260b7a0e9c129025e341c6b28b3700ae02d2011c0230fbd021e1ad83590dee1bcc37c870109e20d541a880ed08ee021c0e68265126e1e7c3058c5705be15b418987ff1192073c70741cd86661aa413981fa816304ec04a837706aa0d44058894b069206e60dc88be816306bc101835906b60d5c33a880710262024408880f13de1b9c3a5874513c21f346a38ea31a0e02f42a4854d0d6e0734728844f056e02dc058812f025a03b4084870b0e1e1dec3c98c570e6a1e2413b856d077e0a242f883a108fa191c0e9825f0b3e08da0e6c1af0cea20443e685490d6e1534683880913c23a8c6a388130dce201c4f7880f06b20d6c1ab8c990df21c343998109168a04b40768c57039a0ac450083d318420f4423e82770ada0f820e6c1af0cea20443e68d0706b60d6437c880913c2351c40986e71d4615241ab8c990e1a04245a28c5701da03a409686f70de615343a583f30892106420b8a010512073470743f39a8e312404382770bda0a221f0c59f0c8e08dc0e9413b8a7602540d7820306ee1a6c00088fd06b60d5c0d786751026202440886e713c21f347518d070a9a0f840748129025e042405b813a87c306bc33a88110f9a153440489e11d46204c373835b06aa0d5c1f080b7025a04241a787670e150f860d7867510221f34683835906b60d54607437786ee0f8445f834907c223f21f7cdb30f510f861bb8095035e19d410188071026204451289e30f9a0eb405e843b09fe13ec45582fe875b06bc33a88110f9a02f44038a25087620244f0881313c6351c2a6844d05fd0dde04a80010d920ddc4cb896910ea23f413ac2b902b606bc1bc8de3035e1ddc3e680c3017a1dc44f087490ede289415c80f50a9a115c12a80c10c7e1a5475186a508fe1e7c2f380ed0dea1b6c043827505110dde0d786750406201c4098811144a278c3e68379017a0ddc27d82b9087623a417f4377835e19d440989e306f2056c34d82b90cea20443e681af0a9a20244f0881313c60de44038a25087609bc31486ba84df351c31f826f04290d7e10d8e0905c5085634c86950d2e0d3c3b5879e840721d46888b250ce9035e1bb8001040623144898003042a0d441ab8355120200cc332831b06660c2c72b8b29066a063406b86c11a6601ec0ab840d050101ee18d813500f60fba10ac00106be08521cdc4ff01d206bc05e8a2701ea153406187d50a5e244409a8457121212f418d85c91202040c3888caf17d10d7e0008913012a06bc1cd80011226025410188c506ee0eb427984fb09e2056c1f9890907f2245420a8033055220cc4f18765122206bc4858905108a380c18d890106be0f8220ac91312162414422869b065e1aa42f384150ede1dc45398b09122e244420eca2513d6380c25e831b1202126c24b83d4882b06bc1bc82ff057220ac1a78a730ed2330436b43f9918a172448981af0196238c15c83790ede289435f8611122e198476a80da87e70004489809504060ddc0d784ab01960fbe48a841511c50f861bc89cd05fe0b04525882b14e63302065c9110a5e2314122807b8b8a198c34d807b05ae032a1d6c1af075a0e6e3e889e307350eb60d780bd01ea15242a680c30faa14bc22b8909026a244425e831b1202040c3b7839b86f20ae447141039216241442289eb144a040c49c825505e208c448b40cb992a1aa42938c3d0ae2032c4fb87e886ef00044898095035e246414d88110f9a02f440989e3100e2894101890b120a211406182ff0a760c3e1ad8357035e0a6c40989e3139a20443e6880913c21b9c2a68ea30dc2115c64c870d021204b4094802514010bfe1bc82c10ad50b5e28b83768553242401989110d320d546118663097a1aec75c86bd1ade18241e18bdf0a5e305a101c203012a093c0008913035e000c15488a509fe3b0c13482c906a2)) (q (ReplayFast.packedGroup 6 0x24d44d982ab183e03644c08c8b138909a60d787c50fa227ac51289e30dce283404f82688557008c363426985760aac1b2409f81da027a058c7730e2a1dc44f0876f144a06bc1d080b081af008c00180d6812b246c27e800307de0d441ab89010cca1b1c04a831b1be60c2448a821f048238a448b4095923613f444181af12223b0c13483d701290fbe48d84fd0d26000c44181af14b614c429986c70407080c1f0c91b0d26242c48288450fa21f1c4f189f91c9a1e6434f42039236220c27e81af1222241442280c30faa0eb4484809598a62452033c471022a129a02bc0030002008c02b809500ce0d5c101834b07a307ec49a4203910206bc10188ff11fa13f4349824f0cea201c5128ce3061d019e03380cf035e0d2c0e789c6819f0d2c44f406780ce06bc10180cf0d2613f4040829b11f90eb63498a5b0a620adc2f980c115921a7a040ca5b0a62201c4098809102228944f189e10f9a351c04040cf835e080c4b6899b138e0eb414d84fb09e6201c40980cf102102560018023012a035c1e88ad306960ac40d7820306b20d6c4b6899b138e0a6c4098811101e1d143e6874d017a319c061825f0bda017452543d1835e080c47f83d111f90f5e27e86930be61a7c51788230d6e1f3464e43d189fa1a4c0d7835906b619d440d8809102227843e68d47017a03dc2a642fb8622095e334866b135d03de2f5876c81af2a7c44f40958006008c03381af0406025447088df1196234434984fd0cea206c52d8807102620442fc8531019f28944f187cd05fd02560d7820314da0af44b489c7141a1a4c27e876f0ee2296c15b8a2513f214c428180c080cf222441a889f113a1a4c27e86751036201c4098811144a278c3e683970d76019c07a80f680af220c48d8845120a242c48c81af0d2613f433a88071026204451289e30f9a0e5c75a8057049e0c3c040c0f5019d015e44181af123219d44098745118a0cb45368357120219ac192402380462a84040802301ae02545558056812b0d5c631892c80af008c06b8081012a23dc631898b12ba2364158892d1172015c0d5819d02761a6c06c89b705f6089c30a83d110661d943a282ef024a095a1e8c6bb0d7e19041f780c685f724b446c886912ba262c36c86f905f626d42fb838f188634b412c8d37010e119c3ae876113c21d3420d8d20871f1cec39e89eb1d4a021a17dc6610ade194411589ab0b6e33ec23789f3133108ae29382fa80af25744c583790ede1dcc4f58a250e2a1cfc115805d00ae2f941c7864119bd08ae096825701f6087c11589ab136e2bfc6218978871f1dcc39f876f144a27ac4ae898b17ca0b3c5b085e51356310c4db89791ad612f42d3437796420de2149c25904be2f941138c6c827703b4070812702421b4c1778a5904ad02060118aa1004626e404a829b101227844038a2513d621a44ae898b01ae1a6c09d8081125a0d5c1bb81ab033a0e3c023c0470d761af467782930c360bc43238d16808f190431f80c705e2106c02386be871f03b4070812105e60bbc32082cf0d760a4c4a94377925a0d5c0e7c29b07ae204a040c8b913720a6c4048a7313c2204c3a2874b0dce201c0fd88d906ee0ac419e835106b60d644a28335029e0ccc0e78cf906ea21a44dc8cef11720cd40a7814903f623644ae898b025e015c040801f05c6084c4da8d650dbe0e643058d3f0fbe119437d84f10399073e46c886912ba262c07680e105c6075c00f8213136a383c12f847900ba254c1488567039e17fc787437793720a6c40489e110261d144f18807144a21a44ae898b0d3623641588379035606741b08377024e031c05786ba86ef097c46c43618d7a18fc34a869704be049c19ccd0316c504ee01188f6815f097c6ae812719dd008e011809501ae04ec057835106ae0d541ad835900660d2413ac36105720cd40a4833318c60b7c1718849124a247c453832103ae24840a988c717320ce46e6892f124617dc63782751262324433085bd0ac219445ef847286c30cd40a4833301da038463182df05c62124492891f114e0c840eb82b91242231c5cc8339125e29dc2fb892318de24c433085bd04ea32442c48cb307321cec6748d5484eb1f4c3eb8b8c815f0d24057833d006508de3bb87cd035e08da057cc6305be0b8c0578275035e074c16f832105720de43b787730eea1ddc51287150e9a1f3421d8129017a04041bb8093056e0e8427888cb06c10dde0d787730e2a04a408087770f9a030c05e876f144a10ec3b889e103a608dc27886a90bce33f411d4275864206bc4248925123e229c463806104ea0ac460f83a1126219fc341837912461dbc3b88777144a29cc3e680bd01860e3c06086a907a218f42f38585125d0d9621d8be5010e190471740af85be0c840d782b906f21dd43a683e104aa13c435486a70bce1a145828255035e0de43bb87cd018602f43b987151a221dbc512843b13d602bc46580c10476190408082f2815f06bc1bc87770f9a030c05e87730e2a34443b78a2508761cfc4f580ed183e03641b287ad0a5e14cc0574255835e0de43bb87cd018602f43b987151a221dbc512843b0e7e27ac15b80f50a921f5429780af1196235c46780c104aa12f4320893905e208c446e40af944a10ec4f580af01b209544ac894f06ee25921f0c1af05720de43b987151a221dbc512843b0e7e) (ReplayFast.packedGroup 6 0x78447089c501b224d418b8a7e83c324fc0b481e114fd080e15e8e7104be08a40fcc05d00c62d620f2c5830d3e094423d812e81c7338c5158d0e808b011401f804301c609720f0c3170566074e06c85788397036449a416982d2063416f8ebb01b2107a0c6c18d0393318c30f418d98c60d1c1984135899e170c3474109820617dc1fa87f282070ae461840fd8ca2090c276833681ef316c5e98b2c81eb0b7435481e30bce2c2206bc2070ff1032e6ba880681830dfc1c1859e816b16fc73b8eeb103902c63db81d7066502060f985f718dd01a610783a480c319a45ab40279186081c10687b4804706ac37c400b801611d400089131802002c23a802313760d2c013405784162ba2013c8f7001711d4000800300ae002c0588883108a241448580271232018403486751026278c40381af021203dc07480e101da020410084fb08ee07240e582150ffd01a605884750002002c48d80610006220c01389190a76242c422830e80c3000c23a80010162220c01389190cea204c4f181af049e092423a8001001602c448d80031106009c48c8675102606bc10488a5049e0cb4373809f12162414422805706aa0d641ad80b50466038407d8e9519321be4368876703ca0d3a013c00308ea00040588883035e242c48288450016246c02b809500c2231407e810905721dbc3b987750eee289438a874d0f9a02f406180f509e22ddc065812f004e01a422b805f0c5e24243088911122e10741544069818208ec34a85330d9a12ac37580688197000c23a80010162220c07680e1035e002c02b891b012a018446280fd02121dbc3bb87cd01ea1dd43a682b901ae22944858905108a040c22b862f0a9618340658c71122a07ac36d4103800611d400080b1110603b407081af0016015c48d809500c2231407e81090ede1ddc3e680f509e2030c05e8a2501ae22944858905108a030411d86950a6631c425586db121207ac1fc891481eb030c05e82b701ea152207ec0b108ea000447140f581ea1f542978909122204d425e831b0206240206bc8c5035e242c482884501d213fc1cd82770f8e09cc06b4061816211d4000800b1236000c4418057012a093c0d7890b120a21147618c1f00c2283448489171ade1dbc3b987750592198451287150e9a13c427984fb1daa027c35480db0bce24540f48cbb160a31c411d86db01c203f41bb4095910602541ab89010cca231418d835512060d441848241122e18441858b291cae0d6c1ac8883035e242c4828847108a0cd4199818d015602b409a870108a2238c15c82810c6217443fd8c711dfd02561ab89010cca0d544818351035e0cd419988e3056207cc48a8349114a24840a98c9504e21aa4278809482671e0468240f78cea201c4048a2513c210ec67e80f6821306bc1418378810320443e6880913c20204137854c81ef06bc40887cd017a204c4f18807144a03dc27d82fe81ef20244f08b630101035e0d782b7046e273437b86eb06f2296c29880d70f8a1f443e38a250dce278435d812f0512121206bc1af056e08dc4e687d501860bfc41986e70e5e04ba068c9350626238205ac1af0cea02d440887cd1a0d02d60d7867510261b9c04f88110f9a20244f0835b06b20d5c1aa8b37168a311c64c86f90e1a1d9c05a81f303d20d3c27f8546801711d400080030d2613f40588883108a06bc00580d11232020433a40d18d361b1c0588475000213f43498003110606bc0058a5b0a6214cc34d82028017035c0018475000202c4441890b108a13f40058919065a093c187400b816211d400083571202035c001888300ae0c6c4628373001624541ab89010cca06bc27e869b0d8e02546298910812b24243ea845103c21f2c30884d68017242c482884503d207e434980950da2326436a870f06b60d5c00587d102121b9c74a409589fa03842338ea3012a1ea402980d1103e1ffc2bf869e8017327435b84fd035e153405e81e903f20d5c1ac835b06e61b6c36a800b0da21e2c38787371932042474a8e51089e074c38883bf1aaa379c11c40d7800611d400080b1110606bc42284fd0d26035c48c867513ba201c4088a250f9a03d41cb854d01022414422835901ed035e0588475000204cc46284fd0d26000c44181af01ae296c29885330d3604d40018883035e0f843ea4133816211d400084fd0006220c09980d788ea0004058835712020d44332830900ae000c44180d7118a090448b821f09fa0954714891484ab199434d8a4881af0d5c48083510cca0c2c07d8309043e0d6c1ac81af1216241442284fd0d360dcc0e980d71229074e0f4809518ae1be474a805d0dc9025627e809481af0d5c48086650d8e1a2c51c85c3122e242430881e08163300402b4095968a1c4c4f08e150b02121202bc4750002008c02b80950162035c19083171d020aaa06bc4750002008c02b82df012901060208e86816311d402b80b10002008c04a82df06ae0c5c2bc40b188ea035c23a80570002008c04a82df08ea00040118057012a0d2c19088c3035e11d401180570002025419082bb03a613f405887c704d227846a340b188ea008c02b8001012a0c8415d84fd035e15343498a5b0a620af4506825501610aee18b88c70d8e0aec3e889e3180d0aee0d784fd1256247c4248c1f01860eb44918c53125d0aae02b80010046025418b80d711c2))) (q (q (ReplayFast.packedGroup 6 0x3394059825f03c60aae17188e283970d2c1ab88e303962392059c03f01650aa64ee863309e215720f2ccbb03c90826334831505ba078c19241e586b20d5c15e86930be6277412a82910c6613dc3cf87390472097401f80b7041104260198dfe819700cc005853f021215f406581e511c221e44b6899b138e246c15e8b2d0c22201c409880f13de278c3a2874d0c6218b420b82630c7a1a5434b85a10f261b3411480230fda0de4300835b050e080a131c611057a2cb4407874d0c5a18c420b88130e8a03dc1ad8c010405079649f86110d2615f4019800b0a7e0af4022834b01c623f433980f7100e204c404880f06b20d6c4f786e70e8a27844fc874d0182140c318862d03f2080c69583750d3a027c751860e8197032c470889f123603640e9ca291269032e349803303ca074c46f88c706ae032c56641e58696238c0e5c2df062a2202084c109039600cc005853f11c221e44b6899b138e270415e86730c22201c4098809101e27bc512874513c23a943a68be3197618c43168229044a105c0f286970f361e4c69186d10046349410141e5882e03dc662835b04061604691846509ba11f20e5c34b11f21a4c2ce80330be6072c46f8ee306e603da0e5c5f30ac6184434982bd1c0e18b463783750fe21ff43f989ef0dce29cc4fc81e517c50426084826303962382131c03304c61a4c30882a906e60af435d8f2911bd0aa62f986111c0e18b41ab87f514d624ca149c8d701b224aa131c9bf11b621b44b0898f04c624ba084c0330212271c4e0889f123619cc18a880713de2f8c10f89b30cd62c72084c0330c220a4c5148919122a3b0c084429390fe0af444e8899021319cc2f98ee0806700cc00581e1052500ce019810900160aa42e28dcb02750aa6019810900160aa433184b91c020c841b742a9821200cc09dcdc712210426084800b052604ec0f089148213002c14981e10526042400580330276245c2df8dcb12210426149800b0d8600cc1548dcb16be172419089090c22042447142a98066002c154891112ee0c842e486908553184408488f4852704ec53f42898f261cc411a41258c1a27443c981010e6204941794023833a008a09dcaab0065014e1a688fe8067002c02981c70276002c029803303c22312019c13b0016014c361827700660cfc0ee88a084ef374435286a7085e144413c413b80a604ec0e3800a8277014c005813b099e0f2c6e181e10d86374435386a5085e144413b88e304f3181c2ee827884ef179c15886070bba09e448a81f318de09da13cc243001e006471942779ade245c33086888277002c02981e10016014c0e3813a8493181460d413b8016014c361813b1ba22a3c457413b8276014c00582490016014c36182771ba222ec1a488f884ef002c02986c30d4a179c6008c0a84e71b0c1248c631ba2110a138c35104ca0cd419986a70d4a10bc27385dd191904ee0058053027607861a28343109d04ee00580530276071e36181dd0d4a1a9c21786030a222fbc1a48c1a82d3071c442413b8276002c02986c302d207843308b3300160926361823791c60d246e888a483c3172c55383231202036448b416980160774556887c8277002c02986c303c2199459a412585de0b3c11a40ff8eca03ec2f240f3833a34c2029cabd00a503566958d2880a703cc0298169123603fc63180d5138204943b9873f05c623840f18dbf130233ec4d9412591c20af41bc8199034630d446089c105c6084c10584e90ff10356029816911c203cc48d80ff18c624d415e80d5046e0de206ac05311c203cc48d80ff18c624d415e899b12da21e40d1819d035609243ae87610ec6278453986e318020af46968b230356067409d825f04b2049411386d31cde1be42338ea301aa137c66e4249933625b443c824900660d745fb86f9071e34b2124c91b133625b443c832f1802092439d873d144a29cc13885f50bee08541a786bb1db21da2138c5850b1219141ce8be4849334b41494237846e17dc47f42378ee61cfc15e8d2d0eea1d343b88a73133625b4330862d0c66182411b89810b7a300465942378ee229cc3b789eb072611542c1864517c904d649c89b281ff246c1ab8c63126903ce029889f157a03cc029c93f0d260af40718237069a0af408f8169001611d4124834b068200cc0c680ff0b6e15bc09a832700a6179c2c98c7f00ae078c01c87b51146053c1388379033210c2138c77304e21cfc6df40538b6e1984029427191da33ec47a40538ade1a4c15e800b0a7e32c4304860d0c2a16b410f827106f206740d580530a061a7c27b8d3c80a7209440f88210e8a014c3a6825d047618ca138c69319621854306876f0ee21dcc3ba89eb144a27e439f874d1726140c34f825d0c6613dc01f805d00c607e422c81810f460bbc48f879281ff23e42f98693057a32c4306861501fd09a64af884884ab0df41c1858281ff0af447288e910820954281869f09ee1e6c3cf80ff06f206740d5870081ff1dbc3b889eb14e60bdc14886d101fe0b441794255903220944f589e30e8a0de4696819d0356021c37c4251819a1b42124c3570696063447241358cc237dc09a8eeb0d4508ee01f81271a1a07e211bca9f068e0d2c63088e2846700fc021825c84130d641ad86f90e8e0d5415e8ddb13a232ec2b287f10fe6175c539827883c3318c441416982d2) (ReplayFast.packedGroup 6 0x4a2023c109042a015c48d82c9126a21e44b6899b0066271c33a880713d6204c4f1891b04aa2894373880913c20b3402380ed0576002c29f8127020204841bc89cd05721be45b086fd0ece363c3df834f05e20cbc34c81d106521ffc2328536824f21e44b6899b0066271c33a881313c60aec17b89c51366199c4038a250dce20244f082cd008e03b44f5824f05de0bcc10f82cf1b1e049c39882af04690b3615d800b0a7e068c07482a9139a040437e87bf19fe1af4166850516c5011e33a881313c60aec373800b0a7e011c0ce8d4e808f19d440489e1100e28944f5804685ef19d440489e1100e27bc4f5861101ee273c320863f046208bc1798b61020203b4172c41b0c15049e01989c70cea204c4f18379033a271415d880f0e9a20443c8880913c2201c512899b12da21e400589b305ca1af435f82cd079e18fc304841b078216cc093898108960f6a172c9b3138a266c4b6853f0a5e2afc4c082e50d7618b433e863085cb271443c86090c2a287454a8cef1382049c5ec42c983f6015a154c1a301d204a212ac033138e19d4407874d049e0d441ab893501a201844e2861111fe040c55489c0842b042430f8057021229c444f42018d7e1a5c29b4109868e0422092c881166223d2084c69300ae0854154834b021219d44038813101227ac51289e30dce278453989f919c62e4c35d85030c12183430a82bb059203840768125120a3ae44888201043e090448082ef05e20b3c5b042018cce2114482824f0b6628744848915072617cc5a485830ace0802092c21502121a4c15480f70696015c12782e505c6083c33a88130dce20244f08693100e28946718b9313f2140c35d860d0c2a278c15d82c901da038453989eb01ee0bdc4af825512c2049427b85350d3e1be43138d8f06f20484179425592be18542f9825513ba13dc09242f7923e212449785f313ba13dc23d8d550b050b96127831305c2009c47d824116a623d2164ccf319da34fa15dc1ab05820de215bc03311f90aa602b834b11c60d2c1ab822183f6239210ac057153e0d2c104ca7111c504fe09f889c818f220418c82df11c5015e02b80c70ba9081634a869701c5079635d86bd0c2a33ba09ac0b303660884368872481c718fc19c40cb99f20dd464c809f16ce23341f282da818f0d1c02bc033001614fc06580e311c225b44cd89c7057a19cc40388131012203c51289e30e8a27843a6813500ae0de40d181e50c2a18b435d86310d7e105c0638215024e07a6143825e83cb238443c896d133600cc4e380570ce6204c4f182bd06f206ac0ce81a3001614fc01180f30e6623fc043c673101e1d3440489e110261d144038a2513d607c404380d50476049c3198cef050e0d82057c6731026278c15e8379035606740d1880f0e9a202453989e10e8a201c512800b0a7e08cc35d86bd0c2a33bc057802303d2315a02bc033138e19cc407874d1012278440987450dce0af448d89c5133625b443c835106aa0d5c1ac835b129a24d43348375013e329c02e80631302072c4e0856f0b72079446082050bce350402b821312421fe2102c063130218b43048bdf136507964cd887901d2339c59380070081072e1ad8359057a19cc40986e70e8a0d441ba8ca700ba1be43b38c990e66027c1ab8355101e1d344048a7313c232ec0e5834f03e617dc7798e0e839732641ad835706a203a459380fb0622087c12c81e90da22c1c751841b09f2376a09ac03301c6271c470867310122784409874513c6201c4f582bd1236032c4e2899b0d8a002c29f889f03960de409a89c103ca190431f83bb14520b8c49a81e305e20bcc12f822702ea02ca0f2c56f0066271c339881313c60af41bc889f101e1d3440887910e8a201c512899b10f2002c29f86bb0d7a339430a81e504b602cc319825f0bce078c2cc8d41071a081209ac033138e19cc15e880f0e9a2024539891b133625b443c81350c7e1a5c1048233846617d42fb8214846718f464886330b06104c10a42098ce6203c3a682bd1976204c4f18379101227844038a25001614fc0ae815f09aa066c24183990f261ef416641358066271c339881313c60af41bc889f101e1d3440887910e8a201c512899b10f2002c29f86bb0d7a339430a852f03ca02cc12d825f0c66078c2c082e5062a24d409a820587ba260209ac4d1026907962978199133621e429f847502b6135438089b30f8612ec29b855b0abe136c212852c839700cc4e3867310261d144e28357041224d2071c93f03961a4c06580330d8a002c29f82bd03ca042433988071026202440780e3144a278c373874513c227e43a6820514da1aec35e81990a5e0aa434e8d47046618540d5819d057a008c2038ced024e34ac62b4205869615f415e835706b20d6c1ba8d11013e0adc12e825f1a5608143968238856f1a4c28182bd00ba018c0fc8ee70c6618c43c0869d1a0a351c23e8465080d079615e869300661b1408486731026202440780e30e8a29cc4fc874d03ca1a4c339880913f2140c407874d10221e444f088130e8a201c51282bd01c6002c53686bb0d7a06640ce81ab0c1a185429782a90be61a74312886d1a7603cc2328ced0f022a5423e812707b634120f2c6930a060d2c47c82bd03c9072e49f8693001614fc15e81090ce6201c40980e3144a278c3a2834d0696072c35d83790c2a)) (q (ReplayFast.packedGroup 6 0x2c29f80e50066011c056814d0536201c512817913d6257c28f8b7702f9066e14d880713d6257c407874d144a0ae41bc8b7702fa02c630a862c811f147c0dd88c5011e3a240b882e3006a02c2083c0e5015a228407181071145001e5128006820f0d0c53888a481c700cc056814d0ef2025e0cd8880800f025c38086fd0e6e1f0c38780e3046a001c083419b808e039443e800b0a3e02b441a8179006602340a6853f05720de435485e70536201c407874d0c5a289430a817d8536201c40789eb0e9a05d412d863282f302e40568885118e0a8411f414d956a0322056c0e5001614fc0468047057a02b40a681790536201c409880f13d6289408689e30e8a1d344af843b06f205d412d80b30c66097c0f182e318ea147c5bb4179815a00cc4e4414d815a0af407280b9001614fc04680331266249433a891d100e204c34c8a2513c61d1435e836306760de40bc89010166300a056c2bd01ca02e4005853f011a011c01980ad029a0a6c4038813101e27ac512810d13c61d143a6895f08760de40ba825b02fa18cc2f380c7114505d60ba8ce50c820bca0bec25b016607a4319414d913a22fc710813f8a3e06ec744808f06661aa41d882e303a2075c71840ad808e039405c800b114e22140dd851f015a0844047c17105c605ac01a814d042e023a072c0e50ee6287c33a813e821b28944f58615044e04320bdc6670ade27dc111415d944a27ac0be817b0f5a0bca072c345027e3ca40468aad01ca0de40d3815c82bf06040af82f30bea0e64322858282bf10ec29a818105e60bbc32082cf0d76316c306828882bb2ab409f8349011a0de40ae815f0336238c53888c28337066c046843b001614fc127829b10262024407874513c21d3402181e50c2a1c043e181b883cb10ec35f86bb0c5a18c431f86950d2e105c241853706fa0ff20dcccff16c61af209fc349056d039615c8209057206e2071c6110402316a064c13f11bd02e610a80e5006607943bc800b0066011c04680e504aa03240f2825d068602e4071831911f619a4120830d022638ea071c673100e289421d89ef0d3614fc30880c101c623e4451822b0376147c1d880f08173002c0728255019200cc04681e504ba0d0c1bc853f0ce6201c40789ef144a1d3405c831911f619a4120830d022623d205cc43b0c22316c318862d01821afc34a8697082e02e40bc86dc84bb0234072812505720de407280c9008e002c019825503ca2b3c0cc8125063219cc407874d04ba3bf448b425d914a147c308810304b90326064821581ca28a412240e5808e095404680e50429038e14d880914e627844038a250c22158c62d80050d7e1a5434b80e305b2161416385f51a99080e21b820285ff15d417f41f98cd207e201fc437007d01b6334806c81b3196c06c4309863a2d3a17fc40d1dad0816349820485b7197449c42c383263b320fcc4b1058500fe01f81f8851f16f4147406d8b7601b2165c66b1951096e21b825a800b196c002424d89660932164c6611d8d09f61278d5a84cf18d41da42338cae2a6201dc56f0075067e054885080cf19ac0334037885a00da09ac29d185d03960fd8a688193002c0198047011a095410a81e50ce6204c4f18807144a2024539880f0e9a1d14021823306861d6445188c311d2147c0dd80c9076209ea064c2bd06f210ec005853f03ee32845be8ae504ce0b6c0cf80e5026a339431e86970b0e33741c980c884cf190432282cb19ca1bbc09a4233824a14fc51488a50a3e231445282b906f2066421d823304bb24541d883248467241415c869b0466040c672861505fd0856019800b0a7e227443e887f0a3e0af43398807102620244078a2513c629cc3a683790f6221f44478889106a1a6c35485e70c5a18cc308861504b6226c67286690466226444a822b195a15bc69c8c88824b28a4471408d808e002c1a8835506ae0974046891d015b229c4428e8f0376147c3548e9f02e23a345ff408d811a02b41aa888706320d444fa8942815b023412e8215008e0d44056834306a20492063c51f0d5102b600582c906322b3c03088a5122e19cc28f8611101e031c747874d02060c9448a408d86aa02344438a291ba5023612e8215008e002c33988131012203c3a28a730e9a010c04683431186002c1a8867310261d144048a73101e1d34021808d06860c24056827d06e62df405b8266815b002c1a183090ce6203c3a683731a1e326439980ac8613147c45140ad86860d44056827d91463a3c13dc0f1045623e2056c67306e6202453988130e8a0d641ab8ca116ee3b4c779408d86e6343c1a8833306b61a6c1848a29108e2294462851f03763a3c49089d9064a245418780ad015609ec13e87e9011a004a187c37306b60d641ab835519321bf43998769061e0d3a192cc950d510c3e04085f7052207cc69343098a7e21f443f851f1d1e1aa42f38e8d0c66322444084110c0a22640f9825904be30cc05b8d2085ff242c12d826684bb09541ab842284ab0d1412a4043807e010c41e82bd04b90b963168631082e1162164c1fb110509565568a29152d058e37e87bf024e33fc35c825513a214146868163084218ca12ac46509f2138210ac033113a0d5c49981e5945238820e8c27b04fa1fbc0468bea824f18fc1724047957a011a084c2050d7a33cc0f2405781de19d440986e706ea) (q (ReplayFast.packedGroup 6 0x99460082750385010e0038639057a03a460a8cd30f661ad476d4041807e0b5402380410cba09cc49940418066001c01f811f167d00fe15e8047000e318c01f86530c72196c32a89b11386010402189b9183e28344bf8771078627845398c15117e23f41a989bf0b72036c28b8e0d0089010e0208c63007e195432d89c31362001c0238043139101161118caa808721dc15e84750089010601f865518c6196c4e189b1008e001c23a835106aa252c07286c9028a016a01fc007008e047c23a800b007e0104536819901260204173800b0a7e010401f800714da19d4409874510122784407874d100e289421d824f008601bc2ce80870bce068c02382d50d361a9435485550a9e13c428f851d0a22019c6a3824317de02bc13f88bb0f8202d610982e28127373c13e408185ce002c29f8041007e29b433a88130e8a20244f0880f0e9a201c512843b049e010c037859d010e179c02380c70101021e003819d057a18cc316861501e608ec63e4081807e01040038a6d034622da037c007049e19d440987450086201c512843b101e1d344f78a6d035606740d1800b0a7e0af4023806f0a3e147428888bd17de184413185d10c5a18c435f869704ce105c1148d5280df0af400386751026093c3a28043100e289421d880f0e9a29b40d5819d0346002c29f80470d361aa42f3862d0c2218544b288fb004603cc3998086808300fc0058c63000e0af4023869b023e11d443b80410cd201bc4a586991362020445f851f02a206644488379048e1dbc3b98a250e7e1af435d852f0c12024c4bf8c011885024e1e184b70cf50206272806f8082318c43b803f00160af4023800708ea02d4022c0e506da0dac0558081117e147c44886a911fa179c580809300de25fc0648045137d03260f98c0a80df19a443b845d078612dc6b88559161a16d417f864f0aee0e2c5f58a9d074e01bc24c409385f20b7a040c36b0cd2056c0d183790ee61c546b4897f078612dc6b88b0d0486020435286a90a3a153c5f58bc10aea17842444081960217746d58d8d0501010601f800b18c6001c15e80470d36047c23a89c30082252c4218833067e278c45f83790a3e06640a8404198c6270c0058047016a010408288bf0a3e1aa4022ce1b0a720b5a020c2bd010100fe0058007057a0b54023869b023e11d41a8835906aa01142ce8669007e252c426893d0ce6204c40486e70e8a29cc069806300ba0104454851f02a206f40db8b9d061e091c049403f808a19a42ce835906b60d44005853f18c6001c15e824f05aa011c19980c901ca19d44098809101e1b9c3a28a730e9a010c687804101a6018c02e86f70f420b9430480e3007e15bc328847105c6078c0eb82131c1e0e1c10f8bc4807f14fc45d851f0d522ddc74686070c66104401f40e3857a343c02382d50d360c3a069c2e7194e035439980f280830af40038675101e1d34687824f10261d14021880913c21b9c1ac835b05ce011c34d80e91ad20aa40d08cfd0396038c069804081cb03940bd82e281cb21dc19983350cd226fc07288bf1242147c74786a90bce3a345808beb084e10ac47e8dab03e6302c4bf83c3096e16d41f68577071600c417140e5937e265c4b488750cd2056c6cf897f078612dc6b88b0d02ae045c0c88bc081930d4419a80450cd2001c15e811f1a660c4410f80b51802383a05acc63136101161aa8045129621340648948808b0d440058c63000e093c02380450cd63c3407d8049022a039405a867510261b9c3a282a90086032445e851f1d1e08ac6568013003a342a072c047049e01143358c63000e0af416a869b01ca19d4409880f0e8a1d340218d0f019225940e589bc81cb02044e14045849e0d441998f1b066a002c6318007023e34cc02280b510ca032417d40e399f2120420d81331931032615e80070cea203c3a688130e8a0d6c005853f0c2218b431884171802080a05ac047016a02e608288be816b147c747822b195a2faa022c351049e0ccc78d8007023e0cd469982fb008e0d641ad800b0a7e318c00382bd05aa1a6c3088045010219d440388131012203c4f786e70e8a27843a680c11a1e18b431882630bce105c354860b040613c467c80e9050e09ba040c9bf010223f2056cc011d39025e18d8241175e16fc72b86210aea0b2c7114047808e02a41b780470cba1d5c63180470caa0c0a032c1150435001e04b80070caa19740548065123228a44994065812e001c32e80a9015a24046e0831d00c902b66308097800e195432e88850152220c631889c811f12e4135406589820192046c0b50d8e3792003c0ad000e02343b98a1f0536023a049c949128e377449d408f8066023a046c007012e02345388244811b02b4003808d1185023e4a5833b0191023619e8245110e29c44644007815a00cc0a689e9008e041c005851f01c605e4019808d01720394056814d0a7e0a6c40389eb0336024c16082af011e08f4461821f0536201c4f5819f101229cc512800703021af435f88f50c7a1824308862711f6199c2d98a1d102e160c71a40078536201c4f5819f144a10ec4af8006811f238c538808e8127011c046800b0a7e039401980ad029a05e4083829b100e289421d880f0e9a20244f089eb0d360de40ba817d012618540d986bb0c5a18c439187270d2a1a5c20b877f0f3e14246a3417d811a) (ReplayFast.packedGroup 6 0x1dd4539873f0e9a162412f83d30c65011606c89288083083406b403f81ba19344864007802209140088047000e00fc02086550cea002c40388131012203c51289e314e61d340228087087603bc07080ed114a147c4718845120a0aec15c8b7706f206640ce83b1064a245408186150db21b4402bc1eb0ace1612022c0410caa001c33a880f0e9a20244f088130dce201c512800b007e047c23a835106ae0d6c1ac804501de0e04651805706860dcc1ba812916ce03ec472853f00ce23bc47d820500b5019e33482410621016e3088cc50c6202dc6774057800e010432a867510261b9c02280ef1946047c23a880913c20e041ac835b06ae1d643378011065a015c49280cb118d015e08f835106660cd4153829d03b6387418580fb00ad011600888e3008a093c0208011008e1954005803f114a147c1a8835712023a3c1928915066a2114485890506b20d6c0038675101e1d344048a7313c2204c373811f05722ddc08186330c12184448b866904820c4407d8d3300ce16cc4848c3308aa07ac5234045808200440238655001600fc452851f06a20d5c4808335066624844ec8847000e19bc08f832d054e0a740ed8891124e3a2c3f440418022010432980a90cb619746e089191202245c04b8007008202a40088047007e229448c81dd122606bc32d89170cba24046e080451d862314359837912121dc46418a73122a0d4c4714045807e011c0088007023e0d441ab80410152196c6e08919114a240448b8333066a07743608913012a01ec3598909051e1a1a020c0110066388201fcabb0023010432a8675100e27ac008803f00b607ec13480410caa001c33a8807002200fc022805b010e204c4f181fb018203b415d8a2513d6024c15782b9017a02c2060c9370d32338205ec6550cea201c512843b13d6202417180ed14e619540f1820f11ce23e434c805108f20b4c5b040b185720882049c05b03f60de40908093067a01444724093887624dc058891c80b707ec132403f808a00440208655000e19d440989e3001600fc023869b023e11d445088c90a3e0d5466b819906f20ae4461404592ce004602086550cea2024539880713d6011404982df05c60c4c0f1820f0a8609a404980470082016c022808705c6083c16f8313000e03b432a86751026278c15d8807144a10ec197880914e627ac005803f05aa1a6c00889cd06f20ae471a834f11ca1da437e815d02be04040c1401188760664090801101630bcc6c7864119be008a008c2df06260b8c00888a7029e147c0b540878caa001c33a880913c2204c3738ca319fa021a049c0070082195433a881313c6011415d805b008e203c3a6800b007e20f446588a10a3e1aa42f3808701c203b417188c305720de40588199033a05c40b58957006a053c0e287b6810f001c32a86751026278c15d8807144a10ec40489e10dce002c29f80470d360422022c05b008a011c0208655000e19d44048a7313c2204c3a586e7001600fc1a8835706b60d640438093015f229c490809f80220b8a049c31300c1021e19988d1107a2284463851f1d1e19a435488c30bce3a3415c8ccf1b56104411584330622236c07d806701da0b8c0b881e3033207344fd812c80cf2c9c09586431d3206ac400405b808a010432a80070cea20244f088130dce278c4038a25007e068c07482a91a2233f407d805b08760de416682b91186239418986691c89016e1ab805b03f6108a02dc03f15f1011602380410caa001c33a880f0e9a204c4f1800b007e047c02d80450576019c16f8313010e024c45e88fb0a3e0ae41bc82e303320834103816b029e1f3a049c6550cea201c4f5895f144a10ec4f7861101820bda043c8e51262229c15c86110a3e3982022c35106ae0cd403381fb114e2864472851f0572011435440818bc6077c2bd40678cde228428f86a91186179c15c8ee280b7010432a80070cea20244f088130dce278c4038a25034603a46888cfd00b60d5c21d82cc80b7010432a80070cea20244f080e919fa204c37381a31a22278c4e68a73100e2894023808700b610ec15d83790572019c49886110101019e0338e3709e22d8c07b405b810e016c00380410caa19d440986e7055203ec40489e101d233f40d1812f1a22278c4e6880f0e9a1c744038a25001614fc50f835106b60cd40a48093124a24c430883730c6202dc0b1409386262bb2043c05b000e010432a867510261b9c15480fb101227840748cfd034634444f189cd100e289401f88c711a2237433586111e1a0d4415d808181ee1afc679812680cf0c4c47d82dd01ea083c71a405b869223d2022c3330bce3a340228a17126101161898dab060d0106003811f008e0104022803f11be24cc32e800b00b6019c4e488bf10ee02040de88b314320d7a040c51f05c62e54704406f85b60f54297864f1a321afa033c041008a041202dc0411362011601f80330cba2aac463404198c600fc0fd88de807f001c08f824f007e0104021c66f1831010601f8007057a093c020800b0c6e196c32e85a9174a247c4248925126624b40d78043183e283449187710ee61dd43bb85bd19f612f41e189e114e61c5439f874d0f9a24bc04f80c3017a32ec3c98731008a160c6ce8586808b0e341f883eb009e111c68480d4808700fc020800b0cba24b40218933000e11d41a8835b06b2))))) (q (q (q (ReplayFast.packedGroup 6 0x124c44588d28193025c03dc02700f6035470f84b318f20f1c064866301ae11a41a282a315c1035e23484f515c103560648e7a81a71d5448040cb86763ae203dc07b004e032406580d70cba00cc074890f1b9617142df89a3134a3bb447940cb8192034c01340c9955601ea05ec3491169023e2ee833680f7037c047802700f6001c05e88d480f7037c0478027017a01ea053c00701c901ee0238027011e071c03d80f5000e268415e8451019206bc05383bd0c221a8c4d24045808a2692047c0df004e035404780cb118a02a400084b3068a2b8c45040cb81aa037c00380cb11a9023e04788c5015200cc70f88d4811f198c0478e1f062e235446380eb8cba00ca072c90f015203a206ac04701be01ec01380e501ee03ac2598ae315ae323c15e83790eee1f3408080c909560ef406a4101852e244a07bc0cb01d503be234848681d703d40318007057a268c4308955134228340d78451185a1dd44f38a23014e0e442c0874d0a6614c458289d081cb037c01380eb1296387c00380e481d703ac07740f5800e25d2077c6c303c208da075c6c304ed037e03d802701be011a074c001121d039619f885481bf037c0728dc512ee235c48880e9035e26aa074c063057a0de4516877281cb25dc06f8dc51356235c0d78063057a30a2070c0d9135d037e06980db98c62e94019899e80f7011c013835500f6252a05ec4690966198c328856f078e03bc28c80e080f70d5c05e8aab00f6035c25984691476093418d81ef1201035e331809301520004019808f063624a203dc0bd15560d5c1a8811f00f62aac069cdc10066037c48740bd823e034c06d80bd121202a4019897509662b8c56a40bd823e034c06d835701ca12cc2348a3b15c63a0c23484b31202231448988a5017a11446e683bd02c2035c3e440e5812602a406fc1e10001036e1ab835118c60cd406d82df1096286436186850d82001c48384691251036e1ab8c6304e1034e1ab835101a6047c6e0803301b60784000807b80f63c2a06dc11f11c60d0c1a48901121e01b445240d386ae318c495407b925601b63328525066a1aa41998d331d1a36ac188402f895e28fa013c303004e034c03d80db01be26cc0368d57006626a40178321199501b618d802f00da26a4680803281bf17144d9866301ca355c01980de81cb198c2e281110882039206fc0df135103966808033135212cc077407b81a6009c00389a901b61714072866301c60f1c2b7807a81cb034c4d940db81a6001c4d4802711c2036c49a89b30cc6036456389c481b70724069c02701a6036c07285c501d212cc3318ec081d30d1c09d40e581b6034c01380e501d211a43318c79055a0f1a074c0e91b7603aa074c0e91b7603be234808881d30d1c41340e581a6009c25983c501ca03a425980e501d72e9414989ae81d319842db856f054a290432840e5868e12cc41340db868e036a071c4c508d236c45098d7881c311a458688eb13a9036e01380db1b8e29fa06dc0d3098a009c023811f031a0d2c1a680db1d6e24041938df701b2245a06dc8e501b623ec06c88c281b7131433085b70ade228c51f82e308d20f1415240d58a5e36c2069c0070809030600388d4811b243c6e08032804f2af40468047023e009c48d80d30966318c06083c701aa23841908e2281ab011c08f808d01a6009c48d8c6301820ef449a83571302035406489ba81af018c3c78a4307b103564c0804706ae12cc2348a3f11820af40d183790ee61cfc6c340d39366009e04680470682252c0698027096611a42438a7e804f047c488834d06960b7c631832111420b8c013814f14c204740c9892081a70d340468047023e093c0c68f01096611a406083c701960c9c4528a3f0a55032e23484b3090d032615e8bed0fb22832061c6651bad03062598663130902f625984691b62321c271848e811b023405bc0a900662a02046c093016e030c32d865d000e26940468928816f02dc023800712ea26a44d188d50182268422885f3057a2b146df40b7817a030c32d80b70972024c1908e23018f001c4d240c38066174a05ec047017a001c060c1e305c6243a05ec53f017a18dc00389751352268c46a85f301d6161205ec033121e260c4aa89751352268c46a86930be636fc39d873d144a29cc4fc8cc11bf61a7c1c8834d0a0e13746318b9306ae24a205bc007133d021e1d98494808f021c0238e20807300e41c24097800e269a04ac0d91269021e0238087012a025c054800303c22af2058c64d091d025e04b80030662371448d40978cb619746e089170612240204ac087012a02a40198003068e07844d44095808e024e003890e810f011c534405b8c222d743f387e30eca20b40cf8b9b0d7d011e00382df008e227418a89330cba000c6ff89c711fa0d2445f813f1391011e1918893008e0c8c02d889f064221fc18b8b9f010e05a433082ed0ade0134116807b9d920f12023c3231132016c44f832110fe0c5c5cf8169010e022c023887d0a4a123c24a8ad108da1aa4171842b007232243fb83b90bb207546264047864601ec44b8087062e2e7c190887f02d20af4442835703520de4440877114e607cc2fb804714de1622043c32309662252023c7750e9a1dcc39f82bd03e6011c0818259111a182410f8c4c80f70c8c02d8dc5113d016e1918a9e808f17dc0f987710ee6) (ReplayFast.packedGroup 6 0x24a2036c007069223ca02dc005087619540f982b104b20de412f822702ea02ca02ac015001a1fda023c357000e224c4948a291b7900ce00286550006002c4494005800223f40028001006200cc23a869b069210d2022c2f105e608c41178b60806700c40008a6700023884002807b0002130c0198047023e02e416f82e3147e0cac2368e088067000447e800100f600c40028033008a0d2407b4045875214645b54033800200cc45f804500622f3c0024045800223f4000808500f60004018800509861a6c23a8033086a22fc4df8a3f05c61aa45b68ad10c9a11b40f185e7071a0e8c1d587ef0b12181c47e81d50fae17643fa8ee913863b3c6a5403380020412018c0010605001604b800180f600c425e803308d2011470f8c790786022403d8031008e000425e803300aa011470f8c7907860ef4331846917020014036834500b62dcc45d405b8cc611a402d8b731179016e1ab805a80db011c03d80010062198c25e8b81006601540228e1f18f20ef41e181ef000b242c4228905122e2454480891306ae06bc002404580f6000401884bd0cc62e0453f4033800200c4331807b097a2e042e48033000e372c0724033800200c4331807b097a2e0405b8092806339ec555800180f6011c0228001099200c4234806d18f20ef41e1803311b2231c1ab8089035e2374465883d11a2236c002cb5d000a1f8c3b787f1105a0aec4e68b1f089a17d4577403380f600c4023811f008a00040368c7907860ef401984c900fe01bc1938c0918be0f7c6fa8525035e02041ab80d280df01ec0188045000231e41e184c908d2022402380450066000403d84c900622b8c647806d18f20f0c03f83bd08d201bc040c5a9057a28343b7877313d62894002873f12ca21c449889bd1a5a04341b2805d01ae23ea036c001006211a403d80330cc61324022808d00da318c4628081032e148428988eb199d02060408828811b03d4343406d800200c4234807b099201140448047008a01ec0198031000211a433184c900da318c053808112961a6415e8a0d0ede2894065408188d219445b980810af600640ef808b0485020620685e303ce090a036c35106aa252c3288081066500c603d80010992011c08f808d00da0c9c018866118b900c603d80330002011c08f808d00da011446b8475079200c4048869b06ae3a14480893103ee0d1407386a9057a179c637406d811a01b466c8047006601ec0008095118a047c1a288a10a4a19942de8dd50992030a036c00100f602545ad85bd00660234036857d07522acc35086051d5211ac192834301e101b64d680c500f600cc00080c1008e0af450687730e7e025404684c9023e33c44888f0b12963284292806d0d52087c247864f05910316000866500f602542de8dd5008a00cc04684c9008e047c48981010a4a0cec4a580c380da1aa440182f915a23132060c04700020234019811f06a20d544a5806d1e150256022807b006600043328047011a047c1e48031012a024446288db11ba3bb4461409188ea029c03d83cb008e0af4506876f0ee21dcc3ba8a2514e61cfc3a6843b12b226bc48889ad18b607dc6968cbb0121029e75f89b7122626d476985e7068a285445c4095808e047c1a8835512960cd46998f0c811b01ec0008033008e318c5d288d7011a0254053892b00d60af450687730e7e1dbc0868a2513d626b44328959057a06bc696836500ba035c47a40a7808a26aa04ac001006601ec1a8835704ca0ccc09a80951d5615d42f08c4c812b132456886a916023132046cc6301c224aa018c4c90b8600c203fc9b701b224b2037c03306a20d5c16f826504e20ccc33f80810ca10006022800118c6029a000c04500f6000425e80470182001c04689a1125216f41ab865d057a28343b789eb144a01ba000c04501b60002022c03300f6133c3618bf91b8a03040468a5f03c2024a019c0450c3e0114470807b1e0612f4331807f018624d46ab8357006626a42348c79077a0f0c07589c501fe270203fc04500f63c0c00389a9018a318c04a404594fe01fc03d8f03097a030c02280eb0696230c03d8c79078611a425e866301d2281c1718c130922078c28a838d01c6239447d88f90ac610a473340ff9cfe316429787e701fe129a075c6c718a5038e1a8835704ca323432885e30665011603d8f03097a01fc0618663008e047c1a0834d129601142de83c301c603ac32784710b62126c08c813503260cca075c3c3153a128c50c81951712061a071c8b501d6229a022c07b1e0612f403f80c30b5200cc02288d480ff29fc03d8f03097a0d2c1a6807f08d228fc4508c6311ca036447d80c58b7a0f0c071407f800e318c494865d020d00c61d483f107d6031403f80311b15041e0198404811b001c02240019b82000404640f58b7a07e2074c34b01bf0d34451409591c202544e240c9800e23ca03dc07b11fa01ec013808586862462013c07b11fa0a64064808501d2009c06f807b0d36011c08f810503f611d445f843503da0d7a064c08501d201ec4d3800b0cba07ec499408580f603a402380df004e047c06480f5010903de23a869b036903d62348a6708b623ac3358c18810b01ec4df8047004e01ec07489b9035e237c4bf806311fa035c19e834906a20212074c07b01be009c003874281bf01ec4d840d7856207cc4f340d585c6)) (q (ReplayFast.packedGroup 6 0x41e32e810681a7197406941058cba04120c1c15d1319060629f81c082ff14fc26c417d8a7e14f2005c539001505ee288800a82f3143c005416b895e002a0b4c51d0015058e28d800a82c3147c005415f898e002a0aec5190015055e261800a8177181405d41518002265c054814d8ce6203c3a68d0f057223ba023c0470ce505260a489ef1df1052e1ab843a829310e421e859e81030204096816a8197104c1cf80cb08b1002e374800a828b0ea46c58a41092503a600f86508017001447b866f13761954005826d1341029e12b8650802f03a400b8e108007000c05340e78006039a0a1c00310b500e600180388243000c090413f80060a2a09dc0031c9104e60018408826b000c1c5413380060e22097c003120d04b600188b28157000c055412b8a6633942a44129827204a40018007106e2032094c003000e203420583fb06921ed2093c53f14cd03fe32a8004818f167407f40c5818a031a072c59d01c9019e03380c680c301840634121845a031a01dc03b018d04666f880c6822f28740634115900a031a035c06b018d04462d980c681db35c406340bb996e031a051cd4b018d028658780c681332a7406340798786031a036c577018d017e12080c680b3199c06340558b76031a026c5c1018d012e2dc80c68093167412540458b6a031a01ec5af018d00be2d680c6805716ac06340258aea031a00fc56f018d005e2ce83c6802b16742e6400d8b3a19b2001c00510ce000c04c80a30142003453184af002a00bc0268049094a01b4297804b05ce35841b88699066a2e72006c475022d000e00180a10132028c0258045058a211c16882cf0c8e19044338659002e015433a88110f9a1e444048a7313c2204c3a286e7100e2894088800d002a007c01e82950d7a0da417480bb06f6016407680250056298c25882e310b201e44c840598146028404c812b00b200a442c84810962298a01ec0a10132028c025804510ce196400b80550cea204c3738807144a04440068015003e0134024852f0a66001c5318469096212b442c8667018e00f40d7804b05a20b3c3208017001a0054094812f05d2016402f86bb0c3a0dea01ec8670222026405180a1000e298c2588859009a14bc0248469095a199c0638017001a005400f85330a62012c02282c5108e196402a867510221f344048a7310261d144038a250cde046401e84f117060e3408a41198056045603c82e2807b012c16882cf058a1904429885d007a005c00680151b1e1b5438480f9034a1534229844906f61e9c4ef86190d75011600b800d002a011408a407983c6012c00a8079150a049a03cc06316210116433811109622164090804b0cb2005c33a88110f9a003400a801f00f20464022412780d221ba022c017002a003402580550cb219d40908867022212c442c846910221f3440389eb003e049c025804d10a62174024804510e6199c31d84ac824f005c00a800d10ce044425888590096196433a88110f22007c3378b83071a048e22883dc8243005c02a800d002a06bc00f40bb835a02ea016c233005a160a08ec1ad0a99044602586590cea219c00b800d002a04540268049094a14bc4038a251462044408cc3570095000e001804b9096028c0508099009a012c024811906220d44002865510ce047443d800714c611a4256829b0a5e2f5208ec8670092001433780a301420264026800714c628c423484af095a14f42718a668233212c3358866822f005c0068015022b001c40641118cce3474063c0c71de904362788bf0821714fc5e740b393a202cc316410188d212d424740c785662714063810b0a4a0402046c401011a054c01a8eac82170acc4e2810d0002299a063c0011386043406389310cb2042a086c10d0203040445e410d8022269401789ae80071964001410b80162692084c53f0cde299a083c3670219041634c8a50818f0bd40848007134a031c08380c111ba11b400089c3020a26dc28c848f11f6130c15880ad12f9041e0638007134a11b40078105136e001c4d281070986042c45e851b09260ee401b842b05ea1aac2ab81708217001c4d2810709860d344e285190d52124c44583b8820f123c51f88bd0a322b62063c0c7020e0426514889a820f04144db82b3138a1464083881310121d145398101117a0b8c0fd88fb03c6286c46e82b1137a310c4be86a916da179c21f410780023b7a082c2f50a7e00044e18655001626940808bcf117904061a488fa81ff0c5400c810b190a0c2a07bc5e70b1103d665683b3043a004a075c20705c503a603e84b50632044c0a140e787560e8c4ca40e591f22a6c47d40e3857219e4405863281c3103c00e801300360e141c4848c81b708e41cf87830e6d035e30982290b49034e34c879c81971e043d240c58cce3b22061c00711250006337800081830c4c55440b98686220a05bc7d7143e0d4c33940b38d721afc146860a814f084c1058388812f06fc001409582ee05fa048c44b08aa048a017c469005d023628a8e5c8113124461b848e810b0a0c1428584810305bc05f816a808b017c02c804480ff17dc65a865080f707f42c2406f82ee3b92036c4eb14ad016e1ca8950808f201c5128ce28067001c449803302962352019c00711e6001400389a30caa19cc409874513c6201c51289eb00da224c02380330a7e0d0c02d890f1452) (q (ReplayFast.packedGroup 6 0x2af40398a14818f001c4798077018e0d1445180dd957a180c50a40c7800a15f400388f30156230c03b80a905aa031c1a8836b0c42045c3398611034e201c47f8a250d7e14bc1a28adf07fe389413d40c7800e23cc0558077066a15f416a8345157a2b7c11587af02a603c2052c11b1a6602945bd4017802e230a055cacb00ed00e601c82e280ef01dc47688e303f600144618a291102023e17181e3004d01de002865511c6001c479812500ee07ec461800511020b7c155808f04ae0bf433c8807144a210c473833303ae031a047c00511c6001c479812500ee07ec46182ab01ba082c47c81d703b200640f188810cee2024539808f0a4a28542f3858901560e340ab8494811f228c07e808e81bb238c00388f3024a01dc0fd88c31102031e04d80ab800a19e440989e30131026e0ae8157091e052c24a4099857a00143378ceb141a1a9c51e86a5085e0d442898a791d1a306a047c33f11cd023630e822906b2390c13386be8113082c6b940838ae6041a03bc8ff01be001c47988e305c6078c098803906a2020c47a80050caa11a42588077092204fc1c680e48107058c0ab808280f3095c24785210a26046460d407780b212c42478515007b01e404c8077141100e6002866f05be023401c803d0112082c10987b508da053c5308143026e058c291817f183612744754089807a00e4476808d03c6001447c88f508d212d40b5888105362024539808900b2046460d888b0a46124c354838d1bf623fa044c005053620443e68807144a19544748841153608cc1c68391092613c429288ff0d262e4c35d85ef025614c430e81511842047201ec09b00720b7c0468005041e082c10988c30f6a11b40a784910112298404789210b1e274c07d83011cea0cdc47286790bc2201c4f585e500b20f1401e409b8072062c049c46911e900e60f180050072194c049813f1bfa0e34072809780b223d201cc039012712c447a40398072078c09f80050cae23d452280e48073023447a84b108d201e404c8a09007206540be81628073001432a808d03c6048447c848f092a11b41c6803901ce075c33980050caa201c4048a2514e616242c385e70c7a2eac5c24083891e1254236819b066501de0ca817c80e7180c12440498a262c2a01fc15f028e057401c84948057043c0528315005600fc16e402b831200ac0878315023e0b84161813d028201cc26580070066082c406403f860e0c2c024825680570c54087809b023e003c01f813d0282020c1f383e307d2132c03b830b018e063c06e864f005600cc401859280ef0064052864d1c3a03740c78306807f026c0c2803e802f060418c82df048a0c643358113061a017c00b8077068a024a03bc66b0632044c598836d1cae02ac03b81870152025c09e4187860a22920c0ca291cf505ce04b8180804b00942ec80c50229059e327802e828b171c0a2415b88da04ca0a5c46d075604ca0a3c15f02ba280a01ec01f007a00ac4c48e6280fb01f42658146820f171c54640e399d6057205ec74d13ca16240658632804723cc071802311e610bc05e4023804610146a889a881c70d2c4d440bd907602f428b86a6816f114407140b383e60ac45968aa3162d008e00288f3004624a432c8e3906ae00cc1a589fd13520d240d781a080530ad40f985f7025a0a6c05b8807102620243fa882d020e1d14539863304be32442c48451089a115c014863d073e1dec0c94023934623cc2fb886112aa38e40fd88d5016e1dcc3e487f5105a18cc3168655006604b41a58a0d06922c140d7844d0d6e0d6c45a80b30046152207bc0f70ce504b614d80f7816e204c40487f50e8a29cc2fb81f3056a097c2c4863319ea00a41e980ca817f016403c8ba8813b03fc33980048047137434b83f709b626a4278800502b603fc43082b1017e268c019802303e61eec339850d100e204c4048811144a1d1453987cd02e61af40f88c43030e1e04354839f01ed008e158800501fe21844d181f30ce6201c4098a250e8a1af414a825f06b6052c02e80328013054c7478023013a04b400440bf995a08ac41d409d804623cc1a1816711e602740cc890f01360d4416f837105360c4c40988d513c628ca011c8f3067a250401180bf0259008e479833d12820d0c4878337053e06ac13f82e3004600d46c18219013607ec1b841ab91e60cf44a0834b13520cdc14f8e3d0501045e12b8116834f1a4c7948c5a8343060c353419f8686243a040c153010106760bd81690025066e0eb8038832f11ac0bc89ca82873ab4456816e803732b4115801a80cb2b440624023921e02d4171820b101a053c4908337053e008c514814308be360a011c0b505c6082c406820f05be00041958065133d0046008802281e700440794193802238ba0c8c011163d06360088d9a830f004464c41518022292a0a6c0110f25052e00886fc8293004436c404983aa012208bc05f022d012e15a8e9c8027006c00e8013025100460088655029900c6025801f15e100460088030808f05ac2474011800a004432b80470002265c008863d0c6a0522013c2bd1d3900460088151121603fc0a68026802300440a8890a80230044002865304ae2494794814a8023261c0088983030e01e423484a914120654045848f02fa05720c3c4b1130d05de0ae86a68167350c059417582ee05d2046c5150119) (ReplayFast.packedGroup 6 0x250400889a300a62354044800f195a1aa4302801314e2006c0118e3906f2002400e401180a62354538801b0046002c71c80050caa255443085f713fa19cc4038809101e27ac539874d05be18b477483130c2a24a400880f30e6601ec02b823480f70bc4768807b1b1d002603f894113520024002402380a623541ab81fb1251003e1078023033a05a435080910ae205942ca800f076d014e002805313460224049c12d001502266de80231a260012029cdbd1352001403f89410cde008c675808901221aa4656860510760024029800a812306740bd8161048609fc05a880c8113002c4d4807f1282008c002866f19d6014c007822b029e0584756407f867a002a03ec46b02be05e4247407182e20062037c46b014d01b628a801880a70d2400c404f88d212c4732402182c6006200ec1a30033007445d800b00420064407874d1dd100ae26580708043000414d88be803b002c00e88a70686229400c8aeb01b2228200ec343114a030417188a10562006400088bf0686229414d88130e8a1b9c4f1801d0cae001c455883903c6082c109825904be1f041148225009e0334010887d00ba28340f886d10d96052438280f900dd0086029802b02e5007600e834b1181007600c8007000222fc0c182b90c220a6c407874d1cc1006656f8001117e0a6c4048a73000e22d4005801905c6078c00e820d041e056c45d808900fd007600388b51142007410c815b011203a200ec2b9000222fc14d88130e8a078c12c880f0e9a202453980071072008410988bb020617dc1a9807d01ee00a40d88d5d052200742c4401980160cf44548001117e001c41c801900da0b8c103820b03ae228445d80fd0052095c453408980b222da029c315175900ce51289ef0cae18447158053006608a43188aef057e094c2f485f5032202540a8405d80ba1c6a041c023121d0206353842f0d4a2ecc74687b880fb17dc581401b80ee227c00d80c3000a19bc0058349021621f203cc513024d01de1a5800a8037002c067801b14d101ce1a1800a8037030c03988990016006c0b64073801602e42fb80ff000a19c44048a730186057423a80f710fe0b8c0f181f50b1211b46ec406782ba1aa202fc00105362462029c61108a211344f78a250066014c35c863d0d2a167c0a68dae80a718442288457089a14cc0c685691892372406b405180da04d201cc5fb0c5900ce2988dec805b0244319401d889a036a00dca150456006c2c882e28037149407a8cad043a124c00d801d0265005e05f800d80b200b2005c01711ca0d5c006800711e600cc00588e7007229fa023c469008d00ce451800d00a500960ab8196801b001c479800b11ce0014337801700be0094471803300a21aa465680730c0a00340aa80f511da02243da82dd01060caa028c033110200944718051002e001433784f10a26057429086a1035e306c37088ed1cb63062019c02511c6001401982e31146082c044803f08da06a46dc84f10dc223b4265813e80bf23cc028805f0d42019c303800d11da01dc47183451146281c47a407791e6014402f86a100ce0034476860708560014337801705c62e8c16f8493065611b409d406780a2017c2ed86a100ce024c328406780a20014337864d19d6123c0b588f480bf0014028866f01c61aa2028c6a500a223b451e88a3000a1a9c086817680a3179c00588e7147a228c0028d9100e623e41a288e3085e306c13c85d905be0b8c0f182610466044447a400b865e002c435404d863e01f2005c33f1146032419d8525002e001433788e30066013465682df00160cac476820f0289013619788f50a4a2dd423488ed0926003401b8403081a05c40b783b9030a003c0ac40338a4a00ca006c00b0d52181c47a84691115002e00588f508d2124a005c01711ca00140198881075e002c47f829b10221f344038a250d26013423583cb0cde025c0068611198a034c29788e709de389450c88a3025e05ac0d285010fa9002e0268033002e0014337809d101e1d3435485e7012e11ac1e5800d1b2a05ac0058b6f143204ba026c46b009a23fc328858b0d5101361c683b308d6001414d8693100e289402688e70ca2007c2b98139198e13ba026c01711ca001414d88110f22201c51289eb00a2041407d852f11ea129c25687dd02d500f600182e28067040447a402d88d212c401e401780ee005c47c80c9157a009616a8adf0456091406e85250102306a00bc01700ee0014054867310261d1415e82d514fe2df40128881101e1d344048a730afa2b7c0198a150a4a179c6fc8633071a0f4c5d188ec804b001c4798005002e01dc16a80a90ce6204c3a289e3101e07dc15e802714fe2df4696834500ba228c50a80990bce02f200bc077157a01dc05480c711f2001400b88ed0cee203c3a6880914e6201c4f7800711e602ac461866f1d0628542928a3d0bce33ac58080250ac618445ae8583079a18aa012c25700be0094303842b005a0454327888a805b05ac6fa401780ee037c47f8017000e23cc0558881018e23e40028e83147a02a433a881313c6230c407874d142a0f2c2f3806705762024539866f19d62c040ab804d0ac618442c1802d019618aa026c25700be01340b3807880cf179c4ec835106e63a3c74689210c5a306c503811b0c22019a06fc34700ed031e00388f300ee031c23583451146)))) (q (q (ReplayFast.packedGroup 5 0x78c016893b004e2322016c2e3145201ac19a83330d52014c0eb8e8d01aa36ac3268469014a0c42015c06b06a20014337826506661a9c16f82e30656075c675803e80430d5c1a8802903f602bc1324017804207ec0068021002e00b4015856305be0c7c00d80330092002a019c35106ae099419a802900a6027a015c00f135a00a40358b70802f00b4007802b002e29c400d401780660d5c00b892a80570c4c0308351001e00ac00d802d006706bc00281cf001500b600780eb0135008600680050caa00b4338800f00ce179c0ae81570042202453982e309161252016c02d001900be093806b00530d2400540178962005c032402191b6008400d8029035e00143378a6d19d60d441aa8081128d00a604e880f0e9a236c010800f02ae057403385e7057a18b43088ad1005e095c037815d02ae2b4424a802901cd00be021800480430084016c00b001e0014337834900d6049a010c021001e132c045800502ba00440588ad1071a039c51482e3005224bc0f18aa48053026c03382e30bb2075402283df005d0086005800f004204041a4806a8043003c23a8005135a235c4328028801b003c4e0802d11c201044c08033004223fc2658005069201b45148935016600344d94021936607fc01040338082001432a802d0ce6203c3a688130dce201c47089c1001e227c019804c804300845b8404d88ea024c0024033809a0d5c49a8005130225b443c89b3096211a43358de9006603b40288650809b06bc53680048083001401688e10082023c44f40418796003c4d984b501dd00b6002800f0caa19cc40989e3005a01341e8835706f20b7c0cc831f113e06bc0d180410042124c01b8070805b001432a86731026278c127800f05be0c7c0688357005a0de4026c2b9001500b644f802d035e01040ab807e808311b402082e2805b06640d1804d113d0066484802d003101260d780050caa19cc4048a731026278c04283788033144c024834900ae006410e4049800a24544888513096201241c6805f0ac62cb44048a730e81017e258851315a2013e0628910805b022400f84db120a2114003800908d6144c053890100be203c3a68357000a0ae432a8807102627ac51289e3012218541bc804f16ee00b2048c2b91cc102260038611057200242898e61000a1fd450f8b2c810700241a582b90692246c316806b16ed006601b801880ff0084247406d80da0baa03dc021092900660b7801880d7149400c405782a60062029c14f0031013e32e81748047013c035401d82b6123a008c15f0929003e0038009800a19bc004869b068e1b1404140098016067c0048773143e0272004c9a900fe) (ReplayFast.packedGroup 4 0x940ab805f008e0382008c02d00660044010801b0046002c0f18039003e012c46b401f83c6007c02c89f70096013a008c01b0066002c02d801f0cf2203c3a680390022031446b401188a2004415a838d006d00e600f80c512ed00de60680388067002c01d8343006e00ca01dc02d0076015400f803f008e01e40264061857a02b44c0403d88da00f2006ce97001900f601e800c806300c40064025804a003202fc0bb0019015602a800c803f007c006405b8142003202bc445001900ee01d800c8007000c006405380b60032028c0870019013e034800c809b0ebc006402380460032024cdb90019011e301800c808b084c006404384160032020c605001900fe2ca800c807316640064037841e003201ac3a9001900ce006801f009d00b603b800d003e03144d9402b95d60032010ce7b001a007c062400d80160d2c0064017901600e2008c063024601d433c400d801a187c006800f005201ac00280730cde004467580471221004603586a6801b003400b80210052003c03580050cde1a9c35482df01aa0b8c2f3846d08d6002c0f1813b0572173c67586791026278c3a28379033201c401b8433006a0044009815b00360cac2ec80a3046625ec62188da804f01ac08480048043005c006802100520d541a8800f000a00ac51482e30036)) (q (ReplayFast.packedGroup 3 0x14005801f003a003c15c8023002e0034470801300c1008e035802505c5005e00880050c22005c14d401f80560076007801980220014308800b08ea01cc33c880f0e9a020a006c011000a006c43c896d11c20ac433c8807102627bc51289e30e8a0b8c006808d141a07c40f1804506b6096402e8129029208941284013806a055c03d4011801e00040168011004605740af80510026003400e4013805a008c00c801300cd00660168023003e002c1a180191e0d008e017802c8027010402380128023000400840218082011c4ad4011800a00b4008815d0042008c012c043008a056c024402385c6008200fc15d0062) (q (ReplayFast.packedGroup 2 0x3c058848f15a200540018021007d002e008800d00ee002c00c80d903a5002e0068019005600140af803d091e05744a8400580160d2401380050026014c006401380ee005c0098934802f00345148004802703640084005800a00a40058a7f00d6003c0398b77016e2422007c00d0996015a006c0290036) (ReplayFast.packedGroup 0 0xe00240068011000a057c000801900fa00ac005814702ba)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478241 : (runProg 6 (evenMask 217) (s2478241,get4 s2478241 0) p2478241).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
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
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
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
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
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
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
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
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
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
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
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
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h30 h32 h43 h44 h52 h56 h58 h63 h74 h86 h89 h122 h125
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u64 := (R u63 (R u56 (R u32 Z3273 32) 56) 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478241 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3835,(R u1 Z3 1),(R u1 Z3 1)⟩,Z885,(R u101 Z1891 101),Z2778⟩,⟨⟨Z189,(R Z3941 u86 86),Z189,Z189⟩,(R (R Z1072 u69 69) u86 86),(R (R Z2141 u44 44) u58 58),Z3095⟩,⟨⟨Z499,Z4017,Z499,Z499⟩,Z1377,Z2345,Z3390⟩,⟨⟨(R u7 Z723 7),Z4112,(R u7 Z723 7),(R u7 Z723 7)⟩,(R u37 (R u1 Z1677 1) 37),Z2560,Z3635⟩⟩,⟨⟨⟨Z35,Z3877,Z35,Z35⟩,Z918,(R u37 Z1915 37),(R (R Z2856 u120 120) u127 127)⟩,⟨⟨(R u71 Z327 71),Z3960,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u71 Z1171 71),Z2214,Z3198⟩,⟨⟨Z547,Z4037,Z547,Z547⟩,Z1435,Z2372,Z3469⟩,⟨⟨Z769,Z4133,Z769,Z769⟩,Z1735,(R Z2616 u52 52),Z3689⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3901 u86 86),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z952,(R u101 (R u71 Z1997 71) 101),(R u57 Z2925 57)⟩,⟨⟨(R u71 Z365 71),Z3978,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u56 (R u32 Z1202 32) 56),Z2259,(R (R u63 Z3236 63) u64 64)⟩,⟨⟨(R Z595 u74 74),Z4056,(R Z595 u74 74),(R Z595 u74 74)⟩,(R u32 (R u30 Z1504 30) 32),Z2437,Z3512⟩,⟨⟨(R Z808 u96 96),Z4156,(R Z808 u96 96),(R Z808 u96 96)⟩,(R Z1791 u43 43),Z2683,Z3756⟩⟩,⟨⟨⟨Z160,Z3921,Z160,Z160⟩,Z998,(R Z2061 u120 120),(R u121 Z3027 121)⟩,⟨⟨Z444,Z3997,Z444,Z444⟩,(R (R (R Z1338 u74 74) u89 89) u122 122),Z2299,Z3333⟩,⟨⟨(R u30 Z671 30),Z4091,(R u30 Z671 30),(R u30 Z671 30)⟩,(R u63 Z1566 63),Z2488,Z3577⟩,⟨(R Z859 u89 89),Z1848,(R u101 Z2742 101),Z3786⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3859,(R u1 Z16 1),(R u1 Z16 1)⟩,Z894,(R u101 Z1898 101),Z2806⟩,⟨⟨Z284,Z3946,Z284,Z284⟩,Z1099,Z2145,(R Z3099 u122 122)⟩,⟨⟨(R Z519 u43 43),Z4022,(R Z519 u43 43),(R Z519 u43 43)⟩,(R Z1389 u89 89),Z2353,Z3417⟩,⟨⟨(R u71 Z739 71),(R Z4117 u43 43),(R u71 Z739 71),(R u71 Z739 71)⟩,(R u101 (R u65 Z1703 65) 101),(R (R Z2567 u52 52) u58 58),Z3647⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3881,(R u1 Z39 1),(R u1 Z39 1)⟩,Z924,(R u101 Z1936 101),(R u56 Z2869 56)⟩,⟨⟨(R u71 Z332 71),Z3964,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1182,Z2220,(R (R (R Z3209 u94 94) u122 122) u125 125)⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4041,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,(R Z1442 u96 96),Z2377,Z3483⟩,⟨⟨(R u32 Z774 32),Z4138,(R u32 Z774 32),(R u32 Z774 32)⟩,Z1752,Z2630,Z3707⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3905,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z964,Z2022,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R u71 Z369 71),Z3983,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u57 Z1244 57),Z2263,(R (R (R Z3315 u96 96) u120 120) u127 127)⟩,⟨⟨Z599,Z4060,Z599,Z599⟩,(R u32 (R u30 Z1514 30) 32),(R (R Z2458 u44 44) u64 64),Z3528⟩,⟨(R u1 Z819 1),Z1817,Z2693,Z3760⟩⟩,⟨⟨⟨Z164,Z3925,Z164,Z164⟩,Z1018,(R u121 Z2093 121),(R u121 Z3040 121)⟩,⟨⟨Z453,(R Z4003 u86 86),Z453,Z453⟩,Z1353,(R u101 Z2313 101),Z3341⟩,⟨⟨(R Z700 u74 74),Z4097,(R Z700 u74 74),(R Z700 u74 74)⟩,(R u63 Z1572 63),(R u57 Z2499 57),Z3602⟩,⟨Z868,Z1864,(R u56 Z2754 56),Z3801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3863,(R u65 Z22 65),(R u65 Z22 65)⟩,Z906,Z1905,(R u63 (R u56 Z2811 56) 63)⟩,⟨⟨(R u7 Z304 7),Z3950,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u7 Z1146 7),(R (R Z2167 u74 74) u122 122),(R Z3104 u122 122)⟩,⟨⟨Z526,(R Z4026 u43 43),Z526,Z526⟩,(R Z1393 u89 89),Z2358,Z3432⟩,⟨⟨(R u71 Z746 71),Z4121,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1724,Z2586,Z3656⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3885,(R u65 Z64 65),(R u65 Z64 65)⟩,Z935,(R u101 Z1940 101),(R (R u56 (R Z2884 u52 52) 56) u64 64)⟩,⟨⟨(R u7 Z338 7),Z3969,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u32 Z1193 32),Z2251,(R u63 Z3228 63)⟩,⟨⟨Z579,Z4045,Z579,Z579⟩,Z1487,(R u63 Z2385 63),Z3500⟩,⟨⟨(R u32 Z778 32),(R Z4144 u43 43),(R u32 Z778 32),(R u32 Z778 32)⟩,Z1757,Z2644,Z3713⟩⟩,⟨⟨⟨Z152,Z3912,Z152,Z152⟩,Z973,(R u56 Z2028 56),(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u125 125)⟩,⟨⟨(R u1 Z401 1),Z3988,(R u1 Z401 1),(R u1 Z401 1)⟩,(R u57 Z1251 57),Z2267,Z3321⟩,⟨⟨Z632,Z4082,Z632,Z632⟩,Z1553,Z2469,Z3564⟩,⟨(R u1 Z827 1),Z1825,Z2700,Z3764⟩⟩,⟨⟨⟨Z181,Z3929,Z181,Z181⟩,Z1022,(R u121 Z2106 121),(R (R (R (R Z3073 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨Z458,(R Z4007 u86 86),Z458,Z458⟩,(R Z1363 u28 28),Z2329,Z3359⟩,⟨⟨(R (R Z704 u74 74) u94 94),Z4103,(R (R Z704 u74 74) u94 94),(R (R Z704 u74 74) u94 94)⟩,(R (R Z1604 u96 96) u127 127),(R u121 Z2519 121),Z3615⟩,⟨Z876,Z1868,Z2760,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3873,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z913 u86 86),(R u37 Z1909 37),Z2819⟩,⟨⟨(R u71 Z319 71),Z3954,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u71 Z1163 71),Z2203,(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨Z540,Z4031,Z540,Z540⟩,Z1428,Z2367,Z3437⟩,⟨⟨Z758,Z4127,Z758,Z758⟩,Z1729,(R Z2592 u122 122),Z3663⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3897,(R u65 Z71 65),(R u65 Z71 65)⟩,Z943,(R u37 (R u7 Z1971 7) 37),(R u57 Z2921 57)⟩,⟨⟨(R u7 Z343 7),Z3973,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u56 (R u32 Z1197 32) 56),Z2255,(R (R u63 Z3232 63) u64 64)⟩,⟨⟨Z591,Z4052,Z591,Z591⟩,(R (R Z1499 u89 89) u125 125),Z2409,Z3506⟩,⟨⟨Z795,Z4150,Z795,Z795⟩,Z1761,Z2676,Z3743⟩⟩,⟨⟨⟨Z156,Z3916,Z156,Z156⟩,(R (R Z992 u28 28) u52 52),Z2033,(R u57 Z3003 57)⟩,⟨⟨(R u65 Z428 65),Z3992,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u30 Z1305 30),Z2274,Z3325⟩,⟨⟨(R Z651 u69 69),(R Z4087 u43 43),(R Z651 u69 69),(R Z651 u69 69)⟩,(R u63 (R u32 Z1562 32) 63),Z2483,Z3570⟩,⟨(R u65 Z847 65),(R (R Z1842 u44 44) u52 52),(R u101 Z2729 101),Z3780⟩⟩,⟨⟨⟨Z185,Z3935,Z185,Z185⟩,(R Z1044 u5 5),Z2126,(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨Z465,(R Z4011 u86 86),Z465,Z465⟩,Z1372,Z2336,Z3384⟩,⟨⟨(R u7 Z714 7),Z4107,(R u7 Z714 7),(R u7 Z714 7)⟩,(R (R u32 (R Z1631 u28 28) 32) u64 64),(R u121 Z2532 121),Z3619⟩,⟨Z880,(R u37 Z1876 37),(R u56 Z2767 56),Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3839,(R u1 Z5 1),(R u1 Z5 1)⟩,Z887,(R u101 Z1892 101),Z2784⟩,⟨⟨Z190,Z3942,Z190,Z190⟩,(R u30 Z1087 30),(R Z2142 u58 58),Z3096⟩,⟨⟨Z505,Z4018,Z505,Z505⟩,Z1384,Z2346,Z3408⟩,⟨⟨Z728,Z4114,Z728,Z728⟩,(R u37 (R u1 Z1678 1) 37),(R (R Z2562 u52 52) u58 58),Z3639⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3878,(R u1 Z36 1),(R u1 Z36 1)⟩,Z919,(R u101 Z1932 101),(R (R Z2857 u120 120) u127 127)⟩,⟨⟨(R u71 Z328 71),(R Z3961 u86 86),(R u71 Z328 71),(R u71 Z328 71)⟩,(R u71 Z1172 71),Z2217,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z548,Z4038,Z548,Z548⟩,Z1436,Z2373,Z3470⟩,⟨⟨(R u32 Z770 32),Z4134,(R u32 Z770 32),(R u32 Z770 32)⟩,Z1749,(R Z2618 u52 52),Z3690⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3902 u86 86),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z954,(R u101 (R u71 Z1999 71) 101),(R u57 Z2926 57)⟩,⟨⟨(R u71 Z366 71),(R Z3980 u86 86),(R u71 Z366 71),(R u71 Z366 71)⟩,(R (R (R Z1232 u86 86) u96 96) u120 120),Z2260,Z3302⟩,⟨⟨(R Z596 u74 74),(R Z4057 u43 43),(R Z596 u74 74),(R Z596 u74 74)⟩,(R u32 (R u30 Z1511 30) 32),Z2439,Z3514⟩,⟨⟨(R Z809 u96 96),Z4159,(R Z809 u96 96),(R Z809 u96 96)⟩,Z1799,Z2687,Z3757⟩⟩,⟨⟨⟨Z161,Z3922,Z161,Z161⟩,Z999,Z2064,(R u121 Z3028 121)⟩,⟨⟨Z447,(R Z3999 u86 86),Z447,Z447⟩,(R (R (R (R Z1339 u74 74) u89 89) u94 94) u122 122),(R u101 Z2304 101),Z3335⟩,⟨⟨Z674,Z4092,Z674,Z674⟩,(R u63 Z1568 63),(R u57 Z2490 57),Z3578⟩,⟨Z864,Z1853,(R u101 Z2745 101),Z3787⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3860,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z899,(R u101 Z1899 101),(R u56 Z2807 56)⟩,⟨⟨Z288,Z3947,Z288,Z288⟩,(R u7 Z1135 7),Z2148,(R Z3100 u122 122)⟩,⟨⟨Z522,Z4023,Z522,Z522⟩,(R Z1390 u89 89),Z2354,Z3424⟩,⟨⟨(R u71 Z740 71),Z4118,(R u71 Z740 71),(R u71 Z740 71)⟩,(R u101 (R u65 Z1704 65) 101),Z2573,Z3651⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3882,(R u1 Z44 1),(R u1 Z44 1)⟩,Z926,(R u101 Z1937 101),(R (R u56 (R Z2880 u52 52) 56) u64 64)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3966,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u32 Z1187 32),Z2221,(R (R Z3210 u94 94) u122 122)⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R Z4042 u43 43),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,(R Z1445 u96 96),Z2379,Z3488⟩,⟨⟨(R u32 Z775 32),(R Z4140 u43 43),(R u32 Z775 32),(R u32 Z775 32)⟩,Z1753,Z2641,Z3708⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3906,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z966,(R u56 Z2023 56),(R u121 Z2936 121)⟩,⟨⟨(R u71 Z370 71),Z3985,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u57 Z1245 57),Z2264,Z3317⟩,⟨⟨Z626,Z4062,Z626,Z626⟩,(R u32 (R u30 Z1515 30) 32),(R (R Z2460 u44 44) u64 64),Z3534⟩,⟨(R u1 Z821 1),Z1818,(R Z2696 u120 120),Z3761⟩⟩,⟨⟨⟨Z178,Z3926,Z178,Z178⟩,Z1019,(R u121 Z2096 121),(R u121 Z3041 121)⟩,⟨⟨Z454,(R Z4004 u86 86),Z454,Z454⟩,Z1358,(R u101 Z2317 101),Z3351⟩,⟨⟨(R (R Z701 u74 74) u94 94),Z4098,(R (R Z701 u74 74) u94 94),(R (R Z701 u74 74) u94 94)⟩,Z1590,(R u57 Z2503 57),Z3604⟩,⟨Z871,Z1865,(R u56 Z2755 56),Z3803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3864,(R u65 Z23 65),(R u65 Z23 65)⟩,Z910,(R u37 Z1906 37),(R u56 Z2813 56)⟩,⟨⟨(R u7 Z305 7),Z3951,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u7 Z1148 7),(R (R Z2168 u74 74) u122 122),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨Z529,Z4027,Z529,Z529⟩,Z1422,Z2361,Z3433⟩,⟨⟨(R u71 Z748 71),Z4122,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1726,(R Z2588 u122 122),Z3658⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3886,(R u65 Z65 65),(R u65 Z65 65)⟩,Z938,(R u101 Z1941 101),(R (R u56 (R Z2885 u52 52) 56) u64 64)⟩,⟨⟨(R u7 Z339 7),Z3970,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1194,Z2252,(R u63 Z3229 63)⟩,⟨⟨Z580,Z4047,Z580,Z580⟩,(R (R (R Z1495 u89 89) u94 94) u125 125),(R u63 Z2392 63),Z3501⟩,⟨⟨Z780,(R Z4145 u43 43),Z780,Z780⟩,Z1758,Z2645,Z3715⟩⟩,⟨⟨⟨Z153,Z3913,Z153,Z153⟩,Z976,Z2029,Z2999⟩,⟨⟨(R u1 Z402 1),Z3989,(R u1 Z402 1),(R u1 Z402 1)⟩,(R u57 Z1253 57),Z2268,Z3322⟩,⟨⟨Z635,Z4083,Z635,Z635⟩,(R u32 Z1554 32),Z2471,Z3566⟩,⟨Z833,Z1831,(R u37 Z2703 37),Z3775⟩⟩,⟨⟨⟨Z182,Z3930,Z182,Z182⟩,Z1023,Z2112,(R (R (R (R Z3074 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨Z459,(R Z4008 u86 86),Z459,Z459⟩,(R Z1364 u28 28),Z2330,Z3372⟩,⟨⟨Z705,Z4104,Z705,Z705⟩,(R u32 (R u30 Z1608 30) 32),(R u121 Z2523 121),Z3616⟩,⟨Z877,Z1869,(R u56 Z2764 56),Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3874,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z915 u86 86),(R u37 Z1910 37),(R u63 Z2821 63)⟩,⟨⟨(R u71 Z320 71),Z3955,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u71 Z1165 71),Z2205,Z3158⟩,⟨⟨Z541,Z4032,Z541,Z541⟩,Z1429,Z2368,Z3439⟩,⟨⟨(R u32 Z761 32),Z4128,(R u32 Z761 32),(R u32 Z761 32)⟩,Z1730,(R Z2593 u122 122),Z3665⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3898,(R Z87 u74 74),(R Z87 u74 74)⟩,Z945,(R u37 (R u7 Z1973 7) 37),(R u57 Z2922 57)⟩,⟨⟨(R u7 Z344 7),Z3974,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u32 Z1199 32),Z2256,(R (R u63 Z3233 63) u64 64)⟩,⟨⟨Z592,Z4053,Z592,Z592⟩,(R u32 (R u30 Z1501 30) 32),Z2415,Z3508⟩,⟨⟨Z797,Z4151,Z797,Z797⟩,Z1763,Z2677,Z3746⟩⟩,⟨⟨⟨Z157,Z3918,Z157,Z157⟩,(R (R Z994 u28 28) u52 52),Z2048,(R u63 (R u57 Z3010 57) 63)⟩,⟨⟨(R u65 Z431 65),Z3993,(R u65 Z431 65),(R u65 Z431 65)⟩,(R (R Z1312 u28 28) u58 58),Z2276,Z3327⟩,⟨⟨Z652,(R Z4088 u43 43),Z652,Z652⟩,(R u63 (R u32 Z1563 32) 63),Z2484,Z3572⟩,⟨(R u65 Z849 65),(R (R Z1843 u44 44) u52 52),(R u101 Z2732 101),Z3782⟩⟩,⟨⟨⟨Z186,Z3936,Z186,Z186⟩,Z1060,Z2135,Z3083⟩,⟨⟨Z493,(R Z4012 u86 86),Z493,Z493⟩,Z1373,Z2340,Z3385⟩,⟨⟨(R u7 Z716 7),Z4108,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1659,Z2537,Z3620⟩,⟨Z882,(R u37 Z1885 37),(R u56 Z2768 56),Z3831⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3854,(R u1 Z6 1),(R u1 Z6 1)⟩,Z889,(R u101 Z1895 101),Z2796⟩,⟨⟨Z247,Z3943,Z247,Z247⟩,(R u30 Z1091 30),(R (R Z2143 u44 44) u58 58),Z3097⟩,⟨⟨Z514,Z4020,Z514,Z514⟩,Z1386,Z2347,Z3412⟩,⟨⟨(R u71 Z733 71),Z4115,(R u71 Z733 71),(R u71 Z733 71)⟩,(R u101 (R u65 Z1692 65) 101),(R (R Z2563 u52 52) u58 58),Z3644⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3879,(R u1 Z37 1),(R u1 Z37 1)⟩,Z921,(R u101 Z1933 101),(R u56 Z2862 56)⟩,⟨⟨(R u71 Z330 71),Z3962,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u71 Z1174 71),Z2218,(R (R (R Z3206 u94 94) u122 122) u125 125)⟩,⟨⟨Z551,Z4039,Z551,Z551⟩,Z1440,Z2374,Z3471⟩,⟨⟨Z771,Z4135,Z771,Z771⟩,Z1750,(R Z2619 u52 52),Z3691⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3903,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z958,(R u101 (R u71 Z2000 71) 101),(R u57 Z2927 57)⟩,⟨⟨(R u71 Z367 71),Z3981,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u57 Z1239 57),Z2261,(R (R (R Z3312 u96 96) u120 120) u127 127)⟩,⟨⟨Z597,Z4058,Z597,Z597⟩,(R u32 (R u30 Z1512 30) 32),Z2444,Z3515⟩,⟨⟨Z811,Z4160,Z811,Z811⟩,Z1813,Z2688,Z3758⟩⟩,⟨⟨⟨Z162,(R Z3923 u43 43),Z162,Z162⟩,Z1006,(R u57 Z2070 57),(R u121 Z3029 121)⟩,⟨⟨Z450,(R Z4000 u86 86),Z450,Z450⟩,(R (R (R Z1340 u74 74) u94 94) u122 122),(R u101 Z2307 101),Z3337⟩,⟨⟨Z680,Z4093,Z680,Z680⟩,(R u63 Z1569 63),(R u57 Z2493 57),Z3579⟩,⟨Z865,Z1854,(R Z2748 u125 125),Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3861,(R u65 Z19 65),(R u65 Z19 65)⟩,Z904,(R u101 Z1901 101),(R u63 (R u56 Z2808 56) 63)⟩,⟨⟨Z291,Z3948,Z291,Z291⟩,(R u7 Z1137 7),(R Z2164 u122 122),(R Z3101 u122 122)⟩,⟨⟨Z523,Z4024,Z523,Z523⟩,(R Z1391 u89 89),Z2355,Z3425⟩,⟨⟨(R u71 Z742 71),Z4119,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1712,Z2580,Z3653⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3883,(R u1 Z45 1),(R u1 Z45 1)⟩,Z928,(R u101 Z1938 101),(R (R u56 (R Z2881 u52 52) 56) u64 64)⟩,⟨⟨Z334,Z3967,Z334,Z334⟩,(R u56 Z1189 56),Z2222,(R u63 Z3225 63)⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4043,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,(R Z1446 u96 96),Z2380,Z3489⟩,⟨⟨Z776,(R Z4141 u43 43),Z776,Z776⟩,Z1754,Z2642,Z3710⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3907,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z969,(R u56 Z2025 56),(R u121 Z2937 121)⟩,⟨⟨Z387,Z3986,Z387,Z387⟩,(R u57 Z1248 57),Z2265,Z3318⟩,⟨⟨Z628,Z4063,Z628,Z628⟩,(R u32 (R u30 Z1516 30) 32),(R (R Z2461 u44 44) u64 64),Z3540⟩,⟨(R u1 Z823 1),Z1819,(R Z2698 u120 120),Z3762⟩⟩,⟨⟨⟨Z179,Z3927,Z179,Z179⟩,Z1020,(R u121 Z2100 121),(R Z3050 u127 127)⟩,⟨⟨Z455,(R Z4005 u86 86),Z455,Z455⟩,Z1361,(R u101 Z2320 101),Z3352⟩,⟨⟨(R Z702 u94 94),Z4099,(R Z702 u94 94),(R Z702 u94 94)⟩,Z1591,(R u57 Z2506 57),Z3613⟩,⟨Z873,Z1866,(R u56 Z2757 56),Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3866,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z911 u86 86),(R u37 Z1907 37),(R u63 (R u56 Z2815 56) 63)⟩,⟨⟨(R u7 Z314 7),(R Z3952 u43 43),(R u7 Z314 7),(R u7 Z314 7)⟩,(R u7 Z1149 7),(R (R Z2169 u74 74) u122 122),(R u63 (R u57 Z3116 57) 63)⟩,⟨⟨Z535,Z4028,Z535,Z535⟩,Z1423,Z2362,Z3434⟩,⟨⟨(R u71 Z749 71),Z4123,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1727,(R Z2589 u122 122),Z3660⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3895,(R u65 Z67 65),(R u65 Z67 65)⟩,Z940,Z1958,(R u57 Z2919 57)⟩,⟨⟨(R u7 Z340 7),Z3971,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u56 Z1195 56),Z2253,(R u63 Z3230 63)⟩,⟨⟨Z581,Z4048,Z581,Z581⟩,(R (R (R Z1496 u89 89) u94 94) u125 125),(R u63 Z2398 63),Z3503⟩,⟨⟨Z785,Z4147,Z785,Z785⟩,Z1759,Z2646,Z3733⟩⟩,⟨⟨⟨Z154,Z3914,Z154,Z154⟩,Z982,(R u56 Z2030 56),(R u63 (R u57 Z3000 57) 63)⟩,⟨⟨Z410,Z3990,Z410,Z410⟩,Z1288,Z2269,Z3323⟩,⟨⟨Z644,Z4085,Z644,Z644⟩,(R u63 (R u32 Z1557 32) 63),Z2473,Z3568⟩,⟨(R u65 Z840 65),(R (R Z1839 u44 44) u52 52),(R u37 Z2710 37),Z3776⟩⟩,⟨⟨⟨Z183,Z3933,Z183,Z183⟩,Z1024,Z2117,(R (R (R (R Z3075 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨Z460,(R (R Z4009 u43 43) u86 86),Z460,Z460⟩,(R Z1365 u28 28),Z2333,Z3380⟩,⟨⟨(R u7 Z710 7),Z4105,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u32 (R u30 Z1609 30) 32),(R u121 Z2525 121),Z3617⟩,⟨Z878,Z1870,(R u56 Z2765 56),Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3875,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z916 u86 86),(R u37 Z1911 37),(R u63 Z2824 63)⟩,⟨⟨(R u71 Z321 71),Z3957,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u71 Z1167 71),Z2206,(R u30 Z3178 30)⟩,⟨⟨Z544,Z4034,Z544,Z544⟩,Z1430,Z2369,Z3458⟩,⟨⟨(R u32 Z764 32),Z4129,(R u32 Z764 32),(R u32 Z764 32)⟩,Z1732,Z2594,Z3666⟩⟩,⟨⟨⟨Z88,Z3899,Z88,Z88⟩,Z947,(R u37 (R u7 Z1974 7) 37),(R u57 Z2923 57)⟩,⟨⟨(R u71 Z361 71),Z3975,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u56 (R u32 Z1200 32) 56),Z2257,(R (R u63 Z3234 63) u64 64)⟩,⟨⟨(R Z593 u74 74),Z4054,(R Z593 u74 74),(R Z593 u74 74)⟩,(R u32 (R u30 Z1502 30) 32),(R Z2432 u127 127),Z3509⟩,⟨⟨Z799,Z4153,Z799,Z799⟩,Z1765,Z2681,Z3752⟩⟩,⟨⟨⟨Z158,Z3919,Z158,Z158⟩,(R (R Z995 u28 28) u52 52),Z2055,(R u63 (R u57 Z3012 57) 63)⟩,⟨⟨(R (R Z436 u74 74) u89 89),Z3994,(R (R Z436 u74 74) u89 89),(R (R Z436 u74 74) u89 89)⟩,(R (R (R Z1336 u89 89) u94 94) u122 122),(R u37 Z2278 37),Z3328⟩,⟨⟨(R u30 Z664 30),Z4089,(R u30 Z664 30),(R u30 Z664 30)⟩,Z1564,Z2485,Z3574⟩,⟨(R u65 Z853 65),(R (R Z1844 u44 44) u52 52),(R u101 Z2736 101),Z3783⟩⟩,⟨⟨⟨Z187,Z3939,Z187,Z187⟩,Z1064,(R (R Z2138 u44 44) u58 58),Z3084⟩,⟨⟨Z494,(R Z4014 u86 86),Z494,Z494⟩,Z1374,Z2341,Z3386⟩,⟨⟨(R u7 Z720 7),Z4109,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u37 (R u1 Z1666 1) 37),Z2541,Z3632⟩,⟨Z883,(R u37 (R Z1888 u5 5) 37),(R u56 Z2769 56),Z3832⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3858,(R u1 Z15 1),(R u1 Z15 1)⟩,Z892,(R u101 Z1896 101),(R (R Z2802 u86 86) u120 120)⟩,⟨⟨(R Z269 u5 5),Z3944,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u30 Z1094 30),Z2144,Z3098⟩,⟨⟨(R Z515 u43 43),Z4021,(R Z515 u43 43),(R Z515 u43 43)⟩,(R Z1388 u89 89),Z2351,Z3413⟩,⟨⟨(R u71 Z736 71),(R Z4116 u43 43),(R u71 Z736 71),(R u71 Z736 71)⟩,(R u101 (R u65 Z1698 65) 101),(R (R Z2565 u52 52) u58 58),Z3645⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3880,(R u1 Z38 1),(R u1 Z38 1)⟩,Z922,(R u101 Z1934 101),(R u56 Z2863 56)⟩,⟨⟨(R u71 Z331 71),Z3963,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u71 Z1175 71),Z2219,(R (R (R Z3207 u94 94) u122 122) u125 125)⟩,⟨⟨Z557,Z4040,Z557,Z557⟩,(R Z1441 u96 96),Z2375,Z3475⟩,⟨⟨(R u32 Z772 32),Z4137,(R u32 Z772 32),(R u32 Z772 32)⟩,Z1751,Z2623,Z3696⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3904,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z961,Z2011,(R u57 Z2928 57)⟩,⟨⟨(R u71 Z368 71),Z3982,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u57 Z1242 57),Z2262,(R (R (R Z3314 u96 96) u120 120) u127 127)⟩,⟨⟨(R Z598 u74 74),Z4059,(R Z598 u74 74),(R Z598 u74 74)⟩,(R u32 (R u30 Z1513 30) 32),(R (R Z2456 u44 44) u64 64),Z3519⟩,⟨⟨(R u1 Z814 1),Z4165,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1814,Z2689,Z3759⟩⟩,⟨⟨⟨Z163,(R Z3924 u43 43),Z163,Z163⟩,Z1017,(R u57 Z2074 57),(R u121 Z3039 121)⟩,⟨⟨Z452,(R Z4001 u86 86),Z452,Z452⟩,Z1341,(R u101 Z2311 101),Z3339⟩,⟨⟨(R (R Z699 u74 74) u94 94),Z4094,(R (R Z699 u74 74) u94 94),(R (R Z699 u74 74) u94 94)⟩,(R u63 Z1571 63),(R u57 Z2497 57),Z3599⟩,⟨Z866,Z1859,Z2753,Z3792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3862,(R u65 Z21 65),(R u65 Z21 65)⟩,Z905,(R u101 (R Z1904 u69 69) 101),(R u56 Z2810 56)⟩,⟨⟨(R (R Z296 u69 69) u86 86),Z3949,(R (R Z296 u69 69) u86 86),(R (R Z296 u69 69) u86 86)⟩,(R u7 Z1139 7),(R (R Z2166 u74 74) u122 122),(R Z3102 u122 122)⟩,⟨⟨Z525,Z4025,Z525,Z525⟩,Z1392,Z2356,Z3427⟩,⟨⟨(R u71 Z745 71),Z4120,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1723,Z2583,Z3654⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3884,(R u65 Z62 65),(R u65 Z62 65)⟩,Z932,(R u101 Z1939 101),(R (R u56 Z2883 56) u64 64)⟩,⟨⟨(R u7 Z335 7),Z3968,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u56 (R u32 Z1191 32) 56),Z2250,(R u63 Z3227 63)⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4044,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,Z1447,Z2382,Z3495⟩,⟨⟨(R u32 Z777 32),(R Z4142 u43 43),(R u32 Z777 32),(R u32 Z777 32)⟩,Z1755,Z2643,Z3712⟩⟩,⟨⟨⟨Z141,Z3908,Z141,Z141⟩,Z970,Z2026,(R u121 Z2942 121)⟩,⟨⟨(R u1 Z389 1),Z3987,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u57 Z1250 57),Z2266,Z3319⟩,⟨⟨Z631,Z4079,Z631,Z631⟩,(R u30 Z1525 30),Z2464,Z3563⟩,⟨(R u1 Z825 1),Z1822,(R Z2699 u120 120),Z3763⟩⟩,⟨⟨⟨Z180,Z3928,Z180,Z180⟩,Z1021,(R u121 Z2102 121),Z3052⟩,⟨⟨Z456,(R Z4006 u86 86),Z456,Z456⟩,(R Z1362 u28 28),(R Z2325 u125 125),Z3353⟩,⟨⟨(R (R Z703 u74 74) u94 94),Z4100,(R (R Z703 u74 74) u94 94),(R (R Z703 u74 74) u94 94)⟩,(R (R Z1603 u96 96) u127 127),(R u121 Z2516 121),Z3614⟩,⟨Z875,Z1867,Z2758,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3868,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z912 u86 86),(R u37 Z1908 37),(R u63 Z2817 63)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3953,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1151,Z2198,(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨Z538,Z4029,Z538,Z538⟩,Z1424,Z2365,Z3436⟩,⟨⟨(R u71 Z751 71),Z4126,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1728,(R Z2591 u122 122),Z3661⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3896,(R u65 Z68 65),(R u65 Z68 65)⟩,Z942,(R u37 (R u7 Z1962 7) 37),(R u57 Z2920 57)⟩,⟨⟨(R u7 Z341 7),(R Z3972 u43 43),(R u7 Z341 7),(R u7 Z341 7)⟩,(R u32 Z1196 32),Z2254,(R u63 Z3231 63)⟩,⟨⟨Z582,Z4051,Z582,Z582⟩,(R (R (R Z1498 u89 89) u94 94) u125 125),(R Z2404 u43 43),Z3505⟩,⟨⟨Z788,Z4148,Z788,Z788⟩,Z1760,Z2675,Z3737⟩⟩,⟨⟨⟨Z155,Z3915,Z155,Z155⟩,(R Z991 u28 28),(R u56 Z2031 56),(R u57 Z3001 57)⟩,⟨⟨(R u65 Z424 65),(R Z3991 u43 43),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u30 Z1293 30),Z2270,Z3324⟩,⟨⟨(R Z647 u69 69),Z4086,(R Z647 u69 69),(R Z647 u69 69)⟩,(R u63 (R u32 Z1560 32) 63),Z2480,Z3569⟩,⟨(R u65 Z843 65),(R Z1840 u44 44),Z2722,Z3778⟩⟩,⟨⟨⟨Z184,Z3934,Z184,Z184⟩,Z1030,Z2124,(R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58)⟩,⟨⟨Z461,(R Z4010 u86 86),Z461,Z461⟩,(R Z1366 u28 28),Z2335,Z3382⟩,⟨⟨(R u7 Z713 7),(R Z4106 u43 43),(R u7 Z713 7),(R u7 Z713 7)⟩,(R u32 Z1614 32),(R u121 Z2529 121),Z3618⟩,⟨Z879,(R u37 Z1875 37),(R u56 Z2766 56),Z3829⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3876,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z917,(R u37 Z1913 37),Z2845⟩,⟨⟨(R u71 Z322 71),Z3958,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u71 Z1169 71),Z2211,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z546,Z4036,Z546,Z546⟩,Z1434,Z2371,Z3460⟩,⟨⟨(R u32 Z768 32),(R Z4132 u43 43),(R u32 Z768 32),(R u32 Z768 32)⟩,Z1734,(R Z2615 u52 52),Z3670⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3900,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z948,(R u101 (R u71 Z1988 71) 101),(R u57 Z2924 57)⟩,⟨⟨(R u71 Z362 71),Z3977,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u56 Z1201 56),Z2258,(R (R u63 Z3235 63) u64 64)⟩,⟨⟨(R Z594 u74 74),Z4055,(R Z594 u74 74),(R Z594 u74 74)⟩,(R u32 (R u30 Z1503 30) 32),Z2435,Z3510⟩,⟨⟨Z802,Z4155,Z802,Z802⟩,(R Z1787 u43 43),Z2682,Z3754⟩⟩,⟨⟨⟨Z159,Z3920,Z159,Z159⟩,(R (R Z996 u28 28) u52 52),(R Z2058 u120 120),(R u57 Z3014 57)⟩,⟨⟨Z443,Z3996,Z443,Z443⟩,(R (R (R (R Z1337 u74 74) u89 89) u94 94) u122 122),(R u37 Z2285 37),Z3331⟩,⟨⟨(R u30 Z668 30),Z4090,(R u30 Z668 30),(R u30 Z668 30)⟩,Z1565,Z2486,Z3575⟩,⟨(R u65 Z856 65),Z1847,(R u101 Z2738 101),Z3784⟩⟩,⟨⟨⟨Z188,Z3940,Z188,Z188⟩,Z1067,(R (R Z2140 u44 44) u58 58),Z3085⟩,⟨⟨Z496,(R Z4015 u86 86),Z496,Z496⟩,Z1375,Z2342,Z3388⟩,⟨⟨(R u7 Z722 7),Z4111,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u37 (R u1 Z1672 1) 37),Z2548,Z3633⟩,⟨Z884,(R u101 Z1889 101),Z2772,Z3833⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478241 ok2478241)
