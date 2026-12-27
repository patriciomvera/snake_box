import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s2395781 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 1499191) (lf 9445746397715736690848) (lf 3211615)) (node (lf 11879456909) (lf 8412670172895966150788) (lf 132507057823949) (lf 12214255623)) (node (lf 32437673631771) (lf 16174948557) (lf 17181909208) (lf 15301640236)) (node (lf 10846928735012479320070) (lf 136904298930329) (lf 3244303) (lf 1015887))) (node (node (lf 78582687194285503361908741) (lf 11585104751532957909034) (lf 57731139264581) (lf 3408231)) (node (lf 1220629) (lf 118761216049288) (lf 132507192090799) (lf 16107044871)) (node (lf 4228112407) (lf 14698586323) (lf 17114816731) (lf 136351656640566)) (node (lf 11141415048) (lf 53332555767837) (lf 3211559) (lf 136353804124246))) (node (node (lf 1630343) (lf 140200551833759) (lf 13208364209916567371814) (lf 3359091)) (node (lf 47830433718291) (lf 5436448837) (lf 62129722499121) (lf 117657945423896)) (node (lf 53328528744465) (lf 990909030104334484) (lf 1153061709118554302) (lf 1695939)) (node (lf 7449468967) (lf 53332690034719) (lf 3547567) (lf 15436054630))) (node (node (lf 13691363460) (lf 1728707) (lf 15906726115) (lf 3416479)) (node (lf 7896026205551489900678) (lf 663631) (lf 1153054011597390000) (lf 15033171996)) (node (lf 15235063971) (lf 136903762043093) (lf 3227907) (lf 17046683715)) (node (lf 1450129) (lf 140202699579551) (lf 3490125) (lf 1450129)))) (node (node (node (lf 1597573) (lf 4228309015) (lf 7181475939) (lf 3342687)) (node (lf 14026940553) (lf 15503909063) (lf 131957302001868) (lf 1105999)) (node (lf 10604470418) (lf 15101206673) (lf 17181909208) (lf 1015852)) (node (lf 15503515811) (lf 104576584825608357357961242) (lf 3227927) (lf 117661971955796))) (node (node (lf 10000375941) (lf 34638576148511) (lf 13134568226422340206628) (lf 3309933)) (node (lf 15944596496389) (lf 12175328519692063703106) (lf 140203773485287) (lf 1015815)) (node (lf 12819112095) (lf 14698569875) (lf 208915598884956) (lf 647226)) (node (lf 32438613270563) (lf 51132995575837) (lf 3522861) (lf 126458870415456))) (node (node (lf 9731907717) (lf 2105535) (lf 130857387704518) (lf 3252619)) (node (lf 84023517546408279781031942) (lf 7315628109) (lf 13577312605488510795824) (lf 131951596797976)) (node (lf 123705863954585) (lf 1540282755446358038) (lf 141304358969569) (lf 15033172035)) (node (lf 16040468655) (lf 69825364451415) (lf 3162439) (lf 139654083887216))) (node (node (lf 9961593105864873607174) (lf 46734412128261) (lf 1941613) (lf 3539325)) (node (lf 1677910037) (lf 1712335) (lf 811091) (lf 16643981340)) (node (lf 55528357404677) (lf 123709622509721) (lf 3326211) (lf 14362001487)) (node (lf 1466419) (lf 1843297) (lf 3293521) (lf 1466419)))) (node (node (node (lf 1597587) (lf 855784546461073558) (lf 106993846205060452603936802) (lf 3490145)) (node (lf 1204243) (lf 14564335815) (lf 69826572574823) (lf 14362001415)) (node (lf 10478164982626875818004) (lf 1728595) (lf 8389615707) (lf 12214460470)) (node (lf 127005875298467) (lf 14967070931) (lf 3522841) (lf 131955623329876))) (node (node (lf 13221798021) (lf 69823216672815) (lf 129757741858980) (lf 3285391)) (node (lf 117108257235091) (lf 1925325) (lf 9372026984762365821102) (lf 10200776728)) (node (lf 14966841503) (lf 1531274456545771588) (lf 1720444884832075870) (lf 15033172026)) (node (lf 15704875170) (lf 123709890928845) (lf 3408183) (lf 139653010145376))) (node (node (lf 10268844169) (lf 2105505) (lf 62129454243941) (lf 3449251)) (node (lf 100615985504407) (lf 15906513101) (lf 132507192107185) (lf 360476)) (node (lf 15100813465) (lf 122609976533143) (lf 17249067233) (lf 15435874371)) (node (lf 8781505959783715651750) (lf 123710025195735) (lf 3293511) (lf 8781505959783715651750))) (node (node (lf 1302663) (lf 11953940561512599404548) (lf 68727060930661) (lf 3441023)) (node (lf 88520954929301) (lf 1712209) (lf 2056403) (lf 475180)) (node (lf 1351813) (lf 15101272277) (lf 3449251) (lf 15301640271)) (node (lf 1499315) (lf 1585320401457250336) (lf 3424597) (lf 1499315)))) (node (node (node (lf 4630585349) (lf 104465886920854) (lf 15772475619) (lf 3391845)) (node (lf 10403094675) (lf 972891882010476680) (lf 69826438291503) (lf 15301640199)) (node (lf 4228128799) (lf 6107619411) (lf 8523833403) (lf 123157516910646)) (node (lf 11879637129) (lf 53332555816989) (lf 3277089) (lf 123159664394326))) (node (node (lf 581639) (lf 17114325175) (lf 1892455) (lf 3408241)) (node (lf 14295441557) (lf 1925315) (lf 62129856946257) (lf 13087473688)) (node (lf 53328528793629) (lf 1531274456545656852) (lf 14093884496544365527102) (lf 16643981370)) (node (lf 11068532859376786243596) (lf 123160135106764) (lf 3277113) (lf 15301836900))) (node (node (lf 42333143965709) (lf 680003) (lf 7449976939) (lf 3187075)) (node (lf 118209782145171) (lf 15906611405) (lf 1153054011731837104) (lf 647196)) (node (lf 2886000675) (lf 999917878962077846) (lf 1157564758855909600) (lf 16643981379)) (node (lf 1369155862660497424) (lf 123710025162911) (lf 3244363) (lf 1369155862660497424))) (node (node (lf 1187857) (lf 14295801989) (lf 68726792429613) (lf 10201653272)) (node (lf 972861642219094152) (lf 62128917192721) (lf 1728691) (lf 1695788)) (node (lf 1368103) (lf 14564368537) (lf 3178761) (lf 16107044943)) (node (lf 12282388627) (lf 9445746397716005191888) (lf 3424599) (lf 12282388627))))) (node (node (node (node (lf 1106053) (lf 4228309043) (lf 9445746396616225063072) (lf 3244383)) (node (lf 14026940557) (lf 1630279) (lf 131957302051044) (lf 12214919222)) (node (lf 32437539397651) (lf 14027432081) (lf 2097401) (lf 15435874348)) (node (lf 10847144907794593103878) (lf 16711884953) (lf 3260687) (lf 1695868))) (node (node (lf 10000343173) (lf 11585104751532957909018) (lf 59930162520133) (lf 3424615)) (node (lf 15944596496403) (lf 647245) (lf 140203907735783) (lf 16107233392)) (node (lf 6375596055) (lf 14295916691) (lf 139654822969562) (lf 12214829110)) (node (lf 11812520072) (lf 53332555702301) (lf 3227943) (lf 14362312790))) (node (node (lf 1122313) (lf 1144019320927797406) (lf 13208337187768711561254) (lf 3391859)) (node (lf 47832447000599) (lf 6241787981) (lf 13577312605488510992464) (lf 123155503644696)) (node (lf 10625473221738958618640) (lf 990910679573102740) (lf 1153061709118423230) (lf 14228676692)) (node (lf 7449600047) (lf 69825498701911) (lf 3178821) (lf 139653412798566))) (node (node (lf 647185) (lf 1859779) (lf 16846266603) (lf 3441021)) (node (lf 7896026205551422750854) (lf 647239) (lf 1007715) (lf 15301640220)) (node (lf 15235080355) (lf 119311441764505) (lf 3252619) (lf 17047249022)) (node (lf 1974449) (lf 8265145767599913156766) (lf 3178833) (lf 1974449)))) (node (node (node (lf 1204359) (lf 11437260579116744491030) (lf 6778806307) (lf 3375457)) (node (lf 11879587985) (lf 8486466157489704943750) (lf 1957999) (lf 1695879)) (node (lf 14631026843) (lf 16174948497) (lf 2056315) (lf 17046683692)) (node (lf 12282355879) (lf 14967087323) (lf 3277079) (lf 123159530176596))) (node (node (lf 13221601413) (lf 69823216705591) (lf 13134550210374361710628) (lf 3211631)) (node (lf 46731190542357) (lf 1695949) (lf 140203773485231) (lf 1106044)) (node (lf 14966595743) (lf 1744981) (lf 1711436586065690716) (lf 1695802)) (node (lf 58826892337187) (lf 68725718556701) (lf 3178801) (lf 131956428636256))) (node (node (lf 10268778629) (lf 17248542881) (lf 130857387704486) (lf 3375481)) (node (lf 87421443301523) (lf 100344827939109294114897932) (lf 13577312604388730732592) (lf 136349643374616)) (node (lf 15100813471) (lf 1540278906820018198) (lf 17249067257) (lf 15033983072)) (node (lf 12819226791) (lf 69825364418591) (lf 3211591) (lf 16644014200))) (node (node (lf 1187975) (lf 55530505150469) (lf 68726792478821) (lf 3359103)) (node (lf 2214797335) (lf 1695943) (lf 679987) (lf 1015836)) (node (lf 1351843) (lf 16711885015) (lf 3350935) (lf 14362992726)) (node (lf 3959873587) (lf 1585320401457348688) (lf 3277139) (lf 3959873587)))) (node (node (node (lf 1597603) (lf 104465887019174) (lf 15504023779) (lf 3514795)) (node (lf 5570207763) (lf 14564253833) (lf 62129856897071) (lf 14362402902)) (node (lf 10478164982626875768844) (lf 5839167571) (lf 8389615675) (lf 13893025846)) (node (lf 8486322024707295297670) (lf 9224371956933029675162) (lf 3277083) (lf 136353669906516))) (node (node (lf 73735) (lf 69823216672799) (lf 125909249589412) (lf 3309935)) (node (lf 14295408787) (lf 1794255) (lf 9372022478413690945710) (lf 10200907800)) (node (lf 8191210140627843104918) (lf 1531274456545771540) (lf 1720444884832075838) (lf 15301640250)) (node (lf 26941055131685) (lf 123160135155924) (lf 3424567) (lf 126459138850916))) (node (node (lf 1187977) (lf 140750240481440) (lf 66527500755045) (lf 3473785)) (node (lf 118208171548823) (lf 14832738501) (lf 132507191877809) (lf 12214255644)) (node (lf 15100813457) (lf 999917878962176198) (lf 17249018097) (lf 15436636262)) (node (lf 1450033) (lf 140202833862875) (lf 3342663) (lf 1450033))) (node (node (lf 1433735) (lf 14295867589) (lf 62129722662989) (lf 3506559)) (node (lf 88520954929289) (lf 62128917192781) (lf 2056371) (lf 548908)) (node (lf 1876133) (lf 136904298930389) (lf 3514795) (lf 15302516836)) (node (lf 1466531) (lf 1585320401323032608) (lf 3490133) (lf 1466531)))) (node (node (node (lf 4630618117) (lf 8120623129) (lf 15504007331) (lf 3424613)) (node (lf 12013723795) (lf 114362498449544) (lf 110620845065368920025317422) (lf 15301927012)) (node (lf 6375612447) (lf 5839151123) (lf 8255266875) (lf 125356540198966)) (node (lf 11879620745) (lf 68725718605909) (lf 3359011) (lf 125358687682646))) (node (node (lf 1122439) (lf 17114325167) (lf 57731273482311) (lf 3441009)) (node (lf 14295408773) (lf 1925339) (lf 62129856913489) (lf 10201194520)) (node (lf 18143888220177) (lf 990910679573217476) (lf 141304358887647) (lf 1015866)) (node (lf 3288719403) (lf 1826911) (lf 3359035) (lf 139653278580836))) (node (node (lf 24740957888517) (lf 811075) (lf 7449960491) (lf 3219847)) (node (lf 118209782210711) (lf 14832738445) (lf 1085498367919390896) (lf 1695772)) (node (lf 87650737709102135901454371) (lf 999917328870719638) (lf 3162371) (lf 16644595832)) (node (lf 1450159) (lf 140202833862815) (lf 3293515) (lf 1450159))) (node (node (lf 3288604689) (lf 15369543813) (lf 68726792233005) (lf 1105948)) (node (lf 972865490711134344) (lf 12396644407632502292496) (lf 137454121795762) (lf 14227767340)) (node (lf 30239724199971) (lf 136903762026649) (lf 3211529) (lf 16107823216)) (node (lf 1466517) (lf 8302034753247350751392) (lf 3490135) (lf 1466517))))) (node (node (node (node (lf 1204357) (lf 3691405335) (lf 1859683) (lf 3277151)) (node (lf 10805715081) (lf 12027664488512300269574) (lf 131957302051020) (lf 1105978)) (node (lf 50031738724379) (lf 132506252353741) (lf 17181909208) (lf 16107044908)) (node (lf 11745419427) (lf 9150593986187843240088) (lf 3293455) (lf 17046683727))) (node (node (lf 11074084997) (lf 1564735) (lf 59930430971973) (lf 3506535)) (node (lf 46730922074131) (lf 745551) (lf 132507192058031) (lf 16643981319)) (node (lf 10805829787) (lf 14698602707) (lf 1711436586065690716) (lf 139650191573046)) (node (lf 11812503688) (lf 68725987057693) (lf 3309863) (lf 139652339056726))) (node (node (lf 13745036271621) (lf 1564849) (lf 13208364209366475784230) (lf 3424627)) (node (lf 47832447049751) (lf 7315529805) (lf 13577312605488510992432) (lf 125354526933016)) (node (lf 10625756950164884619280) (lf 1761367) (lf 1153061708313116862) (lf 14362001475)) (node (lf 11879702695) (lf 53332690001951) (lf 3195205) (lf 136355548954736))) (node (node (lf 647199) (lf 1613893) (lf 15906726059) (lf 3473789)) (node (lf 1253401) (lf 778319) (lf 1007699) (lf 15435874332)) (node (lf 1351717) (lf 15101272279) (lf 3260675) (lf 14227767375)) (node (lf 16174686353) (lf 9371954918371161129118) (lf 3244369) (lf 16174686353)))) (node (node (node (lf 1335431) (lf 100617327796375) (lf 7181492323) (lf 3408225)) (node (lf 14027071633) (lf 14027382981) (lf 62129856929895) (lf 14227767303)) (node (lf 18143888236557) (lf 132506252353681) (lf 8523849851) (lf 12214288438)) (node (lf 15503581351) (lf 14832853203) (lf 3473689) (lf 125358553464916))) (node (node (lf 11074183301) (lf 69823216705583) (lf 13134568224772871192612) (lf 3244399)) (node (lf 46731190509573) (lf 1679555) (lf 140203773452463) (lf 17046683655)) (node (lf 12819095703) (lf 51132995625029) (lf 208915598770268) (lf 14227767354)) (node (lf 58827831877675) (lf 68725718491165) (lf 3309873) (lf 136354475212896))) (node (node (lf 1122437) (lf 1450145) (lf 127008761233574) (lf 3408249)) (node (lf 100615582834835) (lf 14027432133) (lf 141303419363565) (lf 10201563160)) (node (lf 10805780625) (lf 1540282755446259734) (lf 141304358904033) (lf 15301640259)) (node (lf 16040452263) (lf 105784551419033653416149022) (lf 3227975) (lf 139654620758136))) (node (node (lf 1302673) (lf 55531042021381) (lf 59930565189677) (lf 3383707)) (node (lf 2214797333) (lf 1827023) (lf 1666398938913718322) (lf 17046683676)) (node (lf 15369281699) (lf 14564384921) (lf 3416479) (lf 15033172047)) (node (lf 3691405331) (lf 12986944728738600452128) (lf 3375445) (lf 3691405331)))) (node (node (node (lf 873787397950718084) (lf 104465887019158) (lf 15772459235) (lf 3309923)) (node (lf 1812127763) (lf 14564237449) (lf 69826572574767) (lf 15033171975)) (node (lf 1302559) (lf 6107603027) (lf 8523833451) (lf 116560447045686)) (node (lf 11879637157) (lf 1810525) (lf 3522845) (lf 14228095060))) (node (node (lf 188423) (lf 12819292335) (lf 1062975421309026468) (lf 3342703)) (node (lf 10268876933) (lf 1925327) (lf 1974385) (lf 100065759117336)) (node (lf 1318945) (lf 1531270608053633044) (lf 1720444884831944766) (lf 15435874362)) (node (lf 11068532859376786292772) (lf 123160135155916) (lf 3522871) (lf 131956697071716))) (node (node (lf 1253513) (lf 565315) (lf 66528037642343) (lf 3506553)) (node (lf 118209782161559) (lf 15906480325) (lf 141303419347121) (lf 475164)) (node (lf 1008894837821472912) (lf 999917878962176150) (lf 17249018081) (lf 16107044931)) (node (lf 62125695688749) (lf 123710025195679) (lf 3162443) (lf 62125695688749))) (node (node (lf 1433759) (lf 15369609413) (lf 62129722662957) (lf 3539327)) (node (lf 720660063086346376) (lf 53331750395921) (lf 1859795) (lf 1597484)) (node (lf 15369281669) (lf 123709622493337) (lf 3547567) (lf 15435874383)) (node (lf 1466515) (lf 123710025212065) (lf 3359063) (lf 1466515)))) (node (node (node (lf 4630683653) (lf 20938407960) (lf 8634112179769926238370) (lf 3457381)) (node (lf 14161207443) (lf 118760544960648) (lf 132507192090855) (lf 15435874311)) (node (lf 2080595991) (lf 102157552558725185994768402) (lf 8255135803) (lf 126456051843126)) (node (lf 96768164659336) (lf 53332555767885) (lf 3457315) (lf 126458199326806))) (node (node (lf 1237127) (lf 17114325151) (lf 61029942616135) (lf 3457393)) (node (lf 954846693886673028) (lf 1053962173398220994) (lf 62129856913457) (lf 13892780056)) (node (lf 53328528777241) (lf 990910679573217428) (lf 140203773386943) (lf 17046683706)) (node (lf 3154468903) (lf 53332690034775) (lf 3440955) (lf 131956831289446))) (node (node (lf 42334217805837) (lf 1614019) (lf 109412288176133265261609002) (lf 3375485)) (node (lf 6715326495144419672198) (lf 15906480269) (lf 9445818464107209818288) (lf 14227767324)) (node (lf 11208532131) (lf 123709622509781) (lf 3187075) (lf 1015875)) (node (lf 16174686383) (lf 140202699612375) (lf 3342667) (lf 16174686383))) (node (node (lf 5436088337) (lf 125908377247941) (lf 110016382146554406048989228) (lf 360455)) (node (lf 972865490711117960) (lf 12396716465226540220432) (lf 2039929) (lf 14362001452)) (node (lf 56628540137507) (lf 16711950553) (lf 3162383) (lf 16643981391)) (node (lf 1351829) (lf 9445746397716005191840) (lf 3359067) (lf 1351829))))) (node (node (node (node (lf 1335429) (lf 4228309031) (lf 6913040483) (lf 3318163)) (node (lf 11879456905) (lf 12027736546106338197510) (lf 130307833233612) (lf 1597575)) (node (lf 10404369013426501148690) (lf 16175079633) (lf 2040024) (lf 16643981356)) (node (lf 12282290339) (lf 6107586587) (lf 3326223) (lf 17047347326))) (node (node (lf 13221568645) (lf 34638576148527) (lf 13134568226422340206660) (lf 3359083)) (node (lf 46731190509587) (lf 876623) (lf 140203907735727) (lf 16644104312)) (node (lf 10805829783) (lf 14430134419) (lf 208915598884972) (lf 1597498)) (node (lf 32438747504683) (lf 68725718556749) (lf 3195179) (lf 125359358771296))) (node (node (lf 1188959098322862084) (lf 1564833) (lf 131407143297191) (lf 3506547)) (node (lf 84023517438318590189256710) (lf 7315497029) (lf 111225344864161882050265136) (lf 126454038577176)) (node (lf 10805829785) (lf 1540282755446358086) (lf 1148555359906676926) (lf 14362894422)) (node (lf 12819243183) (lf 69825498701855) (lf 3227973) (lf 16107143280))) (node (node (lf 647215) (lf 55531042086981) (lf 16846282987) (lf 3506557)) (node (lf 18143619768341) (lf 909391) (lf 1007667) (lf 16107044892)) (node (lf 55528357404707) (lf 136904298930391) (lf 3293443) (lf 14228774996)) (node (lf 16174686353) (lf 9371950412022486253726) (lf 3260753) (lf 16174686353)))) (node (node (node (lf 1335443) (lf 105015642742935) (lf 6913024035) (lf 3440993)) (node (lf 7674638256168252833928) (lf 13356277897) (lf 69826572574827) (lf 14228185172)) (node (lf 18143888187405) (lf 8855446076609906966672) (lf 8389615723) (lf 13087719478)) (node (lf 15503646887) (lf 14832853147) (lf 3490073) (lf 126458065109076))) (node (node (lf 13221666949) (lf 69823216705567) (lf 129757741859012) (lf 3260783)) (node (lf 10268876947) (lf 1794253) (lf 8855513644349823500462) (lf 17046757502)) (node (lf 14966579351) (lf 46734814781461) (lf 2089087) (lf 14362001466)) (node (lf 10994736874783114616866) (lf 123709890978005) (lf 3359031) (lf 15033401440))) (node (node (lf 10268844169) (lf 2105521) (lf 130857387475110) (lf 3424633)) (node (lf 118207768879251) (lf 14832771277) (lf 132507192107217) (lf 139648178307096)) (node (lf 123705863905425) (lf 122610110881943) (lf 17249067249) (lf 15302418532)) (node (lf 16040583343) (lf 105785658223678075989245982) (lf 3260743) (lf 17046683772))) (node (node (lf 1433745) (lf 11953868503918561476612) (lf 68726792478765) (lf 3408255)) (node (lf 10330320810210796666888) (lf 1958095) (lf 2056419) (lf 12214255660)) (node (lf 15369281699) (lf 136903762043033) (lf 3424517) (lf 15034081376)) (node (lf 3959840803) (lf 1585320401457348640) (lf 3391829) (lf 3959840803)))) (node (node (node (lf 1089541) (lf 100617260679318) (lf 15369789603) (lf 3375461)) (node (lf 10134659219) (lf 118761216065732) (lf 69826438324327) (lf 15033491552)) (node (lf 2214846487) (lf 5704933395) (lf 8523833435) (lf 117659958689846)) (node (lf 11208532105) (lf 53332555817045) (lf 3178785) (lf 139652204838996))) (node (node (lf 319495) (lf 12819292319) (lf 129757741613220) (lf 3375473)) (node (lf 117108257235077) (lf 1794243) (lf 62129856946281) (lf 10201022488)) (node (lf 18144022470681) (lf 12544200348022960848916) (lf 1720444884026638398) (lf 16107044922)) (node (lf 11068532857727317475340) (lf 121510666338508) (lf 3178809) (lf 136354743648356))) (node (node (lf 24740957921293) (lf 581699) (lf 66528037642341) (lf 3539321)) (node (lf 100615985488019) (lf 13758931085) (lf 1153054011731837136) (lf 1597468)) (node (lf 1335331) (lf 972895731106496662) (lf 17248952545) (lf 16107724912)) (node (lf 62125695672337) (lf 140202833862871) (lf 3195211) (lf 62125695672337))) (node (node (lf 927837191354318982) (lf 15369674949) (lf 68727060930605) (lf 10200743943)) (node (lf 972865490711134356) (lf 62127843418129) (lf 1859763) (lf 647212)) (node (lf 15369281669) (lf 16711885013) (lf 3383707) (lf 15436734566)) (node (lf 12282388643) (lf 123710025179297) (lf 3408215) (lf 12282388643)))) (node (node (node (lf 4630814725) (lf 20938948662) (lf 1876069) (lf 3359079)) (node (lf 7748434236364146507923) (lf 118761216065672) (lf 140203907735787) (lf 15436144742)) (node (lf 6375596059) (lf 14430150867) (lf 17114816747) (lf 131953610063926)) (node (lf 11812520100) (lf 68725987057749) (lf 3162407) (lf 131955757547606))) (node (node (lf 1368199) (lf 140200551833775) (lf 13208364209916567371846) (lf 3482023)) (node (lf 1237015) (lf 1679437) (lf 62129856716849) (lf 116558433779736)) (node (lf 53328528777233) (lf 972894631594852500) (lf 1153061709118554334) (lf 1597519)) (node (lf 7449468971) (lf 69825498701915) (lf 3522875) (lf 136354877866086))) (node (node (lf 9664831620) (lf 1630403) (lf 16040960235) (lf 3391869)) (node (lf 7895918115861830975622) (lf 8707854109071898083468) (lf 1153054011731607728) (lf 14362001436)) (node (lf 12013838499) (lf 14564384981) (lf 3195139) (lf 1597564)) (node (lf 16174686383) (lf 140202699612319) (lf 3457357) (lf 16174686383))) (node (node (lf 9731940489) (lf 125908377182341) (lf 132507057873125) (lf 1105964)) (node (lf 1269787) (lf 15101206733) (lf 25233924200) (lf 15033172012)) (node (lf 56628540203047) (lf 15101272217) (lf 3211535) (lf 16644694136)) (node (lf 11946721428) (lf 9445746397716005126304) (lf 3162463) (lf 11946721428))))))
set_option maxRecDepth 524288 in
private def p2395781 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19b440445d78552126c2eb865b0c5525fe027894301fa0b6c4bec02900c125ee06d821492f313cc2a149778316067a4bac4670a86062c4b9c4f3042525c60e3852492df0b3c16c84dc92db013c07a47e18fc214aa1e5c3cb079220c24b5c54f094613622cbc59700d1050e03481430b2f15f432c859692d312a42a0496785da0ba420049658fc214a22c1c6310b05258e1e1892692a71cc439e83c30e5d251e4a389528503097414049618946137a4afc053011d2576286852892b7033c1aa49598c9e1944331852c92af0994050833692ab0c4c199489b842a084c068889a92a7137c27082d908be0af24a8c225091614ca1c6c38d07160d4a4a7c2d3059e0a5a4a6c05501f9252e02a886e929308dc11a8076928f097412f829690d3078443444678a8a150c17784f308ce084c0c784ae928b08fc12080769287013c04747e785621f9a4a0c47f082a10c249fc2ef05d2137a30cc45509fd17ce2f986190a5924f629484e5066124ee02a81a092730a0c49bc313069524d623c84770f6924ce13d8436926314b40e3c1c70cbd24be0c684ad08950ee6209844887670ee415783b291b3013446c492d88261054259492b83ca24a602981a2924f143429a455b8cb2156c00045c78c92171a492c45709fd248e02a81a29243128c224486390c6197a48fc7f10cb92476289891b874a14a22eec5dd0551246618f835f06790a4e1aa829306b5245e0c58212842308440cb81fe9207240c485491583e207fa489c1ff09f20cfa488c4710a59243e30e8428921b015414e490b873e0cca484c4e50665241e18989058666240e2f986130cce14a2480c52b11ff22dc19948fd86d6141a47dc5270997208c265482d830e20b2440c13d07e51876440861c91f30dcc2aa85048b1f18642c7459188e2149a2bac5750b2115fe2bf806891ef063c10948f584361f32479c4ff10d623222ecc5d9055123c6189833087db0eec1f648ef87021412476c0d5042923ae1b680fa885f09d421740f381e60672474c1870425239e13d843291cb104c42c48a38a2608ac451852691c714341e1839f0a6a228429448e18aa6140a2fac66d0be9237e0a681e104a5237622b847111b713fc3f0852691b305d40d048d78256022c03b48d5882621f2469c17504fe10ca468c1750865203640685ba919f11fc20a842e919b02dc19f48cb8946063c22541df83ce077c03b45d5861601da2aec55d0baa0aa2464c4070851231e17c84ca918b143429348c386260d22460c407088122fe28c8220917b139c29a48bb894e077426f48b9839a07240d148b78cc617c632885f0916b072c0d148b384ee10ba458c491098522be144835a915b105c21848ab8bae0aa2454c3c30a69229e1be8506914b0c1c1bf8402914714d4450c66b0cb9227e11d823d00ed22760d1815d034920d61cf83f28c3f20d430f489b831601da44cc1dd0345225e1c18508912b104c21748938c7615c62b8864f09fd2246437829d053e09d418745cf8c62173a447c1f1042d223605781fe91170a241ab48898a1a221e23c8526910b0eac441c5130a5121ee43d885e910318fc332487f86ee141a43ec277086521ee14f829d04e60c3a215c40708a610aa43cc01510ef097412f829c90eb062c11a82188c33184c333456d8c32071e2b6864d09fd04a60e3812900ed21ce0c381f7042d21c60ed818b034521be17482eb053d16562ba859490db17bc330863890d71f7c30c486983b601da433c63910cb198430c48638ada18341f9486186420cf242fc29f053a0b34140484989ea105c424833e90bb0c1c2ab84e090b70e0c28348598512113242bc0b30e4d209e41385ee90ab078c382485387420ce22d3c65b0b4d21463f5864c8e871d0c00a484f87060de43c9484d89ea0cea425c68f0ece01da424c0b100291c9e191809e8c37194430d46858e4e1a1400a48478ae217c419c484583c6068a421c0b906f203e2420c38306da1e8241fc173034120f60f184de907714c441cc66b0c1520de1b08504906b19b431b4833845614d2418c069055215fc32d85d6905f0aec1da482d8426085c09680de8c23184c308482b86f6141a414c3ef0cbe209e330860c904b0c7c1ab48238fee18e2410c66b0c6d188e3288622903f033410a45b58aea16d2335c66d0cd520763288670903707c410a48198ca2193a40bc413089520563f8864a8aef0f0c2bb85f50691204e1e183ee8b6719442d948118ce217e632885f8901f0c7c1a9464189da14a4320880d8cda1972405c0b106460cf23f2c2390fc9202632084ec900f0c4c1d58332900b078c0a382528af301a4023857d0cb215e22c3c3950a4915ae034856b0b0d200e1d283ee900305e40ce47ff8296054c03b47fd82f21fee0f1819e8fcb08f40f18077009e1f923fcc265066915ce2b985f28fef198432f47f582e607fa3f9c6170fe319b430f45af8cda16ba0b0c16108391fbe089811100b6040c0808563800201a42af865b0afd158600085630ac11fb631f861c8fd719842f747e980020aa42b086490bb11f9e15d83b68fcb068c0d2815d032515a6000856b0ad11f8e28985268fc3197c3efc6610c991f760fb82148fb7063c0d142b9857200520bfc17f092611023ecc2f307460fca1ccc399077a0fba3ebc4550e3d1f5613b833a8fa71f443d984550f691f4622b84530f79) (ReplayFast.packedGroup 6 0x240a414c8290a5100b6011802d0341279e01380310341279609e880293c71cec23b86f093c31fdc29649df82e610c24eec3950675247e48f88c48c9f114432749138172244a4edc265084d25e64bc821493b3025c06e482787421d3c41383ee911f063c44749d781fa025c07149d5863e02e419e453786260d1a28ac31f0675103e24886f50a6e145420749d3883213ea4e8c0b7067e009c07c49cf8a2e14c2466c27911991abe17c86ae939b13a4216450186ee140230fc61f087d272e1b5850493931fac2fb482d83e620b24e1c1ff122607d40f989c2938f104c22649c586f20cfa4e1c27f04b9270638685130e45166e2cd866291ff02ac1d588ff110926fe18983170886157c2e58284937b0c0416f49bb83e2084a4dcc12701b926de04d80e286370c6418d87e88af709bc2e2857a936b09dc21984f5067d20862988821098526ce255854093632314411c823098926be3f686650a4d26b61e185309357149c41184c2908f02ac1d58847110926a633386110cc617c432e85f50626039c3a786ec934f109c2748330907720ec1f549a583ea07cc318414185f2050441a4137820204dc08840e7873e0c4c1e1890b0692039c1f749a38a96140a114c229044e159a08dc1050235211e42386628c57198c2f8833082470a243cc4117822e048c1f746298c56126a2f3c3cd0936179c302440b8bb2102c2b0447d845614ca154c47d055218a24d0c2e105ca0faa4cfc25904aa0cc24cec4130861266e3b8874d0d3220c24ccc32509f51726246843e879f170c2e483ce932f07c44cac2390429264e3c180130012004431f46518ece19424c8c233046215fa4c7c13f07e50e5e1cb83ee928f098413184fa87130b1c19c411b862a0e5c1df83888233046408d853491930b9c17285309157096412d88088fcb14641e387e490f7146411684950a6521de0f88249042517a624885308b4b0bec2f485a490cf0c541cb83328fcb08bc29a476381fe0eec1c9475f90421312328c0090ca11d6e3d4879d06261d3a343c0090d0d157617e855d0bc51d5e04b80de8c5f1c4c0098009002218ba3a9c86709891d3e05583a106651d2e04e84fa8e8f1464454474382ee239a3a0c5190de91cfe224844d039a12c2387c53110220d1a0e4c1c9095d1bd624885328d73159c2e682568d130024344467b801219ea207c3bf078e20c20adc1a9081e056a349c0090d2514ee18b833286b30d641ab853b0d711b5e0f9863e8d7313d422446af85e620c2349c011002617ea347c289089213d41a946898026004434246878026004430346518026194233fc3bb07dd19ee00980110c61158e0d385628cf312a4224466d882a13ea330c0510616023a32dc2d905aa0d0232cc4091011194600886268c9309741a04647912221da322c23b0fc9005635180148c871a5c321463f8d5618fa31ec6790c7918c635386308c5f1a0c31746278d1e1d0a30ac6930c4d184e34f86148c0f19ec30945ff8d36181a2fec6af0bfd17ee33f85fc857b1a2c15e45eb8d1217aa12fc04104bd0a2e175828a850f1a2c2fd425785c6095a142c2e30509095e12b8286850b095c14242bd8d0e0af2009c0130579002600482bc8023004415e40158eae0052321c74b002918fe3af80148c7b1ae400a46318eb60052317c70f0029189e3a380148c2b1d4c00a46138dae0052303c74f002917fe3b180148bfb1bd400a45fb8e8200522f5c73f00290ade15b801484bf097c00a426184c20052156c2ad0029097612e801484c7098c00a42a98c0e0aa2034c60700d1000630380008bd3181c2f445d18c0e17422b2c6310ac9179e318862e8bc318c42f345a38c92168a2c4c6490b11173632485cc8bbf196c455455f8cb6157a2e2c65b0b8915be32c856e8b3f19642cf45c98cb217fa2e0c6590b9116a62e085a88b3719442cd40218ca200822c2c6610b09160630985808bb7184c2fd42cb8c7e0b2a2bec63f0af9167631f863c88bb19b422e43898cda0e220adc66d02b513b632384ec8b37191427645858c8613b222ec62708b9104630a8410871317f41c4431d8bd60c72165c5df059516062f082ca8553176c154415b8b36056a2bec59d02b501a62c280688adf15f403445678b0201a2010c56f004100062b380008acb1594000487790ee21ea42fc93f128d175e17385d69093098c424457990ee217a019c0330af122960a888a4907f114c464418180aa20fa01bc0370301060e01b8182863b096418e441184b6104217ec2e105f909c612a827089370b9c24d43cf85ca0f3a1e6c2e5079909be12a826e808f00cc023428780720a1a142c03905090bee17082fa819300d406440c7806a031a496c2ef1259235e17688d6861f0ba418740df807a037a071c03d01c5037601e80dc81c300f407044af85de12ba0c9c03f03250f9617683e489630bbc258416184c6058220ec26308390f9e17683e687c70bb41f1428b84be0a2a259c2ef0965263611c854f04a5193e24888c08bdf193c32686510cc2198c2f7898b921214a23efc7df09fd26261448448930f0c4c0618348930b0a2448645838b0601a2452c557114907460c681d08abf157c00049838092067240ec3c30ed51f7e248864f103a14ca2dfc5c10b7d16ee33685ba8253022c094465f8cbe1f7c30c498181b20852475c0d511d5134e26985449013)) (q (ReplayFast.packedGroup 6 0x322416c3ab120d1226240847f1325096612c882c82430e7c28685290cba19ac4d685f506260f0c1a386630be20cc433386111152070c461812105ce00d41f783eb00fa159c2e68257058215bc2f1849105f9120e24182b109110d3e170834e905b13a44df449585ce1252357c2e10d5d0ef617283bc87970b941e5464790de191a2adc00b1425095612a855a8637096418d451d801a20b2120c24112f1046e28e811a82b707bc0ad495389a228a239cc54f14751be6240842e8cf3106433c46938df21a4a344c72b0d1119ee3bf867a8517010414545d392a61ce22e4c315062e15a42e985dd050a1722528c3ab0bf1292e05a817103fd274602589d10983280407144bf84ee0cfa1a8c06d009e038c07d434f898212fa14cc351069e0a62519c1f90c61260e3bf86a70b72284c516863109ee239a42cc1e1130512e60c78289097211340f081db146512e60c7885909ee063c25c4a4988ea07542624a4590321862521c6230ce21d023fcc40509d21fe42194a3389ee28b2517c865147128b64a4897b00ed28ae07280e88093078402481a49453117c2424a2791421d02512c41b0312112a416c00f105928760d6845c9433099421949f3864e03641ad49e982e202ec48a49c9842e04b410949af8a1a14c2471c8e3122926a618983ab0156240230fc61f0985261e191893d09f207fa49ec16b02e20982474c7eb0fee24f2471c165102121de01e803f042d218e09e83a510c5206e0c5823f0425204623889af147100960cf802503451a460fb88e88d1b268c45387b08bf3144c48045cf809a09ec14d45b983c2283a25cca430426068c0298948843f12442388451043e1314112863704261fc40bc8a14888b0134075c175034903a607486cd01d203ac45386c2843f143423889f281d703a44d186cf11fa1b040758a330786087c2fc88c3017e238c112820910361ad210fc39f07861434331860f0ce214941f584b9135903a643f80e91346261c3e740e989fa03a4100821f0b72173c283837d0a0621fc0f880eb11fa092443b8953042a084c28c80bf02f21a4422287950f121d94346878f0dba27241e18491074a08b4117883b05f2160a222c9530a3211143d187c10786124446188110a6111164a9851913520e7c37e879d0dbe0a142948477092217cc32e84e90fe21112348c7990f161a443d740e981d227a44d187ce93d303a443f898791fa268c512414182d605c42fe40e991fa261c0a08717114e1c640748a448e8b12443a24141930e143447e814112a608ac453887f0f12272636e878b027a289a3a2c451139105064c388fd01d6229c28681410f321a4618980ed0dc1050607487450d221da436f8953027a0e7c286822b110a23fc41c865d0cce0c541e3866b0c2221ec29981410fb227a2074c3c301d1261e47e872310fe141c3ca837d0f5e1e8c1e189870bf2254c338874784561d1a4e4c471136117ce05583ab0be60cca076c0ab07562412075c5030aa62862074c31301d203b407589c9121528662aa8a2d1462292c2868a490d9228644a9887f0f2228ac517822b0e3d28662aa8a310a5e292c51683c30a1a05ac0b88173002a1ed43828479143228a41bb80b306460cf41ca8a1d0dcd28661cf8a18945f28bc48a40e9873e03a2524c8fd149103a61f7860b0c1a17d43f588c301d22552527c2d50501286e50d866e8fdb11c43f68a38949b23f436f4a4b8aa61f1a4e4c9c9118529262a9879e948f19bc3fb8524948b21fc38a4a23867a0cec059825c93530e7c189854b135225745114a43807600fc0d14a41862602ac1d58479120128fe28683c3143d28f62f88663073e2572413c3c3027a209a51dc23b094e150251cc471146d0cbe29286630c3610b41978640946f101c2288428946b0f0c2fa866b118608244544a3390fe1afa518c54b0aa61f22517c0a1120528b62a987aa945714341e1839f115220e433780ed0fd62552514c5530f21289e3c587950dba0f0c1d28838942707e44a48a12944b1e943cb831314471bb447f89529427284c03b458f8b1e03ba510c45f0965287e1d28a1d827a20a250dc7f7111128664d48524942f07ac115820a923f11c4248891f142b101c22884409427035c10a4a118fee2212507c053034912fe35784bf08b906460fb8191042d28360fb825e810f067c04381a09237143448d4877831e21dc2814803827a0f0c40146878db61a1a4ccc289089d0ca6290899881330ca404c8392921324242924335866a282e2748426881710242054a0983c2076c4a48077140f034410c4a0580aa0672487c90f1111156e2ad85c304dd12b6256823b0a81280e06880fa940303f409380f893ff01540d249fd893a10644c449fb8aae0c1c26f45d592c217544f8c4a30a7e04c42a049e380a60a6a4a9c95313461cf2431c8630a59254e28389f10a5e278c306873b0a06155439886d512a627924f1c73b0fee23144f188e10e6d254e1b5895286c30d8428349f388a227ca4fcc6f108f21cca3f6c61d118916363f6858c86830e541a0435985120d624fbc39f07dd20e629a883907dd1d7e3af853293eb028c2b049f38dea12443af49f190b61ada2a4c54911dd27be2098417032527b62a58504877b0f141de883092f3049c09589788997132c29649eb88ee14b21a0c2650681125624a89e9891e20c2481c313073e) (ReplayFast.packedGroup 6 0x252a52dc0c914b624cc3184a8789ea106c17548bd8a3204041e388bd04452a1624084368bbb02ec059863088df11ec23785dc95070e6c18a8904950302ec0ff4a23817602cc321440d881a10fa175c2eb144529fe05d80b30029243e23c890e909321f442489b494fb077c44e4a7b806209720e1c66b0385261605b8014928f02ec059863c8fbf02d40bb81fe8ea705c43ef411d8f4603543664035823a025401a44738012004c4a3433784ce11cc19b45c98626172234bc1f10d2d0bd617382f4881711443a9425b84b6102a35cc36d130900e601c86b8919b0de44664a3b80a628ea4b6c14d12d923be2aa88ee94f300f406d807694ef02d4057863e94eb118420e4a7382f2193a387c76906260b8c17382e50e1d05660ac818292ef077c4bb8a0f83be283c03b4a0b830e067a3b7c6910edd0cde505833694e3034c07d47df82d618fa1d4c3a904ce0cc230ec4550fbd0e1e44484790c3a20fa083c387062e041a456c16b02e217ea064c16f115900d601a80c894df0c9c06c835494db05c40b5801494d707d42fd4a6981d21b2a533c16b02e218f2532c3171011298e13383388a2f145c1df853493a302bc05a85fc909302dc42446978d2e02e44c381f503e62744321488d83ea22324e1c1731385296602a8a58939b186c2f889cd0661298607c816b02e2033c31f4a5f83a6281217ac6af0936175c31a82f50ad5295e2488a5694bb059451b4a5b82de05dc3184a59817203e40ff8a4b007a05ac49e825d067d295e3f8866b0882138c2f44a5580aa09dc14e4815902a13fa529c815088528ee185829e94670bc41f94397877e0e5a516c1c70a5128a60ff8a1382d605c43214a0d88a6071a504c16b02e2189a4f9c91b0db9271e09086ea937f02d40ff464984c219224d6c17702de190a4c9c03500720d323bbc03b0eed263e40c892492f70f0c29b46b985c61ae24b4c0af016a18c24adc16b02e218c24a5c0b30176251a44dc89b0a851dae0c788d90ed51e0e00480130f05252628f852100252516185896091cb0284482489f8a3e25a244dc3e100ed21de0f384e090d3063c32281a29047012c07e481d809e03ea3ffc14d028e01da23fc48108fe19ea3eac52107ba14fa1acc0cf01f10b0e1b6828900aa23941ac829d0312033c161478784ea10ca3c1c0110c791dfe0048011002617fa26ac07709aa25ea1dcc87709aa0ee23bbc05100ed1dce41185268c5718ac4ae476f83ee2604318472b89ee063c22680250e551dae0c7872b138d09f6290827d08651d9e19384fa8e5707e450647138022005213fc0110012004c321427d84fe09f415e86db8022004c12e46bd8022004c00486128d17128c26b41f783ee28ca25cc4a308950ba618f82e8850f0a1c25c4689850e21a2322c2871411156e143855a8bab0a1c5164553850e1752004c28700110046143801080270a1c0094523850e2522094c28702511356143894487e30a1c44f43b9850e226a0efc28703bd0dbe14387fe85df0a1c3224077850e01da175c33b005e0cf2174c35f0fa90b0e13d825c85670fbc16183f085570be44c742878f060a1c32687f705661dbc36d891d05550ad628988dc850f0a1c1b7877f0c3213fc3bb845713261dca159c2b50ece0acc3c3855105d21af41ba881c85d30acc3c38553135a1c4a15ac2ab056a198c40c828706de1dfc344828706de1dfc15582b50cc620644c989250ee50ad644286da85670acc3b382b50c9a1fdc4ae83ab0db50ad61b7877f056a0bbc27f42b3856a0acc17582e911e50ace14384b506de14bc15983710ab10ad64a5877285670dbc3bf828705660ad426a877307721dbc1bf881c89ab0dbc3bf872b0db62214331881909fe0dbc177877e87731434176c47108ae256a15ac36f0efe0acc35e832b0a1a0a1c17582ed0db6086c38981f111ba03b43b9831302e61dac0ff89f3137e02f2159c76707721dac4a58773063e14bc34582eb05660ad417681730a46135438989f303e213ec0ff84170176098a26ac68b02e6135435e89ad86de086c3bf44d586c613524a5c28706de1dfc3bdc50d11b90ee61b7877f0a1a0a1c1dc8777132623743b943b9850e0dbc3bf8619050e124428682e905da192c326866b0fee26b43b7837112ce0fe21bdc85b01d10dbe1b789a30f0d0dbe074836f0ede15543bd436f86f61dac1b7850686f704843b3837b12950bbe14382eb05de11541dc49b1892226c24dfc2eb05d2173a344c6190eed0aae15a82b305561a224bcc4770a4d259e1ca895c905f0cc445b85248ef70e0440e44db8bea02fc1a6428785de0ba4143877b03c6136a2a9c2ed05de154a40ec15112cd154e11c8544850f1dec4bc85530efe0a1c41744d58172270a143c4d508d20ad4155854f0aae1e0c243878702e6069446286670c220a1a1dcc3b90eed0a1e3b782eb05660ad417482ed0556173c02a86bd04361c4c0c382870d0e27cc40e89e4905f20bc3bd45538ef6154c417499385d60bbc1dc49798ef60ad41558487127f05cc3fd48f384ee0a5a435c45311e515b62b68428905f078c49f45718ae2198c46247538ea628da29dc86b107d0ac6158882e814b029429d475389221d4a39cc4f30e7125c626f82d109b1256e1cf8970920f0e7c19c45318a9e127c2a241c38a6a070c298486f8fd61fdc484458b864e256a064c5830b16))) (q (q (ReplayFast.packedGroup 6 0x2214320862b11460b5c480865d0792040c05685bb117e07bc0d680010fd2099c208415d8f821b1c0ae87c3013a1c7439a822b003e144c372836f0f520e941e1813d10710dbe37287c10e6a144c381836b0f7a11dc00f86c713521e3c04e871d043623e43df415d813a1c7400f87030f820dac3de84770e6a144c37289a90f1e0574086c37713d9007e3ce801f0f8604343df854b139504363e0836b0f7a1cd4289809d0e3a1e7434f88dd0f66086c363817300aa0db40d2824d14e21a2200fc79d0e061f041b587bd0e6a144c04e871d03d61b943ba87510d3a08ac1b78a1b0cba16ec33588bd117e06fc1118533035a041417a88fd0f7e144c50d865d0b76088c082866b0a6607bc45e86670c2219a42d483a508ee28b41f984bd027e043424a801f0ac50dbe3ba87510d3a0bde11584770a2607ac46288a305ae197433486670202040c08285bb0cd616a41e688bf03de06fc30086050c1206b42b485df0b06016c1d681d705ee007e2c0801f03710dae39a87c10a26027438e81eb0e061b9434f84b509421b1c26987a902a20dbc3ce836906d61f0c11585e70cba2214294878f072a27522f3c5130b7619ac45f811f037e088c4938533035a04142f3436b87ae0daa1b7c4d30f521284363869f06de1f0c2ab815106fe22941b583db03be094c11d83f10a7a1ddc330896f12fa03f21b7c3450516134c3d4855709421b1c0a887030f821cd404e871d06de1ecc183837f114a253c47984010c270e2c1db436f8456144c444865d0cd6078c1b7853289a71f0437284a10d8e1c0c39a809d0e3a247433386110cba19ac2dd83a5096a144c0f587750ea21a7c34e82ef0f8608ac45e88bf124e06fc29981ad077e126c17a863507e604fc2b542ef83c60bbc2a7880511be094c03b8135146622ea250c09d0e3a28ac0ae436b8aae100418683f109a6094a09dc13b022504e609c83ee86cf0e84440415d84361efa04ec735013a1f0206cc5f1155902761b387bf01b21e740f8815d0cc617c440c84ff013a12843e881e30ff606940c3804d00aa1b9430986c7152e0daa250c0d90f3a1ecc11680a10dca201c3c780b30176184c140c41710f902761b387bf02ba198c40c84ff0cce18442f8865d0cd6144c06c879d06ce1efc34f816b02e205cc30987d303c60e043638281013a02cc3728a970f1d0a0606c879d131a1f0c140822512c614cc3d4836f891627ea140c98d0f8603643ce82530aae1b9440187a8813b1a7c1c086c703c61c0c3d9847901b21e74140806f00ea21d404e86e502aa2a5c4fd885d0f1e128432d8486850303643ce869f06de1ea437289e510c62a5c1dd83c305e21e3c3e183230472153c2a184e10cb60a021c0c0cd015e015443a87ff01e90576289815d02e61c0c44387b282bb144c0ae87030a4e11e423480c90f6505760f886e502ba22141b5c78f016607fa0aec1f10dca184c4428a810f1d03661c086c701b21e3c0f887750ea21a7c34e86bd03fe1b9439a87c10e060eac0ae82250472148c3e1807912ba23fc423865d09d616ec0b981ef0f6609b42b1415d8d7a07c40ff898102ba0daa35ec6bd03fa1d6c0f889bb042a26040c58613009229e23adc69f0b72148a395c3ab13c11af61c080d9001e001c05e40d986be036405d80b30c2621cc06d80d9017602cc30981fd0d3e061c344819e81b30c7c0f8869f03fe0cfc19e803105a6018435e80d902d629ea35ec215104a148c1228247051a0a3c047438186da1a7c0f888ed0a46053406a881c86d705c4309436786d61ea41b388f90f1d0d9e1b587a90aaa1414372836b0f520e041b386c70f3a02ac18987350f821c0c28983ab11c2240423b87bc86d70fa443f878f0dca1f0438188e10f7a286c33185f10a0e0e0c1b5875b0d8d0b5e111880d0a4d0a06290851f0d79070e286895d0386197200ec01d04e100ae01582d7050105d60ba804886af1cac47b4327864e033c1ab4a1b874a27aa40fc239103d158e28c8223117e040408185629373286c4b1482b905623843c840f181e2025c4dc46db84f209cc36d49b38a3e26ca15ec2bd00260024008825d04c20cea23ec51908f92ac61d585250cce02ac2b98338955f144c4044aad8c1e204a2cdc59b0a55143e287846b0a49171e2e385e493171fac3fb898a845f0c2c26f411f845e088c08f8534881b12342064aab82de07cc0ff422d83e21fd20dfc22d044206fc29942af855e0aec2434aa9819602bc07a440b88ea102a062c349068e031401c4029874a28b2002c0050052038c4b644c1898203e2239c9d3002211cc00480130efe13bc12f845712421c4a4fcc5290a5a144c4fc49e1945a144c27f86f10e66193423c89e0954f049c06f4aa588561cca4e9c51f13a52a8e2908392954302e41ba80fc92cb05cc0d2415f92ca18620aec15d02be084a54fc0ab0dd526060fc8980953b11443db4a9b82da067a13ec4ef04f92a6634885fa952f02ac403488f911e1ea254ac30b09c12a4e1ce8a6287bf0f7c2a14a91834a022426f444188aa1102239c2bd08e52a3e18a833288e70044239494985ca2a3a389c51f0a4200244a48712951f0b8c29b876892bf02ac48145e183be257a2c9c5e10b252326464850d0f0107be0f781a9117d2a360b2842a950b09d4542463d8016000c31e4a8b83e223b2544c27702e610cc4da84ef082e) (ReplayFast.packedGroup 6 0x215c3d681190422071a158c1eb155d084622984570f5601542a781e303461af40c683f1100a01da0f4c52d0f5d02062408275060210dc4de84e102ee020402f41b18f5e064429341198dc21ec410882f702321c6402a81b105622234260837903d10bde3cc87af0a1a20b2158c7af10ae1eb437f816502e60e1c3d341b180aa084408c87190f6207a405c87bf06f21a5c19e8a5901fa0ac400782470f7a09340d888b903a107a63cc87af10ae1eb4286878b07560c4c51689050c56028413282f709ee07a40fa86411426108421987a685ef1ebc0ff81730e621e9c0f584210c8108463d787b10a1a046438c8345042214a432e859705ee292c02a836d05120c9c4018a590af10bde37f87af0eda1d2434a81e90e6208ac17b85e68b2f1ebc42b87ad0f62143437f82110a52198c30d834502321c643b687490d2a200c3d38479107e05942cb48038dfe1ebc08c87190f621db43a4869502e6165e4ff873103c60bdc3d542118f5e0e541d588030f1504663d781190323144c3984119823203340f88a290f5e1b8408c80d5105a1e6208cc1f1132a1ec443c87df0dc2220c11285230e6201e410887af0a1a039437f876d0e921a5405080af0172190c3c5815703220eac442865d0cd219ac2ca853309321fbc08c85970289220e3d781f1132a1ec4370850d15161e64108882d814202e441648798f4e223c43c821183e221d44b687bd0a46084407a487990ae1eb422987af0dfe11e405c86e10f1621ce1d58930905b20b43c546a380aa1a8a1abc18f03c624ac291835690d3105c13144b9807e12e242ec0730a81215e515885b0d85212e2a2851f03912126469884583e607d4321432785120c9a3efc1f10fbd20e61af844c9067086c38c43df87e20f7c03b456383de158a412c357009e148a40ec52304a5205e4a88212901b063403b480381720dba3ffc9350f8d022e04580768ad307844a14003800615a2208c00308210eb600183ac86d7000c1b542ef80060bba1c0c00307011b6e00186da8fb7000c53d47d380062a222f0c0030bc11ce600187388fa3000c53e47c38006283a175c00305d51f0600189768f7f000c4c3464980061922161c0030585135600184d48f7b000c3ff46a380061a8a3d9c00312950a1e00182868c8b000c32247a9800624f22eac0030ba9154e001855284bb000c12e42638006098a15bc003056d1e7600188788573000c15c426180060982156c0030559148e00185228253000c09443f180060fc20efc00303bd1e3e00188d680ef000c03b468980061a223bac21b0d911dae1e3811907dd1d6e1af835289cf0c2c4f14473894e08ec2a2443989ce13ac48041cf8872073a1e4c4390791072621c81c885df10e4177400188e600021abc35700011d4646580008e7f274c00044b98972000239cca8700011a3e34780008e6b2894000471d887229d2381c8f7000106460c8800085870b0c00046e5902e0002363c76b00011af64a280008d73227c000468b8d160002355c92100011a9e35c80008d4721a40004287850e000234fc8af00011a6e4cc8000895b12b400045538aa60002342c989000119e639f80008c8f2254000463d93fa0002259c9f10001048e0918000895f267400044a992d60002252c679000107460e88000894724bc000449d92c20002227c8d5000111364458000831b06340004447888e00020c4c18900010a2614480008897129400044498952000220ec49d0001106e20d8000831f063c0004419887212ba0c9c4390325104e22780008737112c0004383889a0002145c4490001058621c87d280e7128c000407188720582035c4390839010620c8000807f104c000403d88720a2a01dc4390965002e3ed80008007000c01f803d00161a9c03580410076191c1c180e8807f002c45386a6807b00fc01d8844801b0e6c547400b80d601cc038800b10961a7c01e803b001a18f40a88aa080170034001800b0d36193434286ab1422181a34dc69b09fd1a7e00680030016190c34d84ff0c9a1fdc34f469b807e00ec0d181a103c605cc34d463d843618f234fc00d0006002c34286ab123a181a34ec54f0a851a6e34d84570d451a0e1d58a2c807b1a0c01e803f043200ec12281a28cc3144c4bc41cf839e12ca304c959124915a602a80d511d621d43ff439d873e220a19bc39d066d15261cf89108a230e9449844d386f2295209cc3a1027112f602a824f034912862888a8288230fc444d43c9861601bc26f8a2115290eb60f1854f131a237c3ff8739077103ae02580ea86ef061c54d436f863e0d8c19e436b84ee0de4424415d91d2183204ec1f510ad007e28c883280031cd437287c10e06144c1b587bd08ee007c0ae80010f8602742a481510f7e149c33185f1068a0a2c46e87b306fe015452a80fd0f1e0284403409d82ba007c1b587bd0e6a1f04289809d0e3a07ac38186e50f52286c32e86630be20dbc1bb83830f7d0dde1d288dd06f21ecc3c7831302e62024198840514310dbe00087c302ba007c1a2828b06d61ef439a87c10a2627b43df88dd0f6605cc02a85b91121000600f836b0f7a1c0c3e086e50e6a027438e822b00021ea450d88a112c5000604e871d0e6a057400f87030f820dac3de85130dca1dd43a8869f0d3a00043c780b906ea23bc3df88dd13861eca000c22b08ee144c0f583ab0626)) (q (ReplayFast.packedGroup 6 0x100a1a3c30706e204a451d8297053e09cc1a3844b083a01dc1ea84fc868f137c0cc841281ef04a414687710f0203dc1eb82e98f0a232433787f711121bda07bc37101ee1da20fdc40703f503de174877902520a343b882e705c603dc203843f0c4a188c2ed867111921e141ed81df068e1aec05c815101fa094c02883f0868f0b94171834d017e030c1a340f785d21de409480f70d76086c1ab8710882b0b9417185f50cd60d3446480bf01861e141a3c9970e2103de18380b902a203dc201812f075e077c42f42e98f020a343b882e705c211c444984c2851b04a431b87790a02190c17487690dee1e0417382e108ee0a3426142e986e209dc19d8781063e0ba41eb833f07621e1405d80b309fa0d1c2f5841508d205bc21a463782520dc413b88cf067613f41d8884d0df10cee1c5839106750c160c481a085ef05cc4a0412982520bdc1b88305060e09dc1fc88cf075e13f2094c371025214143be41298c6e1dc4229840703f6188c33888c90f0a0bdc1b88305060e0fe401183af09fa127c2a2812909bd18de3c082f706e20c1418383f900460e541d784fd10be107409484d70a8a11a43c2850d148e23221b9c0730faa13f2182c30507620fe217bc3730c861de417b87690a021a54146c28d0c6d1a563bc878105ce0b84261850788ee1bda1b9c7710a0e0dcc3be45078f021de4238850105ce0b84261898f0c750dce1b985068a031a543b884570a021df234ac64308aa19b63be83730a11190e0b9844e8c1300fc45942f78ef218241ae831f054e0a94151806700ca018c407862105120bdc4cd82e904ee0ec41d7833f09fa02ec05984150bd607cc0b7866d08c610d217bc78105ce0b8c17082f68c830a243ad462188aa0a2230fc3fd011a0fe2304c8370ef9179e10d87108bc321fc3be428d85ca0b8c14645c7860e1382272c41b031213922b6c8e70bd515a603b81df0896137a2acc37f02a2100a16bc51305ad06fe28c81be823f146408f455780da1782193c36d064d05360a6856888e7153c239440180de1ef21f4c3e90ab10e161f4838482ab0fa40aa43b587d20ed2187c3e9061d0f961f483e487c70fa41f143b387d20eca011c40100450fee1fd802287ff0ffc01143fd87fa008a1fcc3f90045100e2018022829f053c011415382a6008a0a4c1490045052e0a5802287a30f4401143af875e008a0a8c15100450fde1fb802286bb0d74011436986d2008a1b2c36500450dfe1bf8022861b0c3401143098612008a183c30700450fd61fa802287b30f6401143db87b6008a1eac3d500450f4e1e9802287af0f5c0114305860a008a1d8c3b100450bfe17f80228a9b153401145558aae008a1bac3750045154e2aa80228aa31544011437386e6008a1b8c371004513f60098011001217aa272c28907050f7e3a88710870f0e7c4d0437d86fa008a1a3c2e505ce0b84286882085231e04281887f0eca13f41488023073e26842a5860b0f0a19ac46442f788e2101c30f42918aaa1df2146c5f50fe20d1c27481fa84ff1a24129421783c6248a0fdc2e305ce10fa0f4c291051a0cfa079c7bd031603cc43a400b904a002a0d8c52107bd064623487e28233148427d402385ee008c08c81f1042e025c0c88a130ff5046608c86c310ae20cc3d640238046046436188570f5a063c419402385ee028442b81b10f1606443d787ad0dfe1a540fe87310dc2144c1d584e503d20e1c48086630c4213a42f8861b0672008c3d38453085209b40b387fd04b1008e3d781b10f161b841d581190d860bdc05084e503d2198c2f8833904ca1cc428989a90f320e1c33783b303f607f40c881e312ca10cc4a08437004613bc24080bd04fe025c04c83bb07ba1ec429a801f044a085438c44e58dc21cc417b81fd02321b0c0d8878b0dfe1ebc23484790f4e10dc271c265108d0e1e3fb87eb07562422194c54f0aa507a63d786e1075607a217bc1190d86215c3d686e1070e1ebc0d8878b07561bfc08c86c310ae06443d6816502e61e9c23c81e90cc6186c41f8328836306c43d786ff08f21e9c23480c905ed13060b581890ff506c60d881190d86215c3d6816b0982061c41944c18ff60642252c1f302d607fa17bc173094a13dc42441b1944606c417b87a68363046436188570f5a06c4331861b098205941c344c190ae1eb441f819102321b0c194c35710650bee160826f0b8e0bea0c8c19102ca1ebc42b87ad0f561bfc23b81730f4e115c46e84e30ad906460c887af10ae1eb43d586ff08ee046436186e10652086c38c84b9094a1e2c1d585f309ca28b225cc455010f063c38180870a45129651181fe8653215c3d6811906521b0a1c3c1ff065307c441942118a26236a0c8c00f14261b8410887a70f56215c3d687af03222372108c41702321b0c3d7843310fa09943c588470e6104663d788570f5a1bfc10880b90dc21e2c1d58119070e1eac091c4770cbe14b208cc211016a02bc32184c10f4e046409187ab031212e2091c211016a02bc32184c10f4e105c4d687af01721e2c37083ab108a028408c86ff08ee14b433185f1100e1e640918329095e129400982d50865165e0c4893a89831ebc10886e101721e2c42b87ad0dfe11e41d583870c121eaa1c3c211016a02bc321805503c62272108c6ff0f5e0bdc3d3847904210bde0b981ff09ee239c42242118362) (q (ReplayFast.packedGroup 6 0xb1e00088308553000415442c38002177a153c0010ad50a960008582854700042bf4069800201a2148c0010add0a3e00085d884fb00042b34033800200ca0bac0010fdd05760c786e4824b08ac30e40f78a2600a2040c3f1047608e403281610b7224ac0b5819280c70e7c031823907e2270451684530e3601960b985b880c70194189839f01ee018c30c815f0c9a144c04086f080c71c7c373873703e226ec0c388ff0a261b2451683b9103e114c03140f780ca0c4c1a2854f03c603dc1298965026a021409281f1132a206c1d6855b154d04964e0812481ef0e7c4fc80f70cc6199c22985f10c221b8c3a782ef0d89049649f839f120a20a405083bb094a11cc0c9411982e61c02040c7f7073e27aa033c1e10d12076c1f0884b0821019603287170e460cac1d9806708a61f5c38d854f03c605cc12989ff128216e404081550c5e0f8409283251545019e36984ff0c9a1fdc442870c80cb07c44ca806700ca1a24097824f12e9019603289bb030e07c44ca8119045a028404b811d088a18fa08ec39f0bde13fa08cc00100ce01944dd817903e213fc325864d0fe21fac43287f702320e7c4cf811d0f6a1e7c203850f11da110c36482850b960574006886f06720b1c2ef415d81561b9a08ec39f0fee0474488879a823b0e7c3fb81f111da1524362898b01561b8a08cc00100ce01944dd817903e226543ae811d0f8e1ee450a8407091a110c54f8867050a172c19b85de80cf01940f8881b0a9e078c4c6824100ee02144b28067130203dc3a987c281ef0e7c4f040678dbe1cac3d1406583e2206c22a845300ca1e6c3cf81730a9e078c4c682410f8501964dd818703e2206c26a898103c2018c4c6808512ca06940b885fe80c71ed40ba801480030b84172806300ca019c15182a5054e1e04000876505221df408c80f7073e09f41f584530c1a266c3f587f702e605741328433086e13dc23481ff0142242207bc72905c60b94000876501ee1da429b85f70fee0b0c3c040f781ee0f5c3c288c90cde1fdc00087650f020b0c39440f786ca03dc00087650f0207a414783f10f0a1ca4464866f0fee0b0e44286d8851f03dc147871105221df414b821b0d750a5e1b2805502a203ec12980d30d110a3e1b280f703e207a4146c5d50a46062c4dd41e98612054c011412983e205ac0c386911392148c344805303390466148877d02321dc40f4812883f703c40ff41e983d203dc00087650f020b941738301060e0e1c30585f50cd625244d7863d06e61e120f4c0010eca1e0414681e90fee0a3c3c2850d11921c3c33981fb0c220e1a147c0f70f02127434581df08d212cc2858526851b0994146815d8f0200043b2839f02ba0e1a146c0f7051a0a5c41e80010eca1e04039845f051d0a5e07b80010eca1e0426b868b083a0a3e3c284fd0a1a1c3c1e8832505120d941a9428d81ee00043b2878105a60b5426b84e100e6112c3c2850d0e1e0d94201878f07f109f6148877d051e1e02139c3db0a8907ee1448365052d07a600087650f0217dc3068949070e0a241b28307052d0466148877d02321aec10d8711010f07c40b980868233060408c812b82e6223208cc03f02e606242b640f785221df43c080010eca0a9c15282a300ce019403180f70aaa1de4095899b0aa21e1428688c90e1e19c440c84ff0c32188401f86790d0a117c4ef40f785221df400087650f020e1c305866b11921e1430788190bea252415382a50546019c03280630a9e1de4095861913360b0c14385e70d7500062f0800109ee09f43b881190ed209cc13c80f70fe207ec20d80410bd61b6c17481e881ef03dc17282e10c160a341f542e981ee0b9417183790162202c1ca838f13421c9c26d860a84e703dc08c8769000213dc27a84ef04fa1dc4174845308360a343d989a1067e182c1bc81e9882a1aea08cc00109ee13d4277827d0ee20d7c08c833f05d21ecc229841a8233000413e877102561de408c8453102a07ea08cc35f02321ce2000c27d0ee20004094c12b0ef10466144863d071a1b6a000c1e904fa1dc43c080f705ca0b9c174845304e609e4094833b051a2684305866b135e1e1408c8000867709e4191832104c21b6c20e873483d30cec0f48778867709f4095877083d30e4435d828d06f20cec3c2827d0ee203dc4d0860b0fe207ec3558055054202e43df81e8872309f43b8812b0ef20e4422982e88257115c449812a87230cec3c2821b07bd07ee22981fa851b03dc146878084fb09dc174833b0f0a09f427b88d1025109f63c080f705c209f40bb843706d611a435d88630db10cee07b878105ca0b9c170850d051a20ea13ec33b08aa1de4467817310fa09f420b83478f6607fa19dc03f0c8e113c0b785eb01660c8c32d873f09f6148427e42e98f0203dc147c2e505c213fc32a861107d60a361d286d8825307d40f985ea81ef1e0417282e705c203dc2a885550f0a1de428681290a0e2082094c0f702520a9c15282a300ce01940318457133603dc09484550c8504ae3c082e705c211c422b84c28253154c3be40f78cda04a414687710f0203dc28084530ef20c1c095841d09be077c1ed82e882570d1c183837102520a3c26f81df03ba0f5409586db05410a3e1a3830706e204a4225812b05421b6c1c5839107aa1f44175412b86e204a4029828f00ee0cec09584fd0762) (ReplayFast.packedGroup 6 0x27e0fa80b303fe05cc19183c309fa1ee439d851903d61d1c33a86710b7e2064111892501fe1f1c04f805506f2032c07c44fd924e19bc3fb891b118a1b4423c86e289eb1afc3ca812b0df626e43c644db843610d433787f709b627cc3ca44db89b61b3435b891d0d61136e05c87bf119a136c0ff81f30c7e259c32444db82e622b43a9816b0bfe143432484790b0d10d63a389630e7510060d681a7058d0ed603e83ea859b15540a88252855b02cc05d82ac8483086c4ff86b0839f023c27082dd00c1020e0fa876680ff020c03f829a81f312a4200400f801e0dc417540e98f9e1cf437680f901d21a343e640e98dda1cf407c82410f9215540f180e903e20d5c18385c709be117c0e7891700750906289870b0cc2198c40c80e90c32021c46e87ba81f303e4166870a81f31f2407c8a310a0503e6289891d0cc617c407c86cf0f9a078c07481f106ae00a422987bb02e611141168377127e16e42fe818b0baa02cc12042cd81d2286c33185f110320b343e68619010e24943dd42cd81f21b3c43f88fd04831e5c54b87a4828307140c940e981f21b3c39288f501d203e621a87bb059a1e5c07c85f10fd6198c326814106fe1c2c3e784790dda0e84296414190b61f340a084fe81f30b343cb86ed076a015407c82650482136c27e87c902820b343cb84350f7609b4133885b0f9a1d8435684ff0c961fc428080a113a213d44aa833302ae10243d282e70d4d1406120805509b6054407e44fd860e0a8226dc2410282136a27ac7610d5a02844e88a8f0666055c18b82e884830dfc12084db8f9e0b343cb86ed0742216c3e684350f7613fc32687f70a5a11e4385424181f2099402a885b0f9a10d43dd845708a610943e484a90dda0b343cb836d0f4a0c4c1bf80550742255405087cf0a5a19742fa81e30f7a090407a8aa9017e01dc1a5828309cd050602a84350f76216c3e6845308ae1f2425481410312274426bca01080303f420080768283216c3e684350f76115c3e480551276068c0a081df015e2802254c18d113103e602a82cd0f2e1bb4254833106720c4c05087a506da03e450080cf0d120902254c2cd0f2e0ed61d587ce85a71fac43289a6859b0b3443f87cc859b015405c87bf086a1eec16687cf0e7a144c1bc833f0282202c1698843019603f434481510f7a09441da88dd055e1f2445c84d8859b02e43df888d03fe07cc1664435895210d43cb44a98f9e12b425487c8895b05cc0eec1e313fd06860b98007009603ac3ef81a103ba064a254c73d10b61f3409581730a26060437683ab02be00fc0c488e70bf910d60958173017207fc27b81f311a617f2166c8cd0bf909060a089fe812b0a7c166829c80171e5412080950f22002c37d872d0cbe1982139c1c904e61a2215ac4770ae1002e0058173095e00fc21982d5056a1afc1208095090a117c0ae84d68827104c38a408b807e05cc2198027005e03ac0c080fd1402071404542418a061e4a04ac00b012a1e5c12083d582e6078c129823b047a1f0a120c00b11c2090438a8793127e078c209817301d61ef444681850c4d090600580950f2e08e40f18253048202144b24241812a1e5c0f1823904a609040f8881b00ed0256005852f02e6078c4708793012a27fc1e48435088a1afc0ff821b017a1c5404b852304290ca621884d9039a24b215ac03f02e6239c49d888d01ef06243134095812a1afc0058173030222340c4862703c603aa04ac00b0a061e4c10d80870e29002e37d878d056a0f543c980f70f2a12b435f81e300161c5439680950f2e01cc2548971090e118423184a30651025628981eb08f212d4115888905ae19742d785bb0cd606fc0f78221003e11f408f81ad0916126c26f862d0b12168c0c18a17012a031c1e18306895b086c1ecc3570e2907460a583d9004503de0e886bf07aa1e4c3c68453056a12b426d821b0e2a07c44c6881b04821b7403b87950e5a03dc0a944db83c60ad226bc21b0e290f260f283c8896705943e044ad8f2e0f543c9878d08a613fc32687f70f1a1bec444879483a30ad4259830b03a207c426b83b90f2d074626b879700aa0ad425984ad07aa1e4c3c686fb03c6085c44e8193094e074226bc2b507aa1e4c3c68453080e1bec0f1879513fe059448744b3856a01540f1821713fe227426f8a0911720e040c944ad856a0dfc18381510806008c1c5841d83c6217a167c3fd059e008a1eac3d505690df61be8508856b0ad43c9841d056a1e4c427850485c70b8c1a442b5856a1cb20fdc0d303f609fa24ec225048e091407d80fd017e07f4400820a856b1e443c682b50f2911be081810505d1119609783fc886b13dc0fa81f311ce189a20eca2b0d7d1056144838c8827086c35f441186ca0fe2207c14b02a601da1f0c1e30f2107461858301083e1e544ff84d902ca121c231846508d20f84435863d03a212b43c4822513721e5a1f0c46308d201dc39685130a4e1974331866b0c3620fc31e84b306ae1e243cb87470e290f7e183829e87ab03a425a882a875b0f5c2a143918aaa054c0a58568870f174431943738206028c088433b863e1902023c57b008d0cde1d883af0c5d00060008562863700042ae42ef800211ba174c0010fd100d6000803484b7000412d41438002050a173c0010b910b96000840e85c7000418d4229800208a2170c0011321))))) (q (q (q (ReplayFast.packedGroup 6 0x171a048c31f06be02420e0c70314e6084a0cbc68905a106560bc88c1031d061e1ae851482b710fc22181c1006d036e278831f064607c43d481ff017214743d940b785d609841a1409185121134407812f07c9021604286b310b61c1a042ca2b0e0d012600186b2804b016c02b81eb0001005e1dc8017004a062c04287cd0092103c0488165032e05cc0b887b70f96036c3f682530f8a148c18681ce812300940c58085030e05e41dc80b70d961f2c0f880910f420a3403687cd041e247c17c40918f9a1f2c28683df0f260c4c0fb4049810a1f3405b80490f420f0c3e5850d0f961b2c50f86e880931f2c04287cd0ba614640f8828d00f20ee4012818702f21a943ac804902ca05cc4ad87070f6e02444c08889080e11e4112865d0cc619ac0ad861b0fca249c299842d077e126424b827d058e09ac2b0404983e20a3403683df0f260e7c4ae865d0cd601243b7819505f31f043e2408584720fac18783eb07c201b400b8025031608e416883e305f21f144c6854f010a25941578a9487d708e43e58017004a062c16881f1030e02dc36584d50ab61e844ad83df0ba61e4c374851312bd0f8611c87cb002e07c44ca80b70d9601b41f0898d0a9e14c434e808509e2142c29086e912ca1c1c33d87b708f20fac3d0875713521e4c32d8a9487d708e41f0806d1302256c3e043e180da08e43e282f9061f26043b7895b00910be61dc87cb03e2265405b87570ba6144c471822d0f6d0b462a882d085c71554168c40f04a5092e2918249079108de291824b043f0c2c2ab420f93061eda012c0250702084a0fbc0ed0dd1009600b802503ed08365138660832b089411c87410f99036e2a885550f9a1fb43e240d7827a163c48d401787721a2411b870703c61f140e980d70f9a005c10c89c9025e083c54e83e0802f1a2411b869103c2076c2ad8631002e1f2c38381e303a6065410687b7132e1f142288477046e1a943ac80bf01b604bc3d084670aa2174c28986610ee623ec408865d0926123417c82f302ce17d41de82e2841b08dc348855b0c6201344c1820f04f624cc01e8215053604bc1688467061e154206bc68903c6074c06b821f041a1eda10fc7cb0e8a1f12106c237041e085206bc7cb03c61f14248870708ee1a240e980d701b600f41f58187041a18c410f87b70b9e0bc426486390fee19842e943eb8f961f143a287b7041e27221f0c5d309e61f143e584770a2626c43e6814f0a8d0f7e2ee89148773063c4dd8381846e148c3448928841f13dc3a181f6829f122c3b9402f805e03f20a1c14f0285066602a837f07bd00c627380310f8503560828101058d03461418a52819b214c42886188163193430c400380aa000c0cc86890345000e05b80030d46062c0c380b1019a034406a87db00ee00f42738171041d0d3630c84750a75083e0b280150c3205cc32685ff145e1d4a058c0b103fa000a0eec6df138e1bb20ccc237140d050e4bf840281e705441ba80fc816f216c001838112b502c643a87bd01e9000e079820f033203ec0a1884100061a8c0ee814301e6083c0cc80f5014203ec1a681870f3e02c41bf84550f1204743d140b1816202dc30a414381e6083c0a183b483330d3407984bd009e066440e43b580aa0dfc07d4143841e12f407983b50286015407d83790772094c0f187c90f2204843e3420f869a062c25e820e869b12f4322834c841f034410788df00ed050e25e889701e612f40a18253077316e4291414381e60ed43518689048a03443ee821902f2066407a814308aa13fc32589d10786295a0a1c0f30d12034412282190332280c1da83b90f9903ce0a180f28773213c09087ca876b12f40f883b90472237a1d1c3ab13150e1e45b839c869b0674079804f10390d2622186a68293053c0a4807686330c2403b42c5829e0c2401142b386fe0ff2130c32304f2098213bc0b11309095e1b88307080508ce119824184361ac2119c09f0dd614340a88205046202d4057860702d60dfc02a80fb017e08cc0c086d5031227fc11581e30c3a1b9a119c6e30466090449281e30dcd08ce36e864b0bea24dc141857884630544104c37f129908160a882038172032a04fc01d04561b5410d801d0412080c118823304561cec1e1850d074a027c305860d0c1e17d433587f710320d344d7852509fe116425b843d04ae0e1c24d409f874a14341e180f907d608142fa866b1156264c1a4834d135e0a4418c80390bc6027c21e82fd09fe0b143f042058cba25720c8c21b0d99050e0ed87bc81f30ed41f7409f891e125435782b307d60e8c0a1401d813e0d1400e803d04360644286851901f2115422987b9040a1ada0c8c09f068a007410d88a90c3a19d433786710b6a21943fb881909fe00f422983e10d7e1b34362817304ee10dc0c886b687c3114c02a820502c21e340f1821701720de442189ff02f21efc19f80bf02ca099450b8aa4840b01540b984d307c2069204fc09f01f313fc325866b0869027e07c8313003a0f0c454866f0ce6176c461897b040a10ec2c2401d813e007407c8a34803b027c18983c30bda182c32584ff01f222a433786730bb6230c4bd820504ae16142e585c5003a0cc61cf83a10dd503e628685190e750076199833107d61084160801c819701541bc80fc813f136c0fa821b09ea02cc0ff8173013e1b1435989b90d99) (ReplayFast.packedGroup 6 0xd243e283610dcd019638f81f10f221c7c39b86e700061b243e388ff06261e7c032828c832f08e440d819708cd0d8634187c6865f0584170425f84be0cba1a4ca2b10b61b221a1ca430c9d03ee07d809701f90c8e28186ca86330c1c1c8424b849607da187c1e30b8d0bee0b9878685f30d941eb81e8828b0a942cc814485cf08ac29c42a1845626e213ac3070ab1097e21089cc829308ac296865d0cd216ec2d480250371004e1bf814904ea0bfc17382a08013004c004801104bd0b9e01183db0eed098e20d826285c307dc38142df913a064a164c477098909462a882d104a2150a0aec15d031e1b1c40b42a9941a2222147c1510aa2094a13ec1eb045622fa0cbc3db032d09461ed8688805f0a7c2bc829d011a00ba11ac1d305e2132a0e0c55f05c1039e11a86e901ce04362a9837c81cf08d437585130dc61ba407381c1021a1bb20e0c5130b22197433587f104a2089411586d303e20702128c96306c21b7a073c6e308e21b741cf8525149a1974331866710b617d42f8861113461ac407386ec848f101c13382e6846b1bac28988dd0dc50836115820c841f0efc4e7416d8a32088c0f7846e8233075c17d40c983ae231a048c16d0501021600b872080ff0634491406f86ca0f5c1d681e907e1003e00786fb00fe1c2202fc1eb045614641118763003d01461d28880801f003c10782050d6501261c68918801f017c028800f0e0a021402486ef0e121b4437885130052086c35987d30406085c38087bd08a6063202fc0850092017c377400f80921bbc0428247017208c402486ef001e1c2c1bc86f104561c2428680850da202e404f891b0dfa19741b7866b0dea1054048400f801e083c35982510405014627c82790191003e02486ef010a003c1f8823b00be021402486ef048e02e402884d680bf0de4123400f810a1c2408c8235001e1ae402f839500dd09e613c80bb067d01be378851302bd017e1b889b304c1003e1b8805f06420f4c1d7800f07fa2a8c0a5810880bf0dc434986db07620bfc130834305be01bc05d805e846b021438482350c3219343fb86d1123a1bc211ac08502321c24304870108ae11c411a41198e1212d4241841f04fa0464227427d810a11a422a8235810a13fc32687f70469098620783fd08060f6c18c4237863e0d7419e40c5877a0312068c40d05d1033e2d1827c819307cc535407f8da2032405586b30756033c04286f1110a278432e85f500fd033e06480a102e607fc25284f703ea1d0c2fd40c9810a012437780c9046e0e7c43785f70c9a13fc10d86b300fe05cc09580d10cc617c419c8265086613dc20b89bf0bf501fe19580850e02115c229870510aa01544ff84a9115a1ef40578aa901ea01dc05f80cf0616155c37e802b127201fa0cdc68903362aa211bc085046e1c1406480490dde1b441d583a30a5a193433184ff0c32086c2f884570d66255419c870100aa0dfc0c086fd04ca00fc14e84470d0908de11b870b00921bbc0f185550da20e8c378866f08fa122c18384de848f086c3594237846e1bf418980c90da2294437842378a9a0f5c02486ef010a078c239840f0436094c35983f106d20c340a142358fc61bc2068c6f1110a1b42064c0c908e21c040428469046a186436883a30c99032610786b308d21c14068846b0e0208d406481a1025617ea0f6c1ed14c90346382846910aa073c04280490dde08dc10786b30de619f404f86fd147a0034068890712160a3c154826504da108c18b85cd084a158414284ff0d4e05f45294237846e091c2f88663073a1bc2123c237073e02143858705041e1acc379867d001a0344483890b12aa0a3c154826504da109421183170dfa173427f8561050a192c3f8834900921bbc0bc817d00e61a6a11bc70508d221540e74235823212ba107c0490dde086c04240d1874e0e22024c049041e08dc37e8313046a03440f889950e16209c36840d1841e08dc37e8313010a034411a8261040202fc0f887030232114c384806309fe1c2c2bb864a846f0be4068c0d1064607da068c2390e161bc428c80850a460894130820f065607dc30e8705061604640b98247046e014c495840709fe00ac14d817901a108d61878249061e08e438586f10a32148c1848235081e08941648365010a07a4201838b03ee187420e8704864708e438586f10a32148c11280850c3a0f24382430f85920be64c088ad04c10b2600186b3041e1bf418986d10e1223fc3784261810a083c13082250472148c38586f10a32091412486d103e21c2444283ab145a1974335853309162a4425c870484c301240f88703041e1b4438486f10a260eac042815f0e0a078c130426b83e20804031826a84c31c24378820f0da207c447f8313034a1bf4029828c841f083c37d87090de2144c130864d0fee0b2417c88548593098432687f70df61c243788513041e0b2438282f98b221c0411680bb01662a62164c7090de2144c130864d0fee149c23486d1123a073a135c81b05c5098604286fb03e2083c38184ff0c32114c42a8701023208b41408445016617ea107c6fb0da208e4291870b0de2083c04284ff048f148c0fb85b908a60462107c2250a32192c3358535077614cc32687f700f21bcc33e824704921c244628529123a11641ca82c907fe187c186835d0e0a1bf443d83ca83ef063c1c041cf8aaa)) (q (ReplayFast.packedGroup 6 0xdfc13081b1076d03ce04586ed01b212d4079408b8dd60364045866f0fee1984368408b81b20dec3748063028a1b4c10d823308fa1ac436f848b01ce04ac1b487350116181a0a2c0d90dd6144c031815d01cd04a602a84e5064e1e7206cc0630dce078c06c86ed00e6153c4b884df02520c2c1f84133816a208a06cc0d90d620dec37481330da608cc36f80630dce078c260805513fe0c9c1b681710f39036609980d90da504ce373806306ad04a642e86b90a421a1a063c51b0cb1018e1bd86e90dd6031c031845502521b9c1ca839f0103155413a406386f61ba43758063010215c2063c37b0dd21ac406381f106f61ba404086eb00c614bc00788c50552198c37188190c3205cc37387fb03c6092c0c585b905c617540ee40818dd60dec374800f08ee11e437386e3010204cc0a286b104361b4c48a816f02ee181a0a2c4a50342181a099c0810dd6003c23c86e303ea1fd2040c6eb001e11e437184770dce1b5423480630a5e02840fe81e3127e10dc19482650aaa0e1c48340638dd61bb4040839f00c61ac4094c37b0dd21b54289815f145a1b9c22984ad0dc5018e1bd86e90dda0204375806301b30dec10d86e88103020406c86d301e707c40cb40d986f61ba412080810dce0cac36a80e702e627fc1bf868907b60962040c5510dd60dec37480f307e208e436a81530da6144c00781eb01020f5437180d909fd03ce375837b0dd204a407986d282530dec37481e3051e0902079c23903c609aa06cc64d0fee21943258453080e11e42138809065a14aa063c21b0da502b60bd857c814f0a9c177409b85be068a018c06d152a139c0188a4e812719dc001868080fb024c18e407b862e029c199406f81b22552025c26d048d00a605c8946803b1fdc432840708e2276c0f585130b0a14ac18889dc802b0054014801d0e6e1b9c1a487c50f8e003c48e86630c36012c36480b903fe05940b987b5126a20fc033c20300cb1ef4126807e80971cdc373802906921f143e3891d0cc6206410d871f09fe007400a83490f8a0cbc1168173050229fa00ac3490f8a07c438f877500ca026c536802906921f140f8871f09e6005434480d3025e04b43cf809f0f92093c2a14015834a019404d804b03e60052032c1f3003a09dc0fa801502e2012c07a8059849a0692014c0290e3e07c4014871f05c200a438f81970f9201641a487c5045a1f1c00782a90f690166014871f003a04a453f4029803a0d243e28065003a019c0ff8165094a1efc3e3800f005224d43da87370a260d243e281eb0dce1d54350837105d60cfc1ca83af0db614ac32e86690cc616ec33585950c3620fc39f87c9045601640128149023e06fc10d811300f60512033c3490f8a007425281f5002a1dd402580f280530d243e2801d00ce00a41ba877480cf00741a487c500cb02e43ba4059803a0d243e280a104361b2402a80f2805305cc4da401d86921f1403287750052007411880af016a29b42cb80148053007439b806503d60d243e287910dce00a43e487c70a262214331821b0d921e441a487c50dce0e8451685f100b2028400780670f6a1ffc037816504bd01be02a893b03fe16e44ff818d09e60fc403b824f049a150c09780f480cf1294095803f00dd0166373880710a61e7c13286a68053019439b87910dce00743aa86a1005224743e34029874207ac32e86670b7619ac08d861104fa06fc08f847d08b6126c17a863507e604fc153401d8e6e01940f583490f8a08043c886e700ce1f2428c822b00b20e8400e879f00fa1b243e3891b005228b432e816100aa0db42d785bb0cd605cc0d28223124e1274344824d01fe0eec09983e903f501f61a4821b0f890166128873700ca019c3e4822b0a3207ac1a487c50f221b9c3aa86a10f8e0eac442865d0cd219942d785bb0cd6165413e8223023e06fc23e85350436116c0818105079a180c30086050b12169c16182a5018e016450b817d0ac206bc056826908f6044c03e82ca84a31cdc03387c90a321e44189825106c21b9c1a487c502c205cc3e381ff07562392128c1f514da13dc18983490f8a1f2437387c706c20eac3158a1902c1019e032820106921f1403384f304e607d40f98a6d002a0acc12881db05a10ace1f8823b03262162139c06700ca1cdc3e3802986921f1427b86e70a2600a410d81610d9204ac0f9806f8e860052033c3490f8a01943c887370dce019c3e385130052247410d81610cc61b240b9812b0be2292c0ff80150142105c50c885280cf019410083490f8a019c0b0806f04361b240a88055076a0dfc07d825907b6038a12cc1510aa207a41f8828f07fa1f9c139406f8aa20f5c1b2806f09de1c4c21782ff05b20fe2033c7c70e6e144c2a8806503d60d243e2806704b2086c3648151051e1a2413983db0fce0aca168c28f0ee9096600785510f220fc4122825905f21e7a12cc6e707560c4c12c87b50ffe101c2cd425986921f140b9819d009e1dd2033c00f0f221b9c39b851300ca07ac1a487c50d4205e412c87b502e607fc05086e7075616e41f880670f3e0c4c4aa89010ae611a4218840509d9019e2a883d700ce15140e682d084b30eac20384790a56197433187f11012186c41f816702d20962032c3490f8a1b9c3c8871f00061b2403281f1065e02ac1b787c7023a065e2a8819686df1cdc3e4851906c3) (q (ReplayFast.packedGroup 6 0x1a64112823904761c6c03c81e703d6003c1108223009e06b40d3810502020354034847b0b5a06940ec816500b9001600281e3059900160a8824b047608f40f3830d1286050c1b4800500c20b7416d84dd04a20ffa0aac37b03c21eda018c03102aa15540d7871b06f61edc124823f02c207ea11fc03102aa09ac1bd87b70aaa003c49a857083ef010c07741e182c20ee20aac1af0e3600c40f0800f06f61edc12582390f6a07ec30c864d0fee053e50d8012823f08e40fd4031835e00c2028c07309be25c4186814080631c6c028803106f61edc0a7815503f605840f1811f0b8e0dc409680db052a0baa0aac37b0f6e011c0b081f6829f0dec3db8733001e13fc32687f70cc223143da8469061d014601887330a26003c1bd87b7047226ec0fd818b081e00b40e9868903c609cc3da893502c2053c13a40318e66144c00980e506f61edc1d2813d123a20a433383bb0c22086c028871b05e20784162823909e20794165897304ea07340f882150d2207ec20c81e304a6138409381dd02aa1f04018816b130200f20f0c37b0f6e004c399821b0e3607c4289813d074a20a41dd8a3f0f360a3403c81e1003604b43c689e90bfe0d7c53741af81ca0dec0d787b682d705c40b585fe845308fc109418f82a21554011414180e608ec0978140829b13dc3a1822881a71e8c0a8837f00aa0ed405f893705060a72015c01506d2054402a83b509ca034c0c78689140a061403b8309029a018401582db05320fea114c1f50dad05d6113822913ea05d20e2c2730d11064e02c8280828301cc1258276805b08e41358252800f001c016814101d5063e0018145096a08440b98181038a1a243de89ef03260bec2198431094a09942428013049e028415d83b7019a0dfc23283b4810f1ee40c781810d9a021c174418f8f7206240c7812b046618fa0c7c6cd031e0ba203fc07f0f7904b60b58a0a81bb0a540e7401189e209040f28011001201641a9835b06d209d4096823901b90ade05e8aab056d0a5617784d105b2117c16f819f039a0b4426684cf090e06940cf837b13fe0be420783b70716008c4f7829508650be61d783370cf6086c3c1423b847a08ec03b42ef860e155441e42ed8d9a0ba610d872285c30e5449842d185a2011c0f1855504a6052c3e042d185b20b4416fc173090d0b4616c82bb076e118423181f101b613ea165c24103ca1dfa162c23905010b0e3e587a114d214344d441af84361b12097c4ef04820794004828a811f01b43de8777035e023a031c063025e0cea0dfc22b0b7619ac0df827d03de11f40d6855f0c510a9e18f835d00b20d52097c12f054d0af6189803906950ace1398076855b077c26f42438a5e090a153c52f07c900ee297803a854b14bc258428f8a5e0f9a074c53f01d10a062a180e884ef150407442758a8a03a2139c3db01d109ae2a880e884d311240744261895603a211ec23d01d108ee11d80e8847f08fc074425f87ba03a211cc23901d1096625380e884ab127c074407380e603a2128c53d01d1092e2a780e8848f152c07442418a4203a20f2c51f01d10076228801c806307940184005800600120bbc3a102ed06a628d81a8808f08e412540198032011a11bc1e5045d08ce01f8742842305cc4ff41cf83c6073a100c37f058906f61bd847e82b306f40ac41fb83e21c0a0eec2ad0cb5038e07189b70e95072e1bd86a4836b0f4c07441b386f61d620d8c1110226016c2374027834a07fc01389a482ef02ac09e811281db1a240a38a7080b30f5c074403580aa0db40b88059026500ce02a81e313fe227402a836d02e217fc0578358803714341cf85290cce184432e866b0ed619a42ca85bb108e03b4055813d09d6044408981bf006a006c019411f83e21e3428684b50d321d3400780130e662214076865d0cd213ac18a83130b7619ac2d4811f037e1e6c146807900da0a4415385ab05de0764259805c8277000c38d41298aaa078c09486c5042e01540bb81cb013504a610d871a800307ac012813b000100be3d084e5051225a402a88410d4e28040178129101a279a0d7c02b053506a62368a1c83470c2c43b405d837206d402e8400834310cc0ff82650142241a0ccc3f905fe0af432841978e2a1c5c54b86b482fb0ebc430417b87a210420bbc3070332015426f8447034505be0d481ad05d103c609380f1046e038206ac2210446069c06a40d7863e0d7c25f40338066035a053c5130b7a198c11082230a56069c0828101014d0576050833112a905260d983c7069d039e02780fb06a102ee1b6812880271b4400986dd06f61ba436a86eb01761ac405c87bf01ce1b9c0f181490dc611e43f186630c36085c06589c50f7a27fc1328a8d0319052607386e703c6004c36e80bb0d6202e4252812b01d6181a073c0bb0d62004c36e86d501ce05160b9836a81770dec37486eb0daa1b4410d86d301761b9c33080e70cc6291404340bb86f61ba410d86d30dd61b5436880bb0dc603cc1ab40bb83c6004c36e822d016602ec1bb860681e711e4229821081b30de4489408b8852109c0b4816704a9018e18f883880271b5406c806300261b4c04380e68027004c375851301b2018c1bd86e904360bb435886e3007e060409581890e86181a009c0d900c60cac1bd86e901161bb407986d304361ac42a880e7007e05cc25185b90026) (ReplayFast.packedGroup 6 0x241c0bb8a93026e09b402b806b02de029c245845d044e0b1a035c1e3049608dc26f823b05e20fb413a405d83ba196c2458157014206a40d8404b80e201ac0b187fa805b001420380110006004c02e801508ea1144025802d069a059430c80790c9a1e5443289db01b100b62288475080e0e8430c886b00f2192c326865502ce05a4354875d0e4617d43f887eb05a618440bf807b04ce0aac2af85cb054604e401683c1050a0342025c00500ba005422884750022004c0518003080e1c843ac86a50f96286c32e86630fe2186c51b842702ca059c13280d90f26012c15885d280bb004402a800303c6092c04e89ff00ba026c44e814704b213644b882750e3a05c4157848707c6079404182b88147091c44b409d83c6092c02e8252813302fc0fb404f81420e84016842901320e6412d4019880e115c23a813d0c3221ac32586570c9a1954329816702d21fc42ba87eb10ca18442ce84270fb2032404e808b04de006405185c301de17042cf821b009d0276025874e813304d409f810f01ea06e40db80bf03760af203cc4790a21017645a809a809f056c0608284805b045c1e288c2804709ac16281c5005900760828004802309ac0088239011e0172008c005002204a4391801d001e0644094826b02a2094c0e981e30d120054139829708ae11d413a87a30916080c1bf82090f2a0ff401180a1072a0bc44aa886d098d007600881290e4609ac11d801d00b208040c8401d847604a411e872302a6086c08a86cc80230044047802d001e078c02780148023004400e801503c6014c171401d803a0014007804f02a2237428989c104361ada027c005003a115c008826b04a6074c344827304ea122c44982c880230074002826b047a08ec344815300f2003c23c8011002a013c18682e107fd0046009800f000a11e403c823b02a608f411c801d04d6115c04c801106ba21cc0054099800a054c04c810b071e0c241ff40118c3e0b3c011839505e214b4332859d0986122c00880e880f308ec11e8239003a00141358059036a0944009810b001e01e404cc09911ba086c4e0409988f202dc005809901c2027453385b88133054c04c40b788ae21ca04cc37501cd01e61778014803b09ac002801d06f601e413a80b7002603c43d0800f08f2174c2898a410f260dc40aa801502b2052c20782610132053c33d409984820ebc190817d013204241c9415984d609d42458253059e0ff401181d3072a0ebc178852b0cf619940a1859d08a2131a078c013016e039403c8005003a0dec00b826b050213cc278850b0482079433d800f08f203c43c983ab0a56198c1b282ff0c360d541a9815503a22764144801514ba07fa078c35d076203c20aac1e300d102de03c8005003a0dec042826b0d9605440078479052e1e8400985d3016e080c3c940b78a260c4c1d5852b0cba0ac420381430502090433d837f059d01e6002801d06f609ac112823b0ba6144c05b80790f42004c0078a410f260dc40f440cf8442088c0d381590202033a03cc0790ba60dec04286a50eb209ac009800f014e1e4c1ae81e8814f11e40f5851301560eac053852b0be219742dd8221035a298c06a40b7847600741bd826b04021b2a00ec2730d120074047802c803b055407282730d1206d402c800504d6038400e82530026103c1fa83f702c21e8400784790ba6042c28989a90f2602744ad819f030a177405b416184d61412029c25905dd00760aa80e504e601640708689036a00141358225047609442e98513001e05840868085018607ac009810b14821e4c04e895b06e208dc029816b002a067400e81790b62082a0b5c95b010a07ac352875900f205ac0bc8189041617742d987bf067a0e54053416b90b2098c1cd416186f61e820aac27302aa09ac11c808f04fd0556139826b02c209fc0a8815482c309cc02c823b02a604540aac10d0d95013e229804e829f0ec40cc414383ca09a413b40f180b20a9c07883fc8277079433d412986f61f2a08ac05506fe275c1da4069860e01a42e3410588ae0052071c18b0451037e125822f12e20502047c23904d6000c0a5840f031621d4109897303f20b1402c80de80d30a541fc405d84a6078c3448273050209d427981e503921c0a028c1e3009f09ac028403385120e0c145818d08be0a92018c23b050100163dc80050f6a00cc018864d0fee053c0074031809e1e341bd87b700621b1400287b50c32019a027c37b0f6e00c436280050f6a13fc30c8155009e00d601a80ba809f00143da803306f61edc1cf80310d8a004c00789eb0cce184415586630be219742fa85af0e66015438d832b0f36027c189815d0562101401c816b009e248c03f818d01ea2aa405f807701c624dc16582830606023a027c24d033500e60f5805513fe24ec344824d02f2045407a80bf126e082c11380388067003c00980310d8a00cc05c878d075602841bd87b7000a1ed44f586630be225543cd80b5015e17fc0b5802a806700c411886c4800b00c43628005009e0dec3db800302510016002837b0f6e00c436280030e36027c019879a809f00c4362813b00621b140f182cd000a0dec3db809f0f3600c401986c4800b078c02780310d8a00141258733002624743338611074a094c09a87bd04b219fc13a404f80621b1400287330026247433485a90cba16ec28984b50e9a)))) (q (q (ReplayFast.packedGroup 6 0x7c035802f0d95007e00686650b3a198c30d865d0cd61fc400d850d000a11d4248840708a228e42f4817f098a130c1078148803700540028027001a007c00d82a90051007e1bd801f00821e4a00fc01b060e155400f80e506f60034013850d000a11e400983ab058614ac1b281d10cba077c335808500d20bbc1dd848b05ce174a00fc01b003e1adc0028027001a010c079802880870dec365801f8036007a013c015004e1e54020c01b0aaa003418382ef039e0a541b882af08be095c1fc86db0296061c147402780360034013802983c61554183831905de073c1ab8253052a112c1ff81310485009e00d80270252001410d87230aaa078c00980ab039e011c23482e304a601d443a8871026a1f0405f804302ca03bc2c6883e804f006c366801f81ba020200dc015003e004c00d8041000a003448d86670c22009c51f821b055227941dd83d906ae0cec38b4027800a003448d86670c22198c30d865d0cd60e942868479009e009c26080290092027c1e18093043a070c07c876b052216da024c00d00961b041af806305120122027c1e3001a001435f805d13fe027c0b2883f00950106027801b0026007c10d8067043604f43ca872301b627a40f8800d000a114c27f86550c22193443281e3025a18fc059804703fe26040b287a308560d04409402d83d608ac13e804108f9006e009800d003e00141d0802d027a02ac037806508f2143448d8ab10be620a4431821b0cd2099c1e3859502ee044402b801b05fa164c083406786ae1c8a032c01f00260034016813d074202ac03787a304361c8c0f8828d008e16e44c08752805b004c1d0801f001a001402784790a1a246c09082a90cba198c333866b0be218443b5807b133e00b433b86c1050e1ad435b866b0b760e840068005023608ac13e847d03d600940d3845b037e0bd42eb826d0b0100b6027800d000a007c154812100061304033802d00ca1c5a016c013003e0034002812105521304033891b0cba16bc0f1821700aa01fc016817901ea0db405f8a170e5d019e05a80af01761852027c6cd003e000c0f1800d0e46027c3d1805513fe0db40fe8a60804f0014154800c803f001400681290026222433485950cba19ac2dd801f14d228fc1d2813d06f6072c0d98085009e174c11583730a2e00940f781130152009c2b2840700fa0ac2027c00d000a04a400988890cce184433185f10cd2165432e866b0cca0e9400f8a69027a143423c81cb036602ac2f9817706ce0e5c052876b08722a4c274805b00ae0bf418d85e50bc615841488167035602b2013c1cb0366174c0f581be803f00541bd8085001a04a400983a50a1a14a432e866b03c60034002837b009e1e4c05c87bf0ba60a8400f87a107760d8c2c5833f12b6009a027c00d06f604843d0884100aa27fc44e895b12d20d62020c45b02d900e6120813a802f090412f8280801b0034007401184721a42006c005002e010400e8013001a004401c8079023e0bb201cc013001a00140208011002e005400e8039038e286a025c04f00961e24032c36d005b015401680fc809f02e405a80bb0f1100e601c80670f29012e03280ca8073047c3918475074213fc32586570c9a19542d785f50b521fac43282d30c2201ec132826d04ce0aac35387a302ba255402a86a90e76013c0b280388083003400880050082005423a8013009601c412387590d4a02143e586cb074a286c09e865d0cd2198c33385af0b7615d42ca85f10c361844035879305560fcc3ec89e50776174c19d851306e61e840618399078a01b411386af081206a425d808a80e311d428187590d4a02143e586cb074a286c09e865d0cd2198c33385af0b7615d42f8861100d61e4c15583f313ca0eec2e9833b0a261e840618399078a01b4112822704ea1abc2458409035101b60f580cf041501ae09e83a5015617cc41a8a9713ee0ce418882f10f420eec13282890d3e026414d404b801a010400a801300d6091c025406b801a010400a80130a06012e04287cb00d61e4c05c804a80d7174c0088a1b0cce184433185f10cba17d42dd81eb0a260e9400286a50eb20034195802f06260aac1d480c7018a089c06a4041801a00441bd824b00e6078c26c897109be0abc097848702820224074804100da06941f1808312b5017600187148097015442780cb005b2804344807e802f003403981e301bd0036006800508a600b40088017002a004c03c80198d521b343ae8018802f114c00980790096005c391404b83c6092c11c81f1137608540718253024e01dc04681a308d2114c3e082ad02ca122c41f87f30329005e10d801308a601e4366400d805a0044002800d002a004c02582470d96005c2e9404b8ba6004c1918503002f04f42288475080e1d6435287cb010a286c1d2851303d61974334866510221fc42ca859d02ce05a40bf8373019205d42af82d702020a8a006c5d306f61f2c008824b03c6004c1d2802d14d204f4042800508f2072c0d984070a2614ac32e866905621654188800d0f26005c12081e50cf60afc180897100ba138200bc37b000a0044203802d14d21f2c0428013074a11e4289852b0cba0ac418886670c2200440f18013027a0dec00b806b04b2095404d804b009a269427d400d874a04f423c85130a5619a42ca83730cce184433185f10cba072c0d980ab001a) (ReplayFast.packedGroup 6 0x9400b4009800e0014135800b001202c400983ab0fee27ac0074009800e00540048017807a00140e78295002d007e00f8027001e001c042820d0ba5009e002801900290096183836503a2077c270829502f601d200fc01f002a001c018800e803f001400cc00700d6013417781cd0075005e002830704d6014c0e78045081e009403083ff043e0aca004c00504d60d9402c81e90476005c0c984f103ca0d4c0048019002900161bd8007003e001400d87950f96004c00e80690116021c4df8089002a01e401780a104ca033200fc0050006007c0028013004e1e8400d879306260e942e9851300361e4c00e8069006a01b402781db08d20234049882e803f004c1d280050116007c0074027800a0db402a80ed00d9007e0138014800b001c00980330d9a04f400287a30f9600f400e80870b7207fc01680a10f2a0e141d089550be2183c10d87231026038c2ad851d0c7e00ac00f4033800a004c00e802d00661b2c3c987a1010a174c54b831303d6144c2f68809135210142348020806700b400e8013074a00cc35f86c10d6e144c44289030cc602842f881ff11e213dc0494033802600b400e85b9074a00fc02e800f004e005402681e30316010c2ad80bc805b0074037803309de13dc1a340278246001a002c0270f961b3400282e8804f009c002c1f1003a0012013c037068a004c02086a50eb21b2c39087930ba6144c055813d074a2214423882909420e8c32e86690c1a19bc2dd8595001e0d9c0bb81370582016c01683cf004d0106003801d00260ecc1d2803f0d6a1afc35b88850a261974331815f0b7619ac2f8801500d6078c03e805700861e0c192807f03ea07fc03d809709de0a4c02f825e807f001c00e83b3074a04f4209821b01561c344e08885108e23fc334811d1052099418885950fae0eec017811100d601f427780ff072618ba01bc35f063e09e403b80b3011200ce00e80468063115415a402980ce18fa00cc4ef006d001e1bd83b9000d00361358241036a08040184007800e018c00680410d95003600385d3007e0074017801300321e4c27187ca800f018c0038033007e007401782d500a209ac2dc80910909001e0068033003a00fc01782d508d2018c00c850d0026019438a83ab0052149424286630be2001c03880e5032d019601980650756086c00e803f005e0b54014848500e3007401f802f04ca00cc0388007013200d403481890571026636083130c55019600c800b0826093c01a806900ca03da048c23b0285018e00c80910f261f2c1cf803f003a00cc009802f0ba6018c23482650a261b2c29580ab0cc617c4483409384ca00ba048c019007e00740198063005e11a4132801301221c5439189c115621ad2048c03f003a00bc0098033003211a40c883a50a5a02442094063807e00d4034801d0312018c01740918cc617c403d81f303ea018e038825c806700740314007807e00ca000c007000102364f78000811712b4000408990d20002043c14d00010036006808681072364000407f856e000203eca85000101ee0d0800080f31fd4000407781ae000203ac1bd000101ce17d800080e308cc000406f81220002036c211000101ae17b800080d304ac00040678e860002032c0eb000100fe01f800080c712bc000405d845a000202bc9650001013e52d8000809b24fc000404b89120002024c7f90001011e43e8000808b173c0004043888a000201bc6f9000100d60c08000805f10cc000402b84f60002013c00d04e100962408000804310c4000401d82e6000200dc145000100663218000801b107c00040058b720a32000c00f00320004002801b0ef6003200cc02100321c8c1dc8025000a101c006801b0922000425a801d08ea2494325864d0ca621ac3f888650b3a059c3278427098a130c524803704ce075c2d24021803200040108795040a0642010c0190036000425a801d000a06441958475096a05441bf80550266082407d80a114ee1d4c01584ff0c9619342fa87eb10ca0cd413280d2803f013414e40198002006c002801f0e460ee400180190025007e0008191001a000404f87a30eba1aa401a801f0e7605940104025801a0004002801b096a007427f86530b3a193443284750922101c43584c5004e130a010c00d0036124400084b5003a001423a851904560d0c3af817914bd007e00d800d000212d400e800508ea102c51b81d503ae185c30d87f10cd618ec32788b1040e0bcc172400186f6000419587cb001a143400d80050026164433485a90cba19ac2dd85af0d4a1d6423a8085003e0dc401780410d96174c11581eb044621ec01281ef0042040c3d080c300da285c0eb8183037216840b4855e805f0034286801b000a1644331861b08ea1244203845110221d144d58027884e05a408c401f810a00043e5800d0a1a006c00285910d4a1d6423a801f0ba6228c15083bb06761e82000c0130f961e4c3528759010a009c01780410d9600042e940218a1a249c29983bb09161a3a000c0ab07560034286801b000a164433485950cba16ec331822b0002029c012816904da0114010404182a20dfc02a813301f618c44ad8304805f0034286801b000a164432e866b080e20443a286f503da059c0b481d70381009e04287930f960034286801b000a004c2c886670c22198c2f886690aea1a943ac84750242)) (q (ReplayFast.packedGroup 3 0x124422a851909fe1874325864d044a08ac3f887eb0e46012422081790432020c04b80bc8013001c00280130012054400d801f001e09ac006800b007a0eac00b801508ee00942e987a10a260c4c29586630be20dfc1048957121900960038005001e006c006803d002e005423b801304d6002c1d5837f000e115402a806d046a0a7a006c00504d605441bf805907fa0b3c00683b6802f00141bf8081060e253c309818e80130014009802d003e09ac00580090d9602ac00b80250f420c4c1d5800f0ba611dc2fc4025805a007c004800504d60d9402c81e90476064c27780730071005e003802d000a007c1358009002a) (q (ReplayFast.packedGroup 2 0x1c004800b0e76146400d800f002a1f2c00181250e45003e003800b0012001400b800f0079002e00580090d9a1f2c002801d010e16e410d8723011e004407180230ab613bc014400f8aaa0c1c1b281d103be138414a817b0095002e00380090f961b340168795002602ac002801d00320054043873b03fe) (ReplayFast.packedGroup 1 0x1408680070016002400d800d007a0014135815106fe000c00e806900aa01b41048001022a022404a824504e600844a982748013))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2395781 : (runProg 6 (evenMask 217) (s2395781,get4 s2395781 0) p2395781).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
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
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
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
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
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
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  intro h28 h30 h44 h58 h59 h64 h84 h90 h92 h94 h96 h100 h116 h122 h123
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u26 := (R u90 Z1288 90)
  have u93 := (R u96 (R u94 (R u90 Z1527 90) 94) 96)
  have u86 := (R u96 (R u94 (R u90 Z1537 90) 94) 96)
  have u78 := (R u96 (R u94 (R u90 Z1538 90) 94) 96)
  have u126 := (R u96 (R u94 (R u90 Z1539 90) 94) 96)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2395781 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1341,Z2486,Z3752⟩,⟨(R u71 Z363 71),Z1763,Z2791,Z3905⟩,⟨Z602,(R u100 Z2049 100),(R (R (R Z3099 u116 116) u122 122) u123 123),(R Z4011 u86 86)⟩,⟨(R Z938 u20 20),Z2268,Z3385,(R Z4128 u126 126)⟩⟩,⟨⟨Z61,(R Z1469 u30 30),Z2544,Z3786⟩,⟨Z440,(R (R u100 Z1870 100) u116 116),Z2836,Z3931⟩,⟨(R u7 Z722 7),(R u121 Z2096 121),(R u121 Z3143 121),Z4047⟩,⟨(R (R (R u84 Z1020 84) u92 92) u116 116),Z2342,Z3500,Z4144⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1598,(R Z2616 u59 59),Z3833⟩,⟨Z497,(R u37 Z1906 37),Z2875,Z3952⟩,⟨Z776,(R Z2168 u122 122),(R Z3259 u123 123),Z4084⟩,⟨(R u7 Z1148 7),Z2386,Z3620,(R Z4160 u126 126)⟩⟩,⟨⟨(R (R (R Z298 u69 69) u78 78) u86 86),(R u101 (R u65 Z1703 65) 101),(R u101 Z2732 101),Z3875⟩,⟨Z544,(R u37 (R u7 Z1962 7) 37),(R Z2911 u116 116),(R Z3973 u78 78)⟩,⟨(R u65 Z847 65),Z2252,Z3321,Z4101⟩,⟨(R u96 (R u84 Z1225 84) 96),Z2427,Z3677,(R u96 (R u84 Z1225 84) 96)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u28 Z1347 28),(R u57 Z2493 57),Z3757⟩,⟨(R u71 Z367 71),(R u100 Z1799 100),(R (R Z2805 u86 86) u126 126),Z3919⟩,⟨(R (R (R Z646 u69 69) u78 78) u93 93),(R u100 Z2055 100),(R (R (R Z3104 u92 92) u116 116) u122 122),(R (R Z4015 u86 86) u126 126)⟩,⟨(R u84 Z947 84),Z2299,Z3425,Z4132⟩⟩,⟨⟨(R u65 Z66 65),Z1565,(R Z2563 u58 58),Z3816⟩,⟨Z451,(R u37 (R Z1888 u5 5) 37),Z2843,(R Z3935 u126 126)⟩,⟨(R u71 Z739 71),(R u121 Z2109 121),(R (R (R Z3181 u30 30) u58 58) u64 64),(R Z4054 u93 93)⟩,⟨Z1028,Z2347,Z3534,Z4148⟩⟩,⟨⟨(R u84 Z179 84),(R u96 (R u94 Z1636 94) 96),(R (R Z2641 u116 116) u123 123),Z3854⟩,⟨Z519,(R u37 Z1913 37),(R Z2883 u64 64),Z3956⟩,⟨Z791,(R (R Z2193 u44 44) u59 59),Z3296,Z4089⟩,⟨(R u71 Z1165 71),Z2394,Z3642,Z4164⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1730,Z2753,Z3879⟩,⟨(R u28 Z549 28),(R u101 (R u71 Z1988 71) 101),(R u57 Z2926 57),(R Z3977 u78 78)⟩,⟨Z883,Z2256,Z3327,Z4116⟩,⟨Z1235,Z2435,Z3694,Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1388 u92 92),Z2511,Z3762⟩,⟨Z387,(R u100 Z1849 100),Z2811,Z3923⟩,⟨(R Z675 u30 30),Z2064,(R u57 Z3111 57),Z4039⟩,⟨Z958,(R u101 Z2313 101),Z3439,Z4136⟩⟩,⟨⟨(R u65 Z71 65),Z1571,(R (R Z2589 u116 116) u122 122),Z3823⟩,⟨Z470,(R u101 Z1892 101),Z2856,(R Z3939 u78 78)⟩,⟨(R u71 Z751 71),(R (R Z2138 u44 44) u58 58),(R (R Z3232 u59 59) u64 64),(R Z4058 u93 93)⟩,⟨(R (R (R Z1074 u69 69) u86 86) u93 93),Z2366,Z3574,Z4152⟩⟩,⟨⟨(R u100 Z185 100),(R u96 (R u94 Z1648 94) 96),Z2648,Z3861⟩,⟨Z525,(R u101 Z1934 101),Z2889,(R (R Z3961 u78 78) u86 86)⟩,⟨(R u96 Z803 96),Z2214,(R u96 Z3300 96),Z4093⟩,⟨Z1177,Z2409,Z3649,Z1177⟩⟩,⟨⟨(R u71 Z327 71),(R Z1735 u36 36),Z2764,Z3883⟩,⟨Z573,Z2011,(R u121 Z2940 121),(R (R Z4001 u86 86) u93 93)⟩,⟨(R u90 (R u84 Z904 84) 90),(R u100 Z2260 100),Z3333,Z4120⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R Z2460 u44 44) u64 64),Z3710,(R u121 (R u90 Z1265 90) 121)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z1392 u92 92) u123 123),(R u121 Z2525 121),Z3776⟩,⟨(R u65 Z418 65),(R u100 Z1866 100),Z2824,Z3927⟩,⟨(R u7 Z713 7),(R u57 Z2076 57),(R u57 Z3118 57),Z4043⟩,⟨(R u84 Z1002 84),Z2333,Z3472,Z4140⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u96 Z1586 96),Z2594,Z3827⟩,⟨(R u90 Z482 90),(R u101 Z1899 101),Z2862,Z3947⟩,⟨Z762,(R (R Z2143 u44 44) u58 58),(R Z3237 u59 59),(R Z4062 u93 93)⟩,⟨(R Z1102 u30 30),(R (R Z2381 u78 78) u126 126),Z3585,(R Z4156 u126 126)⟩⟩,⟨⟨Z262,(R u37 (R u1 Z1677 1) 37),(R u37 Z2703 37),Z3866⟩,⟨Z535,(R u101 Z1939 101),(R Z2907 u116 116),(R Z3969 u78 78)⟩,⟨(R u1 Z823 1),(R Z2221 u123 123),(R Z3311 u126 126),Z4097⟩,⟨(R (R Z1207 u20 20) u32 32),Z2415,Z3665,(R (R Z1207 u20 20) u32 32)⟩⟩,⟨⟨Z334,(R u100 Z1753 100),Z2771,Z3896⟩,⟨(R Z596 u92 92),Z2031,(R u121 Z2944 121),(R Z4007 u86 86)⟩,⟨Z917,(R u100 Z2264 100),Z3351,Z4124⟩,⟨(R u121 Z1277 121),Z2482,Z3719,(R u121 Z1277 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u28 Z1342 28),Z2487,Z3753⟩,⟨(R u71 Z364 71),Z1765,(R (R Z2801 u86 86) u126 126),Z3906⟩,⟨Z605,(R u100 Z2050 100),(R (R (R (R Z3100 u92 92) u116 116) u122 122) u123 123),(R Z4012 u86 86)⟩,⟨(R Z940 u20 20),(R u100 Z2269 100),Z3386,(R Z4129 u126 126)⟩⟩,⟨⟨(R u65 Z63 65),(R Z1470 u30 30),Z2547,Z3787⟩,⟨Z441,(R u37 Z1873 37),Z2837,Z3932⟩,⟨(R u7 Z723 7),(R u121 Z2100 121),(R (R Z3155 u93 93) u126 126),(R Z4048 u126 126)⟩,⟨(R (R (R u84 Z1021 84) u92 92) u116 116),Z2344,Z3501,(R Z4145 u126 126)⟩⟩,⟨⟨Z141,(R Z1605 u93 93),(R Z2618 u59 59),Z3835⟩,⟨Z503,(R u37 Z1907 37),(R Z2880 u64 64),Z3953⟩,⟨(R Z779 u32 32),(R Z2169 u122 122),(R Z3260 u123 123),Z4086⟩,⟨(R u7 Z1149 7),Z2388,Z3632,Z4161⟩⟩,⟨⟨(R u7 Z306 7),(R u101 (R u65 Z1704 65) 101),(R u101 Z2734 101),Z3876⟩,⟨Z545,(R u37 (R u7 Z1971 7) 37),(R u57 Z2923 57),(R Z3974 u78 78)⟩,⟨(R u65 Z853 65),Z2253,Z3322,Z4102⟩,⟨(R u96 (R u84 Z1226 84) 96),Z2430,Z3689,(R u96 (R u84 Z1226 84) 96)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z1367 u59 59),(R u57 Z2497 57),Z3758⟩,⟨(R u71 Z368 71),Z1817,Z2806,Z3920⟩,⟨(R (R (R Z649 u69 69) u78 78) u93 93),(R u100 Z2056 100),Z3105,(R Z4016 u86 86)⟩,⟨(R u84 Z948 84),(R u101 Z2304 101),Z3427,Z4133⟩⟩,⟨⟨(R u65 Z68 65),Z1566,(R Z2565 u58 58),Z3820⟩,⟨Z453,(R u101 Z1889 101),Z2847,(R Z3936 u126 126)⟩,⟨(R u71 Z740 71),Z2117,(R (R Z3183 u30 30) u58 58),(R Z4055 u93 93)⟩,⟨Z1030,Z2348,Z3545,Z4149⟩⟩,⟨⟨(R u84 Z181 84),(R u96 Z1642 96),(R (R Z2642 u116 116) u123 123),Z3858⟩,⟨Z520,Z1931,(R Z2885 u64 64),Z3957⟩,⟨(R u96 Z794 96),(R (R Z2194 u44 44) u59 59),(R u96 Z3297 96),Z4090⟩,⟨(R u71 Z1172 71),Z2401,Z3644,(R Z4165 u126 126)⟩⟩,⟨⟨(R u71 Z319 71),Z1731,Z2758,Z3880⟩,⟨(R u28 Z552 28),(R u101 (R u71 Z1997 71) 101),(R u57 Z2928 57),(R (R Z3978 u78 78) u126 126)⟩,⟨(R u90 (R u84 Z892 84) 90),(R u100 Z2257 100),Z3328,Z4117⟩,⟨(R u57 Z1248 57),(R (R Z2456 u44 44) u64 64),Z3703,(R u57 Z1248 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z1389 u92 92) u123 123),(R u121 Z2516 121),Z3763⟩,⟨(R u1 Z396 1),(R u100 Z1853 100),Z2813,Z3924⟩,⟨(R Z678 u30 30),(R u57 Z2067 57),(R u57 Z3112 57),Z4040⟩,⟨Z969,Z2325,Z3446,Z4137⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1572,(R (R Z2591 u116 116) u122 122),Z3824⟩,⟨(R u90 Z476 90),(R u101 Z1895 101),Z2858,(R Z3941 u86 86)⟩,⟨Z754,(R (R Z2140 u44 44) u58 58),(R (R Z3233 u59 59) u64 64),(R Z4059 u93 93)⟩,⟨Z1077,(R (R Z2378 u78 78) u126 126),Z3575,Z4153⟩⟩,⟨⟨(R u100 (R u84 Z186 84) 100),(R u96 (R Z1657 u92 92) 96),Z2649,Z3862⟩,⟨Z526,(R u101 Z1936 101),Z2895,(R Z3963 u78 78)⟩,⟨(R u96 Z804 96),(R Z2217 u123 123),(R u96 Z3308 96),Z4094⟩,⟨Z1182,Z2411,Z3651,Z1182⟩⟩,⟨⟨(R u71 Z328 71),(R u100 Z1749 100),Z2765,Z3885⟩,⟨Z577,Z2025,(R u121 Z2941 121),(R Z4003 u86 86)⟩,⟨(R u90 (R u84 Z905 84) 90),Z2261,Z3337,Z4121⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R Z2461 u44 44) u64 64),Z3713,(R u121 (R u90 Z1270 90) 121)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u28 Z1404 28),(R u121 Z2529 121),Z3778⟩,⟨(R u65 Z427 65),(R (R u100 Z1867 100) u116 116),Z2829,Z3928⟩,⟨(R u7 Z714 7),(R u57 Z2080 57),(R u57 Z3123 57),Z4044⟩,⟨(R u84 Z1008 84),Z2335,Z3477,Z4141⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u96 Z1588 96),Z2597,Z3828⟩,⟨(R u90 Z486 90),(R u101 Z1901 101),Z2865,Z3949⟩,⟨Z769,(R Z2164 u122 122),Z3245,(R (R Z4063 u93 93) u126 126)⟩,⟨(R u7 Z1132 7),Z2382,Z3589,Z4157⟩⟩,⟨⟨Z264,(R u37 (R u1 Z1678 1) 37),(R u37 Z2716 37),Z3868⟩,⟨Z538,(R u101 Z1940 101),(R Z2908 u116 116),(R Z3970 u78 78)⟩,⟨Z833,(R Z2222 u123 123),Z3317,Z4098⟩,⟨(R u96 (R u84 Z1213 84) 96),Z2418,Z3668,(R u96 (R u84 Z1213 84) 96)⟩⟩,⟨⟨(R u7 Z342 7),(R u100 Z1754 100),Z2773,(R Z3898 u78 78)⟩,⟨(R Z597 u92 92),(R Z2033 u36 36),(R (R (R u121 Z2945 121) u122 122) u123 123),(R Z4008 u86 86)⟩,⟨Z928,Z2265,Z3352,Z4125⟩,⟨(R u94 (R u90 Z1320 90) 94),Z2483,Z3722,(R u94 (R u90 Z1320 90) 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u28 Z1344 28),Z2488,Z3754⟩,⟨(R u71 Z365 71),(R Z1787 u36 36),(R (R Z2803 u86 86) u126 126),(R Z3908 u93 93)⟩,⟨Z609,Z2051,(R (R (R Z3101 u92 92) u122 122) u123 123),(R Z4013 u86 86)⟩,⟨(R u84 Z944 84),Z2272,Z3388,Z4130⟩⟩,⟨⟨(R u65 Z64 65),Z1553,Z2553,Z3791⟩,⟨Z444,(R u37 Z1879 37),Z2839,Z3933⟩,⟨(R u71 Z733 71),(R u121 Z2102 121),(R (R Z3179 u58 58) u64 64),Z4049⟩,⟨(R (R (R u84 Z1022 84) u92 92) u116 116),Z2345,Z3505,Z4146⟩⟩,⟨⟨Z152,(R u96 (R u94 Z1634 94) 96),(R Z2620 u59 59),Z3837⟩,⟨Z512,(R u37 Z1908 37),(R Z2881 u64 64),Z3954⟩,⟨(R Z783 u32 32),Z2170,(R Z3262 u123 123),Z4087⟩,⟨(R u71 Z1161 71),Z2389,Z3633,Z4162⟩⟩,⟨⟨(R u7 Z315 7),Z1712,(R u101 Z2736 101),Z3877⟩,⟨Z546,(R u37 (R u7 Z1973 7) 37),(R u57 Z2924 57),(R Z3975 u78 78)⟩,⟨Z864,(R u100 Z2254 100),Z3323,Z4114⟩,⟨(R u84 Z1227 84),Z2432,Z3691,(R u84 Z1227 84)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1381,(R u57 Z2499 57),Z3759⟩,⟨(R u71 Z369 71),(R u100 Z1845 100),Z2807,Z3921⟩,⟨Z654,Z2057,(R u57 Z3106 57),(R Z4034 u93 93)⟩,⟨(R u84 Z950 84),(R u101 Z2307 101),Z3436,Z4134⟩⟩,⟨⟨(R u65 Z69 65),Z1568,(R Z2566 u58 58),Z3821⟩,⟨Z458,(R u101 Z1890 101),Z2850,Z3937⟩,⟨(R u71 Z748 71),Z2122,(R (R (R Z3184 u30 30) u58 58) u64 64),(R Z4056 u93 93)⟩,⟨Z1032,Z2349,Z3550,Z4150⟩⟩,⟨⟨(R u100 (R u84 Z183 84) 100),(R u96 (R u94 Z1646 94) 96),(R (R Z2644 u116 116) u123 123),Z3859⟩,⟨Z522,(R u101 Z1932 101),Z2887,(R Z3958 u126 126)⟩,⟨(R u96 Z801 96),(R (R Z2195 u44 44) u59 59),Z3298,Z4091⟩,⟨(R u71 Z1174 71),Z2404,Z3645,Z4166⟩⟩,⟨⟨(R u71 Z320 71),Z1732,Z2760,Z3881⟩,⟨(R u28 Z558 28),(R u101 (R u71 Z1999 71) 101),(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z3979 u78 78)⟩,⟨(R u84 Z894 84),(R u100 Z2258 100),Z3331,Z4118⟩,⟨(R u57 Z1251 57),(R Z2457 u44 44),Z3707,(R u57 Z1251 57)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z1390 u92 92) u123 123),(R u121 Z2519 121),Z3773⟩,⟨(R u1 Z398 1),(R u100 Z1859 100),Z2815,Z3925⟩,⟨Z705,(R u57 Z2070 57),(R u57 Z3116 57),Z4041⟩,⟨(R u84 Z997 84),Z2329,Z3458,(R Z4138 u126 126)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u96 Z1584 96),(R Z2592 u122 122),Z3825⟩,⟨(R u90 Z480 90),(R u101 Z1896 101),Z2859,Z3943⟩,⟨Z758,(R (R Z2141 u44 44) u58 58),(R (R Z3234 u59 59) u64 64),(R Z4060 u93 93)⟩,⟨(R Z1098 u30 30),(R (R Z2379 u78 78) u126 126),Z3579,Z4154⟩⟩,⟨⟨(R u100 (R u84 Z187 84) 100),(R u37 (R u1 Z1666 1) 37),Z2652,Z3863⟩,⟨Z529,(R u101 Z1937 101),Z2900,(R (R Z3964 u78 78) u93 93)⟩,⟨(R Z806 u78 78),(R Z2219 u123 123),(R u96 Z3309 96),Z4095⟩,⟨Z1186,Z2412,Z3661,Z1186⟩⟩,⟨⟨(R u71 Z330 71),(R u100 Z1750 100),Z2766,Z3886⟩,⟨(R Z593 u92 92),Z2026,(R u121 Z2942 121),(R Z4004 u86 86)⟩,⟨(R u84 Z906 84),Z2262,Z3339,Z4122⟩,⟨(R u121 (R u90 Z1271 90) 121),Z2465,Z3716,(R u121 (R u90 Z1271 90) 121)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R u28 (R (R Z1415 u20 20) u26 26) 28) u32 32),Z2537,Z3780⟩,⟨(R u65 Z428 65),(R (R u100 Z1868 100) u116 116),Z2833,Z3929⟩,⟨(R u7 Z716 7),Z2086,(R u57 Z3124 57),Z4045⟩,⟨(R (R u84 Z1017 84) u92 92),Z2340,Z3483,Z4142⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u96 Z1589 96),Z2600,Z3829⟩,⟨(R Z488 u78 78),(R u101 (R Z1904 u69 69) 101),Z2866,Z3950⟩,⟨Z771,(R Z2166 u122 122),Z3257,(R Z4064 u93 93)⟩,⟨(R u7 Z1141 7),Z2383,Z3593,Z4158⟩⟩,⟨⟨Z267,(R u101 (R u65 Z1692 65) 101),Z2722,Z3873⟩,⟨Z540,(R u101 Z1941 101),Z2909,(R Z3971 u78 78)⟩,⟨(R u65 Z840 65),Z2250,Z3318,(R Z4099 u126 126)⟩,⟨(R u84 Z1215 84),Z2420,Z3670,(R u84 Z1215 84)⟩⟩,⟨⟨(R u7 Z343 7),Z1755,Z2776,(R Z3901 u86 86)⟩,⟨(R Z598 u92 92),(R Z2034 u36 36),Z3052,(R Z4009 u86 86)⟩,⟨Z932,(R u100 Z2266 100),Z3382,Z4126⟩,⟨(R u94 (R u90 Z1331 90) 94),Z2484,Z3733,(R u94 (R u90 Z1331 90) 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u28 Z1346 28),(R u57 Z2490 57),Z3756⟩,⟨(R u71 Z366 71),(R Z1788 u36 36),(R (R Z2804 u86 86) u126 126),Z3914⟩,⟨(R Z625 u5 5),(R u100 Z2054 100),(R (R (R (R Z3102 u92 92) u116 116) u122 122) u123 123),(R Z4014 u86 86)⟩,⟨(R u84 Z945 84),(R u37 Z2294 37),Z3390,Z4131⟩⟩,⟨⟨(R u65 Z65 65),Z1564,(R Z2562 u58 58),Z3801⟩,⟨Z447,(R u37 Z1880 37),Z2841,Z3934⟩,⟨(R u71 Z736 71),(R u121 Z2106 121),(R (R (R Z3180 u30 30) u58 58) u64 64),(R Z4052 u93 93)⟩,⟨Z1025,Z2346,Z3519,Z4147⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),(R u96 (R u94 Z1635 94) 96),Z2639,Z3840⟩,⟨Z515,(R u37 Z1911 37),Z2882,Z3955⟩,⟨(R u96 Z790 96),(R (R Z2191 u44 44) u59 59),(R Z3263 u123 123),Z4088⟩,⟨(R u71 Z1163 71),Z2392,Z3635,(R Z4163 u126 126)⟩⟩,⟨⟨(R u7 Z316 7),Z1729,(R u101 Z2740 101),Z3878⟩,⟨Z547,(R u37 (R u7 Z1974 7) 37),(R u57 Z2925 57),(R Z3976 u78 78)⟩,⟨Z871,Z2255,Z3325,Z4115⟩,⟨(R u96 Z1228 96),Z2434,Z3692,(R u96 Z1228 96)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1384,(R u57 Z2503 57),Z3760⟩,⟨Z386,(R u100 Z1848 100),Z2808,Z3922⟩,⟨Z663,Z2061,(R u57 Z3110 57),Z4037⟩,⟨(R u84 Z952 84),(R u101 Z2311 101),Z3437,Z4135⟩⟩,⟨⟨(R u65 Z70 65),Z1569,(R (R Z2588 u116 116) u122 122),Z3822⟩,⟨(R u90 Z469 90),(R u101 Z1891 101),Z2855,Z3938⟩,⟨(R u71 Z749 71),Z2126,Z3211,(R Z4057 u93 93)⟩,⟨(R Z1046 u5 5),Z2356,Z3572,(R Z4151 u126 126)⟩⟩,⟨⟨(R u84 Z184 84),(R u96 (R u94 Z1647 94) 96),(R (R Z2645 u116 116) u123 123),Z3860⟩,⟨Z523,(R u101 Z1933 101),Z2888,Z3959⟩,⟨Z802,Z2203,(R u96 Z3299 96),Z4092⟩,⟨(R u71 Z1175 71),Z2408,Z3647,(R Z4167 u126 126)⟩⟩,⟨⟨(R u71 Z321 71),(R Z1734 u36 36),Z2762,Z3882⟩,⟨(R Z568 u44 44),(R u101 (R u71 Z2000 71) 101),(R u121 Z2939 121),(R Z4000 u86 86)⟩,⟨(R u90 Z899 90),Z2259,Z3332,Z4119⟩,⟨(R u57 Z1253 57),(R (R Z2458 u44 44) u64 64),Z3708,(R u57 Z1253 57)⟩⟩⟩,⟨⟨⟨Z35,(R (R Z1391 u92 92) u123 123),(R u121 Z2523 121),Z3775⟩,⟨(R u65 Z415 65),(R (R u100 Z1865 100) u116 116),Z2817,Z3926⟩,⟨(R u7 Z710 7),(R u57 Z2074 57),(R u57 Z3117 57),Z4042⟩,⟨(R u84 Z999 84),Z2330,Z3469,Z4139⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u96 Z1585 96),(R (R Z2593 u116 116) u122 122),Z3826⟩,⟨Z481,(R u101 Z1898 101),Z2860,(R Z3944 u93 93)⟩,⟨Z759,(R Z2142 u58 58),(R (R Z3236 u59 59) u64 64),(R Z4061 u93 93)⟩,⟨(R Z1101 u30 30),(R (R Z2380 u78 78) u126 126),Z3581,Z4155⟩⟩,⟨⟨Z261,(R u37 (R u1 Z1672 1) 37),Z2658,Z3864⟩,⟨Z531,(R u101 Z1938 101),(R Z2906 u116 116),(R Z3967 u78 78)⟩,⟨Z811,(R Z2220 u123 123),(R u96 Z3310 96),Z4096⟩,⟨Z1198,Z2414,Z3663,Z1198⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u100 Z1752 100),Z2768,Z3895⟩,⟨(R Z595 u92 92),Z2027,(R u121 Z2943 121),(R Z4006 u86 86)⟩,⟨(R u90 Z910 90),(R u100 Z2263 100),Z3341,Z4123⟩,⟨(R u121 Z1276 121),Z2468,Z3718,(R u121 Z1276 121)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R u28 (R (R Z1416 u20 20) u26 26) 28) u32 32),Z2541,Z3784⟩,⟨Z436,(R (R u100 Z1869 100) u116 116),Z2834,Z3930⟩,⟨(R u7 Z720 7),(R u121 Z2093 121),(R u121 Z3142 121),Z4046⟩,⟨(R (R (R u84 Z1018 84) u92 92) u116 116),Z2341,Z3498,Z4143⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1597,(R Z2615 u59 59),Z3830⟩,⟨Z493,Z1905,Z2869,Z3951⟩,⟨Z773,(R Z2167 u122 122),(R Z3258 u123 123),Z4083⟩,⟨(R u7 Z1145 7),Z2385,Z3596,Z4159⟩⟩,⟨⟨(R (R (R Z294 u69 69) u78 78) u86 86),(R u101 (R u65 Z1698 65) 101),(R u101 Z2729 101),Z3874⟩,⟨Z541,Z1957,(R Z2910 u116 116),(R Z3972 u78 78)⟩,⟨(R u65 Z845 65),(R u100 Z2251 100),Z3319,(R Z4100 u126 126)⟩,⟨(R u96 Z1217 96),Z2424,Z3675,(R u96 Z1217 96)⟩⟩,⟨⟨(R u71 Z361 71),Z1758,Z2780,(R Z3902 u86 86)⟩,⟨Z599,(R u100 Z2048 100),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),(R Z4010 u86 86)⟩,⟨Z935,(R u100 Z2267 100),Z3384,Z4127⟩,⟨(R (R (R u90 Z1338 90) u92 92) u122 122),Z2485,Z3750,(R (R (R u90 Z1338 90) u92 92) u122 122)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2395781 ok2395781)
