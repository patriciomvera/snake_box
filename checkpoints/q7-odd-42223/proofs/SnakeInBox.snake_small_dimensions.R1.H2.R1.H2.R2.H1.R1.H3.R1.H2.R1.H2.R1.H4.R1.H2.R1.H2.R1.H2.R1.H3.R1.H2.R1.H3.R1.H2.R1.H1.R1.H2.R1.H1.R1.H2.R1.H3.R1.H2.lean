import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s2480437 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178765) (lf 57349) (lf 57349)) (node (lf 11476983971) (lf 126458199326806) (lf 11476983971) (lf 11476983971)) (lf 140200686117023) (lf 14832803997)) (node (node (lf 1207006482650996740) (lf 3342685) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 127005875364007) (lf 8486466157489704943750) (lf 1062977070778040484)) (node (node (lf 12147990681) (lf 123155503644696) (lf 12147990681) (lf 12147990681)) (lf 7449485359) (lf 1712335) (lf 15906726061)) (node (node (lf 121506572230797) (lf 13087719478) (lf 121506572230797) (lf 121506572230797)) (lf 34638307680279) (lf 9076798001593970114710) (lf 974951))) (node (node (node (lf 1089541) (lf 3211553) (lf 1089541) (lf 1089541)) (lf 55528894308389) (lf 292768064666468384) (lf 140202833862871)) (node (node (lf 1187975) (lf 3187075) (lf 1187975) (lf 1187975)) (lf 101716705222823) (lf 7969930299079227113608) (lf 8781695141208057757862)) (node (node (lf 30238650343447) (lf 15033663584) (lf 30238650343447) (lf 30238650343447)) (lf 35737416622125) (lf 14027399313) (lf 13503584176538449985582)) (node (node (lf 10805829783) (lf 117660629778496) (lf 10805829783) (lf 10805829783)) (lf 9076653869361651925142) (lf 5973385241) (lf 8523833451))) (node (node (node (lf 73735) (lf 3195197) (lf 73735) (lf 73735)) (lf 125905692598437) (lf 1728707) (lf 436900846807679008)) (node (node (lf 5435957257) (lf 1597447) (lf 5435957257) (lf 5435957257)) (lf 129204227498147) (lf 1794253) (lf 128108608659657)) (node (node (lf 6715326495144419672198) (lf 125355600674856) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12953460909) (lf 14698569875) (lf 17248936113)) (node (node (lf 53330676293657) (lf 15302418532) (lf 53330676293657) (lf 53330676293657)) (lf 833265998702641304) (lf 1008925627905638552) (lf 572024230268092478))) (node (node (node (lf 40133852274697) (lf 3342663) (lf 40133852274697) (lf 40133852274697)) (lf 56628003282983) (lf 117111478853765) (lf 15504023779)) (node (node (lf 3422740499) (lf 15436144742) (lf 3422740499) (lf 3422740499)) (lf 3984712917445207425036) (lf 7315496973) (lf 4501501009324950700074)) (node (node (lf 14563877001) (lf 139649520484396) (lf 14563877001) (lf 14563877001)) (lf 12148170899) (lf 990910679573217476) (lf 1007715)) (node (node (lf 123705863905425) (lf 14362992726) (lf 123705863905425) (lf 123705863905425)) (lf 69823350956087) (lf 1810525) (lf 2105537)))) (node (node (node (node (lf 548899) (lf 3211535) (lf 548899) (lf 548899)) (node (lf 8338730055520019054755) (lf 139653010145376) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 17114325167) (lf 53332690034775)) (node (node (lf 95118293049477) (lf 3277151) (lf 95118293049477) (lf 95118293049477)) (lf 8486322024707295297670) (lf 44535120453641) (lf 1892455)) (node (node (lf 14295670937) (lf 11275567144) (lf 14295670937) (lf 14295670937)) (lf 7449600047) (lf 1712209) (lf 1941709)) (node (node (lf 1302559) (lf 116560447045686) (lf 1302559) (lf 1302559)) (lf 531458844581576726) (lf 5973401685) (lf 8523800663))) (node (node (node (lf 2483134469) (lf 3309861) (lf 2483134469) (lf 2483134469)) (lf 55528357404677) (lf 1153027620231119024) (lf 122610245099679)) (node (node (lf 1302663) (lf 1277959) (lf 1302663) (lf 1302663)) (lf 101716705222793) (lf 8560262142083443753096) (lf 1908841)) (node (node (lf 47832446984211) (lf 94569274638376) (lf 47832446984211) (lf 47832446984211)) (lf 35737416605713) (lf 5839167571) (lf 17114718439)) (node (node (lf 12819095707) (lf 139650862661696) (lf 12819095707) (lf 12819095707)) (lf 106115288719541) (lf 5973286937) (lf 2097388))) (node (node (node (lf 1122439) (lf 3326269) (lf 1122439) (lf 1122439)) (lf 99517413499013) (lf 55530505183301) (lf 9445746397716005191888)) (node (node (lf 2951695242168969035784) (lf 1695751) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 15771984035) (lf 1794243) (lf 128108608430249)) (node (node (lf 48380659310614) (lf 100067101294636) (lf 48380659310614) (lf 48380659310614)) (lf 11879653521) (lf 414379549934633028) (lf 17248919729)) (node (node (lf 88521357631641) (lf 17047249022) (lf 88521357631641) (lf 88521357631641)) (lf 12752142506) (lf 6376104027) (lf 1153061708850118878))) (node (node (node (lf 79791760533807327459983364) (lf 3260747) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 56628540203047) (lf 7822338331541218279556) (lf 15504007331)) (node (node (lf 1269907) (lf 92369177608216) (lf 1269907) (lf 1269907)) (lf 97318390292645) (lf 14832738501) (lf 15772442795)) (node (node (lf 1269787) (lf 13087703092) (lf 1269787) (lf 1269787)) (lf 1466531) (lf 4353854988144777773126) (lf 811059)) (node (node (lf 8265006124671624741008) (lf 15302516836) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 69823216672799) (lf 1567305453124927564) (lf 3187075)))) (node (node (node (node (lf 1335429) (lf 3326223) (lf 1335429) (lf 1335429)) (lf 55528088969251) (lf 9371810785588483047582) (lf 53332690001951)) (node (node (lf 918828892453707908) (lf 3309933) (lf 918828892453707908) (lf 918828892453707908)) (lf 57727649128457) (lf 3837319128084159971396) (lf 4353927054535982596166)) (node (node (lf 14295670917) (lf 12886179904) (lf 14295670917) (lf 14295670917)) (lf 12819226795) (lf 12396576851988690042896) (lf 15906676909)) (node (node (lf 6375612447) (lf 126456051843126) (lf 6375612447) (lf 6375612447)) (lf 135802102669479) (lf 53332287348761) (lf 7986667575))) (node (node (node (lf 13221568645) (lf 3326247) (lf 13221568645) (lf 13221568645)) (lf 95119098552483) (lf 1153027619828400288) (lf 9371954918370892693662)) (node (node (lf 1695919) (lf 11543085063) (lf 1695919) (lf 1695919)) (lf 8560081976655523119240) (lf 876621) (lf 7047274569)) (node (node (lf 84023517546408279781031942) (lf 11274838056) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 97318524526761) (lf 5839151123) (lf 140203773485231)) (node (node (lf 14966841503) (lf 1695939) (lf 14966841503) (lf 14966841503)) (lf 106115288719513) (lf 123709622509769) (lf 2089087))) (node (node (node (lf 1122313) (lf 3350935) (lf 1122313) (lf 1122313)) (lf 6641602578041397330052) (lf 55531042086981) (lf 9445746396616225063072)) (node (node (lf 10805715081) (lf 14228185172) (lf 10805715081) (lf 10805715081)) (lf 33538124898341) (lf 1679437) (lf 15638012073)) (node (node (lf 10268893321) (lf 109962706092076) (lf 10268893321) (lf 10268893321)) (lf 3691421747) (lf 50583441154116) (lf 1071986469257216176)) (node (node (lf 123708011454623) (lf 117661166649416) (lf 123708011454623) (lf 123708011454623)) (lf 104465551409306) (lf 8255168603) (lf 1148553160883421374))) (node (node (node (lf 110511187370117) (lf 3211601) (lf 110511187370117) (lf 110511187370117)) (lf 96218610196643) (lf 1630279) (lf 55531981545509)) (node (node (lf 14161240211) (lf 105563317338136) (lf 14161240211) (lf 14161240211)) (lf 130303739076749) (lf 14832738445) (lf 59930162339885)) (node (node (lf 10537361555) (lf 116560312827956) (lf 10537361555) (lf 10537361555)) (lf 4026966066) (lf 119311441748167) (lf 2023635)) (node (node (lf 2886000675) (lf 17047347326) (lf 2886000675) (lf 2886000675)) (lf 12953575607) (lf 14832853205) (lf 3260675)))) (node (node (node (node (lf 1335443) (lf 3326231) (lf 1335443) (lf 1335443)) (lf 29140078370853) (lf 35738356162593) (lf 105785658228184424664121374)) (node (node (lf 385055) (lf 3285391) (lf 385055) (lf 385055)) (lf 468400752277372936) (lf 114912455614661) (lf 4353927053985891008550)) (node (node (lf 954862087519223940) (lf 1278031) (lf 954862087519223940) (lf 954862087519223940)) (lf 16040583343) (lf 123709085556881) (lf 69826438324327)) (node (node (lf 6375596055) (lf 109964048269376) (lf 6375596055) (lf 6375596055)) (lf 135802505322663) (lf 6510288981) (lf 16577781975))) (node (node (node (lf 1351813) (lf 3260721) (lf 1351813) (lf 1351813)) (lf 125905692565667) (lf 680003) (lf 53332689952801)) (node (node (lf 2214731789) (lf 12214255623) (lf 2214731789) (lf 2214731789)) (lf 1400875) (lf 876635) (lf 7047258153)) (node (node (lf 118208171548823) (lf 13892911144) (lf 118208171548823) (lf 118208171548823)) (lf 12953460911) (lf 14698586323) (lf 16040960209)) (node (node (lf 53328528793625) (lf 14362894422) (lf 53328528793625) (lf 53328528793625)) (lf 101716973658265) (lf 123709622493337) (lf 69826438225983))) (node (node (node (lf 22541666164741) (lf 3211591) (lf 22541666164741) (lf 22541666164741)) (lf 1368103) (lf 97926681079912863791333380) (lf 6778806307)) (node (node (lf 14027071633) (lf 15033491552) (lf 14027071633) (lf 14027071633)) (lf 33538124849165) (lf 6241755205) (lf 7315742763)) (node (node (lf 119307280507017) (lf 117659287601196) (lf 119307280507017) (lf 119307280507017)) (lf 3691405331) (lf 14295916741) (lf 1007735)) (node (node (lf 106113677893777) (lf 139651399532616) (lf 106113677893777) (lf 106113677893777)) (lf 173726931255340) (lf 14967070931) (lf 17249067233))) (node (node (node (lf 110512261177481) (lf 3178845) (lf 110512261177481) (lf 110512261177481)) (lf 127005338443943) (lf 98531217821735768159698950) (lf 486444291670442020)) (node (node (lf 12147990675) (lf 10201194520) (lf 12147990675) (lf 12147990675)) (lf 1062944631225090188) (lf 663631) (lf 1941739)) (node (node (lf 10805813403) (lf 126455917625396) (lf 10805813403) (lf 10805813403)) (lf 12416622757) (lf 8191327264458147414166) (lf 1728691)) (node (node (lf 11208532131) (lf 126458065109076) (lf 11208532131) (lf 11208532131)) (lf 106115691372719) (lf 123709890928797) (lf 3350935))))) (node (node (node (node (node (lf 155653) (lf 3195149) (lf 155653) (lf 155653)) (node (lf 15235080355) (lf 139652339056726) (lf 15235080355) (lf 15235080355)) (lf 12819292335) (lf 14832738461)) (node (node (lf 95117487743109) (lf 3162463) (lf 95117487743109) (lf 95117487743109)) (lf 6715398561535624495238) (lf 1646665) (lf 1044961022799544484)) (node (node (lf 14295474329) (lf 125354526933016) (lf 14295474329) (lf 14295474329)) (lf 4228243499) (lf 1695943) (lf 1941733)) (node (node (lf 14832378013) (lf 109963377180726) (lf 14832378013) (lf 14832378013)) (lf 34638307581975) (lf 1777753) (lf 974935))) (node (node (node (lf 872488965) (lf 3244321) (lf 872488965) (lf 872488965)) (lf 55528088969221) (lf 35738289045536) (lf 123710025162911)) (node (node (lf 1302673) (lf 3219847) (lf 1302673) (lf 1302673)) (lf 128105521160359) (lf 8560226109437932765320) (lf 9076843046387410583718)) (node (node (lf 47830836387863) (lf 15302099044) (lf 47830836387863) (lf 47830836387863)) (lf 35737416622121) (lf 15101206673) (lf 16040943847)) (node (node (lf 12819112095) (lf 123158187999296) (lf 12819112095) (lf 12819112095)) (lf 9076626847213796245654) (lf 6510288969) (lf 8523833435))) (node (node (node (lf 188423) (lf 3244349) (lf 188423) (lf 188423)) (lf 99517145063557) (lf 1859779) (lf 436899747296051232)) (node (node (lf 3288604689) (lf 1105987) (lf 3288604689) (lf 3288604689)) (lf 15772000427) (lf 1925325) (lf 128108608659625)) (node (node (lf 7895918115861830975622) (lf 126455112319016) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 11879686289) (lf 8043744303020015894674) (lf 16040730801)) (node (node (lf 53330676293649) (lf 15435874371) (lf 53330676293649) (lf 53330676293649)) (lf 864792845495894168) (lf 1008925627905540248) (lf 572022031244836926))) (node (node (node (lf 40134926016521) (lf 3162443) (lf 40134926016521) (lf 40134926016521)) (lf 56628540153895) (lf 125907571875973) (lf 15772459235)) (node (node (lf 5570224147) (lf 17046683655) (lf 5570224147) (lf 5570224147)) (lf 3984766962290204688396) (lf 14027432133) (lf 16040960235)) (node (node (lf 14564139161) (lf 100067638165556) (lf 14564139161) (lf 14564139161)) (lf 1499315) (lf 1761367) (lf 1007699)) (node (node (lf 123708011454617) (lf 15033172047) (lf 123708011454617) (lf 123708011454617)) (lf 69823350956079) (lf 53332555817045) (lf 17248821441)))) (node (node (node (node (lf 9518817198302440767492) (lf 3244303) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1351717) (lf 126459138850916) (lf 1351717) (lf 1351717)) (lf 17114325151) (lf 69825498701915)) (node (node (lf 112711552966797) (lf 3318163) (lf 112711552966797) (lf 112711552966797)) (lf 1384489) (lf 57729259986953) (lf 61029942616103)) (node (node (lf 12147990661) (lf 11544002604) (lf 12147990661) (lf 12147990661)) (lf 11879702695) (lf 53331750395977) (lf 1941677)) (node (node (lf 2214846491) (lf 117659958689846) (lf 2214846491) (lf 2214846491)) (lf 531454995955236886) (lf 48934106603545) (lf 8523800631))) (node (node (node (lf 4630814725) (lf 3211559) (lf 4630814725) (lf 4630814725)) (lf 55528894275589) (lf 1153027620231119008) (lf 140202699579551)) (node (node (lf 1433735) (lf 1278087) (lf 1433735) (lf 1433735)) (lf 128105521225897) (lf 647245) (lf 7047274597)) (node (node (lf 47832447049751) (lf 98967321215016) (lf 47832447049751) (lf 47832447049751)) (lf 35737416572945) (lf 6107603027) (lf 16040911023)) (node (node (lf 14966579355) (lf 13423370312) (lf 14966579355) (lf 14966579355)) (lf 101717107974313) (lf 123709622509781) (lf 2097372))) (node (node (node (lf 1237127) (lf 3211583) (lf 1237127) (lf 1237127)) (lf 125906229502117) (lf 55531042054213) (lf 9445746397716005191840)) (node (node (lf 9731940489) (lf 1105999) (lf 9731940489) (lf 9731940489)) (lf 1053937981860438178) (lf 1925315) (lf 15638241481)) (node (node (lf 48380189523976) (lf 105564659515436) (lf 48380189523976) (lf 48380189523976)) (lf 12953460881) (lf 50583441154130) (lf 17248886961)) (node (node (lf 106113677910173) (lf 13422420040) (lf 106113677910173) (lf 106113677910173)) (lf 12752142490) (lf 6241869907) (lf 1153061708850118846))) (node (node (node (lf 79791760605864921497911300) (lf 3293515) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 88858040197222780681601030) (lf 8412634141899923931268) (lf 15772442787)) (node (node (lf 1466515) (lf 94568200896536) (lf 1466515) (lf 1466515)) (lf 130304007577771) (lf 15906480325) (lf 1071986469458690218)) (node (node (lf 155037179559963) (lf 109963242962996) (lf 155037179559963) (lf 155037179559963)) (lf 1466515) (lf 4353854988144777773078) (lf 679987)) (node (node (lf 1335331) (lf 15435874383) (lf 1335331) (lf 1335331)) (lf 11732417495893667069982) (lf 1567303803656110156) (lf 3195139)))) (node (node (node (node (lf 1597573) (lf 3211543) (lf 1597573) (lf 1597573)) (lf 29140078338083) (lf 1581121) (lf 69825498701855)) (node (node (lf 253969) (lf 3211631) (lf 253969) (lf 253969)) (lf 216195324652584968) (lf 3837319124235667931144) (lf 4353927054535982596134)) (node (node (lf 810733705035399300) (lf 1278019) (lf 810733705035399300) (lf 810733705035399300)) (lf 16040452267) (lf 123709085556937) (lf 130307497500845)) (node (node (lf 2080595991) (lf 139650191573046) (lf 2080595991) (lf 2080595991)) (lf 105015642841239) (lf 5973401673) (lf 17114783975))) (node (node (node (lf 1155205) (lf 3195179) (lf 1155205) (lf 1155205)) (lf 99517145063587) (lf 1597507) (lf 9371950412022486253726)) (node (node (lf 927837191354318982) (lf 11543830572) (lf 927837191354318982) (lf 927837191354318982)) (lf 8560118005452542083208) (lf 745551) (lf 7047274537)) (node (node (lf 100615582834835) (lf 13087604776) (lf 100615582834835) (lf 100615582834835)) (lf 11879702701) (lf 6107586579) (lf 140203773452463)) (node (node (lf 8191210140627843104918) (lf 14227767363) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 101717107875993) (lf 123709622509721) (lf 69827243663455))) (node (node (node (lf 13745036271621) (lf 3178821) (lf 13745036271621) (lf 13745036271621)) (lf 8412490009117514285188) (lf 46734412128261) (lf 1859683)) (node (node (lf 11879456905) (lf 14362001415) (lf 11879456905) (lf 11879456905)) (lf 33538393350181) (lf 5436448837) (lf 1049465172316979368)) (node (node (lf 12416393367) (lf 11543371820) (lf 12416393367) (lf 12416393367)) (lf 3557187619) (lf 121510599237843) (lf 1153052362329948336)) (node (node (lf 88521223381137) (lf 123158724870216) (lf 88521223381137) (lf 88521223381137)) (lf 35738221977645) (lf 14967087323) (lf 2105599))) (node (node (node (lf 110512261111941) (lf 3244369) (lf 110512261111941) (lf 110512261111941)) (lf 100616656707747) (lf 56630687899719) (lf 486445941139456068)) (node (node (lf 10537345171) (lf 10201096216) (lf 10537345171) (lf 10537345171)) (lf 792728653582860428) (lf 15906480269) (lf 1639370194860933196)) (node (node (lf 14698127515) (lf 117659824472116) (lf 14698127515) (lf 14698127515)) (lf 3557179428) (lf 122610110881991) (lf 2023603)) (node (node (lf 3422871587) (lf 117661971955796) (lf 3422871587) (lf 3422871587)) (lf 12953575599) (lf 14832853149) (lf 3285391)))) (node (node (node (node (lf 1597587) (lf 3277083) (lf 1597587) (lf 1597587)) (lf 24741763391493) (lf 35738221944865) (lf 105785658223678075989245982)) (node (node (lf 647199) (lf 3309935) (lf 647199) (lf 647199)) (lf 468400752277356552) (lf 114912455598217) (lf 131407143297191)) (node (node (lf 1237015) (lf 1695900) (lf 1237015) (lf 1237015)) (lf 8781505959783715651750) (lf 14027432081) (lf 69826438324271)) (node (node (lf 6375858207) (lf 12885549120) (lf 6375858207) (lf 6375858207)) (lf 135801968320663) (lf 53332287332377) (lf 16577781943))) (node (node (node (lf 1613957) (lf 3309873) (lf 1613957) (lf 1613957)) (lf 125906229436579) (lf 811075) (lf 436900847076180048)) (node (node (lf 5435957261) (lf 12214919222) (lf 5435957261) (lf 5435957261)) (lf 1342130966160039970) (lf 12175328519692063703106) (lf 57731139051561)) (node (node (lf 118209782161559) (lf 116559507521576) (lf 118209782161559) (lf 118209782161559)) (lf 106114751766697) (lf 14295916691) (lf 16040960177)) (node (node (lf 53330676293663) (lf 15033172035) (lf 53330676293663) (lf 53330676293663)) (lf 106115288604825) (lf 119311307448473) (lf 572024230805094494))) (node (node (node (lf 40133852209157) (lf 3227975) (lf 40133852209157) (lf 40133852209157)) (lf 30239321546787) (lf 125907840344261) (lf 7181492323)) (node (node (lf 14027202705) (lf 15301640199) (lf 14027202705) (lf 14027202705)) (lf 59927477723173) (lf 7315497029) (lf 7449960547)) (node (node (lf 10805780617) (lf 123156845821996) (lf 10805780617) (lf 10805780617)) (lf 12282405043) (lf 14832836821) (lf 974947)) (node (node (lf 123705863938193) (lf 14227767375) (lf 123705863938193) (lf 123705863938193)) (lf 1564735) (lf 14967070875) (lf 17249067201))) (node (node (node (lf 110512261243017) (lf 3195229) (lf 110512261243017) (lf 110512261243017)) (lf 127005875314855) (lf 127008023060679) (lf 486445941139210276)) (node (node (lf 14295474323) (lf 13892780056) (lf 14295474323) (lf 14295474323)) (lf 1062946280693858444) (lf 647239) (lf 15906726061)) (node (node (lf 121506840682651) (lf 139650057355316) (lf 121506840682651) (lf 121506840682651)) (lf 101167217918116) (lf 9076798002144061571222) (lf 135255098540210)) (node (node (lf 11476967587) (lf 139652204838996) (lf 11476967587) (lf 11476967587)) (lf 106115691372703) (lf 15101305037) (lf 3178761))))) (node (node (node (node (node (lf 286725) (lf 3244301) (lf 286725) (lf 286725)) (node (lf 12013887651) (lf 125359358771296) (lf 12013887651) (lf 12013887651)) (lf 12819292319) (lf 8265136760400524181660)) (node (node (lf 95118293082253) (lf 3211615) (lf 95118293082253) (lf 95118293082253)) (lf 8486285992611741450374) (lf 44535120453701) (lf 1062975421309026468)) (node (node (lf 12147957893) (lf 126454038577176) (lf 12147957893) (lf 12147957893)) (lf 4228243495) (lf 1827023) (lf 15906676941)) (node (node (lf 14832345229) (lf 12214460470) (lf 14832345229) (lf 14832345229)) (lf 279253416822489110) (lf 53332287348821) (lf 974903))) (node (node (node (lf 2483101701) (lf 3277089) (lf 2483101701) (lf 2483101701)) (lf 29140078338053) (lf 35738154827808) (lf 140202833862815)) (node (node (lf 1433745) (lf 10200743943) (lf 1433745) (lf 1433745)) (lf 101716705222821) (lf 8560262138234951729288) (lf 9076870068535266164902)) (node (node (lf 47832447000599) (lf 15436316774) (lf 47832447000599) (lf 47832447000599)) (lf 35737416605737) (lf 8265082710607389065360) (lf 17114718443)) (node (node (lf 14966595743) (lf 125357211287616) (lf 14966595743) (lf 14966595743)) (lf 9076653869361651826838) (lf 53332287234073) (lf 17248919773))) (node (node (node (lf 319495) (lf 3277117) (lf 319495) (lf 319495)) (lf 125906229469349) (lf 1613893) (lf 141302345490653)) (node (node (lf 5436088337) (lf 1597575) (lf 5436088337) (lf 5436088337)) (lf 11745452195) (lf 1794255) (lf 15638257865)) (node (node (lf 1253401) (lf 139649252048936) (lf 1253401) (lf 1253401)) (lf 106114751733905) (lf 1744981) (lf 17248919785)) (node (node (lf 10625612834976808763408) (lf 15436636262) (lf 10625612834976808763408) (lf 10625612834976808763408)) (lf 864792845361676440) (lf 1008925627771322520) (lf 141304358887647))) (node (node (node (lf 40134926082057) (lf 3195211) (lf 40134926082057) (lf 40134926082057)) (lf 30239724199971) (lf 125908377247941) (lf 15369789603)) (node (node (lf 369322658980085779) (lf 17046757502) (lf 369322658980085779) (lf 369322658980085779)) (lf 3984766960640735870988) (lf 14832771277) (lf 15906726059)) (node (node (lf 119309428072601) (lf 105565196386356) (lf 119309428072601) (lf 119309428072601)) (lf 12282388643) (lf 47834326425623) (lf 1007667)) (node (node (lf 123708011454609) (lf 15034081376) (lf 123708011454609) (lf 123708011454609)) (lf 69823350956063) (lf 53332555767885) (lf 17248821441)))) (node (node (node (node (lf 1106053) (lf 3260687) (lf 1106053) (lf 1106053)) (node (lf 24741763391523) (lf 139653278580836) (lf 24741763391523) (lf 24741763391523)) (lf 140200551833775) (lf 53332690034719)) (node (node (lf 918820095555379332) (lf 3342687) (lf 918820095555379332) (lf 918820095555379332)) (lf 26940786663461) (lf 44535120437257) (lf 61029808365639)) (node (node (lf 14295474309) (lf 12080873524) (lf 14295474309) (lf 14295474309)) (lf 12819243183) (lf 53331750395921) (lf 15906480301)) (node (node (lf 2214846487) (lf 123157516910646) (lf 2214846487) (lf 2214846487)) (lf 531458844581478422) (lf 53332287348809) (lf 7986798679))) (node (node (node (lf 1122437) (lf 3227943) (lf 1122437) (lf 1122437)) (lf 88255274378863047984037892) (lf 1153027620231053472) (lf 8265145767599913156766)) (node (node (lf 1433759) (lf 11274616839) (lf 1433759) (lf 1433759)) (lf 6789194545579406164104) (lf 630851) (lf 57731273498697)) (node (node (lf 84022336846697872777953286) (lf 100066832859176) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 11215841098488869093392) (lf 5704933395) (lf 17114718383)) (node (node (lf 12819095703) (lf 1695811) (lf 12819095703) (lf 12819095703)) (lf 101717107974297) (lf 119311441764553) (lf 1933532))) (node (node (node (lf 1368199) (lf 3277119) (lf 1368199) (lf 1368199)) (lf 125905692565637) (lf 46734143692805) (lf 9445746397716005126304)) (node (node (lf 11879456909) (lf 1695879) (lf 11879456909) (lf 11879456909)) (lf 1417261) (lf 1925339) (lf 15638241449)) (node (node (lf 396334361072549896) (lf 11543273516) (lf 396334361072549896) (lf 396334361072549896)) (lf 7084346957107568115856) (lf 48384216547396) (lf 1153052362330144976)) (node (node (lf 106113677910169) (lf 13893173320) (lf 106113677910169) (lf 106113677910169)) (lf 12752076954) (lf 8255152219) (lf 1153061708849987774))) (node (node (node (lf 92918464454789) (lf 3342667) (lf 92918464454789) (lf 92918464454789)) (lf 88859811084653856798556166) (lf 8412670170696942895236) (lf 8634112179769926238370)) (node (node (lf 1728659) (lf 98966247473176) (lf 1728659) (lf 1728659)) (lf 130303739125925) (lf 13758931085) (lf 1941613)) (node (node (lf 155037179535378) (lf 12080242740) (lf 155037179535378) (lf 155037179535378)) (lf 1482805) (lf 4353827965996922093590) (lf 549504032302579762)) (node (node (lf 2617548835) (lf 15436734566) (lf 2617548835) (lf 2617548835)) (lf 11732696719620923834398) (lf 123709890978005) (lf 3227907)))) (node (node (node (node (lf 1204359) (lf 3227927) (lf 1204359) (lf 1204359)) (lf 55528357404707) (lf 35738356260913) (lf 69825364418591)) (node (node (lf 385041) (lf 3244399) (lf 385041) (lf 385041)) (lf 468400752277372964) (lf 3837319128084159971336) (lf 4353900032388126785574)) (node (node (lf 954848893111255172) (lf 1597596) (lf 954848893111255172) (lf 954848893111255172)) (lf 12819226791) (lf 14027432137) (lf 15906480301)) (node (node (lf 6375596059) (lf 12885450816) (lf 6375596059) (lf 6375596059)) (lf 100617327796375) (lf 5973401625) (lf 17114783959))) (node (node (node (lf 11074117765) (lf 3309867) (lf 11074117765) (lf 11074117765)) (lf 125905424130211) (lf 565315) (lf 1843297)) (node (node (lf 1187857) (lf 12080021511) (lf 1187857) (lf 1187857)) (lf 8560118009301034123400) (lf 876623) (lf 57731273269289)) (node (node (lf 118207768879251) (lf 109962437656616) (lf 118207768879251) (lf 118207768879251)) (lf 106114751783081) (lf 102157552558725185994768402) (lf 9372022478413690945710)) (node (node (lf 1318945) (lf 14228676692) (lf 1318945) (lf 1318945)) (lf 106115288703145) (lf 119311441666201) (lf 69827243663423))) (node (node (node (lf 22541129293829) (lf 3195205) (lf 22541129293829) (lf 22541129293829)) (lf 8412526037914533249156) (lf 55531042021381) (lf 6913040483)) (node (node (lf 14026940553) (lf 14362402902) (lf 14026940553) (lf 14026940553)) (lf 59926672416805) (lf 6241787981) (lf 1925227)) (node (node (lf 14563877015) (lf 13892943916) (lf 14563877015) (lf 14563877015)) (lf 3557187603) (lf 121510330785989) (lf 1153052362061512880)) (node (node (lf 106113677893785) (lf 125357748158536) (lf 106113677893785) (lf 106113677893785)) (lf 173727132655668) (lf 14832853203) (lf 17249067233))) (node (node (node (lf 92919001391241) (lf 3342673) (lf 92919001391241) (lf 92919001391241)) (lf 127004935774371) (lf 98530627489893313900199942) (lf 486445941139456036)) (node (node (lf 12147957907) (lf 13087473688) (lf 12147957907) (lf 12147957907)) (lf 1062946280693907620) (lf 8707854109071898083468) (lf 1639370194860736556)) (node (node (lf 14698111123) (lf 123157382692916) (lf 14698111123) (lf 14698111123)) (lf 4026966052) (lf 122609976533143) (lf 1859795)) (node (node (lf 3422904355) (lf 123159530176596) (lf 3422904355) (lf 3422904355)) (lf 12953575583) (lf 123709890928845) (lf 3293443)))) (node (node (node (node (lf 1597603) (lf 3326235) (lf 1597603) (lf 1597603)) (lf 55528357437477) (lf 35738289143856) (lf 123710025195735)) (node (node (lf 647215) (lf 3342703) (lf 647215) (lf 647215)) (lf 97318121824421) (lf 128107668906181) (lf 9076870068535266394310)) (node (node (lf 17044108140563) (lf 14228357204) (lf 17044108140563) (lf 17044108140563)) (lf 1450033) (lf 15101206729) (lf 69826438291503)) (node (node (lf 3468267126628559306774) (lf 13893107776) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 7010591510958326464662) (lf 5973385289) (lf 16577650871))) (node (node (node (lf 13221798021) (lf 3326257) (lf 13221798021) (lf 13221798021)) (lf 99517413531813) (lf 1614019) (lf 436900847076180000)) (node (node (lf 2214731785) (lf 12885426183) (lf 2214731785) (lf 2214731785)) (lf 11745468587) (lf 1695949) (lf 7047028777)) (node (node (lf 118209782145171) (lf 117659019165736) (lf 118209782145171) (lf 118209782145171)) (lf 97318390276241) (lf 14698602707) (lf 17248936169)) (node (node (lf 35736342700049) (lf 15033983072) (lf 35736342700049) (lf 35736342700049)) (lf 864792845495992488) (lf 123709622395033) (lf 572024230805094462))) (node (node (node (lf 40134925950981) (lf 3260743) (lf 40134925950981) (lf 40134925950981)) (lf 56627600613411) (lf 112713432342661) (lf 6913024035)) (node (node (lf 7674638256168252833928) (lf 15301927012) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 2213825486369090469900) (lf 7315628109) (lf 8255299691)) (node (node (lf 12416458905) (lf 125355869110316) (lf 12416458905) (lf 12416458905)) (lf 1482931) (lf 14564368581) (lf 974931)) (node (node (lf 123708011454621) (lf 14228774996) (lf 123708011454621) (lf 123708011454621)) (lf 35738356211759) (lf 14698569883) (lf 141304358772929))) (node (node (node (lf 6198790635083801870468) (lf 3244381) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 100617059360931) (lf 7896134315035445444742) (lf 125909316706469)) (node (node (lf 14295670931) (lf 116558433779736) (lf 14295670931) (lf 14295670931)) (lf 3288719399) (lf 778319) (lf 15906726117)) (node (node (lf 10537361549) (lf 105565330604086) (lf 10537361549) (lf 10537361549)) (lf 1499191) (lf 9076770979996205891734) (lf 2023543)) (node (node (lf 12013838499) (lf 123159664394326) (lf 12013838499) (lf 12013838499)) (lf 140200686117047) (lf 15101304989) (lf 3211529))))) (node (node (node (node (node (lf 286739) (lf 3162383) (lf 286739) (lf 286739)) (node (lf 15235113123) (lf 126458870415456) (lf 15235113123) (lf 15235113123)) (lf 17114325175) (lf 1826911)) (node (node (lf 112710479126669) (lf 3244383) (lf 112710479126669) (lf 112710479126669)) (lf 8486322021408760414342) (lf 40136939708425) (lf 1062977070777794724)) (node (node (lf 14295441541) (lf 139648178307096) (lf 14295441541) (lf 14295441541)) (lf 7449468967) (lf 1958095) (lf 15906676909)) (node (node (lf 990879889489084556) (lf 13893025846) (lf 990879889489084556) (lf 990879889489084556)) (lf 531458844581576742) (lf 48934106603593) (lf 8523800679))) (node (node (node (lf 4630585349) (lf 3195173) (lf 4630585349) (lf 4630585349)) (lf 55528894341157) (lf 869299194036617376) (lf 140202699612375)) (node (node (lf 1695889) (lf 10201653272) (lf 1695889) (lf 1695889)) (lf 97318121808009) (lf 8560262142083443769480) (lf 9076870067985174806694)) (node (node (lf 30238650327059) (lf 17046929534) (lf 30238650327059) (lf 30238650327059)) (lf 26941055115281) (lf 1728595) (lf 16040943791)) (node (node (lf 10671579287) (lf 126456722931776) (lf 10671579287) (lf 10671579287)) (lf 9076653868811560468630) (lf 6510288921) (lf 17181802716))) (node (node (node (lf 581639) (lf 3309885) (lf 581639) (lf 581639)) (lf 125905424130181) (lf 46734412161093) (lf 123710025212065)) (node (node (lf 5436219409) (lf 13422878792) (lf 5436219409) (lf 5436219409)) (lf 15772016811) (lf 1925327) (lf 15638257833)) (node (node (lf 18143619768329) (lf 98967589650476) (lf 18143619768329) (lf 18143619768329)) (lf 12953460905) (lf 51132995625029) (lf 17248919761)) (node (node (lf 10625756950164884619280) (lf 17046683715) (lf 10625756950164884619280) (lf 10625756950164884619280)) (lf 12819194011) (lf 1794139) (lf 141304358756543))) (node (node (node (lf 79790579942186610048679940) (lf 3244363) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 56628540137507) (lf 125908377182341) (lf 15772475619)) (node (node (lf 1237139) (lf 10470227992) (lf 1237139) (lf 1237139)) (lf 3984766962290204639244) (lf 15906513101) (lf 16040943787)) (node (node (lf 7969822190145161576584) (lf 12080144436) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 12282388627) (lf 52232641372183) (lf 811091)) (node (node (lf 8264866511433774596240) (lf 15301640271) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 69823216672815) (lf 12839366271999406669900) (lf 3162371)))) (node (node (node (node (lf 1204357) (lf 3293455) (lf 1204357) (lf 1204357)) (node (lf 29139809902627) (lf 139653412798566) (lf 29139809902627) (lf 29139809902627)) (lf 140200551833759) (lf 69825498701911)) (node (node (lf 918828891648401540) (lf 3195235) (lf 918828891648401540) (lf 918828891648401540)) (lf 26940786647049) (lf 57729796874249) (lf 61029808136231)) (node (node (lf 14295670941) (lf 12215091254) (lf 14295670941) (lf 14295670941)) (lf 11745452199) (lf 53331750363153) (lf 15906676941)) (node (node (lf 4228128799) (lf 125356540198966) (lf 4228128799) (lf 4228128799)) (lf 135802505339063) (lf 6510288983) (lf 7986798647))) (node (node (node (lf 11074084997) (lf 3309863) (lf 11074084997) (lf 11074084997)) (lf 88255274414894044026257412) (lf 9445602264933327044768) (lf 9371954918371161129118)) (node (node (lf 1695903) (lf 11275395112) (lf 1695903) (lf 1695903)) (lf 8560118009301034123428) (lf 745549) (lf 57731273498665)) (node (node (lf 84023517438318590189256710) (lf 105564391079976) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 11215908654132681342992) (lf 6107619411) (lf 140203773485287)) (node (node (lf 14966579351) (lf 1597519) (lf 14966579351) (lf 14966579351)) (lf 106115288719529) (lf 119311441764505) (lf 17181802716))) (node (node (node (lf 1630343) (lf 3326271) (lf 1630343) (lf 1630343)) (lf 125906229436549) (lf 55530236715013) (lf 9445746397715736690848)) (node (node (lf 14026940557) (lf 14227767303) (lf 14026940557) (lf 14026940557)) (lf 26941055131685) (lf 1053962173398220994) (lf 128108474212521)) (node (node (lf 48380659310600) (lf 13087637548) (lf 48380659310600) (lf 48380659310600)) (lf 1466419) (lf 50583239802948) (lf 1153052362330144944)) (node (node (lf 123705863954585) (lf 116561655005256) (lf 123705863954585) (lf 123705863954585)) (lf 11946770586) (lf 6376087635) (lf 1153061708313116862))) (node (node (node (lf 92919001325701) (lf 3178833) (lf 92919001325701) (lf 92919001325701)) (lf 88859811120685952352403462) (lf 8412670172895966150788) (lf 1876069)) (node (node (lf 10403111059) (lf 100065759117336) (lf 10403111059) (lf 10403111059)) (lf 130303739125901) (lf 15906611405) (lf 59930565189677)) (node (node (lf 10671595675) (lf 13893009460) (lf 10671595675) (lf 10671595675)) (lf 32988906012708) (lf 4353854988144777674774) (lf 2023651)) (node (node (lf 6644080675) (lf 17046683727) (lf 6644080675) (lf 6644080675)) (lf 11732696719070564040734) (lf 15101305051) (lf 3252619)))) (node (node (node (node (lf 1335431) (lf 3277079) (lf 1335431) (lf 1335431)) (lf 55528894275619) (lf 35738356260897) (lf 105784551419033653416149022)) (node (node (lf 647185) (lf 3260783) (lf 647185) (lf 647185)) (lf 468396903785332744) (lf 3837319128084159954952) (lf 4353927054535982366758)) (node (node (lf 954862087250788484) (lf 13423050824) (lf 954862087250788484) (lf 954862087250788484)) (lf 16040452263) (lf 15101206733) (lf 1957999)) (node (node (lf 4228112407) (lf 13087801408) (lf 4228112407) (lf 4228112407)) (lf 105015642742935) (lf 53332287332425) (lf 17114783927))) (node (node (node (lf 13221601413) (lf 3178801) (lf 13221601413) (lf 13221601413)) (lf 99517413499043) (lf 581699) (lf 53332690051105)) (node (node (lf 1140957193) (lf 12080701492) (lf 1140957193) (lf 1140957193)) (lf 8560118009301034107016) (lf 745539) (lf 7047258185)) (node (node (lf 100615985504407) (lf 11274936360) (lf 100615985504407) (lf 100615985504407)) (lf 11879702697) (lf 14430150867) (lf 17248936173)) (node (node (lf 35736342749209) (lf 14362001475) (lf 35736342749209) (lf 35736342749209)) (lf 106115288703129) (lf 123709622493385) (lf 69827243532351))) (node (node (node (lf 40133315338245) (lf 3227973) (lf 40133315338245) (lf 40133315338245)) (lf 8412526040113556504708) (lf 97926090784102505085681668) (lf 7181475939)) (node (node (lf 11879587985) (lf 15033171975) (lf 11879587985) (lf 11879587985)) (lf 59927477755949) (lf 7315529805) (lf 7449976939)) (node (node (lf 119307817394327) (lf 116559775957036) (lf 119307817394327) (lf 119307817394327)) (lf 3691405347) (lf 14832804051) (lf 1153051262549885104)) (node (node (lf 123705863938201) (lf 126457259802696) (lf 123705863938201) (lf 123705863938201)) (lf 173727132655660) (lf 14832853147) (lf 17249067201))) (node (node (node (lf 110511187435657) (lf 3293523) (lf 110511187435657) (lf 110511187435657)) (lf 100617059377319) (lf 98531217785703672605851654) (lf 468429893160960036)) (node (node (lf 14295441555) (lf 109961363914776) (lf 14295441555) (lf 14295441555)) (lf 1062946280693907596) (lf 1695823) (lf 15906726117)) (node (node (lf 981871590655615122) (lf 125356405981236) (lf 981871590655615122) (lf 981871590655615122)) (lf 12416622771) (lf 9076798002144061571270) (lf 1859763)) (node (node (lf 3615787041520735256611) (lf 125358553464916) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 17114341567) (lf 15101305045) (lf 3326211)))) (node (node (node (node (lf 873787397950718084) (lf 3178785) (lf 873787397950718084) (lf 873787397950718084)) (lf 29139809902597) (lf 35738289143840) (lf 140202833862875)) (node (node (lf 9961593105864873607174) (lf 3252619) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 128104447402149) (lf 8560262142083443769540) (lf 9076870068535266394278)) (node (node (lf 30238247673875) (lf 14362574934) (lf 30238247673875) (lf 30238247673875)) (lf 26941189365801) (lf 123709085524113) (lf 13503516619794991923246)) (node (node (lf 10805829787) (lf 116561118134336) (lf 10805829787) (lf 10805829787)) (lf 9076653869361651925158) (lf 48933972287513) (lf 1144050110474928310))) (node (node (node (lf 1105927) (lf 3178813) (lf 1105927) (lf 1105927)) (lf 95119098552453) (lf 1630403) (lf 436900847076114464)) (node (node (lf 3288473609) (lf 12886007872) (lf 3288473609) (lf 3288473609)) (lf 11611234467) (lf 1679555) (lf 15638257893)) (node (node (lf 118209782210711) (lf 123156577386536) (lf 118209782210711) (lf 118209782210711)) (lf 11879686313) (lf 14430134419) (lf 16040927409)) (node (node (lf 53328528744465) (lf 15301640259) (lf 53328528744465) (lf 53328528744465)) (lf 864792845495992472) (lf 1008925627905638600) (lf 572024230804963390))) (node (node (node (lf 22541666230281) (lf 3293511) (lf 22541666230281) (lf 22541666230281)) (lf 30239724216359) (lf 125908377215173) (lf 106993846205060452603936802)) (node (node (lf 1204243) (lf 15435874311) (lf 1204243) (lf 1204243)) (lf 3984766962290204688420) (lf 6241755149) (lf 7449960491)) (node (node (lf 12416393353) (lf 126455380754476) (lf 12416393353) (lf 12416393353)) (lf 12148170915) (lf 14832804037) (lf 974899)) (node (node (lf 106113677861009) (lf 14362001487) (lf 106113677861009) (lf 106113677861009)) (lf 35738356211743) (lf 999920078253867162) (lf 2105569))) (node (node (node (lf 7379382255801213173892) (lf 3277149) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 127005875298467) (lf 8486430125394151096454) (lf 1062977070778040516)) (node (node (lf 10537345157) (lf 117657945423896) (lf 10537345157) (lf 10537345157)) (lf 4228259887) (lf 909391) (lf 130307900350637)) (node (node (lf 14832345243) (lf 12214362166) (lf 14832345243) (lf 14832345243)) (lf 34638307680295) (lf 9076798002144061472918) (lf 1040503)) (node (node (lf 15235063971) (lf 125358687682646) (lf 15235063971) (lf 15235063971)) (lf 140200686117039) (lf 14832804045) (lf 3326217))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x3d40828233003d 0x117c2b04a1186f6 0x27cc2c789f49427 0x163c2d388fe942b) (w 0x27f42c989d2942f 0x163c2d189d09433 0x1dac1c44a199432 0x18441ef8a1b8ad6)) (q (w 0x180c2674a1d8256 0x1da41c34a1f8be6 0x7a510c2630d26 0x7ec16584cb8996) (w 0x1b1c13d82b49447 0x8cc121801e944b 0xf1e1e382f6944f 0xcb440388a1106d))) (q (q (w 0x102c0594a29813e 0x2c3fc87f69457 0x148c1a487548fef 0x28be2fb87a6945b) (w 0x12ec3f6889f10cd 0x28ce2288a318016 0x133a51ac5e10a95 0xdc251bc5ef0bf6)) (q (w 0x14f42c04a3986a2 0x2c3f787ec9477 0x1fac45188088fdb 0x94a51ec00b013e) (w 0x19d251fc00f0032 0x290e32a8a41843a 0xbea522c5410ef5 0x70420f4a47810a)))) (q (q (q (w 0x292e110836e9493 0x2882526c4070f99 0x92c3404a218f1e 0x11142a64a4f8e0e) (w 0x294e131838694a3 0x29560e881e50165 0xa2252bc3410859 0x89c1b74a598402)) (q (w 0x297604280dc94b7 0x204252fc21906dd 0x27523fcc09f0ff2 0x1da41c548118d9a) (w 0xf2a530c78f0d26 0x22843fd4a6382de 0x299604f806b100e 0x1cec14a820b0d01))) (q (q (w 0x245a39fc31d0e7e 0x1acc4eb4a678202 0x29ae0f080b294d3 0x15da536c35d06f5) (w 0x16544e84a6f8a6e 0x29ce131869294e3 0x7a53ac6010f59 0x181c3dd4a7786ce)) (q (w 0x29ee307863c94f3 0x29f61b0835f003d 0x107253fc5370af9 0x18043d54a8187c2) (w 0xe8c0d681429507 0x228c4324a85873e 0x2a1e04f84bb1012 0xaca544c3470ea9))))) (q (q (q (q (w 0x2a2e36783b9048a 0x2a361db83b9125d 0x2812408c8111269 0x289a547c9a503c6) (w 0x7a548c9ab118e 0x14743284a9381ee 0x23444ee80b2952b 0x2a6628e84a6952f)) (q (w 0x259254dc9b5003d 0xab254ec3b90776 0x20ca54fc3bb0676 0x1b3c15848339146) (w 0x1c443d44aa18482 0xcfc1a3894a9547 0x8f41da82ac954b 0xcfc1584aa78676))) (q (q (w 0x2aae23d86a29553 0x2aa2556c7950af5 0x1f943ab4aa9847a 0x14a42a64aaf8a3a) (w 0x2a4a559c5891563 0x138c2374a938cca 0x1ea255ac4a7094a 0xd7c1bd4ab78e16)) (q (w 0x2aee119837a9573 0x95a508c3b91421 0x2af615b82b503f2 0x129a55fc3350165) (w 0xe72560c5010a06 0xd940598ac387f2 0x59c00f81cd04e6 0x2ca562c5bb01ee)))) (q (q (q (w 0xc361868ac78346 0x2b2613983650739 0x1dcc1d24acb803e 0x9dc56183f9074b) (w 0x2b361fa80b29587 0x1292567c35106e5 0x7c568c43d087e 0x1954355867695a7)) (q (w 0x2b5e13882ac95ab 0x2b6613983650745 0x8c419882710561 0x2b7622f868295b7) (w 0x2b7e23d87990af9 0x1404281846f0941 0x226442e4ae1897a 0x1f2a571c81710bb))) (q (q (w 0x9ec1594ae58e52 0x13ac27487a695cf 0x1e5c20783a095d3 0xcfc385875695d7) (w 0x2bbe381868095db 0x24f2578c23706f5 0x1e043c1894308f6 0x2bd6388868095e7)) (q (w 0x15f257bc6610cfd 0xaca57cc5370f2a 0xc440594afb846a 0xdac1b4801e95fb) (w 0x59a580c3cb15ff 0xada581c5bd03ae 0xad2582c33f0482 0x7c0598271066e)))))) (q (q (q (q (q (w 0x9c60b380f30392 0x2ca583c2bf05e9 0x7544cf4b0984ee 0x2c361f883a09617) (w 0x2c3e15a81f9056d 0x2c461ff84010165 0x2c4e28e85bd0ca1 0x2c2a58ac5fd03ae)) (q (w 0x243a585c1670206 0x246c488891d158a 0x2b2a562c9151156 0x2b0c05980f307f6) (w 0x27744da88d11312 0x2b1458585bb133e 0x108c1ed8b00936b 0x289a562c8a711ea))) (q (q (w 0xaea513c37b01f2 0xb9e16e82e70db2 0x1b6613b84030739 0xf22565c4070741) (w 0x3cc00f8369058a 0xf3c0d18afc9603 0x8c456b4afd8796 0x3a4059801f0662)) (q (w 0x2bfc0b38afd033e 0x2474558891e95af 0x2c2e2c185bb0b6a 0x10941e9890b15ae) (w 0x243448d88ab122a 0x2434567890e95af 0x1efa56bcad70766 0xfcc5664b178c1e)))) (q (q (q (w 0x2cc561890e959b 0x22ac0b381cd159e 0x2c2c48883bb1236 0x2d4012802700a2) (w 0x8456b890d0236 0x2d4012802700a2 0x2b0e08d80bf017a 0x2b4256bc33105e5)) (q (w 0x5e457e4b0b8da2 0x2c6e57f8b1982ce 0x2c6c56086cf15c1 0x262a570c1031616) (w 0x262258dcab3159e 0x16d42dd8b1b159e 0x5bc20283ca9637 0x278258fc363163b))) (q (q (w 0x2c7c54b80b31562 0x16d458d83630db2 0x2b8657085830b76 0x1e54590c4110795) (w 0x149c2be87730f3a 0x13c559854d11aa 0x23442cc80ab0152 0x2c8e0b3810302f2)) (q (w 0x16d44688ab111a9 0x236459185830b76 0x2b862098b0315c2 0xf3a581c3db0795) (w 0x2bfc00f8b23857e 0x3cc56789811292 0x1b4456d4b2582de 0xaf41e78171003e))))) (q (q (q (q (w 0x2c2c5678aff1292 0x2b0256dcb250166 0x2b841d98adb0da2 0x2b3c45d4adb87a6) (w 0xecc58d837515b6 0x2acc4b94adb95c2 0x2ca570c5b512e2 0x2bfc58083cb02de)) (q (w 0x2c041ed84229603 0x2b6c4b488b712de 0x2f405f811b1586 0x1440138025016a) (w 0x2b5c0594adb8042 0x29da56bc16f02fa 0x1e543e64a7786ca 0x2c963ea8b018c42))) (q (q (w 0x7544ce86d104e1 0x2692138cb0b02ce 0x2b3c4be4b0b8e06 0x9c4593c3b30776) (w 0x2d401280510042 0x2acc4d042718236 0x2cae0ea899f1653 0x2cb65668347084d)) (q (w 0x2ca45968ab313c1 0x28ae2048a2a9653 0x10c24dacacf1369 0x2cac5944b2f868e) (w 0x9c42da85bb136a 0x9c01280b50236 0x94593802100a2 0x16d455988d484e3)))) (q (q (q (w 0x754081816711a2 0x14413888bf0776 0x59a138c11b004e 0x25940ea810315c2) (w 0x2b0c56d8271153a 0x9c608d802700a2 0xafc1188ad7079d 0xf4c4a880f3003e)) (q (w 0x26ac4638aff139a 0x2cb24dac91706ea 0x266448b81d50776 0x2734463896b136a) (w 0x2d4012802104e2 0x29f4508427180ae 0x9c401088ab122a 0x284636882b4936b))) (q (q (w 0x9c613881011369 0xf224dac6c9134d 0x2b3c4778ac38806 0x2b140b780b3057a) (w 0xdd41e988eb15fe 0x23ec45388f511ce 0x11ec3cc86a2958b 0x2b5423d890495af)) (q (w 0x2b6e47a8903156a 0xbd2570c8650975 0x2aa415082010e16 0x19943404aa9847a) (w 0x3e4554801e964f 0x23d44538a7d144e 0x2ca63ef87aa9553 0x2b6c47f4b2b8bfa))))))) (q (q (q (q (q (q (w 0x61a56dc5451566 0x133c50f817315fa 0x1a0438786fd011e 0x91407c801f0cca) (w 0xf8430d4a1f94fa 0x108c32088870bc6 0x4bc40a87ef0aa2 0x160c48085c10ac6)) (q (w 0x2aa450f8adb1656 0x239c51383ab11de 0x24c00180010a8a 0x23d453e88fb012e) (w 0x30456288ed114e 0x2fc02b88f7004e 0x14401280b5017a 0x602982710042))) (q (q (w 0x23f43f7c10f11cd 0x2b144768001143f 0x9405a80bd017e 0x1b4402982710042) (w 0x14c138805711ee 0x1eac2fe88e68003 0x29f623d8580944f 0xe82554c7d70f51)) (q (w 0xb140594ac58f3a 0xf2c0b8816f003e 0x239c57f8acd0792 0x23c447a88a711f6) (w 0x9c401080b50002 0x1c1c343400180a6 0x2b6e22f867e84e3 0x2cc561c2bd1585)))) (q (q (q (w 0x2c6458d8b2b963e 0x10941e9892915fe 0x2bfe45789391266 0x24ec2da8ab31279) (w 0x24bc0ea810302ce 0x24a257fc90915fe 0x29dc21283d31656 0x24e4499892f077a)) (q (w 0x24b21dec92b115e 0x24241de83b1159e 0x9c028802115fe 0x2fc05e80b5004a) (w 0x23a402b89350236 0x402a892b00a6 0xef63ef8ab680af 0x40402a80011211))) (q (q (w 0x402b805311d2 0x404484400180aa 0x1563ef89f480a7 0x15e3af87650f7d) (w 0x1f063e187590f81 0x1f0e1b8876b0a99 0x29de24980c10921 0x18ba57fc5290ad5)) (q (w 0x19ca0d5c1ab0bb6 0x108a58cc6d70db6 0x1a8a58dc0bf017a 0x2cb623d8adf0eea) (w 0x2cc624086c908f9 0x28f2599c8a30fd5 0xe1c094826904ce 0x195433a4b358712))))) (q (q (q (q (w 0x4ec23d857c966f 0x1fa443184ba9673 0x218e29080b28fd3 0x2cee1a583390165) (w 0x118603884610949 0x1bdc59ec6630cfd 0x2d0619b80b2967f 0x15da5a1c5390ac1)) (q (w 0x1a725a2c61d0a7a 0x1d325a3c7230cce 0x1c0c3d34b498df2 0x91c23386829697) (w 0x117c3608682969b 0x35c0594b4f8cc2 0x21325a9c1a516a3 0xfbc426c80d1132))) (q (q (w 0xedc53643ef813e 0x2d5e2eb817696ab 0x1b942674b5981d2 0xfc41e54b5b89de) (w 0xf4c5404b5d86c6 0x1abc131829496bf 0x10c022838a96c3 0x294e3c78a5296c7)) (q (w 0x1e6423d86c10d45 0x73c5354b658cc2 0x2d9e16182f894d7 0x1a0a5b4c11b0291) (w 0x28dc3d34b6b88c6 0x16a40a54a378cc6 0x1f7c5044b6d80ca 0x2dc6131869496df)))) (q (q (q (w 0x21a25b9c08b05f5 0x21fc3f9c4bb0fe6 0x2dd610d829a90d3 0x1d5a5bbc273073d) (w 0xc742134b798da2 0x2df6361868096f7 0x2dfe09d83b30741 0x53a5c0c781141d)) (q (w 0x11142a84b8380ca 0x165c2258550970b 0x19dc3b3854c970f 0x2e2e0e081489713) (w 0x96414a4b8d8b36 0x2e4631b8148971f 0x19ca5c9c13b0af9 0x82c5c44b958caa))) (q (q (w 0x219e43384ba972f 0xe8a5ccc7851325 0x4044934b9b827a 0x2e7e35f8680973b) (w 0xdea5d0c3250535 0x19fa5d1c245076a 0x152a5d2c45b0d96 0x9ec1cf4ba78a52)) (q (w 0x2eae38a8b729753 0x2b525d6c10f124d 0xc942124baf844e 0x2026404809e9763) (w 0x1a525d6cbad13f5 0x1e441c44bb388e6 0x9cc5424bb5824a 0x2ede1108a0c950b)))))) (q (q (q (q (q (w 0xdcc5dcc76b0a95 0x2e562258b949777 0x28f25dec221159d 0x152a5dfc121023e) (w 0x1ec2524bc18ec6 0x2f163b9837a9787 0x1d425e3c7750d4d 0xc545634bc98dce)) (q (w 0x1252563c3a30742 0x17c42ef4bcb8a1e 0x2f3e1a8838a979b 0x12ea5e8c6ed0f59) (w 0x13c4046486d90da 0xb40ad807e811b 0x14f4317407f81a2 0x1e9a068c57d0afe))) (q (q (w 0x17545ad415b8e12 0x175622087ab0f52 0x2d6e3c987290d39 0xad25e9c4450a91) (w 0xbf41c34bd580f6 0x215e44f885697af 0x1f9e45087e70015 0x2f6629786090ad1)) (q (w 0x2f6e1a480790569 0x8225eec20b159d 0xafc1794bdf857e 0x91c3404be18462) (w 0x2f9637382ca97c7 0x15ea5f3c79d0ef5 0xdc25f4c11b0c0e 0x19845ad4beb9772)))) (q (q (q (w 0x2fbe39487c897db 0x1d5a5f8c75f06e1 0xd142184bf389ca 0x9e4399869e97eb) (w 0x2fde294856c8e67 0x10b25fcc3630795 0x14043aa4bfb87ee 0xeec5974bfd8a0e)) (q (w 0x1bdc3318680965f 0x372600c6cd17ff 0x4ec0b34c0380ea 0x103420780b2980b) (w 0x2460198090980f 0xdba55fc345157d 0x29a449a4c0986a2 0x1af4358894294d3))) (q (q (w 0x1e144c84a6994d2 0x30361fb87ce9817 0x303e11382191281 0x30461fd83f90165) (w 0x15aa609c2c9079d 0x1dfc5c04c158236 0xec41f8842a9703 0xe7c09b8b08982f)) (q (w 0x8fc17c4b098742 0x11143434c198112 0x307611083729837 0x307e29485890a91) (w 0x1f3a610c3511495 0x79452a8b110e5a 0x1bec3a94a558c8e 0x6d42164c238e4a))))) (q (q (q (q (w 0x1b143948754984b 0x11be21e846e984f 0x2972614c351070d 0x1e144c54a5d8a42) (w 0x175c1e54c2b8f06 0x16642c489fc985b 0x30c61a88a52985f 0x1542619c599174d)) (q (w 0x8844ae4c1b9836 0x30de10582b0986b 0x30e62cc85a11201 0x1a525ccc77f1731) (w 0x22644064c3b8ace 0xfb4426809e901b 0x1e6423d857e909b 0x209e4518826987b))) (q (q (w 0x15e62bc87710afd 0x15fe28285010c9d 0x1dc640388a1103d 0x1a9a61fc09f038a) (w 0x181c2bc4c418e2e 0x12142b44c4391aa 0x1dc404f4c458c76 0x198435f867e8ee3)) (q (w 0xda45f287ca988f 0x5bc1e683cb0ee6 0xfdc19c87db1676 0x312e3b983c89893) (w 0x1f2a624cc4917f5 0x312e37186e51896 0xd8c626c2c30791 0x12c026839c989f)))) (q (q (q (w 0x4ec2bc4c5186c6 0x23943cb83a698a7 0x2eea62ac04b009a 0x174c3e64c578b42) (w 0x1e7409f83a098b3 0x300c278809098b7 0x20e444c88248123 0x2194451889289e3)) (q (w 0x1efa41cc4bb0e3e 0xb0410448658c0e 0x297603b8a5c9807 0x1a1a62ec2bf0791) (w 0xccc0594c5f8d7e 0x16c432443338686 0x318e3108c618a3a 0x19d4632c76906e5))) (q (q (w 0x31a63b4867498cf 0x822635c70d05ed 0x35c1864c6d8cca 0xc36225867a81af) (w 0x1a72637c44b0921 0x1c5c3494c718d7e 0x31d6131829698e7 0x2a63bc44b0925)) (q (w 0x1dbc34247eb8fd6 0x31ee3cb87d098f3 0x204a5fdc7db17f5 0x27a599c00b1666) (w 0x31f640b880d901a 0x15aa5e1c47b1785 0x1a7263fc529024a 0x1a4a640c79908f6)))))))) (q (q (q (q (q (q (q (w 0x147c0594c838caa 0x6ae28281aa990b 0x1fa5acc17f16b1 0xc4c5f2407f8092) (w 0x11fe21f847e97cb 0x1cd2143c04d050d 0x10fc23e47358a0e 0x120621f848088fb)) (q (w 0x18b2318c5050c61 0x1414319462d8a0a 0x19b6221866c8c67 0x11aa236c43d08d9) (w 0x11042a1446b887a 0x18be282862e8a87 0xa2250acc2f1429 0x1341414289809a))) (q (q (w 0xa1602682848507 0x50252cc30f14b1 0x12c0a141418096 0x149628085248287) (w 0x11a203ec04900f9 0xd7c5784469887a 0x2d4e2828b5295e3 0x4ba617c40718f5)) (q (w 0x10c098412f8086 0x11d602384748263 0x11e223bc04708ed 0x1040334479808e) (w 0x1a6020806880cf 0x115a035c04100d5 0x13f430c4457886a 0x185e27e86168c33)))) (q (q (q (w 0x1c7a30dc4fd0c35 0x10d422c471f89fe 0x144627c851088b3 0x197a390c4ff0e41) (w 0x10e429a465f8876 0x9b6022826c8a6b 0x9aa096c0430259 0x114137426b808a)) (q (w 0x2a2e03d8a8a84df 0x1b62582c6cd1609 0xd8c56146d986c6 0x2cc621f8b309587) (w 0x2d9a59bc6ab166d 0x16ec2304b678e02 0x2f3629c8bcc88c3 0x2f6a399c7930e65))) (q (q (w 0xd045fd4bdb8da2 0x2cb63cc8b2c97f7 0x53a51bc443146d 0x162c63f4c7b8b42) (w 0x29960208a64990f 0x2ad2521c6af1485 0x110c5494ab595a2 0x2b462c48ba69527)) (q (w 0x295241cc4ff1071 0x1e4450e4a558fca 0x2cae1b18b2a943b 0x2c225dfc043177d) (w 0x2fec6244b098766 0x31162c68c4497f7 0x2a59ac78d1669 0x1fd400547f18fe2))))) (q (q (q (q (w 0x1fd6405809e8017 0x27a403c807013d 0x21ac25d409f901e 0x14d643b85348977) (w 0x220a32fc88f0cbd 0x2284403480b9142 0x200e4518802900f 0x2152407c8a31081)) (q (w 0x228c43d48419146 0x1fae45187ea90ab 0x197a435c8a315c1 0x227c42d465f9146) (w 0x205644f881490b7 0x225a416c89f1059 0x22643f848779132 0x217e445885e8fe3))) (q (q (w 0x27a005c88b0015 0x222c25d409f9116 0x14d644585348977 0x20623ffc8510ffd) (w 0x214440e481990a2 0x20c64288830903b 0x212241ec8511079 0x2144427484990a2)) (q (w 0x110e221801e909f 0x7a21ec43d003d 0x110400f44bf897e 0x10ce219801e8883) (w 0x7a21fc43f003d 0x230400f44c98992 0x21ee4d7801e90a3 0x7a441c9b1003d)))) (q (q (q (w 0x253c00f488b9356 0x225e499801e911f 0x7a44cc9c9003d 0x245400f489f9382) (w 0x228e4e2801e9143 0x7a460c9b9003d 0x265c00f491592d2 0x253e4c0801e9267)) (q (w 0x7a47ac8f5003d 0x6c267401f937a 0x4e00984ce8037 0x133a00ec01d099d) (w 0x10dc23a44cf918a 0x11de21b847688eb 0x11d223cc43708f1 0x13ec23b447589f6))) (q (q (w 0x11e627d847888ef 0x11fa441c8cd1105 0x140c23e447f8a06 0x1206281848088fb) (w 0x10ca462c04d14b1 0x13c21f44339186 0x214601f8850887f 0x133a43dc8cb10f5)) (q (w 0x140c59844cf919a 0x222e463888a92d3 0x225a447c8b3111d 0x239444c4897915e) (w 0x227e46e889e9133 0x228a450c8ab1141 0x235446048a391c2 0x23064688a9a9157)))))) (q (q (q (q (q (w 0x24ca468c8b71229 0x22ec4a74915917e 0x23d645388f49267 0x321a00fc8d9003d) (w 0x1f6c5fd494f8f22 0x7400982549303 0xbdc17986fb0e0e 0xafc44180b2932f)) (q (w 0x6c46049ab857a 0xafc1618013135f 0x5d426449b193ba 0x1a843b786a49373) (w 0x26e41b583ce8d43 0xd441c449bd8992 0x242411089229383 0x27261b483ce938b))) (q (q (w 0xf2a4dec5d7137a 0x1b406e4a598ee6 0xd8c20383c89537 0x5bc20283cc95c3) (w 0x2fee4dc83ca9663 0x31261a983550fd9 0x372643c17316b9 0x1322644c0770a42)) (q (w 0x1dea645c36b06d2 0x1e6423f4c8d8cc6 0x23da647c5790af6 0x274a648c5a70b46) (w 0x324664889010b52 0x324e2c985a911fd 0x29c66498a7111ed 0x324e48385a913b1)))) (q (q (q (w 0x240264ac58f13c1 0x285e50b89fd0b2a 0x325e00f85a711e9 0x32664e685a313c9) (w 0x23ea64acc9513c9 0x6a64dc9e50b4e 0xa1264ec36b189a 0xe843cd83c9057e)) (q (w 0x109a64fc363073a 0xab219dc33b0776 0x100c0598075067a 0x1dbc1d1839f026e) (w 0xafc11882730412 0x21ec51e4ca186c6 0x199c3754ca38866 0x1f643ab4ca58e5e))) (q (q (w 0x2141794ca78a46 0x281435c893e9953 0x1e4c397869c9957 0x32b610e829a8e5f) (w 0x1a0c34084eb08d1 0x96c1068296995f 0x97c12d8bbe9963 0x26be00e89ae9967)) (q (w 0x32d600e801b1141 0x223a65bc7750aed 0x1a7265cc01b003a 0x226c38f4cbb8eea) (w 0x1f1465d4cbd813e 0x24523e2c5790afa 0x32ee00e801b0026 0x7400d801311a1))))) (q (q (q (q (w 0x3306296854a997f 0x32e2661c01b113d 0x25543848cb98026 0x14b408f80e4998b) (w 0x52402f8bbe998f 0x2f1c2c04cc9829e 0x17c0df814e978f 0x182c3098a869997)) (q (w 0x333e37687ae999b 0x2e22668c70b0f5d 0x1a52669c6bb0896 0x98c3578cd58caa) (w 0x216c23b4cd78f1e 0x1e2458b4cd98fea 0x143c2858ccc962f 0x178c2f2886c99b7))) (q (q (w 0x337e225867699bb 0xa12670c35b06f5 0x18bc2bb4ce3862a 0x6c499413f827e) (w 0x33964c3801d0026 0x32fa673c1c11241 0x1bb45204cbf92de 0x1c3c37e8cbe99d3)) (q (w 0x14443f4886e99d7 0xf8c1f287f499db 0x33c6309813099df 0x52a09fc13f0af9) (w 0x1d5a679c0430082 0x86461a45178a2e 0x32d60098cb4986b 0x26ba65dc99d1975)))) (q (q (q (w 0x96434f49af8026 0x33d633a82950ca6 0x116e22d86c10cfd 0x33de29585e30a95) (w 0x109a67cc82d04dd 0x14443204cfb87b6 0xfee1fd8b3a99fb 0x4c00e801b112d)) (q (w 0x310612c8c4099ff 0x1a0267fc93919fd 0x13f43dd449d893a 0x6443df4d0189fe) (w 0x136422c4d03831e 0x1fac296854b0a9a 0x3416403880910a6 0x14b4599cb330261))) (q (q (w 0x183c0984d078a52 0x14ac2e4854a9a13 0x6dc0cc81489a17 0xcac0de84229a1b) (w 0x1fac44286169a1f 0x344e38887ac9a23 0x26a268ac961141a 0x278a68bc7e10fa6)) (q (w 0xc7414a4d198fbe 0x10e421a854c9a37 0x347e68586169a3b 0x2acc2a584d90bd1) (w 0x21e444486170a52 0x21e66858807101a 0x34863f9887f0bd1 0x348e2a584d90a99))))))) (q (q (q (q (q (q (w 0x11645594d2590d6 0x13e427e86409a4f 0x211e00588469a53 0x34ae22084430ef5) (w 0x27ba696c059029d 0x134c2a84d2f8fa6 0x1f4c5b74d3189aa 0xa1e143831a96df)) (q (w 0xc6e02180410299 0x18f2699c65d0d29 0xc043de4d358bc6 0x3e408588f49a6f) (w 0xa5401282989a73 0x34866918d209a77 0x53a69ecd0b0a96 0x52269fc05f037a))) (q (q (w 0x350e0dc8d41832e 0x35161ad83a906f5 0x20226a3c22118cd 0x10926a4c3e907ce) (w 0x1c0c4914d4b8382 0x353e381895c9a9b 0x25da6a8c78315fd 0x4c6614d538e06)) (q (w 0x330e4f48709003a 0xa6a6aac7091975 0x1c0c6614d57864e 0x26be4ee89ae9987) (w 0x4762d0811d0291 0xa626acc3070531 0x2026adc29b03da 0x138616f82dd09c2)))) (q (q (q (w 0x1a126aec6cb08d1 0x6f43fa4d5f8cca 0xe1c65983889ac3 0x83412d82949ac7) (w 0x1fb402c8b749acb 0xfec2154b759aca 0x29f21fdc3a90862 0x14f43bd4a7d8f32)) (q (w 0x26fc46d8a869acb 0x34745434d6793ce 0x1b043404d6999e6 0x2d8c45c4d6b8cc2) (w 0x10e421a85489adb 0x13e427e863a9adf 0x223c07c890a9ae3 0x35ce127824b0476))) (q (q (w 0x7a6bac0650929 0x35de49080f90216 0x273a434c8690bcd 0x1c6c3de4d798b52) (w 0x35f6061814e9af7 0xcba25dc4bb1121 0x88c5c4483b9076 0x92c1bd4d7f88aa)) (q (w 0x19a413f869e8497 0x360e3628d818f36 0x361619183e30839 0x2a1a6c3c62117dd) (w 0xe7a6c4c8a91226 0x1f226c5c29504b2 0x1d9c34a4d8d8e4a 0x364618088389b1f))))) (q (q (q (q (w 0xa526c9c22f052d 0x23026cac3070602 0x18f26cbc10b01f2 0x1db26ccc18d0332) (w 0x195c5204d9b86b2 0x367e296854c9b3b 0x36864e9847b13f9 0x368e2a083610ef5)) (q (w 0x2e9a6d2c6db0ed9 0x162c5584ba78b16 0x4f429f8ade9563 0x243c08589329b4f) (w 0x19cc3b385489b53 0xc5e18b82829b57 0x154467b8447150d 0x183c3dd4dad8b2e))) (q (q (w 0x1c5c3484daf8f12 0xf843c587be9b63 0x36d613182989b67 0x2dc2398c7310f95) (w 0x1da45294b718f1e 0x2d825b8c6b516e2 0x21043fe4b61843a 0xd643f54db788ae)) (q (w 0xd9c21e4db986ae 0xeb41d14dbb86ca 0x1bbc6ce4dbd86b6 0x36fe3b287bc9b3b) (w 0x192c32886251909 0x158401d846a8c97 0x321628e84a888d7 0x18f26e0c261150d)))) (q (q (q (w 0x19da5f4c14917d2 0x216c4334dc38442 0x370a6e3c4751b8b 0x2c32632c22118ca) (w 0xe408a4b0d86c6 0x370e11e8a6c822b 0x37261a883e10711 0xb2a5a0c3491681)) (q (w 0x5c41e54dcb8402 0xda462e4dcd86d6 0x373e115837298bb 0x11d26e5c30f1b95) (w 0x4626e8c7eb10b2 0x4ba6e9c16703a6 0xe1c3f88197102e 0x6ec20f4dd58716))) (q (q (w 0x2bba6ecc3df1baf 0x19843514ddb8d9a 0x8e412684ca9bbb 0x36c66d887c89bbf) (w 0x1ea26f0c4e90d0d 0x11cc5b84de38e06 0xd7c1d58a8496e3 0x2d861928b60950b)) (q (w 0x2fd26f2c84707ad 0x7042114bf583b2 0x37a623986909bcf 0x15ba6f5c03d08d1) (w 0x1d8c58b4ded88e2 0xa3c0a74def8ad6 0x2ed43b5856a9be3 0x1dea6f9c1250b22)))))) (q (q (q (q (q (w 0x1d9c3484df58cce 0x14418e82ac9bef 0x37ee08d85789bf3 0x2a1a6fecc4906e5) (w 0x14dc2b04dff8f46 0x380e070812c9c03 0x15a2702c057070d 0x1e846ff4e078a52)) (q (w 0x201c40080809bff 0x37ae6f5867e9c13 0x3443bc81b118b5 0x50262dc5790afa) (w 0x15f42bb81af01ce 0x383627487ac9c17 0x1eb2707c4690e1e 0xe9a708c7ab0e8a))) (q (q (w 0x384e1b2879b04fe 0x385608d81b502cd 0x385e3ba876f1725 0xaca70cc2590d2d) (w 0x2a1a70dc02d0072 0xdd270ec3e307ca 0xd543f54e1f8416 0x3886404821f041e)) (q (w 0xdba711c44b18c9 0x31241b84e2598d2 0x11cc2b64e278fea 0x36c63038db09c53) (w 0x38ae3088609150d 0xcac716c1c30849 0xf740e18a869c5f 0x38c620e84251bb2)))) (q (q (q (w 0x10741c3828d06dd 0x1e2c614428d86a2 0x38d61318e3387c2 0xa0a71bc47317ed) (w 0x2d6c3528669062a 0x152271cc72915ca 0x1f1271dc4450a4e 0x96c51e47c588f6)) (q (w 0x221430c4a3d84be 0x38f6239856e8c33 0x15a271fc4730ad1 0x2f43204e419b1e) (w 0x6c43e54e438182 0x391639487930f92 0x1884723c7d90f91 0x2fb635f8bec9c93))) (q (q (w 0x218e6138e4510c5 0x15aa725c1cb0165 0x85c6f24e4d8ec6 0xcfc5b94de5844e) (w 0x1c8c333869e9c9f 0x1c8c3338c809ca3 0x392e0ec8e4a9ca7 0x395630187090f59)) (q (w 0x19da72bc2170fd9 0x2bb272cc36f0ed2 0x1da45254aed8fbe 0x1f4c3c98ae49cb7) (w 0x1e6c1d9839e9cbb 0xbf43494e5f84f6 0x4dc0b34e618602 0x2fc1f74e638766))))) (q (q (q (q (w 0x2b9e1d98ae69ccb 0x399e3f3885308ad 0x2b9459d83ff10c5 0x2e22431ce450f26) (w 0x1eba572c44b0b3a 0x39ae3768e698bc2 0x4ec3ce85af14fd 0x15343b386729cdb)) (q (w 0x8841aa83729cdf 0x39ce2db8a949ce3 0x39d600d80130225 0x10fc02587951475) (w 0x2ae273bc4c91156 0x1e543e44ab98476 0x2aa273cc5050a0e 0xc541044aa98e22))) (q (q (w 0x21942ef4e7b8622 0x53a73ec5270ec6 0x1a922d2c0650b4a 0x1a963cc86c908f6) (w 0x2a225a8c19f16a1 0xe941ce4a898fc2 0xe9648d8cb4873b 0x1a8a48dc35d0795)) (q (w 0x19841238235087e 0x2e6e1b38b9a996b 0x39fe15780d30565 0x10fa711c6bb1c45) (w 0x161449e4e8186ca 0x11ba741c93b127e 0xb40b340318062 0xd9413f83a29d0b)))) (q (q (q (w 0x3a2630f87cc9d0f 0x1692745c1a70285 0x1e415b4e8d8382 0x10e421a854e9d1f) (w 0x140c018849e8a9f 0x2682018c4bd0a02 0x1b8c39a4e918b16 0x141c28287c89d27)) (q (w 0x3a5e30987be9d2b 0x3a663c58d491012 0xffc74dc72d0f95 0x3a7e37282ca9d3b) (w 0xb2a750c3f10851 0x3f421e4ea38622 0x11ec2524ea58ac2 0x3aa641e886c9d4f))) (q (q (w 0x1a82755ce4b084d 0x13ac2374ead8e2e 0x3abe437851089d7 0x2bba758c5e10f55) (w 0x3e44914aef848a 0xd7c55d4eb3913e 0x8cc12188989577 0x3ade12382b69d6b)) (q (w 0x1c743de4eb980e6 0x2d7275dc78707c6 0x3aac1a280b3034e 0xfc41d0839f04ee) (w 0x3bc74541a786c6 0x3a2e10987ec81df 0x3aae03984630945 0x15b275ec5210945))))))))) (q (q (q (q (q (q (q (q (w 0xd945bb4d8f9b1e 0x3afe11f82b696ef 0xad2036c33d00da 0xe8a760c2af005e) (w 0x50a761c04b009a 0x42c7594ec586ce 0x6b41cf4eb39246 0x1d8c2b44ec78746)) (q (w 0x28c2764c60f162e 0x125a765c449089e 0x19545d94ecd8a1e 0x190a767c6ad1767) (w 0x1602768c50f0386 0x3352769c53f027a 0xcd47254cd58d5a 0x110a76ac4290856))) (q (q (w 0x3b5e2b0803b01ce 0xd8c13b8403073d 0x11f6027847c9db3 0x194c3b38a510d05) (w 0x3b6e2f08b8694a3 0x377276ec6fd0f51 0x2fd46084ddd8d86 0x1b3c59e4edf9daa)) (q (w 0x183c3058dc6967b 0x3b863ce80ee9b8f 0x3b8e1f88363073d 0x3772772c44b0a99) (w 0x1a02773c27b0f36 0x37dc2b64ee98ede 0x2fec75183ce9bef 0xdac00c800f099a)))) (q (q (q (w 0x7ec165417582ea 0x18ba5fdc3f3079e 0x5da751c1b10bb2 0xf2c06e84f502f6) (w 0xf401782e905da 0x19d20bdc083001e 0x2262174c6550d5a 0x13d64f8801d0036)) (q (w 0xf3a775c0f91131 0x1ab466f4eed8586 0x8041424cdf8caa 0x3bc62de8c849ddf) (w 0x13d64f8801309e9 0x120223fc04f08fd 0x13c4b44481809e 0x32e64aa8cb892d3))) (q (q (w 0x3342397c6670e5d 0x1c2c6a74ef38fc2 0x34e60808d389a9f 0x311a6cbc10f1b2d) (w 0x1b147294c478e06 0x3b4e3ce8ed29ca7 0x33125cdc79d1735 0x16246a84cc58e16)) (q (w 0x2e963828ba49aa3 0x2e7a22dc66108b5 0x1e745c94b9f8cc2 0x39263ca8e489727) (w 0x3ae274ec7db1d39 0x1b3c7554eb98d9e 0xc60188ac09d57 0x331a560c6ad1729))))) (q (q (q (q (w 0x1f843d54b9586b2 0x393e3868e4e998f 0x2ce265ac6c31969 0x3b0c5634b398b6a) (w 0x32861d98ca0958f 0x362209fc79d027d 0x10c6834d899232 0x2a1600c8a849a0f)) (q (w 0x1f12431c7d310c5 0x1e4c71c47c58f26 0x399e21a8e669c73 0x69a76fc3af1dbd) (w 0x1dd476b41a7875e 0x371e27e8dc69daf 0x33326fbc78d1bed 0x21446514ccd89fa))) (q (q (w 0x350e2d38d429947 0x37ca2bfc57f0c95 0x11451e464b8f22 0x286e3c88a1a947b) (w 0x11b26f9c4fd1c55 0x1e24764446d9c1e 0x336e27e8cda9c1f 0x3b2a715c75d1cf9)) (q (w 0x13f469e4e7d886a 0x21e627e88789a7b 0x34122a7c54f1b59 0x141c3504d059a3a) (w 0x13c3504dad8a06 0x540ba4ec9809a 0x2ce63ce8b3882eb 0x341a650c0171941)))) (q (q (q (w 0x5c5424d078872 0x371e21b8dc6950b 0x258269ecd1d1a79 0x1bb43858675044e) (w 0x177e0b985de9d97 0x5cc31386291641 0x1bec39186ea8c53 0x1e2c6e446fb8586)) (q (w 0x32b635d8cac9643 0xda4334823117bd 0x372602b8a5297bf 0x21823b8c771038d) (w 0x390c23b80690ffe 0x1fb277ac60f0ad2 0x53277bc21f041e 0xf844c74ef980ca))) (q (q (w 0x3040a74efb941a 0x3bfe37c87a89dfb 0x17cc780c6f919c9 0x1eaa781c7a91caa) (w 0x1be46728f058be6 0x1f843d487e10e12 0x3c2637283c89e0f 0xbca785c1730795)) (q (w 0x178462b42f3857a 0x13a46ae4f0d8416 0xf226aec6850d02 0x226a1f9c3f3058e) (w 0x17c0a64f0f813e 0xc243dd4f11837e 0x22417d4f138f7e 0x3c5e37c87ae9e2b)))))) (q (q (q (q (q (w 0x61a78cc22706e9 0x16747374f1b82e6 0x3c7e35b8f1d8896 0x2722790c7250ea5) (w 0x139c3a74f238592 0x371c3484f258eaa 0xdec1af8da89b8f 0x3ca6293854a9e4f)) (q (w 0x53a795c5fd0f55 0x322c5914f2d817e 0x18c5e54b2382e6 0x1ea427787aa9e5f) (w 0x1c4e389801c9e63 0x265e17b870d132d 0x3cce38a87010039 0x4459186010f5a))) (q (q (w 0x6a40594f35802e 0x7433589c91cf6 0x8c45f08ca90116 0x5c0088b2306d2) (w 0xbc43754be1857e 0x2cac2088e7b0632 0x28ac33589c90352 0x22c042801d159a)) (q (w 0x5c0088b2306d2 0x49477c408b857e 0x27261a88bb485e3 0x265a37fc6ff0e25) (w 0x44591833317c2 0xf3c0d4808b002e 0x1c4e1b482bf0792 0x25e45f0cbbd1321)))) (q (q (q (w 0x82c33a4ca99416 0x2f7e13a8bde9cf7 0x33ba045c08b18b9 0x8dc3894cf999f2) (w 0x3ccc15f808b05f2 0xbe600b80111646 0x3be63b4875b070d 0x3cde29481250ad9)) (q (w 0x27da069c0d300f9 0xe7a79cc93b0d72 0x1e6c13f8e1302a6 0x2c8c04589969c27) (w 0x8dc5ef80170022 0xafc334827f0412 0xafc598833306d2 0x208c0e3408b802e))) (q (q (w 0xe343af83848413 0x282c1108978870b 0x208e1998c6a871b 0x265e7638ed90165) (w 0x2c8e5fa8acd1da9 0x1932598c3b51575 0x2fd63f181dd0bfa 0x31ae30185f30039)) (q (w 0x27325e3c799178d 0x27742c1859d0062 0xd6408f838a8063 0x14142838c0c9dab) (w 0x3cee016807c981b 0x2ff279ec76506e1 0x53a79fc6cd068e 0xac44f280510382))))) (q (q (q (q (w 0x43c3a487df0062 0x2bc5ac81770f56 0x2a244ce8703098a 0x38a2018c5010a0e) (w 0x16544e68e298ed6 0x27842518bb5024a 0x1f4c5fe8e790552 0xc41e58b030822)) (q (w 0xeac1dc898711f6 0x89c222896f06f6 0x1e043558b370ce6 0x1bb428180b1015e) (w 0x141c54486550032 0x89c59b40318a02 0x2ed40928e288553 0x10442d48e7913c2))) (q (q (w 0xf2c4c388fb07b6 0x2cc45ac83ab0772 0xaa44b78e1106f6 0x1d1436889cd0f02) (w 0x1bb405880af0062 0x2a263638dac8063 0xe92018c03113da 0x19ec22589dd1506)) (q (w 0x131c25e86c5139a 0x38a6354821d098a 0x38a473ccb3713d9 0x24e410e86ed0e8a) (w 0x38a46d68e789c53 0x1bb40188939043a 0x2fd65fa83a48063 0x372c10281fb0061)))) (q (q (q (w 0x1c2c6628cc30596 0xc626280b1098e 0x1042102c2270ce9 0x2d641d587ab0fa6) (w 0x39ec05880af06f6 0x25bc1ae83c9079e 0x81632a86ab040a 0x8143f08b590f55)) (q (w 0xaa44b7835d079e 0x220a102c6ed015e 0x82c59b4e2981ce 0x33861d58ce09cf7) (w 0x3d06105822712de 0xdec1d180391c51 0x38a61d5835b1576 0x273274ac7d31d29))) (q (q (w 0x8146614f438896 0x27b401884c5098e 0xca44044a899512 0x25527a2c86b0642) (w 0xa745e24a899512 0xd7c34e8288978b 0x2c4283877706b6 0xa745e2837b0a06)) (q (w 0x8144f6428997fa 0xa2414ec6c7040b 0x261c18e8b5e8513 0x27b4363827b17fa) (w 0x8125afc227166e 0x8164f88e950f26 0x2f1615182a117f9 0x8141448b5f12dd))))))) (q (q (q (q (q (q (w 0x330c5e289550dda 0x2a2401884c5098e 0x1d5414e89e8840b 0x8144ce83471e7e) (w 0x255401885010a0e 0xa261da8a6c840b 0xf841c3834f0791 0x2c405789870822)) (q (w 0x39e214ec9f1133a 0x96414e827b1e82 0x330c3e989f10efe 0xc437684c5098e) (w 0x2a2410287e112aa 0xeac6e140319272 0xa761fe87ce840b 0x2782018c70b0061))) (q (q (w 0x314c64a4a8988e6 0x2e3e5c78dac96bf 0x8741928b3713da 0x27a435c86ed12aa) (w 0xc4381870b133a 0x27a435c8b8e978b 0xd044aa821d1cf2 0x14042838755063a)) (q (w 0x2f143f089e90dda 0xa725c7c0310e06 0x23ea14ec5050a0e 0x160c0da89e105e2) (w 0x192432685ab0b72 0xe12178c5010a0a 0x87473c4bc58236 0xe0c243829697fb)))) (q (q (q (w 0x183c58b856b0ad2 0xbc62fb82f09b5b 0x27741788dad13c9 0x19ec3b087670896) (w 0x27344f085931482 0x1aa45fe86c50f32 0x27c44c38785043a 0x14dc08d858097fb)) (q (w 0x277412c89e10716 0x1d9c22586a71b5a 0x326432987690ec2 0x1b14520867b139a) (w 0x141c4f28b3713da 0x87435485030a0a 0xbc44ee4dad8f0a 0x39e2178c9e9061a))) (q (q (w 0x36b417889cd0d8a 0x261c60689f117fa 0xbc64f4821d0d52 0x23ec2b48e6d13c1) (w 0xc9c0328487199a 0x96414a8297063e 0x194c3b384490d4e 0x32646ce8a410cf6)) (q (w 0x2324281850713ca 0xc344ee879b135a 0x2fd410e89cd0efe 0x27c452189ed0d8a) (w 0x12f466282f1053a 0x131426385010a0a 0x1d1435480310dda 0x27c214ec9e9171e))))) (q (q (q (q (w 0xbc63be877f1d2a 0x1a9c3c9879b17f9 0xa5452082590ca6 0x141c1928b3713da) (w 0x1d1435486ed0a06 0x1c2c4aa821d13d2 0xc44f4829d133a 0x2d7a018c703171e)) (q (w 0xa7628185050b06 0x1ea2186c13b1619 0x220a5afc7e10062 0x26725c7c2370492) (w 0x46c5e34b5f96be 0xe1c1c489ed04b2 0x140c282850714a6 0x2fd608083a4978f))) (q (q (w 0x159434a4bfd91f6 0x131c25e8bf48acb 0x8fc78a4c0d898a 0x36b613183849933) (w 0x1a9a73cc1c30ff1 0x31243fa4cb7996e 0x70c0dd830500ba 0x2ec420e82950536)) (q (w 0x273410c8a5f064a 0x13dc36686cb1272 0xf4c35489ad1192 0x38b61948e2c9e2b) (w 0x3c644f44f3f99de 0x3c564f283d31e2a 0xd740578b590795 0x38a414f837a9e83)))) (q (q (q (w 0x1e7419289390756 0x3d041ed84110846 0x70431e860f13c2 0x27742cc810111f6) (w 0x1f4c2f0860113e2 0xe941ae87a90f5a 0x12f44aa8f1512de 0x131405880af098e)) (q (w 0x2d7c4f284130062 0x12f40e08bfc853f 0x18125fec4c5098e 0x131425e81010212) (w 0xbec01989aa9c53 0x27847698b8f05ea 0x38a464d863d0c1e 0x1eb43a585e117fa))) (q (q (w 0x2bc05385050f52 0x279401888cd0a06 0x2ff63cb8e94971f 0x2e3e5fe8b8f13e1) (w 0x315a714c0891355 0x1d2c3d44e958442 0xbea7a0c0311e2b 0xe947a082f51c52)) (q (w 0x131c28284bd1da6 0x140c26280af014e 0x2a1a714c031119a 0x190418084d5018e) (w 0x70409184230c7a 0x3d064d688c909ee 0x15ac7a080f311f5 0x1f043b187a10f46)))))) (q (q (q (q (q (w 0x220c6e683db162e 0xafc17d860f0112 0x12f41d2803105ea 0x325478a84c5098e) (w 0x27c40188e2913c2 0x2ff617889e517fa 0x1eb43008bbb13b9 0x12f41d2820b0062)) (q (w 0x325664a84c7098a 0x38a6307805706e5 0xc478ac5e10f59 0x220a64acbfd192a) (w 0xe927a0c24d0472 0x12f462b89dd0c02 0x3d1e2f084c5098e 0x149c2da8f430a91))) (q (q (w 0x4ec4ee85810af2 0x3d1c47d829d1cda 0x3d044f487ad0bc2 0x82c64a8ed30f3a) (w 0x14145c7896f17fa 0x220a14ec0310a06 0x220e6e68c5d01fe 0x2c405787d30822)) (q (w 0xe9414f829d0826 0x12f426284c716be 0x17125c7c0310f52 0x24e43d686d10c02) (w 0x27841d28bc70af2 0x12f44e08bb50236 0x140c26284c70a0a 0x23ec1a882f10062)))) (q (q (q (w 0x27c43e987ce976b 0x141428383db07c2 0x2f1c5c78bb4978f 0x2d7c14f829d130e) (w 0x1ecc6dc8e98971f 0x28847308d7f14a6 0x27b44f489390caa 0x13dc36286cb0da2)) (q (w 0x24e635489ad1192 0x17142bc8dcd0281 0x141430089dd1272 0x261c1788503015e) (w 0x279430789e11936 0x18f432180c7074a 0x131c25e87ad0bc2 0x10444f88c9b098a))) (q (q (w 0x108c18e87530fa6 0x2f1c4f288fb0382 0x14040188507130e 0x140e05784130162) (w 0x140a282c7d30f51 0xa745c7896f181a 0x1eba14ecb5f053e 0x12f41d2829f8bfa)) (q (w 0xc43ef84c5098e 0x2a2466a429d853a 0x9ac4f6879d13d2 0x7ac6c08b771dd2) (w 0xb2c14583b3054e 0x29c2638507069a 0x26aa153c9870162 0x233405780a701fe))))) (q (q (q (q (w 0x140e1b183c91b9a 0xacc03d82a71399 0xb2c6e583b303f6 0xd8c1e48503069a) (w 0xf8c6778987105a 0xe9420e83db07c2 0x131c25e84250386 0x13dc26280b1014e)) (q (w 0xbc44f2831d1192 0x1f844ce87df0ea2 0xc43a687d313e2 0x25ba153c5070a02) (w 0x12f44aa83d317ea 0xbc64ce84c5098e 0xbc227bc2610531 0xc43a687e11106))) (q (q (w 0xf3a281c5070a02 0x3fc0798b591356 0x1eb446680af014e 0xe94281841106c6) (w 0x131c25e82a705e2 0x1f4c26280b1015e 0x1404283874d0fc2 0x2d643d640a78062)) (q (w 0xd8c1e58031015e 0x108c1ed83e1130e 0xc7405388fb0382 0x1f7c4f289f1133a) (w 0x1d443a687e10fa6 0xa7401885010a0e 0x29e10c83748063 0x376a057c1330745)))) (q (q (q (w 0x46c2b740b1848a 0xa9e1008282853b 0xb82178c53b0881 0x3b841ce42e18dda) (w 0x17845e844bd873e 0x131e5fd83ca898b 0xcea280c3db18b9 0xd8c5bf433b83aa)) (q (w 0x174c76b45038f3a 0x2b7c537813f0096 0x19a43ba847b0b5a 0x220e1b183a28a0f) (w 0xe92464cd4f0f59 0x233630085f10bfe 0x135631e84d50c81 0x23ee4ab8d1313ed))) (q (q (w 0x24e64c48601121d 0x127a4aac6670df5 0x10f24b7c6c50a3a 0x388c4eb498788c6) (w 0x388c4ff499d9416 0xdca4d5c9d113e6 0x273611089ad8ebe 0x284a4eec53d0bbd)) (q (w 0x2f4433949e18b5a 0x35406d82b493cb 0x1d742cf854a93d3 0x27c601d856093db) (w 0x180446682c31215 0x4c2678d2a9513 0x2d7e0188c2d0036 0x2dfe2f9870109e9)))))))) (q (q (q (q (q (q (q (w 0x2e3e039845d1d4d 0x2b32059c0310165 0xc45954acd8062 0x2bf60188afc9657) (w 0x28da535c03114d5 0xc459d4a378062 0x175601885d49677 0x2b1a068c03101a1)) (q (w 0xc41994ac78062 0x2c260188b088667 0x29524c0c0311301 0xc45884a558062) (w 0x28ae0188a2a9623 0x35a5dac031180d 0xc460840d78062 0x76018801c978f))) (q (q (w 0x32725fac0311941 0xc400d4bfb8062 0x4e01880128037 0x2d021fdc03107f5) (w 0xc44314b418062 0x2ff60188e4a90c7 0x3b7a603c03118b5 0xc40d34c0d8062)) (q (w 0x30460188e74834f 0xbe25a8c03116a1 0xc438942f98062 0x1bfe01886fe8e27) (w 0x3cd262dc0311e65 0xc455f4c958062 0x22e018808a957f 0x265a411c0311045)))) (q (q (q (w 0xc459149978062 0xc60188c6a9647 0x17e4635c53713c1 0x32761128e269937) (w 0x328632185c90c35 0x24a2725c88d0c35 0x532607cc0f186a 0x17fc65d4e758382)) (q (w 0x167e2cf8ee49d4f 0x2e8276fc7290d3d 0x7e41414ba18432 0x3cce3138a3a9dc3) (w 0x96479ac3db0739 0x389e17f8e269e83 0x25427a1c1970299 0x17cc4d74f47956e))) (q (q (w 0x3d2e3d587011e93 0x3d3650485fd124d 0x3d3e4fa85fd1239 0x1d744fa859f1409) (w 0x283471189fa9ea3 0x27b44fd4f53928a 0x3d4c4ec49ed8efe 0x3d5639680b29ea7)) (q (w 0x2ed43e687cb0c56 0x3d664e68a0c9eaf 0x35927adce8d13b1 0x2e9423184f51b76) (w 0x394c4728c470cc2 0x1df44e68a0d1acb 0x1e0c5018b811732 0x26a45048f5b0efe))))) (q (q (q (q (w 0x1ae46324f5b8efe 0x25bc6b28445141a 0x2e0423d8b990efa 0x1dfc3c18a030b62) (w 0x26b43308bb692df 0x38044f88dbb0ef6 0x2e64472877d0bee 0x280c2d585371702)) (q (w 0x2ede7ad877f0f06 0x3d4c3bf8b6f1bc5 0x3d6c31a896f176e 0x311a4b7c77f128a) (w 0x2f4433a4bb788be 0x88435c891f0c02 0x1e0c5008bb713fe 0x3042632c75b0f02))) (q (q (w 0x1b042ff86010e5e 0x3d4e23d853713c2 0x26925c5c5a71715 0x18044904f5b939a) (w 0x3d7e4e68a049ebb 0x189c7a98f5b1716 0x11ec56f8a6f0236 0x14dc0a2836d0efa)) (q (w 0x2e2e4b78c650b5a 0x14dc4f086011249 0x27841c689ac93c3 0xdb463287811716) (w 0x16b45b4857c935b 0x169c0e0893d0a6e 0x24bc49f878315e6 0x2d2a4d6c77d135a)))) (q (q (q (w 0x3ac431e49e18fa6 0x1f245c5c60715e7 0x1df40e087d30e52 0x3552632c1451922) (w 0x18044884c918df2 0x189c64887a71aab 0x268468b87290f92 0x1e0c3bf877d18ca)) (q (w 0x2a0a4d6c96f135a 0x26b44908c658fa6 0x2a0c49249ad92de 0x26b43c087d31ea7) (w 0xd8c3bd49ad92de 0x3d8e00e888a9ec3 0x23225adc6c516b5 0x26c45704f658cde))) (q (q (w 0x24744ab86030be6 0x3d942f0854b1312 0x169c3c2875d07a6 0x27cc23d8bec9ecf) (w 0x1d7c7b383709ed3 0x3dae2038e5c9ecf 0x25bc3c289cd131e 0x1e044e68a0a9edb)) (q (w 0x25bc7b38f6d1edf 0x3dac4964f67935a 0x1e044b78f671286 0x344c4a54f678f0a) (w 0xdcc2a582190bc2 0x3db62d3875d0ebe 0x3d6a7b8c445188d 0x3d9c4cf892f1eda)))))) (q (q (q (q (q (w 0x313c5af49ad935a 0xbe41b184070c06 0xf4c490895b1a26 0x26343af877d06e2) (w 0x268c49f8f5f0f0a 0x1d324d6c96f135a 0x34a7adc7290d8a 0x34e5a78c27005e)) (q (w 0x2ab401680e70225 0x120429b86211936 0x1b2c254849f01a6 0x16dc069c45f0a3a) (w 0x3da44fc4aad93e6 0x1f6455685b101a6 0x11f45f68a0081a7 0x3d7e2fb87aa955b))) (q (q (w 0x1f247af872913f1 0x34c5568f678c42 0x3b245a940d38fb2 0x39cc2068c270c92) (w 0x1b1472e851d0e52 0x30ac50085b70bee 0x3d9c3c1878113e6 0x39ce3ec87810efa)) (q (w 0x28bc3858ba112b1 0x27444d586bd00ca 0x1e043be8f670f06 0x1df43ec80d31ce6) (w 0x26b44b7814506da 0x27fa069c7830f02 0x4c4554a2f9496 0x3d6c30f87090036)))) (q (q (q (w 0x14746c08b490f92 0x30ac50086c50e52 0x1f643c187810efa 0x19242fe89249497) (w 0x1df43e4851d0e52 0x16c44b786210f02 0x26b43ec8a4b135a 0x2ab44d54a4b92de)) (q (w 0x2ab63948e489357 0x26725d0c7d91bc5 0x18845d087c90e52 0x1df43ec8a4b1356) (w 0x15143c1878112de 0x3d6a069c9ad01a6 0x1f545f7499d8a3a 0x269c525c77d1357))) (q (q (w 0x1e0c4d086210f02 0x2b2e1b18aca9743 0x26b44b780d31741 0x1e04525894281a7) (w 0x25bc3c1893d0c42 0x2262069c0d3135a 0x4fc1b285f113e2 0x16b423d877b1b4e)) (q (w 0x249a09fc5370a0e 0x34c3bf87e11506 0x2a0a4b7c77f13f6 0x4c45149ad8fae) (w 0x3972525c01b003a 0x34c4878ba187fa 0x1e143c0892517df 0x39264b780d3135a))))) (q (q (q (q (w 0x133c00d801d0879 0x2622739c46708ca 0x34c72489f91742 0x25be4b787850f02) (w 0x2752724c01304a1 0x35927b3c6bd0d72 0x1e0c5018b990efa 0x27b26b2cb810efe)) (q (w 0x276468b87ab0bc2 0x151406984131aca 0x1dfc7ac896f0efe 0x34c3eb8de292df) (w 0x2e8478349ed92de 0x25bc4f68f6f0f0a 0x7400f49ed81a6 0x2fba6b2c01b0026))) (q (q (w 0x27b4492896f0f0a 0x3cac493496f8f02 0x6c00e88aa93db 0x16c43274bef8026) (w 0x27364e689fe9ed3 0x24b43c08ba11285 0x25bc4a280d30f0a 0xd9c74040d38efe)) (q (w 0x3a0629f877a92df 0x376c5f18dbb196a 0x1b0c3308703188e 0x2e6413d88e50efa) (w 0x1e0c50180d31702 0x17c427a4f6d8efe 0x3b2c72887ad0bfe 0x1adc13d875b0d8e)))) (q (q (q (w 0x280c5cc813f13b2 0x1dfc3be8b810f06 0x1dfc7b68a0d01a6 0x141e2838aaa827f) (w 0x1eb2555c11b1719 0x6c431789270be6 0x1cdc5558a7d074e 0x1a8c3bb87750d4a)) (q (w 0x9ec3c18a0308f6 0x27ec363877d1732 0x34c4d48a09027e 0x249a765c77f1702) (w 0xe9c0d8862f1e0a 0x1ddc7658aab14fa 0x1df423d86a30eea 0x1e0c5018b9904f6))) (q (q (w 0x282409f89fb0d8e 0x1dfc5c080d31352 0x2aac2cf89d89557 0x3db4506813f13f6) (w 0x3b8a09fc77f0eba 0x2e0413d877d075e 0x4fe5cc813f01a6 0x177a555c0ef074d)) (q (w 0x39cc3414ecb8c4e 0x3db613b80b28d07 0x101c1b18aab0795 0x9ec4b78ddc9557) (w 0x101c1b183a69edf 0x1c047658ce49ee7 0x24e44a487ad0e2a 0x3b2e29b8545121e))))))) (q (q (q (q (q (q (w 0x3d846898c4f0cd9 0x257c3008c95080e 0x17fc6b24c95924a 0x280413d8aaa9eeb) (w 0x1e0c3c0877d1856 0x3dde3e987aa9557 0x1a847b98575185d 0x325413d86c70e52)) (q (w 0xf4c55585371d96 0x15d63c287810efa 0x1c2c00982570561 0x1d543a78f2501aa) (w 0x3d5c3e483490c4e 0x15d45f842578fa6 0x15d6069813f028a 0x19845a68f6f0ef5))) (q (q (w 0x360412b4c2f8d86 0x1b1c3948e511d92 0x25f429b827b185e 0x1df42ba89a71342) (w 0x1e0409f80d306da 0x25ba12bc7850f06 0x1ddc13d86a31d82 0x3256783890e8aeb)) (q (w 0x95c09f8ec19742 0x1e0c5004ecb8f0a 0x1bf43424f6f8f02 0x69c0268ee29ef3) (w 0xd1c21441a7875e 0x26441fe83af0fb6 0x95c76587810f0a 0x1eb212bc13f01a6)))) (q (q (q (w 0x1eba175c3cd05d6 0x39c1768a7d0f8e 0x14fc1b58171079e 0xcf438a8a4685db) (w 0x17cc3018ce48f8f 0x3dee72e813e9d97 0x3df67bd8407027d 0xadc76582ed1265)) (q (w 0x11ec03c872f00da 0x28ac19e8bdf0d92 0x2e5c15b42ed9176 0x263c03f86b70896) (w 0xb0c7658d13030e 0x24cc1b58171079e 0x260c042833d00da 0x1b0c2cf898e80db))) (q (q (w 0x28ac176898300da 0xf4c487894917be 0xefc4be88bb1312 0x1d745558f7b1efa) (w 0x4fc069814506da 0x1b62d3878504ae 0x8fc19e8bab0025 0xf2c4518b2b02e6)) (q (w 0xd8c6278dcd18aa 0x24944af82f9080e 0x1b44d3899107a6 0x1e0409f80d30efe) (w 0x3d42036cbf10f0a 0x1a9434f89d30cc2 0x263413d86c70e52 0x1df40368a0713fa))))) (q (q (q (q (w 0x1e0412b813f01a6 0x3b04036c7850f06 0x249203fc785027e 0x1b403f8991034e) (w 0x34c3be87810f0a 0x2d9c28c84f480db 0x5c444c823f1536 0xcf4042818702e6)) (q (w 0x25845ef8b2b03b6 0x26a41e989271e9a 0x2aaa03fc63511ca 0x1df403f87d51b0e) (w 0x1b4069877f028a 0x4fe795890e80ff 0x2e6403687d50f0a 0x101c580407f80fe))) (q (q (w 0x2e047b7806d0faa 0x1e0460541a780fe 0x1fe5f8807f034e 0x69e36387290d41) (w 0x95e35389690d3d 0x1f32176c5a11af1 0x1894762451987fa 0xebc28c839d073e)) (q (w 0x249a2cfc27b07fa 0x1b43f288e5181a 0x1dfc069807f1732 0x25a630e84f48fcb) (w 0x1f743be859f1855 0x167c31089aa8b3f 0x1f9406981450efa 0x1462069c07f00da)))) (q (q (q (w 0x34c7b789910c42 0x1e043c287e50fba 0x1b63be806d00fe 0x1fe22586bb0ced) (w 0x1ea44938b7f12c1 0x34e1e987ab1e62 0x3ab228cc0f31229 0x1fa2cfc25908e2)) (q (w 0x9ec70d407f8eb6 0x1dc05946bb8766 0x27cc2c689ce8fbb 0x16142cb89d08fcb) (w 0x323473947e58fca 0x2a6e1398afa9357 0x2aae7618bb51611 0x34aa57dc27f0d45))) (q (q (w 0x9343404b7f81fe 0x11f424c8f5a972f 0x12665f68703188e 0x1d345f6c0db0e9d) (w 0x29760e98a5c9817 0x2d045124d798686 0x32961618ca4944b 0x4c00d801d113d)) (q (w 0x386e0e980b29b0f 0x261a756c01b11e9 0x1f142528275026a 0x16d423d807b16ca) (w 0x90457a47c58d86 0x2ba406d8524930f 0x311c640874d0e9e 0x1f2257ac6610d7e)))))) (q (q (q (q (q (w 0x88403f4ec18c4e 0x77c0e680b29d8b 0x119c12686849ea3 0x3dee1a587569eb7) (w 0x2baa7bec62b0165 0x14846134aeb826e 0x3e064b783a29eff 0x3e046ee4f83980e)) (q (w 0xe8c1b288989bbb 0x36ec7404b9b9736 0x311c5cf803d1132 0x3e0633088e50e06) (w 0x25847c2c3d314bd 0x1c0c7c08b9f0472 0x280c5cc875f0efa 0x3e063bf89a90f06))) (q (q (w 0xecc13d86bb1bb9 0x37747c089449bbb 0x2e6409d877d0d7e 0x1b448387831406) (w 0x35e45954f818efe 0x3e0a7c4c9611f0f 0x3d627c1c6c70d76 0x2e6a7acc77f1f02)) (q (w 0xecc13d86c70d76 0x3d644a246bb8276 0x241c5cc877d0d76 0x1dfc3c18a0300da) (w 0x2e6e1b38e808d77 0x1a1411c824d1132 0xec45864f598e22 0x2e6409d877d0d76)))) (q (q (q (w 0x1b448387831406 0x2c367b586bb8efe 0x2e66036878511de 0x243a57ac70315e9) (w 0x180c5f74f6b8206 0x101c1b18c4f185a 0xf4c48f89591a26 0x1f4c24c4f819342)) (q (w 0x14127c5c6bb0933 0xf4c33786bb1a9e 0x82c6a78b9e9f1b 0x19bc3af836f14be) (w 0x17845e94f8f9f1a 0x1dfc68b8de29f23 0x180c0094f8f9f1e 0x3e562f0863c9f27))) (q (q (w 0x1aec23d8e1716b5 0x329476587ac9f2f 0x19d41e986ed1292 0x1ae4110890f06de) (w 0x1d6c3af8b0d131e 0x1d6e7c786bb0f0a 0x25f2652c1031221 0x1e0c4d087851f2e)) (q (w 0x26627cbc75b1732 0x32944cf8f9700fe 0x1d6c4d282211732 0x1c545f7407f9f1e) (w 0x30ac7c089cc8eb7 0x3e2c51749cd8f06 0x1e0c35d875f139a 0x26247628982939b))))) (q (q (q (q (w 0x16bc3c28b0d131e 0x1fc5cc85b51f1a 0x2b2a517cbf1139a 0x23c44be813b02c6) (w 0x1e14036877d145e 0x1fe4e6807f0d76 0x2736009801d1d59 0x28be03f8ba10d75)) (q (w 0x28bc03f87851929 0x28be2ff89cc80ff 0x1d3a5ccc107087d 0x2d047928ec11e02) (w 0x1ca436387d31c8a 0x3df43e64ba19176 0x30ac5d0892c97e3 0x1aec3c2877d161a))) (q (q (w 0x1d4512407f80fe 0x2c3608189248d77 0x2e045d0c7030a09 0xaf41424c2b80fe) (w 0x2b844af87131ee6 0xe34492836f07a6 0x1d7c3be89431856 0x241409d8b8106da)) (q (w 0x3dbc3c2899100da 0xe363c0807f134e 0x2e0409d83b31595 0x24143c28991071a) (w 0x1e043be8f6f00da 0xec4186438d80fe 0x1b4482877d071a 0x3dbc3c087851322)))) (q (q (q (w 0x444695406d80fe 0xf4251407f81fa 0x19a457d402f805e 0xe360e98ac6861b) (w 0x100c1d3416582ca 0x2ca140c79b0502 0x177a140c281163a 0x3fc46047138a72)) (q (w 0x3fc455475f81e6 0x3cc5bf4afb81e6 0xd8c3cd82f916ff 0x55e0ab838c9857) (w 0xe3678988390f75 0x56676381591449 0x1c0c234803d173d 0x6ec31e4ead988e))) (q (q (w 0x113622685489d83 0x3ab2762c22119a5 0x3c0638187ad0c06 0x34aa792c6bf0d45) (w 0xd8c4418ec304fe 0x1e6c7434f6f8f36 0x3cc07f8f6e9d0f 0x15142df813b02c6)) (q (w 0x3df637c8cc49edf 0x3a1c7c0c1030ebd 0x1eb27c5c16302aa 0xf4c0534f8d8e16) (w 0x3dbe7b78f8a9f1f 0x3d9c61a8e5b0ce9 0x1bb438587031a9e 0x1d7a72dc6010f5a)))))))))) (q (q (q (q (q (w 0x40c4fd4f8b85f2 0x344c27486049f2f 0x70c67c4f99988e 0x361420e829506a6) (w 0xc9410c8a5f1762 0x14f47cc890b07a6 0x3b1449186610ef6 0x242445489190d7a)) (q (w 0x1a242a285bf122e 0x12246ac4cf98b06 0x2c5c70787c11bfe 0x142c20d81bb082e) (w 0x183c768863b0c7a 0x35662f08f8c8837 0x16bc35e891f0836 0x244c45489191216))) (q (q (w 0xf4c48e89171212 0x6c2214f998b06 0x1dec2678013003a 0x17c42ff85531bea) (w 0x30d419282948aa7 0x19d27cdc90b1ece 0x303c4a089350d6e 0x1a7412c86531f36)) (q (w 0x1cdc38587030d42 0x1eac3d686ed0e8a 0x24742d7847d0aa6 0x3ab22a9c92719f2) (w 0x108a67ccc4709d2 0x3e6e3fa8cef0646 0x24327ceccf91a25 0x1e6c1be83630aa6)))) (q (q (q (w 0x1b5c41c45539ede 0x348c3d088669edf 0x14a420b8b1719ee 0x1db41aa812c9f3f) (w 0x36bc58b86db07ca 0x13542f1886b0f42 0x216c40c8f9f0c7a 0x15a423b885910c2)) (q (w 0x254c30785291aa2 0x3e861e98959129a 0x1e8c23b84d31b89 0x383c60f863b0f42) (w 0x2fba6e2c60f162e 0x395437dc6fb0be6 0x1ae44ff86611a26 0x3e962c18bba9f47))) (q (q (w 0x8842a88f7113fd 0x120c3448dc51f4a 0x36527d2c4170b06 0x15a47d189ff0442) (w 0x37fc435885908ee 0x1efc3e087630f42 0x17942f186371a26 0x120c3448fa50bc2)) (q (w 0x105c0e181bb0b06 0x11c5fb88d29f47 0x383c4db4fa58086 0x383c4ef4fa7886e) (w 0x105c7d38fa309f6 0x22aa7d1c5831f4a 0x35e45958015001a 0x1e8c6c84fa985f2))))) (q (q (q (q (w 0x2c5c3e084d50f42 0x36462118fa90c1e 0x46c1d3804d1855 0x1e6c7d4860f1aa2) (w 0x3642615c3630b6a 0x3e8c61583db1f4e 0x1a2424185b51f42 0x36460a2837d0b06)) (q (w 0x2b0c7d1cd79152d 0x255c1b18b1d1f57 0x36461e985bb1b22 0x21ac7d6c7a1162d) (w 0x18f426a83db0bc6 0x216442d8f9f1856 0x183c294856908ee 0x24c449d893d1252))) (q (q (w 0x120c3448d91126e 0xf4c2c185bb0b6a 0x3e264728f889b23 0x36462a983d31b22) (w 0x33627d7c0a712b1 0x183c7034cd989f6 0x3ec47d48fae9f63 0x120c0dd81c319b2)) (q (w 0x3eba7d9cd851f4a 0xf9466c8c2b1f62 0x109420f832b07b6 0x3e9424186891f66) (w 0x30ae2c18d850b6a 0x3ebe09680e106e1 0x3eba6ebc3e51bad 0x3ec46a8847715c6)))) (q (q (w 0x30ac49e8ae38c1e 0x120c344837d028a 0x30ae2c18dd70b6a 0x2c747c78fab12ad) (w 0x16ec615893b06c6 0x25140538f889857 0x29e2a98d911856 0x1ae432b86d70ce9)) (q (w 0x1e8449189c51b5e 0x17842f1886b1a26 0x216c7cf863d09aa 0x183c7d8847710b2) (w 0x244c48c891f1216 0xf4c48e89271212 0x1857 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,12645524643845),(5,14942159955973048942596),(9,128657491853445),(13,128657491853459),(14,128657491853475),(15,1008895386771816544),(23,8560226109437932511365),(24,128657692844189),(41,99517077856296),(42,141301472034900),(43,69825297104947),(51,9740061028098951421956),(52,9740205143287027277828),(53,9740205152083120300036),(54,974901),(62,756688309946753156),(63,9076757450503478329478),(69,1040432130847695005),(70,995381289220677764),(72,4482927558662444386088048768786577),(79,14942214005766452543494),(83,23203914533627573896129539864143462898667782414389),(87,74355727132375418844422291),(88,125909249466537),(89,95668115996806),(104,628947897159993720095179522198),(105,9445876949318237659189),(107,105015240040582),(119,117658147291287),(138,954853841182064786),(142,382823562593116179),(150,10256632915856673923090),(151,10256777031044749778962),(152,10256777044239291965458),(159,140752589340726),(160,819742003801809042),(161,963857191877664914),(171,609132090343347264607361409177),(172,334876234910320238735584262538574024597638),(173,17181671629),(178,609132090306431249115688149142),(186,14698250387),(189,296760788041313187719861354584475723505797),(211,1148544911861424294),(213,139653010940059),(258,100617462063273),(260,14610253670086147768336),(293,1031425481885761709),(299,74357719596934553090203814),(309,10846928735012546469922),(310,10847144907794660253730),(311,10847144912193109418018),(312,1044961020786090148),(320,69822218392802867937411206),(321,819750800968704162),(322,1035923583082487970),(323,4827782995517860675093368573067426),(324,106115020169380),(326,35665710034617308832768041),(334,5571448186699267104838),(335,140753327890589),(339,819750801170038951),(340,486445391383273517),(368,8743972888462271741964),(371,737830399072475484677902450700),(372,486445391383437348),(373,990896383505834138),(374,116561655046169),(376,959382729979379844),(377,792729753295814796),(380,11611168925),(390,9076843046385531412643),(395,1076460377775333538),(397,48380659310599),(409,97318390186118),(413,7121298991500185804953),(450,34088551759894),(454,2576168112700570624422408457125954),(462,855785096552431766),(466,128657491853468),(478,1843373),(483,8707723487088370475148),(503,311984466277931287501548421126),(505,129205569732783),(509,9445602261084834889862),(525,11601829017109211777988228838293073516571255971846),(537,89070240825411),(542,887298196832829572),(543,109412279795844),(544,950348591616016516),(545,1022406185653944452),(550,3394597273064513806341),(555,11953868503918762827780),(556,11953940561512800755716),(557,1062976521022054601),(560,8560248627436069265541),(564,954875284611965060),(565,68916889258320926755881160),(566,116561655931012),(567,1026937276964839556),(570,179226167279687),(571,179227241021511),(572,179227241136199),(574,14362935495),(575,15436677319),(576,15436792007),(588,140203236565206),(590,71335072983981706570145956),(605,13466600604851732316226),(606,57430765657770610398552216),(607,923326993851793540),(610,893021),(611,8633945519092231610522),(612,986377388634980484),(613,1058434982672908420),(615,128657491853447),(618,436900846807654432),(624,663553996715348162935060037636),(629,1067478470241067140),(632,2498849),(634,1144042962843959422),(635,3837386664484639416328),(640,11611168831),(641,968378385771602073),(642,2089196),(643,42207978913407579235229093628992741542),(648,1513254010118275088),(651,9445795942809799860400),(652,7084279393766033358912),(658,1008921229187940496),(666,14942268070955837972498),(673,981902380739747986),(679,17614238565688349308204211445759606790),(681,345765270793848845972686028385771208843329),(690,292185285143130405016711774231),(698,609136625549169268745078964393),(700,999917878962077846),(703,5192928275965058066074050271379590),(719,1044962114592628775),(722,436889298781077529),(746,17181597867),(751,999920078253867165),(779,12913153249393756520478),(780,14462814860124271362078),(781,12913288357382577635358),(788,552187454142868246443391828125),(790,1008928926708973726),(791,1144037465621479582),(792,1144037465621446814),(793,1144036915530088606),(805,3579091736497542848537),(815,14499618279578013556770),(822,1053968771944571042),(833,70730720768154582065520804),(848,1071984270166769830),(850,8781690628810659405990),(861,571983915489817486131840819334),(876,828762948495548566),(893,571996610613078676613442543702),(895,1067479020399337635),(905,999920078253891741),(911,1648378493627318318),(912,1648386740300103726),(919,1148547113166889158),(920,9445881518899972260015),(921,9408884439714182324393),(922,1144045712696983726),(927,72241767348670681707782182),(941,8744810653112262303830),(943,954852191981740116),(952,237708063293524588112805756934),(992,69826371108926),(993,396363501016678453),(994,5213210687382430502809668093681798),(995,7563944285876190945425),(1006,7416374830838089588870),(1010,963886881912397913),(1011,14351864145614343290884),(1012,14352044320389790793794),(1013,14499438098204019703812),(1014,14647012050793696116740),(1015,117110136307736),(1016,14794586003383372529668),(1017,14794766178158820032578),(1018,14610172612439680614406),(1019,15089733908562725355524),(1020,15089787958356128956422),(1023,3350793),(1025,3219725),(1027,14351918195407746891782),(1028,14462598659850004201478),(1029,3187039),(1030,14794640053176776130566),(1031,3219773),(1032,1049448671051579432),(1034,3252503),(1036,3350807),(1038,3350811),(1041,7563944286425543966854),(1043,3219749),(1046,3252519),(1048,3350823),(1049,3219755),(1052,33551602663466231138893870),(1053,14905257468874591666192),(1054,3350833),(1056,3219781),(1059,11695532999000167858180),(1060,3350845),(1062,311984466314865308045613858822),(1063,3350847),(1064,89070240825351),(1066,3219805),(1067,3252549),(1069,3252551),(1070,3285319),(1071,3318087),(1073,1148544912062947462),(1074,1004372544080232510),(1075,14610298737421724516418),(1076,262472305979671137239970709570),(1077,14499618272979467206722),(1078,15053020595190753755202),(1083,3285359),(1084,237713202778018648455519535110),(1085,89070240825423),(1089,1107986675685179542),(1093,900808995714924616),(1095,774708206148550700),(1099,756693807639068712),(1100,1144003375592931454),(1103,1026909785281298532),(1104,89070912028804),(1105,1035916984536039526),(1109,963859390498111574),(1120,954852191243370580),(1122,126456052408487),(1124,14764769324),(1126,15705284821),(1128,810737003167514676),(1146,729666712316706840),(1149,990908472965627948),(1162,864780198695960640),(1165,12752167066),(1177,819744202422255670),(1180,121508249370678),(1191,423386199433338905),(1194,15772475565),(1204,76775423635187974798934142),(1207,109413689352324),(1216,1148524018590261382),(1219,1044961022799356073),(1227,609122116668419432823647240326),(1230,9445881513402145972425),(1237,74357387496987284068671666),(1238,140202028310685),(1239,1053962173800874068),(1240,8043735291420164317268),(1242,8597088067438211022912),(1244,986377389238960260),(1246,995415925581725828),(1248,531458844581601302),(1250,1026913084486623269),(1252,391847256133115929),(1254,1053962173263577112),(1262,999920078253908125),(1264,17114636508),(1266,990849099404951620),(1268,8560230603689764896913),(1270,140754535850110),(1272,990910679573217413),(1288,7416419876731041923208),(1289,8449599696438547857609),(1290,123159665344601),(1291,123159664853081),(1292,123159665246297),(1293,3468384250457521315862),(1294,3579064714899979952159),(1295,99516003549208),(1296,4058752127206357917737),(1297,52594619603403980974112900),(1298,69822255308815611099938950),(1299,140752589094936),(1300,193133457167108237248782532614),(1301,140200551514246),(1302,9445804950009054306449),(1303,8634071641874781896728),(1304,2150158270771006118228631549427716),(1305,144296506903552030783294527340900364894212),(1306,121501941145682),(1307,1153051262348714209),(1308,4026982453),(1309,9076798003793328914582),(1310,1582191373794258791636246970105860),(1311,1026915284316102803),(1312,3984965149814423920681),(1313,486445391383207977),(1314,1108009767845380243),(1315,8707655931444088512657),(1316,436884902144081945),(1317,1053968771273293926),(1318,1153061708849987767),(1319,1044961022799421613),(1320,8560320664682497769557),(1321,463904850171019305),(1322,9408852909017017884806),(1323,1153027620231028896),(1324,16577446042),(1325,454896551270432813),(1326,7416383846283950104721),(1327,270245118056177705),(1328,4058752127205888016406),(1329,104465551319197),(1330,193140408490553001469529890820),(1331,109963310735432),(1332,126457260343401),(1333,1013405584475758726),(1334,12349513892),(1335,9076798002144061595846),(1336,117661167190105),(1337,35667370430758769427669033),(1338,15839436957),(1339,3837319124235667931153),(1340,1004372544080232558),(1341,4685909894469522219040),(1342,8523395679382683590806),(1343,9076770979996407218326),(1344,571992890830938160),(1345,17181614237),(1346,74356833937021490886369432),(1347,2150158270771006118235229424582662),(1348,121510330458156),(1349,8449514108801221181593),(1350,833265447134036008),(1351,8412440461270913384512),(1352,7379512873936181411912),(1353,8449631219982644854916),(1354,9445746396616225005728),(1355,954858789118541908),(1356,8560302678878136615048),(1357,70126146975197199200444552),(1358,833258850064269364),(1359,58337054131054968682258568),(1360,69218419556783805007446152),(1361,17181745325),(1362,97318120980524),(1363,7121258459103539544200),(1364,140203102052525),(1365,631423775762676315617599103120),(1366,140203236532439),(1367,8707908161613006905520),(1368,47834460618777),(1369,5839167556),(1370,574473094970082794893887996036),(1371,2097325),(1372,125906430894243),(1373,101167217844387),(1374,4706083584322330994628697533776004),(1375,869292046204256390),(1376,486445391383535689),(1377,12282355885),(1378,7932955736791659724950),(1379,74355727132375418508853392),(1380,7010591510957722460310),(1381,1148553157259223190),(1382,106115691053190),(1383,3691421732),(1384,6174728277),(1385,574469467638996418572978274436),(1386,56631627382820),(1387,8560329705974398525606),(1388,9076626847213192241302),(1389,8707908163813708046537),(1390,8560320698775009566884),(1391,8523368657784919367830),(1392,17114259626),(1393,11601985129132079598266356545592302892957858775064),(1394,468429892288585764),(1395,70126220757662197494259848),(1396,17181548741),(1397,9408668240540568117401),(1398,1044958822568140969),(1399,1044961022799421609),(1400,101167217877155),(1401,1152974837229748256),(1402,9445804949459567378647),(1403,1062977070912282820),(1404,9408812373323179147414),(1405,963859391236481110),(1406,801729254693929094),(1407,4353854988144777797654),(1408,1153061707440644286),(1409,11946639423),(1410,1031425481348817032),(1411,1062946280693858467),(1412,609123930057148854766536884358),(1413,130305013612608),(1414,126458132635750),(1415,8560118009301034098824),(1416,1148524020670529670),(1417,9445746396615218036889),(1418,1153045213155139737),(1419,572024229395619902),(1420,499958389490360388),(1421,35738288791561),(1422,100617260621981),(1423,12282224797),(1424,571992890495377430),(1425,9445602261633785372806),(1426,140202833797310),(1427,1062977070777532579),(1428,1843420),(1429,824253850101874822),(1430,70126220906306276448059542),(1431,1153027618821636249),(1432,106115020169379),(1433,1744450650320982405170890815881220),(1434,140210792108072183817423701499176711929860),(1435,59380540940324),(1436,8523364151435908800665),(1437,106114751643782),(1438,8707921674610912297129),(1439,129208187396292),(1440,97318121750662),(1441,990912329042010308),(1442,9076811514592278274246),(1443,1108014716520554694),(1444,1153052362263036112),(1445,17181745372),(1446,8560320698775009304709),(1447,1040457422299799716),(1448,797232802361991302),(1449,1004400035360940166),(1450,106115020128409),(1451,995382389537726610),(1452,14832353435),(1453,1148544913740734662),(1454,12953510042),(1455,74357571977933870901641378),(1456,3800484178484351311913),(1457,64874877435911),(1458,1040457422434017446),(1459,129204227440780),(1460,83019033739289),(1461,8560320698774203957381),(1462,40134926082070),(1463,17248010336),(1464,3800421132488084480041),(1465,8707786537483153735837),(1466,65965048824849939653355528919397318662),(1467,9076653869361651851427),(1468,9445795929614049476777),(1469,869299194036486193),(1470,8707903660214080315556),(1471,9076599814069750538374),(1472,17047535735),(1473,396356902134743065),(1474,108308070072405),(1475,454916894853079113),(1476,3837377679278167588900),(1477,1153044106663624736),(1478,436895897461399574),(1479,574474001664461018863875989637),(1480,3579096243397449687062),(1481,7969961829224420925593),(1482,382836206641291283),(1483,8707908163813707718789),(1484,959376132909768850),(1485,1108009767576985747),(1486,139650124685438),(1487,129757876101284),(1488,2089189),(1489,1031430429688086697),(1490,125909249663177),(1491,50583374045209),(1492,74357461157846844609806505),(1493,923334692245373085),(1494,139650124464212),(1495,463926291520200749),(1496,292766964148150304),(1497,35667149065325185036001318),(1498,1148522920622030982),(1499,127008962683081),(1500,50583441154099),(1501,414379549934395428),(1502,55529028624425),(1503,1582191373794443236556237485244420),(1504,67626139844693),(1505,574474001664461016664517189785),(1506,83017289097254),(1507,869299743725060230),(1508,8707921676260649337003),(1509,31435650374687562276151304),(1510,122060489269402),(1511,531454996156563478),(1512,1802349),(1513,887259710033141842),(1514,70125113957525223174881433),(1515,4353710854812276760623),(1516,4353868500592994476102),(1517,905324691513983121),(1518,11073413173),(1519,127005204226211),(1520,8486321985120446619689),(1521,8707908163813707686021),(1522,131403183644834),(1523,1017931727380078770),(1524,4990007617582793082266803685818393),(1525,414379549934452789),(1526,9445804952208547651729),(1527,1053962173935091798),(1528,633902378211881596008505933958),(1529,9445795942809531424944),(1530,824253850907336857),(1531,4353827965997123420182),(1532,12752183450),(1533,981896881704902803),(1534,869290396399935622),(1535,129208187396260),(1536,129207985578148),(1537,71032730632416633300484259),(1538,65289927187904618030112904),(1539,5152341173534668555019712390946966),(1540,32989040255012),(1541,1153052362330144913),(1542,9445602261084029558918),(1543,1026915284315185189),(1544,8634058123377103831192),(1545,129204562976922),(1546,5571448186699267104850),(1547,1153027619761160345),(1548,8707642418996274503813),(1549,71335183677927803335671893),(1550,55528894382121),(1551,50583374045252),(1552,454896551404675113),(1553,9445881512850846253229),(1554,1153027620231053345),(1555,9445881510651823202480),(1556,531458844581601318),(1557,23203724960951690704375024141618214122469391310901),(1558,121510733267122),(1559,74357461333503174807838889),(1560,463904850171043881),(1561,53332488675413),(1562,1026915276597567525),(1563,8560081976655522889765),(1564,123155503587413),(1565,292185285143130409415026720791),(1566,8523395679932774949014),(1567,193137990638882247014325813254),(1568,9076838540037124382759),(1569,7969885235041178214486),(1570,292183169190877664491053064261),(1571,15504023748),(1572,14647012061241271173124),(1573,1153061708246114494),(1574,129205368406189),(1575,129205368447149),(1576,104465954168967),(1577,8191327264457341984921),(1578,855784546460819582),(1579,414377898519330841),(1580,9445881518899032973502),(1581,130306759041187),(1582,12752101539),(1583,1062976521021980836),(1584,9445746397716005183689),(1585,9445881507354093740233),(1586,17114505373),(1587,486445941139087396),(1588,486445941139071012),(1589,1031445275377049801),(1590,8449410519962276364451),(1591,31435797948646749693878342),(1592,9076870067985376362694),(1593,8818075149170713051174),(1594,3837386668332527419400),(1595,31435797948646749224091656),(1596,1112518865702125732),(1597,46731391868936),(1598,10293634499191645536262),(1599,35666780062882019718651929),(1600,8781695141208057897161),(1601,4353927054535982620710),(1602,8560302678878136598664),(1603,120409476751517),(1604,7416383839136856023180),(1605,120408536825988),(1606,1108014716319056050),(1607,67103352950441143751065734),(1608,130306759196736),(1609,1144024266716463193),(1610,12953501750),(1611,8264871011734195830873),(1612,8707655931444424056965),(1613,8449622213886928822429),(1614,12961311746505595449718763288266932230),(1615,57430765657768411845165206),(1616,7099155351487940967603626408411166),(1617,3286111874179291240596150509764612),(1618,117110874513472),(1619,9408902454662380519569),(1620,8486529194689072775209),(1621,1026943871617933408),(1622,3726571092053426774024),(1623,70126147164364328548991108),(1624,3837170490052855488520),(1625,1582191373794258791633498526580740),(1626,74357461333478982599090322),(1627,609138438938069845619039060134),(1628,1053962173263740972),(1629,1053962173263904832),(1630,274854729019061305799199555590),(1631,1053962173263806516),(1632,50583441154067),(1633,130307833151588),(1634,130307833151532),(1635,1802433),(1636,14623090145007869045209964046367006724),(1637,436897545118228497),(1638,2576128492272046993798200480104454),(1639,17181671533),(1640,17181671597),(1641,3726638666390681493540),(1642,4353895527687310065702),(1643,463926291654434857),(1644,30830265051100522454581254),(1645,2576128492272047016320048250077190),(1646,123314344747336099095494722),(1647,463926292661215268),(1648,100617462030500),(1649,1035932928931324066),(1650,1053962173263822902),(1651,1008892082800304153),(1652,8744225120831488237609),(1653,1067479020399394868),(1654,262470492148165809933201719312),(1655,119688341966159519812812806),(1656,688333048816540436867087261714),(1657,5905784839),(1658,40878588658345829868817308748528033828),(1659,53332421574741),(1660,1040457422836760776),(1661,869295894964731967),(1662,831925026319285443900576366608),(1663,1053962173263708200),(1664,69827176611919),(1665,572024230804463647),(1666,136127570000526976178834296865758493327364),(1667,25692736069540179337207812),(1668,688333048816540419273290604562),(1669,52232909946965),(1670,427890347474149401),(1671,292768063391211537),(1672,15952663001186538795149480332208685060),(1673,15369732269),(1674,1144035260087697452),(1675,17248010304),(1676,17247764559),(1677,797194311400996900),(1678,5906276419),(1679,105784551419032553904578590),(1680,2150173130585465974288087255728194),(1681,48384216547405),(1682,973052910733338980513516994626),(1683,97926681129459606987800580),(1684,53332220174368),(1685,9076599814069012185220),(1686,396339309344661509),(1687,17248010319),(1688,48384216539213),(1689,4353900032386247475235),(1690,3579091738698311180320),(1691,4686022498752112500783),(1692,99516675235864),(1693,468400752277372933),(1694,3911142141423361106002),(1695,396352504088174609),(1696,396351403972616217),(1697,53330542059545),(1698,106115154485412),(1699,486445941139087401),(1700,118479416146543790589607942),(1701,436884902009765913),(1702,15906078820),(1703,15905620012),(1704,51682885672982),(1705,130304208306228),(1706,121510330630208),(1707,3837125451857222836232),(1708,1417309),(1709,468400752277348360),(1710,71335072983983906331328644),(1711,1062975419295498403),(1712,980472087565787576298069237766),(1713,19607695129203419520865495694713159684),(1714,1053965472738410592),(1715,564532698138107373520033136656),(1716,17614096578917603432241712414689796112),(1717,1062976521022021796),(1718,100063477383175),(1719,50583441154115),(1720,53332488683599),(1721,125906229436460),(1722,31435318297265438485454873),(1723,123157450342496),(1724,905318643394617489),(1725,4686022498755132506159),(1726,396343706921345032),(1727,3837377679278167367685),(1728,1071984270166646947),(1729,1071983718397567139),(1730,571992890830872617),(1731,1053967671761666148),(1732,47152018080079915230937104),(1733,4989943235330579381097316714094628),(1734,1153061708850094302),(1735,292185285143085369019565654038),(1737,48518931464351934650942240337627774980),(1738,499956736397221924),(1739,99516675235924),(1740,436899747295649815),(1741,4501537032622733451283),(1742,481942341511651369),(1743,48384216432659),(1744,8523404677778193956936),(1745,1108009767845404819),(1746,4501537039771236974642),(1747,8523368657784315240595),(1748,819754648856576054),(1749,32644834507276465109377092),(1750,463904850170945558),(1751,572024230268117079),(1752,5192928282308154978802777253994566),(1753,572024229194113079),(1754,3837386668332997222408),(1755,9777152703221035737092),(1756,14499438109751106387972),(1757,887309743919513732),(1758,9076622342513851834518),(1759,572022031244574771),(1760,144296839210533645247139055109818902773766),(1761,101167217877161),(1762,172880392020404536237792513048343057285182),(1763,172883050740102098074403659647592524513352),(1764,4685936917165052977193),(1765,128654404575399),(1766,12751970451),(1767,55528894382085),(1768,212947450041573385342862540804),(1769,35893456212645044486814573693890527364),(1770,160627567726412864958653021312499385942020),(1771,572010483352567839),(1772,436884902009823263),(1773,125909249368228),(1774,609136625549371930727639359638),(1775,8671001134076987064454),(1776,8707908163813372436644),(1777,2097381),(1778,2048686797399068238337140848640004),(1779,436884902143983641),(1780,35667370430758769427931209),(1781,584377824689863854081204355237),(1782,7342335617775384059926),(1783,314472436869256958434007826454),(1784,3246847655897093898265),(1785,2150175607069896720337866078683142),(1786,1108014716453273778),(1787,33249297426088779860983830),(1788,6789163018732611969033),(1789,999917878962077719),(1790,14647012061240264540164),(1791,2576170576490284032236265043787782),(1792,990910679707459780),(1793,10256632927401948676119),(1794,4686004471159463534630),(1795,4353854988144777797702),(1796,193141617416327572405648146436),(1797,74356907868128918665347224),(1798,15839371461),(1799,4685909892270431715390),(1800,1908956),(1801,8523251546600273895577),(1802,7969822186295729070103),(1803,8375794705194437501081),(1804,6161744005855139651654),(1805,6420192104062886551686),(1806,21103644591356310488466182758950109190),(1807,11073454133),(1808,12961311729173830436795617726582358022),(1809,454910296507981865),(1810,3984965149811873849380),(1811,12961311753935351563887798119930314756),(1812,4685909891718998040612),(1813,8117553765421515694142),(1814,436884902009741329),(1815,436884902009708561),(1816,144295842289536806560234485352461299482630),(1817,571992890495377446),(1818,4685936901221664596009),(1819,35667112104275346490728470),(1820,77380661339775979484528808),(1821,950367829445247061),(1822,35667112131297494144983062),(1823,35667112131297494145056841),(1824,292185285143112391168226803750),(1825,436900846807162889),(1826,140754603008159),(1827,1148553160883445982),(1828,579421832369809290518511001762),(1829,15053110669932885622814),(1830,4538430518571532214294),(1831,923333042709495965),(1832,1108014716520554662),(1833,129208120172745),(1834,1679517),(1835,982954919004746136508650536964),(1836,3837377668281373466660),(1837,64382679299206617776881705),(1838,17114652862),(1839,8523251546600273944729),(1840,4353900032388126613551),(1841,65288746528717261757423752),(1842,2555776747748813120732280580546566),(1843,207996898847158477818741964804),(1844,17181802589),(1845,17180762205),(1846,968391031162069145),(1847,3984965149813753159748),(1848,55528894308371),(1849,1053968221517553861),(1850,3579064702802667421704),(1851,77077212341178725563400278),(1852,1012664271464551554390421651462),(1853,90716957892709),(1854,2150185509078721673959301611405318),(1855,8560118005452542083217),(1856,1108009767576944787),(1857,8265105231901643972648),(1858,7969822190145161576581),(1859,1040432681274597526),(1860,9445881518899301408958),(1861,982944340424173133789904551940),(1862,436889300391763993),(1863,70125113957525223174865041),(1864,7896071203610115440665),(1865,1144045712898310318),(1866,3726656680787848798233),(1867,4686022498754461417503),(1868,7951019038277249810684646955024390),(1869,1153061708849725615),(1870,140204242903215),(1871,1067448780742549666),(1872,1153027619828457648),(1873,1144037465621422271),(1874,544758907139085341769740632196),(1875,8634071641874782224448),(1876,11252991316006586122306),(1877,8449545644995675234437),(1878,1040457422232715464),(1879,1747441190741540880),(1880,2097245),(1881,125356473598052),(1882,9371761233896812986494),(1883,70126146975193350909526149),(1884,8449514110450958409861),(1885,572024229798092847),(1886,8560194582591139094664),(1887,70124486732196270763475077),(1888,3579091739248066830367),(1889,1107986675685277831),(1890,3726638666390681591849),(1891,9076626847213796245663),(1892,130857454854279),(1893,1053963821054664758),(1894,31435650374687562141933576),(1895,4353895527688249614374),(1896,3579082729848782200849),(1897,999917328065290387),(1898,531454995149824019),(1899,68614657803417266240544902),(1900,1107986675685253289),(1901,995351049496338505),(1902,17181794533),(1903,9408947490659057287334),(1904,819750800968704165),(1905,1107991623554752678),(1906,454911946580967497),(1907,1040457421293019305),(1908,1112518865903722660),(1909,9371761230047985303678),(1910,129204563058842),(1911,1035923583283822759),(1912,8560302670631463493768),(1913,14765531309),(1914,172883050577820533488189513070848226959364),(1915,119988322805682997972582406),(1916,54429986775078),(1917,9371972910221762240575),(1918,396361299577217041),(1919,2097387),(1920,1040457422232682653),(1921,1153043012856815670),(1922,17181663389),(1923,106115087179830),(1924,130307900031154),(1925,120409275383965),(1926,995386233062858777),(1927,13540261456164526620678),(1928,3579064689608527888401),(1929,572024230804963375),(1930,1933405),(1931,17181794524),(1932,55529364168749),(1933,990912325283455116),(1934,486445941139349577),(1935,59380406591561),(1936,9445881513402414268592),(1937,15771918490),(1938,9076838541688271585446),(1939,6789221573774105788470),(1940,116004651466837),(1941,17181712541),(1942,396343707391172625),(1943,31435650374687562276347921),(1944,2097357),(1945,9408947483511157735574),(1946,828762947891413055),(1947,35666558697448435058401305),(1948,1026937274548166740),(1949,92369178460297),(1950,8254881845),(1951,8032148669135369084971806485749766),(1952,828762946816958503),(1953,3246910701343672049672),(1954,17614096554156082120668578286408024070),(1955,140750910717996),(1956,8634071638575643074644),(1957,77379997166902488308359252),(1958,139652808818784),(1959,121510262734932),(1960,869290396399902854),(1961,140752925139046),(1962,1148549307223376006),(1963,77380661402817577167749254),(1964,5152341175046194764418373471543422),(1965,8707894651364685750405),(1966,123160135114848),(1967,17181712597),(1968,135255098540215),(1969,70730204146716229030150216),(1970,15369732140),(1971,125357748199465),(1972,77379554490086765215948960),(1973,117110203424822),(1974,6752269531134546804870),(1975,33551713343930673396203566),(1976,15504023621),(1977,1148553157191975062),(1978,8634085154323267493984),(1979,2089180),(1980,1058471821681655972),(1981,9445795942808658911377),(1982,15906586668),(1983,9445881510651353235601),(1984,89070979194964),(1985,2832529516448441515318831508827083672422391958),(1986,292763116193030185),(1987,7416415371481341698182),(1988,76774205960891637573861420),(1989,954858239295692884),(1990,1802413),(1991,35737685041193),(1992,995403825450491986),(1993,1053963823470583941),(1994,995348850271780896),(1995,1144000627283574868),(1996,295398328595100306134867934445824423469109),(1997,8032148663392491718352965956927494),(1998,1040457422232682669),(1999,539028372664811246963866858588042772848673),(2000,160149523957931628481617839697653057140317551210176536),(2001,524947331599683018931672653908),(2002,963835197349601287),(2003,7895778474032584220734),(2004,64684947764754142188478550),(2006,572015983058411582),(2007,84022558315729091737878551),(2008,38387748641263419956830278)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2480437,get4 s2480437 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2480437 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24746eb8ae3123d 0x5140538c2b124e 0x120c344858306fa 0x29e2a985bb0b6a) (w 0x1b6c1f28e030ed9 0x2b8e3d08daf162e 0x18f426a85e310d5 0x3e7c6c28cd89857)) (q (w 0x2b8c61581bb0386 0x2164430885b1032 0x14a47d88d5108ee 0x24ac4b989710c1e) (w 0x22d44b3896d12f6 0x120c2da85bb014e 0x160c1be81450aa6 0x202c68f40a78d12))) (q (q (w 0x7a2a9c1c7103e 0x1fa268fc015001a 0x1d8c3d087a31a46 0x154c0e387bf103e) (w 0x348c0728a308aa7 0x1e8c1b9821f041e 0x340c02b87630f42 0x154c0c8818b031a)) (q (w 0x26ec4f18145082e 0x347c14080b511ae 0xd8c1e9895b05f2 0x58c1d040e59242) (w 0x17845dd418b86c6 0xf1c10581870aa7 0x108c18e870b05f6 0x214072818b07b6)))) (q (q (q (w 0x158c09d81650502 0x160c49f879b0b7e 0xbe468f83630a8a 0x3e1c49083d312b6) (w 0x24844ad82f91a3e 0x396504897507a6 0xf940c8805706e1 0x11e442f882e82cb)) (q (w 0xa6424a826f84de 0xcac03180c51ab6 0x1af46c281650ee2 0x107c1ed818a8503) (w 0x4ec2da89d30502 0x278c1be81450ac6 0x160c4ba893f11ae 0xae410c82dc8317))) (q (q (w 0x236459583c912b6 0x2e420e83db06c6 0x5943b880b50656 0x361446b89e3028a) (w 0x20547d78bf682cb 0xcac1f28cef19b2 0x120c0b28425083e 0x5140c585bf13fa)) (q (w 0x278c3cd868906fa 0x24fc6c2854511ae 0x394490858312ea 0x40c49040e59412) (w 0x29c07289f502cb 0xa5412c8f24814f 0x1dec10c831f0ae2 0x203433086bd07ae))))) (q (q (q (q (w 0x7144108825101e 0x22f44cd8ec5134a 0x15c463840e58b06 0x63c3e087170ef6) (w 0x1e6c1b180e50c26 0x269433085450b7e 0x268c4cc89a91d8a 0x9bc14c40e58b06)) (q (w 0x30c0318f2f1ab6 0x158c35e80e5012a 0x1a241be85bf1332 0x2562a289a30b06) (w 0xc0708c1d08b1 0x20640968d231566 0x63442c88611082 0x14a47d88d5108ee))) (q (q (w 0x120c2da89a10c1e 0x1a241be8145012a 0x2564d189a90b06 0x1102072c6611e49) (w 0x394026827f01fe 0x19843bd853f0ae2 0x16fc072c79b06c6 0x259476289a50a8a)) (q (w 0x29c2c1892f1332 0x3c4c0cb83ea8317 0x30ac42787a1162e 0x354423b885910c2) (w 0x16d44d0860f1f62 0xdf404a818b0906 0x160c4ca899b0d12 0x268c4d4892f12ca)))) (q (q (q (w 0x12e438f4095814e 0x62e440889d0bd6 0x2540e2c103133d 0x2560538911014e) (w 0x3b142df80e51349 0x25942a285830906 0x30aa072c0a7125e 0x3ebc0c681971f5a)) (q (w 0x11dc42c88611032 0x26843078fb11aa2 0x51407289990b6a 0x26544cd868906fa) (w 0x268c4d489650b06 0x3c4a072c095014e 0x353c62f426f9e7a 0x88410c8445134a))) (q (q (w 0x143c14d84970416 0x30fa140c0c300c6 0x3934681426f84de 0x266c140826f031a) (w 0x9be35e860f117a 0xa063b28a5f1cb5 0x17aa1e3c76b06e1 0x21544068f130f46)) (q (w 0xfae7d78813102e 0xfac0cb8281162d 0x190428783c70ad6 0x183c137863d09aa) (w 0x16bc2dd89a11332 0xdf40a280e5133e 0x25942c188bd1336 0x29c4d189a9125e)))))) (q (q (q (q (q (w 0x2560538911012a 0xd8c4418ec302b1 0x2541d9827b0f36 0xe7c3bb8256812b) (w 0x2c5c3dd83db0e2e 0x29e307827b0f36 0x29c3b18c151105 0x39607f88d0814f)) (q (w 0x183c13d879b014d 0x40404a40a79342 0x9be08d8d5082b3 0xa0607a81051a55) (w 0xfae07a81051141 0x2541d685719d0e 0x183c6a8409582b2 0x207e48e891f02b3))) (q (q (w 0x245204ac1550129 0x95a412c0f5020a 0x1cf437542578632 0x213e37e87a90cfe) (w 0xe9c1e4830f0509 0xf4c192841c90bf 0x3076486890b14bf 0x247448b8ec51245)) (q (w 0xccc17d4c5f921a 0x28ec0bb4c718e22 0x8041e44a3b8356 0x1c446af4d1f874e) (w 0xafc51d83ce9ab7 0x347c1ed8405183a 0x1d1c06e4a3b8f3a 0x2d643d587ad0e92)))) (q (q (q (w 0xf3c059816102fa 0xe8418a8ec3163a 0x3bbc3ce81570746 0xe8c04a83a1062a) (w 0x28ea0abc79d02c6 0xa140ab89090032 0x1e741d183a1062a 0x58c04a85b508fe)) (q (w 0x1b2c340415786c6 0x3e3c4ab41618e06 0x1d1e3848cbe82fb 0x1d264b98a5f12b1) (w 0x33b23eec0490fb9 0x108c26a86410656 0x234452f888e9477 0xf22676c0f301fe))) (q (q (w 0x3646201839d061e 0x348c451871d150d 0x6ec0e180f301fe 0x1e8c02384fb1476) (w 0x3e8c3e087630f42 0x3ea43078b171c1e 0xe741ed8fa719da 0x160c0b18d91050a)) (q (w 0x55c2df8483012a 0x70c4064ced963a 0x375c3e0841f0e3a 0x393619484249c07) (w 0x205c40a8f3f1c05 0x380e1e98dd71f5e 0x2cac00a800d112d 0x15ac70189291af2))))) (q (q (q (q (w 0x24ec49e85290c1e 0x250c4958937115a 0x160c1be814519da 0x33b60ab85bf012a) (w 0x37fa72dc17d12e1 0x3e844bc4f259a46 0x70c7928d850e3a 0x13ec3e08a3b0376)) (q (w 0x183c29487a10f46 0x3e9c3a48b171c1e 0x395400e4f3d9f4a 0xf2c1e481730592) (w 0x3e1e79e8e5a9e7f 0x183c2948e030ad5 0x22b449d893d1252 0x3e1c4a1892b126e))) (q (q (w 0x33b417c8f3f07b6 0x2542c1837d028a 0x33b60ab85bf0906 0x3e1e0dd81c31e49) (w 0x28ec19184731071 0x3e7e27d842309aa 0x33b27d0c1730039 0x380c4854ced8206)) (q (w 0x13ec4868fa3924a 0x183c7d28fb11aa2 0x3e7a7d4c91d123e 0x1e843d1871d1f0e) (w 0x14a43078b170f82 0x2b427c3c4fb086e 0xdf47d4891f1ab2 0x15ba7d4c583123a)))) (q (q (q (w 0x245a7d5c043008e 0x3ece4928fad88e6 0xf1c2b44fb59c1e 0x249448b84731f32) (w 0x247c48685830c1e 0x5147d485450b76 0xd8c6768157012a 0x33b668f885e82af)) (q (w 0x3e664a28a5f07b6 0x198c3bd8e3b1eb1 0x17842f9860309ea 0x1e747cc89611a2a) (w 0x27647628363141a 0x2542d785b513f6 0x160c0ab897b128a 0x70c13083ee9a2b))) (q (q (w 0x8645d882950376 0x1acc1e9832514be 0xdf447189ef1f12 0x25450781030b7e) (w 0x55c4bd8d15128a 0x217a0abc157124e 0x297c1ed885f9e7e 0x58c1d14d15927e)) (q (w 0x38ee56182f9050a 0x34544ad4f598f3a 0xd8c4ba879d1eb2 0x3d6605e87709a2b) (w 0x2ec46c283e50536 0xf4c1928a5f0432 0x40c6bc85be9f13 0x34547c4895b1656))))))) (q (q (q (q (q (q (w 0x236446b89e3028a 0x25d449f8a070d66 0x2540ab89211412 0x34562f98f9282af) (w 0x1eb20abc15502ad 0x8642a98f938e06 0x24bc4b285830aa7 0x38ea7ccc5af133e)) (q (w 0x252c09d879d06c6 0x266476289a51f32 0x160c2d785b5133e 0x37f271dc92f12ca) (w 0x367456a886708aa 0x266c10c8f93134a 0x178435988bd132a 0x37f64d185e30bca))) (q (q (w 0x17846fe8f8d1295 0x71449789a715a2 0x259404a8e3b1342 0x55e0ab891102ae) (w 0x255a71dcdff0ed9 0x183c2b44f999f16 0x3ea621b8439136e 0x3eba7dbce430535)) (q (w 0x105c31e4fb9902a 0x107c19587709f77 0x31461f4fbd883a 0x3f0608d8afe9f7f) (w 0x3bba42fc36310bd 0xf241cf8eef861e 0x338c1d04fc386c6 0x3592671c3631106)))) (q (q (q (w 0x3f1679886f90be6 0x7e41bd4fc78f56 0x36f41d08315050a 0x247c1d6835b0276) (w 0x1e7448f4fc98202 0x3f260808fc91f97 0x22847c381f91e69 0xdec07a8105124a)) (q (w 0x46c08083ad06b6 0x3ec47d28d511e6b 0x160c7e485630c1e 0x247a7e4c157012a) (w 0x16bc48e4fcd8202 0x3f46084891c9f9f 0x18dc20f4fd38202 0x55c7e48fd29fab))) (q (q (w 0x3f5e2398fb09f93 0x3f267e4805302ad 0x55c7ecc1011241 0x4044884fc99f92) (w 0x3f267e481571fb7 0x55e7e48b9d02ad 0x13242c084050c5d 0xe841d182730882)) (q (w 0x3fc1b1879d1d86 0x11fc1d98fc981e6 0x3f762a285bf0276 0x1ef475d87191999) (w 0x1d8c43285809fbf 0x3e4c4914fe18a4e 0x152c2a685e10896 0x3f8e23f89171fc2))))) (q (q (q (q (w 0x1e742c183a107b6 0x3f741d985bf0276 0xd8c2a2809502ae 0x2dfe7618b7e9fbb) (w 0x1e8c38e8ea90659 0x108c26a8e030f42 0x24642b587bf0f82 0x183c48689131152)) (q (w 0x11143688ebc9d53 0x247c20280b31566 0xe8c139831516fe 0x1ec1d98ec30742) (w 0xe7218ac5b50902 0xc525bfcc511eda 0x3f740ab809506c6 0x15ac701888e862b))) (q (q (w 0x14a431e85e11f1a 0x232c45588d10c1e 0x540068017007e 0x3af61be86d90166) (w 0xdcc10586d10565 0x2f6c0594f6d80ae 0x23447f3c0171fcb 0x5fc7c64f6d9eda)) (q (w 0x132c1e483cb1b96 0x1dcc026839904e6 0x183c7f388aa8733 0x1b6458f83991eda) (w 0x3fc07983150b6a 0x55c1d98fdd00f6 0x373407f83989edb 0x3db41ed83b3073a)))) (q (q (q (w 0x108a18ac31502ae 0x19047548399818e 0x3c927b6c5290c1e 0x24643df87c10e3a) (w 0x6ec0e189131152 0x3db6294860f1eda 0x15ac31e8d591f45 0x14a430788a91232)) (q (w 0x15aa7d1c91f121a 0xdc440a8355025a 0x2434454891919de 0xf947d181c3082e) (w 0x249430785291eda 0xdf40a28315123e 0x16d414580950b06 0x22aa18ac1571fba))) (q (q (w 0x322458782b7006a 0xd603d86d11682 0x3b640594f6d9aa2 0x2ca7b6c3b31eda) (w 0x183c1d98ed9006a 0x56450040359eda 0xc560aa83149edb 0x9cc56484051fc9)) (q (w 0x386a7f2c6d91fbb 0x2b643af4fe78392 0x3fa61d9879d0b5e 0x55c7f481030b7d) (w 0x3aa448f4fe9862a 0x242a754c7bf0ec6 0xf4c7f5c7ad0e16 0x39027f6c05706e2)))))) (q (q (q (q (q (w 0x22ac12c84730d62 0xf6c564839d1116 0x3dc2ad81071fda 0x16fc2c1890d0766) (w 0xc540ab8fe91f9e 0x3fbc58689f89fdf 0x247a586c315012a 0x2c347f4860f1f9e)) (q (w 0x9cc5ed4b0d862a 0x1b6458f8a970ebe 0x2c342dd891d0766 0x15ba18ac31502ae) (w 0xc52586c91f1f66 0x1c646d7431582aa 0x146607f85189f9f 0x24441d9879d15b2))) (q (q (w 0x1c0c3a84fe982ae 0x2cc52e8abd0a42 0x1b4407f8b1f1682 0xecc3e087170db2) (w 0x146252ec07b117e 0x16fc52e83db1592 0x55c1d985451fd2 0x71618a81c5062a)) (q (w 0x1d9c3df8f410d29 0x244255ec5690ec6 0x26820e2c315038a 0x38f44cc4f419aa2) (w 0x26847a0899f0b76 0x160c0e2811b0276 0x71618a8095134e 0x110471ec0ff1221)))) (q (q (q (w 0x2b6423f85811da6 0x26843ce813b0b6a 0x22fc0e286070c1e 0x55c1d98095062a) (w 0xc5655d83ea838b 0x7140ab81010766 0x8cc12188aa838b 0x8cc12188c087d7)) (q (w 0x3fc079801e9da7 0x2b647f4c9211e83 0x9aa7f7c3b30f3a 0xe727f8c7eb1056) (w 0x38661ed87b91c32 0x3f727f9c1650b7d 0x3f761d986d911b2 0x3fa67f78ff31fd2))) (q (q (w 0x1dc450286551cc1 0x107418e80c31d72 0x398646b89e3083e 0x3fc27f7cb411d71) (w 0x1db4349835306aa 0x1edc7f78a050caa 0x8473083e30f72 0x236446b89bb0516)) (q (w 0x30c19087709cc3 0xf227f7c41f083a 0x2d041564ff383f6 0x3fbc1ed8ff31feb) (w 0x7c1398bf512b6 0xecc1be81451cc2 0x268c46c88d713c6 0x5547f44e6186c6))))) (q (q (q (q (w 0x7a0e2c1c502ae 0x3f244934fe9820a 0x16d423f813b0766 0xbc2908b089f93) (w 0xad415b8397072a 0x4dc03d83b31682 0x1b445a082b4805f 0xcc419e80b2872b)) (q (w 0x2262584c231055a 0x55407f80f31fca 0xecc2a285bf124e 0x2540ab8fc911ca) (w 0x3e5c4934095838a 0x25ea04ac1c5012a 0xf4c5d84157973a 0xc9410c8292838b))) (q (q (w 0x19543558694973b 0x1de44b78b929763 0x34d63058d3492df 0xcac20a8fb919dd) (w 0xe643204f9787ca 0x219c42b8d268733 0x87c34787bb0f42 0x183c14d82990442)) (q (w 0x1794359847309f6 0x3f3c5434d278bc6 0x178c6938e431e4a 0xf8c5688f970bca) (w 0x3ea42948f8707ca 0x183c6a88fab0ac6 0x33b2693cfb109f6 0x21942bd4ced86c6)))) (q (q (q (w 0x3e4a432c5270ec6 0x152c6078f258bc2 0x3e5e3b2876306e6 0x3f7c2bd85271a45) (w 0x3e5c7dcc7bf0c0e 0x2cc17c80b51162 0x297c068804f087e 0x217c1ed84050806)) (q (w 0x1e742cc8d1d0d12 0x3f261ed874890bf 0x217c57d82f91e7e 0x54c04a80ff01e6) (w 0xeb42cc8d2706c6 0x271242fc14506fa 0x15c2e983731a26 0x3b42bd86070c5e))) (q (q (w 0x148406e80330232 0x34402780b30666 0x10142018c1d1fc6 0x16642a2868907b6) (w 0x247c3ce8ced0f3a 0xdf40a28d2710be 0x57c0a98689012a 0x57e1d6859902ba)) (q (w 0x1e8434a8d231b81 0x3ee468e87610ec6 0x108c23881bb0386 0x3cfc58e83db01a2) (w 0xd8c2cc8cf71a3a 0x3cf242fc79d0d66 0x217c1ed89731fae 0xbe44a383251e7e)))))))) (q (q (q (q (q (q (q (w 0x51407f80f311a2 0x54c344809506fa 0x25b445a83630b32 0xeb40af890d075a) (w 0x1efc7ea8bea82bf 0x24a47cb83db07a6 0x225c17c8f3f10bf 0x24ac48480ff01e6)) (q (w 0xeb42cc836302be 0x8646fe8bba82bf 0x3cc48a82f91296 0x16646e0c91101fe) (w 0xeb40af8965125e 0x37f62c7891e82bf 0x40c3af82f902f9 0xafc0d583ce82fb))) (q (q (w 0x3dc29b88a10af6 0xf4c485891d020e 0x3ee646687ac9e7b 0x242c29b8711191a) (w 0xdd410c891d138a 0x32361b1879d1e7a 0xf6c2028b591fd9 0x228415f8c5d079e)) (q (w 0x242c48e810701ee 0xd8c48f83d30c1e 0x14044504f3d82fa 0x247c08380f7162e) (w 0x1d9410c890b123a 0x323479e837106ea 0x2540a9850182fa 0x31c3204c8d82be)))) (q (q (q (w 0x3f5608189089f9f 0x57c6468fd79276 0x25c4081890c991b 0x32360af83ad191a) (w 0x267a26dc4db1ccd 0x57c6468e67994a 0x32367e9897082bf 0x2cc3ee837b1ba5)) (q (w 0x4413e81f9080a 0x220c1d0847f0032 0x4ec6038ec319c6 0x25626e9c3630f3a) (w 0x247c57d82f91f1e 0x24a27e9c1451a4e 0x2bfc44b8e0305f2 0x24f407f80f30c1e))) (q (q (w 0x5147e989371212 0x3cfc4684e039f4a 0x24341ed80ff01e6 0x25cc4958fb11f0e) (w 0xd8c1be8fa51c06 0x1a240af8dd3142a 0x3cd47d84e03812a 0x3e9448f860f15fe)) (q (w 0x40448481010d12 0x57c6e98a151c06 0x24726e9c0950d12 0x374c646893b02fa) (w 0x117c365849e82fb 0x34ac101877a991b 0x4ec29b88831d86 0x24326e9c3630f3a))))) (q (q (q (q (w 0xf1c60a4e039e7a 0x163c307890d0a02 0x247c2a280951c06 0x41c07b815f1ba6) (w 0x24240be81090206 0x24420bec17d0206 0x2cc3ee816703a6 0x338c1d0827d080a)) (q (w 0x22fc34483631106 0x301c23f813b0f3a 0x1a2404a879d0276 0x37020afc17d02be) (w 0x3f6c4b28e670b1e 0x5f4497815f1342 0x3d0417c895a82bf 0x5144908f8902fb))) (q (q (w 0x9f635988d713c6 0x9f41e3cfd912e9 0x57e0af89a3127e 0x24742cc8f9d18bd) (w 0x140675183ca84fb 0xd8c59c8c3d0356 0x2d45954b398276 0xf3c5448f8c982b)) (q (w 0x2b8e5718c2a98bf 0x31162948c45183d 0x338e4bc8a5f12bd 0x149c51aca351f25) (w 0x181c762857b12ba 0x3e5c52f87bf12a2 0x3e4c4bb4dc18b32 0x15342a5844b0bc2)))) (q (q (q (w 0x37044b588651c07 0x3cfc1ed8ce31672 0x2c74068843f05f2 0x57c04a80ff01e6) (w 0x16641b1813b0f3a 0x2ce413e890a90cb 0x38841ba4dc187a6 0x361471783711bae)) (q (w 0x22a448c8dc11c43 0x2194492890d012a 0x21960af85991a3a 0x24743af82f91cb5) (w 0x19a4492486590ca 0x14dc4b7843f0ef6 0x40c08380f714fe 0x2543ce813b10ca))) (q (q (w 0xf6c79f486582be 0xd8c45182f919c6 0xbe47e48e129b83 0xa6a733c36315f6) (w 0x38a41ba8ef5082a 0x88435c8ec51afe 0xf6c52f4e298a52 0x227c17c895d1c26)) (q (w 0x3fc1b181451c52 0x1c5c3e04ea381e6 0x19a413f83db0d4e 0x3e4c75188d11c26) (w 0x3ec42a584710bc2 0x1e6c50a83630a52 0x3cc6e08e670c1e 0x22c3af4e6781fe)))))) (q (q (q (q (q (w 0x3cc6e08e671cb6 0x311c491475f81fe 0x2acc222890d1c52 0x24744928a15123e) (w 0x21940af81450ebe 0x14e40bb8c5e8ebf 0x10143bd8c1d14be 0x2284709866907b6)) (q (w 0x3dc083810306c6 0x243408189250f36 0x1d7e0af875f0206 0x4ec6038e87087d) (w 0x46c2b848658f36 0x4244928865103e 0xeb407a8101020a 0x15c60af80950ebe))) (q (q (w 0x225c17c885f1c25 0x242407f80f306c6 0x24ac0af89430b32 0x14c2b88fd70ae2) (w 0x17742a140538ae2 0x252c2a989a48ae3 0x266421f808b1d8a 0x2ce406880ff01e6)) (q (w 0x2594497879b0276 0x3461b18b1d0b32 0x22c1ed8f97162d 0x3fc07989151c26) (w 0x269c04a80d11342 0x14c4b2859902be 0x346029891106c6 0x267a2a9ce430531)))) (q (q (q (w 0x15aa068c05301a2 0x3294068475f832e 0x41421f40d180a6 0x3a9a42fc0f5103f) (w 0x3f6c06848658be2 0x3e244ad405380a6 0x3d044e9808b0d7a 0x235c49081451672)) (q (w 0x268c49f897513c6 0x1dec2f985428117 0xf6c3308f931b9a 0x278c7c48a5f1956) (w 0x24844d1893f11ae 0x24841b1808b02fa 0x2544ba879b028a 0x594029815f140e))) (q (q (w 0x14e0298fd900a6 0xd8c17c8ec31a55 0x34609d8c068117 0x2ca0afc521094d) (w 0x149c2b441658806 0xa7614e8abc9673 0x2af648e8fb31f61 0x1bf467583d31971)) (q (w 0x1eac79887a90be6 0x91c0998d2a980f 0x74c58782b702ce 0x2c740598b4100ea) (w 0xecc1b18ed91d86 0x317e04a80530d9a 0x393c138806f08d1 0x9c612086cd160a))))) (q (q (q (q (w 0x2c1635884730539 0x282c4ea860f0b1e 0x11fc0688c5f13fe 0x317e02983b3012a) (w 0x3706025804d1105 0x1b3c54d80ff15a5 0x384e1d9807b01e6 0x34456c80ff087d)) (q (w 0xd2714c3b30276 0x40c0b389f70236 0x3b6458e80b303a6 0x3cc7098e2906c6) (w 0x370404a8c5f00f6 0x3ed201ac0530766 0x2c3408d83a107b6 0xecc1b1860f1432))) (q (q (w 0x11fc0688b0d923e 0x317e02983b3012a 0x46433e80ed0ef5 0x36475c82b70952) (w 0xd8c2818ac701ae 0xecc03d813b02ce 0x2d4c75c44a98d9e 0x1de44b782770af6)) (q (w 0x4ec0b383a1073a 0x374a33ec3b300f6 0x35c2548eb901ee 0x4ec0b38dc10cfa) (w 0x25449183b300f6 0x59c06c8ac681af 0x118c5698dbb0266 0x1b3c54d84a7094a)))) (q (q (q (w 0x248c06cc07b0766 0xd462f80d70902 0x14c1d98dc1012a 0x112c1138b88806b) (w 0x28044f989590d62 0x183c6f740d793a2 0x34ac5bb83db01ae 0x59c07f811b0116)) (q (w 0x2cc03a81d301e6 0xecc1b18ed9163a 0x183c14e408b8fca 0x12a635580d788e6) (w 0x22c4bc896b12e6 0x2562045c3b30fca 0x12a233eca01175e 0x25e44b589731432))) (q (q (w 0x3704081808a96a7 0xd404a847f01a2 0x34458680530766 0x14c1d9809508fe) (w 0x3fc3688ab48117 0x40c240807b0cde 0xd404a80f31c52 0x2492586c0530116)) (q (w 0xd406884711762 0x4ec04a888304b2 0xd602983b3161a 0x6d405a83db1d51) (w 0x5140b38ac70742 0xd8c08d8baf86fa 0x249450a891d1aa2 0x2b4a5d8c91f0c1e))))))) (q (q (q (q (q (q (w 0x2d040178c5f961e 0x2ebc07b81370da2 0xa2c48f860f06c6 0x24946fe807b0766) (w 0xd45d88dc10902 0xecc045807b161a 0xbe04a80530516 0x1b345f18a9b1155)) (q (w 0x17cc3018bef0dfa 0x386a01ac9ff1f26 0x1dcc58e81671b22 0x15bc23989ce8117) (w 0x3af454b4b0d9aa2 0x1dcc0a28b1d1b22 0x59c0e981b50f3a 0x2ebe02983b3012a))) (q (q (w 0xd43078b0d0236 0x1dbc02983b301e6 0x1b625d8c79d1432 0x2c7405986d982a2) (w 0x1d402487730766 0x2ec60298bb11b23 0x275c3078f251889 0x2ec44fc8a0b1402)) (q (w 0x35a5d8c02f0f3a 0x40c5d840d78d62 0x2f8c54d8ad29763 0x35444fb86cf0e06) (w 0x1dbc5d7811b0096 0x14c1d9807b01e6 0x1e7450a860f012a 0x2a6c23188a29ba7)))) (q (q (q (w 0x37be50586cf094a 0x1e743b78dd30069 0xecc03d80f30206 0x1ec0798def00a6) (w 0x14c1d980951762 0xd6017879d0902 0x19f45d8c2f915f5 0x2d4c4e889f30896)) (q (w 0x19f63ce80530766 0x2c3408d8d91175d 0x1f94029867d0c1e 0x112c559467d8f3a) (w 0x2804586c9d71567 0x1e7433e8b5393f2 0x12c1cd83948cfb 0x1dcc1d98baf163a))) (q (q (w 0x1e7450a805300f6 0x238404543958cfa 0xe544fc8f6d0236 0x19f403d83b3012a) (w 0x40c01a879d00a6 0x285455e4035805e 0x3e8c48e408b923e 0x22840998167036a)) (q (w 0x1b3c2528a9b08c6 0x2854491808b00f6 0xecc04a837d028a 0xbc3ce848100a6) (w 0x1ac414e4395806a 0x183c1cdc9171f66 0x286449283b31f96 0x1b3c252467d8f3a))))) (q (q (q (q (w 0x1ec4918a1988be 0x14c04a83950cfa 0xd4017879d0902 0x19f603d8a18872b) (w 0x5147d18e151aa1 0x247c307809506fa 0x14c1d9808b00f6 0xbc3ce8a15006a)) (q (w 0xba045c035123a 0x3fb250cc0351f96 0x2b2431e83db0bc2 0x41c0b388a1036a) (w 0x2af603d83b301ee 0x1b445a0846118bd 0x2af40258133026e 0xa74239891700f6))) (q (q (w 0x183c2c783b30d56 0x28644868481124a 0x1e7402980950116 0xbe1ca8035005e) (w 0x227a01ac0f31c51 0x4ec7c1408b81e6 0xa7613d879b0766 0xd8c4cb8ec70d75)) (q (w 0x370413d879b0766 0x14c01783b30f36 0x95e3348256805f 0x1e6c3618cb515cd) (w 0xd4488439584f6 0x297235dc0950f3a 0x74c0e48b7f07b6 0x2c144cc807b02ce)))) (q (q (q (w 0x3f041d9860f0b1e 0x183c2c78103133e 0x269c35d89a11222 0x289235dc053012a) (w 0x163c0534a19826e 0xbc35d829d1342 0xbe02983b3012a 0x2852053c0f71731)) (q (w 0x1e7401a46bb8206 0x46c7ee8f40806b 0xecc5828aff13a6 0x7240b28ac894bb) (w 0xecc0b38f4103a6 0x9c44ad416591b2 0x7264ba89a307a6 0x3ebc06288150411))) (q (q (w 0x112c50281c9083e 0x5940288493092a 0x11cc2b6811b1c32 0xdf40a289d30d62) (w 0x297430a85290766 0xbc4d1897513ea 0x5f20e4c09500a6 0x3cc730420987a6)) (q (w 0x1aac03d8165026e 0x9c47098a0484e3 0x297430a81c90412 0x268c46c89f50a52) (w 0xbc4fe8a0712ea 0x40c04a8053006a 0x14c04a80350d76 0x7a0e4c02f1242)))))) (q (q (q (q (q (w 0x1e6c74383a306ce 0x2cc12b8b768413 0x8240998137003e 0x23641d9806f00ea) (w 0x592104c27b0f36 0x248446c83b31432 0xbc0e4829d0412 0x2752017c053012a)) (q (w 0x35e3f289ff01ae 0xab41058cdf1da5 0x9645d9416584b2 0x2d040b241c99b7a) (w 0x3d40e481371d9e 0x3f3408089170766 0x1b3435483b301ae 0x59658689f881af))) (q (q (w 0x1b3406b8b531415 0x4dc5638e6281af 0x7261d98b410692 0x228c44f84a91115) (w 0x2c3c121824507d6 0xd6c06b81c9056e 0xbc3f283b301ea 0xecc23f80d11b82)) (q (w 0x3fa206bc09500a6 0x11cc5fb811b15b2 0x27d44e989fd142a 0x3d406880d7140e) (w 0x25402983b3005e 0x1e747e640d788fe 0x1b340828cae8413 0x4041cd4257848a)))) (q (q (q (w 0x1f941d982718c1e 0xa740b28a0a853b 0x1e743b7820904ae 0x14c01780d71fb2) (w 0x34456c881e81af 0xada0b2c3b30276 0x1b440e48ab50486 0x120406c835b0766)) (q (w 0xbc07a8dc102ca 0x35c04a80530766 0x118c026843c81b3 0x2ad41d98a8b1536) (w 0x1b440b2c0f5094a 0x3643ce8481020a 0x254029802f01ae 0x37047638a2481af))) (q (q (w 0x42406b879b04f6 0xbc1ad80530766 0x366122837a81af 0x2b620e4c35b0766) (w 0x1bc1d988ab02a2 0xecc5828a6682a3 0x265a104c60f0fca 0xecc10488a304e6)) (q (w 0x1bc024815106b6 0x31da0a8c07b00ea 0x281450a86ab08e6 0x281c4fa89d313fa) (w 0xbc0e481510413 0x1ec23f80d100a2 0x25402983b301ae 0x95a068c02f01ea))))) (q (q (q (q (w 0x228a0a8c76f00f6 0x1f947e682711576 0x1440a882090766 0x3d43ce807b00de) (w 0x14c06b802f01a2 0x1e6c13d899681a3 0x12403a810901a2 0xd6c02983b301ae)) (q (w 0x3cc44c402f805e 0x258417c805381fe 0x25147c7892701a3 0xbc0ab802f1352) (w 0xf4c78c8a0c81af 0x22645fa89611f26 0x3cc61985e101fe 0x282449380351406))) (q (q (w 0xbc04a80d71352 0xbc4fd802f02ae 0xbe01789270206 0xd6406832b1a75) (w 0x4bc40988171b72 0x13fc38e84370c26 0x1a541ac80570086 0x294c6d68a211df2)) (q (w 0x8ec44b409584c6 0x29a404a40d7849e 0x5464c1893507c2 0x55e35983e10129) (w 0x5442da898b127a 0x3e1c4c44151828a 0x3eac707805714a6 0x1a3c3e041c98c1e)))) (q (q (q (w 0x1d941c38fb10413 0x24b449d83e11b66 0x1ed434942578c1e 0x97c41c42718eda) (w 0x17943e08387053b 0xe6e3b287a10f46 0x108c6ca832b1011 0x179431b87bd10d6)) (q (w 0x19dc5c387610cae 0xe8e309860b0896 0xfae4ae844b12a1 0xe8c33b87611b65) (w 0x254c4a6895107d6 0xe8e7b3895d1162 0x12a66b78cc10fd5 0xf6442288770e3d))) (q (q (w 0x1aee22a86768c2b 0x1e846b684ff1979 0x1f966d980570f82 0x371442c85e510d5) (w 0x13ec23b87a10f46 0x158c7d38fb1162e 0x70c40c8ae2903f 0x11dc66c885910c2)) (q (w 0x9b243bcaff1f62 0x219c3de8307105a 0x1d8432b86591df2 0x2e1c33b84dd0bc6) (w 0x1ef232cc44b0cf6 0x178c3b08ef9053a 0x36745c386770bca 0x1c7a4e9c44b043a))))))))) (q (q (q (q (q (q (q (q (w 0x1f043d0838704be 0x27f63078b1700ae 0x1faa50cc0c31f9d 0x4bc4098817006a) (w 0xd5c1ac81990e3a 0x294c6e48dad1442 0x1dea01ac3e104c6 0x3be461d4a5d86ba)) (q (w 0x98c3598dc91b5a 0x17847b88c1e94cf 0x7e418b4a8b9f26 0x2e5a18bc6a30d3a) (w 0x213c37584690e7a 0x395476586630586 0x1c0c7c989491546 0x260c762898f14be))) (q (q (w 0x4ba55ac9631312 0x1fd425488150006 0x2af67688d991012 0x344c12f825b0bc2) (w 0x275c67189c11852 0x25446f89eb12f2 0x282a573c14515c7 0x2544bc89d71d8a)) (q (w 0x158c0a28ae715ff 0xbc2c18ab50b7e 0x2544fc4ae794d2 0x158c55a8a6915ce) (w 0x160c01781450b7e 0x5460a88a00812b 0x152255ac1c9103d 0x337431d8ae789a6)))) (q (q (q (w 0x2c360e187f91bfe 0x54455a81c913f1 0xbc04a84830b6a 0x3e744c740958b06) (w 0x260c52f8ec51292 0x3c0404a415192c6 0x25744aa8d8696a7 0x384472a85f31d8a)) (q (w 0xe8e60783a296ff 0x1eb42f98ec51b0d 0xe8c72a8e510e16 0x297c614825916fe) (w 0x251c6ac8b868747 0xe8c4b3897713a6 0x1e643448b530747 0x160c04a81510b7e))) (q (q (w 0x2ef44ea4b53805e 0x2d4c4b58f0116ff 0xbc2c1809502a2 0x5447808f6682a3) (w 0x297c7cc4151812a 0x1bea0a8c15112e2 0x19843888f9308b6 0x1bec5de89fe8df7)) (q (w 0x207c4b9898b0e92 0x1bee2418689005e 0x1f923a4c5b50b06 0x28ec12f8b538386) (w 0x1e843d18c29143a 0x276c4f9860f1b66 0x1d244c489711366 0x1a240a884830b6a))))) (q (q (q (q (w 0x2562c1802f012a 0x252a0a8c219159d 0x30c44d381511f3a 0x267c4cc8ec5134a) (w 0x27f25cbc5830e93 0x3ec423b885b112a 0x2e5c24185b51342 0x25f44b2899f1862)) (q (w 0x4042c1802f012a 0x3b4436a854e812b 0x263c7c985e11d96 0xf8c1f289831d8a) (w 0xf844c489851172 0x14a469388768a9f 0x120c2da898b0c1e 0xf942c181450a9e))) (q (q (w 0x26144bf88b907c6 0x21de01783e11312 0xf8443b810112c5 0x2d9a43bc02f012a) (w 0x377c48a884f006e 0x5444a582f90586 0x180c2f98cbb0cc6 0x269445f8dcd1f26)) (q (w 0x213e4cf89991d8a 0x25f228cc2f90a31 0x27f62c1802f109e 0x2e5e31e8fbf0c75) (w 0x17845de8f931349 0x16d44d0860f172e 0x22f44cd814513fa 0xf9c1f483db0b06)))) (q (q (q (w 0x25924fec02f12fa 0x2544fe8baf8202 0x9a455e409590ee 0x180c756894304ce) (w 0x22b449b8f930bc2 0x21de49a893b125e 0x24a460783d31811 0x3fc079889693fb)) (q (w 0x158c43b89fd05f2 0x24bc2c181450b7e 0x24b449589c11852 0x95c40f4bb3805e) (w 0x160c24185b5127a 0x2fd649683e11276 0x2fd449683e11765 0x2560178095125e))) (q (q (w 0x112c5d9cad50cb1 0x40404a4bf58d6e 0x30ce080892a812b 0x5f261dc3d306e9) (w 0xbc4c683e114be 0x4044ba8c5f9346 0x3e7a04ac095127e 0x31de12f87e50386)) (q (w 0x1f043d087a3070e 0x287458b8e0f00ae 0x2560818094995f 0x249265ec02f121d) (w 0xf8460e8c3104fa 0x247c2da890d04fb 0x2ad448e4c1d997a 0x337e2b185bf0906)))))) (q (q (q (q (q (w 0xf840178583183a 0x3dc42a44c1d997a 0x19842f08a5d0a4e 0xf844e989231f26) (w 0x24943cc891d1226 0x41457888a09a4f 0x349c485816301ea 0x1af42c18c1d197a)) (q (w 0x1af401a85b5122e 0x22a448c8913122e 0x30762da8cbd028a 0xe126c8cd6f1365) (w 0x247a6dec043008a 0x160c66f8095183a 0x25465e83e1005e 0x32f60dd8e78983b))) (q (q (w 0x307604a8c1d1211 0x1e8c1c3850b0539 0x15c3e0863b0f42 0x244214ec7bf1b92) (w 0x154260ec095183a 0x37167c68cdf8bc2 0x293e3608661149d 0x2482140c35d0501)) (q (w 0x32ba60ec095183a 0x245c1f0860f16e2 0x243c4848913123e 0x3e7c3e04b718b06) (w 0x1e843d18fa70ad2 0x183c1f08db30ec6 0x2540178b70995f 0x244460e85bb0b5e)))) (q (q (q (w 0x17c47ba4b71812a 0x2545b88920983b 0x28ec0dd8b0c812b 0x1d8c3d087a30e3a) (w 0x24ca51dc7bf0f82 0xbe40798b0d81fe 0x258c52f8b719292 0x1bd26e9c02f125a)) (q (w 0x2b5422884bb8976 0xc5c0b046f5966e 0x11ec3cc86c10cc2 0x374e0808dd29bdf) (w 0x82c6ef8c3b1291 0x3e4c765866302c2 0x31745864dfd9176 0x263c1108c3b1292))) (q (q (w 0x16644b1854f1bfa 0xbc1ed8989125a 0x243c6e980f30202 0x3ab4571454f805e) (w 0x2b8e2b183e10d7a 0x3e4a586cf0113ad 0x2c345718dd38c06 0x228a571c56302ae)) (q (w 0x338c17c80f301fe 0xf840178ae31bde 0x2b8e0a2856302ae 0x2b8c4fc8def1e01) (w 0x158c017814502ae 0x3d9c1f083a295c7 0x2c365bf896a8747 0x55c57f87990746))))) (q (q (q (q (w 0x3d9c1f081450ac6 0x27da1d1c54f15c6 0xe8c57fc971177a 0x14021d1c54f15c6) (w 0x30f456f81ab0ef2 0x181c38b8cb68a03 0x9643b280570f7a 0x2dfe3cc83850712)) (q (w 0x15c3e08c41070d 0x30f456f86070eea 0x1e6423d8b7f0236 0x5140ab83a31952) (w 0x158c01783e1012a 0x2bfa1d1c54f15c6 0x273c0ab89f91bde 0x158c0a285990b46))) (q (q (w 0xe8e2a7802f0746 0x582571c813025d 0x17cc67f866317ba 0x158c7c988770c06) (w 0x21de614893b0b32 0x27f417c80ff112d 0x24ac59080f310ee 0x153c1f081450746)) (q (w 0x21de2f288388747 0x106c3e087a10f46 0x27ac4eb860f162e 0x3c047d38a691402) (w 0xa346188c2904be 0xa3650a83e11b7a 0x25ac3078f250539 0xf847d3828d12e6)))) (q (q (q (w 0x55c500428d942a 0x51424186fb156a 0xa7650a83e1005e 0x183c50e8b53195d) (w 0x30a45de825f13fe 0xe6a20dc3e11862 0x2e1c3078b170392 0x2c3420d897312ee)) (q (w 0x3e9c017829d051a 0x153c1f083a3142a 0x1e843d18c76851b 0x2c5c0e48c290f82) (w 0x25c43078a1d1c1e 0xa341f08fa713e6 0xe8c2a7802f142a 0x1f0418388768393))) (q (q (w 0x1e843d18c29188a 0x183c12b881f1b66 0x24ec49e892b1d06 0xbc1d181c91262) (w 0x11320e4c54f07c2 0x20241c48db90ed6 0x95e6de8ed1157a 0x11ec61e811b16fd)) (q (w 0xa6469d8068851b 0x19dc36b8e7c853b 0xd5c1ac8c690f7a 0x1aea1cdc7650ed2) (w 0x11c434a42238446 0x98c6d6811b0af2 0x21b21d1c6550d5e 0x18f42a484d3197a))))))) (q (q (q (q (q (q (w 0x3e4c18385e10c76 0x1d8c3d087a3070e 0xf843df80570f82 0x178465e863c8837) (w 0x1bb437887ad10da 0x11362cc8b370dea 0x1aee3d087b31b8d 0x1bee0e183290845)) (q (w 0x1ef47ef87190dea 0x2b5422584510d76 0x1bd632a86ab0c16 0x106a0e4c1010391) (w 0xf846de87c109fe 0x97c43b854a8837 0x1d8c3d087a3070e 0x1efc6e480570f82))) (q (q (w 0x247a43bc3e11f4e 0x9f42418501156a 0x30c459089250236 0x16641f0802f121a) (w 0x349c485427d923a 0x37bc48b86bd1f3a 0x25413e8599005e 0x24742b18157124a)) (q (w 0x7240a2854f1212 0x3e344e9890a84fb 0x152c28085e1122e 0x15c3b183890236) (w 0x166448983e11b66 0x242a4fec6b9124a 0x245c22589d31b8a 0x1ae44fe8607051a)))) (q (q (q (w 0x55c492827d1246 0x244c1f081450ac6 0x724484891d0b32 0x21da13ec0950a9e) (w 0x153c13e891f0c1e 0x72448e89090b32 0x8de11b8b068393 0xe1a13ec0c71451)) (q (w 0xbf4180854f9b7e 0x17846cc8b9690ef 0xe1c1c4825f1f26 0x27f645e899b00ae) (w 0x30c44d3828d0e91 0x2684303899f0b32 0xbc4be8baf0c1e 0x16644be814513fa))) (q (q (w 0x1d26488899f005e 0x274c2258dc51295 0x268428089d39332 0x37244d386b9132a) (w 0x166402b83890236 0x33745cb49fd933e 0x27f4094812b0fee 0xe24111825f04b6)) (q (w 0x15c3b087a1070e 0x22f44ca899b0f7e 0x27f635c899f0b32 0xe8c4d3828d13a5) (w 0x27f4303860f1342 0x5143a489a50d72 0xbc2cc897d132a 0x5444a543a3933e))))) (q (q (q (q (w 0x25f442781611bbe 0xbc4978599117e 0x180c65d8663133e 0x3cc5d78f930be6) (w 0x24bc1d183db1222 0x320a04ac1c9012a 0x2ef45d7415184c6 0x25f44888095134a)) (q (w 0x2560e4802f125e 0x1a5c53084711bf5 0x4a0e4c2630d66 0x180c044824d16ce) (w 0x6a126cd130be6 0xe8e1b581711dda 0x30a47d8859f0f81 0xbe412688a28b3f))) (q (q (w 0x1be44d7474992be 0x1eac79887a90be6 0x274e2cb8ec4909f 0x5da4fec36b1489) (w 0x9a46ff4a018352 0x28561a8876d1c66 0x2916294852d025d 0x167a534cdff0f79)) (q (w 0x118c343459f8b0a 0xf845338156956b 0x2bfe0178f6a82af 0x2332583c1030129) (w 0x242c4928f8d12aa 0x297c0a28157160e 0x3f5404a8aff07c2 0x135c25d4157812a)))) (q (q (q (w 0x2c36084890c95ff 0x17c47394b538206 0x2540ab8b5296ff 0x227428687f8812b) (w 0x1a3c0abc71f1072 0x15a43e08641060e 0x1e843d18387143a 0xf846d987650ec6)) (q (w 0x1dea44ec58f0c1e 0x2ebe3348b5386d2 0x28061e48a01079d 0x25604a8b071221) (w 0x163435a84731c81 0x1acc5338034960f 0x317c490403587c2 0x2541e38095127e))) (q (q (w 0x30f637c8d64812b 0x179431b8dff0f7d 0x107c190832917d6 0x31061e98dd7083a) (w 0x376c5f182351265 0x3b2c33186fd0d9a 0x38b44044c459f26 0x3c6477d4c5f8fd6)) (q (w 0x31041ed8dcd188a 0x25fc45c83d3121e 0x31162cc897d130a 0x31de48780f91e4d) (w 0x3e411982431265 0x24ca63bc90f18ee 0xee455d810501ea 0xcc41794c8392c6)))))) (q (q (q (q (q (w 0x31145b8890e85e7 0x254641802f012a 0x2eca622c02f1312 0x131455e4bb38d6e) (w 0x32e2262c2691582 0x1e6472a86c71ca2 0x22c44a584c512be 0x2af62b1825912a6)) (q (w 0x183c7d88209103d 0x160c2df89590906 0x9a4756895e9907 0x3b440978817101a) (w 0x184c2f086031982 0x38cc590841b1f26 0x242c4a988b1129a 0x1a82654c9511296))) (q (q (w 0x1eac2b986c70e6e 0x14f42f985df0f5a 0x85c2628abd12be 0x32a44ae83eb1766) (w 0x253459085830516 0x96448589531162 0xf847198c830ac6 0x320c2da89511296)) (q (w 0x5144a583e11c66 0x30da262cc45012a 0x10746048259063a 0x28e22b9c3e11c66) (w 0x8d448a48b187a6 0x1bf43668ddb17c6 0x17cc3018cbb0cc6 0x25448880f31f26)))) (q (q (q (w 0x2f8e1138ace957b 0x269a55ecabd134a 0x30a43e0859f0d1e 0x1a3c4da459f8c1e) (w 0x183c61487c10b3e 0x13144588abc936b 0xf4c1b844c5988a 0x13144cf8c3792ae)) (q (w 0x190a262cc4506a2 0x204a641c42304fa 0x1544097802b0952 0x1eb42f08cc11b32) (w 0x1c4456781ed1b7a 0x12a67198b2107c2 0x11e43fa8b1b1795 0x1fac42e826504ce))) (q (q (w 0x4bc4098817102a 0xcb441e8cdc88f3 0x36646d984230f42 0x26404986130376) (w 0x11e61f08dbd08f2 0x20f627f84fd0f81 0x2c35b88290459 0xf8441e8dbd08f2)) (q (w 0xbe4045400b83da 0x22e010822b1246 0x248c17c80ff113d 0x37c296854d0896) (w 0xa2c0a28d1d0016 0x2e7198b21059a 0xbe407980ff1115 0x2b3c045800b122e))))) (q (q (q (q (w 0x160c04a81450952 0x16d42b18c45098a 0x12a4307841a8017 0x28740e18b34845b) (w 0x247a20dc89d103e 0x22c20d8b359762 0x3e9c41e822d159e 0x160c5b184c5028a)) (q (w 0x120c62283e106a2 0x32ea005c00b0b7e 0x1eb42f986031802 0x3372116c7110482) (w 0x24c6cc8e990f42 0x1fac40b812f0132 0x244220dc7f70fe2 0x2e262800b0a32))) (q (q (w 0x13140058f8b1239 0x131607988d08017 0xf841c4876b1469 0x205c183880c8a33) (w 0x152c3b18a450f7a 0xca44a84a35907a 0x29160e18ed10846 0x291451a8bb9070d)) (q (w 0x3c941f08dbd1b32 0x36228cc1450a32 0xee418a40d98772 0x1adc1cd4315921a) (w 0x38c21cdc96b12ee 0x2c642f282db05aa 0x1adc12b844b0ce6 0x251c4b589770736)))) (q (q (q (w 0x1da441e8dbd12ce 0x15c309860b06ae 0xe243b287bd060e 0x51408083e1070a) (w 0x8a46cf841a84af 0x25dc2258bb3042a 0x36f44b3894712d6 0x51412b8101107a)) (q (w 0xc542b183e10516 0x16d412bc0950a32 0xc56622800b0b06 0x1f0402b868f070d) (w 0xf84307881f1f62 0xd5c7e6897286af 0x160c18a85bf0906 0x32fa18acc450016))) (q (q (w 0x1eb42f986031802 0x13121cdc7110482 0x2c18a80ff05f2 0x370a262c00b121a) (w 0xc5404a84c50772 0x131655d8824862b 0xc5428cca9d12ca 0x230218ac00b012a)) (q (w 0xee455d80f5020a 0xc5454ec971148b 0x2572005c0950016 0x31044a88ca9170e) (w 0x166441e8dbd1ade 0x11e218acf2507c2 0x1adc6cf8bb30456 0x25741f5894d12a2)))))))) (q (q (q (q (q (w 0x38cc59083151162 0xc561f08599107a 0x180c65c8b851679 0x3e4c3d285e10be6) (w 0x15cc1e9890b180e 0x1aec1cc43eb8d9e 0x348c50a876d0386 0x373c20d852d024e)) (q (w 0x257c355865504ce 0x22c44ae894d0a02 0xc54241807b07d6 0x2c04a828b028a) (w 0x20f47198dbd06a2 0x1664590811b07c2 0x2b3a18ac563188a 0x31c321408b8116))) (q (q (w 0x20341ccc1c30846 0x4bc20d881704ca 0x36f46b78cc11b32 0x166441e8e331642) (w 0x12a40458d5907c2 0x16646228145062a 0x20e43e0408b8ac6 0xc1c3f243158bca)) (q (w 0x3ec43e081c308e6 0x183c44e8357143a 0xf842cc883d1b7a 0xd5c59a895886af) (w 0x20f40458fa71882 0xbc2cc8dbd1c66 0x31f2045cc4507c2 0x99620d812f04ca)))) (q (q (q (w 0x9f21f5c2fd04f9 0x9f621186430602 0xe2223cc6131d81 0x2ee4254c387146a) (w 0x1bec45a814508f2 0x15ce1f08599128e 0x3f7c303828d12f1 0x22d41f0876500ae)) (q (w 0x8a456a428d92ce 0x25e4133841b08aa 0x25b44b388b50a02 0x46c2b189470b32) (w 0x19541348e3a8a03 0x25e43648bc28d77 0x49c2a684450d76 0xe1c1c485010a5a))) (q (q (w 0x17947928977051a 0x2540a282570ae6 0x1bec4b68967116a 0x49e1f08599128e) (w 0xf8430783571c09 0x108c1f5864284af 0xe6423c84a8851b 0x22d45dc83e106af)) (q (w 0x25cc0938d590b32 0x514045896704ae 0x2e622800b005e 0xf842cc8dbd06ad) (w 0x22841218a6c8117 0xee407a8abb0202 0x2e0058095024f 0xd5e1a881ed06e5))))) (q (q (q (q (w 0x1e841eb884919b9 0x2b3c1b886710eda 0x106c2968cc11b3e 0x244411689a51b9e) (w 0xd4445e89951336 0x2af41ab894b0b32 0x27046148095028a 0x19640f6826c845b)) (q (w 0x1b0c66e89a51062 0x266435489a7172e 0x167c34787a1060e 0x2c5c09587c1136a) (w 0x2704116860f1f62 0x25414581451852 0x166445e89951336 0x373471e8914845b))) (q (q (w 0x2af44a58c5d1222 0x2c622822d07b6 0xd5e3308aee845b 0x254005822d0a31) (w 0x24747c58c368017 0x267c522897106a2 0x2e04a8c450016 0x2a116c10112e1)) (q (w 0x38921f5c02f1ed6 0x18047c6441b844e 0x28c2088bfa8953 0x8fc04688a1014a) (w 0xcfc17a82f70462 0x17fc54488cd0e02 0x40c4858f8d0be2 0x2c04a802f07a6)))) (w 0x11b 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,12645524643845),(5,628941247625155861385006989409),(9,128657491853445),(13,128657491853459),(14,128657491853475),(15,1008895386771816544),(23,9371954901326381654134),(24,128657692844189),(26,21103888012457994960991766700489900038),(41,1144003376331300990),(42,141301472034900),(43,69825297104947),(51,9740061028098951421956),(52,9740205143287027277828),(53,9740205152083120300036),(54,974901),(62,756688309946753156),(63,9076757450503478329478),(69,2576158202832879202992203296555032),(70,42207532601337518123061596284317573173),(72,4482927558662444386088048768786577),(79,14942214005766452543494),(83,117111344349337),(87,74355727132375418844422291),(88,125909249466537),(89,95668115996806),(104,1144000627283574828),(105,9445876949318237659189),(107,8449424029661579591720),(108,1031423832416919705),(114,6641557535997004234804),(119,117658147291287),(138,954853841182064786),(142,382823562593116179),(147,12148088985),(150,10256632915856673923090),(151,10256777031044749778962),(152,10256777044239291965458),(159,140752589340726),(160,819742003801809042),(161,963857191877664914),(168,35667370430758769628995625),(171,151102985252886795056965713345359145844742),(172,572010484829167638),(173,17181671629),(175,8560262138234951311496),(176,125909249630372),(178,315817929958885634541107285734208589332612),(186,14698250387),(189,296760788041313187719861354584475723505797),(190,1008892638462214188),(197,123314529237294834260738094),(211,1148544911861424294),(213,139653010940059),(226,292763115857453088),(228,549710667369599468961834393641),(258,100617462063273),(260,4685936917165657014311),(273,3837377684775725506565),(278,954849442933669940),(283,1062949029674328227),(293,1031425481885761709),(294,125905692500101),(299,3691713020301473242589985673584695),(306,6378130037279997911703870581673502665580221206082022524633092),(309,10846928735012546469922),(310,10847144907794660253730),(311,83019436843093),(312,2576158204948905274243567503949862),(318,1237823403364721905189003499553262265306431494),(320,1107985025008345222),(321,819750800968704162),(322,1035923583082487970),(323,4827782995517860675093368573067426),(324,106115020169380),(326,1081711380662852270253141371111032375679893510),(334,653663775470538107444107870224),(335,140753327890589),(339,819750801170038951),(340,486445391383273517),(368,8743972888462271741964),(371,737830399072475484677902450700),(372,486445391383437348),(373,990896383505834138),(374,116561655046169),(376,959382729979379844),(377,788225053888381068),(380,11611168925),(390,9076843046385531412643),(394,172881056735826857927990283747032746672174),(395,609136625549358428175966994597),(397,48380659310599),(409,97318390186118),(413,7121298991500185804953),(427,1044962122512375977),(450,34088551759894),(454,2576168112700570624422408457125954),(458,69823915515782244624121992),(460,3579082729848245305361),(461,8449419528810999816244),(462,855785096552431766),(465,981896880563921043),(466,128657491853468),(478,1843373),(483,123155570753588),(501,628941246887110443756902162486),(503,311984466277931287501548421126),(505,129205569732783),(509,9445602261084834889862),(525,3984965149811873849389),(537,89070240825411),(542,887298196832829572),(543,109412279795844),(544,950348591616016516),(545,1022406185653944452),(550,9683596973185151192468590093278760919083105157126),(555,11953868503918762827780),(556,11953940561512800755716),(557,1062976521022054601),(560,8560248627436069265541),(564,954875284611965060),(565,68916889258320926755881160),(566,116561655931012),(567,1026937276964839556),(570,179226167279687),(571,179227241021511),(572,4685909894469522038815),(574,14362935495),(575,15436677319),(576,15436792007),(588,140203236565206),(590,71335072983981706570145956),(596,14295605405),(605,32947139699609123953328172),(606,57430765657770610398552216),(607,923326993851793540),(610,7084378486153048956992),(611,8633945519092231610522),(612,986377388634980484),(613,1058434982672908420),(615,128657491853447),(618,436900846807654432),(621,269896318663066720822047588356),(624,663553996715348162935060037636),(629,1067478470241067140),(632,2498849),(634,1144042962843959422),(635,3837386664484639416328),(641,968378385771602073),(642,2089196),(643,42207978913407579235229093628992741542),(648,1513254010118275088),(651,9445795942809799860400),(652,864784047455862836),(658,1008921229187940496),(666,14942268070955837972498),(673,981902380739747986),(679,4686004479955556556838),(681,257520848090868980952139612177),(690,292185285143130405016711774231),(696,963886882651070610),(698,609136625549169268745078964393),(700,999917878962077846),(703,5192928275965058066074050271379590),(722,436889298781077529),(746,17181597867),(751,999920078253867165),(778,33551602663450286609514540),(779,12913153249393756520478),(780,14462814860124271362078),(781,12913288357382577635358),(788,552187454142868246443391828125),(790,1008928926708973726),(791,1144037465621479582),(792,1144037465621446814),(793,1144036915530088606),(805,3579091736497542848537),(815,14499618279578013556770),(822,1053968771944571042),(830,69218973125754597615673497),(833,70730720768154582065520804),(848,1071984270166769830),(850,8781690628810659405990),(876,6789226074075533877385),(890,11601985130493873862509496331097241082668916178950),(893,436884902143959057),(895,1067479020399337635),(905,999920078253891741),(911,1648378493627318318),(912,1648386740300103726),(919,1148547113166889158),(920,9445881518899972260015),(921,9408884439714182324393),(922,1144045712696983726),(927,72241767348670681707782182),(931,1067481769178464308),(932,8486533684542523097132),(941,8744810653112262303830),(943,35666780062882019517390879),(952,237708063293524588112805756934),(992,69826371108926),(993,396363501016678453),(994,5213210687382430502809668093681798),(995,7563944285876190945425),(1006,905319193217540233),(1011,14351864145614343290884),(1012,14352044320389790793794),(1013,14499438098204019703812),(1014,14647012050793696116740),(1015,117110136307736),(1016,14794586003383372529668),(1017,14794766178158820032578),(1018,14610172612439680614406),(1019,15089733908562725355524),(1020,15089787958356128956422),(1023,3350793),(1025,3219725),(1027,14351918195407746891782),(1028,14462598659850004201478),(1029,3187039),(1030,14794640053176776130566),(1031,3219773),(1032,1049448671051579432),(1034,3252503),(1036,3350807),(1038,3350811),(1039,2576158204344220958474122383917118),(1041,7563944286425543966854),(1042,864790645130338368),(1043,3219749),(1046,3252519),(1048,3350823),(1049,3219755),(1052,33551602663466231138893870),(1053,14905257468874591666192),(1054,8523472958),(1056,3219781),(1059,11695532999000167858180),(1060,3350845),(1062,311984466314865308045613858822),(1063,140751716720724),(1064,89070240825351),(1066,3219805),(1067,3252549),(1069,3252551),(1070,3285319),(1071,109413554995353),(1073,1148544912062947462),(1074,1053963823135326272),(1075,14610298737421724516418),(1076,262472305979671137239970709570),(1077,14499618272979467206722),(1078,15053020595190753755202),(1083,4686004453566807679023),(1084,237713202778018648455519535110),(1085,89070240825423),(1089,1107986675685179542),(1093,900808995714924616),(1095,774708206148550700),(1099,756693807639068712),(1100,1144003375592931454),(1103,1026909785281298532),(1104,89070912028804),(1105,1035916984536039526),(1109,963859390498111574),(1120,954852191243370580),(1122,126456052408487),(1124,14764769324),(1126,15705284821),(1128,810737003167514676),(1146,729666712316706840),(1149,990908472965627948),(1162,864780198695960640),(1165,12752167066),(1177,819744202422255670),(1180,121508249370678),(1191,423386199433338905),(1194,15772475565),(1204,76775423635187974798934142),(1207,7969961814379738636420),(1216,1148524018590261382),(1219,1044961022799356073),(1227,609122116668419432823647240326),(1230,9445881513402145972425),(1237,74357387496987284068671666),(1238,140202028310685),(1239,1053962173800874068),(1240,8043735291420164317268),(1244,986377389238960260),(1246,995415925581725828),(1248,531458844581601302),(1250,1026913084486623269),(1252,391847256133115929),(1254,1053962173263577112),(1257,3726679198787327926313),(1262,999920078253908125),(1264,17114636508),(1266,990849099404951620),(1268,8560230603689764896913),(1270,140754535850110),(1272,990910679573217413),(1278,135255098613907),(1280,981882586711425170),(1288,7416419876731041923208),(1289,8449599696438547857609),(1291,123159664853081),(1292,436900846807425041),(1293,3468384250457521315862),(1294,3579064714899979952159),(1295,99516003549208),(1296,4058752127206357917737),(1297,52594619603403980974112900),(1298,69822255308815611099938950),(1299,140752589094936),(1300,193133457167108237248782532614),(1301,140200551514246),(1302,9445804950009054306449),(1303,8634071641874781896728),(1304,2150158270771006118228631549427716),(1305,144296506903552030783294527340900364894212),(1307,1153051262348714209),(1308,4026982453),(1309,95043462189000369665204583642364392289043709836992518),(1310,1582191373794258791636246970105860),(1311,1026915284316102803),(1312,3984965149814423920681),(1313,486445391383207977),(1314,954862638147510356),(1315,8707655931444088512657),(1316,436884902144081945),(1317,1053968771273293926),(1318,1153061708849987767),(1319,1040457421494329517),(1320,8560320664682497769557),(1321,463904850171019305),(1322,9408852909017017884806),(1323,1153027620231028896),(1324,16577446042),(1325,454896551270432813),(1326,135255098540213),(1327,292768064196681769),(1328,4058752127205888016406),(1329,104465551319197),(1330,193140408490553001469529890820),(1331,38387748668284466287271977),(1332,172883050740032764968357719830710949380102),(1333,1013405584475758726),(1334,12349513892),(1335,9076798002144061595846),(1336,117661167190105),(1337,35667370430758769427669033),(1338,15839436957),(1339,3837319124235667931153),(1340,1004372544080232558),(1341,4685909894469522219040),(1342,8523395679382683590806),(1343,9076770979996407218326),(1344,571992890830938160),(1345,17181614237),(1346,74356833937021490886369432),(1347,2150158270771006118235229424582662),(1348,121510330458156),(1349,127008961650773),(1350,833265447134036008),(1351,8412440461270913384512),(1352,7379512873936181411912),(1353,8449631219982644854916),(1354,9445746396616225005728),(1355,954858789118541908),(1356,8560302678878136615048),(1357,70126146975197199200444552),(1358,954856040003436596),(1359,58337054131054968682258568),(1360,69218419556783805007446152),(1361,17181745325),(1362,97318120980524),(1363,7121258459103539544200),(1364,140203102052525),(1365,631423775762676315617599103120),(1366,140203236532439),(1367,8707908161613006905520),(1368,47834460618777),(1369,55531176370249),(1370,8707908163812029923461),(1371,2097325),(1372,125906430894243),(1373,101167217844387),(1375,869292046204256390),(1376,486445391383535689),(1377,12282355885),(1378,7932955736791659724950),(1379,74355727132375418508853392),(1380,7010591510957722460310),(1381,1148553157259223190),(1382,106115691053190),(1383,3691421732),(1384,6174728277),(1385,574469467638996418572978274436),(1386,56631627382820),(1387,8560329705974398525606),(1388,9076626847213192241302),(1389,8707908163813708046537),(1390,8560320698775009566884),(1391,8523368657784919367830),(1392,17114259626),(1393,14462634679850527547410),(1394,468429892288585764),(1395,3394597273064513871949),(1396,17181548741),(1397,9408668240540568117401),(1398,1044958822568140969),(1400,101167217877155),(1401,1152974837229748256),(1402,9445804949459567378647),(1403,1062977070912282820),(1404,9408812373323179147414),(1405,963859391236481110),(1406,801729254693929094),(1407,32947139699610773354987564),(1408,1153061707440644286),(1409,11946639423),(1410,3732416491514034475475223639154761),(1411,292184982690296558075722932262),(1412,455614226734465457947457683590),(1413,130305013612608),(1414,117108458594356),(1415,8560118009301034098824),(1416,1148524020670529670),(1417,9445746396615218036889),(1418,1153045213155139737),(1419,572024229395619902),(1420,499958389490360388),(1421,35738288791561),(1422,100617260621981),(1423,12282224797),(1424,571992890495377430),(1425,9445602261633785372806),(1426,140202833797310),(1427,1062977070777532579),(1428,1843420),(1429,824253850101874822),(1430,70126220906306276448059542),(1431,1153027618821636249),(1432,106115020169379),(1433,1744450650320982405170890815881220),(1435,59380540940324),(1436,7785057475544413298758),(1437,106114751643782),(1438,8707921674610912297129),(1439,129208187396292),(1440,97318121750662),(1441,990912329042010308),(1442,9076811514592278274246),(1443,1108014716520554694),(1444,1153052362263036112),(1445,17181745372),(1446,8560320698775009304709),(1447,1040457422299799716),(1448,797232802361991302),(1449,135255098540195),(1450,106115020128409),(1451,995382389537726610),(1452,14832353435),(1453,1148544913740734662),(1454,12953510042),(1455,74357571977933870901641378),(1456,3800484178484351311913),(1458,1040457422434017446),(1459,129204227440780),(1460,83019033739289),(1461,8560320698774203957381),(1462,40134926082070),(1463,17248010336),(1464,819741454112309292),(1465,8707786537483153735837),(1466,65965048824849939653355528919397318662),(1467,9076653869361651851427),(1468,9445795929614049476777),(1469,869299194036486193),(1470,8707903660214080315556),(1471,1053968221718880453),(1472,17047535735),(1473,396356902134743065),(1475,454916894853079113),(1476,3837377679278167588900),(1477,1153044106663624736),(1478,436895897461399574),(1479,574474001664461018863875989637),(1480,3579096243397449687062),(1481,7969961829224420925593),(1482,382836206641291283),(1484,959376132909768850),(1485,1108009767576985747),(1486,2398315445104255746056),(1487,129757876101284),(1488,2089189),(1489,1031430429688086697),(1490,125909249663177),(1491,50583374045209),(1492,74357461157846844609806505),(1493,923334692245373085),(1494,139650124464212),(1495,135255434084515),(1498,1148522920622030982),(1499,127008962683081),(1501,414379549934395428),(1502,55529028624425),(1503,1582191373794443236556237485244420),(1504,67626139844693),(1506,83017289097254),(1507,869299743725060230),(1508,8707921676260649337003),(1510,122060489269402),(1511,531454996156563478),(1512,1802349),(1513,887259710033141842),(1514,70125113957525223174881433),(1515,4353710854812276760623),(1516,4353868500592994476102),(1517,905324691513983121),(1518,11073413173),(1519,127005204226211),(1520,8486321985120446619689),(1521,55529028624429),(1522,131403183644834),(1523,1017931727380078770),(1524,4990007617582793082266803685818393),(1525,414379549934452789),(1526,9445804952208547651729),(1527,1053962173935091798),(1528,633902378211881596008505933958),(1529,9445795942809531424944),(1530,1416257950167352303431773356088604196950310948),(1531,4353827965997123420182),(1532,12752183450),(1534,869290396399935622),(1535,129208187396260),(1536,129207985578148),(1537,71032730632416633300484259),(1538,65289927187904618030112904),(1540,32989040255012),(1541,1153052362330144913),(1542,9445602261084029558918),(1543,1026915284315185189),(1544,8634058123377103831192),(1545,129204562976922),(1546,824253850101792785),(1547,1153027619761160345),(1548,8707642418996274503813),(1549,71335183677927803335671893),(1550,1053965472939810912),(1551,50583374045252),(1552,454896551404675113),(1553,9445881512850846253229),(1554,1153027620231053345),(1555,9445881510651823202480),(1556,531458844581601318),(1557,7971249446843354487133664939884576),(1558,121510733267122),(1559,74357461333503174807838889),(1560,463904850171043881),(1561,756691059329105960),(1562,1026915276597567525),(1564,123155503587413),(1565,35737685041188),(1566,1067476271620522080),(1567,193137990638882247014325813254),(1569,7969885235041178214486),(1571,15504023748),(1572,14647012061241271173124),(1573,1153061708246114494),(1574,129205368406189),(1575,129205368447149),(1576,104465954168967),(1577,8191327264457341984921),(1578,855784546460819582),(1579,414377898519330841),(1580,9445881518899032973502),(1581,130306759041187),(1582,12752101539),(1583,1081692321194664025581585240666235801845153796),(1584,9445746397716005183689),(1585,9445881507354093740233),(1586,17114505373),(1587,486445941139087396),(1588,486445941139071012),(1589,1031445275377049801),(1590,8449410519962276364451),(1591,31435797948646749693878342),(1592,8449387998665067561094),(1593,8818075149170713051174),(1594,3837386668332527419400),(1595,828762399142387766),(1596,1112518865702125732),(1597,46731391868936),(1599,35666780062882019718651929),(1600,8781695141208057897161),(1601,1081711380662852270253141444916023618783395846),(1602,8560302678878136598664),(1603,120409476751517),(1604,7416383839136856023180),(1605,120408536825988),(1606,8449581680390435315910),(1607,67103352950441143751065734),(1608,130306759196736),(1609,1144024266716463193),(1610,12953501750),(1611,8264871011734195830873),(1612,8707655931444424056965),(1613,8449622213886928822429),(1614,12961311746505595449718763288266932230),(1615,57430765657768411845165206),(1616,7099155351487940967603626408411166),(1617,3286111874179291240596150509764612),(1618,117110874513472),(1619,9408902454662380519569),(1621,1026943871617933408),(1622,3726571092053426774024),(1624,3837170490052855488520),(1625,1582191373794258791633498526580740),(1626,74357461333478982599090322),(1628,1053962173263740972),(1629,1053962173263904832),(1630,123616244075262640916799494),(1631,1053962173263806516),(1632,50583441154067),(1633,130307833151588),(1634,130307833151532),(1635,1802433),(1636,14623090145007869045209964046367006724),(1637,436897545118228497),(1638,2576128492272046993798200480104454),(1639,17181671533),(1640,17181671597),(1641,3726638666390681493540),(1642,4353895527687310065702),(1643,463926291654434857),(1644,30830265051100522454581254),(1645,2576128492272047016320048250077190),(1646,123314344747336099095494722),(1647,121501941145668),(1648,100617462030500),(1650,1053962173263822902),(1651,1008892082800304153),(1652,8744225120831488237609),(1653,1067479020399394868),(1654,9076834016645281546390),(1655,119688341966159519812812806),(1656,688333048816540436867087261714),(1657,5905784839),(1658,40878588658345829868817308748528033828),(1659,53332421574741),(1660,1040457422836760776),(1661,869295894964731967),(1662,831925026319285443900576366608),(1663,1053962173263708200),(1664,69827176611919),(1665,572024230804463647),(1666,136127570000526976178834296865758493327364),(1667,25692736069540179337207812),(1668,688333048816540419273290604562),(1669,52232909946965),(1670,427890347474149401),(1671,292768063391211537),(1672,15952663001186538795149480332208685060),(1673,15369732269),(1674,128657692795013),(1675,17248010304),(1676,17247764559),(1677,797194311400996900),(1678,5906276419),(1679,9076653868811560444054),(1680,2150173130585465974288087255728194),(1681,48384216547405),(1682,973052910733338980513516994626),(1684,53332220174368),(1685,9076599814069012185220),(1686,396339309344661509),(1687,17248010319),(1688,48384216539213),(1689,4353900032386247475235),(1690,4685909893919766388768),(1691,4686022498752112500783),(1692,99516675235864),(1693,468400752277372933),(1694,3911142141423361106002),(1695,396352504088174609),(1696,396351403972616217),(1697,53330542059545),(1698,106115154485412),(1699,486445941139087401),(1700,118479416146543790589607942),(1701,436884902009765913),(1702,15906078820),(1703,15905620012),(1704,51682885672982),(1705,130304208306228),(1706,121510330630208),(1707,3837125451857222836232),(1708,1417309),(1709,1031432078418542755),(1710,71335072983983906331328644),(1711,1062975419295498403),(1712,980472087565787576298069237766),(1713,19607695129203419520865495694713159684),(1714,1053965472738410592),(1715,564532698138107373520033136656),(1716,17614096578917603432241712414689796112),(1717,1062976521022021796),(1718,100063477383175),(1719,50583441154115),(1720,53332488683599),(1721,125906229436460),(1722,31435318297265438485454873),(1723,123157450342496),(1724,905318643394617489),(1725,4686022498755132506159),(1726,396343706921345032),(1727,3837377679278167367685),(1728,1071984270166646947),(1729,1071983718397567139),(1730,571992890830872617),(1731,1053967671761666148),(1732,47152018080079915230937104),(1733,4989943235330579381097316714094628),(1734,1153061708850094302),(1735,292185285143085369019565654038),(1736,116554407280707),(1737,48518931464351934650942240337627774980),(1738,499956736397221924),(1739,99516675235924),(1741,4501537032622733451283),(1742,481942341511651369),(1743,48384216432659),(1744,8523404677778193956936),(1745,1108009767845404819),(1746,4501537039771236974642),(1747,8523368657784315240595),(1748,819754648856576054),(1749,32644834507276465109377092),(1750,463904850170945558),(1751,572024230268117079),(1752,5192928282308154978802777253994566),(1753,572024229194113079),(1754,3837386668332997222408),(1755,9777152703221035737092),(1756,14499438109751106387972),(1757,887309743919513732),(1758,4161200135),(1760,135252279746695),(1761,101167217877161),(1765,128654404575399),(1766,12751970451),(1767,55528894382085),(1768,212947450041573385342862540804),(1769,15369609373),(1770,160627567726412864958653021312499385942020),(1771,572010483352567839),(1772,436884902009823263),(1773,125909249368228),(1774,609136625549371930727639359638),(1775,8671001134076987064454),(1776,8707908163813372436644),(1777,2097381),(1778,2048686797399068238337140848640004),(1779,436884902143983641),(1780,35667370430758769427931209),(1781,584377824689863854081204355237),(1782,7342335617775384059926),(1783,8523427204579471048872),(1784,3246847655897093898265),(1785,2150175607069896720337866078683142),(1786,1108014716453273778),(1787,33249297426088779860983830),(1788,6789163018732611969033),(1791,2576170576490284032236265043787782),(1792,990910679707459780),(1793,6641224230037394890804),(1795,4353854988144777797702),(1796,193141617416327572405648146436),(1797,74356907868128918665347224),(1798,15839371461),(1799,4685909892270431715390),(1800,1908956),(1803,8375794705194437501081),(1806,21103644591356310488466182758950109190),(1807,11073454133),(1808,2576106203607872253084594596028422),(1809,454910296507981865),(1810,3984965149811873849380),(1811,12961311753935351563887798119930314756),(1813,8117553765421515694142),(1815,436884902009708561),(1816,144295842289536806560234485352461299482630),(1817,571992890495377446),(1818,4685936901221664596009),(1819,35667112104275346490728470),(1820,77380661339775979484528808),(1823,35667112131297494145056841),(1825,436900846807162889),(1826,140754603008159),(1827,1148553160883445982),(1828,579421832369809290518511001762),(1829,15053110669932885622814),(1830,292766964148076561),(1832,1108014716520554662),(1833,129208120172745),(1834,1679517),(1835,982954919004746136508650536964),(1836,3837377668281373466660),(1838,17114652862),(1839,8523251546600273944729),(1842,2555776747748813120732280580546566),(1844,17181802589),(1845,17180762205),(1846,968391031162069145),(1847,3984965149813753159748),(1848,55528894308371),(1849,1053968221517553861),(1850,3579064702802667421704),(1851,77077212341178725563400278),(1853,90716957892709),(1855,8560118005452542083217),(1856,1108009767576944787),(1858,7969822190145161576581),(1859,1040432681274597526),(1860,9445881518899301408958),(1861,982944340424173133789904551940),(1862,436889300391763993),(1863,70125113957525223174865041),(1864,7896071203610115440665),(1865,1144045712898310318),(1866,3726656680787848798233),(1867,4686022498754461417503),(1868,7951019038277249810684646955024390),(1869,1153061708849725615),(1870,140204242903215),(1871,1067448780742549666),(1872,1153027619828457648),(1874,544758907139085341769740632196),(1877,8449545644995675234437),(1878,1040457422232715464),(1879,1747441190741540880),(1880,2097245),(1881,125356473598052),(1882,9371761233896812986494),(1883,70126146975193350909526149),(1884,8449514110450958409861),(1885,572024229798092847),(1887,70124486732196270763475077),(1889,1107986675685277831),(1891,9076626847213796245663),(1892,130857454854279),(1893,1053963821054664758),(1894,31435650374687562141933576),(1895,4353895527688249614374),(1896,3579082729848782200849),(1897,7822234731705210650708),(1898,531454995149824019),(1899,68614657803417266240544902),(1900,1107986675685253289),(1901,995351049496338505),(1902,17181794533),(1903,9408947490659057287334),(1904,819750800968704165),(1905,1107991623554752678),(1906,454911946580967497),(1907,1040457421293019305),(1908,1112518865903722660),(1909,9371761230047985303678),(1910,129204563058842),(1911,126455314186407),(1912,8560302670631463493768),(1913,14765531309),(1915,119988322805682997972582406),(1916,54429986775078),(1917,9371972910221762240575),(1918,396361299577217041),(1919,2097387),(1921,1153043012856815670),(1922,17181663389),(1923,106115087179830),(1924,130307900031154),(1925,120409275383965),(1926,995386233062858777),(1927,13540261456164526620678),(1928,3579064689608527888401),(1929,572024230804963375),(1930,1933405),(1931,17181794524),(1932,55529364168749),(1933,990912325283455116),(1934,486445941139349577),(1935,59380406591561),(1936,9445881513402414268592),(1937,15771918490),(1938,1876061),(1940,116004651466837),(1941,17181712541),(1942,396343707391172625),(1943,31435650374687562276347921),(1944,2097357),(1945,9408947483511157735574),(1947,35666558697448435058401305),(1948,1026937274548166740),(1949,92369178460297),(1951,104465551351965),(1953,3246910701343672049672),(1954,17614096554156082120668578286408024070),(1955,140750910717996),(1956,8634071638575643074644),(1957,77379997166902488308359252),(1958,139652808818784),(1959,121510262734932),(1960,869290396399902854),(1961,140752925139046),(1962,1148549307223376006),(1963,77380661402817577167749254),(1964,237708063293524588112805699590),(1965,8707894651364685750405),(1966,123160135114848),(1967,17181712597),(1968,135255098540215),(1969,70730204146716229030150216),(1970,15369732140),(1971,125357748199465),(1972,77379554490086765215948960),(1975,33551713343930673396203566),(1977,1148553157191975062),(1979,2089180),(1980,1058471821681655972),(1981,9445795942808658911377),(1982,15906586668),(1983,9445881510651353235601),(1984,89070979194964),(1986,292763116193030185),(1990,1802413),(1991,35737685041193),(1992,995403825450491986),(1993,1876188),(1994,995348850271780896),(1995,6346436633719355383861),(1996,954849442933669932),(1997,8032148663392491718352965956927494),(1998,1040457422232682669),(2000,1053954473930760347),(2002,963835197349601287),(2004,7895778485578060464195),(2005,531476438982516743),(2006,900805694293991495),(2008,38387748641263419956830278),(2011,257520848090868980952139595793),(2012,15839609045),(2013,29319919527920163474628669),(2014,15952318138319020976258692068065607686),(2017,9076834016645348778152),(2018,9445800442011111891040),(2019,1153051811768410208),(2022,117659892129878),(2024,99516272549972),(2027,92369245077544),(2029,105565264224320),(2031,1416263397509954253663455898288411655410941958),(2032,609131486396797644528505479230),(2035,783714856385847430),(2037,14765228076),(2039,1947304460244021115265403127529478),(2040,1338772745269375909803418336673796),(2042,55616823449457564566225030)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2480437 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2360468a3907d5 0xd5a04ac2271811 0x40c00543578d8e 0x236005808d161a) (w 0x2c621f5c3071bfd 0x329400545018d6e 0xee4262400b811a 0x30c0c68770811b)) (q (w 0x131620e841f05fa 0x24822b9c6631ef1 0x38cc26283d302fa 0x235c4f181451382) (w 0x2c4c689a307c2 0xf4c04a417d805e 0x2c0be83c6898b 0x26a41e980d08017))) (q (q (w 0x5f61098c5e81a3 0xd4449380d106e1 0xbe005802f1326 0x2a4a068c0631479) (w 0x4044bd43c7820e 0x2262017c00b005e 0x249a2cfc0f5020a 0x13d2005c00b005e)) (q (w 0x2aec2cf402f8df2 0x3d14718459f8772 0x11e468346599bb2 0x87c1078b8d0a96) (w 0x23ac4ab8c570b36 0x87c1078d068d77 0x1f9662b8b8d0a96 0x17cc1d188f51182)))) (q (q (q (w 0xbe41268f930c06 0x240c3f289f6913b 0x22c635c8d468fcb 0x1ef41ed84151b15) (w 0xd8c25d87a10dae 0x1e8458b8bee936b 0x327c1ed84bb0daa 0x180c2f983a30286)) (q (w 0x22c44da879d1f1a 0xdb414583c507a6 0x2b0c1b18b1d0016 0x190a0a1c6b90442) (w 0x26d647e84bb8382 0x26d250ac45109a6 0x19ec3b384d70a92 0x1ae40a18a150cee))) (q (q (w 0x11e444e87e50442 0x50e00583d30d76 0x26d62d38c3911f9 0x1e8c3058fbb0f7d) (w 0x233c5c688a4942b 0x36440a14a358086 0x2c4da8a151ae2 0x33bc36b87bc8287)) (q (w 0x35fc3fb8c4910da 0x39c466588b106a6 0x178c7cb83730d72 0x2534607895d0bca) (w 0xa2c1e988eb12ae 0x3e4c00589b5146a 0x15344d94a158bc2 0x2852549c439086a))))) (q (q (q (q (w 0x1efa50ac3d312a6 0x285255ec7a30c16 0x15a50ac5e11f1a 0x31247cd8cef0c26) (w 0xdf450a814295df 0x23bc74a89888287 0x26d435d889d0fca 0x3bdc62b46bb87a6)) (q (w 0x2a4c47589571982 0x35ac1058c568fcb 0x1d2446088f51f3a 0x1c4430185f30746) (w 0x1d2617c824d1f26 0x27dc6608ef7159d 0x1f943a48bbd1526 0x30c41cc825f0fea))) (q (q (w 0x28d435d83e11c66 0x26d423c8d7107a6 0x315c77b8f9a8d77 0x88457783728e93) (w 0x17c02c8f93131e 0x26244c281c118f6 0x33223f2ca3511de 0x240c0e08c7b00b2)) (q (w 0x23ea44eca93177a 0x26d47c9889d177a 0x96c12f85e107a6 0x1f941f08e33107a) (w 0x2a4c0a186bb0bc2 0x1d220a1c00b136a 0x35640e084791982 0x242c0e08c7b00be)))) (q (q (q (w 0x50c473891d1232 0x2c4da8a93146a 0x82c6ed414387a6 0x24a465c8c570cc6) (w 0x306a35dc3d311d6 0xe8c44b86cd0482 0x1aec17c824d0e22 0x1aee7c986030be6)) (q (w 0x152c01282171a0d 0x70463d8b8d18ae 0x30623a4c8eb12ba 0x273447a87010586) (w 0xbe430185f30746 0x1f9600588e91f1a 0x85c409884108b1 0x341c6988131091a))) (q (q (w 0x190c0128ba70aa2 0x31ec5c68c570a96 0x1aec3a487e50382 0x11e41e9800b1982) (w 0x26c438082f68e93 0x1f9630185f3135e 0x230438a817b148d 0x313c6e683c9135e)) (q (w 0x2c745618a9705f2 0x1c2c523484186c6 0x2143f28f8c913b 0x255c5618a97067a) (w 0xd8c58e87491276 0x2c4da814307a6 0x341c10b898e8e93 0x315c2a586bb004a)))))) (q (q (q (q (q (w 0x26240e08c7b171a 0x11e40a1874911de 0x9923a4c00b136a 0xd446b889031b9e) (w 0x11e46b8828c84cb 0x95c35d8264851b 0xa340e088fd1982 0xf847198b210732)) (q (w 0x28d423c874906fa 0xf4c00589b51526 0xcf444e42658286 0x3e34475428d9656) (w 0x17841e9800b0d77 0x24c6848e428e93 0x1fac3fe881300d6 0xd54772854d08aa))) (q (q (w 0x21aa3f2c76b06a6 0x19c43fe876d0f42 0x23ee772854d00d6 0x23ec3b18e971a0d) (w 0x34a45c68c7b1636 0xdcc10b8dcf0382 0x390c3db876c942b 0x341c2a688fb0ce2)) (q (w 0xdcc10b8a1507ca 0x2e3463d87e51b9e 0x33c2338c1c11a52 0x123424386411f62) (w 0x1f9c409885308b2 0xd542a680270fd6 0x25723dbc76b06a6 0xf4c3a486711f1a)))) (q (q (q (w 0x17847c985e30bca 0x2c2f086ba8e93 0x940f68bbe8d77 0x108c58d8acf05fa) (w 0x20f435d81c118f6 0x1d241f08e331642 0x8fc5d5474987a6 0xf240b988c11362)) (q (w 0x23ee17c83cb1b9a 0x17843a48f8d12ad 0x26d45498a3504ca 0x9960a183d30016) (w 0x299453e8ebb1249 0x1234303891f122e 0x9429387630182 0x190c31e8ba70aa2))) (q (q (w 0x246423c8c570a96 0x2e3408d81c118f6 0xbf45df4749923a 0x108c58d8dcf03da) (w 0xf841a88e33159e 0x179468989230ce2 0x2e3469a87490bc2 0x246448581c118f6)) (q (w 0x50c13288e7123a 0x26d45498a3507a6 0x26d45f581438016 0x32741ba42658016) (w 0xf2c0b9884112ae 0x31c284898906c6 0xf6c1f083e3063a 0x70452484250c86))))) (q (q (q (q (w 0x50c6eb826511fa 0x26d45498a351ae2 0x2fac48e42658016 0x2c4da814304ca) (w 0xdd411386ba84cb 0x17840058f931206 0xa3c3f287b685fb 0xdd45c6842507c2)) (q (w 0x70463d8a4906e2 0x255a17ec5e505fa 0x884113893b11f6 0xdd448e8f9313ee) (w 0xf8418e898906c6 0x704524842507b6 0x9942f082fd11fa 0x26d451a8a930286))) (q (q (w 0x343430b41438016 0x1fb44438cef0f7e 0x2146388a05042e 0xd8c58e8b2b016a) (w 0x26ec4f1800b1202 0x256c49088d911ae 0x3442132c20b07a6 0x2c840908db303da)) (q (w 0xac132898d1c66 0x2e9c2a887630a56 0x26ec6608c570a96 0x2c4808c3911ae) (w 0x17a42e487be84cb 0x1154624887d19de 0x2cac691854d016a 0xdcc4c687650ed6)))) (q (q (q (w 0x235c4dd89e3159e 0xa3217ec92111b2 0x88449f820b11b2 0x53c6fc8422851b) (w 0x1d8c3d08d3c8ce3 0xc1c3de87c10d77 0x96433881bd177e 0x26341f08e331642)) (q (w 0x88449f828d077e 0xbf4105822b042e 0x9942f08f93140a 0xdb41e9892112b6) (w 0x240461c89bb13c6 0x30544ad42658016 0x281402b822719de 0x278c2f48f930b92))) (q (q (w 0x21f42f088d911ae 0x53c05f8cee851b 0xa34673841f084a 0x348c2a6802b1892) (w 0xdd45f5876b131a 0x30e413283711472 0x278c4dd88d713ea 0x50e00581431202)) (q (w 0x1aa132c27d0f79 0x3b94146c7eb0ffa 0xbf63b5835306aa 0x17c032820f1a09) (w 0x1eb23a4c0250442 0x27323dbc6030e2a 0x17cc4e648418df2 0x5cc4e648878c06))))))) (q (q (q (q (q (q (w 0x2856228855091f7 0x181251ac1a50bbd 0x17cc78d4ac3985a 0x1c0416182f495df) (w 0x2d9c04484ca961b 0xbe446c8d650746 0x1eac7988ac2966b 0x2d8e67c8b4a9587)) (q (w 0x183c55884d508b1 0x166c68280070262 0x2cac1a18a46800f 0x2ac6721814c948f) (w 0x31ec0a480271665 0x2c5c2a686130c6e 0x1dac1a9835500ae 0x315c1b98acf0eca))) (q (q (w 0x2cce2cd88bd132a 0x210c4d284551891 0x26544a583d71a26 0x2ccc4d14b85917a) (w 0x50c4cf800b11e2 0x53c3f289a49667 0x17cc65d47e58292 0x85c5194b978c06)) (q (w 0x266c36a8573134a 0x111410588bd132a 0x210c1eb4a338056 0x2ec66f289a49757) (w 0x269a5d9c0891229 0x26943fa8c470e3a 0x266c1108ccb1dee 0x2e5a38ec8bd132a)))) (q (q (q (w 0x3e4c5d84a339466 0xac45e89951466 0x1ac3ff88749467 0x304698848d0a22) (w 0x166c2a88643029e 0x330451989108fff 0x166c67b8beb0aa2 0x2c4788a339346)) (q (w 0x2ee679289a49763 0x47c4e04bc38442 0x291c421897d0fda 0x89c4a583d70e16) (w 0x3c944d282170456 0x22f44ca800b11e2 0x2ec4488820b117e 0x2f2e0a1899f1666))) (q (q (w 0x3c94222871d0fc9 0x1ef42a686130c6e 0x1d943b5835500ae 0x2ec45e583711472) (w 0x23c42cd88bd132a 0x2c4d18b33133e 0x1bbc43347e58286 0x2e2411187ed170a)) (q (w 0x22c435c876906a6 0x26941ba83731ce2 0x17842f285e31e4a 0x22f44ca899b18ae) (w 0x268c4cf88f10b36 0x1d42599c00b0286 0x32ec37085150e2e 0x219c36886d50dde))))) (q (q (q (q (w 0x112c6488c491332 0xae40b98b4108aa 0xf241e58b1d134a 0x25f42a68b851e4a) (w 0xd3c3b287690ed6 0x24441ba8373159e 0x315c2f085e50bc6 0x22fc45e89951336)) (q (w 0x2c4d188f10b36 0x50c4cf8b33125e 0x1a4a28ac7e507b6 0x1c743fa8b33860a) (w 0x350c3b384451dee 0x1acc2a585511982 0x2c2c5cf89a71786 0x266c1108ccb134a))) (q (q (w 0x82c3f288bd132a 0x267c4d1859b0a2a 0x1c76005814311e2 0x1c2c62e8bb305f5) (w 0x2694113894b154a 0x28cc4888dcd1e4a 0xf6c478871d125e 0x2c28a820b0fca)) (q (w 0x28ea0a1c143133e 0x1c2447d45158dea 0x17843d688e70df2 0x1f9669c88e68e3b) (w 0x111c2298d0503d6 0x311c4828fdf1d76 0x229447988f90cde 0x1efc2a8844508f2)))) (q (q (q (w 0x3dba223c54b0ec6 0x145422886751b2a 0x111c48186b9170e 0x152c3b187670f7a) (w 0x23cc47c83990aa2 0xdea47dccf7114a 0x11ec18683c3062e 0x1b1433488ff0f32)) (q (w 0x23dc28a8905103e 0xd7c7c9890319a6 0x23ec2f088e71a72 0x23b445288f311f2) (w 0x2c4808c390286 0x81c3f245158516 0x14a447f879d14ba 0x1c743f2c54b0a4e))) (q (q (w 0x23bc1ad83c91236 0x23b428a83db07c2 0x14560058c390286 0x23d238ecbd1166d) (w 0x23ba47dc2330486 0x1a9412c827b070e 0x1bd438b88f7120a 0x1efc3de88ff170e)) (q (w 0x1dac3b185291206 0x23e41cc854b088e 0x23da223c8a511e6 0x95c5fa88ff15ae) (w 0x1b1c13a866911de 0x1c7455d89050756 0x3e4c47389031a72 0x23cc47c84470bc2)))))) (q (q (q (q (q (w 0x3a447d444791d2 0xd6c1d5891b06f6 0x111c1ed83e111de 0x240461c851511d2) (w 0x111e005814311da 0x34e20adc60302b5 0x21141ec45159576 0xc9419188fb901a)) (q (w 0x22d420f8de70732 0x166c0e0847912da 0x394c032896a9467 0x5cc08d8cbf029a) (w 0xf2c1d08e551f86 0xf844b1879d06c6 0x24341458a3307b6 0x70431e860f12e6))) (q (q (w 0x3e344a34a338b36 0x1be46e54a3b864a 0xf2c7c687ad097a 0xf844b183630792) (w 0xf1451d842307b6 0xf1451985e10516 0x111c0e0800b0516 0x29a2519c14312ea)) (q (w 0x1d444a387170642 0x25dc6a986cd0736 0x2e1c76885090a16 0x259c45a84790c86) (w 0xe6e18e897512da 0x112c51dc6b71711 0x29a62f08f9312ee 0x7042cd84230736)))) (q (q (q (w 0x39545af439b92ea 0x1b547c9879d0062 0x183c66d897712e6 0x25d431e8643170e) (w 0x29a41b18967116a 0xf6c1f083e312c6 0x25d40e0859b0736 0x2cf43b18bd28737)) (q (w 0x17cc38b8cbf0f7a 0x1c0c7c987510c06 0x17cc4ee4a698da2 0x277472a8cbe93bb) (w 0x1bd44bc8e5315af 0x14244b98a6912ee 0x18f432186070c1e 0x24ac4b68967116a))) (q (q (w 0x29a64ba8423063a 0x5cc6e58777079d 0x1cdc65f86a51902 0x39547c689790df2) (w 0x1b4438e87ab0f5a 0x1f0436b8afe8d4b 0x2cdc37a82d70c82 0x25ca37ac41f1a6a)) (q (w 0x25dc37a881f0d4a 0x108c53485e11f26 0x25d44b68967116a 0x2f22352c92b12d6) (w 0xc4c39a46f58df2 0x25cc37a8ad68627 0x18f4321860f0a12 0xd8c58e8b410da2))))) (q (q (q (q (w 0x1be43d6481f916e 0x129a534c5e115ae 0x11c4468850900e6 0x183c7d88f3f0c82) (w 0x207c53489730b82 0x37341e483cb0356 0xf6c1f0896306c6 0xe6c4b586d10d4a)) (q (w 0x24ac0e0859b0016 0x50c4ba84471466 0xc6a039c143121a 0x11e447d439b8b36) (w 0x29242cd8d290736 0x108c1958323064a 0x253466e46a58382 0x207e2f087a11f1a))) (q (q (w 0xf62519ce8d088d 0x19042888871101e 0x29a430988fa94d3 0xcac35285e51466) (w 0x292421183250646 0x166c694839b0286 0x32b2352c4470382 0x1e846bd4a33864a)) (q (w 0x21c4437886b100e 0x30ac4384a698a22 0x19043df85110f42 0x212443648719a52) (w 0x2b5e3d087a307b2 0x9f623c827d0f7a 0x277436a8e5519fd 0x9f41908cdb15ff)))) (q (q (q (w 0x181c307850b127a 0x22b449b863d0c86 0x250213ec4231262 0x1e8441c8f93089a) (w 0x24dc3e087bf0602 0x17942f08931115a 0x2e167c68928967b 0x2bfe1908aff150d)) (q (w 0x183c49e8b850df6 0x179459e86070c26 0x24dc0a1827d0bc2 0x108c20f8931115a) (w 0x7042cd86a51a6a 0x1b2c3a8427d888e 0x19e438b89410e06 0x15243b187670f7a))) (q (q (w 0x142453484d309ae 0x24dc23c86430732 0xc7469a8931115a 0x28a25d8c9350846) (w 0x2bfc5d9cad71a6e 0x24c649888ad126e 0x24f449886fb1709 0x2cf430386130c1e)) (q (w 0x9f45d885e10bca 0x1a9420f84231a6a 0x111c0e0859b0286 0x1c0c366875084fb) (w 0x277472a8d868d4b 0x1c5c352893193fe 0x336c6ff86d50f7a 0x35bc18e8bb30642)))))))) (q (q (q (q (q (q (q (w 0xa2c20f8b870846 0x181c7688479107a 0x142c284863d0c1e 0x9f42cd81430c86) (w 0x2bfe22381c10736 0x20f46b78d3114d1 0x70432184791a6a 0xe6c534c59b0732)) (q (w 0x2bfe2238aff0382 0x2cf656b8f8d1299 0xc045148b1b029d 0x2cf43df87bd0c26) (w 0x17841cd8b858b36 0x108c41e841f0bca 0x1e744414bb18382 0x10446e589ff0756))) (q (q (w 0xf3c08d81230622 0x5b40b9819d1236 0x62440e8d87023a 0x20e45438cdd089a) (w 0x20f42f185e50382 0xd743df87a10f82 0x10d433c89be823b 0x1eb437c811d0247)) (q (w 0x3e4c3df87611caa 0x48c6ff411d8bc2 0x1adc339416d8ec2 0x1b5436d89310896) (w 0x184c303883d150e 0x48a0c4c7bd0c1e 0x5b40c4844d8876 0xb5c190811d0c26)))) (q (q (q (w 0x50c5d882cd0df6 0x178c2f2839b0516 0x9f457f85e11f26 0x108c41e841f00e6) (w 0x2e1208ec4470382 0x17842f2839b0516 0x6260e08423107a 0x1efc43887610245)) (q (w 0x1154532814e8247 0x1b6c49886798cf2 0x1134666481d8daa 0x183c0b687bd103a) (w 0xc8409186070c26 0x4740c486fb05ae 0x50c20f883d0846 0x7041cd828b0b36))) (q (q (w 0x17847c985e5088e 0x2b5a08ec27d15fe 0x48e6b7876315ce 0x48c3de830111f5) (w 0xe64211883d083e 0x166c0e0864308f2 0x48c2f08fea8247 0x7041cd811d0286)) (q (w 0x3f7c4924123888e 0x142c4918dff06ae 0x18f43218a69170e 0x20f40e0859b08f2) (w 0xc520b6c9091226 0x19e20c4c5e5199a 0x1efc33a86130d6e 0x1c740c487a10cae))))) (q (q (q (q (w 0x5b42f08f931246 0xc8419483251226 0x474039812305ae 0x108c41e839b083e) (w 0x111c0e0859b1a6a 0x28a40328510823b 0x2e32091c7f910ea 0xf8467788150262)) (q (w 0x183c6948cc107ca 0x5b62cd81c10c7a 0x4c41ec880f1025 0x304063814d084a) (w 0x33041f283e102da 0x70431e860f0c86 0xe6c08e81430b36 0x1db20c4c4470382))) (q (q (w 0x2e24098854701c2 0x1904003860f0cae 0x1694091829100b2 0xf840a4814f1ad2) (w 0x205442b85e30bca 0x10943fc881f19de 0x34a4406884507b2 0x4741cd83e507c6)) (q (w 0x166c0e081430312 0x1ae44644123888e 0x48c195805f0536 0x48e0c485e1088e) (w 0x28a442283d90849 0x195c22c427d901a 0x384296876d0a9a 0x390c000860f0262)))) (q (q (q (w 0x5240a78cdd00c2 0x212442b88151a3a 0x10941ec8b3d1086 0x48c13e85e507c2) (w 0xe6c0c485e11a52 0x70408e83e507c6 0x3cb40a184470b36 0x50c694812304fa)) (q (w 0xe6c1f183e50b36 0x608e84470382 0x166c3218efd02d9 0x111c08e81c10736) (w 0x1eb415c82e080c3 0x3822091c35d0792 0x53c091816d8046 0x17841f183e507b6))) (q (q (w 0x166c0e08d290bca 0x9f61d58aba8313 0x6240a780b70245 0x17841ed81c10b36) (w 0xae437682e4816f 0x5b41ae83c90f5a 0x2dc20a8329029e 0xf6c0e0859b1a52)) (q (w 0x17942f083e307ca 0x1cc1cd800100c2 0x608e84470382 0x2eca030cdb91ac5) (w 0x1d9474c40b7907a 0x18641e8d6300c2 0x35da08ecec71fe9 0x21e2091c92105f2)))))) (q (q (q (q (q (w 0x48c4ad416d9b2a 0x62600080730247 0x1e843d18d211781 0xb863df82918ec6) (w 0x1e6c3308da10d45 0x1af43598a071516 0xa6c12c86a91956 0x1a72172c93f0526)) (q (w 0x2a2c3cd86611b42 0x5b450386a91956 0x1aec3de8ebb0e2e 0xb84172806510f2) (w 0xc9421181bd036e 0x235c4dd89e3127e 0x35da0b6c00b1872 0x35da170c3ab1576))) (q (q (w 0xf6c490835b1e7e 0x15320b6c2e102da 0x21e40138db30ec6 0x5240f58121177e) (w 0xc841948d77029e 0x235c4dd89e30846 0x1f02172c98d07c2 0x1aec1c38d2307d6)) (q (w 0x34f218ac7650ec6 0xc1c38d83870ed6 0xc543de87bf10f2 0xb9617281bd036e) (w 0x6240b6898d07c2 0x235c4dd89e300e6 0x4223800b1872 0x1ce23c82648003)))) (q (q (q (w 0x1ca0b6c5a50a21 0x182039c7bf09fa 0x2030c32b0646 0x6263d884130a8a) (w 0x1522132c20b14d9 0x87447543158ed6 0x17847c98f8d1206 0x30e41e488e90fca)) (q (w 0x104c00588ef0756 0x8741ec439986ba 0x20544078425000e 0x33bc404828f10ae) (w 0x16945c68ccb029e 0x34b41f283e307c2 0x70469481c10b36 0x15140a180078b36))) (q (q (w 0x9941cc81c10736 0x6241ed83e10826 0x7043ff43eb8f62 0x3c240b98cfe888f) (w 0x17843d689090e12 0x6240a78025088e 0x11360e0859b07b6 0x36a43848f091f41)) (q (w 0x111c2f087ad121e 0x11341d5814f004a 0x166c1f5891b01d2 0xf6c1ae83990382) (w 0x1ec40c4826507c2 0xe66015855084cb 0x3e4c0bf8c130061 0xbe4475821d1206))))) (q (q (q (q (w 0x6244738d3906be 0xfae20987b10016 0x22e2a5876b0115 0x18a41e58311079d) (w 0x1be44e689dd02e6 0x22c2f087ad0e12 0xeac477825711fe 0x239c479851506ee)) (q (w 0x2c1f58c3911d2 0x379a045c4130f62 0x22c2cd81c11be2 0x1ca12bc18904ca) (w 0x184c05b40739782 0x1cc2f28ad70f7e 0x166c211814f1636 0xb4c21140738382))) (q (q (w 0x1ca05bc1c11492 0x107c41e80b71a3a 0xe6c039c59b0382 0x99404582570382) (w 0x104c2a281430312 0x1c0c4408b8f62 0x22c00588ed116a 0x1ec420985450286)) (q (w 0xbec0428b2a800f 0xc744a389630e16 0x1c21180b700c2 0x6241058d2d121a) (w 0x7044b388b7116a 0x50c04588ed0b36 0x104c3d8800b0a8a 0x2cac3e38cbe800f)))) (q (q (q (w 0xf2c62788b702e6 0x1b44158406186c6 0x2d40598337061e 0x341c701896b14ca) (w 0x17847c98977042a 0x53c0288025088e 0x2c7403089470292 0x258c1b183c9121a)) (q (w 0xf6c1f083e307ca 0x25b445b81890416 0x2c476859b0382 0x15140a180071256) (w 0x1cc04587b10826 0x22c47688b5000e 0x15140a1800b0312 0x2c9a003c7b10826))) (q (q (w 0x48c4ba40618476 0x1ec400385450286 0x5fc79140738826 0x35dc7c980310117) (w 0x2484000821d140a 0x15140a1897500e6 0x2de20987b1000e 0x25d41f082e11319)) (q (w 0x1ec420985450286 0x48e00380b7127e 0x29b41d582e51319 0x30e44dd88d713c6) (w 0x410580b7127e 0x48c2a2814312ea 0x1ec4005890100e6 0x3212000c0070826))))))) (q (q (q (q (q (q (w 0x2ea2016c02d0076 0x91406b40738f36 0x242412188a0816f 0x1ec3688ef081af) (w 0x3b401c84408247 0x38fa0c4ca5d14da 0x1a42121c5290b0e 0x2a6212bc4370876)) (q (w 0x34f2132c4810da2 0x1ef438c85290b3a 0x1a42170c0010c6a 0x11cc17087610f66) (w 0x1ac42ce8fcd160a 0x41407a844085c3 0x4ec5c98dc115b2 0x217a172c5b30f3a))) (q (q (w 0x1e7409d82e515b2 0xfae3768b3685cb 0x2de53680f5016d 0x297450085dd079d) (w 0x39607980e4888f 0x1b343818a370cfd 0x3a3c059444d8fbe 0x11ba22cc6d11682)) (q (w 0xac624454795d2 0x169603282988b0f 0xcca314c1b71ac1 0x17bc1d2433382de) (w 0x1be42f78d868cf3 0x1aee3d487ab1e62 0x1eba38dcf2b1219 0x3d8a38ec5fb0e2a)))) (q (q (q (w 0x33fa3d9c01b0026 0x1047ac47c78bde 0x1ffe6dc83888fcb 0x2b409b8c9f1445) (w 0x4140fd84c902ee 0xf2407a8c5114da 0x4041b1891b075a 0x20761aa8370902b)) (q (w 0xe9240fcceb0f59 0x17ec2f7890b189e 0x1d4156485f8bfa 0x21e6330898690e3) (w 0x353a153c30f054d 0x1e6c18648c98cde 0x23ee3cb8aca861b 0x3072498c7971ee5))) (q (q (w 0x18d44da493f8bee 0x39608080e4930f 0x27024dac06d1851 0x12c76b49c180da) (w 0x2a2e2f98d1294d3 0x267254cc7971ec1 0x1e34767499d8fb2 0x2b5e0238cd89597)) (q (w 0x2f3a121c78d0485 0x1b245c74ae780da 0x15d63b9857495ff 0x2c22555c3b31555) (w 0x1e247d84b09802e 0x5463578150963b 0x265a357ca83109d 0x1b0c6ee49979d86))))) (q (q (q (q (w 0x2cf63cb8f56964f 0x347a5c2c79b185d 0xeb41724b8f86ca 0x289e3ef8a2685cb) (w 0x3d1a35dc7df0d75 0x1d747f04b938fbe 0x2c1e3c68b068ebb 0x111a08ecec30239)) (q (w 0x4240b2444786ba 0x299e3c48a6682cb 0x5ea0abc4ff02ad 0x1043a4417b8146) (w 0xbf602082fc8e93 0x1eba0bec3d302f9 0x356a273c4e509ce 0xd741254ba98472))) (q (q (w 0x2ec63f08de28497 0x2c72555c7971555 0x1e3c0a84b1d8b0a 0x265e1b1899682a3) (w 0x592593c79b164d 0x1e3c0e4416580f6 0x5ee260817a8393 0x35a0bec22502f9)) (q (w 0x1b0c43c4bb39576 0x64c02b838890f3 0x114c2a84193832a 0x340c3b28388832b) (w 0x746954453831a 0x3c42b84bc38026 0xeac6e5839c8ae3 0xeac5624205840a)))) (q (q (q (w 0xe407484ca958b 0x8141bd8abb18a2 0xd741e4891b0756 0x1ba4103866c840b) (w 0x4f401c8d2a840f 0x1e741bd8abb18a2 0xe9a336c3ab158a 0x1a52374c79b04f6)) (q (w 0x592562c047008a 0xb62de86d1005a 0x9ec1198e7f132d 0x41448488a10d8e) (w 0x5963cd810101ea 0x2f2608880fd11e9 0x3425e5cc5b0f59 0x1c2c14f40d180ba))) (q (q (w 0x140c0398264979f 0x9962de83b300f6 0xc345e9c03d0879 0x198435f8b9f0cfe) (w 0x2fee3ef8b4a97eb 0x1b3c1e3c3c715b9 0x2bb63688aec980f 0x365a609c2f91b2d)) (q (w 0x228260ac37b06be 0x43400f4c198222 0x1b40a14c1b81f6 0x19fe382867e8287) (w 0x1c163bd836b087d 0xf3a60ec709135d 0x2ebc38246e58dca 0x30a61e9841e8e0b)))))) (q (q (q (q (q (w 0x129424f80d51e75 0x3abc32040d588be 0x183c3254c2b89aa 0x16462c88a7a8c97) (w 0x29ee32084d50a21 0xe241348267177d 0x397c49a4267870e 0x1aac35c86b713ae)) (q (w 0x447e493586c6 0x1dfc3d884130016 0x27342fe8f16985f 0x1f7c14f8f0b0e12) (w 0xf6c617836311ce 0x81409b8176939b 0x3d455d81051372 0x3144080891b102a))) (q (q (w 0x33444a34815875a 0x3c2c78b8746986f 0x24343ef85fd053e 0x1bb414f89169873) (w 0x3c2c4854c418896 0x3c5c3d7870b198a 0x39646208c68988b 0x217c6224c4186de)) (q (w 0x1f7c620822718b7 0x24d649a8363185e 0xf4c42f87df1889 0xf6c6178c39126a) (w 0x1f1c3d7493586c6 0x303c3858c4f0e3a 0x2c523e3c7df0442 0xf4c62d4b158fbe)))) (q (q (q (w 0x1f7c13287c706ea 0x273440a89351872 0x9961b18c2f07b6 0x3c2c14f8f171985) (w 0x248c3e3c7df0bfa 0x30bc1ed836304ca 0x4fe3ef813e84cb 0x9961f08c2f04ca)) (q (w 0x15478b8c1d053d 0xd8c7a7891d1e16 0xf6c1f082651312 0x23d2132cc2f0c6a) (w 0x71a49ac015001a 0x340a196c32d09e2 0x3fbc20f836f0eca 0x289c61744f1844e))) (q (q (w 0x289e639874e939b 0x1c5c60ecf7d0ea5 0x193c2f786070f82 0x107c18e81b51626) (w 0x14742de87df083a 0x30e637c86789627 0x4043d48f310f56 0x1bb414f4c418fbe)) (q (w 0x251c225821d0cf6 0x17f458a8cd112d6 0x1f7c35c8c41121a 0x5961d681649883) (w 0x1204170802d122d 0x24241728165124a 0xb63bf83ad0202 0x1ebc0b2c6ed1cdd))))) (q (q (q (q (w 0x25ac35b859d0896 0xb448685fd162a 0xf3a170c7df1882 0xe9420282c316b2) (w 0x1c743d785ef10be 0x2c5448583630e16 0x1f7c52f8e231726 0x1ebc14f867885cb)) (q (w 0x1eba14fc71d161a 0x112c78f86ed19be 0x2e4a42fc7df0b3a 0x242a586cf191626) (w 0x147458a890915da 0x217c58683d31726 0x99461782e105ca 0x297c4ae42e1939a))) (q (q (w 0x4042fe897719a2 0x340a172c7df1246 0xf4c7f7841f0522 0x33444ea895d0b3a) (w 0x248c4bb85fd162a 0x279c3ef82e5005a 0x273417088db137e 0x1dfc1328c2f0c6a)) (q (w 0x107c2298fbc805b 0x36f441e877f1b0a 0xd421b8cd68523 0xc7460e40358efe) (w 0x19240da85ef0846 0x2e4c2de851d0c9e 0x114c3f242e18fbe 0xa54211829b04be)))) (q (q (q (w 0x1ae43bf821d064a 0xd6442342e5907a 0xe1c69d83d90422 0x36f412f83231b2a) (w 0x112c58c86148fcb 0x1f9441e8dbd006a 0x1dfc35c829105ca 0x273409f82e505c2)) (q (w 0x181c38b8c2f0c6a 0x4fc5de877f0f7e 0x1f7c5e742e1985e 0x1f96489894d0c2b) (w 0x19dc407822107b1 0x20e438f84511126 0x1e843d1838704be 0xa4417087650ec2))) (q (q (w 0x1f9441e8dbd006a 0x1ae431a813f05ca 0x185a01ac77f185e 0x20fc3f6880b0252) (w 0xf6212fc1991086 0x88c12d825f177a 0x1d843d18389070e 0xd43de87c10eca)) (q (w 0x36f414882e50fca 0x30bc31a86b9027e 0x217c4c140358efe 0x2734617890f162a) (w 0xc04196413f805a 0x88e06187bd1a06 0x97e4bc847b12e5 0x1dfc20f84531fdd))))))))) (q (q (q (q (q (q (q (q (w 0x30bc31a8dbd107a 0x2422148c13f04ca 0xb863ef8929179e 0x114c3b28bd70ee1) (w 0x107420f80c30446 0xa443bf8dbd107a 0xb401a8c2f0c6a 0x242209fc13f04ca)) (q (w 0x35c53642239866 0x3d455d810101af 0x1f7c111871b0772 0x11bc091422387a6) (w 0xa7c42f823f1726 0x242c385833f0e3a 0xd411182e10fbe 0x30bc0168265139a))) (q (q (w 0x30bc3ef8f2b027e 0xb435d8c2e805b 0x99452f822c805b 0xd6016891d11fa) (w 0xd44ab83bd185d 0x1dfc2784035805a 0x276c1328c2f0c6a 0x29144b889f7119e)) (q (w 0xb447e80351276 0x255c02a8cd08247 0x30bc2fe86350246 0x3e62091c02d123a) (w 0x29144b8812307a6 0x23f448e80351276 0x8941ba402d805a 0x48e2f78bfa806b)))) (q (q (q (w 0x4fe38187df0f51 0x1a02111c02d185e 0x8b628b82259bd6 0x353a132c03904a9) (w 0x3c2a148c6ed1162 0x3c3414f42e186c6 0x1f7c385833f0f5e 0xb9637c83a4853f)) (q (w 0x1eac7988f2b1871 0x4180c7df0f52 0x18a4726432d8efe 0xeac48743bd99de) (w 0x13c62c3837488a7 0x372a28bc607129d 0xa404045878dce 0x2a1a014c2e305be))) (q (q (w 0x3baa040c9b711a6 0x185e17c82df8216 0x34a2314c7831c0d 0x1dc64f186bb8382) (w 0x1f343e586251ea9 0x381c4ef47e58fb2 0x277c040480b89f6 0x1a4c24584748103)) (q (w 0xf1447d448b8d32 0x211e0c78d40907f 0x20fe1b186e9107d 0x217e2c585631f49) (w 0x7a405c4fd1015 0x1c346e68b7302f6 0x236417c83431046 0x2fba0bdc0870a36))))) (q (q (q (q (w 0x1ea47bb86f90bde 0x1c363ec8b011e62 0x1812411c7d31e61 0x189c3928b5f0062) (w 0x1f4c3e687cb1eee 0x1e54411c5451046 0x3c72458c3db06ba 0x186c3208511091e)) (q (w 0x28a4444886f0dde 0x2fc4068807150e 0xcb4212814f19ee 0x179450a448f8382) (w 0x32fa247c48f1253 0x1b345a5831d17e6 0x25dc21286270e4a 0x7043e687cb1aa6))) (q (q (w 0x22c44ba87d3091e 0xf743ca83db0516 0x18ac5ac448f87be 0x1f4c48d87cd0f56) (w 0x30da458c79507b6 0x109430383251f2a 0x24ac3e981c10f9a 0xf6c24788b112ea)) (q (w 0x3b2c302448f8f2a 0x3ddc79886270e4a 0x1e543e987cd0f96 0x22c468e848e9163) (w 0xf6c38683db0a8a 0x30b437c8bee891f 0xd747bb8f310f52 0xe6a458c9730fa6)))) (q (q (q (w 0x123a50ac8d70382 0x22c43868a150ee2 0xf6c411448f87b6 0xf6c45883630f2e) (w 0x16841ed870d091e 0x1ea46258cbe891f 0x285631389dc9047 0x2f0a576cb8b0f99)) (q (w 0x17ec3d34b018036 0x1f547954b0d8e12 0x1dec2ec85429627 0x80e14280190406) (w 0x1eac3d486e31d95 0x150e2678b00850b 0x1e9c580c5e115a1 0x243a5b9cce50df2))) (q (q (w 0x1f2c303894f050a 0x1f3a142c3db0f9a 0x5bc018862d17ca 0x1ea448d83c91e12) (w 0x1ea438587ab0be6 0x2e4e2a28ac29717 0xc0414287731716 0x2f3e3e9856307b6)) (q (w 0x17cc5ebc6e30a85 0x1f2c3d58f310f52 0x3cc45eb87a897e7 0x1f2c3d58c5917af) (w 0xe9c1d5820297f7 0x1cb4137835b0742 0x1f343e586071cba 0x158c1ed85450fa6)))))) (q (q (q (q (q (w 0x1c6a101cbcf0f2e 0x1f4c3e6426f8faa 0x25d238dcd510c0e 0x80c092826f171a) (w 0x1b8c3a3426f891e 0x3a242fe87d50f4e 0x24343cb87d50f96 0x80c137896307b6)) (q (w 0xf6c57646e3891e 0x7043e989630f2e 0x80c13786e312ea 0x1532101c48f0b16) (w 0x1f4c5f9426f804e 0x22c2247c3db06ba 0x123e1ed848f0f2a 0x123c2a287d31585))) (q (q (w 0x2fea247c3db0e1a 0x123a371c7970fa6 0x1f4c576448f86ba 0x166c3ca84170e1b) (w 0x80c4b98b2512ea 0x2e2a247c48f07b6 0x158c58983db0fa6 0xc045c948b1891e)) (q (w 0x22c645883db0fa6 0x1dcc24787d30509 0x208a142c8b106b6 0xa1478587d302b6) (w 0x1dcc386482387b6 0x2c4c4ba848f0b16 0xf6c10184171046 0x80e142890d050a)))) (q (q (q (w 0xbfc4238e6518f5 0xf141d04285884a 0x1c3651c8202891f 0x82c3db8a151669) (w 0xf4c490895b159e 0x2c94101898d0e1a 0xcb4142482387b6 0xa8c1508756850b)) (q (w 0x22c61d083a7078a 0x2c944f188d70509 0x3592576c37d07b6 0x313c1b18f0b02f6) (w 0x24844ad8b1f1656 0x23644118aed07a6 0x5ee1ed8b250406 0x1c341cd8d290509))) (q (q (w 0x85c1b9439b82f6 0xaf405980b5177e 0xf6c58183c902de 0x3262386c35107ba) (w 0xe844988ced0542 0x39a2411c363107e 0x189c392863d198a 0x1f4c3e687cb0c0e)) (q (w 0x5ec1cd83d30f2a 0xa120bdc20307b6 0x277c46982031472 0x28d4577439b82f6) (w 0x2d45f780b30be6 0x2d9c5df82f30f6e 0x82c10b893d0ef2 0xf745678bbd0e1a))))) (q (q (q (q (w 0x8400689b713be 0x22ac12689ff0112 0x9361ed8dcd05f2 0x313c4118f0b0eb5) (w 0x9344c5879706c6 0x373445581490236 0xf4c48f895905f2 0x104c0a2817b0736)) (q (w 0x5ee101836d07b6 0x52c2458e5d140d 0x1fdc40b88610262 0xac18483050fe2) (w 0xd542a683ef06ea 0x1da43b5835106a6 0x26ec46b89e306e2 0x6f40db820300da))) (q (q (w 0x16840bd84170382 0x372a098c3db065a 0x3bc5f783a70e3a 0x1f2c1e483cb0dce) (w 0x262c1a787971d12 0x1f545928a3906e2 0x16840bd84170262 0x4c610183db028a)) (q (w 0xe841d382a30789 0x13ec27e862882f7 0x1b442f858b050a 0x106c4a441b79472) (w 0x263c376870b0d56 0x2dcc2f781230f4e 0x263472e8991161a 0x2b820dec20307b6)))) (q (q (q (w 0x1f92126c70b0b0e 0x139c6b242f3994e 0x1c9412688b105e6 0x1e5c1b1817b0f96) (w 0x23ec1e289310542 0x5ec2ed83ca82f7 0x1e5c3e6836318aa 0x4c40db820282f7)) (q (w 0x9363e98cd0836f 0x2e9c2f083d31292 0x1f4c62242f38406 0x4942f082f306c6) (w 0x6dc1e98149174e 0x80c098858b07b6 0x26343ea81bc836f 0x80c098837106a2))) (q (q (w 0x6f60db84170382 0x104c0a287d302f5 0x17246a8811b0382 0x348c278887d0bd2) (w 0xdc45f58a930f86 0x6dc0e08417037a 0x4c4294858b10be 0x1b41b683db0a8a)) (q (w 0xe92098c32d0406 0x1c3c57b417b8e12 0xc9453241b795d2 0x3c2427a41bd817e) (w 0xcb409889ec8407 0x3cc410187a885e7 0xd7448d8ac302e6 0x80c51c897a8407))))))) (q (q (q (q (q (q (w 0x264c2a283db05e6 0x25ec069832d0262 0xf6c2a282f30406 0x13d2069c32d0262) (w 0x3c7c4ec439b8e2a 0x1bb43818a0d18c2 0x4c438486f912d2 0xbcc10143ef865a)) (q (w 0xcb4098854507b6 0x4c47a687a68407 0x3d341f742f3865a 0xbcc19681311412) (w 0xbce098832d1406 0xbcc142c1c10509 0x34c1be89ef11c6 0xbce098832d0b42))) (q (q (w 0x3174380836316bd 0x1eac79887a912c2 0x80c4bd82f307a6 0x280c069879d07b6) (w 0x1ba2069c131065a 0x238c14242038236 0x1684196813113de 0x1eb40bf8926850b)) (q (w 0x4c419683db1236 0x168478a8bea82ff 0x4c4196817f12f6 0xf3419982f685e7) (w 0x13d444c82c30112 0x180c2f98dcd18ba 0xf4c3d6892712c2 0xf6c0bf897b05e6)))) (q (q (q (w 0x226098832d11ca 0x3c2c784870909e9 0x5fe49383db06ba 0xb0e098832d0112) (w 0x2dba17bcf8d12c1 0xa161968a39050a 0x1e9414283d305ed 0xb0c4bd80d30112)) (q (w 0xba044c131065a 0x1eac79887a90be6 0x3e475a837a805f 0xbca069c35b0756) (w 0x5fe098832d02fe 0x1eb4179c5e1174d 0x22417987aa8667 0xcb40bf897b050a))) (q (q (w 0xb844c9417f8262 0x1c0438a812509ea 0xf4c199814912c2 0xf6c49382c312f6) (w 0x2242c5817f082e 0x2924044c131065a 0x5fe673841e8263 0xe7a142c2ab0785)) (q (w 0x46c47d42ab880e 0x14743108f688587 0x1f6463142e18fb2 0xcce03c84a285e7) (w 0x1eaa1f7c5fb0cf1 0x3cac77f83ef0faa 0x1be466143ef8faa 0x2245248c3c8837))))) (q (q (q (q (w 0x1eac2f98f310f52 0xfbc0bf83ef0fa6 0x149c2c0417f8112 0x122e2908b7887df) (w 0xe861d086e90789 0x3caa1e2c61712c1 0x282449384e796de 0x4c6196817f0262)) (q (w 0x19d20bfc7d3156d 0x19c2278c2d305ae 0x26d456782590416 0x2246878d6289eb) (w 0x153410f8ace8a9b 0x1a122a6c35100da 0xc840de45878dfe 0x106c7be80270896))) (q (q (w 0x17842f987a90aa2 0x5240908f770fa6 0x2c4c2d08771029e 0x3ddc3e98f02837b) (w 0x162c0de84228b17 0x3f143d441bd8112 0x176e012806a8b17 0x2c4c3e9858b0f55)) (q (w 0x245a0dec1bd0382 0x2e1c2848925184e 0x17846a68643166e 0x24843e98f770f52) (w 0x108c18e82d305ae 0x168409880891216 0x17a618081bd02fe 0x242c338c3d31219)))) (q (q (q (w 0x17a41808ce68cf3 0x101c37141bd837a 0x8120dec1bd06c6 0xd8c1e5866d01de) (w 0xcb431a84e681df 0x186c2f28cfc89cf 0x16c444886f0aa2 0x2efc4068807004e)) (q (w 0x33dc0f581250242 0x238c16f8149029e 0x108c19089c713de 0x139c50481c10df6) (w 0x264c2d0808912c2 0x6f430b81bd065a 0x379c504405b865a 0x2514044832509ce))) (q (q (w 0xcb40de805b01a6 0x249c0de832d078a 0x395a02dc1bd065a 0x185450440d38456) (w 0x25ec04484f48457 0xcb40de89930b42 0x16c2098145077e 0x70414f8a08877f)) (q (w 0x25ec1e98961077e 0x6f4196813100b6 0x32645b3839a853f 0x2bbc0b88899047e) (w 0x28247a681db030e 0xcf4493808505f2 0x1dac13782fc83b7 0x82c1208373141a)))))) (q (q (q (q (q (w 0x31ec44e8945138e 0x2cac2d0833d016a 0x251449388e5053e 0x16c4bd83d312c2) (w 0x7041968131037a 0x251414f8b2b03b6 0xf4c4b0892711ca 0x6f4098805b12f6)) (q (w 0x8ac4b041db865a 0x16c4bd892707a6 0x8ae19681bd0262 0x315c2f08f9304c9) (w 0x31ec148828f148e 0x264c11581c11bce 0xbe40ed828b0a9a 0x25ec1e9892712c2))) (q (q (w 0x27bc098808900b6 0xcb40de89c711ca 0x22611382e880b7 0x150a098c235055d) (w 0x69a0dec7770cc6 0x39cc33f41a784f6 0x1edc7a587a883b7 0x9062f88cfe8457)) (q (w 0x1c82132c10f1215 0xb8a137c4ff1e1e 0x63c7a1429189be 0x11cc3588694831f) (w 0x3d44005429f8f06 0x6644e042e983c2 0x8ec127843e85fb 0x169c482439b969e)))) (q (q (q (w 0x228c355889e877f 0x93c11d8440878b 0x252c10e892e89bf 0x165c51d44e7934a) (w 0xf6c5fc44f58896 0x1e846d987bf1292 0x13542f5887f0fe6 0x5cc2ef86070c7a)) (q (w 0x1eb47be85c70a72 0x169c3bf8953129a 0x15364ab86010382 0x24522cbc2731611) (w 0x2b5a2efc10d01f6 0x17a62b585690256 0x380230ac5f70ac1 0xc1442646178b56))) (q (q (w 0xb2c18883ca8cdb 0x1e4c76f467f8cc6 0x2ed2373c6c70dc7 0xe7e3cb839f17b6) (w 0x28ba386c61f1c8d 0x1fbc61747158be2 0x1c0c53a471d8c6a 0x240c31a8c2f11ce)) (q (w 0x1c7638e88ed044e 0x23aa155c7970555 0x141a3adc3d30952 0x1adc71245078f36) (w 0x23ac48186ed0e3a 0x23dc7c68f930f5a 0x273448088e70eb6 0x1c764e688e70c02))))) (q (q (q (q (w 0x23b43b8c7ef1399 0xd8c1d0471d8e3a 0xf6c1f088ef0f36 0x183c2b78e0f0236) (w 0x11c423d88ff142e 0x1c74480877f0826 0x183c2b743a18ee2 0x239c3ad8e208f4b)) (q (w 0x273447c88f3114a 0x23a43b888ed1202 0xf6c101856a8fcb 0x183c6d787c10ec6) (w 0x23fc50b87770e2e 0x9ec28386a30d42 0x1ec43cd87e50d92 0x1c74480877f139a))) (q (q (w 0x1d6c47342038742 0x80c47789cd1472 0xbc2101c77111da 0x2d3c5098b4d046a) (w 0x14843aa42f18cc2 0x141e07483ca8743 0x2e5a38ec1431351 0x16923adc9110df2)) (q (w 0x17dc59445a58d6a 0x10f422085608fcb 0x133c00e80130036 0x1fbe1e98f188ac3) (w 0x19f45a68235087d 0x357233ecc070d9e 0x4ba411c0110476 0x20fe1c58387032e)))) (q (q (q (w 0x2b3242fc7d70f55 0x77e218842903be 0x142c3f5805d0929 0x12567978a871012) (w 0x4d629f81350af9 0x142e363857500e5 0x3cc07f8bbd112d 0xdc276846e8aeb)) (q (w 0x11be3678ab4806f 0x54e0b181530af9 0x15dc5a286270015 0x29a276c06d0a7a) (w 0x1e7409d8e6d15b2 0x19845be40a78766 0x22762c486288c4f 0xe2c18481290929))) (q (q (w 0x1da432e865b1df2 0xa7c5ec86970c22 0x1e0c1318473160e 0x1b2c56d429f8d7a) (w 0x1b14391874e892b 0x22c63ef86ae914b 0x11022f6c5ed1821 0x161e3ba853b0b0e)) (q (w 0x18ea37fc6ff1abd 0xefa2c6c58d0a1e 0xefe5c08a070016 0x4044fc805b1209) (w 0x21c45554775821e 0x21c61d9836504e6 0x2492469c4071029 0x161a3bac9a70eea)))))))) (q (q (q (q (q (q (w 0x12f22acc5390ab2 0x246c1e480ef1dde 0x1f2a25ec35b102a 0x2ff449245878f2a) (w 0x2d6437284c691af 0x1b961ae8a6d07ea 0x3cc452585f31249 0x331c3f087a90df2)) (q (w 0x23ce37c8a4a91c7 0xb861708a5505e5 0x52442381911435 0x16dc64641918242) (w 0x2b40f342f38a3a 0x238c3ba41e7814a 0x1dd451c89788eeb 0x169c0818904908f))) (q (q (w 0x238e492859913f2 0x65c05f80251c4d 0x5240a7841f084a 0x106a4a2c3750382) (w 0x1f4c3d782271e16 0x152c17c85e112be 0x3cc07f89f91146 0x24943ba89790206)) (q (w 0x1dac2038945120a 0x237c1b88375069e 0x1dd44bc89eb1386 0x283c47188471322) (w 0xefc4a289049147 0x237c45187b10016 0x18d403689eb1386 0xefe3ba89790826)))) (q (q (q (w 0x27e4000817f141d 0x24944af870b14ea 0x1dd44bc806d07a6 0x180c47987a89147) (w 0x228c1df48e38be6 0x2ec44d343bf8c6a 0x4c2451ca0b077e 0x1bc75b413184e6)) (q (w 0x1d54749848a91e7 0x241629080a50da2 0x269c49288e11819 0xefc4d387e1077e) (w 0xefc3f089a69293 0x25244238990929b 0x1e545888bf0908f 0xefc46b89a69293))) (q (q (w 0x238c3d548d791c2 0x18d446b81e7129a 0x79e1df89a70776 0x2eaa46bc3bb03bd) (w 0x3c746cf82db01a6 0x3d4c4fc844b09ea 0x1adc2d189c311be 0xefc4a688471146)) (q (w 0x2b32423c77512f2 0x79c2168981120a 0xd1c42389d71646 0x23841df89a7129a) (w 0x2b3452b41e7924a 0x2b32423c1d51af2 0x77c21588df8696 0x77c1d88be083bf))))) (q (q (q (q (w 0x1dd44bc88e103aa 0x24940f389431146 0xf020efc3bf134e 0x764218842d07e2) (w 0xf02451c7750696 0x2ff4215877516ba 0x228c56680b302de 0x249447081e703be)) (q (w 0x292a471c3bf134e 0x1dd41e08c8702b6 0x24940f383bf134e 0x2b3447183390852) (w 0x79c49281df1146 0x56e1df89a711c2 0xb1c1b18369050d 0xce40ad83f30e4e))) (q (q (w 0x77c4518acd11c6 0x269c49281e711c2 0x237c218415b877e 0x1f840ad41df8856) (w 0x30120adc3bf134e 0x34c42141e78b6a 0xce60158374850f 0xd8c1e443bf8f86)) (q (w 0x2abc11643f387e2 0x319a116c703146e 0x1c9e35c8bbb1cd6 0x10b239ac3190e69) (w 0xc045034775868e 0x29ac326415b82b6 0x187c386872d0e72 0x3c24165470d8bde)))) (q (q (q (w 0x16442f087ad1f1a 0x23941b180ab0792 0x2354025804d1262 0x7c48a81c10f3a) (w 0x1ce600b800d002a 0x3c2c3e1cf09099d 0x2512421ca751caa 0x17847c688b307a6)) (q (w 0xfc48a81c10b22 0x7c2c788c31196 0x239400b800d002a 0x1f0e61687c29147) (w 0x1f843d587a91e62 0x13449883631146 0x22ec3ce88d50096 0x22dc1d487389147))) (q (q (w 0x1ce645d8c511146 0x1ce445383b10015 0x1df4025804d1262 0x1f1a39cc8bb18a2) (w 0x2284081802d0cde 0x5445383b1122a 0x23941b18017001a 0x3144025804d1262)) (q (w 0x16c4218a968f8f 0x245405080ab0152 0x228400b8015001a 0x228e00b8015001a) (w 0x5c00680151141 0xd8c45148a7821e 0x1f8c79547c78f8e 0x228445d87390f8e)))))) (q (q (q (w 0x1ce600b800d002a 0x22dc7c68c291165 0x2a5c0e0810f0c02 0x7c0058001126a) (w 0x245405580a90142 0x239400b8015001a 0x343be88a10602 0xf6c1f88017002a)) (q (w 0x12c02689310e72 0xc0400547399176 0xd8c1d383f10efe 0x12c026893111ca) (w 0x24d402d88b08f8f 0xe9c1f889150f8e 0x341b1804b009a 0x19d2451c017002a))) (q (q (w 0x3b240ad86ab05a6 0x22cc46e87610846 0x2c5c0e08a490e8a 0x228c00f8f8d1f26) (w 0x24c447288d507b6 0x18043d687370dda 0x24d402d8a971506 0xe9c1f889150f8e)) (w 0x341b1804b009a 0x2ac0548017002a 0x5400688a10142 0x745802e))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1008876143438897217),(3,8264713367052251471937),(5,1144037463540572278),(9,128657491853445),(13,128657491853459),(14,128657491853475),(15,1008895386771816544),(20,663568504858268763906441035792),(22,1026937271796375576),(23,140754535293054),(24,128657692844189),(26,32988905971717),(27,125358554259597),(41,1144003376331300990),(42,141301472034900),(43,69825297104947),(45,5704785945),(48,1062977070777671843),(51,9740061028098951421956),(52,9740205143287027277828),(53,9740205152083120300036),(54,974901),(57,8523251547150365376681),(62,756688309946753156),(63,9076757450503478329478),(64,529870376669163829950157144080),(68,3984960646213118894125),(69,129207448658077),(70,864790645600100416),(72,4482927558662444386088048768786577),(74,454896551404675117),(79,14942214005766452543494),(83,968391030155321497),(87,74355727132375418844422291),(88,125909249466537),(89,95668115996806),(91,1031425481885556776),(104,1582208708279871308746537518120969),(105,119989614136321549866778630),(106,574473397201542202150809305240),(107,6789217059728581083176),(108,1031423832416919705),(114,89070979194932),(119,855784546662424728),(138,954853841182064786),(142,609122116668419432823647404168),(145,15369773275),(147,12148088985),(150,10256632915856673923090),(151,10256777031044749778962),(152,70126146975197199670255779),(154,9076770979995400216723),(159,1876193),(160,819742003801809042),(161,9371954912322101698613),(168,495452590638030889),(169,9076766473646994038937),(171,18445188629502782599727253331441336326),(172,572010484829167638),(173,1884262),(175,8560262138234951311496),(176,125909249630372),(178,8744225120830817476676),(182,831925025839616035544461680656),(186,14698250387),(189,130307833151644),(190,132042519677083008819631920249563324235782),(191,2089133),(196,9076815998948102914182),(197,123314529237294834260738094),(199,396351403905458184),(200,396364599655653401),(201,4686004453566807531547),(202,414379549934592005),(211,1148544911861538985),(213,139653010940059),(219,1153049063459692749),(222,1108011417650020556),(226,292763115857453088),(228,67103352950386161659338793),(237,70730720768154582065520845),(239,1153027619828269190),(243,64987179224166896868991112),(257,8523404651941750906904),(258,855784546662424726),(259,126459139874987),(260,4685936917165657014311),(273,116556755902488),(274,71335183677961896250147016),(277,1153038064450510932),(278,77379812776034492367773872),(283,1062949029674328227),(288,8634071639125398978600),(289,463922444504834121),(293,125906430894253),(294,17114562733),(299,531485236149411907),(303,7416487432919978786868),(306,117110136471596),(307,19608202219155280939571775580621897732),(309,10846928735012546469922),(310,10847144907794660253730),(311,38085258972452033805811718),(312,2576158204948905274243567503949862),(318,100617462030499),(320,1107985025008345222),(321,819750800968704162),(322,8597047531194147020952),(323,95811097744028966372655110),(324,106115020169380),(326,1460496911638618596537382763282436),(328,32644428570802857571622954),(334,653663775470538107444107870224),(335,17115778057366090004492059910343041030),(339,100067035119783),(340,486445391383273517),(341,1148519072331612326),(353,140200082071575),(367,1144013822027341950),(368,9408852905719020134534),(370,130306759295132),(371,737830399072475484677902450700),(372,76773209737630265895862390),(373,990896383505834138),(374,116561655046169),(376,4706091025564458097267349139038342),(377,1031448024021803206),(379,139652741709868),(380,11611168925),(382,427876053152079903),(384,225),(390,1044962120432017571),(393,1144045712696983723),(394,414379549934518323),(395,609136625549358428175966994597),(397,48380659310599),(406,8523522113),(409,70125372288515545213771921),(412,37937178124293),(413,7121298991500185804953),(427,127008962420905),(450,34088551759894),(454,2576168112700570624422408457125954),(458,69823915515782244624121992),(460,414379549934264325),(461,69823915650907828718575762),(462,855785096552431766),(463,631410175347205651039383765126),(464,9445804950007443751057),(465,981896880563921043),(466,128657491853468),(478,65799361850511292968530345949976010758),(479,396363500479750149),(482,8486529183691675041897),(483,70126147105811483663212678),(501,130299040931876),(503,9076798001593164415059),(505,12953510058),(509,9445602261084834889862),(525,15906586724),(537,89070240825411),(542,887298196832829572),(543,109412279795844),(544,950348591616016516),(545,1022406185653944452),(547,9076815997298097225874),(550,125909182480553),(553,833265448208531510),(555,11953868503918762827780),(556,60755311621173496046141574),(557,1062976521022054601),(560,8560248627436069265541),(564,954875284611965060),(565,68916889258320926755881160),(566,116561655931012),(567,8707894637617837539461),(570,179226167279687),(571,179227241021511),(572,4685909894469522038815),(574,14362935495),(575,15436677319),(576,15436792007),(581,9445795925764081000593),(583,4989948188904125261088249311592598),(586,1062975421309165769),(588,140203236565206),(590,71335072983981706570145956),(596,14295605405),(605,3579082729849251962905),(606,1035932380249383093),(607,923326993851793540),(610,454899300183744557),(611,8633945519092231610522),(612,986377388634980484),(613,1058434982672908420),(615,128657491853447),(618,436900846807654432),(621,269896318663066720822047588356),(623,8449559144797226287238),(624,663553996715348162935060037636),(627,8412580083309285474341),(629,1067478470241067140),(630,609132695986992818824632541237),(632,3837377684774114959405),(634,454916894383218724),(635,3837386664484639416328),(640,499958389288804420),(641,968378385771602073),(642,2089196),(643,12752142483),(645,8523251547150365360297),(648,1513254010118275088),(650,828761848581169176),(651,1004350551364132889),(652,864784047455862836),(658,1008921229187940496),(666,14942268070955837972498),(673,1108014165824995506),(675,1153046863161106564),(678,425898828538500578830337802265),(679,4686004479955556556838),(681,257520848090868980952139612177),(684,69218862436267560658845828),(688,8634067138275356352716),(690,292185285143130405016711774231),(696,117661972979867),(697,129207985799332),(698,50780861876043568147521589),(700,999917878962077846),(703,5192928275965058066074050271379590),(707,1153061708313059518),(709,1153044664741503072),(710,3579091739247999787025),(712,4685909894469454659609),(715,55617339989819574940057736),(719,1144013822497071230),(722,3800358068347996520473),(746,17181597867),(749,9740205152084529643529),(751,959372284619104320),(756,19608181976366408559500213862661472272),(758,579423948617331551006385995928),(778,1013428677710069956),(779,1013430876867567812),(780,14462814860124271362078),(781,12913288357382577635358),(787,1062976521021759652),(788,423386749323616326),(790,1008928926708973726),(791,1144037465621479582),(792,1144037465621446814),(793,1144036915530088606),(805,4685909891718998056985),(812,144295842289536806560234485352461299458054),(815,14499618279578013556770),(822,311984466314865304197323161606),(824,810733699196231725),(828,810742501396193341),(830,4645231413423842996449994754637958),(831,69219378796482287537242266),(833,70730720768154582065520804),(848,1071984270166769830),(850,1071982619355644073),(855,17181155412),(861,436897547668693017),(876,6789226074075533877385),(881,1148545463832297638),(882,71637009142347102015627436),(883,1148544913740472486),(884,8523251546600273944726),(890,1058473469740974251),(893,436884902143959057),(895,8449590678241492107427),(898,9076838540037930410116),(902,633902378211980694444781543558),(905,999920078253891741),(906,1053963823134998552),(909,9408947467559648272406),(910,9371954912322101182517),(911,1648378493627318318),(912,1648386740300103726),(915,77374979094002656520511524),(919,1148547113166889158),(920,9445881518899972260015),(921,9408884439714182324393),(922,1144045712696983743),(924,16576995382),(927,72241767348670681707782182),(930,135254293012615),(931,1067481769178464308),(932,14623232151585051086842252609250861065),(941,130306960523328),(942,74356870898046587466571838),(943,35666780062882019517390879),(952,815235103961128984),(954,1153027620230996128),(978,38387748641263419956707350),(985,1053962173263970376),(987,13758734493),(992,69826371108926),(993,8744752098618914521223),(994,5213210687382430502809668093681798),(995,135252212392071),(1006,905319193217540233),(1010,1843413),(1011,14351864145614343290884),(1012,14352044320389790793794),(1013,14499438098204019703812),(1014,14647012050793696116740),(1015,55529699713069),(1016,14794586003383372529668),(1017,14794766178158820032578),(1018,14610172612439680614406),(1019,15089733908562725355524),(1020,15089787958356128956422),(1023,973056536625236998775969464324),(1025,3219725),(1027,14351918195407746891782),(1028,14462598659850004201478),(1029,963835197349601359),(1030,14794640053176776130566),(1031,3219773),(1032,1049448671051579432),(1034,104465887043737),(1036,3350807),(1038,4026966035),(1039,1031445275578105908),(1041,71335072983983906331467939),(1042,864790645130338368),(1043,3219749),(1046,3252519),(1048,3350823),(1049,3219755),(1052,33551602663466231138893870),(1053,14905257468874591666192),(1054,8523472958),(1055,688330328327437770552456183826),(1056,1067472972145688600),(1057,959371186181218439),(1059,77378668915743744796598406),(1060,3350845),(1062,311984466314865308045613858822),(1063,140751716720724),(1064,89070240825351),(1066,3219805),(1067,3252549),(1069,3252551),(1070,3285319),(1071,17114562753),(1073,1148544912062947462),(1074,1053963823135326272),(1075,14610298737421724516418),(1076,262472305979671137239970709570),(1077,14499618272979467206722),(1078,15053020595190753755202),(1080,77075773301490041740353689),(1083,4686004453566807679023),(1084,127008962355369),(1085,89070240825423),(1089,1107986675685179542),(1091,1053963819376902168),(1093,900808995714924616),(1095,774708206148550700),(1099,756693807639068712),(1100,1144003375592931454),(1102,51682885673030),(1103,1026909785281298532),(1104,89070912028804),(1106,9445795944459469922480),(1107,14295670919),(1109,963859390498111574),(1112,15100780628),(1120,954852191243370580),(1122,126456052408487),(1124,15906676780),(1126,15705284821),(1128,810737003167514676),(1129,140200014946457),(1131,9445602257235738828934),(1145,70126146975193350909665413),(1146,729666712316706840),(1149,140200082071702),(1162,864780198695960640),(1165,12752167066),(1172,454916894584643661),(1176,140200014823574),(1177,819744202422255670),(1178,89070643503128),(1180,121508249370678),(1183,128657693253728),(1186,1967611632577615003521228873080838),(1188,77380661263193893487378566),(1191,423386199433338905),(1194,15772475565),(1207,7969961814379738636420),(1216,1148524018590261382),(1219,116558433886297),(1227,9076626847213192265872),(1230,1148547662855545033),(1237,74357387496987284068671666),(1238,140202028310685),(1239,1053962173800874068),(1240,8043735291420164317268),(1242,34088551882790),(1244,986377389238960260),(1246,995415925581725828),(1248,34088551882774),(1250,1026913084486623269),(1252,391847256133115929),(1254,954846692409614360),(1257,3726679198787327926313),(1262,122060489285789),(1264,17114636508),(1266,990849099404951620),(1268,8560230603689764896913),(1272,990910679573217413),(1278,135255098613907),(1280,981882586711425170),(1288,7416419876731041923208),(1290,140202431144093),(1292,436900846807425041),(1293,3468384250457521315862),(1294,3579064714899979952159),(1295,99516003549208),(1296,4058752127206357917737),(1297,52594619603403980974112900),(1298,69822255308815611099938950),(1299,5192881236357561651064624158359590),(1300,193133457167108237248782532614),(1301,140200551514246),(1302,9445804950009054306449),(1304,2150158270771006118228631549427716),(1305,3726571101399275610120),(1308,4026982453),(1310,1582191373794258791636246970105860),(1311,1026915284316102803),(1312,3984965149814423920681),(1313,486445391383207977),(1314,954862638147510356),(1315,8707687456641480106118),(1316,436884902144081945),(1318,1153061708849987767),(1319,1040457421494329517),(1320,8560320664682497769557),(1321,463904850171019305),(1324,16577446042),(1325,454896551270432813),(1326,135255098540213),(1327,292768064196681769),(1328,4058752127205888016406),(1329,104465551319197),(1330,193140408490553001469529890820),(1331,4685936913316762279977),(1332,8375812720143709257879),(1333,1013405584475758726),(1334,12349513892),(1335,9076798002144061595846),(1336,117661167190105),(1337,35667370430758769427669033),(1338,15839436957),(1339,3837319124235667931153),(1340,1004372544080232558),(1341,101553347939365898644881424),(1342,8523395679382683590806),(1343,9076770979996407218326),(1344,571992890830938160),(1345,17181614237),(1346,74356833937021490886369432),(1347,2150158270771006118235229424582662),(1348,121510330458156),(1349,125908779638941),(1350,833265447134036008),(1351,8412440461270913384512),(1352,7379512873936181411912),(1354,9445746396616225005728),(1355,954858789118541908),(1356,140202900865207),(1357,70126146975197199200444552),(1358,954856040003436596),(1359,58337054131054968682258568),(1360,69218419556783805007446152),(1361,17181745325),(1362,97318120980524),(1363,7121258459103539544200),(1364,140203102052525),(1365,9408663734191557648528),(1366,140203236532439),(1368,29319919509874975954878481),(1369,55531176370249),(1371,2097325),(1372,125906430894243),(1373,101167217844387),(1374,572022030372397118),(1375,869292046204256390),(1376,486445391383535689),(1378,531481937547378695),(1379,74355727132375418508853392),(1380,7010591510957722460310),(1381,463926292795432998),(1382,106115691053190),(1383,3691421732),(1384,6174728277),(1385,574469467638996418572978274436),(1386,56631627382820),(1387,3763460089245669244944),(1388,9076626847213192241302),(1389,8707908163813708046537),(1390,8560320698775009566884),(1391,8523368657784919367830),(1393,14462634679850527547410),(1394,468429892288585764),(1395,30240126844950),(1397,9408668240540568117401),(1399,120407261945996),(1400,101167217877155),(1401,1152974837229748256),(1402,9445804949459567378647),(1403,1062977070912282820),(1404,9408812373323179147414),(1405,963859391236481110),(1406,801729254693929094),(1407,69823436044571310682349701),(1408,14831771733),(1410,3732416491514034475475223639154761),(1413,130305013612608),(1415,8560118009301034098824),(1418,123708548292761),(1419,572024229395619902),(1420,499958389490360388),(1421,35738288791561),(1422,572010484829167686),(1424,571992890495377430),(1427,8523427186985137283222),(1430,70126220906306276448059542),(1431,1153027618821636249),(1432,106115020169379),(1433,35667370430758769427734575),(1435,59380540940324),(1436,7785057475544413298758),(1437,106114751643782),(1438,9445881501854051991686),(1439,129208187396292),(1440,97318121750662),(1441,990912329042010308),(1442,9076811514592278274246),(1443,1108014716520554694),(1444,1153052362263036112),(1445,17181745372),(1446,8560320698775009304709),(1447,1040457422299799716),(1448,797232802361991302),(1449,135255098540195),(1450,106115020128409),(1451,995382389537726610),(1453,1148544913740734662),(1454,12953510042),(1455,74357571977933870901641378),(1456,3800484178484351311913),(1457,1153048513569521864),(1458,1040457422434017446),(1459,129204227440780),(1460,83019033739289),(1461,8560320698774203957381),(1462,40134926082070),(1463,17248010336),(1464,819741454112309292),(1466,65965048824849939653355528919397318662),(1467,9076653869361651851427),(1469,869299194036486193),(1471,1053968221718880453),(1473,396356902134743065),(1474,8523427203480563409065),(1475,454916894853079113),(1476,3837377679278167588900),(1479,1107989974220038294),(1480,3579096243397449687062),(1482,382836206641291283),(1483,1053963821725753408),(1484,959376132909768850),(1485,1108009767576985747),(1486,2398315445104255746056),(1487,129757876101284),(1488,2089189),(1489,1031430429688086697),(1490,125909249663177),(1491,50583374045209),(1492,125907236135075),(1493,217707597766700),(1494,139650124464212),(1495,135255434084515),(1496,1876161),(1497,55617266184826682099253288),(1498,1148522920622030982),(1499,127008962683081),(1500,105559827914816),(1502,55529028624425),(1503,1582191373794443236556237485244420),(1504,67626139844693),(1505,74357571964423071213961350),(1506,83017289097254),(1507,869299743725060230),(1508,959366237305110552),(1509,120960910205091),(1510,122060489269402),(1512,1802349),(1513,887299847174111366),(1514,70125113957525223174881433),(1515,1153056760577867954),(1516,4353868500592994476102),(1517,905324691513983121),(1518,11073413173),(1519,127005204226211),(1521,55529028624429),(1522,131403183644834),(1523,1017931727380078770),(1524,4990007617582793082266803685818393),(1525,414379549934452789),(1526,9445804952208547651729),(1527,1053962173935091798),(1530,71335146784458353721622662),(1531,4353827965997123420182),(1532,12752183450),(1535,129208187396260),(1536,129207985578148),(1537,71032730632416633300484259),(1539,69218862391229365362040966),(1540,32989040255012),(1541,1153052362330144913),(1542,9445602261084029558918),(1543,1026915284315185189),(1545,99517413433428),(1546,828761848245624916),(1547,1153027619761160345),(1548,959366237305143442),(1549,1008923425392271456),(1551,50583374045252),(1552,454896551404675113),(1553,9445881512850846253229),(1554,1153027620231053345),(1555,9445881510651823202480),(1557,117269383594356077916061712),(1558,121510733267122),(1559,1008922873286893592),(1560,463904850171043881),(1562,1026915276597567525),(1565,35737685041188),(1566,1067476271620522080),(1567,193137990638882247014325813254),(1569,7969885235041178214486),(1571,15504023748),(1572,14647012061241271173124),(1574,129205368406189),(1575,129205368447149),(1577,8191327264457341984921),(1579,414377898519330841),(1582,12752101539),(1586,17114505373),(1588,486445941139071012),(1589,1031445275377049801),(1590,8449410519962276364451),(1591,31435797948646749693878342),(1594,3837386668332527419400),(1595,828762399142387766),(1596,1112518865702125732),(1597,46731391868936),(1599,35666780062882019718651929),(1600,8781695141208057897161),(1601,1081711380662852270253141444916023618783395846),(1602,8560302678878136598664),(1604,7416383839136856023180),(1605,120408536825988),(1607,67103352950441143751065734),(1608,130306759196736),(1609,1144024266716463193),(1610,12953501750),(1611,8264871011734195830873),(1613,8449622213886928822429),(1616,7099155351487940967603626408411166),(1617,3286111874179291240596150509764612),(1622,3726571092053426774024),(1624,3837170490052855488520),(1625,1582191373794258791633498526580740),(1626,74357461333478982599090322),(1629,1053962173263904832),(1630,123616244075262640916799494),(1631,1053962173263806516),(1632,50583441154067),(1633,130307833151588),(1635,1802433),(1637,436897545118228497),(1638,2576128492272046993798200480104454),(1639,17181671533),(1640,17181671597),(1641,3726638666390681493540),(1642,4353895527687310065702),(1646,123314344747336099095494722),(1647,121501941145668),(1648,100617462030500),(1650,1053962173263822902),(1652,8744225120831488237609),(1653,1067479020399394868),(1654,9076834016645281546390),(1655,119688341966159519812812806),(1657,5905784839),(1658,40878588658345829868817308748528033828),(1659,53332421574741),(1661,869295894964731967),(1663,1053962173263708200),(1664,69827176611919),(1665,572024230804463647),(1669,52232909946965),(1673,15369732269),(1674,128657692795013),(1675,17248010304),(1676,17247764559),(1677,797194311400996900),(1678,5906276419),(1681,48384216547405),(1682,973052910733338980513516994626),(1684,53332220174368),(1685,9076599814069012185220),(1687,17248010319),(1689,4353900032386247475235),(1693,468400752277372933),(1695,396352504088174609),(1698,106115154485412),(1699,486445941139087401),(1700,118479416146543790589607942),(1701,436884902009765913),(1702,15906078820),(1703,15905620012),(1704,51682885672982),(1705,130304208306228),(1706,121510330630208),(1707,3837125451857222836232),(1710,71335072983983906331328644),(1711,1062975419295498403),(1713,19607695129203419520865495694713159684),(1715,564532698138107373520033136656),(1716,17614096578917603432241712414689796112),(1717,1062976521022021796),(1718,100063477383175),(1719,50583441154115),(1720,53332488683599),(1721,125906229436460),(1722,31435318297265438485454873),(1726,396343706921345032),(1727,3837377679278167367685),(1728,1071984270166646947),(1729,1071983718397567139),(1731,1053967671761666148),(1732,47152018080079915230937104),(1734,1153061708850094302),(1735,292185285143085369019565654038),(1737,48518931464351934650942240337627774980),(1738,499956736397221924),(1739,99516675235924),(1741,4501537032622733451283),(1742,481942341511651369),(1745,1108009767845404819),(1746,4501537039771236974642),(1747,8523368657784315240595),(1749,32644834507276465109377092),(1750,463904850170945558),(1751,572024230268117079),(1752,5192928282308154978802777253994566),(1753,572024229194113079),(1754,3837386668332997222408),(1755,9777152703221035737092),(1756,14499438109751106387972),(1757,887309743919513732),(1758,4161200135),(1761,101167217877161),(1766,12751970451),(1767,55528894382085),(1768,212947450041573385342862540804),(1769,15369609373),(1770,160627567726412864958653021312499385942020),(1771,572010483352567839),(1772,436884902009823263),(1773,125909249368228),(1775,8671001134076987064454),(1776,8707908163813372436644),(1777,2097381),(1779,436884902143983641),(1780,35667370430758769427931209),(1782,7342335617775384059926),(1783,8523427204579471048872),(1784,3246847655897093898265),(1785,2150175607069896720337866078683142),(1786,1108014716453273778),(1787,33249297426088779860983830),(1791,2576170576490284032236265043787782),(1792,990910679707459780),(1795,4353854988144777797702),(1796,193141617416327572405648146436),(1797,74356907868128918665347224),(1798,15839371461),(1799,4685909892270431715390),(1800,1908956),(1803,8375794705194437501081),(1806,21103644591356310488466182758950109190),(1807,11073454133),(1810,3984965149811873849380),(1813,8117553765421515694142),(1815,436884902009708561),(1817,571992890495377446),(1818,4685936901221664596009),(1819,35667112104275346490728470),(1820,77380661339775979484528808),(1823,35667112131297494145056841),(1825,436900846807162889),(1826,140754603008159),(1828,579421832369809290518511001762),(1829,15053110669932885622814),(1832,1108014716520554662),(1833,129208120172745),(1834,1679517),(1836,3837377668281373466660),(1838,17114652862),(1846,968391031162069145),(1849,1053968221517553861),(1850,3579064702802667421704),(1851,77077212341178725563400278),(1853,90716957892709),(1855,8560118005452542083217),(1856,1108009767576944787),(1858,7969822190145161576581),(1859,1040432681274597526),(1861,982944340424173133789904551940),(1862,436889300391763993),(1864,7896071203610115440665),(1868,7951019038277249810684646955024390),(1869,1153061708849725615),(1870,140204242903215),(1871,1067448780742549666),(1872,1153027619828457648),(1874,544758907139085341769740632196),(1877,8449545644995675234437),(1878,1040457422232715464),(1880,2097245),(1881,125356473598052),(1884,8449514110450958409861),(1887,70124486732196270763475077),(1892,130857454854279),(1894,31435650374687562141933576),(1896,3579082729848782200849),(1897,7822234731705210650708),(1898,531454995149824019),(1900,1107986675685253289),(1901,995351049496338505),(1902,17181794533),(1904,819750800968704165),(1905,1107991623554752678),(1906,454911946580967497),(1907,1040457421293019305),(1908,1112518865903722660),(1910,129204563058842),(1913,14765531309),(1915,119988322805682997972582406),(1916,54429986775078),(1917,9371972910221762240575),(1919,2097387),(1922,17181663389),(1923,106115087179830),(1924,130307900031154),(1925,120409275383965),(1928,3579064689608527888401),(1929,572024230804963375),(1930,1933405),(1935,59380406591561),(1936,9445881513402414268592),(1938,1876061),(1940,116004651466837),(1944,2097357),(1945,9408947483511157735574),(1947,35666558697448435058401305),(1948,1026937274548166740),(1956,8634071638575643074644),(1958,139652808818784),(1959,121510262734932),(1960,869290396399902854),(1965,8707894651364685750405),(1966,123160135114848),(1967,17181712597),(1968,135255098540215),(1970,15369732140),(1971,125357748199465),(1979,2089180),(1981,9445795942808658911377),(1982,15906586668),(1983,9445881510651353235601),(1984,89070979194964),(1986,292763116193030185),(1990,1802413),(1991,35737685041193),(1992,995403825450491986),(1993,1876188),(2004,7895778485578060464195),(2005,531476438982516743),(2006,900805694293991495),(2011,257520848090868980952139595793),(2012,15839609045),(2019,1153051811768410208),(2024,99516272549972),(2027,92369245077544),(2029,105565264224320),(2035,783714856385847430),(2037,14765228076),(2039,1947304460244021115265403127529478),(2040,1338772745269375909803418336673796)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2480437 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3e340478aef1141 0x7a431784c10ba6 0x29fc29b85ab0b02 0x1f1c49a805b152e) (w 0x2ac05480a1009e 0xd8c1d383f1122a 0x24c400b8015001a 0x7a63a2804b009a)) (q (w 0x7a2111c05b0445 0x22820f4c8bb0e72 0x34c46e43a79f02 0x1d165d888dc8e73) (w 0x27923e3c6011141 0x111446e83c50caa 0x56c2f88e0118d6 0x15e456f87950c5e))) (q (q (w 0x2354463853714fe 0x5400f858f0b46 0x13c00b800d0096 0xf163f285830152) (w 0x23042cc830111b1 0x5c0068015078a 0x3400a83a6878b 0x22821d3c545002e)) (q (w 0x39445048a38206 0xdb400b8015001a 0x2b44621863c9177 0x23661e2804f0096) (w 0xc7421183db05d5 0x344c46e8575055a 0x82c48a83d3111e 0x2b3c0c1817903aa)))) (q (q (q (w 0x12408c815d1472 0xe9c45d88b7009a 0x7a400b8015001a 0x934447415d836a) (w 0x22ec45b8a3907a6 0x7a400b8015001a 0x340c7898c3e82f3 0x18ec47280c5000e)) (q (w 0x15e40a986070f2a 0x152c5e088d50a4e 0x232c01f88d915a2 0x51400f8785009e) (w 0xf140f480171182 0x124025815d02ce 0x1e00683a7002a 0x86446e8d13111d))) (q (q (w 0x3400a88af0aea 0x2a0a9c1e9002e 0x54c1dd891502f2 0x46456780070bc2) (w 0x22ec45b815d02ce 0x1e14024804b074e 0x5c006801503d2 0x253c0928b90800f)) (q (w 0x940f68ca28233 0xc146cb88b7159e 0x286c3b585310716 0x228405e86370ad6) (w 0x64408c814b0292 0x5c0068015024a 0x296208cc1e90f0a 0x5e6715815d87b6))))) (q (q (q (q (w 0x1bb4381867311b9 0xe1c3b087ad0d16 0x57402b87bf0f82 0x11140ad88e50356) (w 0x29fc70087990f2a 0x12c2bc860703d2 0x331c45f415d809e 0x540ae88c100b6)) (q (w 0x60e2f08017001a 0x7c0c1811911a9 0x1c49a800d002a 0x7a43c283c5002e) (w 0x140435f88dc8233 0x55c56b8ec9090a 0x36bc38b868f11c2 0x15ac0df87630a5e))) (q (q (w 0x1e941f485910c76 0xc14461803f0c1e 0x272409283510716 0x60e0f48785078a) (w 0x15f4175cf291181 0x34025801514fe 0x572280c04f002e 0x23542bc862f0ba6)) (q (w 0x13c02588e50306 0x3400a801f0152 0x1e1400b8007126a 0x14020aec11903d2) (w 0x70442641838f2a 0x52c0a48305017a 0x4940c889c90716 0x5743d8818311aa)))) (q (q (q (w 0xfc45b811706a2 0x3400a801f1196 0xf1400b8007126a 0x2f608c81e90f0a) (w 0x2e9c08bcd971141 0x57600b800d002a 0x5453f82eb1c15 0x13c00b800d0096)) (q (w 0x5e20c1c1e906fa 0x6ac317854b0ba6 0x22843ca8d9711ca 0x57446a85790306) (w 0x2a4027804b017a 0x1c49a800d002a 0x1e08c83c5002e 0x3b2478886c9115d))) (q (q (w 0x1a3c38b88e115ae 0x1dac3b1838b1b5e 0x1e942b583e707d2 0x7a4092860f0c96) (w 0xac33940bd8906 0x6fc5584119966e 0x2724336838a82bb 0x7046cb88b706a2)) (q (w 0x6440a488a1037e 0x170c2e08545017a 0x232c01f8563024a 0x1c0068015003e) (w 0x1e141e28017126a 0x1d242ed40bd83d2 0x1fec0f4814b159e 0x5e6465803f100e)))))) (q (q (q (q (q (w 0x22cc213831d05cd 0xed400280250046 0x124457806b154e 0x16451e4023809a) (w 0x1fec0f488c30046 0xfc04f8835100e 0x5a45ca814b1196 0x5e445b83d51236)) (q (w 0x1c24185ad1182 0x2f446a81e9078a 0xf6c0e088bf036a 0x6e4182880d108a) (w 0x7c49a81bf007e 0x232c00b800d002a 0xfc3d8884c8047 0x1dcc421414b9196))) (q (q (w 0xb2c16683d682d3 0x6ac31783cd099a 0x28e40a581690b02 0x171429b88a7116e) (w 0xc1440688450046 0x12c1c4838b07b6 0x2a402788cb007e 0x7a43c280070156)) (q (w 0x6e40df80bd11aa 0x7c49a88a10382 0x8e0068015002e 0x23c3bb82ef0d09) (w 0x13040c383cb079a 0x18bc46e855b0aba 0x1fd40a580d30356 0x230c465803f001a)))) (q (q (q (w 0xf6c10580a90142 0xf9c4d688988297 0x22fc00680150296 0x5c49a8acf023e) (w 0x32ca0a5c00703d2 0x7a446188cb043e 0x99c36388e082f3 0x232c36688dd1b9e)) (q (w 0xac20c1c1e91186 0x22bc0c18187868e 0x1240a589b502f2 0x6e40df81b5009a) (w 0x7c45081c1117e 0x2b3c105800d002a 0x1e1400b89350046 0x18e4104414b83d2))) (q (q (w 0x99c01584970926 0x7a446188cb136a 0xf6c0b44183837e 0x56c47286b10306) (w 0x52c2c087990f2a 0x12c29b85ad118e 0x2f446a8007009e 0x3400a801f1142)) (q (w 0x24d40118acf028e 0x7a43c283c5002e 0x1a543678a508297 0x34c23a88af11ba) (w 0x1fe43fa88611dee 0x232c01f88e507ce 0x120c10581e91186 0x5a63ed877481a7))))) (q (q (q (q (w 0x22bc1e08b7b0531 0x1ce20c1c1e906fa 0xf9c47087f516ca 0x60c0b488e501a6) (w 0x13446188cb007e 0x2b3c1b680bd11aa 0xf6c0f48785078a 0x3bdc0c388ae81a7)) (q (w 0x13402488c3007e 0x23820b4c6a90416 0xf020c1c8dd16ca 0x1f6c216842b068e) (w 0x5a43fa83e71132 0x541ed838301a6 0xdf4465803f001a 0x24d4567836d023e))) (q (q (w 0x61a069c1e9002e 0x22bc02680490da2 0x34c4da817902d3 0x82c0a588c10b8a) (w 0x6d40f48007159e 0x70445f81b9037e 0x51c0068015003e 0x34e00b89350046)) (q (w 0x1241da83471421 0x2d9446e414b809a 0x98c65988e11afe 0x13446188cb052e) (w 0x1acc0c1417983d2 0x34920c1c04d0d72 0x11d434a87670cb6 0xbfc3fc880910c2)))) (q (q (q (w 0xfc52982630532 0x61e0f488c31196 0x358c5df82ff0531 0x23746bf8211147a) (w 0x5e40c388e116ca 0x33dc0a588af0306 0x232c24185ad1182 0xf14003804d1186)) (q (w 0x6fc05e88d50f0a 0x7c0e088bf0372 0x7a408f800d002a 0x5c49a8023028e) (w 0x1712011c0d3116e 0x34c45b8023021e 0x1c00680151142 0x43c4504023802e))) (q (q (w 0x51e0328c7481a7 0x3400a87c70f59 0x2f8c46e414b802e 0x52c38587031166) (w 0x52e45388b703d2 0x5c00a800d05d5 0x2a9c1da86e482f3 0x1241ed8a53115e)) (q (w 0x56c3e181e9009a 0x1ea4798817914fa 0x1f841ae804b0f56 0x2f446a863d0c0e) (w 0x22fc00385c50046 0xf140a588c100b6 0x3400a801f126a 0x17846634179802e))))))) (q (q (q (q (q (q (w 0x16c45f81790307 0x5449a814b1182 0x2f5a0bcc017001a 0x39dc2c087c90ef2) (w 0x5444c87950fae 0x13c00b800d0096 0x178442f418791aa 0x22640c386070c7a)) (q (w 0x22fc00b800d002a 0x23720c3c3c500b6 0xb3468983d7050e 0xa320c8c8c3007e) (w 0x64445982190426 0xfc31e8e430bc2 0xfe012805b1186 0x5a6105821902d1))) (q (q (w 0x17840b48ef3111d 0x22fc00b800d002a 0x5a60f48acf00b6 0x99c3dc83830d25) (w 0x29f4251815b0d52 0x3042938767088a 0x190c2a585510a12 0x12446188cb0096)) (q (w 0x5a430381e9009e 0x47c0128187007e 0xdc463d8149159e 0x17142418179116e) (w 0x7c011814b1182 0x24d4003800d002a 0x7a43c283c5002e 0x152a011c0bd11aa)))) (q (q (q (w 0x16c45f83c50306 0x5c011876b126a 0x940698a96804b 0x22dc00b800d002a) (w 0x2ac0f4802306a2 0xe9c011c0a90142 0x198c37e849c804b 0xfe6e984cf0ae6)) (q (w 0x89c15986cf11b9 0x2b3c2f0820b02a6 0x124459816315a2 0x22844608023009a) (w 0x16fc0068015002e 0x7a401280070ac6 0xfe545803e8143 0x2ae0268049153d))) (q (q (w 0x2f614a80bf052d 0x23740558bbd115d 0x5c4508023007e 0x158c2df800d002a) (w 0x2840f48025000e 0x39201fc1e917ba 0x31e41f740a1802e 0x2aa42a5862f08d2)) (q (w 0x17cc301888f0e22 0x54c10c88dd0bc2 0x13c02588af0aea 0x3401288c10152) (w 0x1c2da8017002a 0x8c0508acf0416 0xab2025c1e9078a 0x2b3c105804b068e))))) (q (q (q (q (w 0x7a4050804d0092 0x274c3a240498046 0x7c02483bb115e 0x3401288c10142) (w 0x16d44638017002a 0xfc46a8023000e 0x5c45080230142 0x223a003c00d002a)) (q (w 0x39451c83d302fe 0x1e1400389150016 0x5c450802303d2 0x1e180800d002a) (w 0x1e7a006c6f70e99 0x1afc0ad40158d12 0x8e344847e802f 0x56a012c6890901))) (q (q (w 0x199c0ad403f8cc2 0x12e394815a8093 0x56a026c69d02b5 0x1a7c0ad404f8d46) (w 0x2a6350815a8143 0x2312055c6a702b5 0x1b140ad40bf8d12 0x52e360815a81a7)) (q (w 0x1b4a0a9c79b02b5 0x1b240ad41638d12 0x5e6361815a82d3 0x56a0c1c6c702b5) (w 0x1e4c0ad41878f32 0x6ae13d815a8323 0x56a0f4c66902b5 0x1cac0ad42098e46)))) (q (q (q (w 0x87e23d815a8423 0x56a133c27f02b5 0x1a6c0ad427584ea 0x9e613c815a84f7) (w 0x56a13fcadf02b5 0x2cb40ad428d96ca 0xbbe5a7815a85d7 0x56a180cc2702b5)) (q (w 0x1cbc0ad43058e66 0xe9e67a815a8713 0x56a1e2cd8102b5 0x35ac0ad43cd9b06) (w 0x109e22d815a87df 0x56a22dcda702b5 0x39140ad446990c6 0x11fe623815a88f7))) (q (q (w 0x56a240ce5d02b5 0x39440ad4493973e 0x133e729815a893b 0x56a280caf702b5) (w 0x32040ad45279c72 0x157665a815a8ab7 0x56a2bacbdf02b5 0x2bfc0ad457992aa)) (q (w 0x1716593815a8b7f 0x56a186c30d02b5 0x12640ad45db955a 0x18e65ad815a8933) (w 0x56a330cb8502b5 0x28940ad4667933a 0x19b67bf815a8cd3 0x56a342cbb702b5)))))) (q (q (q (q (q (w 0x1f140ad468b95ea 0x1a766fa815a8d37 0x56a34fce8702b5 0x37bc0ad46a19d5a) (w 0x1a9e527815a8d47 0x33b218bc31702b5 0xe540ad46bf8d12 0xd5e1ab815a872b)) (q (w 0x56a360cb6302b5 0x21e40ad46c3975e 0x1b1e773815a8d8b 0x56a039c07302b5) (w 0x1ba40ad46c997ea 0x1ba65a3815a8da7 0x56a382c70502b5 0x69c0ad41b7836e))) (q (q (w 0x1b8e371815a834f 0x56a373c6e702b5 0x142c0ad439b8736 0x80e101815a8a17) (w 0x56a313c62702b5 0xbc40ad4711914a 0x81e344820682b7 0xc4a178c6890979)) (q (w 0x1a2439a43138d12 0x1cb41ff87ce897b 0x325c30a88c08d13 0x10f422085830b42) (w 0x10c230ac00711ea 0x6ac0274431876a 0xcca391c18302a6 0x3df2199c6d10a42)))) (q (q (q (w 0x10cc264894507a6 0x23343d6887b10a2 0x245402d88c10996 0x10ce00381450c2a) (w 0x2a0c21987df003d 0x245402d88c11142 0x24fc2b0401f91a2 0x45a219c6350b72)) (q (w 0x7e209801f00b6 0x132c219813f0059 0x1ec400584bf0992 0x104c00f88f50efe) (w 0x32544be4117800e 0x10ce23a8d32827f 0x288a2b0c5f70c2d 0x1c0594615800e))) (q (q (w 0x185e0038acc8167 0x29aa394c00715f9 0x1c59d472b800e 0x1cce00389808e5f) (w 0x2ed239ac0071455 0x1c5e34739800e 0x1d260038c8e8e8b 0x26f225fc007097d)) (q (w 0x1c2204775800e 0x132e00384ca8883 0x13223c9c00715a5 0x1c22144c9800e) (w 0x10f6003843c8887 0x26e23ccc0071915 0x1c1fd479b800e 0x1e7e0038d2a87f7))))) (q (q (q (q (w 0x15fa3e1c0071681 0x1c6ef457f800e 0x1f1e0038dba8f8b 0x3032234c00708d1) (w 0x1c7524843800e 0x21460038b50909b 0x1fa42fc007157d 0x1c59e407f800e)) (q (w 0x19a6003866890c7 0x1a6a43cc0071ea1 0x1c140469b800e 0x62600381888503) (w 0x1b22447c007148d 0x1c22c46c9800e 0x22960038c0688b3 0x19f2453c0071785))) (q (q (w 0x1c5e9467d800e 0xe7e003839e915f 0x137a459c0071fcd 0x1c0ad44df800e) (w 0xba600382e882b7 0xb822acc0070ab1 0x1c1e342e1800e 0x22de0038948878f)) (q (w 0x211a45dc00711ad 0x1c0ef4847800e 0x1e003870c83bf 0x1c3629b81870ef5) (w 0x6415f82f91401 0xa5c1698298917f 0x1ce1d980729187 0x27d4036800116dd)))) (q (q (q (w 0x43f089a28003 0x23162f08ef28003 0x21e2463c6ed0f51 0xfe660b842907f2) (w 0x5040d681a10859 0x12c34584988283 0x1f2c60587348343 0x34c24cc04b035b)) (q (w 0x24840008fc68d17 0x12c0c181ac9197 0x446587a8835b 0x232e2dd815a8003) (w 0x61c52c81b10c61 0x1c4c3e98c1b0d86 0x1be449f8a8302e6 0x24843848c3d0a72))) (q (q (w 0x6b60c881ac8e27 0x43898f5d0f59 0x12a625489208e27 0x1bb438182a91409) (w 0x12a44ad892114ea 0x2ada000c0010e26 0xd943bd44a98fc2 0x1d3a389c1e902a6)) (q (w 0x1f841a386f90412 0x82437548d58306 0xcd442848d78092 0x3a841f88b5d0856) (w 0x5e42804335875e 0x16b470048518dfa 0x237633280b091b3 0x27d246fc5ad04fd)))))))) (q (q (q (q (q (q (q (w 0x2386480805b021e 0x2382471c6ed0a09 0x600089750202 0x2482470c04b0f91) (w 0x1c0c24940018002 0x6863e981a091cb 0x4d2480c5e113c1 0x331c4d14905843e)) (q (w 0x73439749258002 0x162c49043f987f2 0x44d187e1124a 0x162e0d8842a8003) (w 0x1b8a490c03f0ef5 0x2f52492c017007e 0x3dc3c949318776 0x1ec4528235048e))) (q (q (w 0x2f6c3a2850a914b 0x142e0d583af068e 0x87c2da8e170c71 0x19a403d847c8c73) (w 0x3b820d3c3b3034e 0x9d4373430b8616 0x1b2c56e46e783d2 0xa6402f87f4926b)) (q (w 0x54c771493f96ea 0x2be1b380ae9287 0xecc4a4c13311f5 0x61c10f8e0a929b) (w 0x25660cf8bf892ab 0x19b245bce9d116d 0x2ca1f5c48b07d6 0x240a198c33d0662)))) (q (q (q (w 0x3e4c47586ed0552 0x239c3008f8d0f5a 0x2c4838203185e 0xc6c4a2420380da) (w 0x7042d383d31a52 0x122e3dc863c867b 0x12dc13585eb0d32 0x10dc004843b095a)) (q (w 0x20244168855067a 0xbfc1f08329077a 0x7146eb8a49084a 0x34a418d805b07a6) (w 0x262d381c100da 0x4101805b0a99 0x80c00483bd9f1a 0x260a186010002))) (q (q (w 0xef60a186010779 0xd8c34e8f0b0a85 0x25fc29b879d1caa 0xf6c1f0833d1f52) (w 0x241de83d31492 0x80c2d3806d0286 0xcf400040098002 0xbdc1018009138e)) (q (w 0x16c00489fb0c02 0x313c46640098406 0x243c19e890b1f1a 0xf841ed81430012) (w 0x244c00082031492 0x3a477642f78012 0x320a1dec3631402 0x38cc1f0826304d2))))) (q (q (q (q (w 0x11e42bc83bd1272 0x17842f888cd1512 0xbdc33c83d31f1a 0xc6c02d836d0286) (w 0x80c2d381c11a52 0x2449380090002 0x25f41e285de8013 0x384439b8acf1222)) (q (w 0x252c3768227166e 0x26947c687ad0f56 0x3554004871d1f26 0x1a42004c0090e3a) (w 0x38fa0a1c4fb09fe 0x16a46ba42038b26 0xc6e2fe891885ef 0xef603686b30285))) (q (q (w 0x946358c9b0bd9 0x10de22f82f3167e 0x16dc2fa8e010049 0xbce21b845f05e6) (w 0x20f221bc05b13b6 0x2c5448c443b87c2 0x12de1a38930895b 0xecc1e98c091309)) (q (w 0x2a8415a820b12a6 0x6ca2a1c07b0562 0x202c0b7862b0272 0xa941e389db0b32) (w 0x6cc70f82b28367 0xf4c459841d07b6 0xcdc3e189531232 0x266c2a1831d067e)))) (q (q (q (w 0x1b34036807b096e 0xa962d386ba8367 0x19040da87331231 0x27bc00084fd09f2) (w 0x23e42d382a51336 0x6ce4f780010366 0x168440582e11335 0x23e417989db00b6)) (q (w 0xdb44f781b3095a 0x220d9c6cd00da 0x23e45d8899b086e 0x12dc00542e186da) (w 0x6cc3d882e1095a 0x1a6435882591396 0x13fc27d806d0286 0x2e1de89370d9a))) (q (q (w 0x2c4f386ab0285 0x1b43dd400b80da 0x2c3b084fd09fe 0xb863b483708367) (w 0x279c0d98ba113dd 0xbda005c00b0caa 0x40c48c41b38d7a 0x23e42ce89db05e7)) (q (w 0x13e427d81b305ef 0xef6005847e866f 0x276c225847f13cd 0xcdc248844505e6) (w 0x13e435e81b311f2 0x31ba0d9c00b09f6 0xef44f383378d6e 0xef62d184fb09f2)))))) (q (q (q (q (q (w 0x266c15282f311f1 0xef44ed89190e66 0x168c69481b513de 0x13ec27c849085e7) (w 0xbce17984450b46 0xbcc35b81a113cd 0x6864f786350016 0x34a43f083db1849)) (q (w 0x241a382f3907a 0x18d42d181a10f62 0x39ca0d0c1b3126e 0xd1c116844d0246) (w 0x89c3b583728247 0x12a44ef89530ad2 0x111422589db0ac2 0x48c4f386b70922))) (q (q (w 0x13f427d84f911aa 0x24dc0d080010306 0x48e036800b0366 0x22c42b0803b0225) (w 0x23e409e805b13b6 0x277c1b185030da6 0x20f43b183db0ad2 0x266c21d89851a02)) (q (w 0x1b41b68d190246 0x400584fd09f6 0x44e0d989370342 0x44e08985a905ed) (w 0x2a413c847b0165 0x1f6451685db08fa 0x60c08989ef0096 0x6cc49b84830016)))) (q (q (q (w 0x11a2089c1a10002 0x44c4e589ef0016 0x1c2400984ea8247 0x199c64286f9000e) (w 0x16c47c85bd00f6 0x6440b481231336 0x276c4f787d50016 0x1e08989cb0fca)) (q (w 0x48e0c3821f009d 0xb431a8d191ebd 0x4f64cd8007028a 0x2554073830d10f5) (w 0x87c29b8a7f13e2 0x276c4ef85f7030e 0x160c47c85a10b2a 0x1f8c0f18b2e81cf))) (q (q (w 0x5a4073813d0343 0x39e00581131396 0x4f63f185fd1529 0x24620d9c1dd1231) (w 0x44c4e581b3027a 0x272c005850a827b 0x31fc4ed41b38226 0x4f42d885b713be)) (q (w 0x68447c81b3130a 0x44c4e584fd00da 0x16fc453413d81ce 0x2d14186804910f6) (w 0x87c2d8812308b6 0x6ac2b489df06c6 0x34044c2876302a6 0x39c09e899b0876))))) (q (q (q (q (w 0x13f427d806d000e 0x2c08989cb02d2 0x1262038480800f 0x39e23482f313dd) (w 0x4f63f083471175 0x44c4e5800b01cd 0xd1c00380010b4e 0x1f0a073c13d11f2)) (q (w 0x1cd20d9c4810816 0x6cc24087d30cda 0x1c073800b0012 0x276a003c1131396) (w 0x16c42db89df1c0e 0x13f427d806d0b06 0x21ea073c1131396 0x6ce00e801b0026))) (q (q (w 0x23e4395831b0afd 0xc143f289db00b6 0xfc08989cb02d2 0x8b6003800b01ce) (w 0x56a13cc22313b5 0x8b44f782790bee 0x44c4e5816901ce 0x56a073c00b000e)) (q (w 0x27bc13c85f70b6e 0x272c0b480e70faa 0x39e00580070226 0x1eaa0adc1691195) (w 0x166431489df0d36 0x13f427d815b13b6 0x23e4004800b000e 0x266c0738001054a)))) (q (q (q (w 0x35c20adc1131396 0x214400d422d8b32 0x117c33e85ff0be2 0x178411689db0b76) (w 0x415288f902b6 0x44c4e5899b01ce 0x39e003800b007e 0x8d4428801b10f5)) (q (w 0x117c5a685ff0be2 0x56e01f816905de 0x246213cc70f084d 0x8b400042f38be6) (w 0x82c62b88f90342 0xbcc0d986fd07de 0x39c2f0815b13b6 0x44c4e5800704f2))) (q (q (w 0x1e0738cc70016 0x2b6a073c6011231 0x39c663415b8dfa 0x1f4c3ef800881cf) (w 0x2435789188013 0x2073c9db01ce 0x8245a441a19ebe 0xbde2778de085e7)) (q (w 0x2182c5b70001 0x774000431b8fc6 0xef63ea800083bb 0x21e3c7df0001) (w 0x16e400043ef8bee 0x109e2fe80008817 0x20ebc1d70001 0x144c00044378bf2))))))) (q (q (q (q (q (q (w 0x11a62fd8000889b 0x223dc6450001 0x187c00044818c42 0x12b631280008953) (w 0x225bc6230001 0x147400044eb8c8e 0x142e28f800089df 0x2289c5230001)) (q (w 0x16cc000451d8b7a 0x148e2d580008a3f 0x20f1c1e30001 0x187400045438bde) (w 0x7460e880008a9b 0x20e7c1cf0001 0x78400041e583ca 0x1586328800083c3))) (q (q (w 0x22bfc6490001 0x193c00045ab8c9a 0x16c631a86308003 0x18ba2d9c6350c59) (w 0x18d429245b78c6a 0x16e631a85c28a4b 0x17022dec6350c09 0x1f8400445bf8c6a)) (q (w 0x17061f78f4e8013 0x1a22174c0a505d1 0x16d448245c38fb6 0x68e0d189588bb7) (w 0x38fa2efc7890f49 0xec41fc45ed8f1a 0xfe62dd88a48763 0x3ba0c9c78b0325)))) (q (q (q (w 0x13040ed40ef902a 0x17be0228ff083b7 0x80a0a3c6b5028d 0x1e442f445f58f1a) (w 0x17de3c38b048bd3 0x13bc2a182f30365 0x39c2f0822d08d2 0x78c2b0422d81a6)) (q (w 0x8443aa45f98a3a 0x1eaa2fdc0b30e5e 0x276a116c7e1045a 0x16642fec8f90212) (w 0x133c0d945ff8b4e 0x2043d584690a86 0x17fc0d089db0b12 0x12ac04e809b012e))) (q (q (w 0x8b44b684b50966 0x1f8477f422d8fc2 0x18162a181b28bff 0x1f842ff87ab1e62) (w 0x1eac2f0863a8bff 0x17fc27c822d0fc2 0xa9447c422d89fa 0x266a2ffc5bb060a)) (q (w 0x362230ec22d054a 0x23e430e83bd1506 0x12ac04e809b012e 0x4244f784b50966) (w 0x13f427d889c8c3b 0x129427180128c3f 0x4046c444e3894e 0x12ac04e809b012e))))) (q (q (q (q (w 0x188647c84b50966 0x266c30e89db00b6 0x176c457461d845a 0x58423f80810476) (w 0xb430f88f9007e 0x26c04b854500b6 0x12d425984ab013a 0x7a311c22d1336)) (q (w 0x44407e8955061a 0x87c29b810911f2 0x187431189db0bfe 0x1dea2ffc22d1336) (w 0xd7c0f485951672 0x3f4084811711f2 0x266c27e84fb0222 0x188c4ed877f045a))) (q (q (w 0x16562ff89df0c3a 0x27bc21dc43b1309 0x8b44cd819102a6 0x18762408c528bff) (w 0x16562ff80d30b29 0x254c38580090d15 0x61c1108c0907a6 0x2044f78639130a)) (q (w 0x26c25584b30c3e 0x23e425a8097013a 0x1c49b80e700b6 0x8b44cd859512da) (w 0x9e41c481b28bff 0x27bc2ff8d670296 0x16d40c3821f09da 0x12ac259861f0102)))) (q (q (q (w 0x12d404b809d0136 0x266c073805b11f2 0xe262ca896d045a 0x19bc351841b0d91) (w 0x176c2768389005a 0x2040c3821f0b6a 0x151402d861f11f2 0x16544b6800701ce)) (q (w 0x26c04b822d1336 0x12d425984ab013a 0x39e70681b2800f 0x235c0a982a70151) (w 0x5c07386e90412 0x25b438180b108fe 0xfc00389cb0226 0xa9e0a9843a845b))) (q (q (w 0x1a721c4cbb11335 0x45c07383610a7e 0x11fc472803d0476 0x272c089896d0836) (w 0x359c116847d030e 0x27425584b30136 0xe2400384b5012e 0x12ac259809b1ace)) (q (w 0x39e25a8097013a 0x12cc04d88e51acd 0x12d404b809d0956 0x1dec1538388845b) (w 0x8ec264854106c2 0xfc073822d049e 0x27404d80971ace 0x25b425a84b30956)))))) (q (q (q (q (q (w 0x39e00389cb0226 0x61c29b86c300fd 0x15a4225808113b6 0x13f427d84f90922) (w 0x12ac04e809b012e 0x44c4b684b50966 0x1c4e586b70efe 0x16742fe408181ce)) (q (w 0x34043b180810b52 0x272c3bf811312da 0xd744b64081800e 0x1c4e580810226) (w 0x17c437c81b28103 0x13ec27c833681cf 0x1b046b341138b3a 0x1c4e589db0226))) (q (q (w 0x27425584b30136 0x27bc3e984b5012e 0x20469740078102 0x1ea407387aa8103) (w 0x1e00380811e62 0x150c275858b0c65 0x1d843ac81428103 0x1acc00340e7800e)) (q (w 0x17844f08d668227 0x1eec31d865513de 0x13f427f84f90286 0x12ac04e809b012e) (w 0x44c07384b50966 0x39e49b80070f02 0x276c47c81031b11 0x25c07385990b4e)))) (q (q (q (w 0x12cc255809d0136 0xa9431040e7896a 0x44e003800b12da 0x26c04b810b1b11) (w 0x12d425984ab013a 0x50e003800b12da 0x50c43d80f91b11 0x12ac04e809b012e)) (q (w 0x266c59884b50966 0x2c4b680e70226 0x11a43024007800e 0x34643d5400b800e) (w 0x3bfc0054097800e 0x1e0038d19012e 0x1f3a005c21d074d 0x1cb40594097895a))) (q (q (w 0x2762ee877a8137 0x25a073c5d90ef5 0x142c25040978e76 0x50e1d88c168227) (w 0x45a0d9c01d1c91 0x32ec00d801d0026 0x3c00c8250845b 0xa9e2398b1c854b)) (q (w 0x2efa19bc00714c9 0x1c3fa4389800e 0x10ee00388668763 0x27a248c007100d) (w 0x1c404409f800e 0x12ce003880c8957 0x21b225ac0070ff1 0x1c43544eb800e))))) (q (q (q (q (w 0x13ee00387f289f3 0x35a227ec0070fd1 0x1c43444ff800e 0x16560038a868b17) (w 0x33ba2cec0071a91 0x1c70445d9800e 0x17f60038e988bbb 0x30fa2ffc00719b9)) (q (w 0x1c65e4605800e 0x18860038dfe8c3f 0x1962311c0071fdd 0x1c5144625800e) (w 0x5f6003817c8c53 0x3872068c00701a1 0x1c518462b800e 0xa7e003829e8c5b))) (q (q (w 0x24fa317c0071289 0x22c6cb4007800e 0x258a045c971135e 0x1c0417a463198ee) (w 0x36dc03542c18582 0x115c42b843a80d7 0x28040568e9e8877 0x64447040ad82ee)) (q (w 0x36104800c8c67 0x1dea31ac85d1111 0x1a0a31cc35b02a6 0x7442fd464597fe) (w 0x10fa0f2c31b03ca 0x199441145fb8476 0x24115891c8c8f 0x2472324c6a712e2)))) (q (q (q (w 0x193e004864d8d5e 0x1eb40ba808b0b79 0x25c403088af0117 0x58428086490c9e) (w 0x273c5d286a90e06 0xa2c79c803f0d7a 0x150c4d745018d66 0xf1c5a582f30c93)) (q (w 0xfc5d2850109de 0x1acc35e8f39139e 0x8b2179c28b0d52 0x25c2280c54308d2) (w 0x17043d5464f9826 0x196644a871e8ca3 0x1f3203cc0790561 0x1492333c7950902))) (q (q (w 0x2ae4460466d814a 0x19f61db80f5020a 0x86c18f83270711 0x1940a385a51962) (w 0x13bc253468384c6 0x19461de86508d13 0x8aa345c7d30d5d 0x4944f946998012)) (q (w 0x1a64327469b8292 0x261c0e0869a8c9f 0x26242088651142a 0x15234cc8fd0826) (w 0xeac49d83251bce 0x23c4d780a30d32 0xdec08084f311fa 0x440fd87ad0f56))))))))) (q (q (q (q (q (q (q (q (w 0xc441ed82cb0062 0xf4c4b8835d079e 0x365a279c64f12ae 0xf3c27986998592) (w 0x255c1e9897106ba 0x1a641e744f38c9e 0x290c1e2469992e2 0x24ec3818e1113ee)) (q (w 0x1eb439b86ed0756 0x1a6c34584108d37 0xc40fd87ab06f6 0x29420986990596) (w 0x25c44ab83cf0146 0xb2e327895707a6 0x1eac79886f90c91 0x2bba1bdc0550f52))) (q (q (w 0x3c2c27982cb0e52 0x12b43e642cb82e6 0x3e47694411881e 0x183c2fb44f3982a) (w 0x231c59b45938b26 0x19261ad8aea8bef 0xfec75081a30e5d 0x1ac46f441a38752)) (q (w 0x1714099839487f7 0x17161ee841c872b 0x1272327c30704dd 0x1e9a345c1830356) (w 0xba45634699878e 0x9ba0f3c1e70276 0x29dc0cc83071632 0x90c5fb8acb0d22)))) (q (q (q (w 0x1a6e23986550896 0x26a41da8abb05bd 0x249c2cf890700b6 0x9145ff42df975a) (w 0x1a9e3678adc8b3f 0x13bc0eb851d0ac1 0x16c080890683af 0xbc004897b1a2e)) (q (w 0x24087897a8d6b 0xbe35a89fb005e 0xec41c4885b0865 0x3a02219c1250242) (w 0x6ac4a146b586c2 0x3f460c43af875e 0x1c061958db48d77 0x2ada38ec0091bc5))) (q (q (w 0x2bc435d47298012 0x1cae08488e68d77 0x154c396c60f1431 0x136441c45538c1e) (w 0x216c32c4733892e 0x1d8c3d0856908ee 0x183c2c78b170f82 0x2e405d86408cb3)) (q (w 0x196472187328177 0x1c5c23880a90d52 0x1a3c0ab863b04b2 0xe1c18387630ad2) (w 0x1e8450d812b00ae 0x36f42b18fa90f82 0x1e142c78b170f46 0x1413646598c1e))))) (q (q (q (q (w 0x136424b80d100ce 0x17a431087fb105e 0x18ec32c8491013e 0x1a3c05481570d52) (w 0x15a412c830708e2 0x1e8c3d08717070e 0x15c09581290ec6 0x3ea450d8b170f82)) (q (w 0x163c2b187851b7a 0x23a2002c64b0c1e 0x44447a88f11662 0x145447340578212) (w 0x2ec44a04067824e 0x27da24bc92f02af 0x29b455d824500fe 0x2a34478407f86ba))) (q (q (w 0x259203fc07f076a 0x1fc4768515827a 0x25041db80b680ff 0x1fc49588e9125e) (w 0x3c402b857080ff 0x246c1e482070ef6 0x1454495405786ba 0x19bc02b80b791da)) (q (w 0x158c00a83db00fe 0x141f087b106fa 0x267c541891080ff 0x1be438a40f18012) (w 0x1f84103c7a90f56 0x3c409e851591fa 0x3cc437c824081e3 0x24bc3f087a90f56)))) (q (q (q (w 0xf8403f80f11276 0x1a346d7407f800a 0x378c4d240f18ec2 0x240a2b8c0090483) (w 0x55c3f0813d1bc6 0x2e8c47841578ae2 0xd7424b805701b2 0x9c43558157016e)) (q (w 0x2c741c0838301e2 0xf6c30787851aa2 0x158c00a800507c2 0x1fc29487b106fa) (w 0x15e2b28270802b 0x183c3b380f10ad1 0x15e02b838a80ff 0x2de3b583810ad5))) (q (q (w 0x98c359807f00ae 0x183c2c78785002a 0x1a3c6d74015800a 0x15ac2b7838b0ec6) (w 0x1e1400a8125016e 0x56002860f0b1e 0x19d400b81831281 0x7b4354871f0dae)) (q (w 0x226c417876704da 0xfa47d5815d013e 0x36bc38b80a907ce 0x96400a856b0ec6) (w 0x11c400280b70716 0x4943c2858f0ade 0x57456b8b6d0c1e 0x163c3c281250ade)))))) (q (q (q (q (q (w 0x141f383e90c1e 0x17ac31e4057802a 0x215406cc60500ff 0x34414d872d0b3a) (w 0xfa41f0860f0b1e 0x3eda068c00507ce 0x3c6307858f0e5a 0x2b5c38f84b101a1)) (q (w 0x1d8c298852f1b5e 0xe0c6a8856b0ade 0x158c7d48057002a 0x3eac078809f1136) (w 0xfa42c7860f0f0a 0x1902068c00507ce 0x3eac0abc4890c0a 0x1b7c38f415d8c1e))) (q (q (w 0x1d8c3b38daf03ee 0x1743f5815d0ad2 0x27c44d85631f52 0x36202ec60f1f56) (w 0x3666d7871f0962 0x5767038bd90ec6 0x4a402e8ad70bd2 0x226c068838b052e)) (q (w 0x3c42ce809f10aa 0x541f383e907c2 0x1405b8fab00ae 0x1763c2858f0c1e) (w 0xcbc10d8cb10fd5 0xe0c14e80d1851e 0x2b5c2f485df0a62 0x1fec2ce83e10c1e)))) (q (q (q (w 0xfa41f38491106e 0x14a429780d881e3 0x226c42a860f0ec6 0x55c14c40d9813e) (w 0x15a4094838301a2 0x20dc07880d90ad6 0xfa41f0859d0922 0x3eac2b18fa907ce)) (q (w 0x17ac31d40d18c1e 0x364062807e81b3 0x216c44a871f0962 0x1fac0158ecd08ee) (w 0x1fda078ce4310aa 0x3b34258818b0056 0x224c23b871f0b1a 0x14bc6d780f110b2))) (q (q (w 0x15ac2b787630a62 0x390c1c1825b1aa2 0x141f380d10aa6 0x158c7d48057002a) (w 0x163c30787851f56 0xfc340402b80ba 0x25743f0884680bb 0x3d9c48189a51246)) (q (w 0xf541718d4f00ba 0xe0c149820b1dee 0x216c42484770bbe 0x36405c887d1102) (w 0x5400283e10c82 0x1e147d585631f52 0x1cb435e86b90d52 0x14a4307858f1c86))))) (q (q (q (q (w 0x3bcc4ae40b98a62 0x353c02e86b9134a 0x145202ec6b90d52 0x1eb45858d5316aa) (w 0x1ae4105805d0432 0xe0c6f680a880bb 0x178402e40d184b2 0x2e4062863d01b3)) (q (w 0xf841c686df0dae 0xa4c3da85631f52 0x54354871701a2 0x390c3968785000a) (w 0x2e6294860f0b1e 0x2e428680d90c75 0x34414983e10a52 0x1400a86a90e2e))) (q (q (w 0x163c721872d0f0a 0x197c42c40b98c1e 0x1db423b81ef0db6 0x14bc05c40c58ad2) (w 0x1ed40688293018a 0x2dc02b80150e2e 0x1af435c86a9000a 0x183c721872d0056)) (q (w 0x17205cc7850b1e 0x143431d85e10bca 0x11dc149885909f2 0x1e842b585690706) (w 0x2e46d787630f46 0xf84307872d1c86 0x3ea402b8015000a 0x1af43c2858f0ac6)))) (q (q (q (w 0x226c0ae405d8056 0x27c56b85e910aa 0xac35e805d0b3a 0x183c2c787851f56) (w 0x141f383e907c2 0x141a00ac057002a 0x1ca4607402b81d6 0x6d4579405d9762)) (q (w 0x23a43f08347085a 0x5409e80b991e2 0x141ed83e100ae 0x252a062c58f0c1e) (w 0x15c456782270e52 0x5405c80c50a32 0x141ed83e100ae 0x77a062c58f0c1e))) (q (q (w 0x246c0808b57033e 0x1f846638a8d01ea 0x17456740d1925e 0x31449780d11256) (w 0x163c02b80150172 0x141f083db0c1e 0x1ea4616841a800b 0x7405640158f56)) (q (w 0x2ecc53640578036 0x121431d40ad81fa 0x353400487a68173 0x248a068c3ef018b) (w 0xc6c3d540d9977a 0x36433780d081d7 0x1eaa068c005123a 0x34458080d98012))))))) (q (q (q (q (q (q (w 0x131455b890a81a3 0x188a078c0091246 0x55e454890b0cf2 0x55c0048aa301e1) (w 0x24441f08b210256 0x2cba078c36d000a 0x1400480f103c6 0x3460688909028a)) (q (w 0x104c18d81df1221 0x243400283b703c6 0x92c01640f181a2 0x2392095c1450212) (w 0x3d4450802d0476 0x299c0a281050212 0x24441f080d1121a 0x41408b415781e2))) (q (q (w 0x24241dc8abb01ea 0x2434078891102ae 0xf1c3d540d181a2 0x1402d80f18b82) (w 0xb920abc0d111ce 0x3cc43d487ab0a86 0x140ab89110636 0x35636580d482af)) (q (w 0x57618284ef0ac1 0x62e0f482750245 0x67e19483210761 0x77e0f0850b0001) (w 0x12040ef87390ccd 0x7be2038f0a83bf 0x2ca0fbc53b0881 0x1f1a12dc1e1039e)))) (q (q (q (w 0x174c2d9426d8076 0x9d657d891e84e3 0x37da147c6cd12ed 0x50a149cd8f0c9e) (w 0x2442b0429b8fc2 0xa76072890c8123 0x1f0c09b84050739 0x4c61d982730262)) (q (w 0x2ca197c223139d 0x3dc197438d84ee 0x2aac4ec829b1332 0x1bc098888b06ce) (w 0x25244ec439d80ea 0xa6c4cc80f7065e 0x245a197c6b10766 0x11de44583e781fe))) (q (q (w 0x1aac4ea8131065e 0x11da197c6a90d62 0xf6c53144778262 0xf4c1b7841d069e) (w 0xcfc4a88917044e 0x1bc75f433f863a 0x9cc11882ae892f 0x1fbc4a884971116)) (q (w 0x11dc4ea83b3067e 0x289a157c29b1332 0x195459b86ed0012 0x222c12c824713aa) (w 0xadc58782b50416 0xade3c080750692 0x2cc13b86d90569 0xcbc15b82af0f86))))) (q (q (q (q (w 0x8cc15942af8766 0x414445423384e6 0xb2119c3b30466 0xade55589d90212) (w 0xd6c1198075073a 0x26640a282af12d6 0x1d415b42338536 0xd6c14d8999028a)) (q (w 0x9cc3cb811c855f 0x414016888b05be 0x26641d981450212 0x1b34157835b0536) (w 0x254208eca910466 0x266411882af8fde 0x8fc15742318536 0x8c4445829b1332))) (q (q (w 0x25ac119828b1022 0x246684231823a 0x8fe48b89510c02 0xd9443883491555) (w 0xb43f7823e855f 0xf9c44582af13b2 0x1b3408e896b0462 0x51414582331022)) (q (w 0x187208ec29b1332 0x88c4f942318a3e 0x8cc081891e8467 0x8fe14d89a11406) (w 0x36e75c80db1d55 0xaaa157c51301b9 0x8fc1d9836504e6 0x45c029423f84ea)))) (q (q (q (w 0x4ec56c80f301fe 0x249a029c3b30f3a 0x23ec029891d065a 0x14e1d9813b014e) (w 0x1d747728bb90a95 0x59c01189990b06 0x1d4174899f03ce 0x26a40d580b3014e)) (q (w 0x3b64441840507b6 0x1b41b1850311f6 0x4ec14d83b312ca 0x14c04680530f3a) (w 0x7840b340538536 0x14c11f40a780ea 0x25c4111897a80a7 0x8fe008829c83cf))) (q (q (w 0x59c2dd859312d5 0x1014059807505d2 0x1df43cb81e712f6 0x14c1d98ad90d3e) (w 0x1e5c07b81e684eb 0xecc13a88d1015e 0xa7211fc403047e 0x8fe11f827584e6)) (q (w 0xecc11f8ac90539 0x25ec3cb8ed8847f 0xa6e1d98145005a 0x25c43cb815912f5) (w 0x25ac71b86c682b3 0xa763c1856308fa 0x91c06d838d0565 0xe5454d802511a2)))))) (q (q (q (q (q (w 0xecc14e807b0d9e 0x4cc08d80530ac6 0xa6c05940db826e 0x14c2c280db026e) (w 0x1a6a14dc23f12e2 0xe7c0d3811d0d5a 0x22d42b183b30726 0x25dc3c181370266)) (q (w 0x8fc029858501b6 0xf422c411d92f6 0x1aac34d896b0666 0x158c1d981a7004a) (w 0x25dc3c18137116a 0x161406d802d12f6 0x51411f897100a6 0x2ddc468829b014a))) (q (q (w 0x46c0ac81330766 0x4720acc23f00a6 0x36c0168159072e 0x25c42c2823f028a) (w 0x1ce43e840db80a6 0x1b5c73d411d8f2e 0x2d403a8293055a 0x1c5c3038611023a)) (q (w 0x11cc12c8df70ade 0x25ac0d387c31596 0x46c45a85630766 0x1ec44bb823f026e) (w 0x14c2c787830d52 0x9cc4f4411d8da2 0x16ec23084a711a2 0xad20acc0750766)))) (q (q (q (w 0x25ac56582590692 0x158c1d9802502b2 0x14c06d823f0266 0x69c0acc07512ee) (w 0x14c11f81370ac6 0x41c468411d823a 0x1e5c08e873916ee 0x36c11f81330766)) (q (w 0xecc3e182b481b7 0x164c186411d84ee 0x1bc23e896b11a2 0x158c1d9811d00f6) (w 0x1b444b5406f80a6 0x100c039c0730b26 0x4cc1d9806f06c6 0x36c4bd823f026e))) (q (q (w 0xf6c039406f80a6 0x15ac3b187bf06c6 0x1e0c11f811b0766 0x36c4bd860f0b1e) (w 0x564334407380a6 0x1bc059807500e6 0x1be11f81370766 0x1ce09888f311a1)) (q (w 0x1ca06dc3b30f86 0x39fc55540738766 0x4761d98365046a 0x4dc03786cd01b5) (w 0x472037c23f0266 0x19bc05788d1051e 0x9d41d9897b0f2e 0x1ec28e8688823b))))) (q (q (q (q (w 0x3dc111897082b3 0x19bc147813111a2 0x103c04b411d823a 0xec0f38687077a) (w 0x4dc0e78e850816 0xecc147807301b6 0x91c007866f00de 0x13e430c400f823a)) (q (w 0x682039cd231a16 0xef204bc06f078e 0x25c016897b00de 0x26a06dc00f028a) (w 0x1ce43e587cd095a 0xb44bd879700de 0x36c0078145012e 0x2440c285608137))) (q (q (w 0x2460f0807501ba 0x2b644688259015d 0xecc0aa80331596 0x25ac048803380a6) (w 0x9406e80370666 0x158c0d387c30a26 0x25ec3cb805312ee 0x3c0a28097005a)) (q (w 0x78403a80a301b6 0xaba01bc06f0136 0x78409988d10106 0xecc05185970662) (w 0xcc06e408380ea 0x14744b581a70a26 0x1e5c02989770ac6 0x51404b802d12f6)))) (q (q (q (w 0x1bc0f08075001e 0x26c05180370662 0x3c04180a6801f 0xecc037809b006e) (w 0xce23e80aa801f 0x29fa01bc6d102b1 0x17c45a1406f8a46 0x29bc0d785b680eb)) (q (w 0x1ea2041c21f04fe 0xef433340918012 0x26e33286a6812f 0x15fa053c1690315) (w 0xfbc18283c709de 0x48a06dc6070c1e 0x37613381e901a6 0x2e0a08ec265128d))) (q (q (w 0xce426d41318832 0x3964712835306aa 0x157473f413386de 0x5e40d580af132e) (w 0x242a057c3b302a6 0x9aa09bc0090d5e 0x5563488695060e 0x1aba0acc5231c01)) (q (w 0xdb433c818b8012 0xef421387a68343 0x73e4648090834f 0x5720f0c72f0859) (w 0x77618d81dd086e 0x20e29b85ad0105 0x4764ab81370239 0x10ac21481d10e5d)))))))) (q (q (q (q (q (q (w 0x1acc53941378636 0x1e5403741d18f0a 0x79e0048b4a80df 0x8fe3e581b10b65) (w 0xb2132c66516a5 0x9c0a7427380b6 0x184c0ce402788ae 0x25820c9c1210326)) (q (w 0x232408e832d0a0a 0x3df42f9890a833b 0x1f4c13ac7ab0f52 0x16c0ce802d12c2) (w 0x2b3a08ec11d0a8a 0x67666087eb0732 0x3df213bc6dd1b49 0x14dc4aa427f899a))) (q (q (w 0x6e41f48192851f 0x252c3f082748327 0x1754500411d823a 0x6e63bc853d0a7e) (w 0x28e213acedb0f5d 0x25ca149cacf05a6 0x3d2214dc963000a 0xa765a58dd31dba)) (q (w 0xaae4cf87e1109d 0x2592156c0051311 0x43c15542af8012 0xacc3f082ae8567) (w 0xca155c2ab1506 0x7a41338153079a 0xabe5f685248067 0x3632159c1910931)))) (q (q (q (w 0x13e211fc725047e 0x1c8413788930c1a 0x33543488307199a 0x26ca15ac655158a) (w 0x259c6b78913021e 0x195421a8677044e 0x1bb478a86b70b46 0xb6c16a8424856f)) (q (w 0x1adc339867705bf 0xc2459942e98caa 0xcc650f88ec860b 0x239a19cc6311259) (w 0xcfe47e890718ca 0x2b1425583050839 0xd960e181bb0f02 0x23a21c6c0530661))) (q (q (w 0x40c54e43939fae 0xe5e7e8890c872b 0x2a0419f4395872a 0xe4c1c6839511de) (w 0xe362f18548867f 0xe3419f847317b1 0xd9427c87eb0a66 0x1bc415b82e90382)) (q (w 0x85416a82db0dde 0x19cc10e82270452 0x1e042d18ac50cee 0x18aa15bc6550d6e) (w 0x17ac21082d59da2 0x224c43f861f0e42 0xb6e27c84fb09d6 0x287421281c30bb9))))) (q (q (q (q (w 0x9dc070856c85d3 0x85417485ef0a62 0x1bbc36f8b3705c6 0x112c21a8ac505b6) (w 0x2f6415b844f0892 0x19542398691060e 0x1e0435b85a31596 0x15b40cc820285c7)) (q (w 0x17bc4178531013e 0x1a441838ac502aa 0x9da101c78108e6 0x1fac6dc82e98a62) (w 0x80c50e86250956 0x1a441838bd9158a 0xd963c085a308e6 0x37cc43f861f00fd))) (q (q (w 0x2cdc37784fb09d6 0xb8c194836503da 0x11242258435158a 0xc1c5ec82b7089e) (w 0x2b2c32a84730d22 0x1fe3c086b70b46 0x7b616b82d3166d 0x1c842f5848b1c1d)) (q (w 0x13ac449887f0c3e 0x12aa169c4f909f6 0x17bc50e83830df6 0x17b42b785310fd6) (w 0xb5e23985a30f02 0x21f41bf82e90fd9 0x3b440e185eb0846 0x168c41584ab04d6)))) (q (q (q (w 0xd6410142e3860e 0x17ac2988ed104ee 0x184417188550fd6 0x113c03f81ed05ae) (w 0xb4c3778b37042a 0x1a445ec8acb060e 0x10d4225844908e6 0x168c32a8ac5056e)) (q (w 0xb4c6ce87810d6e 0x11242258435158a 0x1a441838bd9056e 0x168c565865508e6) (w 0x165203fc7810d6e 0xca439085eb08f2 0x13ec16d889310fe 0x66c20f420389f2))) (q (q (w 0x554242864105a7 0x1e042d181bb1bb2 0x143c72180c885af 0x2ec19481c305b7) (w 0x221416b861b0956 0x1e042d18ac51056 0x1ffc07182768177 0x9de24281551b72)) (q (w 0x186c31e863b0832 0x12d41d8888d105a 0x2b1421a87eb0e32 0xb4c31e42d79da2) (w 0x3b4401482d70376 0x2ec40188550bd6 0x1fc2278b37042a 0x112410186df0e32)))))) (q (q (q (q (q (w 0x2b1415b84350896 0x168c3c086b70caa 0x195456282030dde 0xadc21a84490896) (w 0x2ee3c086b70b46 0x108c0cd84b51c95 0x9dc31d42038c7a 0xec4446882d0c36)) (q (w 0x80c20b81bb0c3e 0x21543f585eb1da2 0x80e38c8435158a 0x9de0dd81c30955) (w 0xf7c320848502a9 0x186c16d42d38336 0x9dc21182d30956 0xb64101882b110a))) (q (q (w 0x1bbc38c8b37042a 0x7b42278655158a 0x1adc2d184490176 0xadc225807f0f02) (w 0x108c2f582d48407 0x224c13b887f0e42 0x7b410184f909f6 0x112c32a8ac50176)) (q (w 0x168c15b84350892 0x190205dc7810d6e 0x3b4428782038b92 0x22542ec872085ab) (w 0x1db40f98cd485af 0x19042e685cb090a 0x195430682d30c7a 0xb6e3c086b70b46)))) (q (q (q (w 0x1db466a81f302a9 0x18f432085cb090a 0x9bc3dc87b507c2 0x2b1416b882d05b6) (w 0x1adc16a84b90caa 0x107a16ac5a30f02 0xadc16a842303da 0x33542e580b885ab)) (q (w 0xb740fa81f10eda 0xcfa05cc65505ce 0x105c20c80b9044e 0x20cc30587a30f7e) (w 0x70413b826f0bba 0x12e416a81bb0386 0x112c32a8ac50176 0xadc224807f089e))) (q (q (w 0x2e63c086b70b46 0x1e8c3df841705cd 0x9bc2ca85dd1066 0xad432081bb04ee) (w 0x1a3c12e8063091a 0x36741928295195a 0x168c56280b9043a 0x10d432a86b70f02)) (q (w 0x2e615b844f0892 0x2ee2e885cd0c75 0x7c60f98db904d5 0x7d62e785cb0c75) (w 0x18ec0dd861f1c95 0x13e43d085eb0c86 0xcfa05dc8550176 0x2cdc16882cf1a96))))) (q (q (q (w 0x13e437786e10112 0x113c0f8876d03ea 0x2ec2438a330d26 0x1fc05c8691090a) (w 0xadc21a844b0892 0x1e0435b8655158a 0x39d419f40898b46 0x7c659b82d1059e)) (q (w 0x38c37786e10fde 0x19540fa853509f2 0x1bbc0f886e081c7 0x80c32141f18caa) (w 0x6ec0e183b083eb 0x3840f884eb03ea 0x1db40f987eb06aa 0x20bc416883101c6))) (q (w 0x10d456280bb0112 0x1fc22784490896 0x121c51984850d26 0xadc32a80b90d22) (w 0x2263c086b70b46 0x10946ec83290955 0xbb84ee 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,9445732883617782431840),(2,69825498636343),(3,1159728594007875671700569129997916985918373894),(4,2105397),(5,40878588658308655252281199112474697769),(6,9445791439210440949862),(7,6752319071829623316532),(9,128657491853445),(10,140750240497764),(11,15638241382),(13,128657491853459),(14,128657491853475),(15,729663412841750553),(17,13423403111),(18,14362927207),(19,802211744924353257518410235929),(20,663568504858268763906441035792),(21,1556627),(22,1026937271796375576),(23,17046937726),(24,128657692844189),(25,1071974371340607590),(26,32988905971717),(27,905332388095271008),(31,15369789542),(36,17114259558),(37,17114718310),(38,9076870068534930620518),(39,9076843043636752203878),(41,100616656592982),(42,141301472034900),(43,586854308825416954438332154011),(45,5704785945),(46,106114146803749),(48,1062977070777671843),(51,101167217844248),(52,9740205143287027277828),(53,207996898847158481117142654980),(54,974901),(55,9408807868623033122912),(57,2555846082366163922524239240380446),(58,120411020501188),(60,70125113921492577663877265),(62,756688309946753156),(63,31133566534276588088336429),(64,633902075131903499753752035424),(65,628947896938628286511726772321),(68,973052004444843164961681555501),(69,584371779138185347128665735220),(70,864790645600100416),(72,1933365),(74,454896551404675117),(75,140202162503776),(77,8449568162991865888931),(78,1108009767845380251),(79,1823983139865886726),(80,9076870068534930358374),(83,968384432145981542),(84,1071984267951915110),(85,9076870065234516426854),(86,7859141737248850149416),(87,1031424931324436582),(88,125909249466537),(89,11678236816),(91,35666780062882018242256947),(92,274853822287888689918575493165),(93,970574309649210766077941096454),(94,468396903785332753),(95,100067035111527),(98,120956748857397),(104,702645663032860727),(105,15638012006),(106,69218973125754597615665304),(107,6789217059728581083176),(108,1802293),(109,959377230072111191),(110,968384433085505638),(114,89070979194932),(115,1108009768114151602),(117,14765531232),(119,104465887043753),(120,786516),(137,65289410742128094764662880),(138,954853841182064786),(139,729663412842258497),(140,3984965150914137309189),(142,1409068),(145,8560307181928007909478),(147,12148088985),(149,6789217065775693553729),(150,10256632915856673923090),(151,10256777031044749778962),(152,26599061548925217122099225),(153,257522056647681663110960414726),(154,9076770979995400216723),(155,106115624271968),(158,12953395353),(159,12214337590),(160,77378373718300618474578066),(161,140750441865369),(163,3800358072196287201305),(165,128108474212454),(168,495452590638030889),(169,16577388646),(170,5963320608758734235036160794886178),(171,85770430505015),(172,990910129817288800),(173,8671014675666288943305),(174,9445723874768790487136),(175,8560262138234951311496),(176,125909249630372),(177,1049464070926041191),(178,8744225120830817476676),(180,128106594902118),(182,831925025839616035544461680656),(186,14698250387),(188,128108473950310),(189,130307833151644),(190,16118228248874171040719107805424009222),(191,2089133),(193,15637749862),(195,16577650790),(196,1108009765496594594),(197,10536779829),(199,396351403905458184),(200,17114783846),(201,572010482681241625),(202,414379549934592005),(206,7971214781801839261864039194836998),(207,14610114067294798987270),(208,774665319758667829),(209,140750441865397),(211,140203571519584),(213,100616656707686),(214,1153061708178464870),(217,70730204146705235658997925),(219,1153049063325278310),(220,140751918489756),(222,1108011417650020556),(226,292763115857453088),(228,67103352950386161659338793),(231,15368364076),(232,495452590436704297),(235,9445723868168767873120),(237,8634121187518869840077),(238,959377234501804128),(239,633902377105076957633850843232),(240,1153027620230922398),(241,106113677860960),(242,8560226105037402456160),(243,15369732149),(244,15235047526),(246,463926291050405933),(247,1148538313785098397),(250,436899197540237344),(251,117112149655684),(258,855784546662424726),(259,140751783788568),(260,16040943718),(264,16040452198),(271,118210990497894),(273,116556756066369),(274,71335183677961896250147016),(277,1153038064450510932),(278,1053962173263904895),(280,9408807860375689306208),(281,963886877013360705),(283,1062949029674328227),(287,77380661402828574633410657),(288,140750374076480),(289,463922444504834121),(293,125906430894253),(294,17114562733),(299,531485236149411907),(301,95668317397088),(303,7416487432919978786868),(306,135255299866787),(307,100616522457190),(309,10846928735012546469922),(310,13221945523),(311,38085258972452033805811718),(312,1004424227301081185),(313,1026937271796539457),(314,9445795870783197323337),(315,14462684238689358585862),(316,125907840344166),(317,131404995551334),(318,100617462030499),(319,15906725932),(320,135252078248089),(321,819750800968704162),(322,8597047531194147020952),(323,95811097744028966372655110),(324,106115020169380),(326,1031442525658071142),(327,65289927318518904304894054),(328,32644428570802857571622954),(329,30240126935085),(333,7896026217644439642164),(334,1153047412916592724),(335,2089328376143321511229624991162374),(338,810742502202318995),(339,4685936918815998386249),(340,486445391383273517),(341,10536779840),(342,7822239212210529951828),(343,633897239908289924001361887329),(345,1153061708178980966),(347,31133566534268891171397677),(352,1058442681066487971),(353,140200082071575),(357,66196510845115251137454141),(361,1802303063642115545695522100656932495090650190946519744543),(367,490928096531488800),(368,6644269109),(370,130306759295132),(373,70125667499472766603804774),(374,116561655046169),(375,1031441426146426982),(376,855785096552554599),(377,116555279663145),(379,1044961022464073892),(380,11611168925),(382,427876053152079903),(384,9445881498006969516134),(386,4353900032388126728239),(389,819752450236145829),(390,1044943977483362406),(393,1144045712696500327),(394,414379549934518323),(395,609136625364764877852272533606),(397,17248559200),(406,8523522113),(407,7379521881134630510695),(408,83568521281560),(409,905332389907341457),(410,140750441865385),(411,21762362033678585266511876),(412,828762390618603560),(413,7121298991500185804953),(414,3578965623612744507417),(427,125906229469286),(445,14227865684),(450,34088551759894),(452,163424709612943488351884935172),(457,92364614205464),(459,85772175310900),(461,69218862391245859177250918),(464,9445804950007443751057),(465,981896880563921043),(466,128657491853468),(467,40878588658308655252281199112474664996),(471,106115154387046),(472,1783450743219552262),(478,17249067104),(479,396363500479750149),(482,1071984266945257574),(483,2105440),(501,633902376551498977442360238116),(505,12953510058),(508,8560320691627378417817),(509,4353927053985891147849),(520,9445881518896482345056),(525,15906586724),(531,14832345184),(536,9445602259984987791520),(537,10779734354274032176319467837779868041422905065476),(539,121510330343520),(541,262470492258837264976979705860),(542,108312768168068),(543,109412279795844),(544,116009349562500),(545,124805442584708),(547,9076815997298097225874),(550,114912724066400),(553,833265448208531510),(555,11953868503918762827780),(557,7969961824275611672678),(564,14832738400),(565,68916889258320926755881160),(566,116561655931012),(567,8707894637617837539461),(570,179226167279687),(572,4685909894469522038815),(573,141302211256416),(574,14362935495),(575,15369535590),(576,140202699579488),(583,4989948188904125261088249311592598),(584,1751925545827958790),(585,129757741351014),(586,1062975421309165769),(590,1108014716520022118),(596,140202699612256),(597,1765436344710070278),(601,1805968741356404742),(602,1841997538375368710),(603,122609976205408),(605,3579082729849251962905),(606,1144045712696664167),(607,112710814679172),(610,454899300183744557),(611,8633945519092231610522),(612,120407396073604),(613,129203489095812),(615,129207046316134),(618,436900846807654432),(623,1031440325292630162),(624,663553996715348162935060037636),(625,579426064126848921316006887557),(627,8412580083309285474341),(630,609132695986992818824632541237),(631,14027399264),(632,3837377684774114959405),(633,7822248249101431054420),(634,454916894383218724),(635,3837386664484639416328),(637,1806001730732261442),(638,1751958535203815490),(639,2150158273793652753701125407055888),(640,1053963821725507680),(645,114912455172192),(648,1513254010118275088),(651,1004350551364132889),(654,119310501748832),(655,119311441272928),(657,119311441764448),(659,77380661339757836468813926),(673,14832853088),(675,1153046863161106564),(678,122610245099616),(679,4686004479955556556838),(684,8449568168489692463236),(685,8781695138458540515430),(686,74357387276285060783947878),(688,9445723876418527690848),(697,129207985799332),(698,95119098536038),(700,15772000358),(703,9445732885817342951520),(707,1153061708313059518),(709,32040076413534074370097218),(712,4685909894469454659609),(719,1058473471150301353),(722,3800358068347996520473),(725,9445732885816805687392),(728,1144036915261194337),(731,1144036915529629793),(732,977398780306587745),(734,8154442781860312612961),(735,977398781111894113),(736,14831845460),(737,140202632290479),(738,292766964819296303),(746,17181597867),(748,14610393299268996825094),(749,9076766468696171503718),(762,463922444504809545),(763,140744401395748),(764,77379369959587935748825184),(765,8449505101601697841284),(766,970583378695953333385852747782),(767,15053020599040051159106),(778,6420241650806150021252),(779,12953575568),(781,12913288357382577635358),(783,15089873537195483340806),(787,1062975417483559014),(788,14811038588914364519153670),(790,262470491963644302907209203716),(791,240186966424658279866619338758),(793,140754602934374),(794,2875719),(796,1017928976789053542),(802,8560320698775345209508),(803,8707894648615839637667),(804,9408668240540769443993),(806,17181605972),(808,17113546836),(816,8449568167940607778918),(819,1153061706769350752),(822,941364485729673313),(824,810733699196231725),(830,8449563654994997223508),(831,69219378796482287537242266),(833,2109625636493197938334576721207319),(834,125908377215078),(837,1108014713231712358),(844,15839494240),(846,1108014715043725414),(848,1031440876592234598),(849,8449577170191993077862),(850,1071982619355644073),(855,17181155412),(858,1108009767576969363),(861,959367887847792796),(863,9076653868810889248871),(864,1153047412916944998),(865,135254024413286),(866,125905692598374),(867,1031433178601300070),(868,8707894635969509474406),(873,7010587004609315913830),(881,1148545463496261734),(882,71637009142347102015627436),(883,140199075274854),(884,1108014716520284262),(890,1058473469740974251),(895,8449590678241492107427),(896,31435871632023757810442248),(898,9076816013242961789030),(902,1017931727581364326),(904,9445795944457456451686),(905,115461003173990),(909,9408947467559648272406),(910,1876021),(913,1017922379719188582),(915,77374979094002656520511524),(916,1417269),(917,117110136340504),(919,12953460894),(920,9445881518899972260015),(922,17114325136),(924,140200551833744),(927,72241767348670681707782182),(930,106115691372688),(931,1067481769178464308),(932,8191327264458147430550),(941,130306960523328),(943,35666780062882019517390879),(952,815235103961128984),(954,121510733103236),(969,70125667436400930001584260),(972,14698307716),(973,120407396147332),(975,1107983375740846212),(985,1053962173263970376),(987,13758734493),(994,1058471818124632210),(995,108314177724548),(1006,905319193217540233),(1011,14351864145614343290884),(1013,14499438098204019703812),(1014,14647012050793696116740),(1015,55529699713069),(1016,14794586003383372529668),(1031,3219773),(1034,104465887043737),(1036,3350807),(1038,4026966035),(1039,1031445275578105908),(1042,864790645130338368),(1043,3219749),(1046,3252519),(1053,14905257468874591666192),(1055,688330328327437770552456183826),(1056,1067472972145688600),(1057,1153027619761234077),(1062,66498890031626628634001540),(1067,3252549),(1071,106114751733918),(1073,1153061706769293456),(1074,1053963823135326272),(1083,4686004453566807679023),(1084,106114550341785),(1091,1053963819376902168),(1095,1062950128984555677),(1099,756693807639068712),(1100,1144003375592931454),(1103,1026909785281298532),(1104,89070912028804),(1105,959355791340617860),(1109,963859390498111574),(1111,108312969625746),(1113,95668317429913),(1115,9445881518898630107280),(1119,119858714222755),(1121,3837197511650619736072),(1122,12953428061),(1123,2097261),(1124,15906676780),(1126,15705284821),(1128,810737003167514676),(1129,140200014946457),(1131,129758144053350),(1132,990910129817329860),(1134,125906229469347),(1135,7933059333877948137574),(1137,2089069),(1138,15369273446),(1146,729666712316706840),(1152,17114636381),(1162,864780198695960640),(1165,12752167066),(1168,1108011416508842086),(1170,140203101831270),(1172,454916894584643661),(1177,819744202422255670),(1178,1031448573777617060),(1190,1148518521636069523),(1191,423386199433338905),(1207,7969961814379738636420),(1219,116558433886297),(1237,74357387496987284068671666),(1240,8043735291420164317268),(1242,34088551882790),(1248,34088551882774),(1250,1026913084486623269),(1254,954846692409614360),(1262,122060489285789),(1264,17114636508),(1266,990849099404951620),(1278,135255098613907),(1290,140202431144093),(1296,4058752127206357917737),(1305,3726571101399275610120),(1308,4026982453),(1311,1026915284316102803),(1312,3984965149814423920681),(1313,486445391383207977),(1314,954862638147510356),(1316,436884902144081945),(1318,1153061708849987767),(1321,463904850171019305),(1325,454896551270432813),(1326,135255098540213),(1327,292768064196681769),(1328,4058752127205888016406),(1332,8375812720143709257879),(1334,12349513892),(1336,117661167190105),(1337,35667370430758769427669033),(1338,15839436957),(1340,1004372544080232558),(1341,101553347939365898644881424),(1343,9076770979996407218326),(1345,17181614237),(1346,74356833937021490886369432),(1349,125908779638941),(1351,8412440461270913384512),(1356,140202900865207),(1360,69218419556783805007446152),(1361,17181745325),(1362,97318120980524),(1364,140203102052525),(1369,55531176370249),(1371,2097325),(1372,125906430894243),(1374,572022030372397118),(1376,486445391383535689),(1378,531481937547378695),(1383,3691421732),(1384,6174728277),(1386,56631627382820),(1393,14462634679850527547410),(1394,468429892288585764),(1395,30240126844950),(1399,120407261945996),(1400,101167217877155),(1404,9408812373323179147414),(1413,130305013612608),(1421,35738288791561),(1422,572010484829167686),(1432,106115020169379),(1435,59380540940324),(1439,129208187396292),(1445,17181745372),(1446,8560320698775009304709),(1450,106115020128409),(1455,74357571977933870901641378),(1456,3800484178484351311913),(1459,129204227440780),(1460,83019033739289),(1461,8560320698774203957381),(1464,819741454112309292),(1471,1053968221718880453),(1473,396356902134743065),(1475,454916894853079113),(1476,3837377679278167588900),(1479,1107989974220038294),(1482,382836206641291283),(1483,1053963821725753408),(1484,959376132909768850),(1485,1108009767576985747),(1486,2398315445104255746056),(1490,125909249663177),(1492,125907236135075),(1493,217707597766700),(1496,1876161),(1502,55529028624425),(1506,83017289097254),(1508,959366237305110552),(1509,120960910205091),(1510,122060489269402),(1512,1802349),(1515,1153056760577867954),(1522,131403183644834),(1523,1017931727380078770),(1524,4990007617582793082266803685818393),(1525,414379549934452789),(1527,1053962173935091798),(1531,4353827965997123420182),(1536,129207985578148),(1537,71032730632416633300484259),(1540,32989040255012),(1541,1153052362330144913),(1545,99517413433428),(1551,50583374045252),(1552,454896551404675113),(1553,9445881512850846253229),(1557,117269383594356077916061712),(1558,121510733267122),(1560,463904850171043881),(1562,1026915276597567525),(1565,35737685041188),(1572,14647012061241271173124),(1574,129205368406189),(1582,12752101539),(1588,486445941139071012),(1589,1031445275377049801),(1590,8449410519962276364451),(1604,7416383839136856023180),(1608,130306759196736),(1609,1144024266716463193),(1616,7099155351487940967603626408411166),(1624,3837170490052855488520),(1629,1053962173263904832),(1631,1053962173263806516),(1632,50583441154067),(1633,130307833151588),(1635,1802433),(1637,436897545118228497),(1639,17181671533),(1641,3726638666390681493540),(1647,121501941145668),(1648,100617462030500),(1650,1053962173263822902),(1652,8744225120831488237609),(1653,1067479020399394868),(1657,5905784839),(1659,53332421574741),(1661,869295894964731967),(1663,1053962173263708200),(1674,128657692795013),(1675,17248010304),(1677,797194311400996900),(1678,5906276419),(1693,468400752277372933),(1695,396352504088174609),(1698,106115154485412),(1699,486445941139087401),(1702,15906078820),(1704,51682885672982),(1707,3837125451857222836232),(1710,71335072983983906331328644),(1711,1062975419295498403),(1718,100063477383175),(1719,50583441154115),(1721,125906229436460),(1726,396343706921345032),(1727,3837377679278167367685),(1731,1053967671761666148),(1737,48518931464351934650942240337627774980),(1738,499956736397221924),(1739,99516675235924),(1741,4501537032622733451283),(1745,1108009767845404819),(1749,32644834507276465109377092),(1750,463904850170945558),(1752,5192928282308154978802777253994566),(1753,572024229194113079),(1756,14499438109751106387972),(1761,101167217877161),(1766,12751970451),(1768,212947450041573385342862540804),(1769,15369609373),(1770,160627567726412864958653021312499385942020),(1771,572010483352567839),(1772,436884902009823263),(1773,125909249368228),(1777,2097381),(1779,436884902143983641),(1784,3246847655897093898265),(1792,990910679707459780),(1797,74356907868128918665347224),(1800,1908956),(1810,3984965149811873849380),(1815,436884902009708561),(1818,4685936901221664596009),(1825,436900846807162889),(1834,1679517),(1846,968391031162069145),(1849,1053968221517553861),(1861,982944340424173133789904551940),(1862,436889300391763993),(1864,7896071203610115440665),(1869,1153061708849725615),(1880,2097245),(1881,125356473598052),(1898,531454995149824019),(1902,17181794533),(1904,819750800968704165),(1908,1112518865903722660),(1910,129204563058842),(1916,54429986775078),(1917,9371972910221762240575),(1919,2097387),(1922,17181663389),(1923,106115087179830),(1924,130307900031154),(1925,120409275383965),(1930,1933405),(1935,59380406591561),(1936,9445881513402414268592),(1938,1876061),(1940,116004651466837),(1944,2097357),(1945,9408947483511157735574),(1947,35666558697448435058401305),(1948,1026937274548166740),(1958,139652808818784),(1965,8707894651364685750405),(1968,135255098540215),(1970,15369732140),(1971,125357748199465),(1979,2089180),(1981,9445795942808658911377),(1982,15906586668),(1986,292763116193030185),(1991,35737685041193),(1992,995403825450491986),(1993,1876188),(2005,531476438982516743),(2006,900805694293991495),(2012,15839609045),(2029,105565264224320),(2037,14765228076)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2480437 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x108c06482d30955 0x9ac05d81ed05b2 0x13ec3778b37042a 0x190c0fa85eb10fe) (w 0x28cc044882b04ee 0x1a443498485090e 0x1e042d18ac50172 0x112c21a86550d6e)) (q (w 0x258a044c2b70892 0x2e647783390772 0xe1c0708db915c5 0x14c05c8269070a) (w 0xe4c20e83d30662 0x2642278435158a 0x195418284230382 0x112c03f80890642))) (q (q (w 0x1fe3c086b7056e 0x1fc10e82610529 0x1fe35b80890642 0x27dc49187e11505) (w 0x1f8419a4089934a 0xbe01789268133 0x26a2056c28b0159 0x2e64be89a1000a)) (q (w 0x2ee4fd8c1f1405 0x2ec11182ad0465 0x326521811c8177 0x1d1a070c4090791) (w 0x146c3ab40e38df2 0x7ce02d88ec83e3 0x29cc530865d0711 0x90a0fac2630f1e)))) (q (q (q (w 0x80e3c684731b62 0x25aa119c21d15a9 0x15fa121c9770d6e 0x1d7a12ec4ef077a) (w 0x109c1d242618c22 0x16c4f9426b88d2 0x7a422142ad91fe 0x283414689d8856b)) (q (w 0x12c05442b79406 0x24944ea89ff043e 0x240a167c6bd0d52 0x6c21f42d180b6) (w 0x472169c01d0026 0x2a2c08e42398472 0x34277822485ab 0x17e2006c03f0986))) (q (q (w 0x17cc6a642d789de 0x1f843d587a917ae 0x48c10f87770152 0x2ec47b389ff030e) (w 0x96413186b90d52 0x3d9c10f89fe85b3 0x2dfc36042db8d72 0xbca16ecb4b08fe)) (q (w 0x26844e8805b0d0a 0xb9e00482dc85c7 0x39cc174c5f11f25 0x266402d847f05e6) (w 0xb8c0c3828d093a 0xa3a171c6bd0d52 0x27fc02d8f390b5a 0xa2c1718f67134a))))) (q (q (q (q (w 0xdf416c81450d72 0x2ca147c25904c6 0x227c09c807102be 0x4d417581e90422) (w 0x16d40c381230152 0x3d9c48189ff05b6 0x17ea038c6b90d52 0xb74004896b0d6a)) (q (w 0x1274472847f007a 0xfc0c3828d009e 0x3e4c2f9891e826b 0x8ec07a84ca82bf) (w 0x240af8973045a 0x9e42318de30fc2 0x23fc4e888e508fe 0xadc1478071026a))) (q (q (w 0x1aa41318259059e 0xba038c6b90d7a 0x1b8c03883c7000a 0x98c01f82590d52) (w 0x345d8850082bf 0x117c5a58703000a 0x1c40af802f08fe 0xfc12c86a90dc6)) (q (w 0xf1c16e400d84c6 0x2a44ec8209000a 0x964006847d0dc6 0x1c42b186bd0d52) (w 0x1eaa006c263007e 0xacc319841b0ba6 0x1ae435482630fa6 0x57e1398f388153)))) (q (q (q (w 0x1a62146c10f02ad 0x25dc52f811d0e16 0x57c1be8efb051a 0x2a450680050516) (w 0xa3603886b9001a 0xa34002843702ad 0x2a4506828b02be 0x57e03886b9001a)) (q (w 0x16ac48185171e71 0xc6c27782d702ba 0x7740ab415d800a 0x5742f08ad11e72) (w 0x13bc0af89a503ca 0x3d9c0548a0d000a 0x1aa435c8071001a 0x52006c2630516))) (q (q (w 0x563f0897706ba 0x17fc67b819509fd 0xe3c15183c280e3 0x2a615f8c5d18da) (w 0x7dc23e855d0135 0x47204dc5370a76 0x24103415d95e2 0x1be4384822c82bf)) (q (w 0x1dc40af88ec832b 0x3bfc443415f939a 0x7967bb87d303bb 0x52e127814b16d5) (w 0x4ca103c0d30ab5 0x1aac03f822707a6 0x1eac21388e68267 0x794473428d878e)))))) (q (q (q (q (q (w 0x4720f2c15f120e 0x82c03c417f82fe 0x1dea03cc6d107d6 0x23c2147c1f706ce) (w 0x239a151c1e51762 0x79447887e11086 0x1f840ee88e68567 0x77647887e10f5e)) (q (w 0x1ae40ee86ed1a8d 0x68c47641dd91d2 0xacc47887e103ba 0x7760f282a31206) (w 0x624124802b0569 0x31746a283a905e2 0x101c178418987e2 0xa8e0af88f08493))) (q (q (w 0x156c12c87170a9d 0x13e10f8187009e 0x1f8479888410f51 0x331c2f988e68567) (w 0x12d443a42b38566 0xacc0f288f0856f 0xb3e394811c83cb 0x4dc4d242d99f0a)) (q (w 0x4de529815107b6 0xb6e2d28d3b1ba1 0x2220bbc79b02ed 0x7d425a8e8d00e2) (w 0x2984090804302a2 0x2314321407184c6 0xcac0df850f134a 0x2984341811d00e2)))) (q (q (q (w 0x288417f815104c6 0x218466584b480e3 0x6fc0388474837f 0x197432d82db05fe) (w 0x1a5c02181250242 0x2884530825703a2 0x98c35987851daa 0xdb41e040718b4e)) (q (w 0xdf44d28015026e 0x28841c083db0516 0x54413186b314c2 0x27da00ac1e500e2) (w 0x5402d8efb00de 0x46c092847113fe 0x288453081510d2e 0x98c359878506fa))) (q (q (w 0x2d2a00ac1e500e2 0x6f2038c3c70b82 0x150c3ab873f0ede 0x1b2c277874d08d2) (w 0x4de1e387031696 0x2e0a0dec09f1075 0x4c40de40c38186 0x10c35986830186)) (q (w 0x35f2061c2ff0242 0x21843f584b500b2 0x484061847510b2 0x98c02182db05fe) (w 0x1b2c25340c38d66 0x4c62c182ed09de 0x1bc30387bb1925 0x160c53885370e92))))) (q (q (q (q (w 0x2d403e813101aa 0x21843f584b50042 0x160c2d4847510b2 0x11c416d82ff0186) (w 0x46c09087610cba 0x74434b8a210086 0x1e1476a8a6104ae 0x5413186b30516)) (q (w 0x494530401583ca 0x2882010c2630d66 0x3b540e8865d0186 0x8400a85a70d2e) (w 0x29840f2878504ae 0x361a00ac2630d66 0x3cc43d48c2d1e12 0x5443e9835d0f56))) (q (q (w 0x863598a2107b6 0xf240fd8039113d 0xedc1ae80f514da 0xdf40108efb134a) (w 0x28841ed8151002a 0x346c21640218d66 0x754004805d80ba 0xdf477d89a51246)) (q (w 0xf6c13180150516 0x844bb86b31442 0x7c46c3406f82a2 0x22dc392841b0696) (w 0x27fc3ca85871e66 0xa2c4ea8163053e 0x11742a340c38fae 0x148403b8d870942)))) (q (q (q (w 0x3ccc45b872514fe 0x1f5c3ca85870b6a 0x170c1388f7680ef 0xa5206ac879039a) (w 0x10b418e8341186a 0x1acc061807701aa 0x95c00a87d704c6 0x11c4530811b0086)) (q (w 0xf6c3c282630d2e 0x844bb86b31442 0x2692037c06f02a2 0x844bb806f05b2) (w 0x860e8876902a2 0x82037c1090cf9 0x15444cf40779762 0x8ec6af84450212))) (q (q (w 0x2c2c3d685e1104a 0x54400a807712ca 0x6f2061ca390042 0x35614a80bd05fe) (w 0x259417a82bf1049 0x378c34080090e96 0x1c1c06a820b1762 0x29840cb8043002a)) (q (w 0x194c3598a2104c6 0x35608e802103a2 0x86403bc07712c9 0xedc7ed413181aa) (w 0x2d5448a41639572 0x8400a813102c6 0x1da010c0df0416 0x35410c8015020a))))))) (q (q (q (q (q (q (w 0x540a28dd50042 0x2984021878504ae 0x19743b482630d66 0x8606a821b03a2) (w 0x1fac3fe8e4300d1 0x8414f81290ace 0x95c00a81450436 0x298402187850d2e)) (q (w 0x35446181d10cba 0x8635982630186 0x12cc422829307a9 0x8414a80bd05fe) (w 0x65c02180c301aa 0x1acc510826314c2 0x1de65086408043 0xa42014c6f30051))) (q (q (w 0x12bc30d863b09ba 0x122403b84170052 0x1fec40082bb00d2 0x124444488351122) (w 0x11d2014c4b3013e 0x30403180770c6a 0xa6401481c300c7 0x1c02014c3251a76)) (q (w 0x12246c9406380c6 0x1dc41f84750006 0x222440b882910c2 0x18c259809f096a) (w 0x209c117400384c6 0x106413b82951a76 0xf741f082630006 0x27e20b83708007)))) (q (q (q (w 0x122451c84150531 0x2224430807708ea 0x27c03184b3096a 0x65c02182630d66) (w 0xa031c3dd07c2 0x540a280630052 0x10c3c2869702a2 0x1da41318a61032e)) (q (w 0xf840e8865b0cba 0x1acc510802107ba 0x1fb472183b08007 0x30aa014cd3b0532) (w 0xa419584190922 0xc14f81290ace 0x65c32e802107ba 0x74434b8a210086))) (q (q (w 0x1acc3c28a6104ae 0x40c491400384c6 0x106c3d6402193ee 0x17847c980208053) (w 0x27cc49a89d08043 0x18fc30381c913fe 0x7440a886530042 0x82c2cc8583002a)) (q (w 0x163c13186b3052a 0xcac30f80030b46 0x12d435987010182 0x21841ef804707ba) (w 0xc2d1858f08ea 0x98c35987850d2e 0x2882010c6b31442 0x82c49a40478d66))))) (q (q (q (q (w 0x27440848973159e 0x5442cc89ff13e6 0x74400a85a30ca6 0x472031c0030b1e) (w 0x82c10c85f10dfe 0x22645678c6b08be 0x41c3ca897b13b2 0x2aa408e407794fe)) (q (w 0x25c44fd8acf0432 0x46c238859900ee 0x218440c883f01be 0x5142d1869708ea) (w 0x29842c78769002a 0x181c3dd82630d66 0xc2c180630392 0x1de0e887610f0a))) (q (q (w 0x27e4cf8af91351 0x27c00a806f00ed 0x1d840e486070f76 0x298408d806303a2) (w 0x1acc131869708e2 0x160c2cc80210f0a 0x2be450640218006 0x181c3dd802113ee)) (q (w 0x11c408d80630392 0x54434b8a610ec2 0x98c359878503a2 0xe00185990b06) (w 0x1252010c1511419 0x18e33789991616 0x1c0c38580c913fd 0x69c48f406f8dda)))) (q (q (q (w 0x247a03bc00300de 0x109c491409f884e 0x30c0eb89228187 0x1a5c23989d5078e) (w 0x5413186b30f0a 0x3eb434b40c38006 0x98c3598785026e 0x11cc34b40c98006)) (q (w 0x30c0d380c881ab 0x972061c00302a2 0x106c28e85430952 0x1e1406a8a4313aa) (w 0xc00a82630d66 0x1c2c08e87030dda 0x283203bc0770186 0x3544ec8151026e))) (q (q (w 0xc13186b30f0a 0x20203bc0771406 0x26942b08001076e 0x13bc084802d151e) (w 0x25dc06a89d50a3a 0x1ec41e3814513fe 0x98c35987851bc6 0x54400183c7002a)) (q (w 0x109c068400180ee 0xc00a83c705ae 0x4dc0a889a48103 0xc359808104c6) (w 0x268404f82d68103 0xc00a83c70102 0x26640f1805c8103 0xf1c359828b01aa)))))) (q (q (q (q (q (w 0x17403787a880bb 0x38d40408c3107b6 0x1e141e380770002 0x6001801504c6) (w 0x3e144648f4d0f59 0xc6c0f0405d86a2 0x283402e89a903c6 0x181c24084b70f76)) (q (w 0xf6c0e881c90ec2 0x147c3c2804702a2 0x17600a80030002 0xf6c1f0809712f5) (w 0x1740018001008e 0x1de001831a80df 0x7440e4876114f1 0xc000851f0f0a))) (q (q (w 0x199c4bd4081802a 0x402383db0102 0x259403b800300ba 0x298202ec05d00de) (w 0xa6402881670236 0x11c1ed842f063a 0x428f82630d66 0x1741db800303c6)) (q (w 0x109c02b4051802a 0x1ea47988edd0bae 0xd74551891b0f56 0x174001804707b6) (w 0x3b7428040218042 0x5441f089a50f56 0xc0288021008e 0x11e28f81c88043)))) (q (q (q (w 0x40108481002a 0x11c00040218006 0xa200ac0150006 0x11ec000854d02a2) (w 0x60108003002a 0xe4738125123d 0xbf200ac6cf07f1 0xaf408e40218336)) (q (w 0x270442f8cfa808f 0x672028c11b0272 0x19ac60140578bc2 0x1be11b811c80bb) (w 0xc7c3f6818f0761 0x32c410d8dad064e 0x1940a386830b4a 0x66c1f6406584c6))) (q (q (w 0x1a5423a894f0f72 0x212c42c805b0ed2 0xc9c00340778612 0x1dc1c581210712) (w 0x3b5410d87eb0612 0x11d2003c20d04c6 0x3be41c28695024a 0x8343f58859000e)) (q (w 0x1e1318ed50436 0x36b41c58db900ed 0x2f46ca80590866 0x16840328007052e) (w 0x98c3598ed50002 0x17c6ab40078f0a 0x17e11e811c80b3 0x472032c70b0239))))) (q (q (q (q (w 0xb3430a407785f6 0x25e166834c8103 0x942047c2cd011d 0xb34129409f859a) (w 0x30e15f811c817b 0x472064c3430239 0x2a8408e4085810a 0x3565b3811c81a3)) (q (w 0x2f9206fcc230239 0x26c408e4121859a 0x4a66e1811c824b 0x5d2098c7c50239) (w 0xb342634137859a 0x51e62e811c8273 0x4720a8c2f90239 0x2ea408e41639546))) (q (q (w 0x5d61d1811c82cf 0x4720c7c7b70239 0x223c08e419d8496 0x6f6362811c834f) (w 0x4720dfceed0239 0x93408e41c98456 0x74655b811c839b 0x4720ebc2cd09cd)) (q (w 0xcec08e405d80ba 0x78e5e5811c83c3 0x28fa0f2c2cd0cfd 0x15e408e41f1859a) (w 0x7ee16686e483eb 0x472106c5750239 0x313408e421b8ab2 0x8be16682a48457)))) (q (q (q (w 0x4720d9c2cd0365 0x4ac08e4237917e 0x8f67ad811c8257 0x472125c2c10239) (w 0xb34045424d8d76 0x946609811c8117 0x4720d0c2cd0341 0x62408e40a98152)) (q (w 0x62616889a4823b 0x4c129c01f11e9 0x155c0f142578036 0x11545c441e38a72) (w 0x6260c489f684e3 0x25f44c4805b11dd 0xa4e2db85808523 0x8fa12bc01d04ad))) (q (q (w 0x16c4e7423f899a 0x7c408a429791ee 0x106c3d4411594da 0xd4409f41f19e0a) (w 0x19b43a842a58826 0xaf65cb89108577 0x242215fc15d1049 0x30b40fd83b51486)) (q (w 0x74437686f9074a 0x1eac1ae87a91e62 0x17da0fdc7e11246 0x248c4e282c18fc2) (w 0x742166c1fb121a 0x2641528373044e 0x1f840fd890d059a 0x5da04ccbb11246)))))))) (q (q (q (q (q (q (q (w 0x3d40a381050c92 0x101c48683ad1236 0x5de28e825c828f 0xeb40958147124d) (w 0x196c039412b921a 0x17d41018bf70332 0x244c48b8fad065e 0x249c1de87970f02)) (q (w 0x243c02985290b12 0x264488805b11ce 0x14c2b18025006e 0x88c487805b11ce) (w 0xde04c89110a8a 0x3a6a039c7970821 0x51e3cb825b081a 0x9ac1d2844d0ac1))) (q (q (w 0x103439887cd0952 0x15820ccc3bd0f2e 0x1f7428581131f22 0x14a40a381990166) (w 0x77c48f80250b12 0x1cc02d88e70a3a 0x15141118927077a 0x80a012c0991222)) (q (w 0x8c448f807385c2 0x1acc01289170046 0x239c1de80371212 0x249c487879700b6) (w 0x26448885450446 0x243c3cb80728047 0x24442a28223124e 0x9648b86b10132)))) (q (q (q (w 0xde107835306dd 0x1e5c14584070d7d 0x24442a28223124e 0x14c48440738132) (w 0x9448f813b00e6 0x264488805b11ce 0x13da012c009121e 0x66c53d40738646)) (q (w 0x1cc13b84ab083e 0x1fac43987fb00d2 0x38bc01b87ed0fce 0xde2cc805b0d66) (w 0x107c17f82610955 0x2faa039c8a9084a 0x6ec0968d510c6e 0x14a43c0881300e6))) (q (q (w 0x120c01b890900a6 0x8c2cc83bf004a 0x243c4548913103a 0x264488805b11ce) (w 0x2284464846e80e7 0x84c10b894d1246 0x7ac1a9836f0416 0x4b439c871a8227)) (q (w 0x205c0398093016a 0x14c08987f10fd6 0x9424180371212 0x20740118599077e) (w 0x16c47389131152 0x88c493890f0f2e 0x8e04c89110a8a 0x16c47383ad0491))))) (q (q (q (q (w 0x88c4938023121a 0x243c04c89110a8a 0x249c1de87a88047 0x26448885450446) (w 0x12a40bb8916804b 0x35341d28ac10a86 0x16c47386f90e12 0x24442a28223124e)) (q (w 0x9601286ed0132 0x243401bc3b900cd 0x8c02d88e71472 0x5fa033c0991222) (w 0x1db2039c41d064a 0x1b7436d8529016e 0x1f3c137891f0c0e 0x1cc1ed83dd0b0e))) (q (q (w 0x24240008e2f0e2e 0x16646ec87d300ce 0x88c4938023004a 0x24443c085451152) (w 0x8740e840018132 0xa543e98de31246 0x41f08415124e 0x26448882630d66)) (q (w 0x4bc2cc829e8047 0x2c6c0c681c700d2 0xd646d6805b0846 0x36e441088130ffa) (w 0x1acc69d829914a6 0x17f41e3402584c6 0xf640e88927101e 0xc94191832b02fe)))) (q (q (q (w 0x30c45298765004a 0x448988a90046 0x8e04c89111212 0xb2012c2cf0255) (w 0x41449388a10476 0xeb41248a6d01ea 0x243c47380250ce2 0x244402d85450046)) (q (w 0xb3a011c0010132 0x239c01b890d0ce2 0x404c891100b6 0x174c17240018046) (w 0x18cc7bb87a91e62 0x9600080238fa6 0x18e4033c0ed09bd 0x247a034c03f1a8a))) (q (q (w 0x249c34e8157030e 0x3b407483f70272 0x2cc409480d70056 0x24241ae8289076a) (w 0x32c03280768057 0x60c49182b1044e 0x9641b9820b1762 0xf6c30b89b5068a)) (q (w 0xa1a039c3510002 0x89c0a483d7023e 0xd1c2168923036a 0x16841b987e11762) (w 0x244c45488e706e2 0xac486807306a2 0xae48489110002 0xaa039c53f1241)))))) (q (q (q (q (q (w 0xae4848911027a 0x249c00480650359 0x151433784c504e6 0x239c01b890d0002) (w 0x24e015805b1212 0xdbc1058d4d0c4d 0x24c49181bd07a6 0x239c01b890d06a2)) (q (w 0x4484802b00b6 0x151400486c08057 0x249c0ab891f0d46 0xac145837d0002) (w 0x239201bc923004a 0x243452e86b509be 0x55c48f8187006e 0x248c01f8025124e))) (q (q (w 0x55c48f40378002 0x24e0c88187124e 0x245c2258eb10a91 0x15a4238852701a6) (w 0x249c3e986330c0e 0xdf42c4852902ae 0xdc015828b0f0a 0x2ef401540998002)) (q (w 0x194c67440b5806e 0x243452e87a903a2 0x24443f081b9016a 0x247c012892704e6) (w 0x19bc35c80930132 0x42a2802b006e 0x47440a8114804b 0x249a015c3f10752)))) (q (q (q (w 0x16c13988e711a6 0xde012890f0a8a 0xdc48883af0055 0x9448781530a8a) (w 0x2ae4140402b8002 0x244402d88e7075a 0x243c0a9802b00d2 0x249a015c001004a)) (q (w 0x243c000832d0092 0x27143934037804a 0x239c49085a11246 0x24243f081430baa) (w 0xdc48883af07e6 0x54c1b1802b121a 0x60008025121e 0x1ec05385db0f25))) (q (q (w 0x14dc46f402582d2 0x44400f8bc88057 0x244400fc10901fa 0x3ee201bc001123a) (w 0x3ee2024c06503ea 0x111c2ea82090e6e 0x243c0a986390066 0x249c386891f02ae)) (q (w 0x64000891d0046 0x6601b835f03d2 0x55c48f85370d85 0x249c000891d0126) (w 0x14dc38240238dce 0x44000891d123e 0x243c0f4872302a6 0x36c3dd40118046))))) (q (q (q (q (w 0x312019c001123a 0xcc3b28a5b119a 0x1b4000891d0342 0x158c23e820d1222) (w 0x1a2c1e287170022 0x8c48781530e46 0x24340c186e7124e 0x2472008c1e90032)) (q (w 0x3e3c011c0010092 0x6448680111212 0x19c41ba40119222 0x4dc3224033921a) (w 0x5e45a688a10416 0x448e82191212 0xcc1138923007e 0x243401189110022))) (q (q (w 0x17040f340118032 0x169c31740198002 0x247c30785f48047 0x1dec54c879d124e) (w 0x30241a7876b121e 0x82c2aa891706de 0x198c6008b3f02b6 0x1b34000891d0022)) (q (w 0xcc7c789088067 0x247400c81e7119a 0x6648883d30002 0x245a019c00100e1) (w 0x8ec3328e8d126a 0x4244738911003e 0x644868001123a 0x237448440338066)))) (q (q (q (w 0x448e801f0066 0x664888019121a 0x448e86631f71 0xde00c81ce8067) (w 0x35cc0ce80a90ef5 0x7c1ad86810436 0xdc4868d730212 0x448e8033047a)) (q (w 0x2332019c0191222 0x82c7b2855f0ae6 0x64000891d159e 0x18201bc033121e) (w 0x7c0ce806f050a 0xcc01b890d0212 0x644888001123a 0x243200cc0191192))) (q (q (w 0xe443bd4033859e 0x3fac466805d0cd6 0x78c126837706f2 0x24740198911003e) (w 0xa8402e40378002 0x23347f5405d8496 0xddc01b83c300ba 0x934084801f06f2)) (q (w 0x24440198001123a 0x1e9c37c817a8067 0x171c2f080378fa6 0x424542801e80bb) (w 0x21f42f5401f8f2e 0x1a626c845710ae 0x1fc33a86730452 0x195435589110002))))))) (q (q (q (q (q (q (w 0xcc00c89230022 0x1b742988d9a80df 0xfec41687ed02aa 0x120c48f887d1f5a) (w 0x1a40ac858b0bce 0x46410a844509b2 0x22a452186750ce6 0x1e04000891d1226)) (q (w 0x248c00886550d56 0x1bc2f080330032 0x1762f0805d17a2 0xda034c0010ca1) (w 0x1114000891d00ea 0x4432a86ab0ce6 0x1aa01bc0191246 0x53432184d30182))) (q (q (w 0x16ec47380030382 0x174000891d006e 0x19d411486731486 0x1fc48b86550d56) (w 0xcc00c89230022 0x1a448f858f1222 0xc00f890e8007 0x290c4848001123a)) (q (w 0x248c00882a9121a 0x236448880330032 0x2474019807f122e 0x1a433984450002) (w 0x4432a86ab1222 0x2fa2001c0191246 0x42447385a70382 0x448e85370f2a)))) (q (q (q (w 0x134c304843a803f 0x1caa01bc6430c7a 0x1ae000891d0382 0xdc48f85ad003d) (w 0x1ac08488e70b4e 0x8a400188cd0daa 0xaa433a8673121a 0x245c32a86ab1226)) (q (w 0x174034801100fe 0x244400c89230066 0xe4718001123a 0x22a40008133072d) (w 0x248c00889110066 0x215c2ec401f8032 0x379c02c86f1004e 0x87452083250466))) (q (q (w 0x169c03f86550d56 0x81448740378382 0x5246d983db0236 0x13f43d1860b157a) (w 0x24343c0891310a6 0x24240e085a70266 0x249c00f88e7006e 0x448880110006)) (q (w 0xcc37786f11152 0x2b5202cc0191246 0x1bc402c802705be 0x248c008807f0002) (w 0x7042d380330032 0x9e488801f11ce 0x108c1f084530159 0x704099890d123a))))) (q (q (q (q (w 0x7c47380371212 0x248c0198003124e 0x448880110032 0xcdc0a740599152) (w 0x7b419083291bae 0xdc013811900b2 0x7c47385a70382 0x1aac00088a900fe)) (q (w 0x6449180110caa 0x244400189270066 0xe82001c00101e2 0x1be446640118da2) (w 0x247400cc7a90f56 0x600187e10002 0x2d3404d4003821e 0x6ac01f81530cc2))) (q (q (w 0x200fc6c702f2 0xaac00040278206 0x960c380248067 0xf4c01940378b6a) (w 0x1665de8f068067 0x87c01284ed09c5 0x1ec36884cf030e 0x3c1400040258b6a)) (q (w 0x1a6080800080bb 0x330a035cc910f51 0x24543d483d3012a 0x132c264813d0012) (w 0x3fc46883631266 0x1be1ae836b06d2 0xfd4149407182fe 0x7540f083bb00a2)))) (q (q (q (w 0xd8c49987790ee6 0x3fc468843f0992 0x8b41ae836b06d2 0x1c401780051156) (w 0x12fc26584c900de 0xda407f83631266 0x164661405186d6 0x132c26487e10f52)) (q (w 0x23441b18051112e 0xda407f836b06ba 0xd3c16c88d080b3 0x2454028889706ba) (w 0xdac07f836900b2 0x13241358f7680a3 0xda407f80510996 0x3ac116405986d6))) (q (q (w 0x12fc26584c904d6 0x3fc0288059005e 0x2028c36906d6 0xab44d04059884e) (w 0x1c614b899880df 0x1ee497805b1275 0x1661e380590f55 0x3514634837301c5)) (q (w 0x1c8c67f80bd043a 0x330c03287030dda 0x7400d843f0886 0x19d2049c7090026) (w 0x27da04ac6570dde 0x123a04cc9a504e6 0x204dc1530da6 0x144e840a9821a)))))) (q (q (q (q (q (w 0x18e41b089830e1a 0x25ac11d81f7022e 0xf401f845f00c6 0x1304274802880c7) (w 0xe1a014c47f0d42 0x263a056c00d07c2 0xa2c4c1898b0d46 0x2d635c86b30d7a)) (q (w 0x132205bc3630e19 0x20c22d80750076 0x275402c85ad01ba 0x20e0a9802f0132) (w 0xf445787c700e5 0x4d423f88e503f2 0x1af420986a90106 0xf635981530d72))) (q (q (w 0x1f1c4b980671241 0x5846f184630012 0x1af44e8815308fe 0x1ae401e89ff007e) (w 0xc54056403d8d66 0x3e4c2cc84450bc2 0x1a14179805908fe 0x1acc35e89d113fe)) (q (w 0x13a033c77f0d72 0x1aa4014803f0efe 0xa635983e10d72 0xc2c770827b0575) (w 0x1c0c4728465062e 0xa2c02c813508fe 0xbba027c03f030e 0xa4027821f062e)))) (q (q (q (w 0x61c35e86a90516 0xfc01e80b500ce 0x237a014c02f0d66 0x2644ea8537178a) (w 0x341f080670052 0x1af4209803d016a 0x3601786b90d66 0x263c014c00500b1)) (q (w 0xf6006802f0d72 0xa60068029005d 0x117c1798f25183d 0x260c359847f088a) (w 0x3401e80290d7a 0xf611182f28053 0x11f44b586e905cd 0x158c35e86a90d0a))) (q (q (w 0xa401e86b302a6 0x2392006c02f001a 0x1af402c847f00c6 0x104c006836d0d66) (w 0x18e2006c02f007a 0xc04c40298a72 0x201ec02f0826 0x25dc027c0090d5e)) (q (w 0x3404c8545007a 0x3601784130d72 0x29a201ec5f30001 0x1f840f8406383d2) (w 0x1ae400689a50002 0x2039cbb100cf 0x1412f408381f2 0x11c458e409992c6))))) (q (q (q (q (w 0x18e40c380b8815b 0x18448a85411b46 0x52c65d80590e06 0x245205ac03f174a) (w 0x1bdc03080b98106 0x2d601f814b016a 0x266405a871d12c9 0x1af400686a900e6)) (q (w 0x3d82006c0670d66 0x14847bd406782a6 0x2d615b851080e7 0x205ec2af0e99) (w 0x374c04540c18216 0x30408b800104a2 0x1643818f930c8e 0x13c4b840c586da))) (q (q (w 0x19ea062c0c5009f 0x5b4065c4d309ae 0x190c248886f1be2 0x169c3d685e108f2) (w 0xcac02a80650382 0x27dc46783250646 0x1ec400680c5005a 0x34fc05a40d78c9a)) (q (w 0x2a05ac5a71d1a 0x19439b879d1486 0x1eb470889f30dda 0x190c32085e10c1e) (w 0x2e32687b1001a 0x194c092879d0139 0x183c339821d13e6 0x135426984d70196)))) (q (q (q (w 0x262400580b509a2 0xf941f0891b0792 0x169c6f383db07c6 0xb44fb88cf0382) (w 0xd743d8800d018a 0x2e1bd80d7009e 0x262407780d912e1 0x190c1ed83e10bc2)) (q (w 0xb40e085a70846 0x164005893b0cde 0x57c4c384ba801b 0x25c43d68a450bc2) (w 0x27dc38187a90012 0x2c49d8059001a 0x79424d80d0801b 0x175c23686a5017e))) (q (q (w 0x16f401d84bd0eea 0x365c17b868716be 0x1b347c9859f1dd2 0x1c0c058835711ba) (w 0xeac1ae864d00aa 0x1ec44b8824514da 0xee18e800b1276 0x1ddc18984bd07a1)) (q (w 0x2ea027cddb11ca 0x11fc0578025088a 0x1e641e884bd0d42 0x13c11a82470242) (w 0x13942de84cd0bae 0x1d5c3a7815f0bc2 0x240c5833d03ce 0x73c02c87030d9a))))))))) (q (q (q (q (q (q (q (q (w 0x1ec44d984130076 0x9618e800b1276 0x27cc0ca89dd0001 0x1784303860f0f5a) (w 0x7042d386430c82 0x34012802d00b2 0x3bc4c4400d8826 0x2c49d83db07c2)) (q (w 0x1c0c0458116804b 0x24ec128810b11ba 0x472a836d0016 0x235c0c186f48077) (w 0x18a40ca822d03da 0xc7406388770596 0x27dc0c984231492 0xeac0e089890076))) (q (q (w 0x2914279815f1caa 0x233c209835d004a 0x1424005893b0efe 0x722005c001001a) (w 0x2414e802d067a 0x26cc000800b12e2 0x11c070400b80b2 0xbc3e9864c801b)) (q (w 0x12c017400b8016 0xee3e9802e804b 0x23b2023ce8b033d 0x12e005805b01fe) (w 0x13343e980e31e41 0x5c43358442809f 0x13a02ac3cf0dd6 0xbc05980cf019a)))) (q (q (q (w 0x13e005805b005a 0xc0403c8b611255 0x2acc100896b0fa6 0x25cc07283cf12c6) (w 0x32fc50a817303de 0xb44bb802f009e 0x2c02d88ed00a2 0x33c0668087010a)) (q (w 0xc47c9404f8166 0x16c47680e50592 0x60440f40798016 0x13c03c83cf02e6) (w 0x2c02d88ed00a2 0xb540ba88d0809f 0x1e66e9808f02a2 0xf246e682c511a1))) (q (q (w 0xb40178735010f 0x23b402880a500f2 0xba045c00b00b6 0x1e41e5802d0e6a) (w 0x22c02780a302de 0x2c02d88ed00a2 0xb24072404f8096 0xbc392805480f3)) (q (w 0x1be4005805b005a 0x12c72a8cbf00f2 0x14402788b315de 0x22e005805b11da) (w 0xbc0458409010d 0x16c4768051005a 0x32fa043c04b0016 0x22e1e48f0b058e))))) (q (q (q (q (w 0x17cc3818055197d 0x22c18883191f26 0x374c02d88ed00a2 0x2cc64482248117) (w 0x1540d4873d0e82 0x22cc0288079079e 0x373404040558cc6 0x1446ae80550792)) (q (w 0x33ac33187a91ba6 0x22cc5778cbf103e 0x5d409840559ba6 0x2bbc65f805501aa) (w 0x21c6e9808b1166 0x16c476804b009e 0x5fa025c0010016 0x13e1a9836f0426))) (q (q (w 0x13c02ac3d302fd 0x1e6196802e809f 0x73202ac0551811 0x28e42a583d30bc2) (w 0x732040c0790b32 0x186c0be888500ae 0x10e429585290a5a 0x20403c87b10b32)) (q (w 0x84134805580aa 0x1e430380090c66 0x89c1674057808a 0x2060048de3131e) (w 0x240408c3b03a1 0x26d41ee8054810f 0x841a880571ada 0x1e4027806d010e)))) (q (q (q (w 0x2dc414840218016 0x84025404f8002 0x1e5c0048a4c8043 0x181c00580790042) (w 0x11c2e240218096 0xf4c6ec8c0902fa 0x9dc18184e080ab 0x67c212841d0386)) (q (w 0xd4c62487eb100a 0x1e7a02bc3d306de 0x4ec0288b8f01fe 0x3544029893d01e6) (w 0x107440983db025a 0x84c10c80470fd6 0x7741be800100ae 0xd402d80790f2e))) (q (q (w 0x166468e83d3103a 0x14c5ce88ac808f 0x1b402080451f56 0x14c3f789408083) (w 0x17840cb89e11aa2 0x6ec0e2863d083e 0x16641e98041008e 0x2c02d807903ba)) (q (w 0x11e0e680788083 0xecc02982c31aa1 0x8fc064886280a7 0x15e3cb800901be) (w 0x11e0058041008d 0x34540188255034d 0x3df4004805702c6 0x17cc31d850900a6)))))) (q (q (q (q (q (w 0x77402080470bc2 0x84000859900b6 0x86005804b00f2 0x104c61d8acf009d) (w 0x1e2018c0210096 0x22e2020c00b02fe 0x10e021804515ce 0x207401a80550101)) (q (w 0x26fa01ac04307a6 0x89c01a8d6f1202 0x1e401080310082 0x8600585990096) (w 0x5c33182090141 0xd626181da8063 0xb407b810d1145 0xf2c39a802f039e))) (q (q (w 0x1441e98151028a 0x63c11640418002 0x2cc0068043805e 0x104c020817302de) (w 0x36000805107a6 0x29d401781cf0059 0x34115827f0e6a 0x51400083d300a2)) (q (w 0xb60108058801b 0x109a020c3d30399 0xdb400080410042 0x104c02180010206) (w 0x74c1e9808515de 0x132a020c001001a 0x104261817501fe 0x2140e9815115de)))) (q (q (q (w 0x3600083d3001a 0x2c02d80210519 0x4006806514ea 0x2006c3d306da) (w 0x10e032804194ea 0x162022c05b0016 0x3446d89bf0046 0x2006c0450fde)) (q (w 0x1804000402381f6 0x16c00581e7008b 0x2c4cf400d801a 0x12e139800a808f) (w 0x2132027c6f911ad 0x198c0ad405183ee 0x156366859e80a7 0x4202bc369046d))) (q (q (w 0x166c66940118692 0x1e60c8802e80db 0xba040c7d7005d 0xffc017408587fa) (w 0x22e200802e810f 0xba047c409005d 0x1f24017409d8f96 0x2863d885b0805f)) (q (w 0x2051c7b10b6d 0x5cc00040a582e2 0x2c63018000815f 0x205ac1d90001) (w 0x72c00040bb830a 0x87c79b89a08003 0x2fe10f8e9108e2 0x6fa05cc0c10171))))) (q (q (q (q (w 0x6bc05140a5814a 0x101405040a38afa 0x15c05783ce8143 0x333c71240578186) (w 0x2d2c4d286b90442 0x25a062c0090187 0x824388830f1816 0x32ec02781f5093a)) (q (w 0x34c0a9803d0162 0x30844cc86ed12fa 0x1ae411084f51c4a 0x31402c80090516) (w 0x1aa027c0090482 0x13c02380090be2 0x82027c0090186 0x1e62035c05905d2))) (q (q (w 0x1c342d68e0b020e 0x2640028973030e 0x14e4033896300b2 0x25c031802a812f) (w 0x2792031c5ad0be2 0x111403186550d56 0x25cc2f885ad00ea 0x18e4bb8059000a)) (q (w 0x1b0c09b80a904a5 0x11ac03f85af030e 0x144b9806312d6 0x17c429c84c100b2) (w 0x13c4211406392ee 0x26a04bc1c11492 0x70404b83db16d2 0x104c29185af11da)))) (q (q (q (w 0x2f4452040978b06 0x25c2dc800f1256 0x16403f80670ca6 0x90c235896306c6) (w 0x25ac035897700c6 0x3e2f885390982 0x9d2031c7e11e61 0x112c35b85a302ca)) (q (w 0x19340318d870f66 0x3bfc3f086c100b2 0x1f8402e40638fc2 0x62031c06300cf) (w 0x82405e406b8fc2 0xb743818017036e 0x1ac031407f80b2 0x1294290807c80c7))) (q (q (w 0x50c39185bf093e 0x1f845f7800519ca 0x1ac03180d300b2 0x43a1842c80d7) (w 0x1d1403e80b30946 0x33fc35c809300e6 0x34c3f081430e46 0x69421640018422)) (q (w 0x2cc0a085810362 0xa0c1998347006e 0x81c09182110002 0x12fc44f806b030e) (w 0x132c15a843f087a 0x1f846f180d30882 0x3cc4009400180c6 0x63f080011dfe))))))) (q (q (q (q (q (q (w 0x1f8477f8f310039 0x3bfc798801a806f 0x19c01b80010fc2 0x1c2428d87528003) (w 0x112c10e8b88806f 0x2ac0c1828280c7 0x6c00e82b5009a 0x174c37c801305a6)) (q (w 0x2cc01b87ab0f52 0x22c04380850e5e 0x4e012809d005e 0x6e3f0800100f2) (w 0x32ea00ec03f0c71 0x21c059403784ae 0xd6c5f340678116 0x57c02d800a80d7))) (q (q (w 0x13e027892e8017 0x142039c0030095 0x9c0254051808a 0x21603287ac80fb) (w 0x2bc5e680a10795 0x258c1b187ad032a 0x25cc2c880050bc2 0x21e00681c10826)) (q (w 0x195456a82df0ce5 0x52408d802b0d56 0x1142d68e01088a 0x21c02181c10b4e) (w 0x1f40af800d12ee 0xae02c804b00e6 0x6602580090031 0x104032800f0329)))) (q (q (q (w 0x12c209802b0032 0xec3d5400f80e6 0x2a40234019808a 0x272015c41300b6) (w 0xda4468405b804a 0xd74006802b06d6 0x18e35e80628057 0x8e411e828f0261)) (q (w 0x1f1c4d540738cc6 0x24203ec55508ce 0xec0e840878df2 0x1a400181888117) (w 0x1f840e840918826 0x26943f081a28127 0x1c4a040978122 0x1a475989031662))) (q (q (w 0x22400d89bf11b6 0x2444d287e103a2 0x106a044c097131e 0x15a02ec7a900ba) (w 0x2402e405786d2 0x259202ec08912ee 0xc023408980d2 0x25e06082528123)) (q (w 0x1ea204cc2210e4d 0x26e68b87ab0eb6 0x25a04ec3ad057d 0x6401040838106) (w 0x1e402d402180b2 0x34c01283a680b7 0x2e1c59b87b300f2 0x178401e86ed0df2))))) (q (q (q (q (w 0xec3d58f310f52 0x16400c86b9008e 0x22c10e809b064a 0x57405c401980ba) (w 0x25f41e18bbd12ca 0xf467f4097828a 0x1ea43d58f310df2 0x36aa00cc0190076)) (q (w 0x344b1409b88a2 0x49c01040a191de 0x89c2fb40218032 0x23c05940a98076) (w 0x16c008802f0362 0x26640548079004a 0x16401d822709ea 0x22c01089650032))) (q (q (w 0x234013804700ba 0xda008c0190042 0x3cc43d4803d0df2 0x4400cc03b0f56) (w 0x89c04085f68023 0x1ea401e80e28043 0x8404080278f56 0x19a010c01100ba)) (q (w 0xd1c2188429016a 0x1eac01e8cff076a 0x2043d486f91e62 0x2043d486ed1486) (w 0x86010801100ba 0x1e400880810025 0x2040e840138042 0x2eaa008c0110026)))) (q (q (q (w 0x2446340139892 0x174113805d166e 0x2415e87aa8043 0x4008800f010e) (w 0x9a010c0210022 0x4400789650fc2 0x1794378809a804f 0x860108026805f)) (q (w 0xa8a013c7190dc1 0xf6008802100d2 0xf415980690041 0x206c0b58b94807b) (w 0x9c402dc4fb0c5a 0x9a033c05d012a 0xf6c1e486ef0572 0x16c3d087190f7a))) (q (q (w 0xd7c0338229004f 0x1dfc05c8cf703d6 0x19540c988bd132a 0x442d386ab005e) (w 0x1adc572406780ba 0x268405c80a71332 0x19c008805d000a 0x3c7c377805a8103)) (q (w 0x33dc49480a71332 0x22f44ca85a70172 0x144d0805d0326 0x20410a82290022) (w 0x16e048805d00ce 0x29b405c81ff062d 0x61c4cc80bf01a6 0x26543bf800700da)))))) (q (q (q (q (q (w 0xf0c00289a1117a 0x440eb837d028a 0x24402d892f00ba 0x1bb478a8cc080b7) (w 0x2541388b370c5a 0x19e35588bd132a 0x1b61058ce103ad 0x2e467b81eb00cd)) (q (w 0x1742d38b370de2 0x2682033c02100da 0x34c06e830d015a 0x9f449780631332) (w 0x19c008805d0172 0xf402d813f0b4e 0x2440108011001e 0xd74013405b8042))) (q (q (w 0x8a46a2813f0326 0x33dc160820b042a 0xbc02d800f1a3a 0x195401e85a7158a) (w 0x17435580110efe 0x4402d80010042 0x1f84001864c8003 0x164010805b0002)) (q (w 0x1eb2007c2cf0003 0x19402f80770176 0x860008aa512ca 0x84013c0010125) (w 0x84049892e8043 0x440258001001e 0x860518576801f 0x4a017c26d1c01)))) (q (q (q (w 0x35fc1b9837519e6 0x88435c80010b42 0x2ef4007401380ba 0x1514025813f00ba) (w 0x25c15180890022 0x9c02e800f0516 0x400885450096 0x25940048098807b)) (q (w 0x166400782a3013a 0x12c013805d00b2 0xf400080110a8a 0xaf4052891480b7) (w 0xd6c06087ad00ae 0xf402d801312ca 0x12c0328995001e 0x42a280270022))) (q (q (w 0x11c0008042801f 0xe6a000c00f004e 0x1c343bd847d0a76 0xfc00b8025009a) (w 0x2e62007c00100f2 0x3c026836106be 0x1e401f8017004a 0x117c000400f8002)) (q (w 0x4e12280008023 0x2013c7030001 0x1c3c000403d8cc6 0x15e36580008097) (w 0x202dc23b0001 0x1bf4000405d849e 0x18e6f1800080bf 0x2033c47f0001))))) (q (q (q (q (w 0x59c000406d8d0a 0x2062b9800080ef 0x2043c1610001 0x137c000406180c2) (w 0x22e36480008113 0x2046c4930001 0xbbc0004017802e 0xfe01f8000811f)) (q (w 0x2048c8e50001 0x2cfc000409384f2 0x14e0298000812b 0x202ac0550001) (w 0x3e4c00040978c8a 0x26e5d880008133 0x204ec9210001 0x5400040a384ca))) (q (q (w 0x7e00f8000802b 0x2018c0310001 0x1cc0004035806a 0x7600e800080e7) (w 0x203fc07f0001 0x6c151400180fa 0xac00d896480fb 0x4c01f89730e1a)) (q (w 0x29e0198c08814b 0x82c2a28005014a 0x258c0198374814b 0x4c1058545014a) (w 0x4e021809100fa 0x7f403ec8af00cd 0x29c4b940a5845e 0x151401f80a50e1a)))) (q (q (q (w 0x4fa002c0050416 0x24402180050142 0x1ad403e40058026 0x4e02d803f030e) (w 0x16c00985b900a1 0x244002806d00ba 0xec03f400580b2 0x16002806d0027)) (q (w 0xee002803f016d 0xec23e80230115 0x242011c06d000a 0x7600e853b0112) (w 0xa404e802b12c9 0x12c02f80370a72 0x54c01f801b0046 0x202011c00503ba))) (q (q (w 0x17c4432800100e6 0x13c019808500ca 0x6c00f81530a8a 0x140ee8023001a) (w 0x22a002c1090003 0xc2006c08d045e 0x25c169809f04ce 0x15ec083896f01ce)) (q (w 0x4736813b0a6e 0xfc01a801f02a6 0x41c2644023802e 0x14e44fe80a30053) (w 0xc601c809e8057 0x8e00085af0045 0x8c23e8031011d 0x9400b83c5009a)))))))) (q (q (q (q (w 0x5e00f8079007e 0x16bc0c387050041 0x1fa010c001007e 0x41c01040238012) (w 0xfc0c385370056 0x1d40d940218002 0x34c047809300a6 0x12400080110b76)) (q (w 0x400a80228023 0x8a012c0210536 0x8414d80250022 0x42002c059000a) (w 0x4c008c001002a 0x14000800f000a 0x2741b38028800b 0x54c00085390e26))) (q (q (w 0x16bc017870c801f 0x32000c001007e 0x423e801b032a 0x14007801f0092) (w 0x12400b80450022 0x6002801d000a 0x337a002c00900c5 0x16640338099088a)) (q (w 0x6000801b008e 0x2e2004c1f312c9 0x402c400d8106 0x3e03d88e88003) (w 0x46002802d12c9 0x102009c79d1735 0x140044015804e 0x1604d8015008e)))) (q (q (q (w 0xaf404c40038006 0x1402a80098136 0x3200bc0030016 0x17842a8844500ee) (w 0xa8c2d080050132 0x3604d8003008e 0x22bc60f801300dd 0x21c04a8061088a)) (q (w 0xf4013804700ae 0xa9c00040138136 0x1bc794806a8037 0x178400980710036) (w 0x140048099007a 0x3400382910b42 0x5c00788bd0546 0xc0058995008e))) (w 0x6402c80010136 0x26c00840018136 0x1a40004003802a 0x6)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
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
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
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
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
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
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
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
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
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
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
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
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  intro h14 h28 h56 h58 h60 h62 h64 h74 h93 h94 h120 h122 h125 h126 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2480437 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3372,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u65 Z849 65),Z4142,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1589,(R u126 Z2374 126)⟩,⟨⟨(R (R Z269 u5 5) u14 14),Z3749,(R (R Z269 u5 5) u14 14),(R (R Z269 u5 5) u14 14)⟩,Z961,Z1817,(R Z2589 u122 122)⟩,⟨⟨(R u74 Z478 74),Z3953,(R u74 Z478 74),(R u74 Z478 74)⟩,(R u7 Z1139 7),(R u101 (R u71 Z1988 71) 101),(R u126 Z2788 126)⟩,⟨⟨Z687,Z4037,Z687,Z687⟩,Z1353,Z2222,(R u60 (R u57 Z3001 57) 60)⟩⟩,⟨⟨⟨Z35,Z3470,Z35,Z35⟩,Z879,(R (R Z1630 u64 64) u160 160),Z2414⟩,⟨⟨(R u71 Z319 71),Z3866,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1001,Z1866,Z2643⟩,⟨⟨Z499,(R Z3973 u14 14),Z499,Z499⟩,Z1184,(R u120 Z2056 120),(R Z2830 u56 56)⟩,⟨⟨(R u71 Z736 71),Z4071,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1390,(R u60 Z2239 60),(R u57 Z3116 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3599,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z903,(R u101 (R u65 Z1703 65) 101),(R (R Z2460 u64 64) u176 176)⟩,⟨⟨(R u7 Z341 7),Z3912,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1056,(R u101 Z1891 101),Z2676⟩,⟨⟨Z540,Z3993,Z540,Z540⟩,(R u120 Z1223 120),(R u121 Z2109 121),(R u120 Z2894 120)⟩,⟨⟨Z777,Z4092,Z777,Z777⟩,(R Z1444 u124 124),(R Z2272 u124 124),(R (R Z3235 u64 64) u191 191)⟩⟩,⟨⟨⟨Z159,Z3651,Z159,Z159⟩,Z924,Z1753,(R u121 Z2516 121)⟩,⟨⟨(R u1 Z401 1),Z3930,(R u1 Z401 1),(R u1 Z401 1)⟩,(R Z1099 u150 150),(R u37 Z1915 37),(R Z2722 u181 181)⟩,⟨⟨(R u74 Z587 74),Z4016,(R u74 Z587 74),(R u74 Z587 74)⟩,(R u121 Z1271 121),(R Z2164 u122 122),(R u57 Z2923 57)⟩,⟨⟨Z802,Z4117,Z802,Z802⟩,Z1560,Z2329,(R u126 (R u120 Z3305 120) 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3384,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z859,Z4152,Z859,Z859⟩,(R u93 Z1594 93),Z2383⟩,⟨⟨Z290,Z3754,Z290,Z290⟩,Z969,Z1825,Z2594⟩,⟨⟨(R u74 Z482 74),(R Z3960 u14 14),(R u74 Z482 74),(R u74 Z482 74)⟩,(R u7 Z1149 7),Z2011,(R u126 (R u120 Z2793 120) 126)⟩,⟨⟨Z705,Z4041,Z705,Z705⟩,(R (R Z1364 u28 28) u155 155),(R u60 Z2226 60),(R u57 Z3011 57)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3495,(R u1 Z41 1),(R u1 Z41 1)⟩,Z883,(R Z1654 u94 94),Z2421⟩,⟨⟨(R u71 Z327 71),(R Z3897 u14 14),(R u71 Z327 71),(R u71 Z327 71)⟩,Z1013,Z1870,Z2647⟩,⟨⟨Z509,Z3980,Z509,Z509⟩,Z1196,(R u57 Z2067 57),(R u120 Z2837 120)⟩,⟨⟨(R u71 Z745 71),Z4078,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1421,(R u60 Z2243 60),(R u126 (R (R (R Z3206 u94 94) u122 122) u125 125) 126)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3604,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z907,Z1724,Z2482⟩,⟨⟨(R Z360 u136 136),Z3918,(R Z360 u136 136),(R Z360 u136 136)⟩,(R u93 Z1067 93),(R u101 Z1898 101),Z2683⟩,⟨⟨(R (R (R Z569 u10 10) u28 28) u140 140),Z4000,(R (R (R Z569 u10 10) u28 28) u140 140),(R (R (R Z569 u10 10) u28 28) u140 140)⟩,(R u120 Z1227 120),(R (R Z2138 u58 58) u170 170),(R u120 Z2900 120)⟩,⟨⟨Z785,Z4102,Z785,Z785⟩,(R (R (R u93 Z1495 93) u94 94) u125 125),(R u37 Z2278 37),(R Z3258 u125 125)⟩⟩,⟨⟨⟨Z163,Z3666,Z163,Z163⟩,Z935,Z1760,(R u121 Z2529 121)⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z3940,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,Z1103,(R u101 Z1936 101),(R u101 Z2745 101)⟩,⟨⟨Z599,Z4021,Z599,Z599⟩,(R u121 (R u93 Z1279 93) 121),(R Z2191 u171 171),(R u57 Z2927 57)⟩,⟨⟨Z809,Z4121,Z809,Z809⟩,Z1572,(R (R Z2353 u14 14) u62 62),Z3318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3390,(R u65 Z22 65),(R u65 Z22 65)⟩,Z868,Z1604,Z2389⟩,⟨⟨(R Z298 u69 69),Z3816,(R Z298 u69 69),(R Z298 u69 69)⟩,Z989,(R Z1839 u164 164),(R Z2615 u179 179)⟩,⟨⟨(R u74 Z486 74),(R Z3965 u14 14),(R u74 Z486 74),(R u74 Z486 74)⟩,(R u71 Z1169 71),(R Z2034 u56 56),(R u126 Z2797 126)⟩,⟨⟨(R u7 Z714 7),Z4045,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1376,Z2230,(R u57 Z3015 57)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3506,(R u65 Z65 65),(R u65 Z65 65)⟩,Z891,(R Z1658 u94 94),Z2433⟩,⟨⟨(R u71 Z332 71),Z3901,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1019,(R u37 Z1876 37),(R u60 Z2655 60)⟩,⟨⟨Z519,Z3985,Z519,Z519⟩,Z1209,(R u57 Z2080 57),Z2847⟩,⟨⟨(R u71 Z751 71),Z4084,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1426,Z2254,Z3211⟩⟩,⟨⟨⟨Z141,Z3613,Z141,Z141⟩,Z911,Z1729,Z2487⟩,⟨⟨(R u71 Z365 71),Z3922,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1081,Z1905,(R u120 Z2692 120)⟩,⟨⟨(R u74 Z574 74),Z4005,(R u74 Z574 74),(R u74 Z574 74)⟩,(R u57 Z1239 57),(R (R (R Z2143 u10 10) u58 58) u170 170),(R u120 Z2908 120)⟩,⟨⟨Z794,Z4106,Z794,Z794⟩,(R (R u93 Z1499 93) u125 125),(R u37 Z2290 37),(R Z3263 u125 125)⟩⟩,⟨⟨⟨Z182,Z3690,Z182,Z182⟩,Z944,Z1765,Z2551⟩,⟨⟨(R u65 Z431 65),Z3945,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1121,(R u101 Z1940 101),Z2772⟩,⟨⟨(R u93 Z631 93),Z4025,(R u93 Z631 93),(R u93 Z631 93)⟩,(R (R (R (R Z1311 u10 10) u28 28) u58 58) u154 154),Z2198,(R u121 Z2937 121)⟩,⟨⟨(R u1 Z823 1),Z4131,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u93 Z1580 93),(R u126 Z2361 126),Z3323⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3430,(R u65 Z31 65),(R u65 Z31 65)⟩,Z875,Z1614,Z2406⟩,⟨⟨(R u7 Z314 7),Z3823,(R u7 Z314 7),(R u7 Z314 7)⟩,(R (R Z995 u28 28) u148 148),Z1845,(R Z2620 u179 179)⟩,⟨⟨(R u74 Z491 74),(R Z3969 u14 14),(R u74 Z491 74),(R u74 Z491 74)⟩,(R u71 Z1175 71),Z2052,Z2817⟩,⟨⟨(R u7 Z723 7),Z4067,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1385,(R u60 Z2235 60),(R u121 Z3039 121)⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3548,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,Z897,(R u37 (R u1 Z1677 1) 37),Z2444⟩,⟨⟨(R u7 Z336 7),Z3905,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1023,(R u37 Z1885 37),(R u60 Z2662 60)⟩,⟨⟨Z526,Z3989,Z526,Z526⟩,(R u120 Z1217 120),(R u121 Z2096 121),(R u120 Z2888 120)⟩,⟨⟨Z765,Z4088,Z765,Z765⟩,Z1434,Z2262,Z3231⟩⟩,⟨⟨⟨Z155,Z3644,Z155,Z155⟩,Z917,Z1735,(R u57 Z2497 57)⟩,⟨⟨(R u71 Z369 71),Z3926,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1093,(R u37 Z1910 37),(R u37 Z2710 37)⟩,⟨⟨Z581,Z4009,Z581,Z581⟩,(R u57 Z1251 57),(R u74 Z2152 74),(R u57 Z2919 57)⟩,⟨⟨Z798,Z4113,Z798,Z798⟩,(R (R (R Z1525 u14 14) u29 29) u62 62),(R u101 Z2313 101),(R u120 Z3298 120)⟩⟩,⟨⟨⟨Z186,Z3742,Z186,Z186⟩,Z950,Z1791,(R (R Z2566 u58 58) u178 178)⟩,⟨⟨(R u74 Z472 74),Z3949,(R u74 Z472 74),(R u74 Z472 74)⟩,(R Z1127 u94 94),(R u37 (R u7 Z1962 7) 37),(R u126 (R u120 Z2781 120) 126)⟩,⟨⟨(R u74 Z679 74),Z4029,(R u74 Z679 74),(R u74 Z679 74)⟩,(R u74 Z1328 74),Z2218,(R u121 Z2944 121)⟩,⟨⟨(R u65 Z840 65),Z4135,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1584,Z2368,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3373,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z853 65),Z4146,(R u65 Z853 65),(R u65 Z853 65)⟩,(R u93 Z1590 93),(R u126 Z2375 126)⟩,⟨⟨Z285,Z3750,Z285,Z285⟩,Z964,Z1818,(R Z2591 u122 122)⟩,⟨⟨(R u74 Z479 74),Z3954,(R u74 Z479 74),(R u74 Z479 74)⟩,(R u7 Z1143 7),(R u101 (R u71 Z1997 71) 101),(R u126 (R u120 Z2790 120) 126)⟩,⟨⟨(R u74 Z691 74),Z4038,(R u74 Z691 74),(R u74 Z691 74)⟩,Z1358,Z2223,(R u60 (R u57 Z3002 57) 60)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3471,(R u1 Z36 1),(R u1 Z36 1)⟩,Z880,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2415⟩,⟨⟨(R u71 Z320 71),Z3868,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1005,Z1867,Z2644⟩,⟨⟨Z500,(R Z3974 u14 14),Z500,Z500⟩,Z1187,(R u120 Z2057 120),(R u120 Z2833 120)⟩,⟨⟨(R u71 Z739 71),Z4072,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1391,(R u60 Z2240 60),(R u57 Z3117 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3601,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z904,(R u101 (R u65 Z1704 65) 101),(R (R Z2461 u64 64) u176 176)⟩,⟨⟨(R u7 Z342 7),Z3913,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u93 Z1058 93),(R u101 Z1892 101),Z2677⟩,⟨⟨Z541,Z3994,Z541,Z541⟩,(R u120 Z1224 120),Z2112,(R u120 Z2895 120)⟩,⟨⟨Z778,Z4093,Z778,Z778⟩,(R Z1445 u124 124),(R Z2274 u124 124),(R (R Z3236 u64 64) u191 191)⟩⟩,⟨⟨⟨Z160,Z3661,Z160,Z160⟩,Z926,Z1754,(R u121 Z2519 121)⟩,⟨⟨(R u1 Z402 1),Z3937,(R u1 Z402 1),(R u1 Z402 1)⟩,(R Z1100 u150 150),(R u101 Z1932 101),(R u101 Z2729 101)⟩,⟨⟨(R u74 Z588 74),Z4017,(R u74 Z588 74),(R u74 Z588 74)⟩,(R u121 (R u93 Z1274 93) 121),Z2170,(R u57 Z2924 57)⟩,⟨⟨Z803,Z4118,Z803,Z803⟩,Z1562,Z2330,(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3385,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z864,Z4153,Z864,Z864⟩,(R u93 Z1595 93),Z2385⟩,⟨⟨Z293,Z3756,Z293,Z293⟩,Z970,Z1828,Z2601⟩,⟨⟨(R u74 Z483 74),(R Z3961 u14 14),(R u74 Z483 74),(R u74 Z483 74)⟩,(R u71 Z1161 71),Z2022,(R u126 (R u120 Z2794 120) 126)⟩,⟨⟨(R u7 Z707 7),Z4042,(R u7 Z707 7),(R u7 Z707 7)⟩,(R (R Z1365 u28 28) u155 155),Z2227,(R u57 Z3012 57)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3500,(R u1 Z45 1),(R u1 Z45 1)⟩,Z884,(R Z1655 u94 94),Z2427⟩,⟨⟨(R u71 Z328 71),(R Z3898 u14 14),(R u71 Z328 71),(R u71 Z328 71)⟩,Z1014,(R u37 Z1873 37),(R u60 Z2649 60)⟩,⟨⟨Z512,Z3981,Z512,Z512⟩,Z1199,(R u57 Z2070 57),(R u120 Z2839 120)⟩,⟨⟨(R u71 Z746 71),Z4080,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1422,Z2250,(R u126 (R (R (R Z3207 u94 94) u122 122) u125 125) 126)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3608,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z908,Z1726,Z2484⟩,⟨⟨(R u71 Z361 71),Z3919,(R u71 Z361 71),(R u71 Z361 71)⟩,(R Z1072 u69 69),(R u101 Z1899 101),(R u120 Z2685 120)⟩,⟨⟨(R (R (R Z570 u10 10) u28 28) u140 140),Z4002,(R (R (R Z570 u10 10) u28 28) u140 140),(R (R (R Z570 u10 10) u28 28) u140 140)⟩,(R u120 Z1228 120),(R (R (R Z2140 u10 10) u58 58) u170 170),(R u120 Z2903 120)⟩,⟨⟨Z787,Z4103,Z787,Z787⟩,(R (R (R u93 Z1496 93) u94 94) u125 125),(R u37 Z2281 37),(R Z3259 u125 125)⟩⟩,⟨⟨⟨Z164,Z3668,Z164,Z164⟩,Z938,Z1761,(R u121 Z2532 121)⟩,⟨⟨(R u74 (R u65 Z421 65) 74),Z3941,(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,Z1106,(R u101 Z1937 101),(R Z2748 u125 125)⟩,⟨⟨(R (R (R Z623 u5 5) u14 14) u29 29),Z4022,(R (R (R Z623 u5 5) u14 14) u29 29),(R (R (R Z623 u5 5) u14 14) u29 29)⟩,(R u121 (R u93 Z1280 93) 121),(R Z2193 u171 171),(R u57 Z2928 57)⟩,⟨⟨Z811,Z4122,Z811,Z811⟩,(R Z1574 u29 29),(R (R Z2354 u14 14) u62 62),Z3319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3424,(R u65 Z23 65),(R u65 Z23 65)⟩,Z869,Z1606,Z2392⟩,⟨⟨(R u7 Z304 7),Z3820,(R u7 Z304 7),(R u7 Z304 7)⟩,(R (R Z991 u28 28) u148 148),(R Z1842 u164 164),(R Z2616 u179 179)⟩,⟨⟨(R u74 Z487 74),(R Z3966 u14 14),(R u74 Z487 74),(R u74 Z487 74)⟩,(R u71 Z1171 71),Z2048,Z2798⟩,⟨⟨(R u7 Z716 7),Z4049,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1379,(R u60 Z2231 60),(R u121 Z3036 121)⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3519,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,Z892,Z1659,Z2434⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3902,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1020,(R u37 Z1879 37),(R u60 Z2656 60)⟩,⟨⟨Z522,Z3986,Z522,Z522⟩,(R u120 Z1212 120),(R u57 Z2083 57),Z2850⟩,⟨⟨Z754,Z4085,Z754,Z754⟩,Z1428,Z2256,Z3225⟩⟩,⟨⟨⟨Z152,Z3632,Z152,Z152⟩,Z913,Z1730,Z2488⟩,⟨⟨(R u71 Z366 71),Z3923,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1087,(R u37 Z1906 37),(R Z2697 u124 124)⟩,⟨⟨(R u74 Z575 74),Z4006,(R u74 Z575 74),(R u74 Z575 74)⟩,(R u57 Z1244 57),Z2144,(R u120 Z2909 120)⟩,⟨⟨Z795,Z4107,Z795,Z795⟩,Z1511,(R u101 Z2304 101),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨⟨Z183,Z3691,Z183,Z183⟩,Z945,Z1773,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨(R u74 Z467 74),Z3946,(R u74 Z467 74),(R u74 Z467 74)⟩,(R Z1123 u94 94),(R u101 Z1941 101),(R (R Z2774 u56 56) u62 62)⟩,⟨⟨(R u93 Z635 93),Z4026,(R u93 Z635 93),(R u93 Z635 93)⟩,(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),Z2201,(R u121 Z2938 121)⟩,⟨⟨(R u1 Z825 1),Z4132,(R u1 Z825 1),(R u1 Z825 1)⟩,(R u93 Z1581 93),(R u126 Z2365 126),Z3324⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3446,(R u65 Z32 65),(R u65 Z32 65)⟩,Z876,Z1620,Z2408⟩,⟨⟨(R u7 Z315 7),Z3824,(R u7 Z315 7),(R u7 Z315 7)⟩,(R (R Z996 u28 28) u148 148),Z1857,Z2639⟩,⟨⟨Z493,(R Z3970 u14 14),Z493,Z493⟩,Z1177,(R u120 Z2053 120),Z2821⟩,⟨⟨(R u7 Z725 7),Z4068,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1387,Z2236,(R u121 Z3040 121)⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3550,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,Z899,(R u37 (R u1 Z1678 1) 37),(R (R Z2456 u64 64) u176 176)⟩,⟨⟨(R u7 Z338 7),Z3906,(R u7 Z338 7),(R u7 Z338 7)⟩,(R (R Z1049 u5 5) u29 29),(R u37 (R Z1888 u5 5) 37),Z2663⟩,⟨⟨Z529,Z3990,Z529,Z529⟩,Z1219,(R u121 Z2100 121),(R u120 Z2889 120)⟩,⟨⟨Z768,Z4089,Z768,Z768⟩,Z1437,Z2264,(R (R Z3232 u64 64) u191 191)⟩⟩,⟨⟨⟨Z156,Z3645,Z156,Z156⟩,Z919,Z1750,(R u57 Z2499 57)⟩,⟨⟨(R u71 Z370 71),Z3927,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1094,(R u37 Z1911 37),(R u37 Z2712 37)⟩,⟨⟨(R u74 Z583 74),Z4010,(R u74 Z583 74),(R u74 Z583 74)⟩,(R u121 Z1265 121),(R u74 Z2156 74),(R u57 Z2920 57)⟩,⟨⟨Z799,Z4114,Z799,Z799⟩,Z1553,(R u101 Z2317 101),(R u120 Z3299 120)⟩⟩,⟨⟨⟨Z187,Z3743,Z187,Z187⟩,Z952,Z1799,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R u74 Z473 74),Z3950,(R u74 Z473 74),(R u74 Z473 74)⟩,(R Z1128 u94 94),(R u37 (R u7 Z1971 7) 37),(R u120 Z2783 120)⟩,⟨⟨Z682,Z4033,Z682,Z682⟩,(R (R Z1336 u94 94) u122 122),Z2219,(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨⟨(R u65 Z843 65),Z4139,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1585,(R u126 Z2369 126),Z3351⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3375,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z854 65),Z4147,(R u65 Z854 65),(R u65 Z854 65)⟩,(R u93 Z1591 93),Z2377⟩,⟨⟨Z287,Z3752,Z287,Z287⟩,Z966,Z1819,(R Z2592 u122 122)⟩,⟨⟨(R u74 Z480 74),Z3955,(R u74 Z480 74),(R u74 Z480 74)⟩,(R u7 Z1146 7),(R u101 (R u71 Z1999 71) 101),(R u120 Z2791 120)⟩,⟨⟨(R u74 Z696 74),Z4039,(R u74 Z696 74),(R u74 Z696 74)⟩,(R (R Z1362 u28 28) u155 155),Z2224,(R u60 (R u57 Z3003 57) 60)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3472,(R u1 Z38 1),(R u1 Z38 1)⟩,Z881,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2418⟩,⟨⟨(R u71 Z321 71),Z3895,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1007,Z1868,Z2645⟩,⟨⟨Z503,(R Z3975 u14 14),Z503,Z503⟩,Z1193,Z2059,(R u120 Z2834 120)⟩,⟨⟨(R u71 Z740 71),Z4073,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1392,Z2241,(R u126 Z3198 126)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3602,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z905,Z1712,Z2464⟩,⟨⟨(R u7 Z343 7),Z3914,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u93 Z1060 93),(R u101 Z1895 101),(R u120 Z2679 120)⟩,⟨⟨Z546,Z3998,Z546,Z546⟩,Z1225,Z2117,(R u120 Z2896 120)⟩,⟨⟨(R Z779 u14 14),Z4094,(R Z779 u14 14),(R Z779 u14 14)⟩,(R Z1446 u124 124),(R Z2275 u124 124),Z3245⟩⟩,⟨⟨⟨Z161,Z3663,Z161,Z161⟩,Z928,Z1755,(R u121 Z2523 121)⟩,⟨⟨(R (R Z410 u10 10) u137 137),Z3938,(R (R Z410 u10 10) u137 137),(R (R Z410 u10 10) u137 137)⟩,(R Z1101 u150 150),(R u101 Z1933 101),(R u101 Z2736 101)⟩,⟨⟨Z591,Z4019,Z591,Z591⟩,(R u121 Z1276 121),Z2185,(R u57 Z2925 57)⟩,⟨⟨Z804,Z4119,Z804,Z804⟩,Z1563,Z2340,(R u120 Z3310 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3386,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z865,Z4157,Z865,Z865⟩,Z1597,Z2386⟩,⟨⟨(R Z295 u69 69),Z3757,(R Z295 u69 69),(R Z295 u69 69)⟩,Z971,Z1831,Z2606⟩,⟨⟨(R u74 Z484 74),(R Z3962 u14 14),(R u74 Z484 74),(R u74 Z484 74)⟩,(R u71 Z1163 71),Z2026,(R u120 Z2795 120)⟩,⟨⟨(R u7 Z710 7),Z4043,(R u7 Z710 7),(R u7 Z710 7)⟩,(R (R Z1366 u28 28) u155 155),Z2228,(R u57 Z3013 57)⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3501,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,Z887,(R Z1656 u94 94),Z2430⟩,⟨⟨(R u71 Z330 71),Z3899,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1017,(R u37 Z1874 37),Z2650⟩,⟨⟨Z514,Z3982,Z514,Z514⟩,(R Z1205 u56 56),(R u57 Z2074 57),(R u120 Z2841 120)⟩,⟨⟨(R u71 Z748 71),Z4082,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1423,Z2251,(R u126 (R (R (R Z3209 u94 94) u122 122) u125 125) 126)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3610,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z909,Z1727,Z2485⟩,⟨⟨(R u71 Z363 71),Z3920,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1076,(R u101 Z1901 101),(R u120 Z2686 120)⟩,⟨⟨(R (R Z571 u28 28) u140 140),Z4003,(R (R Z571 u28 28) u140 140),(R (R Z571 u28 28) u140 140)⟩,Z1229,(R (R (R Z2141 u10 10) u58 58) u170 170),(R u120 Z2906 120)⟩,⟨⟨Z790,Z4104,Z790,Z790⟩,(R (R (R u93 Z1497 93) u94 94) u125 125),(R u37 Z2284 37),(R Z3260 u125 125)⟩⟩,⟨⟨⟨Z179,Z3670,Z179,Z179⟩,Z940,Z1762,Z2537⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z3942,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,Z1109,(R u101 Z1938 101),Z2753⟩,⟨⟨(R (R (R Z624 u5 5) u14 14) u29 29),Z4023,(R (R (R Z624 u5 5) u14 14) u29 29),(R (R (R Z624 u5 5) u14 14) u29 29)⟩,Z1288,(R Z2194 u171 171),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨⟨(R u1 Z814 1),Z4123,(R u1 Z814 1),(R u1 Z814 1)⟩,(R Z1577 u29 29),Z2356,Z3321⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3425,(R u65 Z25 65),(R u65 Z25 65)⟩,Z871,Z1608,Z2401⟩,⟨⟨(R u7 Z305 7),Z3821,(R u7 Z305 7),(R u7 Z305 7)⟩,(R (R Z992 u28 28) u148 148),(R Z1843 u164 164),(R Z2618 u179 179)⟩,⟨⟨(R u74 Z488 74),(R Z3967 u14 14),(R u74 Z488 74),(R u74 Z488 74)⟩,(R u71 Z1172 71),(R u120 Z2049 120),(R u126 Z2799 126)⟩,⟨⟨(R u7 Z720 7),Z4065,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1381,(R u60 Z2233 60),(R u121 Z3037 121)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3524,(R u65 Z67 65),(R u65 Z67 65)⟩,Z894,(R u37 (R u1 Z1666 1) 37),Z2435⟩,⟨⟨Z334,Z3903,Z334,Z334⟩,Z1021,(R u37 Z1880 37),Z2657⟩,⟨⟨Z523,Z3987,Z523,Z523⟩,Z1213,Z2086,Z2858⟩,⟨⟨Z758,Z4086,Z758,Z758⟩,Z1431,Z2258,Z3226⟩⟩,⟨⟨⟨Z153,Z3633,Z153,Z153⟩,Z914,Z1732,(R u57 Z2490 57)⟩,⟨⟨(R u71 Z367 71),Z3924,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1089,(R u37 Z1907 37),Z2700⟩,⟨⟨(R u74 Z576 74),Z4007,(R u74 Z576 74),(R u74 Z576 74)⟩,(R u57 Z1245 57),Z2148,(R u120 Z2910 120)⟩,⟨⟨Z796,Z4108,Z796,Z796⟩,(R (R (R Z1523 u14 14) u29 29) u62 62),(R u101 Z2307 101),(R u126 Z3293 126)⟩⟩,⟨⟨⟨Z184,Z3696,Z184,Z184⟩,Z947,Z1787,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨(R u74 Z469 74),Z3947,(R u74 Z469 74),(R u74 Z469 74)⟩,(R Z1124 u94 94),Z1957,(R (R Z2777 u56 56) u62 62)⟩,⟨⟨(R u93 Z644 93),Z4027,(R u93 Z644 93),(R u93 Z644 93)⟩,(R (R (R (R Z1314 u10 10) u28 28) u58 58) u154 154),Z2214,(R u121 Z2942 121)⟩,⟨⟨(R u1 Z828 1),Z4133,(R u1 Z828 1),(R u1 Z828 1)⟩,(R u93 Z1582 93),Z2366,Z3325⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3449,(R u65 Z33 65),(R u65 Z33 65)⟩,Z877,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2409⟩,⟨⟨(R u7 Z316 7),Z3825,(R u7 Z316 7),(R u7 Z316 7)⟩,Z997,Z1858,Z2641⟩,⟨⟨Z494,(R Z3971 u14 14),Z494,Z494⟩,Z1182,(R u120 Z2054 120),Z2824⟩,⟨⟨(R Z728 u143 143),Z4069,(R Z728 u143 143),(R Z728 u143 143)⟩,Z1388,(R u60 Z2237 60),(R u121 Z3041 121)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3551,(R u65 Z71 65),(R u65 Z71 65)⟩,Z901,(R u101 (R u65 Z1692 65) 101),(R (R Z2458 u64 64) u176 176)⟩,⟨⟨(R u7 Z339 7),Z3909,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u93 Z1051 93),(R u101 Z1889 101),(R u60 Z2667 60)⟩,⟨⟨Z535,Z3991,Z535,Z535⟩,Z1220,(R u121 Z2102 121),(R u120 Z2890 120)⟩,⟨⟨Z775,Z4090,Z775,Z775⟩,(R Z1442 u124 124),Z2267,(R (R Z3233 u64 64) u191 191)⟩⟩,⟨⟨⟨Z157,Z3647,Z157,Z157⟩,Z921,Z1751,(R u57 Z2503 57)⟩,⟨⟨Z386,Z3928,Z386,Z386⟩,(R Z1097 u150 150),(R u37 Z1913 37),(R u37 Z2714 37)⟩,⟨⟨(R u74 Z584 74),Z4011,(R u74 Z584 74),(R u74 Z584 74)⟩,(R u121 (R u93 Z1268 93) 121),(R u74 Z2158 74),(R u57 Z2921 57)⟩,⟨⟨Z800,Z4115,Z800,Z800⟩,Z1558,(R u101 Z2320 101),Z3300⟩⟩,⟨⟨⟨Z188,Z3745,Z188,Z188⟩,Z954,Z1813,Z2577⟩,⟨⟨(R u74 Z476 74),Z3951,(R u74 Z476 74),(R u74 Z476 74)⟩,(R u7 Z1135 7),(R u37 (R u7 Z1973 7) 37),(R u126 Z2784 126)⟩,⟨⟨(R u74 Z683 74),Z4035,(R u74 Z683 74),(R u74 Z683 74)⟩,Z1341,Z2220,Z2999⟩,⟨⟨(R u65 Z845 65),Z4140,(R u65 Z845 65),(R u65 Z845 65)⟩,Z1586,(R u126 Z2371 126),Z3352⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3382,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z856 65),Z4148,(R u65 Z856 65),(R u65 Z856 65)⟩,(R u93 Z1592 93),Z2382⟩,⟨⟨Z288,Z3753,Z288,Z288⟩,Z967,Z1822,(R Z2593 u122 122)⟩,⟨⟨(R u74 Z481 74),Z3959,(R u74 Z481 74),(R u74 Z481 74)⟩,(R u7 Z1148 7),(R u101 (R u71 Z2000 71) 101),(R u120 Z2792 120)⟩,⟨⟨(R Z702 u94 94),Z4040,(R Z702 u94 94),(R Z702 u94 94)⟩,(R (R Z1363 u28 28) u155 155),Z2225,(R u57 Z3010 57)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3489,(R u1 Z39 1),(R u1 Z39 1)⟩,Z882,(R Z1653 u94 94),Z2420⟩,⟨⟨(R u71 Z322 71),Z3896,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1008,Z1869,Z2646⟩,⟨⟨Z505,(R Z3979 u14 14),Z505,Z505⟩,Z1194,Z2064,(R u120 Z2836 120)⟩,⟨⟨(R u71 Z742 71),Z4074,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1393,(R u60 Z2242 60),(R u126 (R (R Z3205 u122 122) u125 125) 126)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3603,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z906,Z1723,Z2465⟩,⟨⟨(R u7 Z344 7),Z3916,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u93 Z1064 93),(R u101 Z1896 101),(R u120 Z2680 120)⟩,⟨⟨Z551,Z3999,Z551,Z551⟩,(R u120 Z1226 120),Z2122,(R u120 Z2899 120)⟩,⟨⟨(R Z780 u14 14),Z4101,(R Z780 u14 14),(R Z780 u14 14)⟩,(R u93 Z1487 93),Z2276,Z3247⟩⟩,⟨⟨⟨Z162,Z3665,Z162,Z162⟩,Z932,Z1758,(R u121 Z2525 121)⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R Z3939 u14 14),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,(R Z1102 u150 150),(R u101 Z1934 101),(R u101 Z2742 101)⟩,⟨⟨Z597,Z4020,Z597,Z597⟩,(R u121 Z1277 121),Z2188,(R u57 Z2926 57)⟩,⟨⟨Z806,Z4120,Z806,Z806⟩,Z1571,(R Z2351 u14 14),Z3317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3388,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z866,Z4161,Z866,Z866⟩,Z1598,Z2388⟩,⟨⟨(R Z296 u69 69),Z3767,(R Z296 u69 69),(R Z296 u69 69)⟩,Z982,Z1837,Z2613⟩,⟨⟨(R u74 Z485 74),(R Z3963 u14 14),(R u74 Z485 74),(R u74 Z485 74)⟩,(R u71 Z1167 71),Z2029,(R u126 Z2796 126)⟩,⟨⟨(R u7 Z713 7),Z4044,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1374,(R u60 Z2229 60),(R u57 Z3014 57)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3505,(R u65 Z64 65),(R u65 Z64 65)⟩,Z889,Z1657,Z2432⟩,⟨⟨(R u71 Z331 71),Z3900,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1018,(R u37 Z1875 37),Z2651⟩,⟨⟨Z515,Z3984,Z515,Z515⟩,(R Z1206 u56 56),(R u57 Z2076 57),Z2843⟩,⟨⟨(R u71 Z749 71),Z4083,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1425,Z2253,(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3612,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z910,Z1728,Z2486⟩,⟨⟨(R u71 Z364 71),Z3921,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1077,(R u101 (R Z1904 u69 69) 101),Z2689⟩,⟨⟨(R (R (R Z572 u10 10) u28 28) u140 140),Z4004,(R (R (R Z572 u10 10) u28 28) u140 140),(R (R (R Z572 u10 10) u28 28) u140 140)⟩,Z1235,(R (R (R Z2142 u10 10) u58 58) u170 170),(R u120 Z2907 120)⟩,⟨⟨Z791,Z4105,Z791,Z791⟩,(R (R (R u93 Z1498 93) u94 94) u125 125),(R u37 Z2287 37),(R Z3261 u125 125)⟩⟩,⟨⟨⟨Z181,Z3689,Z181,Z181⟩,Z943,Z1763,Z2541⟩,⟨⟨(R u65 Z424 65),Z3943,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1112,(R u101 Z1939 101),Z2760⟩,⟨⟨(R u93 Z628 93),Z4024,(R u93 Z628 93),(R u93 Z628 93)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R Z2195 u171 171),(R u121 Z2936 121)⟩,⟨⟨(R u1 Z821 1),Z4130,(R u1 Z821 1),(R u1 Z821 1)⟩,(R Z1579 u29 29),(R u126 Z2358 126),Z3322⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3427,(R u65 Z26 65),(R u65 Z26 65)⟩,Z873,Z1609,Z2404⟩,⟨⟨(R u7 Z306 7),Z3822,(R u7 Z306 7),(R u7 Z306 7)⟩,(R (R Z994 u28 28) u148 148),(R Z1844 u164 164),(R Z2619 u179 179)⟩,⟨⟨(R u74 Z490 74),(R Z3968 u14 14),(R u74 Z490 74),(R u74 Z490 74)⟩,(R u71 Z1174 71),(R u120 Z2051 120),Z2806⟩,⟨⟨(R u7 Z722 7),Z4066,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1384,Z2234,(R u121 Z3038 121)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3545,(R u65 Z68 65),(R u65 Z68 65)⟩,Z895,(R u37 (R u1 Z1672 1) 37),Z2439⟩,⟨⟨(R u7 Z335 7),Z3904,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1022,(R u37 Z1882 37),(R u60 Z2661 60)⟩,⟨⟨Z525,Z3988,Z525,Z525⟩,(R u120 Z1215 120),(R u121 Z2093 121),(R u120 Z2887 120)⟩,⟨⟨Z764,Z4087,Z764,Z764⟩,Z1432,Z2260,Z3227⟩⟩,⟨⟨⟨Z154,Z3635,Z154,Z154⟩,Z915,Z1734,(R u57 Z2493 57)⟩,⟨⟨(R u71 Z368 71),Z3925,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1091,(R u37 Z1908 37),(R u37 Z2703 37)⟩,⟨⟨Z579,Z4008,Z579,Z579⟩,(R u57 Z1250 57),(R u74 Z2150 74),(R u120 Z2911 120)⟩,⟨⟨Z797,Z4109,Z797,Z797⟩,(R (R (R Z1524 u14 14) u29 29) u62 62),(R u101 Z2311 101),(R u126 Z3294 126)⟩⟩,⟨⟨⟨Z185,Z3704,Z185,Z185⟩,Z948,Z1788,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R u74 Z470 74),Z3948,(R u74 Z470 74),(R u74 Z470 74)⟩,(R Z1126 u94 94),Z1958,(R u120 Z2780 120)⟩,⟨⟨(R Z647 u69 69),Z4028,(R Z647 u69 69),(R Z647 u69 69)⟩,(R u74 Z1317 74),Z2217,(R u121 Z2943 121)⟩,⟨⟨(R Z833 u145 145),Z4134,(R Z833 u145 145),(R Z833 u145 145)⟩,(R u93 Z1583 93),(R u126 Z2367 126),Z3327⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3469,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z878,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2411⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3854,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1000,Z1865,Z2642⟩,⟨⟨Z496,(R Z3972 u14 14),Z496,Z496⟩,Z1183,Z2055,(R Z2829 u56 56)⟩,⟨⟨(R u71 Z733 71),Z4070,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1389,Z2238,(R Z3050 u124 124)⟩⟩,⟨⟨⟨Z88,Z3598,Z88,Z88⟩,Z902,(R u101 (R u65 Z1698 65) 101),(R (R Z2459 u64 64) u176 176)⟩,⟨⟨(R u7 Z340 7),Z3910,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u93 Z1054 93),(R u101 Z1890 101),(R u120 Z2674 120)⟩,⟨⟨Z538,Z3992,Z538,Z538⟩,(R u120 Z1221 120),(R u121 Z2106 121),(R u120 Z2892 120)⟩,⟨⟨Z776,Z4091,Z776,Z776⟩,(R Z1443 u124 124),(R Z2270 u124 124),(R (R Z3234 u64 64) u191 191)⟩⟩,⟨⟨⟨Z158,Z3649,Z158,Z158⟩,Z922,Z1752,Z2511⟩,⟨⟨Z387,Z3929,Z387,Z387⟩,(R Z1098 u150 150),(R u37 Z1914 37),(R u37 Z2716 37)⟩,⟨⟨(R u74 Z586 74),Z4012,(R u74 Z586 74),(R u74 Z586 74)⟩,(R u121 Z1270 121),(R u74 Z2161 74),(R u57 Z2922 57)⟩,⟨⟨Z801,Z4116,Z801,Z801⟩,Z1559,(R Z2325 u125 125),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨⟨Z189,Z3746,Z189,Z189⟩,Z958,Z1814,(R Z2588 u122 122)⟩,⟨⟨(R u74 Z477 74),Z3952,(R u74 Z477 74),(R u74 Z477 74)⟩,(R u7 Z1137 7),(R u37 (R u7 Z1974 7) 37),Z2786⟩,⟨⟨(R u74 Z685 74),Z4036,(R u74 Z685 74),(R u74 Z685 74)⟩,Z1352,Z2221,(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨(R u65 Z847 65),Z4141,(R u65 Z847 65),(R u65 Z847 65)⟩,Z1588,(R u126 Z2372 126),Z3359⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
