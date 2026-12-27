import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s2478545 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3227975) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 11208532131) (lf 123159664394326) (lf 11208532131) (lf 11208532131)) (lf 106115691372719) (lf 12986944728738600452128)) (node (node (lf 1302673) (lf 3506547) (lf 1302673) (lf 1302673)) (lf 97318121824393) (lf 48933166964805) (lf 128108541542568)) (node (node (lf 954848893111279748) (lf 116558433779736) (lf 954848893111279748) (lf 954848893111279748)) (lf 16040583343) (lf 6107603027) (lf 679987)) (node (node (lf 121506572230805) (lf 12482797626) (lf 121506572230805) (lf 121506572230805)) (lf 1405158271735889944) (lf 1008925627905638552) (lf 3514795))) (node (node (node (lf 9463472261) (lf 3424597) (lf 9463472261) (lf 9463472261)) (lf 6778331173) (lf 4362592289) (lf 15772459235)) (node (node (lf 5436088337) (lf 3473791) (lf 5436088337) (lf 5436088337)) (lf 10994736881380318601250) (lf 1794253) (lf 7315742821)) (node (node (lf 118209782210711) (lf 116558702215196) (lf 118209782210711) (lf 118209782210711)) (lf 106114751766697) (lf 12544182333624451366932) (lf 1900760)) (node (node (lf 4228112411) (lf 116561118134336) (lf 4228112411) (lf 4228112411)) (lf 9224227824150620029098) (lf 6241869909) (lf 3473689))) (node (node (node (lf 1122439) (lf 3342687) (lf 1122439) (lf 1122439)) (lf 1368103) (lf 811075) (lf 128108474179749)) (node (node (lf 5570256915) (lf 12886007872) (lf 5570256915) (lf 5570256915)) (lf 103915728511147) (lf 100344827939109294114897932) (lf 7449960551)) (node (node (lf 119307817394327) (lf 117659019165736) (lf 119307817394327) (lf 119307817394327)) (lf 12282388643) (lf 103367511432038939215151174) (lf 208915397443644)) (node (node (lf 53328528793629) (lf 15033983072) (lf 53328528793629) (lf 53328528793629)) (lf 532541) (lf 123709890863261) (lf 3195179))) (node (node (node (lf 756683911430455428) (lf 3424615) (lf 756683911430455428) (lf 756683911430455428)) (lf 127005875364007) (lf 125908377247941) (lf 1071984270166769830)) (node (node (lf 46730922074117) (lf 15301927012) (lf 46730922074117) (lf 46730922074117)) (lf 4228259887) (lf 1712335) (lf 7449976881)) (node (node (lf 87421711769747) (lf 126455380754476) (lf 87421711769747) (lf 87421711769747)) (lf 105015642841255) (lf 53332287348761) (lf 1148555359906676926)) (node (node (lf 88521223381137) (lf 14228774996) (lf 88521223381137) (lf 88521223381137)) (lf 35738356244511) (lf 123710025195735) (lf 3227961)))) (node (node (node (node (lf 1597573) (lf 3424585) (lf 1597573) (lf 1597573)) (node (lf 11476983971) (lf 125359358771296) (lf 11476983971) (lf 11476983971)) (lf 105015911309471) (lf 15101321433)) (node (node (lf 1433735) (lf 3219847) (lf 1433735) (lf 1433735)) (lf 128104984289417) (lf 44535120437257) (lf 16040960235)) (node (node (lf 47832447000599) (lf 126454038577176) (lf 47832447000599) (lf 47832447000599)) (lf 3288719401) (lf 102157552558725185994768402) (lf 2056371)) (node (node (lf 121508719730829) (lf 13893058618) (lf 121508719730829) (lf 121508719730829)) (lf 94905178124558541550665754) (lf 14967087323) (lf 3178765))) (node (node (node (lf 10000375941) (lf 3359063) (lf 10000375941) (lf 10000375941)) (lf 6778298373) (lf 11806208975238779502624) (lf 15772442787)) (node (node (lf 11879456909) (lf 10201653272) (lf 11879456909) (lf 11879456909)) (lf 129204227498147) (lf 1794243) (lf 893005)) (node (node (lf 1253401) (lf 126454307012636) (lf 1253401) (lf 1253401)) (lf 864788446912544936) (lf 121510330785989) (lf 1007707)) (node (node (lf 6375858207) (lf 126456722931776) (lf 6375858207) (lf 6375858207)) (lf 9224227823600260169882) (lf 53332555767837) (lf 3277083))) (node (node (node (lf 1122313) (lf 3473761) (lf 1122313) (lf 1122313)) (lf 56628540203047) (lf 1859779) (lf 1062975421309026468)) (node (node (lf 14161191059) (lf 589831) (lf 14161191059) (lf 14161191059)) (lf 130303739125901) (lf 14832738501) (lf 7449927727)) (node (node (lf 119307817394313) (lf 139649252048936) (lf 119307817394313) (lf 119307817394313)) (lf 417829) (lf 119311441748119) (lf 208914457788476)) (node (node (lf 53328528777233) (lf 15436636262) (lf 53328528777233) (lf 53328528777233)) (lf 499757) (lf 1008927827197264028) (lf 3440941))) (node (node (node (lf 86321394720901) (lf 3211631) (lf 86321394720901) (lf 86321394720901)) (lf 8486322024707362447494) (lf 1026937276964839618) (lf 57731273498697)) (node (node (lf 5704425477) (lf 17046757502) (lf 5704425477) (lf 5704425477)) (lf 7449468971) (lf 1712209) (lf 1657385143260479536)) (node (node (lf 102815008776339) (lf 12214362166) (lf 102815008776339) (lf 102815008776339)) (lf 855784546461073558) (lf 48933972287513) (lf 17047486656)) (node (node (lf 123705863938193) (lf 15034081376) (lf 123705863938193) (lf 123705863938193)) (lf 69823350956063) (lf 9371954918371161129118) (lf 3244351)))) (node (node (node (node (lf 1597587) (lf 3195211) (lf 1597587) (lf 1597587)) (node (lf 8338730055520019054755) (lf 139653278580836) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 140200551833775) (lf 1859683)) (node (node (lf 927837191354318982) (lf 3441021) (lf 927837191354318982) (lf 927837191354318982)) (lf 1044928033423917192) (lf 99135754491495030974873608) (lf 16846282987)) (node (node (lf 87421443301523) (lf 100066027552796) (lf 87421443301523) (lf 87421443301523)) (lf 3288702993) (lf 14698602707) (lf 137454121795762)) (node (node (lf 8117414157133615939724) (lf 125356808634426) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 103916399648923) (lf 14967070931) (lf 3211535))) (node (node (node (lf 13221666949) (lf 3227993) (lf 13221666949) (lf 13221666949)) (lf 95119098552453) (lf 12953559217) (lf 13134568226422340206660)) (node (node (lf 11879587985) (lf 11275395112) (lf 11879587985) (lf 11879587985)) (lf 129205167022243) (lf 1679437) (lf 59930162339885)) (node (node (lf 2214797333) (lf 102265856147496) (lf 2214797333) (lf 2214797333)) (lf 1466419) (lf 121510330671253) (lf 8523833403)) (node (node (lf 12819095707) (lf 1695811) (lf 12819095707) (lf 12819095707)) (lf 4362575931) (lf 6241820701) (lf 3178785))) (node (node (node (lf 40134926016521) (lf 3375461) (lf 40134926016521) (lf 40134926016521)) (lf 100616656707747) (lf 42336097181701) (lf 108203214782563847118798886)) (node (node (lf 14161240211) (lf 1695879) (lf 14161240211) (lf 14161240211)) (lf 6936768500368374268044) (lf 14832738445) (lf 140203773485231)) (node (node (lf 972865490711134344) (lf 11543273516) (lf 972865490711134344) (lf 972865490711134344)) (lf 499749) (lf 972895731106496662) (lf 14093884496544902529086)) (node (node (lf 53330676293649) (lf 1695816) (lf 53330676293649) (lf 53330676293649)) (lf 106115557187741) (lf 69825498701915) (lf 3211569))) (node (node (node (lf 95118293049477) (lf 3441009) (lf 95118293049477) (lf 95118293049477)) (lf 2751782921) (lf 1630279) (lf 7047258185)) (node (node (lf 86321931657349) (lf 100065759117336) (lf 86321931657349) (lf 86321931657349)) (lf 11879702695) (lf 6510223433) (lf 1007735)) (node (node (lf 1286173) (lf 13893025846) (lf 1286173) (lf 1286173)) (lf 104465886920854) (lf 119311441764505) (lf 3252619)) (node (node (lf 123708011454617) (lf 15436734566) (lf 123708011454617) (lf 123708011454617)) (lf 69823216672815) (lf 53332690051161) (lf 3350935)))) (node (node (node (node (lf 1409392645) (lf 3457357) (lf 1409392645) (lf 1409392645)) (lf 6778298403) (lf 9371806279240076607646) (lf 7181492323)) (node (node (lf 2214731785) (lf 3359103) (lf 2214731785) (lf 2214731785)) (lf 32438613270563) (lf 745549) (lf 9224444023324234498218)) (node (node (lf 118208171548823) (lf 13087506460) (lf 118208171548823) (lf 118208171548823)) (lf 91880723694654925561987088) (lf 46734814781461) (lf 7986798679)) (node (node (lf 2214846487) (lf 13087801408) (lf 2214846487) (lf 2214846487)) (lf 138001528610971) (lf 9224371956933029675162) (lf 3326223))) (node (node (node (lf 73735) (lf 3162463) (lf 73735) (lf 73735)) (lf 1026915284316102818) (lf 1597507) (lf 13134568226422339960868)) (node (node (lf 1204243) (lf 12214919222) (lf 1204243) (lf 1204243)) (lf 1417261) (lf 7315497029) (lf 130307833233580)) (node (node (lf 88520954929301) (lf 11274879016) (lf 88520954929301) (lf 88520954929301)) (lf 417811) (lf 990909030104334484) (lf 16846250171)) (node (node (lf 14966841503) (lf 14228676692) (lf 14966841503) (lf 14966841503)) (lf 4094124077) (lf 123709890977949) (lf 3227943))) (node (node (node (lf 92918464454789) (lf 3506533) (lf 92918464454789) (lf 92918464454789)) (lf 127005875314855) (lf 55531042086981) (lf 128108608413863)) (node (node (lf 1946329107) (lf 14362402902) (lf 1946329107) (lf 1946329107)) (lf 8707709974640019669132) (lf 663631) (lf 1144045712696787118)) (node (node (lf 32437539397651) (lf 116559775957036) (lf 32437539397651) (lf 32437539397651)) (lf 1499191) (lf 53332287348821) (lf 17114816751)) (node (node (lf 106113677910173) (lf 15301640264) (lf 106113677910173) (lf 106113677910173)) (lf 105565801365660) (lf 69825364451415) (lf 3506485))) (node (node (node (lf 918828891648401540) (lf 3539313) (lf 918828891648401540) (lf 918828891648401540)) (lf 3288670217) (lf 98531217821735768159698950) (lf 15638257893)) (node (node (lf 702645114753925252) (lf 13087473688) (lf 702645114753925252) (lf 702645114753925252)) (lf 12819226795) (lf 123709085556881) (lf 1007699)) (node (node (lf 88521223397525) (lf 125356540198966) (lf 88521223397525) (lf 88521223397525)) (lf 450585) (lf 15101272277) (lf 3350935)) (node (node (lf 2617548835) (lf 123159530176596) (lf 2617548835) (lf 2617548835)) (lf 106115691405495) (lf 53332689952801) (lf 3178821))))) (node (node (node (node (node (lf 1106053) (lf 3342663) (lf 1106053) (lf 1106053)) (node (lf 11476967587) (lf 125358687682646) (lf 11476967587) (lf 11476967587)) (lf 106115691372703) (lf 12986944728738332016672)) (node (node (lf 1433745) (lf 3252619) (lf 1433745) (lf 1433745)) (lf 128104984289447) (lf 57729259987013) (lf 1925227)) (node (node (lf 1237015) (lf 117657945423896) (lf 1237015) (lf 1237015)) (lf 8781505959783715651750) (lf 5704933395) (lf 13651140118577370775602)) (node (node (lf 121506572230797) (lf 13087752250) (lf 121506572230797) (lf 121506572230797)) (lf 1531963) (lf 6241869851) (lf 3547567))) (node (node (node (lf 10000343173) (lf 3473749) (lf 10000343173) (lf 10000343173)) (lf 55528088969221) (lf 35738356162593) (lf 15369789603)) (node (node (lf 5436219409) (lf 3506559) (lf 5436219409) (lf 5436219409)) (lf 96218878664867) (lf 1925325) (lf 893029)) (node (node (lf 6715326495144419672198) (lf 117658213859356) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 97318390276241) (lf 12544200348022960848916) (lf 2056315)) (node (node (lf 6375596059) (lf 117660629778496) (lf 6375596059) (lf 6375596059)) (lf 9224227824150620029082) (lf 6241869853) (lf 3522841))) (node (node (node (lf 1237127) (lf 3375457) (lf 1237127) (lf 1237127)) (lf 56627600613411) (lf 1614019) (lf 1062977070778040516)) (node (node (lf 10134659219) (lf 1597447) (lf 10134659219) (lf 10134659219)) (lf 97318390292621) (lf 14027432133) (lf 8523735147)) (node (node (lf 119307280507017) (lf 123156577386536) (lf 119307280507017) (lf 119307280507017)) (lf 12282388627) (lf 103367511432038939215151126) (lf 208915397312572)) (node (node (lf 53328528793625) (lf 15301640259) (lf 53328528793625) (lf 53328528793625)) (lf 35738221912093) (lf 121510330736797) (lf 3244331))) (node (node (node (lf 756688309476966532) (lf 3457383) (lf 756688309476966532) (lf 756688309476966532)) (lf 6715398561535624495238) (lf 117111747289221) (lf 1071983720075411622)) (node (node (lf 5704458261) (lf 15435874311) (lf 5704458261) (lf 5704458261)) (lf 7449485359) (lf 1695943) (lf 7449747505)) (node (node (lf 102815008792731) (lf 139649520484396) (lf 102815008792731) (lf 102815008792731)) (lf 105015642841239) (lf 48934106505241) (lf 2089185)) (node (node (lf 106113677893785) (lf 14362001487) (lf 106113677893785) (lf 106113677893785)) (lf 69823350956091) (lf 123710025162911) (lf 3359035)))) (node (node (node (node (lf 1204359) (lf 3457353) (lf 1204359) (lf 1204359)) (node (lf 12013854883) (lf 126458870415456) (lf 12013854883) (lf 12013854883)) (lf 140200551866551) (lf 15101321377)) (node (node (lf 1433759) (lf 3375485) (lf 1433759) (lf 1433759)) (lf 792726454291169416) (lf 57729259970569) (lf 15906726115)) (node (node (lf 47832447049751) (lf 139648178307096) (lf 47832447049751) (lf 47832447049751)) (lf 4362477615) (lf 14430150867) (lf 1859795)) (node (node (lf 6936696433977169445004) (lf 116560715481146) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 94905178124558541550600218) (lf 14832853203) (lf 3244301))) (node (node (node (lf 11074117765) (lf 3408215) (lf 11074117765) (lf 11074117765)) (lf 95119098552483) (lf 12953575613) (lf 8634112179769926238370)) (node (node (lf 10805715081) (lf 10469212167) (lf 10805715081) (lf 10805715081)) (lf 129205167038635) (lf 1925315) (lf 892973)) (node (node (lf 18143619768329) (lf 139648446742556) (lf 18143619768329) (lf 18143619768329)) (lf 864788446912544912) (lf 117112149942421) (lf 1007675)) (node (node (lf 10805829783) (lf 139650862661696) (lf 10805829783) (lf 10805829783)) (lf 1548349) (lf 6510321741) (lf 3293467))) (node (node (node (lf 40133852209157) (lf 3490145) (lf 40133852209157) (lf 40133852209157)) (lf 88858040197222780681601030) (lf 1613893) (lf 1062977070777794724)) (node (node (lf 10403111059) (lf 1105992) (lf 10403111059) (lf 10403111059)) (lf 130304007577765) (lf 15906480325) (lf 8523735087)) (node (node (lf 720660063086346376) (lf 100067101294636) (lf 720660063086346376) (lf 720660063086346376)) (lf 417813) (lf 119311441649815) (lf 2089087)) (node (node (lf 53330676293661) (lf 17046683715) (lf 53330676293661) (lf 53330676293661)) (lf 499741) (lf 1008927826794610844) (lf 3457325))) (node (node (node (lf 95117487743109) (lf 3285391) (lf 95117487743109) (lf 95117487743109)) (lf 8486322024707295297670) (lf 954875284410613892) (lf 57731273498665)) (node (node (lf 86321931657363) (lf 85772107743256) (lf 86321931657363) (lf 86321931657363)) (lf 4228243495) (lf 53331750395977) (lf 1657385143260282928)) (node (node (lf 981871590655615122) (lf 13087719478) (lf 981871590655615122) (lf 981871590655615122)) (lf 104465887019174) (lf 53332287234073) (lf 3162371)) (node (node (lf 123708011454621) (lf 15301640271) (lf 123708011454621) (lf 123708011454621)) (lf 69823216705591) (lf 9371954918370892693662) (lf 3277119)))) (node (node (node (node (lf 1597603) (lf 3244363) (lf 1597603) (lf 1597603)) (node (lf 1351717) (lf 139653412798566) (lf 1351717) (lf 1351717)) (lf 140200551833759) (lf 6913040483)) (node (node (lf 1187857) (lf 3473789) (lf 1187857) (lf 1187857)) (lf 1044931881915957384) (lf 99135754527523827993837576) (lf 16040943787)) (node (node (lf 100615582834835) (lf 102265050841116) (lf 100615582834835) (lf 100615582834835)) (lf 4362477609) (lf 14430134419) (lf 8523800679)) (node (node (lf 8117414155484147122316) (lf 126456320278586) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 138001394393259) (lf 16846151899) (lf 3244303))) (node (node (node (lf 13221798021) (lf 3359067) (lf 13221798021) (lf 13221798021)) (lf 125905692598437) (lf 12953559201) (lf 13134568226422340206628)) (node (node (lf 14027071633) (lf 11543085063) (lf 14027071633) (lf 14027071633)) (lf 1053937981860438178) (lf 5436448837) (lf 130307900350637)) (node (node (lf 1677893641) (lf 105564391079976) (lf 1677893641) (lf 1677893641)) (lf 450611) (lf 990910679573217476) (lf 17114816747)) (node (node (lf 14966579355) (lf 1597519) (lf 14966579355) (lf 14966579355)) (lf 4094124077) (lf 6241755165) (lf 3211553))) (node (node (node (lf 40134926082057) (lf 3391845) (lf 40134926082057) (lf 40134926082057)) (lf 127004935774371) (lf 55531042054213) (lf 108203214755541699262988326)) (node (node (lf 7748434236364146507923) (lf 14227767303) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 8707709976289488486564) (lf 15906480269) (lf 140203773452463)) (node (node (lf 972865490711117960) (lf 13087637548) (lf 972865490711117960) (lf 972865490711117960)) (lf 499733) (lf 999917878962077846) (lf 14093884496544902398014)) (node (node (lf 87045020344130017658339344) (lf 14227767368) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 103916399599773) (lf 69825498701911) (lf 3375413))) (node (node (node (lf 112710479093893) (lf 3457393) (lf 112710479093893) (lf 112710479093893)) (lf 3288670245) (lf 56630687899719) (lf 7047258153)) (node (node (lf 117108525703317) (lf 102264782405656) (lf 117108525703317) (lf 117108525703317)) (lf 12819243183) (lf 53331750363153) (lf 974947)) (node (node (lf 85837127663781805736280084) (lf 116560447045686) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 855784546461073558) (lf 15101272279) (lf 3285391)) (node (node (lf 8265006124671624773776) (lf 17046683727) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 69823216672799) (lf 53332690051153) (lf 3375425)))) (node (node (node (node (lf 4630683653) (lf 3277139) (lf 4630683653) (lf 4630683653)) (lf 3020234789) (lf 1581121) (lf 6913024035)) (node (node (lf 3288473609) (lf 3383707) (lf 3288473609) (lf 3288473609)) (lf 32438747488291) (lf 12175328519692063703106) (lf 1941613)) (node (node (lf 118209782161559) (lf 10469572636) (lf 118209782161559) (lf 118209782161559)) (lf 97318524526761) (lf 51133264076821) (lf 7986798647)) (node (node (lf 4228128799) (lf 12885491776) (lf 4228128799) (lf 4228128799)) (lf 102816351084699) (lf 1810525) (lf 3211543))) (node (node (node (lf 188423) (lf 3211615) (lf 188423) (lf 188423)) (lf 1026913085091496068) (lf 565315) (lf 128108474425541)) (node (node (lf 1543675923) (lf 12482723847) (lf 1543675923) (lf 1543675923)) (lf 90673421238059478307651620) (lf 5167947789) (lf 130307833036972)) (node (node (lf 84122774184073) (lf 11274936360) (lf 84122774184073) (lf 84122774184073)) (lf 3959840803) (lf 990910679573102740) (lf 16846119099)) (node (node (lf 8191210140627843104918) (lf 14362001475) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 4094124061) (lf 121510733455517) (lf 3309863))) (node (node (node (lf 92919001325701) (lf 3539301) (lf 92919001325701) (lf 92919001325701)) (lf 100617059360931) (lf 55531042021381) (lf 1071984270166999238)) (node (node (lf 5704425491) (lf 15033171975) (lf 5704425491) (lf 5704425491)) (lf 8707709976289488437388) (lf 647239) (lf 1144045712428351662)) (node (node (lf 50031738724379) (lf 117659287601196) (lf 50031738724379) (lf 50031738724379)) (lf 4228309031) (lf 48934106603593) (lf 17114816703)) (node (node (lf 123705863954589) (lf 15435874376) (lf 123705863954589) (lf 123705863954589)) (lf 105565801250972) (lf 69825364418591) (lf 3522869))) (node (node (node (lf 385041) (lf 3359091) (lf 385041) (lf 385041)) (lf 89464347790445215167578120) (lf 963883583311200390) (lf 128108608659625)) (node (node (lf 954848893111279762) (lf 10201137176) (lf 954848893111279762) (lf 954848893111279762)) (lf 16040452267) (lf 123159329751244) (lf 1007667)) (node (node (lf 88521223397517) (lf 126456051843126) (lf 88521223397517) (lf 88521223397517)) (lf 532521) (lf 123709622493337) (lf 3416479)) (node (node (lf 2886000675) (lf 125358553464916) (lf 2886000675) (lf 2886000675)) (lf 106115691405487) (lf 53332555735073) (lf 3227973))))) (node (node (node (node (node (lf 1204357) (lf 3375433) (lf 1204357) (lf 1204357)) (node (lf 12013838499) (lf 126458199326806) (lf 12013838499) (lf 12013838499)) (lf 140200686117047) (lf 12986944727638820388896)) (node (node (lf 1695889) (lf 3449251) (lf 1695889) (lf 1695889)) (lf 128104447402121) (lf 40136939708425) (lf 7315742763)) (node (node (lf 47830433718291) (lf 123155503644696) (lf 47830433718291) (lf 47830433718291)) (lf 1450033) (lf 6107619411) (lf 2056419)) (node (node (lf 121508719763613) (lf 12482838586) (lf 121508719763613) (lf 121508719763613)) (lf 94902964506261946789871642) (lf 6376087579) (lf 3178761))) (node (node (node (lf 11074084997) (lf 3490133) (lf 11074084997) (lf 11074084997)) (lf 3020201989) (lf 4362575921) (lf 15772475619)) (node (node (lf 9731940489) (lf 3539327) (lf 9731940489) (lf 9731940489)) (lf 102816082665643) (lf 1794255) (lf 7315693645)) (node (node (lf 7895918115861830975622) (lf 123155772080156) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 106114751766673) (lf 12544200349672429617172) (lf 1040507)) (node (node (lf 4228112407) (lf 123158187999296) (lf 4228112407) (lf 4228112407)) (lf 9224227824150619963546) (lf 53332555767885) (lf 3195163))) (node (node (node (lf 1368199) (lf 3408225) (lf 1368199) (lf 1368199)) (lf 56628003282983) (lf 1630403) (lf 1062977070778040484)) (node (node (lf 10403094675) (lf 1105987) (lf 10403094675) (lf 10403094675)) (lf 103915460059301) (lf 14832771277) (lf 7449960495)) (node (node (lf 88520954912905) (lf 125355600674856) (lf 88520954912905) (lf 88520954912905)) (lf 12550824099) (lf 103367511405016791359471638) (lf 1711434935858593852)) (node (node (lf 53330676293663) (lf 15302418532) (lf 53330676293663) (lf 53330676293663)) (lf 4362575917) (lf 1008927827197329612) (lf 3309867))) (node (node (node (lf 9887797112474236461060) (lf 3506535) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 8486285992611741450374) (lf 125907840311429) (lf 1908841)) (node (node (lf 1946329093) (lf 15436144742) (lf 1946329093) (lf 1946329093)) (lf 3154468903) (lf 1827023) (lf 7315529777)) (node (node (lf 102814874558611) (lf 102266795671606) (lf 102814874558611) (lf 102814874558611)) (lf 100617327796375) (lf 53332287332425) (lf 2089153)) (node (node (lf 123705863938201) (lf 14362992726) (lf 123705863938201) (lf 123705863938201)) (lf 69823350956087) (lf 140202699612375) (lf 3522875)))) (node (node (node (node (lf 1335431) (lf 3490121) (lf 1335431) (lf 1335431)) (node (lf 15235080355) (lf 139653010145376) (lf 15235080355) (lf 15235080355)) (lf 140200551866543) (lf 15101305049)) (node (node (lf 1695903) (lf 3391869) (lf 1695903) (lf 1695903)) (lf 1044931881915957412) (lf 99135754527527676485877828) (lf 16846266603)) (node (node (lf 84022336846697872777953286) (lf 92369446043676) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 3288703017) (lf 14698586323) (lf 1859763)) (node (node (lf 8117288054694580748428) (lf 117660227125306) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 94905178115550791936065562) (lf 16846135515) (lf 3293453))) (node (node (node (lf 13221601413) (lf 3424599) (lf 13221601413) (lf 13221601413)) (lf 125905424130211) (lf 12953575601) (lf 1876069)) (node (node (lf 11879456905) (lf 10470088732) (lf 11879456905) (lf 11879456905)) (lf 102816082649251) (lf 1925339) (lf 7315693645)) (node (node (lf 1677910025) (lf 94569274638376) (lf 1677910025) (lf 1677910025)) (lf 864788446912512144) (lf 121510599237829) (lf 8523833451)) (node (node (lf 12819112095) (lf 589891) (lf 12819112095) (lf 12819112095)) (lf 4362575931) (lf 6510321693) (lf 3326235))) (node (node (node (lf 40134925950981) (lf 3514795) (lf 40134925950981) (lf 40134925950981)) (lf 88859811084653856798556166) (lf 46734412161093) (lf 1892455)) (node (node (lf 12013723795) (lf 1695751) (lf 12013723795) (lf 12013723795)) (lf 130304812916909) (lf 13758931085) (lf 110621361574202983892762670)) (node (node (lf 972865490711134356) (lf 102266124582956) (lf 972865490711134356) (lf 972865490711134356)) (lf 4094058517) (lf 999917878962176198) (lf 69826438225983)) (node (node (lf 53328528744465) (lf 17047249022) (lf 53328528744465) (lf 53328528744465)) (lf 4094009373) (lf 1826911) (lf 3522861))) (node (node (node (lf 95118293082253) (lf 3375473) (lf 95118293082253) (lf 95118293082253)) (lf 1384489) (lf 1026932878448541828) (lf 7047274569)) (node (node (lf 117108257235091) (lf 92369177608216) (lf 117108257235091) (lf 117108257235091)) (lf 7449468967) (lf 5436448841) (lf 1657385142991847472)) (node (node (lf 981886983952629915) (lf 12214403126) (lf 981886983952629915) (lf 981886983952629915)) (lf 104465887019158) (lf 12691792317210438565912) (lf 3195139)) (node (node (lf 106113677861009) (lf 15302516836) (lf 106113677861009) (lf 106113677861009)) (lf 69823216705583) (lf 9371950412022486253726) (lf 3309887)))) (node (node (node (node (lf 873787397950718084) (lf 3260747) (lf 873787397950718084) (lf 873787397950718084)) (lf 2751766563) (lf 9371810785588751483038) (lf 7181475939)) (node (node (lf 2214731789) (lf 3506557) (lf 2214731789) (lf 2214731789)) (lf 1044931881915941000) (lf 99135754527527676485877768) (lf 15772442795)) (node (node (lf 118207768879251) (lf 105563585773596) (lf 118207768879251) (lf 118207768879251)) (lf 3288670225) (lf 8043744303020015894674) (lf 8523800663)) (node (node (lf 8117414157133615890572) (lf 139650460008506) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 105015911276699) (lf 14967070875) (lf 3260687))) (node (node (node (lf 7231862348606289805445) (lf 3490139) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 125905424130181) (lf 12953460897) (lf 13134550210374361710628)) (node (node (lf 14027202705) (lf 11543830572) (lf 14027202705) (lf 14027202705)) (lf 1053944578930204834) (lf 7315529805) (lf 130307497500845)) (node (node (lf 2214797321) (lf 11274838056) (lf 2214797321) (lf 2214797321)) (lf 483379) (lf 990910679573217428) (lf 17114816731)) (node (node (lf 12819095703) (lf 1695939) (lf 12819095703) (lf 12819095703)) (lf 4094124061) (lf 105180088500219139439820828) (lf 3391779))) (node (node (node (lf 79790579942186610048679940) (lf 3424613) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 100617059377319) (lf 46734143692805) (lf 108203214782563847118569510)) (node (node (lf 1220629) (lf 14228185172) (lf 1220629) (lf 1220629)) (lf 8707655931444491223180) (lf 8707854109071898083468) (lf 1144045712696983758)) (node (node (lf 1269787) (lf 11543314476) (lf 1269787) (lf 1269787)) (lf 303125) (lf 999917328870719638) (lf 14093884496544365527102)) (node (node (lf 87046200935750735069642768) (lf 14362001480) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 106115557073053) (lf 53332690001951) (lf 3424565))) (node (node (node (lf 112711552966797) (lf 3482023) (lf 112711552966797) (lf 112711552966797)) (lf 26940786647049) (lf 98530627489893313900199942) (lf 57731139051561)) (node (node (lf 117108257235077) (lf 105563317338136) (lf 117108257235077) (lf 117108257235077)) (lf 16040468655) (lf 5436416017) (lf 974931)) (node (node (lf 85837127663780156267462668) (lf 117659958689846) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 532535) (lf 123709622509721) (lf 3293443)) (node (node (lf 8265006124671624741008) (lf 17047347326) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 96111964126363120197550110) (lf 53332690051105) (lf 3408193)))) (node (node (node (node (lf 4630814725) (lf 3375445) (lf 4630814725) (lf 4630814725)) (lf 55528357437477) (lf 4362592317) (lf 106993846205060452603936802)) (node (node (lf 5435957257) (lf 3408255) (lf 5435957257) (lf 5435957257)) (lf 10994736874783114616866) (lf 1695949) (lf 7315742821)) (node (node (lf 100615985488019) (lf 10469629980) (lf 100615985488019) (lf 100615985488019)) (lf 106114751783085) (lf 12544200349672429731908) (lf 7986667575)) (node (node (lf 6375612447) (lf 12885549120) (lf 6375612447) (lf 6375612447)) (lf 138001260044443) (lf 53332555817045) (lf 3227927))) (node (node (node (lf 319495) (lf 3277151) (lf 319495) (lf 319495)) (lf 1026915284114751620) (lf 581699) (lf 125909316706469)) (node (node (lf 1812111379) (lf 12483354682) (lf 1812111379) (lf 1812111379)) (lf 90673421238059478307602444) (lf 7315628109) (lf 130307430383788)) (node (node (lf 119307280507029) (lf 13892911144) (lf 119307280507029) (lf 119307280507029)) (lf 3959840787) (lf 1761367) (lf 1144052309766652090)) (node (node (lf 1318945) (lf 14362894422) (lf 1318945) (lf 1318945)) (lf 4362575917) (lf 123709890928845) (lf 3326247))) (node (node (node (lf 92919001391241) (lf 3359079) (lf 92919001391241) (lf 92919001391241)) (lf 127005338427555) (lf 97926090784102505085681668) (lf 1071984270166999206)) (node (node (lf 1946361877) (lf 15033491552) (lf 1946361877) (lf 1946361877)) (lf 1433647) (lf 778319) (lf 7449976937)) (node (node (lf 10404368998033204142098) (lf 123156845821996) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 4228309015) (lf 48934106603545) (lf 17114718399)) (node (node (lf 106113677910169) (lf 17046683720) (lf 106113677910169) (lf 106113677910169)) (lf 1564735) (lf 105785658228184424664121374) (lf 3359031))) (node (node (node (lf 9961593105864873607174) (lf 3391859) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 92919941079177) (lf 1035941177349128326) (lf 15638257833)) (node (node (lf 954846693886673028) (lf 10201194520) (lf 954846693886673028) (lf 954846693886673028)) (lf 12819226791) (lf 1728595) (lf 811091)) (node (node (lf 121506840682651) (lf 139650191573046) (lf 121506840682651) (lf 121506840682651)) (lf 532505) (lf 14564368537) (lf 3449251)) (node (node (lf 6644129827) (lf 126458065109076) (lf 6644129827) (lf 6644129827)) (lf 106115691405471) (lf 12986944728738600517712) (lf 3342661))))) (node (node (node (node (node (lf 1335429) (lf 3408201) (lf 1335429) (lf 1335429)) (node (lf 15235063971) (lf 139652339056726) (lf 15235063971) (lf 15235063971)) (lf 105015911309487) (lf 15101321437)) (node (node (lf 1302663) (lf 3187075) (lf 1302663) (lf 1302663)) (lf 128104447385737) (lf 48933703852101) (lf 7449960491)) (node (node (lf 47830836387863) (lf 125354526933016) (lf 47830836387863) (lf 47830836387863)) (lf 3288719405) (lf 5839151123) (lf 2056403)) (node (node (lf 121508719730837) (lf 12482895930) (lf 121508719730837) (lf 121508719730837)) (lf 94905178124558541550665770) (lf 104576584825608357357961242) (lf 3227913))) (node (node (node (lf 13221568645) (lf 3539285) (lf 13221568645) (lf 13221568645)) (lf 6778363941) (lf 4362477601) (lf 15504007331)) (node (node (lf 10805715085) (lf 10200743943) (lf 10805715085) (lf 10805715085)) (lf 102815948431523) (lf 1925327) (lf 7315693613)) (node (node (lf 7896026205551422750854) (lf 125354795368476) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 106114751733905) (lf 119311307530437) (lf 1007723)) (node (node (lf 6375596055) (lf 125357211287616) (lf 6375596055) (lf 6375596055)) (lf 9224218816401005428890) (lf 6510321749) (lf 3244315))) (node (node (node (lf 1630343) (lf 3440993) (lf 1630343) (lf 1630343)) (lf 56628540153895) (lf 1728707) (lf 1044961022799544484)) (node (node (lf 12013707411) (lf 1597575) (lf 12013707411) (lf 12013707411)) (lf 130303739125925) (lf 15906513101) (lf 8523735143)) (node (node (lf 119307280490633) (lf 126455112319016) (lf 119307280490633) (lf 119307280490633)) (lf 12550824083) (lf 103367511432038939215052822) (lf 1711434935858593852)) (node (node (lf 53328528777241) (lf 15435874371) (lf 53328528777241) (lf 53328528777241)) (lf 4362575901) (lf 1008927827197329564) (lf 3326251))) (node (node (node (lf 9887797121270329483268) (lf 3539303) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 8486322021408760414342) (lf 125908377182341) (lf 7047274597)) (node (node (lf 5704491029) (lf 17046683655) (lf 5704491029) (lf 5704491029)) (lf 4228243499) (lf 1958095) (lf 1657385143260479568)) (node (node (lf 120409073885339) (lf 105565330604086) (lf 120409073885339) (lf 120409073885339)) (lf 105015642742935) (lf 53332287332377) (lf 1843393)) (node (node (lf 106113677893777) (lf 15033172047) (lf 106113677893777) (lf 106113677893777)) (lf 69823350956079) (lf 8265145767599913156766) (lf 3211583)))) (node (node (node (node (lf 1335443) (lf 3162443) (lf 1335443) (lf 1335443)) (node (lf 15235113123) (lf 126459138850916) (lf 15235113123) (lf 15235113123)) (lf 140200551866527) (lf 8302034753247350751392)) (node (node (lf 1695919) (lf 3416479) (lf 1695919) (lf 1695919)) (lf 8560081976655523119240) (lf 99135164195684672269221896) (lf 16040943843)) (node (node (lf 84023517546408279781031942) (lf 94568469331996) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 4362477613) (lf 14295916691) (lf 1728691)) (node (node (lf 8117414157133615939732) (lf 123157785346106) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 105016045559987) (lf 14832853147) (lf 3162383))) (node (node (node (lf 11074183301) (lf 3490135) (lf 11074183301) (lf 11074183301)) (lf 125905692565667) (lf 12953575585) (lf 59930162274341)) (node (node (lf 14026940553) (lf 11274616839) (lf 14026940553) (lf 14026940553)) (lf 129205167055019) (lf 1053962173398220994) (lf 7315693613)) (node (node (lf 18143619751945) (lf 100066832859176) (lf 18143619751945) (lf 18143619751945)) (lf 864788446778294416) (lf 119311307415701) (lf 8523833435)) (node (node (lf 10671579287) (lf 1597512) (lf 10671579287) (lf 10671579287)) (lf 35738222026797) (lf 6241820749) (lf 3522845))) (node (node (node (lf 40133852274697) (lf 3228003) (lf 40133852274697) (lf 40133852274697)) (lf 96218610196643) (lf 55530505183301) (lf 108203214782563847118798918)) (node (node (lf 14161207443) (lf 1105999) (lf 14161207443) (lf 14161207443)) (lf 130303739076749) (lf 15906611405) (lf 140203773485287)) (node (node (lf 972861642219094152) (lf 105564659515436) (lf 972861642219094152) (lf 972861642219094152)) (lf 3422855189) (lf 999917878962176150) (lf 14093884496544902529118)) (node (node (lf 53330676293657) (lf 647240) (lf 53330676293657) (lf 53330676293657)) (lf 106115557187757) (lf 53332690034775) (lf 3178801))) (node (node (node (lf 112711552868493) (lf 3408241) (lf 112711552868493) (lf 112711552868493)) (lf 3288670247) (lf 1026937276495052932) (lf 7047274537)) (node (node (lf 117108525670547) (lf 94568200896536) (lf 117108525670547) (lf 117108525670547)) (lf 7449600047) (lf 6510223437) (lf 1657384043480219696)) (node (node (lf 981886983952621714) (lf 12214460470) (lf 981886983952621714) (lf 981886983952621714)) (lf 100617260679318) (lf 14564384981) (lf 3227907)) (node (node (lf 123705863905425) (lf 15435874383) (lf 123705863905425) (lf 123705863905425)) (lf 69823216705567) (lf 1843297) (lf 3326271)))) (node (node (node (node (lf 4630585349) (lf 3342667) (lf 4630585349) (lf 4630585349)) (lf 55528088969251) (lf 9371810785588483047582) (lf 6778806307)) (node (node (lf 5435957261) (lf 3539325) (lf 5435957261) (lf 5435957261)) (lf 1400875) (lf 99135754527527676485861384) (lf 16846250155)) (node (node (lf 100615985504407) (lf 10469531676) (lf 100615985504407) (lf 100615985504407)) (lf 4362477585) (lf 1744981) (lf 8523800631)) (node (node (lf 1302559) (lf 12885450816) (lf 1302559) (lf 1302559)) (lf 105015911211163) (lf 14698569883) (lf 3293455))) (node (node (node (lf 1105927) (lf 3277149) (lf 1105927) (lf 1105927)) (lf 125905692565637) (lf 869299194305052832) (lf 13134568224772871192612)) (node (node (lf 7674638256168252833928) (lf 12214255623) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1053944579064422562) (lf 6241755205) (lf 130307833233612)) (node (node (lf 84628054144109948558278664) (lf 13087604776) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 417827) (lf 972894631594852500) (lf 17114816699)) (node (node (lf 14966579351) (lf 14227767363) (lf 14966579351) (lf 14966579351)) (lf 499771) (lf 123709890978005) (lf 3211559))) (node (node (node (lf 84122371432581) (lf 3457381) (lf 84122371432581) (lf 84122371432581)) (lf 127005338443943) (lf 55530236715013) (lf 128108608643271)) (node (node (lf 46730922074131) (lf 14362001415) (lf 46730922074131) (lf 46730922074131)) (lf 8707709976289488486540) (lf 1695823) (lf 1076488969238724782)) (node (node (lf 32437673631771) (lf 13892943916) (lf 32437673631771) (lf 32437673631771)) (lf 1387141673934684180) (lf 1777753) (lf 14093884494345342271550)) (node (node (lf 88521357631641) (lf 15033172040) (lf 88521357631641) (lf 88521357631641)) (lf 105565801365676) (lf 69825498701855) (lf 3473717))) (node (node (node (lf 918820095555379332) (lf 3506545) (lf 918820095555379332) (lf 918820095555379332)) (lf 2751766537) (lf 98531217785703672605851654) (lf 7047028777)) (node (node (lf 117108525670533) (lf 10201096216) (lf 117108525670533) (lf 117108525670533)) (lf 11745452199) (lf 6510223377) (lf 1007715)) (node (node (lf 85837127663781805736230924) (lf 123157516910646) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 450601) (lf 14564384921) (lf 3326211)) (node (node (lf 1335331) (lf 117661971955796) (lf 1335331) (lf 1335331)) (lf 96114251527134608588390430) (lf 53332690018385) (lf 3547567)))) (node (node (node (node (lf 78582687194285503361908741) (lf 3391829) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 2751766533) (lf 4362592305) (lf 15504023779)) (node (node (lf 3288604689) (lf 3441023) (lf 3288604689) (lf 3288604689)) (lf 10994736881380318609451) (lf 1679555) (lf 893035)) (node (node (lf 118209782145171) (lf 13892812828) (lf 118209782145171) (lf 118209782145171)) (lf 106114751783081) (lf 12544200349672429731860) (lf 1908953)) (node (node (lf 2080595991) (lf 13893107776) (lf 2080595991) (lf 2080595991)) (lf 7010609527555859234970) (lf 6510321755) (lf 3326231))) (node (node (node (lf 581639) (lf 3318163) (lf 581639) (lf 581639)) (lf 1026915284316102788) (lf 680003) (lf 130307766132901)) (node (node (lf 1812127763) (lf 12885426183) (lf 1812127763) (lf 1812127763)) (lf 97318390292645) (lf 6241755149) (lf 1957999)) (node (node (lf 88520954929289) (lf 116559507521576) (lf 88520954929289) (lf 88520954929289)) (lf 12550856883) (lf 52232775721031) (lf 208915397443676)) (node (node (lf 18144022470681) (lf 15033172035) (lf 18144022470681) (lf 18144022470681)) (lf 4362575901) (lf 123709890928797) (lf 3408169))) (node (node (node (lf 684626317392527492) (lf 3408231) (lf 684626317392527492) (lf 684626317392527492)) (lf 127005875298467) (lf 97926681115943859833552900) (lf 1044962122311188646)) (node (node (lf 46731190542357) (lf 15301640199) (lf 46731190542357) (lf 46731190542357)) (lf 3288719399) (lf 909391) (lf 7449976913)) (node (node (lf 10404369013426501148690) (lf 125355869110316) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 93696104730988573316399126) (lf 53332287348809) (lf 17114587327)) (node (node (lf 123705863954585) (lf 14227767375) (lf 123705863954585) (lf 123705863954585)) (lf 35738356244535) (lf 105785658223678075989245982) (lf 3211577))) (node (node (node (lf 1187975) (lf 3424627) (lf 1187975) (lf 1187975)) (lf 128104447402149) (lf 44535120453701) (lf 15638241449)) (node (node (lf 954848892909928580) (lf 13892780056) (lf 954848892909928580) (lf 954848892909928580)) (lf 16040452263) (lf 5839167571) (lf 811059)) (node (node (lf 103914386186389) (lf 105565599039546) (lf 103914386186389) (lf 103914386186389)) (lf 335897) (lf 15101272217) (lf 3490053)) (node (node (lf 87650737709102135901454371) (lf 139652204838996) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 140200686117051) (lf 12986944728738600517664) (lf 3211591))))))
set_option maxRecDepth 524288 in
private def p2478545 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2f0e19f83d107452f063a186f90a392efe27f8544977b13c437745cb8c3e196a2e3c5cb0942171a5ddc8bd01210d2e380834b0a412ee634982b2976f08ac15382d0976b0a9c1084bb3866a0edc1ab4bb18a0a173c2a04baf8e4a1d4a5d6c06d03c206523b5c8870ed600023fdc8830ff52eae12c865d0eba0daa3c3c8830f0d2ea63368473091a1504416c82910091df63be882c974f15442a985110bd1297e2ab85650abe27fc52f8a06974b284c38d897c911b281c38e897c8ef71dec4464ba386f225f25d0ca2b11152e7e3958b9d8b5a1d0a5cdc3c11355205e40b849a90a7223c4294b9986f626aa5cbc37d13552e56279849495430dbc1b682fd15412e4e5bf8b9195e21d0a5c7c739047d2e361db8ab897170ec450d4b898092084c1454b878df61bfc3a38b8590ae18ca555c4ff0ab6114c2908aab0c612e0e3608a1e9703186430d8a1e96ff169c28f4b7d8df2147a5a5c45316952dee2e6855496f31d1c5bbcaf10a3d2dbe33f8b6e96eb1d045b9ca6f0ddd2dc61288a7c96df1a8c5084b6d87fa058c1cf4b6b8cfe191a5b4c4730ca52d9e192831d0121286618c8a1900f92d9642b863096c7071c3024ab78e7e215e55b885696c315ac5a747a38d461d023c1c7830f451e463c8807c96bf0dfc4854b5d88e62d6e309864e96b30dec4a44b57944a0d5a5aac07505b12d4e12c836a96a3040c1ee836c969f13c43024b4d823e0dba409c81309352d2e309863096931c1c5a3c11b0aa12d161bf89489687114c3388638964b032c5924b418aee1c8259fc0e70b522ce259ec6350dfa148259cc56516712cee22987d49673114c2924b3782360db259ac3dd06d52cce11986449663112c2924b2f8cf61912596c0e30a412cae1828436827f04fc1454b2984a20daa41bc4610c91205641b877389361dcc40a4b2780ea0b6a592c1af02dd2c8e58682350522191432384cb004e11aa525c1df14952c8633b84f109292c7e08d836e963b1cac1f5871715aa1d0258dc6650c6218e430982270442258433e892c90a7214c4468b198c661bdc3a04b158e220ea42868b14962f0e841cf873b162b06bc0b5480f89de13dc24d8065101e221c3c44829913620a211fc33f07f20e8a11cc239000e08fa589c79510d61faa588c67f046a0a42587c4610a65181e28580ed022a14d4303854e961b08d423386468bc31784288854c9617045c0484a5394a61f8a584c6910e212c1e07a8536960b22243b64b03862e13dc3774b01874616543b04aff8e4a1d02412c335076e0d5c412874095fb1a2436c830105f60e8257dc1b30b2a17a257cc4ff0a851d5e249809d09191d563ab86f10ea92bde398838695eb078c0f289a495e70bfc17a829295e32244410c88510412b961908ae495df1bec3a14ae995d202440b1840907452ba61528ae895db1b1c3734aeb95361bba408c81109352ba620383a08377058c0dd4ae7881a103c0484ae584560a2a571c2a7074d1de63bc8816955b0fec5564ae18ba61d4a56fc31b01212b76205836c95b709542038368955f1c2c29a477b8ef62aba56cc5850b06180256bc403086d2b563a98ad39132222a568c29304020a52567c5a70c092a16329885d950a2172566c33106660cd447988f115970fe41b64ac984aa0242563c57d01e6053a528ca5106ad2b161a3834500292b0e11682909583187c3214abf88260db255ec73707512aee39286af0e812ae639587428f970af43e58740956f21d4449424f84560c6c127828e956b0944559c34106dd2ac60f8857f02a12abe422860489a70b4416984d300ed2ab61fe80909557215c43a882295530954553c40106e12a96128834106d12a8e1798aa1835a024254fc31f04aa0a4a3d7c7830f5d1f2e44988750f952a7618f8090953721bc54cc88f10a52a5e1ff83a2952b143429a477d8efa211a549c3cb0b5a05da547c70b0c462a3c29b47d589fe14823d2c8890f491f263e487d494e7155c39047c9910a1f2240fca73103d1f0644487c0937326e400a4a9191aa27840484a8f81da0052546c50f01a5215644288549307260c45e8014951727e43b189fe95131d3c44c8842950f06cc0b54a85913621b2541c3eb0ea52a0636486c114ff01f424d87911112204253ec36b06de06d40924a7b889614da425c84d109529e62be872094ef17fc53ac88d14e7223c4224a718a161542537ca2f10dd29b63a78a6b913221b2430c88510c129a6089836c94cf19fc3224a658cca1c8244cc89b1131298e4308885113d298630f867b0cb9297e285854e94bb227c52dc88510592966286871094af17042dc84ae8fb71e0c3ed4a558a16153243dc7030e8621ec529c89b111529463c087d8949f03b42878534949b16c43a14a4b83de0242524c87b0e05291e1098644948b166c3a44a4380da0b6a520c8030f3301f43bc8798947f01b40484a3d8b5a17fa51dc20904d528e62258520946f15dc4ea4a3586fa23ea412ca1d11211e063c0882494670b6c16b8203056d28c63fa8a2f911e2232516c8511457226c42e47dd91361f72514c11b13a9289e0bb817300ce05643c5877180021dbe3b8876e944b1f5c511c87510ad2886447881e943f000424d876f1106204a50ec77d0fa9286e395874094331e3c44387ce942f0f4c1cb82d6942b26144c8898b08a61472255c4ab0029092612486c90ca1) (ReplayFast.packedGroup 6 0x191c32284cb08d530de367865a986b16b40e58172986706bc065812698630f4c03682d0985f1c1c29a4c2d86161a7c53f4c278d9e189434c4c0986460c6c60446cd867e08ac128836f06d6045c203809100ba0c8c145411181da044c088814b0d9a01740484c1787f20f3c21b8b67022e2f92601c321086d2fd623380330d6e0b6a574c2a7182e004a56dc347180600422ccc73b0b312b161e78397085a0b5a55ec6210e212a5e19f840b157928ee1a38345095127360b3873b15b50cde19b83390ee12726142836a938b271460682d7099a14e24e2c4cf099614e2204c16308120e7a4e0c33f081626f639b83a09373016405b49b58e6e2a5a4d9c3cf063a0c944cc45098ba2174c40b87730a121ddc30b8a48935f0d1c54641698d462512088c3470a1e04440b480d293332ab40488163073d25ae3a487410b4616cc393881292a70d141d349378e0e14da48cc153029615c409348f98e1e14e246ac90d0442249a463c9e1054e0aac0048011110d230e3878345115b110c29c4077805a01da44dc99f055600244cf82a70556004443e488f87a62b12444c3d315d120963958824802b237400a48819152220243fc8b910fd21f6460887c910f23544dc487591b221d2439c8e510e5218e4568862909f2384427484d91d2213241fc8b1107d20e645a8838906b232c41a44af91a212ba418c8cf10611fc601b87f0888b011c2224439918a10e2442c30117e9220e0228a3a88f7138c23d447d89c611f2419c8d1106511e626d847888ef136c23b447589b611d223cc43d08f111de21e847688eb10f423a44af918e12ba009c013095d002600484ae80230044257401593820052440c8f9002921fe4b5801490fb266400a4875937a0052439c9c90029218e48c8014909f271400a484d939a005241fc937002920e64a98014906b26bc00a4833936a0052418c9b300291fc64618014895312a400a4445888a005221cc4390029111e2238014893f127c00a444388860052224c44900291dde3f887768fdf1fc43f747c78fe21f1a3dec7f10f791eb63f887ac8f3f1fc43cf407d907e01f2000c83f00011eae41f87aa8f1b20fc3c6461d91061872417c88310611f8644187e08f73220c3dc479d91061e72400c8831001204644488108edb22243b6477f910e1dfa3fbc88710711f363fb87cc8f2f22143cb4809910a20223c9c88f0f2507fe44781fe8f1f21343c7401f909a007a40dc84d105d2036426880c898321d4260481990ea21ca405c87510c51ed643a880a8b0f226c2c3470391021c0a3cbc87f0e051e4e43e87028c3b213c30e45879066161a3c7c8350b0d142640d85088983206426041ff8f6a07fa03ec79700f91dfe3c7807c8eeb1e4c03e401f8efe007a000c77500011dde3bb800097eb1d7434486d89753157c5fa4ac589522b125c0c7191751203e26c880e964700245914ae9867e2ba2580c44117012bf62738afc8c0f1cec580457b8af6181a547c449151d2f9619f836c84931c6c1244bc383ae2f9256dc3f91785295e49e8a568d9b0cfc56d424b807a092a086c03b0219093601e824c8a1310fc284461d888218722efc4df0d99177626e85de88bf13742ee445d8876117a02ac43b08b900e601c805488f300fc23c4477807e11da23ac03f08e9043e01d810e89f7102c613446b888611aa030c04100c1017e020805e89c3138427d412580860492093c043024d048e021812294770bdc51d4269808a09a2132c04504c91b5e27386d684c70114131426b808a09aa2f4c4e50bd11456223851488d3110c234446d888611b2237c44308dd1b5627386d48db3139c36c46db89ce1b6a315c4490c5517b627285ec8bcf13942f345eb89ca17aa23dc44508f5099e022826688fb111423e40638082018a5dcc2fb17712bee2728afa985713a43764c298d8e184c3284b0596fa1d0a1d2c3a500f91e6e0008b050f35309e39b87608f2b1d4437483090e9e1ba40d483150f2a0fd23b6c76d0001309602c828a95cb01745724c238dce1bbc361831514fd30861c487e58fee1f923f1c89b0fc52a8e0588aa2983f188c1084c1d8dfe18ca60dc11f06d9292644d8a4898330a9c1d04c178e720e8260ac44b0a39304e15482108f4f03a43b7c15d00021dbc3d34779872e0b4224dc29d09361de43e34c118b9a1532607c12106d9303626784d105ad2dde5bb87429817046c2a94c099776024419f8369808601141b44bbb93122eea603c33f07a6300a602c33f18071ce415583a098030f2c1db891297ff05ac1d14bfd84660b6a5fdc5db0bb229fa5fcc5190a392fde2388b2097eb17f423f85408f6301f40e9878f110e1ec25f9c2330c952fc6041808108312c4e12386c70ca921ae39287428f2b2c4c03e43a590d61e521cfc3a50e120e7a5f7c22112bd2fb61f5898e958b163c5f5818b00e22b125f5c58d0b1e0e8a5f4c98f132a174c4c64be780da062a5f2c0eb0222053228cc6fd0a3218d25f1c69b0c952f8627f851e89071514241851c97bf139c271866095930db41b5811715912f7612a836a97b710041b54bd983c607c42e34b6d87a22db25ebc3dd0d7e1d425eac58b0b1215325e9c1030a852f460818370979f100c2008090979b089c10d894497970114023866094af24dc52b890c953b0c9c54e4bc98822104c0484bc780ba02da5e2c6f30c65)) (q (ReplayFast.packedGroup 6 0x22f44c2847318ae06f40ee81f103da078c4c780911226157c2788aa70b5a09043028c01108621145158a2f0ca61bdc3a14c578c9a36344c689850cca1c7c62b4b839316169c27f898508e61c6433288bb1302261c4028807105228ac5108bbf176228545bf851d0cfe02ec226801b170624c262bc47302a21d9c3b28049131e26542af84f10d8e1c9424a8c571a0536362bb8989117a1d9c3b2847d1b09362e27886029b1303c40c541238aa215340db80c30245361e62e86f70c9d36162a98551174e1c3c0dc8c0e9b0711cc32a4d8198e2356e6ad86429aff00c4250846c9afb19f46bdc37b126135e62a5865e997316942268cb91adb207c28e472d8e5a35b26bbc6ed062624c4225845313221bb4373830f0d362fcc4a64d75891a193c51588049ae72004650c69d194135c602481509adf142c29946a589e2184c352844f15da2a6c3184d6d8e5e29fa6b5c5d318aa3104227848c9ad3227445188a11532203440c8635092e1bb41098049060a0a2a6b3c6fd0c9d359607a8537004e053a6b1c72f0e9d35862ab89850ad61594479898b0236345432c8370989b13dc6264d5f860a1bb2335c2210cd5357632f820119fd356e019846a9ab3072c3004d5788e6193a6aac85d0dd9354e1be88f29aa313c433b86ec9a9f1a9c3744d4d90de2a646864d4b8d8e2bb442ec85d0c9d0406327886510c2206c44f85410df2340a07dc0fb000a04026a4c4ff0a3e1504510882a9a8f0dfc4984d4589fe145c4c2855b142931de2d484f10aca072c63b4d43851a0a44056805e9a83206c4324d3f991a340a63bc60518ee1bba69ec7b5109134ee1178237095534e651586529a6f187c32f4d358e1e14d23a2c74514de1baa699c3a907420f440b54d318f2e2242518c30f0d5610a451887409a5f0edc4bf4d2d8ade2952695c37b1939349e17b8d2698330d1460c4d29868e05941d14d2784120aca692c4530c2615a438c84731556157440e882314561ed432786df0919348e19f8aca97072c045c14d2188ea20044094a418ca2193c1228a409707194c32782431705290652084749a3f14cc29a8d1d806211b268dc0cd024d346649b84c9185d2c2e5e7836b06da09845854d178a0a141c50f4d15823629c2689c3410686110a688c70b0a6d343e3a78a6b0dcd343611086329a172bfc684ca6f0dd1341e3518748990332043578d059446224c3a04bf789e219dc3a08d0111221afc4048bf70cb5340e38a85d30e9d34063a08cfd94de1b9a644c715105222642a08c890e9d32ae2b285251922113453f45198aca169c3a1889110aa208444584530cea2ce467e8cf90a3a1ab435087010dea140c28c88171956088c3bb4c818d5e320267fc65f0cb60bfc1314cfd88a619d467dc6310dfa147205fc389017e1a161c383890d0a05743d6881699f314042d08ce90e8533de355830d16e92a2654485fc8fab25741ea89248abb15743ea4ceb8ace169c675873e99eb1ed44114cf38ace13dc0e68ace837f055c0df817299e315a427881c7159d2a0637786e909ee13bc5404ca389e219dc39f889111262254404881910962c8437786e70bfa0c2418a86c7194533be2d384f10e7e125c404889099db159c5bf4ceb912220842924ce99122208428e4cdd93ce3372521c32514850cf619e85030f25339e39583bb1499339637e865299c7204c30b877099c322ac48b8a7e99bf0fac3a84cdd91b626fc53f4cdb964e11aa40ac437181e2d9a2dac8150b69067e0cf838899b316bc66bc6a90e7d335626c84dd0bf9334e21f843b0a39334626c84df0dcd085e30b8216999f1b043274ccd8c461922665c6a50d3a18bc40b87770a06035c2904cc984821942663c30d0626253a662c3f307e21e4210bc2170c6507260e486048d8b1db43b887910d8a204a661c59d0bfd330626c84df0dd932fe4258602997b111c22487109977136426e8602997313bc2d285fc996f147c25b8520996b1db43db4cb3887e10ec2904cb1833606743a94caf89be13743a74cad887e11045244c8f8e62175c6474cab842e185c28c8a4899531cc41f686cb0ea1327649e8c9c994f1afc32e4ca59142202c3274ca38bae3102650c6a51025327e1be88ec993b00240098011107d326e1f18c6e99331b1c6354c65838e16a42788c64992f19dc5de4c958d8e1c4c3a74c938d3a18543194c918a02167428f4c8f87de1d4a646ca6b0dd131464cf8c50991726942b989a2988f00246234bef84362fba63ccc790aa12f461ee824117a132262388c878d7e196a642c3e707d21dd2335c6130cd618ca641ca99100d320610e863298ff1a2436b4c7d8186049263dca9b0dd131e609085e90a99319663286ec98ef212c43b4c7585fa0992639c73115c131c630f86790c8931be3988c5c98db196c32f82ff0db131ae3a78a5d0a8131a6229863498cf16742d2881698cb21dc631c84b0c09318630f87b510321bbc376869b0d7e190c32d8c5f889611c42464ae18e2a2b8262ec7130d8e1d4262dc80910e13166309865298af202444f4c498012312262ac5d10bae29fa629c5030a3d31460098011001221f2627c6a716851e863da87a0989b13bc53f400180021f1414e4c4b91321d42624c0130022260a623c0130022218a622c0530ad62c82621c30d0ddd310626d8a4108f130fe18786ee987b19e461dc61f1873) (ReplayFast.packedGroup 6 0x4c40e18caa94db1a8c229867119d604cc67749838e4a19fc652899080a726341f4897f0eca26543928767131e22f42b787210cca261427880530cfe19f44c8899308fa1a8c363871314aa2bb42e68a6c80a726341f4897f0ece263c3b289950ade1c844c284f10cca142c392810d11e6121c45e893100a6260c33c899308fa1b1c3898a5518f217342c4874f0a66228c225880d092d260e4988985131a142c4ca8725117a22ec4c886810d46328c2cd85ad0a6614d448980f701de11b468989830942128c313873d0e213296351845301c633aa644c67f064208cc14a8a430c96009c02f4c5b8d4619c45ba4bf7889a12325d0ca750e912ace2b9872094c71a8c2788b4b159e212c42c457b945e2bfa1f4c10d1aa50f9e2a885530e1e178c559410d821a1d9c3b1857f12fe1c842bd810d0ece25fc2bf8721130a19943b189950e4a0f0424388bb1302261c38a83e9132611cc363847f132219fc49883131a161a7c1f386a914ba2fec635874f0dfa329252ec05109ea353462d86ec87cf1b1c1f3824509173174531865488ff1a8c5ae8ba115fd0fa60868763132a1c543b3897f0afe1c844c286650e4a0f0424388bb1302261c33c867d132224c4351831315fe342c5ba888b11221b2c36184f509da20a444c885517f62ebc1f48a7f0a0a150423f8d9e821b121c4c78a5d0aee1c7c2be8985131a262c2d384ff021a25fc3b2899517d21c9438a84f10bfa2a2442188450d8e28844c98d450c3e3222086c98f14ba15f44c585a70aee263445e847b130a1c7c0948487117626044c383c109e2122c37886f70e4e1ca40868891108e21c43a485fd0c0a1a6c35186a90d5617540e88991102e25343cc8c2d0f3a264c30f8c710cb608cc35f8d5112611e7633684730d923552086c98509e213fc2d383591302261c4108a5b1a8a2dfc28e844b089a204c3ce8bf7132611cc2a085450baa02ee05d810c97ef187c32f864304b21a6c49887490cee0c4c63088928917261427884ff0b4e1d0c4458891112622544148809104220644258d4516fe147430280d5089606f45fb8049090a122c0a58d7702061afc5df87190b96264a5fbc4f11a9a264c30f865f0c86096434d8bf712613536336847309292e0e4c684ff131e169c4ca8be90e4a1c543a1888b112222544148821154f212c5d4851c94bb263c3908a5d170635344bf8aa7117a1da423e8d7182362d1c2a9870f0ebe0db2553c6650cf219f44c28991126213c43518313154e2dd26a6c11b131222f43b28d851b1a19641b7837106860d042178bcf1306015c0a84b83823614f44c78487131222ec1d583c112fe1d944ca8d850e4a363433c867d0cb226144c889311a9a0dc43518ca3085e35c252ec7210cca263c2438a5d132619e433e8985132224c427886a3154e2e0c1d583c112fe1d945f48d4d1ac31cfc53a85fc9a9b166c2d685a71226262c07981e30a76054c0ca8027014a01825c1c98f09e2263445d8981130e1d046808b751116224c44a82e30626226440c884b12fe1d944ca8be915c2362c2fe819b0b56167c6114aa78d461bdc39289950eca25fc1898d4d0ddd29764c68721131e2a9c1e0897f0eca26144ca872514b92a9e4c78d610e461bdc37c87250e4e1ca44c289950eca25fc38c87210cca121c45d8981130e13c42398aa713162e0c2d3848d092a114c22689910cfe24c418980511aaa1b2453f81c50baa18045c0c77d0a812a9e23984f1132a1c643908665090e262445e88bb1302261c6bd8aa70b3616ac2d68817122603cc29d844b170235d42e685d50d7e1b243b0879901262f22553caa70e9135ee4ca876512fe35ec3904d618e321c84332898f090e26142788a5d08e625fc6c98d9b131635f43a18891112a2024425848d0c0a112c0e58d610a6d366e2d384ff1b35364e4c7898508e613c438c8665090e13f46cd85a71b26262a6cdc743154f222c4488895105220244258545092a18140818049154d364e2cd898f0b5a244c079853b089613f438787190cca121c4c488bd09e22974239848d0ed22014414854502062b1c1b6814d01562f226bec59b0b5a14d46b0c0f312252d6e33387130d8e2d6a614c6671851121e6cd898f0ec6358420d8d9311e6155c3908985090e262c2ad857b931a046c2bd85510aa61c3c2f1836d15670dbc17e84148af722f46be847c890f366c4c785570e42364c47988bd090e26342bd811b0a1634546b2847d1306196455944879ac2366c4c785570e4226143b18995090e35ee35189910cfe35ea243c6650782121c4c8867f0cf224c44c983131b1d121e1e08aff112221544458a2b0cca1c945ae89930cfa24c41898b75090e367e110863896bb1c543638b5c9b37358420d8d9311e6155c2f787691b36262c6cf898d0abe26126cfc11b0a16153c6b2875f06da36761a183411305366e2b289849b331d7c2a74d619ac225fa6cbc6a3132135863b3898f0eca364c4798557130a15942af898b131a142c08d8d610e42153c6c68d65080617a433c84a10b12365623685329a1b184c6864d939b260df44bf4d938ece263c2b589849b23173452a4d618aae263c4c488bd023636143908d6108f92a9e0de815094bb17bc3b28aa7132a1c4c3638103023626345f484730abe340c52e85469b1f1b1c6854c578b4e1d22553c64d1b1a263438c86651312))) (q (q (ReplayFast.packedGroup 6 0x107c6254e0f8b4e1d0a60ec855183a0d5a64fce0d193e24ca706c37b1c170dfc47a4e099c0e24cc1ba892e9c0f0dec702c37712cd380e49f89430ab22502700c93906f6266a6ffc7d9143a1e044488b049bfb0d042224dfb920a37e61bf89429bef020c32f8de90cc137d6002800f047537ce14680ad052137c6023836f0a9611ea6f0c6ab10492e7612c867d1bc22e741b583710e1a010c23d865e9bdf039c06e8900973b19f45ce825906022f2c6f6c65f1bd7011c23d4bcb84b237a25cec2590cfa26045e5847a96131c945ce40cf86860dac180875d06de033c6f48b090db1378612c8de1169b0d0c5a64de18cfa1c846f382591bc20a441498af304b237a432f854b06de0dc41a0833f085a111445d823101020caa6f4c70d0c4a0dac3ae86d89bcf096433e89810cba152c386836e9bcb187c11a822d088a197a6f0c67d0e4215cc2bb856f0aae09645ef8041188e152c1b783710e1a0d041ee865d088a1afc442875d06022c8c012805900420a345e783050db20cac34982d9075637946f088eb06fa24526f2c9051bc70df44d24de19bc2072c21487f514420df448088fb167e241a6f0c9a711ea266c4d0867118c9311e02082590cfa2f7c4c0865f0e0a1c34313836f06d632f40da830100b2024248fc91f188d35b66b685fc9bbf1c9438a86a30ce2323436186cb0e82316c44584ed09ea22645fd8752820311cc38a855f0ba6040437b86fd18d5377617c82fd0421376e5be873e8d431c9c35087409997148437e86308c5f18bc66585010a413766120828a9baf13c42fe4ce38c2a338a6eac6c70ca1374e193831f179e02446e8c11706e1373e08d857114e128f62e68a3c970b2e1455d4dbb8b4636ea3fcc6fb0e811dae3b587f900a9373608b81508357054c0d5814e9b970b8430285ff014606a43ba4dc985c60b7c3284dc784321dc26e2c1e703b2024204ec09b013a1bba4b2c01708b922f604e80990c05014e029896506f222f26e1c56f0e4136f6285856f0a6917ee0e685fb17261baa3a6c74d0bf21baa6d7c293051a009402f4dad8cce2e0a6d5c6a315fd365e42b8afe9afb15bc39087650cfa11f46be4c2d862e1aa46164d7d8a1615bc6968a71024606dc29a8d4b8b1217a2646cc8d0ea1326644e8a990c612e0e62e86c7191922f64c288f31b5e22f44984a159132317245ec8bd131e014c4b283750ece25fa45ec05312ca22f44c9867d142a263464c8da91b5a2e0a64ccdab0e41285645e89930cfa2d0245ec8bd0cfe2d0445e8a1513162fa62be8d44942b2634239855f00a6259438d85ef09fe36b44c6899517d21c9464c48bd932222f43518991142a2d044c64a1589e219a4309855f08e6320c2298a79131522f602989651b2e22f44c68d4b1b5a265245ec4f10cd215dc45e83c112fe35f43b28db1132922f62bb84f10cd222f4326847d142a262c6968d7d0b9a1d245b98db1112a265442587650c02109c4bf4c838c62320c2464da58e522ec46d28742942b19c435184530b4e159450a87490dfa2d926cbc67f1b2d351633f87209707014c2ab85770afe15f44c6898f1316169c5c184ff075636f46a2851d0cfe112c1e0897f079230044a681e3064208cc6018d470c8e0bf430f862304d536f62be898b0afe263c2d389951b86014c4b287170e4a207441088991122211c3a7873f0dbe36f26e1c5770afe2fa26e0c67d0e4136fe0f180f3029936f64c785570aee15f45f4898b0b4e17f26a2c5770afe15f44c6898f1a8a262a6ddc7290e8536e62d586a90e9136de3a18741097a167c4094db5944214726d9c3dd037a10da6d8c7250e7e29bc5764d7d8b4e262c2858d7c9b5f014c1bb89649b5b1d941ba897e9b5726442ab857f0afa263c4c584ff142936a633c872089171b1c245482d905a151a6d3c04902a53696517882a97032e042fe4da38baa173c53f4da19016208a6cec10306dd366e1868b729a8b169c6a24d938d7e340a686c6a31a192dce5b98748942b114c33886a30c5a145c2d38a151046208451188910c62363637b873e9af714142ec87150d8e11cc6354d778a4e344c3884d538cde1b243764bdb8d3e2f6a67ac30b185a29fc5edc7270e812e4e36586c314fd29de27f85a71725121e53b874287d329d43a1410d804e00cc148405380a6043447983e912fe1d943b38995131e0dfc49884870cfe352c4c84487890e0fa44bf8765132a1d9c4c7810d11e6014c29e8be919ea22f41bf89311aa6228c425880d130a11ec2788d8b026a35344c989810cbe1a3c3868bdb0db1354e38a8725175e340c1ee86bf0d8e0dac4c9870d0cfa19726a5c6a30e2a199433e8993130a184c27884731a95351e33f8233051933d61f4897f0eca26543928767131e014c08688f3090e0dfc498825913261b1c68188a31142203440c8cf50d561a8c4a68991064219fc1198295009226142788d4c99eb2614677c4f1130f19b45764983838e28f24c0c67d0cc122ee3ae83010829014e4c680531316261408688f31a8e121c08688f307d225fc3b3898f0eca26543928a6d1322260c39088bb0cda264c30f82591646197c2a58d9d06dd22ee3928a6d132213c42d388bb1302261c652869b0d56253419082330c960a54071844b00921494655ccf5092d329627885a70e4a1cfc4488893112a208440c884b0dce33cc30286cb0d86) (ReplayFast.packedGroup 6 0x28bc406874117b636dc6a6848d0d521fec4b24e7b8e321bdc37c86531a82151273cc7190d46184c329885f10ca28bc40d87410df2151269cc0531a5e1cac69c8e510d4639ce73a82131ced34e639584730cda1c647398e770d36192c322844b0c2234e42464e778cda2dd43a0830511220a5440480491a9939ce39582130466253c3558741104a224409988091a99318e3b28b1d06fa23044cd854908f639bc72c87210ec616046f184f10aae3654739870b0e1a29f41b7836b0186102c5e480531a5e37cc39582131cea269c119863d129e14e4355859b0e82209444a813118c539d63518d051c4139ce39087630eca2c741be899b0a9216046f184f11ce60d0c287836b0eb61c42739c99b11822c7453e8341067e2b540298d2f16461cac7288c5b060a39c61468025052539be12c8ddb8cc2197c3698bca8a931d9439087631bc615bc7138549135209646f3875d0da60dc46f48d788a931c842ab87650e96169c27880e31bb621142fe85cd100e14f44ce88bf0c9a19b473881c3026a073424b844b08a6269c2a480531a5e1cac7308b770426140432585dd0d3620f45ba8d0105c60e922a4c73708160cfc27d836b06da09542a486d70d1e1c426edc5a7144228bc59c85251bb639bc4d34e718cda169c2788acf14c621144d38a21145e14946ed8e6f88961a6c355864b1cdb08cc4a74b7186822dc2735c32300b239a6118829496530d045944e67961a03dc38585389ccb030c1b64ce599ca151269ccd3910092e5e5cb8767141938de71b8b769cc70edc730c567066a396a72fc361085a0a4a72ec6ab15fd0f9e06583e69cb7038c2d38e309cb30df44d44b8f867e0fe41e8836d06d609541288e3906420c9c0488999035e2e3c1594e578e261b1c35186671b5a1ba41ee886d1cab0dac5158e5384821f02728c37d134d29be35185a70dd229bc39f4d3f8cce1b1c69f4e4f94d6340a372c7250b4e1b926fbc235052937c612c88ff11520dac5e48df71be21c82726c69b0d561a8c4778bf3120d392e2d3835106aa1d245788b7e9b5b1c943518dac9c9315642d385d30e4a2244423889f0e7e17f436f8d029c8f1cac0294e458cce390a639c3eb18e5390e3518d0a9c831afc3754e3f81be16c45bb4e3d93420c3c4ac4e3b934e0c3c4af47ab8d46388442c88550f0222446ed43398d46365c710415f8d8e1c4c39281c70b5a0f2c3a1888b112e22643ed87af18ba1d3c1ab817305c206a42e8833902be0fd43d587ec9c730f446e284369c6f1c047184e3597660edc6ff4e3386820d0c43e4e319bfe0d5a6cecd9d026d38be21b83031b8938b61bc89729c570de44bb4e29808201141494e2786fa2682712c6a3120d388e2d3885910aa1e044488b7f06a61d22710c6a31c3d331638b8cc50f22175c3a94e1f8c26199c3194e1d86ea23d21aec7150ba620a444c8af906ba2b82372cb7f06a61d0a370c7250ba61b9468186e30dc23582372c89d114628bc425873f0dca17f270ac6a30e4a385270dc713185138661be89a2823b0d0c08e4e1786f225d270ac73f12331c4c48c4e1386f225c208ecbcf023936561be899e963b0df45394ad586fa21f208ec11d012129ce3dd896692331b1c4458a2b0f83184c33386508f770de447a411d823a0db22fbc30f11dd0f9e0d78124849b1c4c44988191116226433386c715da17dc3a740cd8aae1c841f389391c26155c4588a730ece1d944a18565127e142c066824d14e235942a7847d0cae1c442c985e90102077421ac06102a10936066850b125e1d944a487170e4a1d9c1998119022a093407a85350a6e166c264844b08ce009c016894502d210d2126c1150232142c4a488b1107e09343dd81691b52188c23e87111a5a164c2f447bb8e4a2bfc39f83cb0b362434156c0f31b79093608a883f0232142c49c894309e225243928665116224f444588971122224c44c87db10aa2064126854d08fa38446d48657128a05a438886ef060a1eec1c985370a66035409c813b01e624342e483cb0946134426283570e7a02dc1098091055a08421c9c665089611b458d86390946133426582130e7a08441c982da8f7712842c68d94849b25242e685e90e9e164c36387110c4e251a066c50b125e1d944a487170e4a1d9c4a188b11c2a040c0668119049a34b42e685e90b1236f407a80f3147624346008931173e0fac56a424d8eca25243928767128624bc3328939116211f43268da9128a05a4126844501ea14d429b859b0992112c013802d086b1cfc48c8891086610d40f188550b922c6c2568bf4849b1c5c2788725066622bc49d81f7068a24c41db83eb18b62bfc6808b1d05c6222c36185d70fba1f8c1af8af7049a1edc3dd87c100fa0c4414e4e158a1622c45388dbf1aca153c23e890d0b9a36a41e58169163a014c1a38345107d384e476856b0ece250a539c9391c26046c2ab88b1127a0dbc1b68e11080a1d9c6c243e78aae22c47048c9f023638045398e1306de0f9c7088d709c27046c2ab870f06820d0c5a3854f088a359449f85651286182c68ac14d004605421f3c9490cca24cc7048c9f023622c449e836f06da0bf47088d851a2a15442a983e70c16178c289814d02a202441e08023015a20fc07f820104be08244a38c3118961aac4964e118cb211f26ccc3710e1e3662625c7250e261b1c57f8d0b1116)) (q (ReplayFast.packedGroup 6 0x22e4094863d1ca61c94278856b1d0217bc2d385ab0b3e38b46be8e1708f6174c2fd888b112a22644258d030c06070c0e68b928bf7174c1bc87250ad617ec6c58843108a226454c8d030d7e196c308861f12f219c4351863306a22bfa2fdc5d30b5a24442cf85ab12d222dc4b78725038607342fd8b931c9d3a2e1bc88b9025218f4729872509e215ac74085ef1d1638b46be8e1708f61c5473b85d315c2389c44e88a3114228bc42588190bfa260c30189110bf717ec748c6a31d0e25e22fdc96f12d216ac45b81cd0b3e070c5c981bd0e4a13c40948d0f15fe17ec33883ab07920c144bc894b086e187c64488850cb53a2e1bc8969116e25bc39284f10ad63a0473f80e30b4e25e43728e271d0e1cfc675888b1122225422688991042212c5bf8c9119e62b3c37a8753033a2e4c3a84e878d361aac638823312951b962d3872509e215ac38986c70cda31746d88a89113a228c450869f0d522884517884b101620643728cf30dda1bf46e48c549ca73a04094863d0bde19fc33e8e271cee385c1bc88b912f235f473f8e2c9ad3184c4508d691016394a740c37906fe24ba73fc56b0e4a29b273ec94506ee25e273bc66d0d8e0402166c2cd0d121aea6b9c45309e219c4404882110aa125c2468133087a136c23c8ccb192235ca569cad318dd31663348c5896e3003c5b84e7384b2311c1484e6f8e263962733c513023e1552634c6690c2631a26f3cde70e4113ce27981d10c091df63be854696d319a43098b689c9b113c22b8a1e9b2b0dbc0da836a963b365447f463d963a18f2723c7250e9d389e1bc897a9c4b0de44b647038a8a206c3814cab88a613c46558b389c3b009c1454e198a2a1c426f8c81b10b12d5e353822716ae387a67dc043008a0dc2653c34302492f062b584f11cfd2eae3a388911042215467d4ba18792089c1ab4b3392460f544ad485d8ce2114c410885510ba332a522c06903152726378874090bb0d545a1475b90ba1b9a31ece1d11e117de2d681cb1741152627885650eb504362a488fb0ec62414278876511ea0f042fb89010aca0434332867f1c4a1d6a086c7630a9224142fb89010b4e23ec2b2876511ea0dd447883c109e222a431e8259021a39343a488951392212c2138ace93931d24449881916e619c4483861f194e1baa086c259021a11bc689861f175518f63b18549120a17dc48085a711f615943b288f506ea23c41e084f11152242423e866d0eb61a6c35586a31c9a23bc483844b0466351432285810e0a1c2c38686210c7a388c36b89af108a17f42e6876106ce15524d7ca21145e2f023adc5a716e61d24213889510962b3a2fbc5490eca23d41ba88f10ec6241447d88a90bee26bc390856f0a5e11ec7268e6f121219b43ad85ad11d603bc07b8b71110126be2a4876511ea0dd447885f70ec6241447d88a90cca1c7c33f867d120e11f4351875b0b5a23ac07780f711020d041288b291d0229f23adc3c109e22dcc3a48427112a212c30286010abe173469689028bef1d9447a83c10ec6241447d85f711d62e742d681cb12121d6c33f89c9120e0014522475b8cda13c439085570ade18144818845108e11cc51788090e9212342258e4c8bef145c3b288f5078223ec3b1890509e223dc45488fd1c32389c1a1850f148a241c33f8d450aae15bc481847b1cde2424336871908e618f4120875b1cfa17dc329869b0d56184459988ee8eb71cac73d8053020605944d745f78cda0f0473b8b75046617da31ec67f0eca23d447f88a906d6102c3ad8bc900a61c446f9872b0c7a08cc72688ef061e2dd2522c8fb0ec624143b288f50782389c287834311fe22a431686710d463a242ab871f0ade37c4481890908e62914120836b08162f240298df30e56084c73a4e27915222044e4834104a21c842b78a7c9c3323ec3b1890509e223fc454800513921c842ab856f120611ec73789090cda11cc58689070d46386419f80530e5639ca70cc6a314fa09045224b0d961a119c73386211a73170c2dd8008948b1c643098e790ca6040c42f836d145e102c7238740939313c445486650e3e19fc33e890712121a8c3098e8f0e1e142c4818a7d0abe1c6423982411906194c225885f0a7628bc52245498ec61d942a486650e3e19fc33e8d95163a378c6318e511cb215ac3098e8509e234e43518e271d0e001474580f706fa2724747870f0a163a4470c49c981ee0eac69783c90e6e102c19f89c10746253c4e48167111208c4036889b08c600d2748ca7d0e3211cc12086531cf22194096880d1a993a3e29b85350896166c3188e8d90ae1d22743c7650ec6378c63185490cfe394433e8e591a72389c35184f10ad61c7c743850f1d1203bc745c37d122a0f2c73f4e898a6e14d4264846c9d0f1d942a4867d1d0a11f463187631bc615ac58e871f15aa0d041288b2914fa102c3af80530a9a34b427e8e27076e1cac2d380e316ed3a160058003001a2b52741c043008a0dba740c75f14a939fe0e385ad17432e843024e2384aa10441b54d398ace1a8c3338a6d16961be47114c6386fa266a2a4c7650ec6378c58e87210aae0df44cb899d1182266c278854908f638642c085171cde396438c866d08e6318c12082511a721cdc205833f06da040c1f383a3075639e44d38e7b1cfa194c3088b0d0e22143c56a4e7d88e619b4278885f10ca) (ReplayFast.packedGroup 6 0x1c9412c804508fa094412a84f10ad604a454f815f066a0edc680869b0d56291c4438959023a08cc07d8644948f19fc2f7812901c6169c72d8e95148d057e27887130d8e0964022847d0cfe1d2c2f7876904aa1c9454f8dc304a215ac1ac8053171e348c08f8863110e110c22480dd18ca191c109815e953f08d465a8c0f0e1a1c3c1b286450aaa1a6c2e68d0e8fa32ca4116842d05190c7e54f8255063e3a5c012828c838f071c05c81210ad617ec2f7874b11ca393c4fe8e7f141e19fc56541c7817204c41be81210ad617ec3a5864d0cfa09645ef8de715961c8406781c70cbe311c5798de8838f1afc023854b06de0dc41a0833f060211140e38e5f00b22f3a0e3cdc30a7a13c42b581291ca2268420a8d73010221c46af8dae817317ec09480b91bd62cc205cc13106fa0dfc09085fb0172268c73b8e5881730df405c867f090e271c47189ef140a283c38a85d30d46071c4b084f10ad61c946b083c91576343c2d5859f18b62254188884b17261d360e18d8a838f28142e9871513e227bc47289c709e215ac15c87251ac2071c68785ab0b3e24a436186cb10222e3c3e88053076e316c57f8319112a073465f448789e239dc50182b78d8e1c943518aed1a0221bc1a88a991c4102e627885ef02521c842c080b9056e1b1c73b89e511b22dc43928875090e34041e583b71c2e248a243c69b0d46280c11a84670c950ade05c81290bde1c842c084f10ad6271c47288e313de28144f88b710e2a174c3928873038e24a45c78b0d00a6283c1db86a31a1e358457f86c30d9616ac2cf888b112a22644258c8f0e9a362a05cc1291aee13c42b5800b01720adc4e389ef140a27c438a85d3023a1c940498327038e24a46e28b8f00a60cd424383b7086e0f745d788a5113a228c3f28a2f10960e245c68aff1b16160c2d581c30d09121e39289ef11c6271c1d583d512c21aac6878d6115fe1b0c36585ab0b3e222c53f8899191d071e0e385ad0796121a15bc00f001604a46bb84f10ad61b1c73b89e5023a1c9419382b700a62e3c49181c70b5a0f2c1f48604856f0e0c1db8d010d361a8c3558a0312b608cc14a8645014a188415b82d49aef022c5548e97000a0492598c67d04b229f632f86610e1a033c23dce8314f904c61bf81210bf604a4332866d0ce204c44a28e51141e238412c8b3108f63a4a598c9ed11c22e745c78053076e09643908dc31bce27ec0678d7d1cc104c62fd86650e420484336837f0ad617bc3a58129026222c464f89470c3e1b746e1893f01c6169c61d854b1a46014c71a8b8d042622443238821166130ee30f865b18da128c3448d808dbb187c2c0847b0cb631b434886890c86119c6bb4131824219b4332856b0bf62b2c09882590c3e37b2098c121025217ec33287210bde15ac3368acb0b0213c472c88e5140a27c45b887150ba61b742cd85ad12522e3c586805310e60edc0778e971876084c11989610d56209457f8131197e225274bc08300be2a7a61dc3431b8a04741938295014a06340ca83e708560db236ec7251ac21b745444acb8bde1d2c0948dc31876011412c825504a2396423e89f113fa038c39285a71d2a2b2c323864508961a6c6754acb842608d471a887300a60d0c5654e959b861c3460780fb042608d471a844900a62b2e08f8aca81f70c9c040870d0e1632d414a84490156029408f8e6706da2bec2f4842b01a616240c880fa981f2f3c60780909877370c0948c3b1cb227f407185a71d2a08d4591828d0e1a10b41b54e959a86084c1168e3510e6014c1a183f906d530ee6e1861f1bce2c8c0678de51875101e19f8255080e0daa749c6610cbe033c3868a7c9d17009c14a4e879096362a651c72509e2328c2e98d6098c714cc29a803101861122090c12118c53a061b58e738e1e1532631c37f127104862fd812118c5260e11386a71c3d048646589d10bde1d2c4c189d51c9e274c2b380e30b4e048433e8b9d04b21c846f38b8f019e014c71a8d7d842639cc146854b0f5710b41b8412182521d2c2f788cb1306275472789d301c6159c4d688c904da0d6423e89db0f56276433f81210d5635f44aa82511ca70c846a341218d8e1c4c2d385670e4a232c4e88ceb0e7e112c4458891113220847238c5d0a3e17341ee84fd1cce15545948121106a08d4323870d06d609540488cb5864e016414a47ab8d8e169c39286670d4638543d58a6f05be07e41148e4b0496140c65a4e4f9b86142c2b7867f0cfa11f4713cd2d18f212842c48d1d9b7a347429949838e4a232c094853d0ac2174c23d8b711afa260c68186bf0d8e276c12c89809307232c4e8889d114628bc4258aff13060edc48d8e17971e014a6bec69b0d461aac4ec89550cfe0c841198d47052a19143258255004e017c31080a505b60b541e782b68bf717ec712474d839a29fa2fdc1290c7a394c2b58e8106f225bc45b89690bf6389c3368e771c2e370c7168e7f194a25e434d86ab12960c841198d470c8a192c14a820d004e017c041826a8bf70de445c81290c7a3a042f7874d0b4e17ec71687151afa385a3a6ce8106f23a44392873f1d160f74094863d1ca60de4278856b1d02225c4488893112a1f6c4108819109617f430285d3037a04c470b8dc31c5a39fc28f852512f21c04225861f1d0e191c3a68213060a0d5c1d584368bf70de44b488b712de)))) (q (q (q (ReplayFast.packedGroup 6 0xf1c2fb411d8016047253bc55914ed2f4e3378d0c8ed710ec3b54b9f8e5e35ea21fc43f1a2d2e263368d24923b2474670499987a22662574c34515d12a867418aa096e319ec6f24b5d801a2dc25a5c3bb173d2cf61848d52961b199c5ae4af38e5233e2461c34711852b561e38c3482630c8c0984acb8cd22d2a55dc1290c792a7e1e08d2e94870f545214a7b807e31023ddc3750f75291e3998c269473189461b48d19312312243cc0451c2101de266807688fb011c23e480387a606540c7807102ca213226ac9f5001213523bbc5010a061ddc401483184120992401c803102e11d466745218c2613fc239855b08a6194c6d085208fe306f40a647e78ab611cc27f86130cd2114c31a885110b220a440687810a8a124c2908103009203540a747cf80b62c4414a82f104d51e8652488508f3f36d440347838356049a372c0ab00c11a9606a8a7a8d3b0aac1d3465789e219b424645fb8b6e16f400945f588ae08a431a44d593ea004c008884c890f184c3348632890b01ac0028033004a0b1415f82c7074602dc26a817d02d510e61d481af1a650e4e336847306310d46050809f0dd50c664148a2b1ace151215bc25901f5071e1fc8137867e0daa098c231184904862e985d11a4103ee33d8d36817317ec2f7874b025204842b5837f017224ec45888af126a327c07d8131026e251c33c8da90dba370c49f8c3b01c6169c652854b0d36348c6388053042638d209bc0fb116217bc3a5864d1cee11f44a08137127e15bc285815f9a5a057c2c48c78826f038c09b415f9b8615bc2858d2d18f214cc2c9863b08ce344c52c41379cee250436387130252327c392893d126a22bc458893b06fa13c42b583590b4e1b946528a890d3e1aac35485d10bae24b440887e702be1814678813707aa24320afc843108a21245158a21145e206428f8b8d0dda1bf46e483f4826f0f740de81cd102a315419f83ed00a503ee27889450ce20adc4a28935115e24ec07d859b021f19c4278856b0e4a1a8c39f8d611122224c44a85d71012206442586e70c0a1b0c36581cd1ad503ee4a280fb0ce213c42b585ef0e96057c09b85fd0ba625040878807145e1c94351873e82bf25143388129193e13c42b585ef0e96210c422884710522a645178809021e250438a85d30d462bfc1a883b70c66014c37e8bd31a4504de4a280fb128e19c449a88af127613c42b585ef0e9604dc404810f12821c542e986030386073439286a30b56167c5c98d0e821f15bc285810f18be14ca09bc9450ce222c4278856b0bde1d2c438889f026e370c2b7850b1b7a043c29984710cae38442258031091a2d34351883f1a2611b440386ef0e22128454c8305072504de49a88af1276250438a85d30c06070c0e685ab0b3e2e4c723410f8ade142c6de8c791afe14ca07dce7f127d02e60e380fb06fe04842fd85ef0e9619b43f880b9090e043c2b78e4f008623440238087174d043e3268a47007a39dc33686c70e260df4278856b06b2038c18c8cb30872184c352845302be2ce46b485211aea2bb437686f90a06136c34e82df0e9e319c62a85d70bea1e7c027810f092e1e8409b443981c60d644f58ced0df2140c2b580e31966324401e866d0d8e1c4c1be84f10b4e1b94652869f0d52149454482eb1022205c22a85d70fce1ddc1fa81f91c690c6601e866d0d8e13c42b5882310421ed45118819108e2bb4376830505be10e44f58acf038607343bf87cf0d560c6221cc61308a6125c5c4863482bf21bc4388a21153220240af885c8173048433686c701f60df427885fb0cfe02e46e18b4d0f5610e44d080e30f060c14376848507ba2ca41b58ad50e1a2c8a3c1c28d1ce208b456a44858cda1b1c389856b10da21e44378a2b11321e0c51087510eaa31bc37b86f900a6193c28f8521067e12142fa8d9c8f57010c3d588c08fe3048433680fb0bf628e454f867f0172370c5a687d10872010c3d5c7ab1c511f462f7874b0ed110e633f87d108721c34224836b0c5f10b473844398cfe15ac591862f087220c43f888870d36329254fce770cda0df42b58acb15762a7c50189c311be27ac4d38dc3169a27ec3728ca507ba1aac594895f109e0c847384acb8d8e1c4c02188c111c20dc469187c107ba014c430889f18dd2a7e73b866d153e2aee33684f1056d2a7e326847d0bde1d2c5018e4f0d8e1c4c4fd80e319da13f437c86fd0ca2218444f874f0b9a1c7c2a64a39824219b4363871301f613c42fd881d104628ac44c88190f8219543288aed0dda11c430886f70d360c143a787510b9a0f74594836b06e21c3c1a1804301721534317884f0e3e39c2317c67f1646110c32145558c221bf451c864682bf184c33880e308a632cc6ba8497167a00fc26d804b043218ba07dc5fb04b2048427880fb02be39642aa8e50948f13c44fe89fb0aab19b415b415f81f61c942fd82590242011423e825104aa13c42b585ef0e9604c405c81c71c9e1c4c36382b713f627b44e188df13d6169c3728ca515121a6c34f86a90d5617344af8e670642213c118815f181e024c0358c5505b60fb41e7805282bf1c3c1b2855481f717ec12c8121008a11f4128837d0ad617bc3a5867f026202e40e38dc30ed203ec27284d7119a26c44f08e67194a20cc34d86ab046a255c32583211d1503ee36387130e9617bc3b4867f1b86) (ReplayFast.packedGroup 6 0x26f46528b6d0bd2084c16b869b04ba189c4e2801315d21a0c34483dd155a28c427080b69463024c06a804902761974331866508e234dc52f8945127e250c49c85a71461297e5cc8d67113a201c6bb86e31aea2c84248856514be10ec46989fb12e6113c38b8cf90ea535de43786ef09e235d61bb896c9a6f2f146b3886f0dd21b9c27784f11a6e0c2449c4d67945e1cfc2d389fb1aea24fa69bc86f113a1b9c69b8d669aeb2a641bb899912e6114c4b64d378ea21d5438b84dd0bae174445b896914fd29be60685c483d70f4c006800715c60a9c4d98ca5059e2714031825d068a26f40f581e31b8a0fec1818c1915d21afc39184b11bf629bc4a48c8d817223b2537c2d104260b5c34d837f114e241c485890111ee19cc2d38a6f0e7e222c448889910aa324c69b8cf90de61d3a5e2c94317330ddc4bb4b5587a6003415382cf05ae26cc6ba82a71382084c10382d7060a0d145aa82f50cc637ac58f8e0c96ab270433986a30e72301434c83dd0d7e2e64374872510de323454c8bc4948f0a9c16783d305ae00340038ae300262ba45238b549aeb0a9c00682cf07a60b5c4d98e068cd719cc63d866a9ae715fc3074d6b899e0642608ca2b11322d6c64a847118211e6e39c87370db10bd617a86d8817703a406d879b017535a61e08966859f00340038ae307a601d41678ae8994b094c6524adf801a2edc1918ade9a6f0b5c168869b042618ca51fcb990e4a31745c1889d06262a6471089a68c7f25144a489471a6e24ca1f3c37712f502d64a289491b5a251a031c2a707a60d1400680630af228fc385870707420e9c16781b1016a08ac5db83231bba024205ac3d3001a001c57182a7068a018c2bc8a3f0e0e0e8416789c50e1616fc31f8763016a0f9a4e2c22f049e0b6205ac345054e0e841d381b1001a17b44e28aa305e6183c05a8090938b0a9c1a282d705a208046b543e78af2357a031c63f068a0a9c006800715c60f4c03180f30afa28fc385870707420e9c16781b107ce271416b82d1049e08046b48c331ae62b9c0f0814c9ae715f46b58d5f8d021c824e2c1b115460bcc04880ad02a50f9e16782a707a600345db86bd06462b9c5aa406387a600340038ae300c62ba460c83450c7e0a9c1cf83e70e0e058c4e28d5e906f08bc35a88369acf13c44ee4d5f86da18f24e2cb67138a05e421b41f586fe24ca031c063001a0a9c4d983d303ea27043b44c7d8e4a2b8231fc50b0ade28fa20bcd2f0ce22512127c6b31abd07d6153800d00c626cc31e4063859e0d14153800d000e2b8c1e9824f1ace018c16b82d10c7e080410386811ae6004c2e184cb03ea131c0418081016e371420b8d6b081618f220bc3450e0e1cdc51f8539082e15bc63e836e83eb2ab45738d6b073206440d681f49ad71c4457e8d6a9ae71ce434487111ad7198c2858dea859f0a9c006800715c60f4c1a2807500da004c5568ae70c52254c39c81b11112105c6ee8301059e1a626b3c2a7001a001c57183d3068a08ac5db8c3100ea004c31489531bba35aa127c2a7001a001c57183d31ace08ac5db8c3100ea017c009824f12a635ae0d880909acf0a9c1e98d671ad327041fc87689acf001c03182a7001a18f41e9842f155a01b405b82d7098e13826afc6b50025354e3518a029a731ce43884d3787820ce25aac2f316a934ce69986730cde283a699c9450cce251a5aac9b3082d28fe153800d000e2b8c1e983451a662d5411786231bba34dc23080130d66254c16c81b1147d34de311822f0a6619242e186b300252d5669982a7001a001c57183d31d122d5429985c30302254c0094b55854e0f4c1a2800d000e11b426584c9099a2d5416b8207154606441cc87109a670a9c006800715c60f4c60c8ae9073e34642e1807502c603cc29984cb16aa0b5c1158b67193d34be339867713b12666351863884bb0804104825d18622662692c5771bd534864d587631349345e4be876312ed34360288b9495c70f4c0b3873b14762b8a67cc3150612309a36fc72f0ba21d3c36f85fc937b0ffc4de4cf587f60e7a63dc6c718f50ac6158895299e3169c2924ce18ea60bbc3a749538e72254a667c2a505a131e639d81670745309650883e512f12bee19f850b14e234b463c804315f61cec52c85890752083c6124cbf8d5a16ac3a44cb980da0b5a65ac5b109fe156c5bb4cb39b2a0dac10882f908291cf665e84ab09521cf2655c21f042a1dc2652c3450c4e08ac5da4c918a6a34e47444c8987a60e8a635c1670b31319e385864298cb01740a54509995a1422631c6671cf131261ea8c8894bb0c5452e4bf588c62fd2518c56518911b361e28a308223002c0884121887a048235ec00d0d991ae633e8de688ef1cdc399873511a106962d387250e86222c44c8d030ab220a427f87150ba6150444888210a3a22544258ba915c20bbc57c81a509be00ec2ff85fd01421dd440086c708ed0cbe35c84a30d790ca61948083065d142626e85088f2b32bc3ca4c5f862e33d2611ccd118452a066608a808d8b137c3624c559976372a531c66d14c5297633b8a5c97eb00b45fa47e78e321f9a626c43b1c9931263388caa86bb15641ae4b9389be2e4a623c4d91899310626e8da28f3b1c643ce4c378aca32e25fdc4dd17f530d638a8c6a984f137462a43198e320c62090c4dd024130963858c628bef)) (q (ReplayFast.packedGroup 6 0x285472a888a811b27d451f89f10e261b1c20d80b5127a023450a888b1a8a0db43b485570ae6040c4e8839313c9023605a893d0d361aac4ab823316da192c046812588361da2046c0b5127a023424e8d4506da15fc2bc8573024a00142354b6d816a19fc49e4b5591a227d43928ae318ba26f64f88a3f13792b8e4fa8725083602d449e889d145e1d0458e86a313da3514537c57f0ed128fe05a893d04b219f45ef491f8aee154a468c4e509ce13ec4de48bd8d5216cc3a44477894e129424e88d109ca139c23b83ff0ec120ce35587408b3b078c21b40b5816a29ba0ccc6a919f102d605a8aeb033102d64f280b503330dfc47f40b59066155c38f857d0afe27444f089e9123e13fc27886771362233427184d709ce1c5473b85d313e230dc2e5865b13da184411084530c6a35b442888590b3a1a8c414880d109602d42a184970c061b2c3618199117a29fa419c833123f27d43b28ae29067247c4668a3f07560f041db83c9133e014c4ab876703c60fe469181c7067e27a421b8113060a2d544f686a31cae27c412f883301e201c40a981950092166c4e8855f194528fe571891f0ece27a40d289e11b7e1c840818b5513da088451f4b558b9622144f84a3f8cca174c38a86a315fe222c448882910aa2744319855f0dfa150a48fc4a5094e127448f83cb147e267c3b3876513d217244fa85ad0e4a21ac4458897112222643ed885506fe0ddc47f897115d6279468186c713e2172c4f6822116aa0694339899901aa2784225857d0a752d563518a7713c215f4390866515fb2e1c1ab4aeb89c61394574c57718152b8e1bd899e95bf114c351851d15e21cfa537c37712e1172e33c85ca94cf040c2a34a5f82260dba523c5d315c236cc2ff4a3f84da1294253849d1a5528c62d38ab7159528561e08afe8b97138c27385ca937b0dd44b842f18c460bc24a9c9e5110b39dc4e847d786021b6a3cdc37512f119ae56589548cbb19c42788aea88b7256c73b895488130dd44bd432d8cfe37ca178c22d14cd0b3e6e18dea83d73654203809081fb15cc6f540b5968619c442a887109e21b9a058c65d07a60a9c22d89c1001a0b3c0f5840909461b543cd866b000e2b8c4e28adf065a003415383d3000e2b8c16789c508b627042048adf03d619ac03184a30daa1e6c05a83dd18321c141a2800f04260b6417884cf0162065407e8be5027a357a196c3050c7e0dec19647a198f6387a196c9a713520cb44d5466b87a60a9c167845b016a0f741a282d104020daa05ac3d3059e0a9c22d840915be27040f584a3001a001c57189c50daa1e6c1e980b50c7e19ac34d82d7060a0dec4d389a91b5a26aa05ac3d304260b4405a837b146119ae699863f06f619aa3cdc3f90f3519ae51f89a888b707ac25183d3001a001c57182a7059e27141a2845b136626f45db82d705a21a6c10986d50f360f743358a1512f119ae1bb866a8f370a9c1e982cf001a26cc16882011c5d19ae6998949128a251c49787250e26184c3638e1f10a228ac44c865106b61d4222dc1eb07a600340038ae3054e0b3c4e28e0708b619ac5518e0904562b7c16c81631ad519ae1538bb705a224cc103879a88b7381c1e9800d000e2b8c15382cf138a30641cf873702c62b7c499892f12920f9405a82d1042618fa05ac30501690cb6351866a83d70f4c006800715c60a9c167801315d218a439c81eb05ae1a644d982f308b61e8419686da8f4307ac15383d3001a001c571801312a6058c1658a4688b70a9c1e9800d000e2b8c009895302c60b3c0f582d713662b7c3148ae9138a1e8449941eb87a60b3c153800d000e2b8c009895302c62b7c57483dd138a0d143eb845b128a24cc4d989bd03d60b444a489470426221222dc3d3059e0a9c006800715c6004c4a9816315be1f5c52f89c51462116a52fc3d3001a001c57182a7059e2714699867303d6269a518c3d304260b444d98221134d116e3eb869b07a600340038ae315d20f7415382cf138a28c432e845b135128c6006800715c6004c1e982cf054e254c0b18adf15d20f744e28345137a07ac1fc8e7d06ee28564bd897d110b38843928a1510a11f5e006800715c6004c1e982cf054e254c0b18adf15d218a44e2837b0f4319743cdc41b054e1e6c109863f138238223cdc3dd054e0d1416882111bba0c1413489c10169116e51f832d9382381a111c6730446116c4cc42f185a20844178832c8cbb0b2c0f58ca51c110e663eb8a1d1446224458c42cb87a60a9c006865d068a189c12f82110596018c0038ae3059e271410989c103d632941cc8b5506f6269a1ccc169073119760f5865d1bd60d1412f8ca5163e327a32ec2a7059e0f4c16b83450c4e097c4e0866315fa1e6c180836a8733251449f8933129224e41e08d971685097612f836a83d71d9c0f583d3001a001c57182a7136632941678063068a26f40078a6f032a03f460b825d0e4a25241bb897c84bb07ac0068063000e003c15383d3059e26cc1688ae314de065407e8c1701aa06441a289bd194a2db42f489c504260b5c34d825d0c4e297c263843707ba2ab4442865d073202dc3328a310e2213f43d08b9917891e864fd89ff12e6324c30a83330e2e1e825ccc5a70e7e2244410885516fe324c2b289d894bf07ac0068063000e003c15383d3059e26cc1688ae314de065407e8c17068a) (ReplayFast.packedGroup 6 0x23a41be89ab0ece36744f089ff01c6159c2d38b77076e014c1e58b8f1255278647489e11c9e36066c08a129b5b18bc5d14da38c3e08cc323499f92fa1c6c38e8a13133e281a4f0cdc10cfa09644f04d9d8ece1d945064d8584820f741b84d818e32281a6bfc1291afe1d9464f4d7f8c5e2d126bec71b13b535ee505871b12ed35e64fe871913ed35de4b9871b13f913962b484e498f7283c38d8978986f30dc63d4d6d93461c644d44d6b8b3614ea6b3c9230e3224a26a1c9db0e32275269bc96d0e3a2752676c9790e3a280a651c9470e322502648ca0b0e322802642ca030e32283a61bc71b186d31ee4bd871d1409311e4ad871912c130de38c897497df2f345f7892c98332064375448f8e1614a4324412f825e123a4d8c69b0d5639b46384123824636f234bc62f0dea1bc469089b1134107ae34b821080ef01dc0f540b180ee02c2165c0770595305e03b8c90953b01dc54e424f80ee093a2fdc0770bf5271603b89c480c701dc0314c0f80ee38e2604c0771ba52e3e03b8b8e823b01dc08e4beb80ee303a5f2c0771b092f7e03b8dc4961701dc585400980ee0022008c07700212b6e03b8ada822301dc0884b6780ee2d9a5e7c07718111af603b86bc936701dc4d9401380ee004a5e4c077182d2f1603b8bce954701dc5514ba780ee2f22573c07715cd2b2603b8ac8954301dc5504b9980ee2e9a525c0771495222603b8888955b01dc556409180ee02425b8c94b0e3a256a5b6c737153d2d561e089a896631bd43788b1d8b4e2b7a57dc9670e3626a2575c9670e3a268a571c3c912c529f60c581950b1e05ba536c2210d4618ca51fc07505a23034017819494630f044fac3c9129d27a635a89e893e303dc4f6c4630a7527a611b84650c9527961e583c11229274603b8beb002200242578cbc9363038c2d3856716ed233633d89e4902b14cc01885348c5f1c5c31789b10e2a25d42b7897301c615cc4e847ab944618c2317c9b10aae0dfc38a87130c5e251c502856f0ae627f450580e300ee1c4c37a86f10b4e2ddc1e083cb076e26a44948053067e3a0c5c7462f93620dfc38a81290c5e15cc07e8b31128118be4f4881504b219f44d8874b025227b435c837d0f5609645a68769063e37a436c865f119a152c1a083710c5e12aa4f6c517136204a42c049e9902a26c409482590cfa1c543a586f113c21da44fb89f9038e1ae45a6805313a61afc4f283b709e227ec33886a31a01205603b89b10aae0dfc38a86f50de225044a1856f127e038c2d38b7707560f041e583b7079224cc4868931125a0cfc0e383f91d0609846e2881493cb187c5b88b231a8527862b782cf14f927461bf892f0e2625ec37a86f112ee169c676882111223a4439f49b1936227443b38e6e93a31c4c4d880b9141526f62b3856913ad26c60948dc113621d9c64f49b19b820dfc05c8942933f19f46e14989928e25c66a28a0e92af19f449c49538ade071c1fc865915f523fe0de8e868dbb187c33c8da91b860b3c36e80450cbd23366bc836e910b19cc31945cb940a36f44fe44e7867e0dba272c4531659138e33e8a7889af2a644c144778f7232120e4c44b021f11cc32b40b589ee0722046c1e31805021627f8ade80ef02344cf808500ee26f2047ca2d15950216442808d133e0edc23b4077811e254c392808f016a138c2728d2d13c201dc6a289ed021e274203bc4e309ca34b44f08725011e22141d5808d133e02d4042857713a2043c4f6867f094e1a6c355895704660c84624864b00ee0b6a253c4f10cda169c6d8410f8d4628c2047c0b5011a267c4d888cd09c6135c27289f10b9619f44f687650e4227d43b389e9011e2794696857713c223fc4e885a7021d023e046899f016a19f43b389e9147e25c43b289f50e4a1c842e589ed0d46023c39f85a713c215f41bc88fe811f02d4046899f0cfa139c271865b0eca27d43b389e90ba628fc4b887170e4a1c842ab870d0e0a18444c08253110a0eac4d888cd011e129c44588951132212c5d78d0319c20f741f983eb0d8626241d082b306660c8452484370a0a06f46238602927b15dc6a24885811a267c442876513e92216536893d13e202d4046899f0e4a3174442889d048228bc3a086a30d5627b4729895694db02344cf89bd011a267c3b289f5110a0d6c4b8893d13e202e447f8aeb12a5221649e89f1011a267c44288ff017226f2442c08d133e22144dec76713d1221605a84e309ca22144f28d2d0aee27846a285a71c2a27b223bc47713e924f605a808d133e172c51f867d13da25c435187650e4227d43b3872515fe27a4445893d13ca0d744f0857d1c2623fa49ec08d133e02d4271867d0ece27a43b289f50e4a1c842ab85cb13da1394696857713c2274453688fe811b0f0404640b5816a24f2468c30f0d56342a252c13b0515023604689bc893b11cc2a0408d91a202344c483350e56106c252849d06ea2c744b88aeb13ca1c6457189ed0d46199c309874111162244524885509fa13fc31889e1089615f43b18e8f0a6603cc2e44ae386ea25c420d8b1d15d6279438c88d1011a262419a872b016a24f446684d71a8a1d8c2ab857d13d227444f0866d08e615242d384ff14ee1aa46d2887b01d2036c58048d1811a26244fa8ae31935023646889f516aa0f741f28971067e27d451f89f10e261b1c04689ed0d46))) (q (q (ReplayFast.packedGroup 6 0x1a8c682488d940e2504501888994da1d163518d968dbb1d943178e6d111a0edc1e48053038e0cfc0228b0b03da2f24571871512b51a5e31787650ece19e46d485570d2e15dc6e18b5911f630ec48084711c7223b448286770b4e2db427887b5164209e463046979b5219e44468e6d0dba391a32cc8070919007600e8ab317ea1a5c57d862f0e8a30dc2bb8d4518f61bcc37887631af60f04351899f1122225442a884b08fa2e4432c84f10ce235dc62d86310a1634b422585cd0a66166c21386008e8b23c438d89088d2f2fd400e862f0cfa1a5c47a8b4115d51a5e559801d17ea0f0434b867d168218f238ec14d02a6046402e80908d2f19f4317871d14f21a5c6f58d370e961d8c44486591d3a33b430f8c870dea1bc42788ad50b4e2244410851d08962b046d1869b16e20c3c3a24c8583c2024238ec8f10e3a240a5fac01d1c112e466be896c96db1bd437888931046372c39f488f911e31aa56cc5bb08c12b563788e0e9113345c38e8a008fef13c464146d38da638ba3acc73707a62222165c25f0cbd007655982cb003a04342bb8e79166100763b1801c8cb31bc41e085a717223a4200ec759192218bc32c8d6d0dea1bc41e0801d0aae15f438f8d431af20da42d38c850e862ddc6f3889101aa039c0de88211ace147422587f715861c341a183410c86191c34d82350a9219b44394ac39d062e9c56447f780ba052c08982850f1221d438c88728f1309445614285846a01a401a401d8eb235b41e08c910c5e19643a586f30de23514642899f0d46225c4488893112a1ebc42a881910962db433286310c662c0c6a1844b003a113c109822709e2114c62d8d79060a0a1406a80f31ace109c56a85ad152617dc30081a315b2019c2af85dd0fee1e22142c5370e1e143c7418e23050a0dac145805d174d0a161288285088e06ac0a98035014e02425b6cd45190a324453c8d7906d2350a3acc10d04b219f46e08d251bb503ee07d8d251b510b2e559876315660b2c3ac8c9f08fa2cc62bb8d7093932af4230475999460dec6b6465992061c6448443698aca2cc2165c2cb15660da464f811b0aee35c432c8d99163d0da61658b41193d0b2e559862f0de21d64332867919d623d449989a51346269c4cd855f09e22cc453686a3134221542be889110e2272439f86ef07562db454f89e51462166c182840b067e0b2c60380f30a6a14ec1b48d2917ea111a675c7590cf2327c33286f30de21c7c1e08e031caa0dec49a88af1286251449c81690abe13c44cf85f718b6224444a890d062e0c2c42a884b01e618c4747844b089e143429d859b0b8617f464e8683188130561bd89428eb32acc7498933134a268c31788f514f226842ac8759134e29e467589a08eb3268c31788f514f226842ac86f50de2187c6d48d251336196c2d3867709e21afc3ac875d1d3e1d0c68088910d36208460a8ac09d3f0eac54f89e51a520cfc6bf83a302ce1452701ce0106f6250c4a2893f1c062cc274ece9d0ab215944ea4e9d93ee157c4e94e9b81e23a6602b81529d2f3a0c5d3836b06da098408b80909d2b07840a94e939d26327c3908a790aae38041bd8943128a2cc449f4e939bd61bd4378861f0cb61afc64f8da914f2155c1e08e0106f6250c49f84f10b4e1d0c6f38891084e20843a28dcb8a3a1a6c6e54d099a121d02559cab3174a22343178b590aee37047044e918dea114c2b2851c974b2e94389871712f50ab62cd85a70b5a25cc1568910911b223438b871512e92d66485871711e12ace5598b589d1719ec5914e7f80b634540a78aa3005e0a2a559c769156639fc743c57f1b82046c390847d168e154c387860b163e0a140a84e7f8afe37046c04ab38ed218bc7268e6d0cfa2aca73cc721179719f423e43018cbe1984386836b06022f2a5acc769193e15fc3788b59135624cc38987151352268c6d4811b134e34bc3518a6d10aa22443a08a9f13ca28c416581e5029a345472fc0eb10f92d665ac87131cbe39c61bd89469cbf1da464f857f07821c5472f8da91ca638041bd893f128a03340b4899f1cdf21744484e538236394c6e14e6d92161c544814e6199d221aa72fc37b1281396e1bd89a89cab25041bd89a29ca7142c6e78d650cb2374c58f4889975a2222727c577023611f45f24d819b021c4c38a8a049c9b242c38989089c8f349461d46dd9b5215f436e4e3984b22d344664e2f9bd6198a714c3b71319385e1db898a9c270f044d04b8f971e01140e34e118e1a096432f8e711ba537f63998abc944b289431b4dfb88160cfc1b94ded84b2374c07d4de984aa02426f3c6f107d22d3a6f2c73508c2191a6e9c3431bf9372e2258ac09b8b0024008801310e911862338461095e004400984429b6b0044009800910e529b63798a6c9b67188c38849f18b8627c256ec33f15b936b612f847a9aff1cdc19f87109a43010c023855093c328444ff8a0d166227724cfc6f10f451a5e4fb871d12e518be31789e106fa267c34b8b1d9b3a34824cfcafb0eca2e9234bc62f06fa27846bf867d0e42155c4cf8697163a1d944d089a719d72cc44cd4b1d8c5e1bd437889ff14222c744ee46978c5e35fc4f0837d0cfa267c3788dad0eca26c44d0869701c628c4675844b1b45267e4cf8dc30eca2baa4f0c9e11afe36c6094810c9b5f112c6b549e19afe18bc09486f50de2) (ReplayFast.packedGroup 6 0x33ec20f81250e96106c2bf802906da0dac1098113040202bc01780251d8a054c52581e5030e09841ed823706f618fa057c57f0956127c2548d2b1a8a0964765884e80530f7467d841d083e0f8c092874b00a615fc19f836d06d6046c089811702fe00a4762818702a60dec4a082f702e213a441f825f04b6359c04887390e7602bc52b85ed1ae513a60b8833f06da15fc7628cfb06d6044c0c38153022e00847648195125a301452b42f7883a106c61d41879496079417b8b1680530f8c029833f07ba0db408b811302360dac2bf8cfb083a107c3a5851706f600a407f8ecd067e0db409c81170226046c1b58cfb107e0974104825b1ace0e7c04887390e7606047634029827203542bf80f100522c5c17b809109d235140c38d2706460b6c5e384f90d6d13a620d894109d224320c3c4ad0e722ffa0bfc3e300a60cfc1ee836d023604942bf841d0836061c0bf8ec506f624b44a083d31877243407384e9987638020bfc3dd07c6014c19f836b04820db408b8113023604942bf8cfb0e4a107420f85170836035409c817f07b603fc014837b1d9e2b246a28259179e39ac5e3866509d2354c761898918b6276a761c7251d86395c4ec4ec3996a14844934d539aa63b0a767c90d128232d4700418787c6014c19f83dd06da045c089836b024a15fc67d841d083e106c15c83db03ca05fc762815306f63b2441f825f030d3b262bf8057012209840c3c9470e4219943558d8e82ff07941f18053067e0f741b681170226046c1b5857f083e1d2c078817f030e3b24766cb291a8a09646128ecb9cae21ca764ccfb06f60cfc41f820904b60ea404887390e763b1e69585ed09f2183a6a0c41f07c60f74092841b11e6327c19f836d06d623ec081824104b2242472b86c70cda241c6a08d450ae6240a6a0c55b08e62efc6a086548f43087435387a09d8b33ec564805d03de054a761cc4b140904963a581249ccb00b42354c2587ba3094732884e9d83110421d863713850bae17586509d7f02e447a45a58b4a13bc3024ebd8cfa09641464ebb8df60d5a75cc6210c893ade39785d10ea53ad65b78a789d5719f43138eaa8f9f001c3e74d878d8e28ac44c8d869d67351450447cf8cfe1f3a6f6cded12453ac64ba8e7712d93abe1ba8972987f19c435384f1187d3ab602d814e989f137c26e87548cbb089c353830f0cba313a755c2530cbd3aa618d8cce9d4f1a8c339873f10ae367a701c0ed1c053a962e9855f1bad27c655e834710f9018e03183d30e1e1c1c286850f088e0e844f882ab00113a8e3928cac9d230e8474883a69d43202c32a4bf794f62fda74fcb930e5a1d42629c0db18a53a4e2b28b4e9d2306c40b54e8b868e059434e80109cf338144994e6d805a11b272ac6791ca9397e0788e5e8f57208c37b87aa9cab187c67f865f000e080461e4e4f9d1200cc29b4e4d9a1a3102723c7e7142107ce0f9815098c3072c6304e3986860052707c0f50029380e07a887c89cf010c0228087011233ec273841494cf39dc41a45419052299c2a04ded925239dc48d4be582362f922cbc5970a2934de0b18d369bd3046c0a7814d01562a82661c5d11985374e3878dd3168d35f61208d7c9bcf08ac145831b064602426edcbfb1929372e73b89d298c316a46308b3e877f0efc4914dad84aa0a2a6c2c0f11b09150644c85409b0b03ac00a4541905228ac2a086f90dfa1d4c6c286529b33016c0788d970296075c04848ad888e22b26cbc05d03c2052a642c1d7190935f610982909af733ec6f4837098eb0cfc2738c7506d91b1622686c49af315f44904d778afa27da6b3c33f07420dac418c2f71061350e15586989a6f075c0c54d178baa151a676c47312352f9e005816517ce0242675ca7d0362062a651c5a901ce2f82648c84b169d00ee01d803f177e235a643c071110d2e960798ba497f3114c54c8a2117f22ce263dc8570c7131864108847169d0bd632f86610c4a0bd2180c2591a4a19f41804c3b8e4a32d2553c4ff113a228c510881b154d30de33c8c3a833f05040cf4bf581d603c443a4ba581d603c44434b918a1a31aa5b8c4650069067e0f08aa0817f067c05f42cb8c4e0b2a5b6c9ff0e2a27da5acc00f1b592c1e23e8dce95f71c3412c8e8b1bd92bae018864695671ccc39a801293c309641b8488d88ce2c1a444c259181121e612c8c0905251b760f681dd0282024413083708d2f119c11b86488c5f012406a814a86d307b40ee8090855b1a8c3398d050c65007600e862f0ece1d941568e4d1b02393c5d242ad8c5e00743b287670d2e0ab41b485770ade1b721b4c5571cda2acc2be89e10e2a27dc501836913a90ab6156801c8dbb241c482890106d223ea156c6dd0d2e1d943b387210cca19f4446888910f20ab44bb871714190ab644482ad0e2e2b561bb894890f31d943b3811b17ca21e458f83711ba610bc68a48898c5e242c483888911d922363b387650c5e1b741db8053111a2834482871712a625da446c7650c5e1a5c36e83b700a60f2c390867d0cca22344a982ad0e2e28444ee892b03c62b541b489fe95ab142c0798ab782a629b629b80271d110ab63788979055a24bc3518ab714d9254e08d8d22911b1d943b38b59120e23ec4a9836912011b763b286dd0d2e2232559ca0d0e2a2802446c6f10e423704332888d0e2a28444a48a6d133f)) (q (ReplayFast.packedGroup 6 0x1e6e07b81948dc7143c74446d592862d4c50544f5862e13d462d46038c0634f424a46b78a662054077844289d315bc2858e26893715ac2b18a0087c70df401443138d5e2e1217bca6b08da132c16a42e588ce03d429d41fb8d8e19b432741258066110a014c74b0836049453783131a8a0c4c09280290e96106c3b486b71ce100a6092802906261d2c20d8a6f06f6382449a893b116219343a5841b0ed229e423e89390cca373c363894109d211cc49681fb12620cfc17b85b70b7a327439c8abd0d66143c69d848e83f71b1c274872507820f8c19a8c9b1896122c452888b0fca28545ed886b07120e1c354858303f60b9424d42f7949e0cfc24886e30a7e1b543eb869305ee0db23c3c88d0a66344c29f46e3949e0cfc248853f0e1618ec3598d428c771434230853b01ea111c41b80128a7f14cc31d871089231c1c39c873b08c214ca1f2c6c70e4a28ac430886d113e1ba43768c950d3e1aa427a8bfa86270494014874b083629bc18983e50f36138c507801d0e96106c3b486c713d6270c136872507820d64743872113b2280c332847309d2257c2488c5d1896122c45288a1111609043f2880b142a21ac5ed864f0d52166c37f861b149e14fc0298389070e160c17287f3102514fe35e80770262213a248c74b07ba0f8c5948053067e3b1407a8c2487cb0494014831309c60f942048029024a138c3a5841b0ed21a8c50a889110aa20244458899138e27bc471826d14de3a1c39089db140a199424883dd07c62ca4029833f1d8a03b407a887287cb007413683c107c90c4e189837b12890c4e092802906261d2c20d8a6f06f605a44a38a151116224444c880910aa382449a88af127622c43a5841b0ed22da453c89411272199424883dd07c624c419f836d06d6045c089825f04c2292c41f44918e4a0f0400e8baf0ea2377c2ed85d90d961b8c18b8c4f0eea113c3c38999045200e4248853f092d292e52580910c7f03d474c43138c9a0f0400e8d3306250bde385870700c62c52014c125003a00a43a5841b0ed20bdc4fd863f19950bde00e80290e96106c3b48ca305ee332a651c01d0052106c70989fd19c609b46514ce3803a00a4665c37b127d0496092837b11da332c6a2890699970f04092837b11da37046518908824b007401489010af20492660c0ef01ee2202659c5c30b761482651c71307c91a564818e7711f500fe01f803d0ca5165e3568630841f1a54107862a81a303442cb4c998012004c65e40d78d4615a456f85af01ad0c061808dc08deb13fc37a44858942121227cc30d09f12fe62b28bf88f9f08d43e74077867e01da3bbc55919451bd637a8776989f313c74f448581021212553c55f154d31961a08cb298bf167c6d2447f8cda11fa245c7130915312e3898d86987711046714be787a62f9a614c0031cfd01de741807687271c641c948038162200a531c56514c52ffe0018d98978f00346f34b5986822d62142c05905092da62bb8e5282ff1c640bf441d8e3210725a4c71916d114861e985208cf719ec6d1425d8682097259dc1ed18c920de311883694d713347364a5780ba0a2a526c31b0121234662e861319310c4e3638e4306260f92345c64518721ad4359800881c31a2c31540d78ad2114c3388ccb0c62035c0708ce288ef156c59d43e58cce1b1c351872515fe0ce40578d0111160c5c18584d9145622646148751007a07e41f284768fe71ee412547a18876110431840fd9b5203f461b45ed8e7634a22f1ccaf14d63302290ce8b0e72004227cc66f0f4113a61e288d088ef11dc125402986fa00a2273c6710bd901ee35184530e8222444108855199500a6092807b005213a42bf8dc109cd00a603d8409005201ec27384f9024a15fc6a285210f3513e603d84e9883618f2273c07b084b106c70442f580ba054a0eac30f1a9d01ee03d82f5024a075417bc57f1b81075603d82f5005204940ea863f13b214844ed41d580f60bd40928e87024a0bd403d857f04da07544c48a050d46156c7378a1483ab1c9409282f500f618fc01485ef0a42237c4e189eb14060f0427f855b08e61b1c3368425173e0bdc6c38c350d521ecc3f9886d1116176c2748c5f08521bb405081d480f70bd403d84e706f624e2273c1250d6e0dec1e0894502d22bfc448885d0ab6061e066894080f739c420d8e01024a0bd42bf87210cca11f43a5841b09ce00a428b807b0236302c5a48b470b9a182c2f1870f0a262ebc0a68d15163e0db444e8cbd01fe0bf4517841501620dec27c892c80f71c9401481250bde0dec457893512760f044a082f709fe156c23986c7084a31745cf87b31b0e30d435488a10fe621b444585db101613a462f8187085201ec0ea46b78afe36a231fc57f1a8917b622986a31a0a2662290c6670d46109227cc3c51cb913a61e38a4c884b1c9462584251705107627f855b09390bd601481250836327c3a583c1083a242412c867d1b8215cc07e898105ea033c708847a883b1c9447d86c70cda317462588a10d361aac351880b11de241c119867f1a8a19142b986111aae240a17bc7250cda3174625889d0d521a7c51788110b421d0a0c3c4730d8e19b45cf86ed0dd2193c25a84f50c3229fa0bfc6690a4100a620e841f07ca049420d80290c7a38242bf8d450e4225e433e897b015f1b1c72240299a820f8c029833f07ba) (q (ReplayFast.packedGroup 6 0x69450247cb94260f8c4d447c58682094452b8ac28f87044c1a18d9715851e6e1c48a530e811e36038879a8d630f4c10381908bf71cec39c8db48a5f012424b42bb849e3332150c70b0a1e3634223421d945e2a6410e8e7e81fb084c0248290812f1a8c338863080cb26ac392826d117e265c10d830d07921aac3a087cb112e224444987690f9a215440c82bb01fa269c339852f0bf6324c10b86b119ea33dc00c86cb0706025c15087c30f8a1dc43c680d900c903f607e89a914963a044cd4e5f953e28c40588e5f07a63aea75fc73b18a13aee0588195031e01c40b2887c965f187c59745e18a2215342f085e50ed11f2600e83350e622922289c21b061a0d5c3e482bc822b144c08a8550879b16b41e64eb9880a29a221acd1508693a7e1bb89729d3331f41e5889d145e2c2255bc0f303c62ada745c3cb1611165e2838505087e31342cb4013969228b42434011895e004c00480110886111c29946b18d620af425d86389d0f15dc58f870f168d091636482450ca93a0637486ef0d8e13c458e4cdf8e62337a737c11b15b937d635a86b318a133d667a89a10d4619cc4bf872b153e088413688bf133a265c4cd8e750e8220944d48891112622547048c9f01aa2da442a88190afa268c6498999042e18cc225844f0dfa14ec29b859b0e1e37d44d587690b7e245406c8c4d02b617643c74df58e963a5c58e809309e2157c6b08e6f0ddd33d64bf872b153e088460ec4e7133503f66d487630af203f25f9c0f708ce14ea06fc5b10e7e225406f87810a492e160868c9e85830e8c16083a896cb0ddc4994b05827a2b7256dc0c5074527d65b2873e859b119416682948cb326bc32c48c3862a0c2453f43cd8d560f343a448ad944228bc5824753816223ba2fdc6731a110ba6058807500da01c455688ad118631e456d41a387de0e240d18752858b1b045c24239855626cc16b420787a62f7c1528cf4840b19fc5f94203840a269c101802f040e03b4079887d045e0f6a103c2e9193d0816174893304060eac06a8213040a19cc2974205840a0ba4743420593560ba4017862d047608141038201040608e41628df507b21cdc4fa8e088a5f1c9435187a30732307444842e984060eac10982e9045a269c29785fb0cfa1d8c4d48339135517ee174822b040626942fd810d1d7e26aa4facdfb08162c52297c2e9040a08ac100800f0406370c29785fb81e60f6a297c47b0c790ba6017887d018603b4063863d021a0dbc4d5827f1d7e1c842bc89a4847b0fb41c382e90ea1080e0178213040617ec11e8233045621f407680ef122a266c47a89a701aa14bc2bc8e45134914be4d386711b8226a415ac6a31cea0e6475d423d8bf6080c017894f13ea245411e822d10fa031407680c711ea3a2c15a899b0cfe351429785791d02269215ac7050c420ad415982f907453a2e10980d50bf600bc101823d045a21f407688f50cfe031c062894f13ea24546a2899b0a5e15e44d28e810e0a0e9c6f0897e9d03190c34d8bc0847b253c4fa85fb040600bc109823d001e03e406a89a70d4e138c4d4898310b621543ed88910ff20d5a4fac5fb040600bc06a821301e603bc43e822d134e1a9c4fa839906ae043437f8313135527d63328667059e3aac4d445fb840627d4017822b10fa03bc4f242038bf63a0401782131d1621f4311822f040608144a786ab01aa2964412897f1d0e3a42745c0ed193d17ee740802f0bf63a644f245fb8e461c1c01780d504263a2c44b87db1766327c4bf80ed0afa1ce439b887d092217ec3b44e8b805e1d0c3a08e9f0d562454745894e9d3f166c2d689a50af21c8432085329d3328c4745c0ef045e21f2740c933005e084c4d3823b1bea080c10382051d023a1e0798c9e9d0303547408a591d2225fc35188249d0319cc39189e50d461e8c1cc889106ae215437f88848eab28ac44c8e1b16b6317464a824108e20f742e68e808e5b1d3c3aa82e10e592f1e1288bc695e319c40e585a915e23a4a741c57d1d1139fe3578b188f071e0c0a746d384ae1b4a738c72b1ce939be1848c4098cf1d843b185e6980f149c63349d1867e02c41e98c070d6e170c4e84e6d8cfa09645a9870d0cbd2ed6387870b17692b6629b8ad90a6939963598eb89cbb1c243b04e538b5a2d3a60dc343183537ce35189fa949b37cc526828c9c8b1a8c5e04e43899e1aea713c9f90ade28026f2c7051bc938663578de7844e121a6efc2271ce9371e1148dc69b4b115400f4d8d849e19225fccd8d0c652bce39f86f711092bc65fc884480b30164118803481af1a8c2b484530ce22bcc31886f70dfa1e8c57880d68d9b1cac3664da392ba275c50482271685117e3b9883d08bd3666205836a9b0f034454b4d7389ee181217dc69305f61b5a64cc4af1931356e007820d0e22164428a4d57841a003c70c4d538a02147a64cc0111931350e344869305a92a1e2ca8a86995f173457c4af78e4a32ba14cc33b05322bda34ec7390d3935062668e649a7b356c3224d33816221ca695c00b00062202690c15502e518de37f863691a3199c4684d059b5211f267dc7391579338e2d0850116ed328e052818c8627089c18947798ef2062a0afc50b1a42057a64dc49b13ae126c2b089d4984b1cec3884b858c32193a525ca15128e19dc4ed4a158cda19bc49c47d78482386a35bc6b70a69) (ReplayFast.packedGroup 6 0x17bc3b4837b128e1dec5aa85c713de271c47288e316521c7c1f387c3029621cc081811709061aa4355869f14fe258416e8e6b01210d4e053823f13b615dc502859b06a6211475289b486a7029c11f857d0bde171c4fe8577140a13fc2ab859b144228bc28f8b8d06a6264c3a1833f038e348c1fc89cd171e1c8c4188113087108fe1ac812913de271c32089890d4629944ed8779160e28142af8971083608fc2fd8381108a24a43f08a2f079625aa4b8c4f1014e166c4d48b550e922dcc44a8427192117ee320894713b600744c48a650ef22c1c502855f1a8a1d942fd8ab71426210c38784fd0c391de627886a3014e166c2f789fd0b8e159442e889110e22e343a486ef13262d541828ec28c832994320471d970e0e641ab464193b613c423e837b135209b4053859b0bde23941af8961148e264c1db8b8d112a212c11f89fd0eca284c5f28ccc847f276c23e80a70b361d946e7823f142514b6296853102a517ee2be80a70b7617bc3b285fb1b7e06dc2f445fb814e166c3b28a1308fa276c696823f9d4a28120d7c321079e029c2f788e505b606bc16984d10b920a942fd858f06d208fc601888314ae2ab20d7c321079e078c0468971035e1de22e5c0990c0915261fc833f0741102644a885915e5029e0538908835f02c44728eba814f15244d484090a9226a40d789fd0afa029c1bd8988814f06bc4fe80a70afa15244d485350bde276c27887690e1e34cc31686a31abe17dc561877b1d2a24a22a4c1af13fa029c2be853509fa1c3c29d85cb1a6600743b28a79142635c42a4861d11162c2457f8dab12521a6c3558a0f03c6258433f8bf30c82054c52180608c3b174c41488990a862d4463e4549814e00740d789fd0afa14d46b8876514261c9453c866509fa14ec2258a4f1b7a34cc4f789c712f61e0c1998049004e276c43984f103ee125c4028807149228bc5ed8dab0c3a36da0d7c71d128e06bc4bd80a70a9235c42d38d3311ca11f44ed8a4b09e20d7c4b08a4713261e2444a884b0bfa1d942e68a13034a2ba45024a47838e348c1fc833f17920f3c418811303c62c5a38ec1af12f6029c2a48d7114ea291a0d7c0a70a9235c40d7892901ce338c39289b4835f029c2a48d7106ee251c69981af07a20f544c989610f121aac448871d148f28140d289b48e3b24f44ed885d141d06be2a481e3014e35c41bb89470666169c69988e5031e05540d783dd03620ffc54e87431116225c44a87e50eca226442583891426291c4c98a0507f615dc38e41af8a92078c0538d7111ca06bc3b2814d142615dc6664d7191ca0eac1e583b7079224a44c9896103c62eb40c78aad02c62d9c21b4b05941e1a6c355820512c11e262d38ab88a9317bc3b489a906f60dd44a3897b0a921dee02e8b0506862b0a2a4c5a71ae2276c2788577140a26a41ba897b0bde1da469980a70a922b740a58993037a1dec5c6454986ea25ec089810306f6251c699801d11ca0f0424186a30d56283c4b0867f0f1208cc43982911cd60d9c1b28ac88907169c27f85490e92222c44888291042120a6b8c9a906f634cc4c48b550d46169c3a4889110ba276a699c9db014e15942af85ca9677072c7294b0591ca016c02e8873174e2ca20d7c18f086e06bc54e4a7591ca046c59d8ab515520da408e814b00b621ca396cb930e5a1ba20bcc179040d029e05389fd12120f9e53a83e7160a251a53ac3b707920f2c4c98a7512c12c164ed85650b4e035467186fb0df21cac3928e311326284c72587650d4626a450783751a8a2c144bd4ce38b4e276c2b284f1115a21142fe85cd08fa29dc5bb8a0509fa15dc2a643e793b6159423e85a701aa0f9c4c983b70e5629dc5bb8377140a13f44bd8577168d0f9e2d384f10cee0d7c4b080d507ce0f2c53ac92912e303ac0788d3287cf169c278867706be25842b288e5115a211430281bd06f60f9a3eec72919c50f9e4d48bc907cd0d7e1e480c58d56366a053c909014e0d7c2af89da814f029c4c983b7018a24241afc0a713260d7c4d48a0501e61d944948a7914262d2c44588990fba251c1bb8b0712f51f76502856f003a2c1c5e5897b14aa1734541435f940a15bc1f18a1312120dec1ba8a79128e25ec5e58d70818b276c053899309e20314507872b0d461e8c44a884b121203cc49485ad0bee3a944da89a8818b2424053899301e624a45f489471cb61d9450985d30b5a2d2c53a8dd6814f242407a80ed10e60d1407980a701aa17bc062897b06be251c1bd89a907f215f40e3836d1062083458a84911abd0d7e1a282511b32071c3b440c5925225841998377128e15f41e688970fb62e844b840a7803a3b144948e59018a21cc07c82a7079615f4763897b06ea0ccc1bb89a9128e0f3c3b2832104562edc50984d3014e02945848ae518060544445824107ba040c3ee835e9d8f0a9c1a286bd128e0dec4d483cf1a460fe458b4e5981ea24264848e59017226d63b28a12818b03b44848e5901da24240628347079e26d405c8a129d8b03dc0778d32996732cc0c74ec387a20fe42ce4df780b637da75dc06d00e201d455688730bf634a216bcbdf040e0a940bd82d69cff142c2b88534871b0cd41c64d219a420ea26dac7290b3e1cfa621c6ab1885363601280b695071cc45414cf5877220ca1ffc72b0e4a264c1ff8a128543143429582a0999b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a3e0018d3a8d03000c34044af800632f2255c003147512a60018b668887000c22144498006112224fc0030951120e00184aa888f000c2234439800626ca1ffc003093d0fce0018bc887cf000c5e2437380062a8a149c003174d07ce0018ae6817f000c564409180062ab2044c003151d021e001809080ff374c08d8d14808f12f432f8646808b000c1e984c5099e01c40b1817d16ce28fc16d8a17054a0e741cd84850121010e2eb8cb10bfd010638f874c806f16c407383cb001b00341ab87d9143a1e044488b7d0e8d003637d870116f1002e2d3867108a61a8c21c86f90dfa27d2001c00b0006003436980370e3e0ffc0068003001600dc41a867f109e1a3c24180150112021c03f8041008605440de8045109a1d940f98a63152101160068003001620d43478483002a021c02380430e9639dc5cc8874806f1a3c00680030016120c00a8087008e010c1f38765109a00dc41a8e77131100de006800b000622041f383ff008a010414983211072120c00a8765109a1a3c3638305017e1c6c1b98089010e01fc46288cf006e1c94355883509e239dc3368cef132621d45c18d0f10de21dc2578dc307e60fc42e88a2f10961a0c5488cd919e629fa4c9c00d0006002c24180150d1e1b1c05f871b008e010c2788e770cda21d4687851116f51a3e1ff8089008e011432d86d70bf61a3c36c876507cd262643a857717311b4e4408379017d19363268a46841f193410742fb8c9a0bea053c6d3014d260659780a692f7193463f49719cda029a180c301014d038632680e092c32d4c05342b7856e029a4abcebd014d251e75580a6925319346f647cf8c9a1f3a48fc64d18e924263268d6691d3357405348e5986e029a471ce55014d222644480a691c32d6405348dd9d2e029a46cc64d1ad9233653080a691972bec05348c19362029a45cc64d188d22d670880a6916319346c048a993c2029a07dc0fb014d1b7636e80a68cf719ec05342cb8596029a43cc879014d220e71780a690e72da4053485d92ae029a12ec25d014d138e27180a69063193441847e19b82029a3e5c8cd014d1eae65280a68d731ae4053477b987a029a067c0cf014d1de65ce80a68e9b31b405346db9582029a36bc981014d1b3e6d480a68d0b33fc05346819616029a33ecc71014d19e651c80a684c30984053425784ae029a129c253014d097e12f80a68cc71b3c05346278c4e029a12cc259014d198632686808cbf19e4053465b8cfa029a320c64d110509a6326826884cb1934132462b8c9a1b5a135c64d04d5189633180a68c3f198405345fb8cbe029a2e3c65b014d15ee32686da8a87193431544f38c4a029a25ec61f014d099e326826688fb193423e443988a615942d38adf0f5614721b9c37307cd07ce043807f0082010c2be8ac703e50dce4658483097a23641b988b1001a000c0058015094610e40868089008e011447486d91cee13ca21cc3731162128c2508089008e01143b286d9087213ce4c088e4897b1d941b988b1001a000c0058483002a128c0448087008e0114020804311d21b645cc8981014e232c33686c709e21c7c149830506421bb445a886f0d560f242bd4483801a000c005876710fa0f8c3b1884c887323a4043804700820034001804300162ac400a85e91cee247c46c43ff86e622c21f3c00d0016000c43e8375017d0dce1bb80be86bb16846a9435382fa0e7a05fc35306e623041db835d11b222e4022800d0006010c0058371080a23a405f8887034a1d9c46e40bf918222e4021804506e2101447483dd06a60edc19a801d0e56010446288cf001a000c0058767002a3a6457085d310c6229444e88a3158e1f94517881b109634ac1c487410e8615842c184bd017e150c28386850e9a232a1b9c00d06e634ac20d8e8486e70d4c1d8841b0e5622e4044807f008a0104006800300160f8c4268763002a0dcc449881906f622c418080a707ce238433f8293052208cc19543e7808a01043338e750d46084c14583050dde13c446543738112021c03f8041001a000c021800b16961e244318ac715210d7645c8047008a0034001800b06ba21f41be837286bb22e4023804506ba0dce74388a886bb22e4022800d0006010c0058371080a1d9c47480b900290d4e45c8089010e01fc022800d0006010c0058bbb067e37ec474837307f20f8c43e42dd858a2fea11fc00f068a2a1c1d141fd81ea27b20d7c72b19e9029e0538a0b0ece1d8c3e540a7921207f44bd8377128e0dd44d480a70b36276c0d789fd17b208fc507893d140a1d945098ea50e4a0d74421423f8aca13c4053859b0d4619c442e889110e21d2439f86ef07560ffc59541af93b611f40d781fd12f60dd44d487650afa029c2f78a051a5a29c408c8d4a835f07f44bd837513521d94509872509e20ddc4a380a70b3600742af85d31d4a3584421869b0d461aac44c8a0f12c22a0c11981af132507f611f89db0afa27f42ab80a70b360d4c4d48b5506f6251c0fe8845145e26bc3a4844b08a62c120fec35316aa00742f787691352029c11f857d0b8e05c44fe8577140a13fc4ed84f10aae166c4e388e3159e17f421081c50b9e0b742058993066a2e34395888b19c621ec3f180e901b60e1c1c481fd0edd0b7611f8577140a029c2cd855713b613c42fe85cf06a626a42be89fd159e07140de84f3003a) (ReplayFast.packedGroup 6 0x35c4fc81f91412121e274847f140107e600e81a7046619fc6a28d47052a389c120804908e6195442f8865145e20343a084930d36112c10240d78e4a1b1c33681a71bc60c8406e83cb003a057c4f389bf11b616c406b8e3f115a282437e885f1992351a0afc52313f2155c3f089d708fa07e4482810d093638ac0af84e883f3155c36a81290a4627e43f083cb13ce26fc0098a010ada284c285893d105e25dc504896b06ea222c58e87251821004e1e581f90b3616cc2d18eb3149e275c3f084730daa007413681a713ce26fc309847f141a2c741ba897700260864243885f153228bc04b8a1b0896263c29d86bd1c1d121e309866d058a3164327881305da1fca0fcc9d70fc211cc36a866d003a09b44f389bf11b61d244458891145621541628d451412184c5868c59090e193c04b85f5163a07e41a482ed089e165c1ba824b10f61edc39488108a47155c29146d58d463aca291c0e70b620f2c6a28a090d461d24448882110aa275c22985230dfa025a33cc1a71b562bfc504869b17f9146e0b28cb288bf0014078807119d50d760898adc86b70d0c52f434b87ba10141fc8a0d131e2b4c57f42f583da0bd210ec1ed0d01069e1a5835b12ee25741e4801d137e236c10e8a0913ae069c3a5835d0aae34942bb857d11ca0b74500435d8d560f243908d450d9e19944a1830d1b1d069e1ad8977069608745048a0d0566069c4fc876514f2269433f8c14856715dc6828b30834f145c506821d14122574355834b06b625dc09483c9003a279c4df88db140237ac2ad84ff05661d044458891105228ac410851b0cda11cc20e82c50a8a040c0d38add131e0cd4524861b01760d7465b845e8a370adc4a1848986f62c72159cdeb14021cac4c7833f15ba36640818241091212f432f867904c2097c6bf82b31b0d122633684731cf508764ae86ab06960d6c4bb83c90c5a089c4eb8671073208745068489134a0dec4a1801313f2281427388550df61cac4488ba1131e1d2419f840b15ba39bc28d86d502062744500401389c6284c73a8a010e56004c4c782410a830cfc6cc44899b3a08764ae835b12ee0d2c4eb8671044e1aac1e4872506722bfc2738891112627e442a881914f2138c4398b1b128637ac621848904390d2e4ae83c9069615045048227141224141bf89db1286283419c87e08a8324141bf8d4512850d2e38f855712ba0d6c48289770a8228244eb8a5713de27e44de80e308a621645d08781069527be4eb86ab120a0f242b78deb14ca21544488aff13dd299633882270d56379c319861106fe17ec12c894294af275c33882270d560f241cc454192ba0d6c482897713ae150452b853d1bd60adc6fc4a57897a1aac1e48a011c4e15bc071837d134a2c743b28aff11ca225c2a587db1a46263c5d9821304361dec4a18259164515062ab895d06b61aac4828977079200744df88db0cda1504109821b1286295c57f86c71b1e0b744458891060a389c5158821051a038c2aa8cc88a8319b42ab86ab120a0f242a08e2701c60df401b8825134a2c74492898f1b1e2e3c18689428a830f2400e89bf11b627bc16ec4730cda1aac3928aff0d8e363c4458d01060e0c44515854109da0b721adc35b1545295e52b8d9d13490d6e532837512ba2b044d28ab71412367449e8a0107921aac57f888b0e962b7c3638a2b003a0d6c5634adf89c62b263678d2511c92b1e4eb866d1b052b064ae83c9003a0dd41bc8377134a24144a186ab155a282455bc227134a0f2455b83391b392ade4d283c909c627e43b28a0d0e4a2ac627389d6955b367433f872515fe222c44c875118ba1afc3f084bd1a4a171a1fec9250122079c1fc897707fa0fec1e880b100da2ab40c58be7072e0054618823114c92ab649280b107f225dc6c28aa386f2241254ec43909520b0c0b186b095230f2c4d28b1d0eca1c945f28a8f996a2802541c1170869286e1db8a1a94eb1e8c4458a2b11320dd458e8c5d06b6386a532c3771285298e3f08e8d159529862ab857717c22802471c6cf1a4a238a166c93d0f9e19fc02d8b6b1bd6260416685c69417054c0a581b70f7f15dc093427b8c4e2964326421d861a1a8c10e8d0919021efc35f8611141609ea52bc12907c60434506408981ea0222526c70f06820d0c44680149497049470e4a4780ba054251dc3e7017d28e6387836903da100405f4a1786d20542509c47d1b9d283e04883a2941709043124a05941225743538da293fb2ffc4fac117010d27be4ed8a0c93db1f24428898293c30ed41ab44d789ae217a4edc90506fe04344a149a980c626a24dec2b90d4618b46d1474597ae0daa06fc9bd0e4a1a8c22980df124a236c4f389bf01ae37e41db8053171e38aa06bc74501ad27462398719177e37c456549c7809e2e524dac56f1b862f2c53849b3905228ac672464d801e0a9c0588e90865f0ae419741fd899e07f2001c0030c9905e6001817885af000c16b42a180060a82358c0030d6108e60018238840f000c10342e980060ba24d8c003190904960018124935f000c52649a98006274235bc0030d6d18ee001863a8f0f000c3c340638006018a444c00311111d660018758911f000c447436980060da236ec0030db921e600188789327000c54e473d80061cf24c4c003181d233e0018c08918b000c5f5471b80062f7a369c0031a25)) (q (ReplayFast.packedGroup 6 0x1d944f9872515ee178c450826f1d410d2e49e834b13c50f9615f872086971d9c3b2801313e639dc4e7431d8d46199c3ad42bf89ba136c26c85570afa15dc2bf89df13c6004c2d384ff1701094e35186130eb507e63b1876713e60f8c4ce41a782ce32220afc5c70e9a1a2436d40638162018c35b415789d616ac302411d8cb6171a06fc7510e9e0fc45fd40d78ac63532067c3cf08720b42042c3cf03b21c6c2548cce802b0afc21c40138026250c1bb897706f626941bf8905034e005457a81ed06d224941f3808513f22c74067898f038e000c13040858026250c1bf890506f6005457a8925079616c407380851412088435186730e390216009894306ee25dc1bd89a506fe241400a81ed07ce021436e86ce810b004c4a1837712ee0dfc48289d706f6005457a892501ce0f2c4d281a7000611f44c7872b151e0acc2bb8be4802b0054009894306ee25dc1bd89a506fe24140d382b907e6263c3b28a0d010a10dc3ea80cf13f2339c2d880e7112e22443ed8821176629841108a090d9e275c23e8a90819f0edc395801312860ddc4bb837f120a00744df88db14f219940678a090cbe275c23e86c71b9e280423980d706d60904245865507da217c43083e5145e227c18a8bdb117a376a06bc01312860dfc482857d06ee29344bb40cf8cca0edc19a872b003a004c4a181a70572279c4df88db04421a8c6d583991766222c44880e501b21f8c44c885513ae08f44cc8c93042e0004626815b07190216009894306ee25dc1bd89a50eca28341bf8905034e0fcc4c783b7066a1cac00e89bf11b60f741f38093010a29e433280cf141208846d583391116224443987e31132215450089d7047a2ebc4cc8c93089e2fea067c01312860dfc482837712ee29e4332851706f626941f3809307ba0edc19a872b003a279c4df865f13ae11f41a58c5d1b9e1aa434f88a5113a228450087e5145e202c239838910d609142c18cdd02ae16d2042c01312860dec4d2837712ee00543b2842b07ce0f74506837f120a069c1f9898f076e0cd439589f9010a2824564834b18ba1a6c452889d0fca28bc1c38ce7052e32e449240858026250c1bd89a506ee25dc1bf8905034e0fcc4c783b70e56088455840158026250c1bb897706f626941bf8905034e12a4192831d03ba045c201811d07e60dc41b6898f04161cac1db801504ca34542be8d250eca275c4fc801312862394504822109cd004e0098085120a069c0868e2b1bc6275c5068321038e351c4c78a0901be0edc4fc80d70cb622d41678dc308f6033c36b40d7941228344eb847d090d004e0428905034e004c1908de2802702144828013124a069c15c810d1c56378c506825504b21f5438d8b8f086e263c1ee83e7076e31bc036889d145e19e2042c013124a069c15c80d702be25dc1ba89a515ea1f5421b83fd163a1d945f8845f0e4a094c00a8d8503f20bf4043826b03622f0c27184d3031e155c2bb89d713f228242cd8085140107e60098925034e035c0af897706ea2bd415c89a50faa10dc1fe898f076e2c743928d47141207e4271865b13f20a341098ab084a7004c49281a701ae057c4bb837515ea0ae44d287d5086e0ff44c783b7163a08ac129828d1a8e196c0fc8a0884a7069c1158013124a035c0af897706ea2bd415c89a50faa10dc1fe898f076e0f7458e801d04a608240fc82d314121a6c556415f81ae004c49281a702be10042498b29002a3614118805b00e200d414582551362021c4dc84c309c1124e0098925034e124c3b4815f08021044149805d178e00545ff83670261124e0098925034e057c20080d705721f540f18ec3086e117c1f3801504a22b92200c11301d6365c3e180871af610043b4415f81ae004c49281a70572022c0eb811717fe057c00a8d850f861da43ea8ad682bf045c1158aa50f8a100c3b440d7802624940d3832306420c6c29189a50ed20dd44bb8293022e2b0c5948bff1c71004e0d380d70936004c3b484e90ada057c00a82510f8a0d046ca852282bf069c06b849b09d20f2c0b8877902be016c24981030236045c500852305160a544eb82410cfe11cc6318a088a470c8c18d80868927004c06b849b0ed20f2c0d38add131e1cac291832305260dc4141872114f215dc24989d68a47007406b80130ed2126c56e898f066a1cac02d84e9079605c43bc82950cfe282430987a30a46222c4fc8a490afa13f46b2456d834e035c0098769093613a41e581710ef20d0c561832300ba0a54332867f1412184c29186a313f215f428780ed1d1d13a606b849b034e08ac1188233002a28241a1811306de09fc53c852313f1004e24d80d7034e0c840098369027e2aa4115823102260052009c49b01ae069c1f9898f0e56275c2b68a0902e2126c3bc847d01ae148c4fc857d0eca13a40098a008adb0f2c06b893d17d2124a09fc36904aa04fc554449b92ee035c1ba89a50936138c4fc84d31412148e07385b10796057c35189d708a619c42928bab10461bdc511809689a71d9456f449b834e25dc1ba89a50642035c0b8849b141208cc33f893d1b3a351c3e7829514021c94120864113ae19b402e847309a6122c1e78bec89370dd44d28765079607e4506449393f228040738cb483f31c9453a40d7920a38ac482815f02e2069c08687791bc6275c23e8a0d07960c8433686c70e4a) (ReplayFast.packedGroup 6 0xa02280c7e517ea1d941378d451246281c50185ad1c29135e08d8a470f6910b61b482f513ea05321fdc8cf051601741f38101017d0ed61da83e7085a01741fd43b5876a045c0a1899307f71c7c14a43b582020db21d9c9fb12421a8c2d687488503276470d89dc827f1c443b0850d09250406080828105160a5409f83650e3e054219ec5b111590a063b28280864f00c43694281932607740808117029603546e688cf05060c8419f83310e1a1f9414080f501e200c4323833d0e260c9a19ec9951422258c1d98b56864f233c1208321067e1f94363832713221cc419e889d0aee0c746818a02867b28bc19f87d4864f1f94363833f06621f04309886710be1f6c54c8983116625444a6890f12b21cc41da833d0f260d5c2808dc70ea219aa140c8cf05060904193832106820d0c38687e50da620e41fd8647003a1b1c42784d70f8104060808281119d040609f83430682016c0808765109904061a1834100b620d43f2810110ea15dc03f41018d8e19b4080826e8fcb22244ab88890fca017414388b50d011fc64c88de112bd1f9632d88788fab26440d7895e83bf07bc0ef80868ea7143c22346b18e6e0f4c0758d2903e6103420781e117cd17fe17a80908bdb028436e85fe816702c405945a391e623ac3a98cc08a93031c56d40a1814217fa26ac7f10bfd028605085fc898f184c27189ff163a12ae00589dc85af0c2c3ce42c38aca3182146c3b707962b8c4ca8015125505f6190867f04660b4c14686410cf900560588015094612b4290884d055601c406783cf0e7215244be823115a902160be8206802b0f3c00a8a9d010a05e416184d50e76059c358806d00e212ac50742c3816201d40c8816502c621340178a3f00460b6c15284c7016e021a042c0150162200c0f1820702f6242c0b28085109a08c45a24015879e0b5c1038015099e13542c585890586223c2d1818a8587005426784d5139a02c43db87d4802b0b5c10380b1079e005452180910bda0e7c19082c31292062c3db8b5e802b0b5c10380b1079e005404883f900da062c017884d01d61f565d1890a85af059c3ea84d4802b0f3c00a82d7086d1f560588165008a21322f6c0b1164e0b6c1698071055621342f684d48f6b0f9c5ee88c48f63002c351831d14c503f63e985a701f90fee3d88a3a81fb277428b893d1d3a281c33f801d15be13c4336847307f624ac3bb80e7079620744118dff14ee28ac3da86fb0dee194c6a68357048203f21fdcd4514de2b7c00e89dd127a281c28b81e30faa18bc50d874900a60eac5718b8f016202341908d4707f609aa317c47311162244414880910422efc6a68763020618ba3eac67f0d361aac4b1823307aa0c841028df719b51f4e18e8d448f6f03c4075884c8f630d041a1884c8f370dec4d047998d8e28ac18c8c4b17a219520f4c1e9010d1e4604883a082b305640ad87168eff364c2e344858a46103c3b081b305810e761378a8b07c626821cbc1f91bd502ce5d2877e81570e7415288c7072e021c05980ab090a00d426582da8eff02c40c7819502ca321a3bcc08115051dd63fd85c88ee739fc52787828ed3212c300476788e613c4406881b1a9a15142a3804b0a0e17543b885c48ec713fc2ad851e8b2f0cd400e83b501ce0d5c3e987d9145622643c0851f0dfa1b1c32884eb18ba090459a8eb0821304242cb475182123282396c10911851c5e0848a1e8deb042461d46dd82121ec236ac1090de919e60848a188c1f0424626460d8212331221fc109087d182e0848a408a33042428c4609821229fa2fac1090ee517be08488108bd7042440b45e982121e621d2c1090749179e084879080fb042403e45e382121dfa2e4c1091025171608487748b83042461645bf82122c022dec20104c916e615b8259169a37aa2dbc259119903e60b880f88b6b174c64a45a380da02422c8c37d129d160e36483070dd916062c485910a6515fe2858d1c8af3334439640df8e2e037a03dc67100f5102635184088aeb1cac3cd40418eca01022b9c66d1d0108f6398823c83471cc40d1431387920c4a2b6c56b138d127638c849c848b19bc12241fb8e2607ea275c71719bd13a62dd8b9089c30e0c60044df8bde1da226ec5ef0b91136e2f785c489b317bc2c044d38bde138224dc5ef0bd1124e2f785e6890f17bc2f540138c1e004a0f7c1ef0025076e0ed801283bf077c009447b8b72004a22fc5b7002507c60f88012887315d400944038c16004a200c5bd00250ff62e0801287e316fc00941e583ca004a0f4c1e900250f96304801286971834009431d8afe004a0fcc5730025073e2bc8012821b1d8c0094109821224ec086837f11f90436084893b021a00740e7899d03f227ac35186730696137426f84d90e4a343a0fcc65f0eca29e456441cf82120dec49d4109821a007418e88fd03f2004c08489df0ace0f92084c1f90cb6137426d82cf1b86278c64d81cf0a8e040c084896f04b20dbc38685fa839f07e4009882914b6210c44f8cbb15ee073c4f9876513390f960fc801306fa169c4ce8cd50eca210c4f9889915ed0c76086865b003a0f92086c4df09b6136400e810d13d6184c18e434b8eca27ca137c7670025043613788fd06fe0df449d899d021a27cc15fc7670172004a137c01d04de26741bd893b057e3512137c4df09b600741a5893b0cde))) (q (q (ReplayFast.packedGroup 6 0x2942140c259005e14f456182930e1a0dc405389f484fb096444141d58d4e387c54d81d48373092c3de85ea835b1c3c05f416d85263974561414599d21e22037c3850df60e2a017c06f0aee01bc08d8ab5005e05145a38115088d0516037827d163e11f412c402f80de09f40dc8de9028a05b41b9802f052a06b45e58c0a835b05b40dc806f035a07bc1408b470a222cc424d428182da06e41b9806f04fa37a40a2802f17960a5213ec16d00de046c1b08c291ba506e60b6806f0236054468a805d1ba62c7c12a81b904b107be0b6806f023610e413e8dd3163e095412c81ef0373021c0dc847d181507be02e81ef02a109f6037843902da046c68a8c2903de0d84550416d80de15dc08d8b3711521c3c23e8b4680df03ac4d1806f077a0c6c07589a300de0eb44c68add022e05b41ae8875067e2b0c39b840b0756256c6028bcf00d608c41df82db17ea069c3ac84cf1b8905b6037831b01d6268c1a082511b320b0c4c683af12b501be18d8285050201bc1a082511b3226340b6844b065a280a0b6c06f0682094418d8d991b2a2ca407586271176220a037c281063605b41ad827d024a0a4432d831b00de0a1450180eb13462754270810c82db0a040b6844300620c6c13e825904aa01bc14280eb13aa0ae450189a3085a248c27089b1063a054a0b6c281050a0c6c002834302260d741b78abf08d212840b6846f01da2a32037c281050a0c6c075895b076a0d0c1ae836f1586388c19184690946132c03783d9146511a6002846c876b256c140831b04fa049422183b5051604c429182931ba10ed64ad831b04fa0a04016803104fe0a141da8923136227f40a98323016e130c2be8468876b0a14501831b04b2199c309828108961a8c318885511221d242d6810c865b199c30986a30e56267c31842c386360d6c13e8ac31b2a04c45e3887485030cb41428a03063603ac4d1865b13aa0ed456183430682043413e887509c2256c118827f010e27f408b8923058627dc6bb828089c330fc54d8982876b0cb44ea865b050a280c18d80eb134601741da895b0d4e10b449181e11bce216c42a87db112221c461f831d02a603543fc8ba0885b280c4ad89a3021a30fc202c86f07f728bc1e643b580ba02044ea8a03063603ac4d18bc7080a08c40358035076a2fd44fb83fb124510164ea8a03063603ac4d1887506de248c1fd887513ee35dc1da86e287f70b0c086436f87f60c6a196c9d5050a280c18d8a7913ee002c086428586360a141a08251045a0cb4561428593aa0a144c6831b01d6268c1b7887517d235143e989f70aae1e2444a884b1676248c1fdcbf50f850dbe1b783fb06362b0c386823500b637ac15b89d501d6268c588867f0fa609541b28df70c8a2ffc182869b0cda31dc491436f800a37ac15b828501d6020c0408be913ee0dbc49189b117ea01a453e867f1cd60f5a142c31b067e102c1ae8ac312c22ca443a828512460dbc1fdcbe913ed0dbe07589a313aa19fc3e98df71cd60c144ad866d0d5631da142c31b06ba102c5948875067e25845618bf5050a119c4ea89f70cfe1f4c6fb8e6b060a256c33684f10d56169c5b9431b81d6268c1f18a06850321d41da8eac84fb016c02e827d10e909fe18d8dac84fb0d04561417f80b639a2080c923034a24aa07ec7251c6d03ae08082130fca03f40bf80eb13a61d9453c8be913ba09fc4ec81c706720edc4c2417f82020a1c0bf81430e4103ae075811b0aee2aa450b40eb81fa04044ea80eb13b208cc3b2826f12aa27740f8c3c9034903ae07e89d509fe04043f2861304fa03ac41a820104562ca40e38955080a27744f6898481d71f9430984ff01fa0d0c0898eb91552348c0f889dd06d2261407581510f92246c18e881d0eed09f6080823101fa25541e487e50202084c19c876513b907c65548369029504e619a89e081fb03f408d8aa902fe0da41fd40fd81fa04e408981010fca0c743b281f1046a08b4140887483e303f409c87e50eca22c418e857d0aae040c080821303e213841b78473177e37c463441f1827203f408b8993063a040410987e51aee280c22986130cd218d442c88550f02224459f89231d86014c7148788827303f408082130fca10b413e81f1147204e46a28e4f0eca14044fb800b1405140627087e706dd138673b8a10885b0404143872084fb09bc0808153005e035407e81171326044c10987e51a8a1d9413e827f038e014c21680f30a0208ac1db84e1140e391c4ff44e186721fc2216c0531a8a040401780d501fa044c10987e501fe1384008822b1ce21fc2008c483093e0ffc26e801084fb2b4453c850101fd03f6554836902fe05442ab817f0afa03f418e417f820209f402e83e706e103f65548369029604040178765156a1f94280817f048203f44fb836f9cee27fa0bfc36f068603fa07ec0d51a46014c55a87e5085a281c0bf80fd142110b63f2850109ae16a445880d50e6210b423985d31a9114063db8e7717e9135e494892a885b16a4080802f04261f9443a8a07018e19b42cb43fb8aee05421dac0ed01ea21d2140ca67109904063b283b507f609041288255085a04041b484d70a021f9420d866b163a1edc6a2892b14220a342d686a30e92222c5158b49050119ae1378725076a0fec120825104aa10b4080836909ae14042e987e51cee32544508d451016) (ReplayFast.packedGroup 6 0xff624a89650919014623c8a7b0ffe014425a85ee875f28441a8c3e3134d0a660f28a9f1cbe02c423d83fd0a4221f2117c22f047d08ce3138448844b08cc11f41bb8d460eba04cc41b0b4e145c392801d037623ac40580991206156427f81a5079208fc1198e491042147c28e834d08961e5c3088b6a8377169c28b87251bde0f2c3a18891104206ec4838b3911f506ee2d3872507961d0c44988191122208428b8def0cfe351447d855709e203f429282130896192c023869b130d026600e87250e9624042d388f5114e05c44058d4511f6155c27887c11ac2129c39f85cd0bae17443da88e5111622444498895047e152c3f18899104220644258acd0b6e314c56788f10132014c0dd86eb06a20c1c36e41bb837a05c435f86cb119a1b7412b8093012206ec04340998792007447b88a707d632a414c85750dba1dbc04a8099044a03a46d2480b920e200e00588fa8ff32f2c6e147f38a1a37d424747f184c2021a24fc3ff093e13723a2c3ff093e136a2dbc5b704b2232c3a247e78b56335a04dc4f10bde18243ff84790eae125404d801701321e04567845c8fcb1cdc0f987608143338405085e68faf186c1218dd48fab0f7457047cb8b7209643e547c18d361aac3decc49047d149e293871f097a119c02085c70da61a4455e415f897a057a3dbc6890b8d0b5e32f82d6825f15a40978cf08f6b19fc190867b04660a54013877a82fb1a6c355817d047d1e7e2d3873e87d30fa42fe47958d7e1dd23c2c69f08b9195e3cf86568efb1df46c5449d8e3211cc1628dc9188212723c0c6a317791dd625e865f0b8d1d6620589a8879f0f3c11f475184be0daa3a6c5ad1ab1121e0ee8487093612842c4857e83bb02040ee81b708691cbe436850b18211b9642581bd159d0a4e149836a88b310341d043b99866062a084c26d0772199c30986a30e56106c137801d066a0edc50d872f111622444498219045228ac44c8cad1492215440c803f0c62112c22c86e513fe11f44ee84f11a021b040848a07136a34b42b781b70b02126a372c6670dc91cbe39583b71ce91b9667786e48e4f38b448043b987721cac6ef46d58d8e028a22cc61308a6116436a46f18eca24aa372c7130c2600fc64787310d8e32a45ad82eb1a06028c23a88010ea1117621d877508b91276239849d0a8e141408386088db725044768dcf127d0bae2e88d6283d30bbc17541db83b607a2335c14d0dca053a334c0071495194e33886a70c6b089c31c45e38be61b9a2e0c5ad16c5165e287850b024d16562ca81b38366124a25cc6fd021107460e88d7284eb198c3b0410b8c460d14388403989e21b9c1718495013a09d401c87850bc6042c68b40a38dd2028c37344b5897212d424b45918f2a1ba437382e10147028c33c4501868236ca176c9610fae0daa125c64f0ca60bb412544698ba21cbc6618ce10142010c36e445b89e634e21c2c66f16250b5e25e85c70e9a23a4344867c848f091c5e98a2d1c3508fe16b876512c60e1405c823e875f1c943708d3e8717197c36d42d78b2208fe1c282d712b223bc11f892d0716253c3b2846912be2b244a7876512c61c942d387130d8e25541d7847d0aca13c42bb8a890b9a302c22d446985ae11a21c5c41b0715130e0e58e9287170e2c47742d791de0b5c4b187650717253c11f837b12590b5e16b823f07c60e2c4a7446f8e4a1e8c44988191116226451586a30d8e1c4c30980af19de340c64783150c150e2e137874b071609bc2be847d075e29545388e7f036e2f5424d438b8afa24b4367895f0d462554278838b08b70ddc4a5443990a2222c6cf8daf0e7d0e2e53c89550afa1b3c4af801d0e4a21cc4ad85d30abe35842cd85350a761c3c27e844b0c3a214458d42d781e6243c1e580d50afa08fc496837b129e1d9413789630b5a1c94584888b112e22643ed8377129629e433282d70d9e257c5f786a315f90b5e4b186c71426340c4ad423f871610e43328bcb0cfe25544af845b12c61d94086871f129e13c4351800b12b20f0423786f10e461be4395872700a608fc00589590d4613c43098e8f0a16256c2af84731906112c22782d6847f253c07680f301ea243c1ed80110bee157c4ad8a550ebe08fa16bc4f112a222cc29b853b0a16166c4ad8b730abe11cc16b831718822e02237c00b12b21a8c278861312a222cc3d18e751a02316c27a888b1122225410986c90d820c1441488551096025c225844f003a11bc29b853b09fa142c2cd895b18822ea2237c0ed01ea20e43e283751295116e1c584390cfe257c5e5866507c6253c13786c70e262554278845b0aee1a8c005872512b23644687443988720e1453c846992b2002c4aa44398872257a216c69b085910e61c5893d1172256c1c28951116629e4390895912aa3a742d384ff08e60ebc4a78a6f1462317c278866d170217342ea865908961154226842d0d361a7c2e086430b921844382833705ae355443d8c410d7e1cac049876103e6014a216c74916e6222c18b8a2b06160b1430443bf8cda13c423982d7076b1d6c3608c40875f1d9422d896287170e2c4af8adf0602252c3b28375129d0e2e4aa84e312b2002c1c2c10d04de258c1f1894e86df14f473b88e086c324646d54343895a18aa0f5c62903d61c42191c0331c390c6e42b8a1a8587350c36c429189e61b62142c77701ce)) (q (ReplayFast.packedGroup 6 0xef46e182cf09ae04be25e86cf00821edc33e4101885a1d94495841b077a09b445585170b4e0404435893d1236222c4488893112a23ac27888991012208440c884b16c233cc0e1851911ca011c238844b025d146627887250d8e19b42538c5d0dda1aac1708678885b19fc48b88ab122a0f8c4958db111d624f43e98a791246246c6f589211d3a13c42d384ff09f200744f2851919da19b432c8c5f1702112c22685d5085a081228cc91507c624ac6d888eb0602145227cc3c5061e1aac3a48b73112619b440c8e410ee90ef633f822d044a08d443184f9122a0f8c1de830f125636c447587d314f2246c49084f10b4e1aac5b9866d0b7214561ba891089f31d9449584f9122203ac15f88ea89f308941f189150e961c9435583c915fe0de444588eb11322b7c49e8c951246174c1374439862a3102215c4410de61cac74e842b0f12222c414803b0a3227740d289d4885718b46978e9d08821bcc37f872b11a6274c4fb89ff1be636ac27885d31116224c5ba8d610fc6226440c83150b56167c0d185788703280c4fd8a11076e06921b2c4ad0a2a116a1b1c6711271006e35187210cca07b444b88910fb62154319801b0dfe20945d08053043b0fcc19f821c83db1d941378a1b00a60cfc0e38d230d02097c08b811303da054c1f9805708560f34431401b8e42199420d876504de1a8c0758129133218cc22586110dee006c0f1814d02a61de4089811b1bd60e042158363067e0d940298625076e1afc6848305061a0f542ce442b83c61a040568057014a3b0c53e873d08561d421c0c6a3117624e44a0800b09e2174c2af893f1ad6358200dc7210cca1a8c31986171332006c3168ec106b2106c0758129087222bc48680d90eda1f7c1c044398e42199435186330c2e1bcc30889990036112c3168ec119260d643b2826f00062c6421c888b112622542d680d901ce226440c884b09f213c43c0844f0dce05e418a86bf0c3a234c4ff87710c1e33e42e28eb70336180230ec26f10e614ec29b8deb0e1e143428786250d02137412f81ed0c7e0ffa27cc44b1192274c3b5857d096214dc29d850d09b910e612e83699242002c48d400387960f24600828d1222071c1f9800304c20da2001c26d048e000c488425d844209b428b837b06ee35e448a89110eca24ac13786a30872035407a80ed104a004448983f904ba13e4001443986f624543b2892b06ee244439286a30ce609bc28b8d79003a10e4357859b1a6a39fc29a892309fa18742af891a8d5f1c941108ea70812112c42585370a16248c752891a857708bc15d46378ea614e2272c6af08a6038c113863709ca1c0437e8a25174118de11386af104e208c3ed8a230c6e2e8228fc00500c2147a462c1a514210eb61d68335003a1cac2d3887a918700bc4ba45bd8b7a0b5245dc9ab121603ac4a446298c520aa434c48b9995a207466944eb9a0613ac4ba44c38b4e22b453b884513aa130c49142cd8cfe0b3461c48b58e6a2962223c0470cbe21e42308de514b10be6308809685e70be417982d081931c2c0648aeb088d093e12786448b4b132c2678532847f169411f4085810a08fa14cc299047d1fce3f9823e8f6b1ed411f47598eb208fa0bfc17f047d09fe13f823e85870b0c11f4485890a08fa00ac015047d02ce059823e815702ac11f46b18d6208fa34bc697047d09ee13d823e8c9b193411f42c1858208fa0d3c1a7047d033e067823e85730ae471e45238a4608fa28dc51b047d19ee33d823e85430a8411f47ab8f5608fa001c003047d1e363c6823e91670ae47214045808a08fa458cc89047d08e611c823e840b081411f48a99bea08fa44dcbc7047d0ba6174823e811b023411f45b78b6e08fa02cc059047d223e754823e91132ed411f4883935e08fa43cce65047d1a7634e823e85ef0bdc11f463b8c7608fa345c68b047d21a615c8a30816302c411f486793d208fa127c24f047d04c6098823e906f20dc11f4857938a08fa194c2b9065120e6735823e905f0ae471d48179a8e08fa409c2b91a4d1a3e347823e9023290c11f480d8572331a405c89b047d1e9e601823e895312a411f46bd8d7a08fa3c8cac5047d1dbe606823e87e70fcc11f471b976e08fa35dc2b917711ad6602823e8d672eb411f406d80da08fa035c06b047d0b26164823e85470a8c11f42ab855608fa154c2a9047d189e15c86ba8c171acc11f42c7858e08fa038c071047d0a9e153823e86430c8411f4079857201e2195c2b906550b6616c823e85ab0b5411f407580ea08fa303c6b5047d0b4e169823e85b70b6c11f4231846208fa115c22b047d08de11b823e864b0c9411f43d587aa08fa1e9c3d3047d0f6e15c83da87af0ae41eb45df87f224222dbc629182516961ea808c8ae3036c3d3409d8dce17bc3048869013a35342ef45258ae21492152c2a5047d14962858d6f149e20542214001843208a400042d185a208fa146c28d1735148661981270102283a031c063047d147e0a880c302a5018e1f8806285770aec11f44b58dba16920d9c3a307420bec30381b30ec101462788d0d062a0144377447b86ee23b2224c2ff04c90b8e1868d4e840f13c435185f682f31bbc17186e6824319bc36384f109ee13bc2e985d70c161864613812104890216058808503ce1c6c1038179054a05940bd80cf024a23e429c87070f21) (ReplayFast.packedGroup 6 0x3dc038878d0a76076c01982f282670f54080407d8016284427885650b4e0a3400e893d15be137c50381e308e618bc32c874908961a6c3558204809701c401a401580fa137c03e8015129225f4075890b13ba15ac278813300961f6450e884b11220672099c07d002a25f44a480eb12162774278856b051a239c4ff85a701c6002c45687dd142221144378d450b822b3c67985fd0f96136408081c30cda14f43e085dd02f20a0a025c97d002a2524075804b04b2196c18f82cf0bf60a4436b404b8a2e07b403e801512fa2524075890b13ba13c42b5828d003a19b40ba8dc3140e11cc62f80d7021e0124099804b025a07bc0808b8f033626544458bb31afa26ca0f7cbc11c8a1aa43c241ed80fa00544be894901d6242c4ee84f10ad6201c4048a2f108e06760cd85c1020105d64ee807d002a25f44a480eb12160a3433f8b6f14222f0408481748337066c00a897d129203ac1468b8f132a1cac50d87a30d361ef4508419b80fa00544be8949035e0f340bac995171e0402088c3f1020101f61468015129225f45cb890b01d60c740f787d31356284409c807d01aa05d420389950e5639d4146801d11ce08a410c834f022227720bac1df02a6053402e89f4822311cc30986670d462e2c395832d1116113c5158a49058a10fa03ec015129225f43e98a110272184c33381ef0d4603ac4d5828d003a239c0b9822704320d2403e899517161cac196888b14562924282850713ba183c23982c480fb00544a4897d0fa6284409c86130cce07bc20386bd03be277455589ff022201f442641738cce0ad203ec0eb00f904e618e87e080fb016c07a807c802b0dec00a40dd84b60a8c60f407d94de054a00ac07d12fa2d7c080828d135600740f180dd002a014c58e817313fe169c3c48895109604e43518a111592277423e84f10aca17f431785cd15d2281a09cc1011356037458e801502e627fc2d3813900a505ce1ea81e301e615f40a68113022e12a453e859d00da0f9a09cca1b112a212c44988190e562c7409488e713fe12ac5088ac913ba19bc5de84f10aca0c2418a8d610c0a067436e40dd8d560a344d5826d163a03743a48a1b0e82169c029872313fe0f442ef80f30afa07b206ec89310322774065c30d0d56325a03ec07d0b5a122203ec07d0cee277203ec2f706f61a7c35486ab12fa032c1d589cb11ce26ac1e78053066a1cac5c6888b112e03743f187db0f5e04e410f821502b20e341c4817302ea0b9c0cd809507ee01f43f642f792fa032c1d582f7142209b43a4889111262024410881901ba0dec4d5837f1216277418b89ff15921d8c23e8a070aee046c1788b1c862f26ac1bf890b13ba09b40af8a13163a281c2b984f10abe11cc13c849481bb2244404897d01960eac17b8a1101aa039c06e89ff121615f436789dd1426281c239837b13562c74219855f1b4e2c82065c3cb0196284417bc67304420dec35189ab06fe242c13b89ff0afa2c742d687490e3a224406a885517a6006a13bc3cb0b62039c38e40cb85ee032a0e0c55f021d032e1bd89ab163a27fc07385b1079605c413689cb11ce0dfc4858ac913ba032c33784f10aca014c4568e350fba1cac403884510de09dc139821f042a2ddc05a8605092e354428181c10d890bde1e5817104da00744e588e706f626ac58e85ad02be032c3378053171a1cac44588911126225451588091032212c1bf890b1426277450384f10abe11cc6a685fd167a02d4162827918821aa45ba41c787762ae2065c33f07f2071c6918831073e032c58b42a98552215a16bc7250b690a2629b8d110a1a143c26e82bb0c0e1a5c1ff42838bd2210212ec6970ea5057e367865f059e057c16b422b821a073c1cb88e4832f169c0a7c4f109f104061158283124e065c080890d11aa24ac392814f05120d64001825d1242139c48d4289820224341bb8910850704044868283029e08ac49583e3122a0a24491857708fa09bc178837702362442178c5510aa614440ee849a85130a0c115892b0a7a0f8c48a892904dd08ae080822b1219066634f81988507197c080890d029e29e4564822b8eca0dec48a415f8a4e057a0cbc91502020dec486414f91d604041bf890c8203040449382f1122a0f8c4958db111d60ef40a784e306d1053e1de82f1122a0f8c216891b09e20404493892b1b6223ac3518a790afa199c30989e509c208ac141832d0c62244c42a8737112221c46da87490d4232fc5de8b030dce05e448e859b060a1afc0cb8a4f09ae0a2400380f500b619a42928a95029e1dcc1b38c6685130bdc153886284570bc448a83e3125636c44758101045608c4431875301da3a0a141c91b089e112c270801d09e21a8c33386130506135c3a48b731116225418b882910960efc2998e8f01da03d4144849e877f245c45584fd0a16248c1df8ba889af166c29d853301ea1d4c144c7c50a290a0e182852305060a245b98b750356166c39580ed01ea14cc489888910c510b6080892706d20ef6178891507c6043449542f184de1bc448d8101124e002c49086a30e4a02e44758d7909c624a43978cee820310b4137842d0a32248408083c90f6a19fc21683bd0a32248408083c906420a5400e83ab0b4e1d9449587250d8e35142ab891b09ae13c42538a890d3605f42e6820505e2009c431847d1ccd1466216867f0eca)))) (q (q (q (ReplayFast.packedGroup 6 0x33840ad81a107e903761f1801d117e24cc27186c70c26199c64a8c5d130607a4042c1a90145018e00a83e300c601f66a2893280c71b3c00a83e31c0a19bc00a86c707c6018c4bf806504da2794080801d117e265c3928a131346266c239807d149e0b9443e8623045e0d0406e8c6503be09043bc848b0caa021c1f683ef10be024c51785e9117a36ec5ed85ea80fb1b1c2cd840108be21ac62888a91116188434b8a2b189619541ee824106d60d6c1a0887c80c700541f180651c0e1b3c19f8a7900c6100422f8c511152188467d8697091e08bc3a94063867e00541f18a4f09220b9429f887d0a1a18ec11780dd115215ec3144061953e018c4f2401b84de000e00a84df0006006c029806100fa2b7c49e8dcb13ed01f61f180eb12e609b4469872513f637cc03e888b1122224c515889910aa20643f086c70cce184c64a89830492175c0514061802a137c001801b00a6018449f89b711a61b3c4fd8df300fa01e44e9407d8e4a1e8c745873f07560f24080859b03c602ca03cc4f10ce6088400e888b1122224c44a889910aa20644258c931b3e032c3c0844f079e0c1467c8baf07ba10dc0de81e303da180200dc0150006137c00d89d300f2042473b89fb127a27da03cc7e10037000c49f801b13f61b3c030c003127e005426f89d308fa39dc4fb82f102363a7a00dc3b7002a000c46984df0d4619cc110839906ee11bc5d9897301aa006a001c08509be01e410a80150e4a04a4351807d0e7e225453c884b0cca01841ac88731bd60484110801b01aa03cc001871c824324e475286da80c3137c03c801514f219943518725042a1cfc44888550f4222544258893103201840de81e302020f2c0468ea509e21e0468086010c0a175c2e881dd030d018626f80790c5a005453c86650e4a0854351873f112a212c44988191122215440484871116018409083b707960f24029810101e636fc0af80b109d2170c0a9851b043e367c2258537126e1c3c2858520843f24e441f8c9d0f02009401082ab060a0b42090c01d0d461e8444c872507c6023475284f10f0234040bc8305086e0f745d78eb70bae07744578941024234b4066867908e2172c24a41dd86ee367c18a88b7089e2e4a046cd751271018626f8079002a29e43328725042a1a8c39f88951096224c40c889110aa222c44c83e3075610c40ee850b00c202340a680d50e3907761d586a303ba08846cf86a50e3907761d5801d11321a8c45789391d4a13c43c0894102f204841e783d500a604046478679019a02d2090c6a30e4a13c468086c31d4a250445787a10c6a0c44066844f184e375a030c3ab002a01f435187250e16142c2cb8deb01160204046871d01aa054c0308007004a008413186250d7e0b0c68182e3128102363168bcd04420f3c497893118e62502042c08509be370c03c808d0cc221cc73e408d80f2005439286cf08fa34b42e681dd192a126c44e8bd5145e057c7458100810b137c03c8015010a01e410a808d0241057e079815f0a7508562cd819d02be07b62d6810082bf03cc0f18dbf02a614d454a802700c2020405680a50b2e06347618b2482430054392815f0e7d023603c80150e4a1aac090815f1d161d0c08083ab0119057e00a888b112a226442582d71d4a057c4ec408d8d561a6c07981e31b7e054c04685c30b7607b40388009031608e459241ed811a16ec0f680b10a361d4c2418ad9109d07b6592818b00da0182090c59b0b5a040407981e31b7e0f54046c78d1a6a2a54617818f02ea193459240858e4a250450186cf011a325444e88a1145e206409086ab1d16040459980f303c636fc0a9808510d6166c17286b300c1048667789d4811b1b3c33786c70e26235c4dd8725011a07b439f888b112628ac40c81210dcd07b62d6819d0be617c4080844b15da03cc0f189d510e2054c404852e811b235c4dd86ab0d521a7c67c808d1d1604040798dbf010a2ccc0f1886b0b36063c0ca8a9505d22c92042c0f3075638a4058808507e6146c0938875037701c469b408d8cde1b1c389888b112628ac40c81210dd901e600a872501d6138c38986c700fa01e40dd86ab011a222c44c82d70e9e17340ed84eb1406014c1e7817c83b71fe4696408d8e4a1d0c7458b8d07560404029808d01e617fa0ddc7250e7e138c44588931132206416b8cef13aa24f44ec407981d6166c2d6819d149e040407981e31b7e36f417a8783024e30cc02d81b5031a08fc266807880fb1b1c38987250d46184c333807d0c62214442a8899112221c43a785e30e7d01f603e86670c261a8c36387130e4a112c21d819d0e7e38544458893112a093401e8a2b1132206442581bb0086193c3a78c5d05d61b9c54084750bf2200462a407d8c261a8c3928cef10de2a6451780970e7e112c0ce401591ce007400a837506ee0de44a4890b00fa27fc53c84e30afa2774332867f17962c74508828d1d6a131c01c8a070a1615446968119093612845ea857e807313c42af84731906112c22b819d0e922dcc4458891112620a44048855103200e470f419d8b3616b429d819b81e6040203ec01506f2242c1bb894906660a340cd85a7033a284456f8d450cfe24f44ee8557140e19b4278847309fe01f432c810108960a141098be31c950676255819b802a0dd458e41758ea61ada031c3f101620f4c03186b70ea6) (ReplayFast.packedGroup 6 0x19623989b280c7044c335403f8e3218ba009c08704b60a4a001c013000600541f1801d00c61c94351879f111622444498a2b1132215440c80650c26199c363898317a600fc64a8c5d15da1ba42eb81e909ee19e2032c01500c6004c35180030e4a1e7c44a884b11222154410888b113220a400585a7003a145c032807f0e42199442e87a11192275474e8223042e174c62980430eda028203fc01d07c604a42ab8a370076010c2e9877719c217b2032c5770fc20054031801300062d042bb86a30016169c1f1866510ba266c11082770202078c03283b700a6254c6ba40658e3a023406a807f1bd1018e13780150006004c03186a30e4a0c741f188bf00ca36ac44588911126215440c809112ce026c49982211686380204dc89900261a8c00a8725003a000c1f18139005e184c33386c7192a317427f87c90bb61642048c01507c6004c6d5837712662244351831d0026000c42a801507c6266c56587e080cb27940f282991cbe03c42cd81531336016c2298ea71265018e00980150792089c19c83e304de019409c893280a30794080401380a2000c009857714de0c7428b801500c62b2404d83c90121026e2d386c70aae21ac0d28893112a28dc4dd88d71032212c6778d510332375a048c31d0aee0edc1e580530202078c1f983771d61018e009831d002a014413680030aee29bc2ab851713b2280c1c084f1118a042402983c907e639f2028c003002615dc00e8a6f063a155c00a805113b2280c4a284f10ba6231439285a702120eac1e48aa70faa1e9a028c31d002a000c53785770a2e2b24031831d0aee03ac75883330a2e01440f88a370d56129a03cc0e70679014618e857701d63ac43e7867f0d8e0c84112881718720a54382870b0e1a188c0a48147028612bc13580d305fa055421b83ab079e014c39884eb07d6308445240138006145c009805115920eba028c05104dd004e00a805107c6004c13789a6802711f4001801507c601e4009855b04de268c6a2893300ca38240488403181501e600a83e304de266a009c26f000601e42d8810103ca16842d7859b0cda005436387130e4a0f8c4cb88bf1cbe351449980651c1202444d184ff08e61e6461a886d111617342ed8bdb00261cb461540919a8a11f42f0811b1d0e22a40a884351062020c05280ad0b7901e623e826f1a8a005400183e31266019403c89a3022a381c1f187250a2e046c5a38c0b0e1e17342018de9192a345406a80ff113a0a64456407987c624cc45f89970cda1b1c3898725025213fc2398b9f14ba30d42ed807912ce1e6440e888b18a61d8c66c874301d20d342df870301762a7c08181f7123d01e627f86c70e261c94199838510be21845178793113e336430c80de80a3137c00185a70a2e04a400a807915921f844ec88df1386105c4a284f10aca027c36586c300a21a6c355801d021202444498819013502463928743171a3a2c1d58053020202c40488083102201b4192898904761e446c440918162024428f8437109e12a407881ba81371aa4392888b1122225444c880910963a9402186df013501462b284f10b4e1c9439f8d611122224c2eb85d30ba2202440c8c2300a22fda04fc4f10b4e1c9404f8cfd0e7d027e2b284f10b4e1c941f186a90d3e007454485d70ba6174467c85ef0dda1ffc3d9886f10e221dc23c8a2f1012212c6868e8b03a62b3a03cc003002a11f403c809f13b224f449c82f1023635d204fc6c70e42199408a87130b4e1c941f181290aca129c278869b0d561aa434f8a890b9a175c2e8854d0aa639cc60581090e1613f43838511023204842548acf013e237c4e189790bde0ccc3d980db07560edc1e5843700a6074c049809081b71c4c3928e6116ee21ec22a80db0b7d027e2d3815b1cc2112c32482bb013d056e1d583b7079610dc0298101012202c4408809f846e12ba03cc0790a2e3a7438985a70e4a0f8c36384a709e239dc33686ab0d521a7c54489bb11ae280c2eb810902422b3c0ad888b1126226440c8c5d0dda0b8467c809f0cf1056e3558e770e4a1d0c1d58e2907e63ac40be837700c504863638725108621144248899145e206462e87430dda0f741d58b2a821306f40f18acf020221145178e8a80f3145c74e87130b4e275472484ff0ba60b5c4108a5b16fe228c57c80d51096040c26a4063927239dc4a0401b98660e9c1cf81b51a35000e00a83e30e4a000c2ab857d0aee349418e89d3134235dc5b684f10ba639dc56489fb1be619c46b08d0f0b3616b435f810103c6006c49f80eb0cb6251c36b85c7174a095c308831306420f5411f817f0166063c20c81610465006e00a83e3000615f44d0831d0aae1c944e985771aee39dc56485d309e237cc6b085ad0202078c2cd89fb136e234c00d83ab1c2e0f24059401b844200543928dab055a01e42158052800700541f180030036268403183f101e607945278e5f0a6a14ec54a8d35185e112c06e83af05ca11846a2875312660194454868f0b6e18a433e82ff0af5037639286a31b56222c44888931456226442a881901ba19cc6cf4063802a0f8c00e88bf132e1c9408089e500c6269c3518dab1116225c4488893145622643ed885510320374110867306ee2f4c4428999042e381c37f86fd089621cc4cd83571346113c22b80d501b214ec37a87710b3617642c387e9175e)) (q (ReplayFast.packedGroup 6 0xdec01a85a700fe053c49c407f827200d42d3837d0052043400a82b31d3a014c39583c1005e13fc53b83ad028a0354308844b0f862dac116823500fd00ee029837502e204e4086837d005200541e0801d014e00d43c4888b105200ec087837d005200540868139006a0f042d3841b12da0acc74e89d509fe0eb40a2861108963804093c22516d5043e1e08789112a212c44888211116049c3f185a70e560cd427885651d2617f40e88c53038a10841c483870b0a05743d487a5074a20ec14d85dd0ae229da01dc8b711920acc2b2803a814f04e4086837d005200541e080f3014e224444a880910960126086837d005215f46a28139002a106c1bd8e090d9e0acc49c894109e2157c6a6810f0092112c0a9819d037a051a053c57d1a8a03cc029872b0e822e3434d859b033a293c54a82e51a6a05d46178aaf08c208bc22385b70c521b4413489b10ef2054c0b78ca3002500b6112893d0cf612f4053877b005a00c4166814a828f157c5a740818c820b52022c3d3020100d61f1804b1996051c1f18015006a36c4112867f120224f46a289f70aae274c0a48101010203ec61c870b0c4601145d287c31d5d03ee33f82250f9e016c41c827f13f9020649e822501f612f4040877b04ae0b34078807102972ffc4d883b8829313c411285f716761a6c4238981040a20240e4414799961aac20d82b907c6005401a8db11202351469289d309e2051c43786ef0dd619b43ca4147806a0f8c00a8db1120235142ab86ab13a6349449e89f7078a28bc50d874100a60dd44b982b70a822b7433684730482040c73d40198032203a09cc3e30095043620d8020806b00d44fd8227073a274c059c3c50d4e30fc338885310dd02ae152845881030964140835b01020174098889b110d00d64fd8147006a274a025c10d002900d601a86bf0836384c1f1801506fa24043cd893f0096043201ac0ab0836384c1f1801506fa24044fd810d1be61e6c49f8149006a1d7c757840b005e05b420980530abe017444d83350aea081c0aa8101174a078403680b7031a1314269403592020f8c00a841b021a1e6c49f84f106ea25cc0178b290a7a157c6f5820712e204043098473174a320c3e1844b110e016c0388231006902ae20d8e1306fa24044fd83e3002a37cc3cd893f021a04e40a389d309e2012c0558723083e2dd2055c3e3002a106c709879b127e0f744e9814905de13c44db88d30ec21734059859f0b5616b408080ab0012014c39583e107be13d430489730d820c02055c5ab0b3e0bbc20d879b127e0f7470983e3002a26dc46980ab00a61cac1f083df09ea18244b986c112c102ce3a48b73112a108c3b440ab8b3616b408081a70d6202c41e988b1174a221c1d080b302c605ec055414989e20c1462d8b730e461cac2d680530202002424241478ce2274a09cc3e3002a04341be890108361e6c49f8e130d7e274c025c9fb0ce237cc27886e71a0221bc37b872b153228bc0298b190c620ecc35880b10426112c4438ba500b6012a093c01d0e560cd465641219a621d0208cc7650029045625684da822715044098a96821331e408040df832a040206dc01d0e560cd43cb40cf8cee266a065c60b0d2d029619f8c24811b16ec080408b88022c3a010c3e3170a0052004c0d3068e0d14004870f0e1a0114039887d004220fc03fc83509e2110c22285a70016213c5b584f9044901ce3b28002808b110c4438ba50afa14da010c009068a0d1c19f837710fd002604680f1068e0cfc00187650012382402d8a0a8013000c3b2808d068e0cfc0048e09010203c46cb87bf1d350026046833f00120082015c0cb13350086001876501e201cc0a9400980560d14022870901e2023400180a50ec21aec0678765021a0d1c19f870d0e3e15dc6928009004201fc45981950722063203fc70d0c86119469e402181e20084039c05b1c110086434814b024e30cc045818d0c56166c342801b06ea266c4d387b11341006e4b3810912e5002604680f1067e1c3c3848073004200240a58c6b0312006a015c70901e2023400180a5019e01143b2810d068a0cfc25184ad00fe09d426d8087065609ac0b1818d004200ac0d5871f051e3822067c0f1011a1c3c2be8d35111a14dc536852c814b07cc1c783951489011602280f1014a08dc387857d1c9d01161e9807101e234dc046818b0736028419f81950b1e033c06984db008a39e2069c10d0005033e03880a1084902961e9807101e202340c5839b1a6e028419f80cf1c110286291823105a102364d880a50142034c0f1808d03ca03c438780df134e02b406d89a081bf0cfc069808d03ca037c084c37512f219744b640df81e21c3c1ba897301b715f460b40d3867e029402d808d01e208d405d86270f9e260205dc07316e102467108944811b02344d882af0e121c340488699014a095c466832f01430f4c03880a0814b078c05240ad8016266a052c33f1c11027e4a2893f001624e2046c9b1055e078404d801503e60244384870d0d32078c1a2833f011a027c19783d300e202841ba8b64814308c4447409f8f9e182c13383290605023619f81e303ca26c415787090e1a024434c81e1013600540f9808d01e2075c25687e5092639fc34d81bd12e635a42d38749112a212c749896c81371d2c001409193621b44001408d830a0d4a03fc6d10fc9) (ReplayFast.packedGroup 6 0x5ec006867f15fe1a6c32586450c22112c093803f11ea038c01b867f133605f44d181f90e4105f6239855d1b4207ea0bac17b024e00fc47a80e3001a00dc33f888b112228ac41087210aae07e42aa899b02ea268a0bdcb1d024f00fc47a80e3001a00dc33f88bf0ace169c4cd866d09e2049c45687dd100e211443780b919e62d842fe81c3026a125c6a6844b0bba192c41e869b02f20e92093c00d0cfe0eac1e483cb153e21e409381450296148c4548c5100ea0b6a093c03f11ea02e454f83ab0176049c19f80f30745049e31e803f81a624f44d1855909fe003401b867f0b4e266c239803f0d36192c2258656807f05ec069893d1346156400e85a7006e266c23984ff09e22e042e785d50b9a39dc336800d0cfe265c45f803f07560f2c54f80bb02fa2884517851d0f3e112c37b8205024e1d6c454870d0d7e052c00a83a7022a03cc320888282fb13c42398e770cda156442f880710de0b140e0844d013905ee4cd88690d5600fa006c225042600dc33f801d132e22fc43486ab133600fc47a8569001a129c31e872105ba322a01fc03701a624f42d3856509e2315c4d188950dca00fa006c0e30ad22c742d3800c806f19fc46084bd0a2e266c0bd88f501a6351449e85a70aca13c469289a30b8e13fc35f8037008e1dec2258df70a3a0c1460c8822806f169c45f8213044a00dc4348c571126225440c884b0dd62b3c2fe83070622175436e417b80222aea0bac47303f500e60948038813b05e404e41718ac21d9a0b7c17109b905ae0b8816a8203062c080416d832204020b3c193020105960eb810082c70764080406d80da0402038c071020105860c0810081e303c408040f781ee04020afc1e70201056e0f0810082ab078c080415187a20402077c0ef020101d603a8100829f170c080414b82ce04020a4c183020105160b181008287059408041418e96105209fc74b093504f63a586d8802b1d8400a41398cc60052097c40d0029045620780148227104400a410d8bca005207fc75f002903ee3ae801481e7102c00a40cb8e66005205dc737002902de38a87988003089c00040b18cce075202bc00500ad019638c806480c321a403040ab868a09ea008c0110f9502a672f89e4814f197c097407f8ce21e0203cc7130fad01a6117824e80c70ec41964059868a1932024c33f08b5000e1598002807701ac02c402d81d60c7a014c621019500967378002802700d44d04011805e0adc29e8dea80130f040868139001204040e58011002619fc6a28a790aae00d42d48079108a3a4c1ba896c80271094008c139001204040e5810d06fa00a400a83c108360acc0168053007615f453c866500220b9423380f5111a162c26e82891a3207f41878049091e1afc01281ab18ce0f740314011821a0df4014813900120054159841b005a014c01d857d17d204041e080570022004c1a0836b07ba01a414b83350e562d2c529838680d304e4004837d0052043400a82b3083600b4029803b0afa2fa402b80110682004c1b583dd0c4604040e583c1042208bc187806388520fec3fa4013827200241be8029021a0054159841b005a014c01d857d17d2015c00886cf1062004a02bc0ed00c500ee08083c1006a3a74073872b0985004e004837d0052005408681390566188c10080130e0e1c8c3998735156600ec2be84610b4a192201dc101078200d474e80e70985004e100825108360df40148015021a04e4004802d00a604040e5850100260f741b3803b0afa19ac36682a080770d9c10082510c46003c07f8c390e3e19aa009c37d00520434128825f142a096c10083410c46106c0048015027200b41ec82b302020db408b8013007604fc45a86bf12f618ac02482a901520b4a024c30f080a01fa01dcd5b1aae0d0c3b0402d85661cdc19f840b0a822b741ae802d095e188c0858209162a03441d4402d805a01240418541056637ac003803b04ca0f6c3ba86bb1381012656e811706ba1504205833f0e6e2374043883105fe0ea454384fa8077001c56e854108160cfc39b82b30106015c03582650cbe12f43678a7910ce35fc0a084d301a20b0405b402d86ba102c19f8737056619fc1808ac3165206cc25783db1071002609c810d06fa00a400a803b0e6e00240168e6f08162b741ae8049014e35145f48ac31652067c09e8143095e08d405d80690156044c08a818c81571cdc0b380d11bfa3262053c37d005200540868139007600b4024835d001236642058e6f014e15f405584bd06ca35fc068811281571cdc41883a902ce16546ab84490ec1029e1be8029002a043409c803b005a01241878add022e00246cc8241081639bc39b83c1003a1b3c50a88310752059c63386bf00fe21b44378a2b145e194437b883280ff1aac37440498e6e01242be8758805b0434016841b0afa3514704402d883600b4704404980121cdc1e986b1016202ac25789b1046e01c40788d3703160654043816700ae02ec26d402d821a00ec004837d0052005439b80490d6202c401680fb095d01260868d451a4a04e401a8375032e25b201dc139021a00ec03f8049006a169c2128d451a4a0dd40a7896c809300ec02981af112a212c4488809021a03cc024407f8076014c09c81af06f6224c40c86ab061e043403f8be914f224e43328bbc80ff04341be8029002a0acc6f5803b0272))) (q (q (ReplayFast.packedGroup 6 0x17c58e84f100d21cac4bf834510fa03dc07a8e4511e901a630986a30e1e003400980170cce3a3c06a8173043208a406382030046259c199847d1336007445f87410242316c6808891060a1b0442a87bb097203d44d1887d14e2082c252405f8fa2034c31e402384da266c35186130cce007400b800d002622fc011870f1c660cfc40a897f153e166c3958a1b1d1e39d444588971126035407b80f5044e28ac3d7881911ea06fc2b98bc11b921b5458e4023802e0034009862d00460eac0308a9f10d21f4420380f301761ad459483a30a8618ac38880150a161652011c017001a004c4cd86a30c26199c00e8997117e008c74784fd0a16268c239847f163a13c42af8c830eb6317c225844f08ae1afc360853b0b92166c19b887b17021cac2e6801512fd008e006801308fa266c06a8173044e008c02f80ed018603bc47a89b51c8a268c23f8b1c80bf0034009805f10f9008e0068013040603d407b802311ea391458e8e5706c20c146ec405f800e2ad459481b50a46226c09d80f916ba017c696808300da03fc0a080450e3501462ca83a2802f005c499800d002615f47054017802e0034009857d11ea15bc6f581cf1576013e12c89710fa203ec36b4017801a004c0e7899b09e215f447a856f1346155c46c866d08e6005c02786c9014a0c6403d4017801a004c0e7899b09e215f447a856f1346155c09680171a99013e0278557001a004c0e7899b0ade268c2be88f511b211cc037806906b239dc33684f1132e014440288090fc620a45158393108e15142a38bb1058a1afc2e087010df2141c2e685f5002a1ea43f5897f153e05741fb838880a3013c2ab800d0026073c4cd856f134615f447a88d908e601bc33684f1132e22fc2b685e900a21ff440d817107fa151c30d86a3076901be0838076809f0034009856f1346266c23988d9039e13c42be88f50aae01bc06b804f025a01da037c069001a004c0e7856f1346266c73b84f10aae201400b80ad0d7e0e4a027c00d002615bc4d1899b08e619b40e784f10afa23d42ab856d01ae04b409a80511096055a00bc017001a004c2be88f50ade268c083806906b2266c239866d11b2073c2788557132e22fc4028809105228ac4388bb1058a013c35f864f0dce1954376861b0d521cb40dc404f801a004c0e7899b09e215f447a85571012211c2e0866d0ade23644d18473100a28ac16288291762201c51787e3002e0414083806906b239dc4cb88bf015a18242f5804f039a1eb43e387ef0c0605741fb85cd002a25fc54f872b00de0e2419d81af053902b64048847100e28bc2d58db90bfa2a7c2e68015817603cc00a4017801a004c2b789a3133611cc33688d9039e13c436480a504a6005a052c6c9100a202451588710caa0b7c3764017934e0034009856f1346266c239866d11b2073c278857d11ea155c0e080d7188a112c00b812b126602944368877105228ac4258bb1058a055c22e40a58b0605e434d820480f721b40e08c450b0605e422589330d361a8c10289a680ef070c2ea877c80a322fc2f487fd00d2003400981cf0ade268c4cd8e7708e619b446c84f10afa23d42ab899710ca225443b8859058a014403b897f01760cfc079807b0d5236e437383ab0d7e0e8c2ca801480f70ff4620882c80ef1cac1db8db9188218242cf83e880d30034009857d14e5014633686130d4601fc04b8db5089e127462086091052070c4218d8a807f15440db813e801b266c01f8705001a24cc034866f00a2269c00e8997117e327c70480d3000613c44d18e7700ee288451787770b4e02945c6897f008a01ea052c3c90b4e031203bc5651056201c20e81c1089a02a201fc00d1266381c4cd800d126601a43378051134e007428b8997117e01dc3e885a70aca13c41af803f11ea000c4d184ff08e62e042ea85cf014a196422684550152288451788ad18a62f6c5c68aef06aa16fc39685eb0e2e1e743e38243053e07fa054c4730cde217c40382c5048a3932052c3ab153e02ec19f80f30151023e0698c9e80d300344998e07015a01444d3865f011e0f2c54f8869075612f428b899b0aca13c405288a900d21a2c1c58d3d0896350409284c9028605b40b381bd01aa2b3c40f8cf0814b0cfc250873b0296029469e83a70b160b1c16482a70192059a056c051134e08ac36740a98e2203441d1408f80a2269c32f86cf04561f442d384bd001a24cc64f8e091a4a266c06785c709e21afc07d835f011e1a6c67e8c56811f197c3678d2505960e2c33e8237024a1b4c5344051815a014203dc0f31211014601f88f5001a24cc1108673163a1c94351827700a201ec054859b1d4e114c4cd407b801a24cc1108b1d0e4a307203bc03f01a623d201fc1f5001b00fc4cd800d134e0de403b403f933600344d38967007e01de47a800b01a500fe00689a71336114c071803f134637ac23b8b891046196c12c8a2305f217ea01fc99b001a269c05b808f07ba15a4071845309ca1a8c39288d100f6096454f8077169a1eac01f408f81c602dc4cd8569001a269c351872500f62a7c19f8961011e0bb205bc99b001a269c0058b1c807f04c443e403782b6021a006c175024e21a454f83cb007e23d400680370cfe266c33685690c7a1c8458e81f907ca0d2c4d184ff08e602dc40e8b2d0896191c325870b1152052c2cc417582ea) (ReplayFast.packedGroup 6 0x13c4499835f106e097203bc00f00d2001c4d3801d002e00340098997117e112c230899b08fa2a5404080770cda166c2c484f11a5a268c23981c10abe201440480a51456211c16280b5188217f2001c083000e269c00b8d450d06003c02c8069000e269c00e8017001a004c4cb89330cde382406980031336268c27884730abe317c2e487fb07fa2014404882910e200ac0148e330cd62af408184fd0a8901de22f8a94801f003c0698082801f001c4d38017133635140068013001e380c64f400f88fa13c4499800d0026003c286820300b201a400389a7003a005c4cb88bf0c4601ec03b844b0b0219242998d2d0d36166c4d187410abe28bc0548d6080ef003c00680130a1a11f400b8c9f0336178405b89a3112220240e0400f801a004c03e819b000e269c0078621040601dc006801300fa03dc077887d0336003c101852b0f76259c71981eb04a2327a03ec007134e003c310800d0026080c00b807d08ce14ac298808910f219fc04580ad1c1102de02c8007134e16b403d8742815b034c3c387d10195022e00389a7001a004c101808910f219fc64f4089800e269c310800d0026080c04488f501f20dfc06389330cfe191434687108113034c4cd866d00b2001c4d380170b5a13c46a280c5126501f64cd8007134e19245b5869b115224cc406837f11ea034c2028572801f00340098203000e269c00b8c5108c2003c4548649040a022464f400f80fa266c00680130406003c04580f511e9022e3558059000e269c00b800d00260dfc5e0893301161c2c5b5400f8d5601f402c8007134e005c0068013001e1d4c43e808b01da23d45e0899a801f01f400680130406001c4d3800f0c4603e45b58647126619944cd80d30b5a0216278835e80fb00340098203000e269c0cd80ef01ee21f4311807796d6327a02cc007134e003400983cb153e21a402c80ef01ee21f441b807c80b321a454f83cb0756001c4d38017001a004c040805918a211840a7853a80d3001c4d38017001a004c258807700d20eac1e58a9f10d20204628805980521ce402c875313e102060468a9480d3020403486a9000e269c04284bf011e1d2444888091c12327c001899b0382268a042c08500d21aa405684c111261d22056c9330cde02b404280770d5212c400389a7002e0034009859b0b6614ec29a8c2f152a34d4233875318a222a4037862912fe1afc3958d00815b020449980ad0b56034c70540ad810a19bc062408589da266a03bc00d002601dc4348081126619bc041819b01a616b427780c48107020464f407789620034009807707962a7c07780f710fa01f61a2806f0e723afa03bc0d50102020c4cd84ed126619bc354807d010224cc35480770e91020e4cd84ed126619bc03486a906621bec19a833312fe259c04187e71a02224435f86c71012005405d80f3038224241b5836d13460114418811f036e04340b583a881071bec27686a9163a1b1c6804081800e269c00b8d4480fb225c44987db10320d5c13986ee80ef09b400680130b66066c64f40698d52126400389a7002e0034009844b096e12ec03b86110dfe1bdc03480d504062dac32489331336114403e88a90a1a14cc2c6808d08be0f2c0f788f50e2203d47198e0480fb21a428940698d5212c400b800d002614ec29b850d18a201a44348747112e1f3403e821304362dac499407d90d2005c15e880d00f901a6287806880f71c8c395810b12fd01de03b88f50966034c3548007134e007400b87211a8a19943e889331c12266c00189a308e6157c3ad86bf015a353413c8271150a15ca03bc007134e005c0948d45193d01a634787f280bf03cc00a82fb074100e639583350241008e363888b112628ac44c8819049232540428c5c800f18b400b80070cc21c82003c02312ce0ccc4cd86a30c26199c00e8017001a004c45f800700d2017c07b8e8f09fa142c09089a30e4a2c7401c863c80bf259c19986a30c26199c00e8017001a004c45f805f1d1e13f4285812113461c9458e8e45007223d202fc00d002603d402f4069800e008c4cd86a30c5a005c006801300d221f43a9803b1d1203b402fc05f11ea2f0458e4069800e01a40118967066611f44cd86a30c26199c316801d002e003400988bf001e01dc03d87411cea048444888930426089c27e885510323a24318857301f2112c18280d3007214cc4d185e114e205bc09d85a509a20204145407b804601a4003807712ce11f44cd86a30c26199c316801d002e003400988bf0e461c9458e84f10b5a39143a48b7311ea2244182803910aa268c710850b14e2084c3888e8902760834145407792ce0ccc4cd86a30c26199c316801d002e003400988bf00ee0484391872b0e4a25fc58e806f1c3221543dd88910072066c3a489a30b3639fa037c04500dd01de27e8e89033618f2003c069133618b400b800d00260eac03083cb153e21a43e880bb000e00ec037c2a700b2052c1d3403b802e0034009887d0ea603bc744400789e21a8c30986670c5a005c0068013000e03dc0388231111e01bc3888a590a16268c239855f1906112c29d803b029e021c62881450d3901be10780e105b101a600b800d00261c3c03483ab00c20f2c54f88690fa20d141a3887d102a01c4046814f1016028408a8145073d01a6387802313361a8c3098667002e00340098e8f018e)) (q (ReplayFast.packedGroup 6 0xd544188d20800f009c001804b000a001c11380b31271001e01d802711da15f40cd808102d2000c1e0804b000a22bc49a8e0914f219940038053066a1cac50d888b1122224c44a87e310aa20644258b03009e00a4114821900920c2c20f8427070e015c42e861301b613f4747405789e2157c6c581570dce1a1c620404f91da145c4a086db08fa21ca024ca1b11262064448872b0cca2ef43778d0910ba13bc3608613087e036a014c6650afa0014048899910ba112c03f855f033a109c5a74007808a066c079833f0d6a001c0148c9c800f056c003403b8096009c04f403586d6329c1b84031844219cc3518276802f0dd40014007808a005c0038086804f0dec001400d800a34bc1b140058076001402c8351000b04644d3837d120e0034002803b039616b44ec837512f200bc29e855f028e37ac4218845009e28bc3368027038e2642002c035001a00ec00283e3134e03ac018400582320014006882f0d5600d47288907005e14f401d83c913b237ac278855f009e19b45de8b7510da1cac0138990801b25141bd837f0019009e19f80f3004e0dac081824100c900d64bc837506f200364d38073120d001602b837d120e0dec1ba894507c625e4006819b0afa29e4002815b02ca021c291811304aa06b474183230a6d0016002814d02a6045c536805d00b60a1c043870b0e1e06b46ee884e801f011405d833f01e6017c0078492801b015c1f1803b11be00d40068991021e2762006c05707c60dd44bc837b128a0df4483803b008a02ec19f86bd01e6003c02480bf0a46056c006406181e61ad202bc03b00ae269c02cc0730061003603680df0202052c0a184db0ede0034153874480af04644d340498a9203c4427403b809609bc1a8403788360f741f38093096a313a018c0b9120d00a60a7807501bd009e079836c802f02ec08a800e800f02ec0978006801f01140a283a2801b01ac26784c51b1a0b6a003c2a50741001600286e2800700340098017000e003c0018933006e067464f4003802e000c3f0400f9336001c001800d002600a41018047134e19c435180d5004e005c38e8221001d00a6013899b000e000c00b800d0026265c45f89370a7614dc2cd870f0a1614344d18deb00521d4c4a38933019e00ec278855f006203140a782bb00de31444d3897f0d061a8c395804916e635842278309087100ee001800d0026001c00b85370a1637ac0148753128e023a014c0290062005c001800f006f034c7064031801a004c00380170a6e142c4d1850d0a76166c013899b0006265c45f816f09e2157c25884cf0716269c35186711c8a1d2447a88911126225427188551032212c4998179016a17f41108c93188100ae32f87b7071500a60068013000e005c29b850b1346143429d859b1a22009c4cd8997117e04440a784f10abe3144341802b005200c44d3897f0d4619c43958b8d16e63584680889111261b842ea85cf0d7e202442a8819013a113c03e4031805600340098007002e14dc286853b029e3144387804500621a72015c00d0026001c00b85370a1a14ec0a78c510222142c6f589a30b363444013899b00061aac3a48893112a2064425802b1d4a24cc09c811c8063001c0068013002e14ec0a481450a6e14340a78c511336142c4d181110abe13c4387859b126e009c0018029055602844d383a1082e1a8c5b980770dc203ca013c99b000e000c00b800d00260eac03083cb153e21a401389370a7614dc68880810156166c0a7870f0a161d4c628880b074e0e844d18deb005201c40d889a7014224cc110840910963a9409c80310c49009e54f83cb0756001c0018017001a004c01380f701de14cc43e814f011a05841588c50806302ec3878753074e0e8403881b1014201ea013c70707560f2c54f8869015603dc3a94007804e112c00680131336001c4d386a30ce200c42cd84c918a202341e580690e9100c60138017001a004c01b803108c62a546284037800e29ac225846d099600dc02b8017001a004c1d583cb153e21a401d82a700de0b641018d1880af269c024897f0006005c006801300ee1f8464f80dd00ae03cc43e825f026d01264cd89a70ce21a8c00180170fc224cc18d8d9e806f000c00b800d002634d41938076804f001c00184f30946112c00b800d0026269c35180490b3601644cd846d0afe29ac33880310066009c01b86bf02721a4c3448d0b1b560c1444882d510aa194a01bcdeb0006005c2e386250cb624cc1bb896704c2327c0a980d3035616b401b407d8d46000c4cd8deb0ce2171c6cf865b126501260248059134e112c4cd867100d2341a03dc12f01e6098a034c6a30006005c44888551b3e003a02cc44b00d2128c00b800d00260eac1e58a9f10d20aac2368d1f14d603dc019870f01be0b441b983a0809300340098003089614a400b8059009201de3f08e0880b3269c001801712fe1cac02c40698006128c00b800d00261c1c3918007134e347c2cd80599d4e003e3f08932800f000c00b86ce8007007400b800d0026265c45f806900b2003c003868300061c8c39c8c2f126e032c4bf859b089621ac4cd847d066a222c44888950cda1f8c44c8809109608f464a85cd1a5a268c752847317f6034c3ab856311e9001e0078007134e005c006801300ee14ec29b8d110b3614346288401099e190c4cd86650cfe) (q (ReplayFast.packedGroup 6 0x1c000801d07c6004c00c8005005a1b1c33387250b5a0f2c74580af06c21a8c4458893112a00f416f824d113220644258043014500b6000803900e6012c47689390026006400283cb1c89008e005801900463a7c0074023800200e400c8031005a0ddc002866700020064309803907c6004c0038379008a1c9474586a3004500b60008039003200b4018c0b9006100b60008013003216b4745889510960ddc1bc80010072006403988ed11f6196c7528dc31205004e000803900020014009843d00361a8c016866716b628b43d0402d800a002c4db807311ee110421d843d003200344d6856b0fed006e4b48333000a0074000844108763a8c42880971359004e009801b003100360008665001a0b3c01682590091004e01a801300e6006400087250016240400286a311f639dc677890310da15bc3aa40358026106c01a807311e200640008725000a229c3098007048e1a8c33380230e7e286c2cd85a31b7a1a5201ac00b12e600640008005048e003a009c03f002601cc000803511da012e12c865b005a0b3c024c5fb0c3e13cc09e4035800a1a8c0038221006a035441285a2806b23ec00380010e4a04cc002803b120601240b1815f085e1fc401a4049803213c400286a300021c9400385d306de157c6b0859b01be01c45358636802700fc1ac80070266002c480801302aa0874005898b00320004392800511a6274c00e82211c2e19d427886a315fe0ab46808b751116224430a86cb060a0c5444c8855086e323c4cc83dd0bce113c75b85ee807f0004003803f003a04cc00c8005001e1c9403988ed0cb61a8c3f08dc3059e23ec2ab8903128e13c433885d31a1e1afc2e386110e16012407b80ef1101012600286a30032000439284f11ac2166c29c844b14d6025c06f88ff10b1011603988a6807f0ddc018403b8ade142c6de85370b36112c753403180e623c2005c03b06fe001401d80190062200c00083e3000600ec0aa8377007e001401d8007044200041f1800307e6014c00c85a7171a225c3ed8bb301aa0edc0d2800b146e28a40a6403f800a012400c403b8a2e003c00c40178d5a005a01cc3e3000500be69a83271add00a65ea8025807e1532007c001001e3234007800107c6000c01380250001003e04d8000800f00041f1800304de00043928005000e19cc1f18003079202e467b84f100e623ea003c00107c6000c137800500021c9411383c91cea0f8c00186a700e6001c010867109e20c4c68080b90c221afc47888ed0d7209f2003c0050d4e089c00083c915fe224442a8ec106b2006c00388a70ce2003a013c0b91201009605c8098804302e447d400f89e2000439280050d4e089c1e4831306662bfc1cc8c5b0dfa185430b888b11222e841838311113221543068639089e115c61385ef0eda167c007401b8172000200cc00107c609bc00140178b66113c63d8746802b28bc54c8bf8802724fc0758972801f02f42c340079c4a23ea000c1190006008400a8001000e012c00286a7002e004c271898310aa22440074017800200140258007002a089c1e180e715e20dd400b830112d9005e1138172802b000c0008007009600141e0837d044e005400b80b311f5005e113830f0d4e138c2708667130602c44d6885b10aa1b0473a81730f9a21c439482bd00321bba00ac0070096000400b8005044e000c00e8013004200941eb801b005e0cfc079855906da258408189830162214435f8829195e005200dc0010036012a012c0070096000400b800300260084002802500a6013c00d4025800e0004010804b003602ec012833f01e62584028805e8003000c1be8000801f16b41e3874880030014000867111f6001400086670ce2000c1e086a3000e012c1ba84e30026315c4488821001e1ddc02d400f80520164029400180060f0400286a3000e012c01d80270c7a23ec278800100a6003c2d682070e92157c44a89031096076c2e6874c800313c445388f70782007435183350e562e2c27a8d0118b6222c44988950d7e0c2c20f84270fc620644258575070e015c34389030d72184c73a812101820002007c3830b46003a013c26d06ea145c1e0801d0d46138c30980270b5a072c3a4888b112e22444498a2b0f5e215440c8e210c622c0c114821906aa2a4c25d80670f161fec3dc805504961204103402786ea138c309857d07820074351819b1d1e13f428588c3004e00a401c8052804f184c35184f10abe11cc641844b033a1d245b98895084e212c0a3400f808a02ec0798061067e009c4b08c99001e053c6de403b87821a8c009800b18ae2244410803b0eee0dd451a805b805e25b201dc013001600ec0298375146a0166024804f805e13fc1d6861306010126005896c8077004c0058375146a00a602280bb12da03cc19f8027004a003c4b0402781e6009a003c00706fa000a013c14b0745001e01380030782012c476803b000a15f40b480070b5a072c3a48891112622541ba88551032212c4978a790092014c02c89410052089c02740598236142c0668a3d0a9d013e0b483c10b5a1d2444988190cca2c0c44a884b1122215444b87af039622bc49a8005028e00a442e822904320d5403181770976289a024c04b078205a42d68749112e0dd44978a79112a212c4498819112221543d781cb017603cc19f802506d625040a3802910ba) (ReplayFast.packedGroup 5 0x3023201cc1378001004219b427886c7000a007420d80b911ee229c4808725001215942d384a701322a2434f88ed0bae174467c85ef0b9235443d9886d10de21dc5108a2f1096314c7458acf000e32ac0e9804d08aa03a404a801e800b000423e8005001a34b4285856f1b8600940148593005e002a002c00108fa0014006c0211cee02e4481400980021c943f386a911262064677400780021b1c515889900f20bac38b40058a1615bc01481228003000c00b801100361c8400280170e42155c08c803b000200446f780090b523a2c00388910426208400a844b19e1001e1e580fc8003005c008801b00061c8400080059a4a171c02084a30d12003a000c003000209bc08c8005000e00242d380b911f600ac47640098022009a003c00300020024006801704de004439084d90266004c02983350aae046400e85a70e4a001c109802d006a0edc5c68e631172222c44a88a711021f8c44c884b1952306c0d18469006d004e00b872100360fe435a8d230a960102003c01702321c9413785a70e42155c00280150032112c34d873f1122208467880e311f623b42788677000d0036001826f0022009c08c4007802e1c842ab80110036005400c8039001a112c34d8471002612340298807145e286a000c003000200c41374001802e004400d872100463494020803909460004003846a8063000c08c8031000602e4478809908f500c60088726805719dc0424013867e0fe40a881088023004403980028023000c08c8003007a1c9400b826f0036004435583c915fe222c6e182cf11321dfc48140118006004401e88f1006211ea008c01700360b3c39081190072171c020802b095a1a24000801100661b4c009403d8006046415f80028063005c01882cf0071000e00480028057006c2fd85c704c21a4409e400180560002004c009000100ee11580008073029c0004035846e0002018c225000100b611780008047238c000401b897a000200cc67d0001005e32f8000802b011c000401393920002008cc070001003e69e8000801b1a2c000400b8a7e0002003c235000100160088001800a002c4db8001007201cc47b8031003500160038005001a006400a800e800f001c005800d003a001400c800f044219cc00088d3004600e400987250b5a0f2c745837f1be610241568b871116240438e86fd0c2a185c10e89d301ca036402980170dea14240ac878e801b00340028023005a00561108001002600141e58338801b000401c8023001a01cc002802d0442004c00c803511f61a8c39285ad0796005438e884501aa3a9401d8902806b008c018c37f005b)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H3 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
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
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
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
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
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
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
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
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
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
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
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
  intro h26 h28 h56 h58 h62 h64 h90 h100 h122 h123 h124 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478545 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3645,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z840 65),Z4140,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1584,(R Z2459 u64 64)⟩,⟨⟨(R u71 Z320 71),Z3840,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1002,Z1820,(R (R Z2696 u100 100) u120 120)⟩,⟨⟨(R Z492 u90 90),Z3951,(R Z492 u90 90),(R Z492 u90 90)⟩,(R u71 Z1175 71),(R u57 Z2070 57),(R u57 Z2928 57)⟩,⟨⟨Z685,Z4051,Z685,Z685⟩,(R (R u28 Z1419 28) u60 60),(R Z2271 u100 100),Z3337⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3710,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u26 Z879 26),(R u28 Z1612 28),(R u121 Z2519 121)⟩,⟨⟨(R u7 Z343 7),Z3884,(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z1049 u5 5),(R u101 Z1891 101),(R u62 Z2758 62)⟩,⟨⟨Z538,Z3971,Z538,Z538⟩,Z1219,(R Z2141 u58 58),(R u124 (R (R (R Z3102 u92 92) u122 122) u123 123) 124)⟩,⟨⟨(R u7 Z719 7),Z4070,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1495,(R u62 Z2335 62),Z3436⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3757,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z917,(R u37 (R u1 Z1678 1) 37),Z2583⟩,⟨⟨(R u1 Z405 1),Z3910,(R u1 Z405 1),(R u1 Z405 1)⟩,Z1104,Z1931,(R u56 Z2807 56)⟩,⟨⟨Z579,Z3991,Z579,Z579⟩,(R u121 Z1276 121),Z2191,(R (R u62 (R Z3180 u58 58) 62) u64 64)⟩,⟨⟨Z762,Z4090,Z762,Z762⟩,(R u62 (R u26 Z1513 26) 62),Z2370,Z3519⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3787,(R Z190 u100 100),(R Z190 u100 100)⟩,Z961,Z1755,(R Z2645 u123 123)⟩,⟨⟨Z455,Z3928,Z455,Z455⟩,(R u7 Z1137 7),(R u101 (R u71 Z1988 71) 101),(R u56 Z2863 56)⟩,⟨⟨Z626,Z4012,Z626,Z626⟩,Z1378,Z2230,(R Z3263 u123 123)⟩,⟨⟨Z795,Z4115,Z795,Z795⟩,Z1556,Z2409,Z3583⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3654,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z849 65),Z4147,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1591,(R u128 Z2467 128)⟩,⟨⟨(R u71 Z328 71),Z3868,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1015,Z1831,(R u101 Z2729 101)⟩,⟨⟨Z503,Z3955,Z503,Z503⟩,(R u56 Z1189 56),Z2086,(R u121 Z2941 121)⟩,⟨⟨Z698,Z4055,Z698,Z698⟩,Z1470,(R u101 Z2304 101),Z3372⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3716,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u26 Z884 26),(R Z1630 u64 64),(R u121 Z2532 121)⟩,⟨⟨(R u71 Z363 71),Z3896,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1056,(R u101 Z1898 101),(R u62 (R u56 Z2767 56) 62)⟩,⟨⟨Z546,Z3975,Z546,Z546⟩,(R Z1230 u120 120),Z2148,(R u62 (R u57 Z3111 57) 62)⟩,⟨⟨(R u7 Z725 7),Z4074,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1499,Z2342,Z3446⟩⟩,⟨⟨⟨Z141,Z3761,Z141,Z141⟩,Z935,(R u101 (R u65 Z1704 65) 101),(R Z2592 u122 122)⟩,⟨⟨(R u65 Z422 65),(R Z3915 u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,Z1112,(R u101 Z1936 101),(R u56 Z2813 56)⟩,⟨⟨Z590,Z3998,Z590,Z590⟩,(R u28 (R u26 Z1290 26) 28),Z2200,(R (R u62 (R Z3184 u58 58) 62) u64 64)⟩,⟨⟨Z773,Z4094,Z773,Z773⟩,(R u62 (R u26 Z1518 26) 62),(R Z2379 u126 126),Z3530⟩⟩,⟨⟨⟨Z284,Z3820,Z284,Z284⟩,Z968,(R Z1759 u100 100),Z2650⟩,⟨⟨(R u26 Z460 26),Z3938,(R u26 Z460 26),(R u26 Z460 26)⟩,(R u7 Z1145 7),Z2011,(R (R u56 Z2881 56) u64 64)⟩,⟨⟨Z637,Z4036,Z637,Z637⟩,(R Z1388 u92 92),Z2238,(R u128 (R (R Z3314 u120 120) u126 126) 128)⟩,⟨⟨Z799,Z4119,Z799,Z799⟩,Z1563,Z2432,Z3609⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3663,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z859,Z4157,Z859,Z859⟩,Z1597,Z2488⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3876,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R Z1020 u92 92),Z1841,(R u101 Z2740 101)⟩,⟨⟨Z520,Z3963,Z520,Z520⟩,(R u56 Z1198 56),(R u121 Z2102 121),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z702,Z4059,Z702,Z702⟩,Z1479,(R u101 Z2313 101),Z3384⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3727,(R u65 Z70 65),(R u65 Z70 65)⟩,Z902,(R u128 Z1647 128),(R Z2562 u58 58)⟩,⟨⟨(R u71 Z368 71),Z3900,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1067,Z1905,Z2772⟩,⟨⟨(R u28 Z558 28),Z3983,(R u28 Z558 28),(R u28 Z558 28)⟩,Z1235,Z2161,(R u57 Z3118 57)⟩,⟨⟨(R u71 Z745 71),Z4082,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u62 Z1504 62),(R u62 Z2348 62),Z3469⟩⟩,⟨⟨⟨Z160,Z3775,Z160,Z160⟩,Z945,Z1725,Z2616⟩,⟨⟨(R u65 Z431 65),Z3920,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1123,(R u101 Z1940 101),Z2847⟩,⟨⟨(R Z597 u92 92),Z4003,(R Z597 u92 92),(R Z597 u92 92)⟩,(R u28 (R u26 Z1299 26) 28),(R Z2220 u123 123),(R Z3233 u64 64)⟩,⟨⟨Z778,(R Z4104 u100 100),Z778,Z778⟩,Z1529,Z2385,Z3546⟩⟩,⟨⟨⟨Z290,Z3828,Z290,Z290⟩,(R u28 Z978 28),Z1765,(R u56 Z2659 56)⟩,⟨⟨Z477,Z3943,Z477,Z477⟩,(R u71 Z1161 71),(R u56 Z2028 56),(R u57 Z2919 57)⟩,⟨⟨Z652,Z4040,Z652,Z652⟩,(R (R Z1392 u92 92) u123 123),Z2253,Z3322⟩,⟨⟨Z803,Z4123,Z803,Z803⟩,Z1571,Z2436,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3675,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u26 Z873 26),Z1605,(R u57 Z2499 57)⟩,⟨⟨(R u7 Z339 7),Z3880,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1028,(R u37 Z1875 37),Z2748⟩,⟨⟨Z526,Z3967,Z526,Z526⟩,Z1203,Z2126,(R u57 Z3013 57)⟩,⟨⟨(R u7 Z710 7),Z4066,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1489,Z2325,Z3390⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3750,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z912 u90 90),Z1659,(R Z2567 u58 58)⟩,⟨⟨Z387,Z3906,Z387,Z387⟩,Z1076,(R u37 Z1911 37),(R (R Z2801 u120 120) u126 126)⟩,⟨⟨Z573,(R Z3987 u100 100),Z573,Z573⟩,(R u57 (R u26 Z1245 26) 57),(R Z2168 u122 122),(R u121 Z3149 121)⟩,⟨⟨(R u71 Z751 71),Z4086,(R u71 Z751 71),(R u71 Z751 71)⟩,(R u62 Z1509 62),Z2359,Z3501⟩⟩,⟨⟨⟨Z179,Z3782,Z179,Z179⟩,Z952,Z1729,Z2630⟩,⟨⟨(R u26 Z446 26),Z3924,(R u26 Z446 26),(R u26 Z446 26)⟩,Z1127,(R u37 (R u7 Z1962 7) 37),(R Z2856 u120 120)⟩,⟨⟨Z605,Z4008,Z605,Z605⟩,Z1341,Z2224,(R u128 Z3239 128)⟩,⟨⟨Z787,(R Z4108 u100 100),Z787,Z787⟩,(R (R Z1549 u90 90) u126 126),Z2394,Z3569⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3832,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u28 Z987 28),Z1791,(R u124 Z2675 124)⟩,⟨⟨(R Z487 u90 90),Z3947,(R Z487 u90 90),(R Z487 u90 90)⟩,(R u71 Z1169 71),Z2052,(R u57 Z2924 57)⟩,⟨⟨Z679,Z4044,Z679,Z679⟩,(R u28 (R u26 Z1397 26) 28),(R u124 Z2261 124),Z3328⟩,⟨⟨(R u1 Z814 1),Z4133,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1580,Z2444,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3651,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z843 65),Z4141,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1585,(R Z2460 u64 64)⟩,⟨⟨(R u71 Z321 71),Z3854,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1003,Z1821,Z2700⟩,⟨⟨Z493,Z3952,Z493,Z493⟩,Z1177,(R u57 Z2074 57),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z687,Z4052,Z687,Z687⟩,Z1447,(R u37 Z2285 37),Z3339⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3712,(R u65 Z63 65),(R u65 Z63 65)⟩,Z880,Z1614,(R u121 Z2523 121)⟩,⟨⟨(R u7 Z344 7),Z3885,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1050,(R u101 Z1892 101),(R u62 (R u56 Z2764 56) 62)⟩,⟨⟨Z540,Z3972,Z540,Z540⟩,Z1220,(R Z2142 u58 58),Z3105⟩,⟨⟨(R u7 Z720 7),Z4071,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1496,(R u62 Z2339 62),Z3439⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3758,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z921,(R u101 (R u65 Z1692 65) 101),(R Z2588 u122 122)⟩,⟨⟨(R u65 Z415 65),Z3912,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1105,(R u101 Z1932 101),(R u56 Z2808 56)⟩,⟨⟨Z581,Z3992,Z581,Z581⟩,(R u121 Z1277 121),Z2193,(R (R u62 (R Z3181 u58 58) 62) u64 64)⟩,⟨⟨Z765,Z4091,Z765,Z765⟩,Z1514,Z2373,Z3521⟩⟩,⟨⟨⟨(R Z191 u100 100),Z3789,(R Z191 u100 100),(R Z191 u100 100)⟩,Z964,Z1756,(R Z2646 u123 123)⟩,⟨⟨(R u26 Z456 26),Z3929,(R u26 Z456 26),(R u26 Z456 26)⟩,(R u7 Z1139 7),(R u101 (R u71 Z1997 71) 101),(R u56 Z2869 56)⟩,⟨⟨Z628,Z4016,Z628,Z628⟩,Z1379,Z2232,(R u128 (R u124 Z3296 124) 128)⟩,⟨⟨Z796,Z4116,Z796,Z796⟩,Z1557,Z2415,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3656,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z851 65),Z4148,(R u65 Z851 65),(R u65 Z851 65)⟩,Z1592,(R u128 Z2471 128)⟩,⟨⟨(R u71 Z330 71),Z3873,(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1017 u92 92),Z1834,(R u101 Z2732 101)⟩,⟨⟨Z512,Z3959,Z512,Z512⟩,(R u56 Z1191 56),(R u121 Z2093 121),(R u121 Z2942 121)⟩,⟨⟨Z699,Z4056,Z699,Z699⟩,Z1471,(R u101 Z2307 101),Z3375⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3718,(R u65 Z67 65),(R u65 Z67 65)⟩,Z891,(R u128 Z1636 128),Z2537⟩,⟨⟨(R u71 Z365 71),Z3897,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1058,(R u101 Z1899 101),(R u62 (R u56 Z2768 56) 62)⟩,⟨⟨Z551,Z3979,Z551,Z551⟩,(R Z1232 u120 120),Z2152,(R u62 (R u57 Z3112 57) 62)⟩,⟨⟨(R u71 Z736 71),Z4078,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1500,(R u62 Z2343 62),Z3447⟩⟩,⟨⟨⟨Z156,Z3762,Z156,Z156⟩,Z938,Z1712,(R Z2593 u122 122)⟩,⟨⟨(R u65 Z424 65),(R Z3916 u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1115,(R u101 Z1937 101),(R u56 Z2815 56)⟩,⟨⟨(R Z593 u92 92),Z4000,(R Z593 u92 92),(R Z593 u92 92)⟩,(R u28 (R u26 Z1291 26) 28),Z2205,Z3211⟩,⟨⟨Z774,Z4101,Z774,Z774⟩,(R u62 (R u26 Z1519 26) 62),(R Z2381 u126 126),Z3531⟩⟩,⟨⟨⟨Z285,Z3823,Z285,Z285⟩,Z969,(R Z1760 u100 100),Z2651⟩,⟨⟨Z467,Z3939,Z467,Z467⟩,(R u7 Z1146 7),Z2022,(R (R u56 Z2883 56) u64 64)⟩,⟨⟨(R Z647 u69 69),Z4037,(R Z647 u69 69),(R Z647 u69 69)⟩,(R (R Z1389 u92 92) u123 123),Z2241,Z3317⟩,⟨⟨Z800,Z4120,Z800,Z800⟩,Z1566,Z2433,Z3610⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3665,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z864,Z4161,Z864,Z864⟩,Z1598,(R u57 Z2490 57)⟩,⟨⟨Z334,Z3877,Z334,Z334⟩,(R Z1021 u92 92),Z1842,(R u101 Z2742 101)⟩,⟨⟨Z522,Z3964,Z522,Z522⟩,(R u56 Z1200 56),(R u121 Z2106 121),(R u57 Z3010 57)⟩,⟨⟨Z703,Z4060,Z703,Z703⟩,Z1482,(R u101 Z2316 101),Z3385⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3733,(R u65 Z71 65),(R u65 Z71 65)⟩,Z903,(R u128 Z1648 128),(R Z2563 u58 58)⟩,⟨⟨(R u71 Z369 71),Z3901,(R u71 Z369 71),(R u71 Z369 71)⟩,(R Z1072 u69 69),(R u37 Z1906 37),Z2786⟩,⟨⟨(R u28 Z560 28),Z3984,(R u28 Z560 28),(R u28 Z560 28)⟩,(R u57 (R u26 Z1239 26) 57),(R Z2164 u122 122),(R u121 Z3142 121)⟩,⟨⟨(R u71 Z746 71),Z4083,(R u71 Z746 71),(R u71 Z746 71)⟩,(R u26 Z1505 26),(R u62 Z2349 62),Z3470⟩⟩,⟨⟨⟨Z161,Z3776,Z161,Z161⟩,Z947,Z1726,Z2618⟩,⟨⟨Z436,Z3921,Z436,Z436⟩,Z1124,(R u101 Z1941 101),Z2850⟩,⟨⟨(R Z598 u92 92),Z4004,(R Z598 u92 92),(R Z598 u92 92)⟩,(R u28 (R u26 Z1300 26) 28),(R Z2221 u123 123),(R Z3234 u64 64)⟩,⟨⟨Z779,(R Z4105 u100 100),Z779,Z779⟩,Z1534,Z2388,Z3563⟩⟩,⟨⟨⟨Z291,Z3829,Z291,Z291⟩,(R u28 Z981 28),Z1773,(R u56 Z2660 56)⟩,⟨⟨Z479,Z3944,Z479,Z479⟩,(R u71 Z1163 71),Z2029,(R u57 Z2920 57)⟩,⟨⟨Z675,Z4041,Z675,Z675⟩,(R Z1393 u123 123),(R u124 Z2255 124),Z3324⟩,⟨⟨Z808,Z4130,Z808,Z808⟩,Z1572,Z2437,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3703,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u26 Z875 26),Z1606,(R u57 Z2503 57)⟩,⟨⟨(R u7 Z340 7),Z3881,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1034,(R u37 (R Z1888 u5 5) 37),Z2753⟩,⟨⟨Z529,(R Z3968 u100 100),Z529,Z529⟩,Z1209,Z2130,(R u57 Z3014 57)⟩,⟨⟨(R u7 Z713 7),(R Z4067 u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,Z1490,Z2329,Z3424⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3752,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z914 u90 90),(R u37 (R u1 Z1666 1) 37),Z2570⟩,⟨⟨(R u1 Z389 1),Z3907,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1098,(R u37 Z1912 37),(R (R Z2803 u120 120) u126 126)⟩,⟨⟨Z574,Z3988,Z574,Z574⟩,(R u57 Z1253 57),(R Z2169 u122 122),(R u121 Z3150 121)⟩,⟨⟨Z754,Z4087,Z754,Z754⟩,(R u62 Z1510 62),Z2362,Z3505⟩⟩,⟨⟨⟨Z181,Z3783,Z181,Z181⟩,Z954,Z1732,(R Z2641 u123 123)⟩,⟨⟨(R u26 Z450 26),Z3925,(R u26 Z450 26),(R u26 Z450 26)⟩,Z1128,(R u37 (R u7 Z1971 7) 37),(R Z2857 u120 120)⟩,⟨⟨Z609,Z4009,Z609,Z609⟩,(R u28 Z1346 28),Z2225,(R u128 Z3241 128)⟩,⟨⟨Z788,(R Z4109 u100 100),Z788,Z788⟩,(R (R Z1552 u90 90) u126 126),Z2401,Z3570⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3833,(R u7 Z305 7),(R u7 Z305 7)⟩,Z993,(R Z1813 u100 100),Z2677⟩,⟨⟨(R Z489 u90 90),(R Z3948 u100 100),(R Z489 u90 90),(R Z489 u90 90)⟩,(R u71 Z1171 71),(R (R Z2058 u100 100) u120 120),(R u57 Z2925 57)⟩,⟨⟨Z680,Z4045,Z680,Z680⟩,(R u28 (R u26 Z1405 26) 28),Z2262,Z3331⟩,⟨⟨(R u1 Z823 1),Z4134,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1581,Z2450,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3652,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z845 65),Z4142,(R u65 Z845 65),(R u65 Z845 65)⟩,Z1586,(R Z2461 u64 64)⟩,⟨⟨(R u71 Z322 71),Z3861,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1006,Z1822,(R u37 Z2710 37)⟩,⟨⟨Z497,Z3953,Z497,Z497⟩,Z1182,(R u57 Z2076 57),(R u121 Z2939 121)⟩,⟨⟨Z694,(R Z4053 u100 100),Z694,Z694⟩,Z1468,(R u37 Z2291 37),Z3351⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3713,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u26 Z881 26),(R u28 Z1617 28),(R u121 Z2525 121)⟩,⟨⟨(R u71 Z361 71),Z3886,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1051,(R u101 Z1895 101),(R u56 Z2765 56)⟩,⟨⟨Z541,Z3973,Z541,Z541⟩,Z1222,(R Z2143 u58 58),(R u62 (R u57 Z3106 57) 62)⟩,⟨⟨(R u7 Z722 7),Z4072,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1497,Z2340,Z3443⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3759,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z924,(R u101 (R u65 Z1698 65) 101),(R Z2589 u122 122)⟩,⟨⟨(R u65 Z418 65),Z3913,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1107,(R u101 Z1933 101),(R u56 Z2810 56)⟩,⟨⟨Z583,Z3993,Z583,Z583⟩,(R u121 Z1279 121),Z2194,(R (R u62 Z3182 62) u64 64)⟩,⟨⟨Z768,Z4092,Z768,Z768⟩,(R u62 Z1515 62),(R Z2376 u126 126),Z3524⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3791,(R Z269 u5 5),(R Z269 u5 5)⟩,Z966,Z1757,Z2647⟩,⟨⟨(R u26 Z457 26),Z3930,(R u26 Z457 26),(R u26 Z457 26)⟩,(R u7 Z1141 7),(R u101 (R u71 Z1999 71) 101),(R u56 Z2875 56)⟩,⟨⟨Z631,Z4034,Z631,Z631⟩,Z1381,Z2234,(R u128 (R u124 Z3297 124) 128)⟩,⟨⟨Z797,Z4117,Z797,Z797⟩,Z1560,Z2420,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3658,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z853 65),Z4152,(R u65 Z853 65),(R u65 Z853 65)⟩,Z1594,(R u128 Z2473 128)⟩,⟨⟨(R u71 Z331 71),Z3874,(R u71 Z331 71),(R u71 Z331 71)⟩,(R Z1018 u92 92),Z1839,(R u101 Z2734 101)⟩,⟨⟨Z514,Z3960,Z514,Z514⟩,(R u56 Z1195 56),(R u121 Z2096 121),(R u121 Z2943 121)⟩,⟨⟨Z700,Z4057,Z700,Z700⟩,Z1472,(R u101 Z2310 101),Z3378⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3719,(R u65 Z68 65),(R u65 Z68 65)⟩,Z894,(R u128 Z1641 128),Z2541⟩,⟨⟨(R u71 Z366 71),Z3898,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1060,(R u101 Z1901 101),(R u62 Z2770 62)⟩,⟨⟨(R u28 Z554 28),Z3980,(R u28 Z554 28),(R u28 Z554 28)⟩,(R Z1233 u120 120),Z2154,(R u57 Z3116 57)⟩,⟨⟨(R u71 Z739 71),(R Z4079 u100 100),(R u71 Z739 71),(R u71 Z739 71)⟩,(R u26 Z1501 26),(R u62 Z2345 62),Z3449⟩⟩,⟨⟨⟨Z157,Z3763,Z157,Z157⟩,Z940,Z1723,Z2594⟩,⟨⟨(R u65 Z427 65),Z3918,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1117,(R u101 Z1938 101),Z2832⟩,⟨⟨(R Z595 u92 92),Z4001,(R Z595 u92 92),(R Z595 u92 92)⟩,(R u26 Z1294 26),(R Z2217 u123 123),Z3231⟩,⟨⟨Z776,Z4102,Z776,Z776⟩,(R u62 Z1520 62),Z2382,Z3534⟩⟩,⟨⟨⟨Z287,Z3826,Z287,Z287⟩,Z970,(R Z1761 u100 100),(R u56 Z2653 56)⟩,⟨⟨Z470,Z3940,Z470,Z470⟩,(R u7 Z1148 7),(R u56 Z2023 56),(R (R u56 Z2884 56) u64 64)⟩,⟨⟨(R Z649 u69 69),(R Z4038 u100 100),(R Z649 u69 69),(R Z649 u69 69)⟩,(R (R Z1390 u92 92) u123 123),(R Z2246 u60 60),Z3319⟩,⟨⟨Z801,Z4121,Z801,Z801⟩,Z1568,Z2434,Z3611⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3666,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u26 Z866 26),Z1603,(R u57 Z2493 57)⟩,⟨⟨(R u7 Z336 7),Z3878,(R u7 Z336 7),(R u7 Z336 7)⟩,(R Z1022 u92 92),Z1843,(R u101 Z2745 101)⟩,⟨⟨Z523,Z3965,Z523,Z523⟩,(R u56 Z1201 56),Z2112,(R u57 Z3011 57)⟩,⟨⟨Z704,Z4064,Z704,Z704⟩,Z1485,(R u101 Z2317 101),Z3386⟩⟩,⟨⟨⟨Z87,Z3739,Z87,Z87⟩,Z906,(R u128 Z1652 128),(R Z2565 u58 58)⟩,⟨⟨(R u71 Z370 71),Z3902,(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z1074 u69 69),(R u37 Z1908 37),Z2798⟩,⟨⟨(R u28 Z563 28),Z3985,(R u28 Z563 28),(R u28 Z563 28)⟩,(R u57 (R u26 Z1242 26) 57),(R Z2166 u122 122),(R u121 Z3143 121)⟩,⟨⟨(R u71 Z748 71),Z4084,(R u71 Z748 71),(R u71 Z748 71)⟩,(R u26 Z1506 26),Z2351,Z3479⟩⟩,⟨⟨⟨Z162,Z3778,Z162,Z162⟩,Z948,Z1727,Z2619⟩,⟨⟨Z440,Z3922,Z440,Z440⟩,Z1125,Z1957,(R Z2853 u120 120)⟩,⟨⟨Z599,(R Z4005 u100 100),Z599,Z599⟩,(R u28 (R u26 Z1302 26) 28),(R Z2222 u123 123),(R Z3235 u64 64)⟩,⟨⟨Z780,(R Z4106 u100 100),Z780,Z780⟩,Z1540,Z2389,Z3566⟩⟩,⟨⟨⟨Z293,Z3830,Z293,Z293⟩,Z982,Z1787,Z2663⟩,⟨⟨Z481,Z3945,Z481,Z481⟩,(R u71 Z1165 71),(R u56 Z2030 56),(R u57 Z2921 57)⟩,⟨⟨Z677,Z4042,Z677,Z677⟩,(R u28 (R u26 Z1395 26) 28),Z2256,Z3325⟩,⟨⟨Z809,Z4131,Z809,Z809⟩,Z1574,Z2439,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3707,(R u1 Z45 1),(R u1 Z45 1)⟩,Z877,(R u28 Z1607 28),Z2511⟩,⟨⟨(R u7 Z341 7),Z3882,(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z1046 u5 5),(R u101 Z1889 101),(R u56 Z2754 56)⟩,⟨⟨Z531,Z3969,Z531,Z531⟩,Z1210,(R Z2138 u58 58),(R u57 Z3015 57)⟩,⟨⟨(R u7 Z714 7),Z4068,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1493,Z2330,Z3425⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3754,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z915 u90 90),(R u37 (R u1 Z1672 1) 37),Z2577⟩,⟨⟨(R u1 Z392 1),Z3908,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1102,(R u37 Z1913 37),(R (R Z2805 u120 120) u126 126)⟩,⟨⟨Z576,Z3989,Z576,Z576⟩,(R u57 Z1254 57),Z2170,(R Z3155 u126 126)⟩,⟨⟨Z758,Z4088,Z758,Z758⟩,(R u26 Z1511 26),Z2366,Z3506⟩⟩,⟨⟨⟨Z184,Z3784,Z184,Z184⟩,Z956,Z1734,(R Z2642 u123 123)⟩,⟨⟨(R u26 Z452 26),Z3926,(R u26 Z452 26),(R u26 Z452 26)⟩,Z1129,(R u37 (R u7 Z1973 7) 37),(R u56 Z2860 56)⟩,⟨⟨(R Z621 u5 5),Z4010,(R Z621 u5 5),(R Z621 u5 5)⟩,(R u28 Z1347 28),Z2227,(R u128 Z3246 128)⟩,⟨⟨Z790,(R Z4113 u100 100),Z790,Z790⟩,Z1553,Z2406,Z3572⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3835,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z999,(R Z1814 u100 100),(R u124 Z2682 124)⟩,⟨⟨(R Z490 u90 90),Z3949,(R Z490 u90 90),(R Z490 u90 90)⟩,(R u71 Z1172 71),Z2064,(R u57 Z2926 57)⟩,⟨⟨Z682,Z4049,Z682,Z682⟩,(R u28 (R u26 Z1406 26) 28),(R u124 Z2265 124),Z3333⟩,⟨⟨(R u1 Z830 1),Z4135,(R u1 Z830 1),(R u1 Z830 1)⟩,Z1582,(R Z2456 u64 64),Z3641⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3653,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z847 65),Z4146,(R u65 Z847 65),(R u65 Z847 65)⟩,Z1590,(R u128 Z2464 128)⟩,⟨⟨(R u71 Z327 71),Z3866,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1012,Z1829,(R u37 Z2716 37)⟩,⟨⟨Z500,Z3954,Z500,Z500⟩,(R u56 Z1186 56),(R u57 Z2080 57),(R u121 Z2940 121)⟩,⟨⟨Z697,Z4054,Z697,Z697⟩,Z1469,Z2299,Z3353⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3715,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u26 Z882 26),(R u28 Z1623 28),(R u121 Z2529 121)⟩,⟨⟨(R u71 Z362 71),Z3895,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1054,(R u101 Z1896 101),(R u56 Z2766 56)⟩,⟨⟨Z545,Z3974,Z545,Z545⟩,Z1225,Z2145,(R u62 (R u57 Z3110 57) 62)⟩,⟨⟨(R u7 Z723 7),Z4073,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1498,(R u62 Z2341 62),Z3445⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3760,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z926,(R u101 (R u65 Z1703 65) 101),(R Z2591 u122 122)⟩,⟨⟨(R u65 Z421 65),Z3914,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1109,(R u101 Z1934 101),(R u56 Z2811 56)⟩,⟨⟨Z587,Z3994,Z587,Z587⟩,(R u121 Z1280 121),Z2195,(R u62 (R Z3183 u58 58) 62)⟩,⟨⟨Z771,Z4093,Z771,Z771⟩,(R u62 Z1516 62),(R Z2378 u126 126),Z3525⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3792,(R Z270 u5 5),(R Z270 u5 5)⟩,Z967,Z1758,(R u56 Z2648 56)⟩,⟨⟨(R u26 Z459 26),Z3937,(R u26 Z459 26),(R u26 Z459 26)⟩,(R u7 Z1143 7),(R u101 (R u71 Z2000 71) 101),(R (R u56 Z2880 56) u64 64)⟩,⟨⟨Z635,Z4035,Z635,Z635⟩,Z1384,Z2236,(R u128 (R u124 Z3309 124) 128)⟩,⟨⟨Z798,Z4118,Z798,Z798⟩,Z1562,Z2430,Z3608⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3661,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z856 65),Z4153,(R u65 Z856 65),(R u65 Z856 65)⟩,Z1595,Z2483⟩,⟨⟨(R u71 Z332 71),Z3875,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1019,Z1840,(R u101 Z2738 101)⟩,⟨⟨Z519,Z3961,Z519,Z519⟩,(R u56 Z1197 56),(R u121 Z2100 121),(R u121 Z2944 121)⟩,⟨⟨Z701,Z4058,Z701,Z701⟩,Z1474,(R u101 Z2311 101),Z3382⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3722,(R u65 Z69 65),(R u65 Z69 65)⟩,Z897,(R u128 Z1642 128),Z2560⟩,⟨⟨(R u71 Z367 71),Z3899,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1064,(R u101 (R Z1904 u69 69) 101),(R u62 Z2771 62)⟩,⟨⟨Z557,Z3982,Z557,Z557⟩,(R Z1234 u120 120),Z2158,(R u57 Z3117 57)⟩,⟨⟨(R u71 Z742 71),(R Z4080 u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,Z1502,(R u62 Z2346 62),Z3458⟩⟩,⟨⟨⟨Z159,Z3769,Z159,Z159⟩,Z944,Z1724,Z2615⟩,⟨⟨(R u65 Z428 65),Z3919,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1121,(R u101 Z1939 101),Z2843⟩,⟨⟨(R Z596 u92 92),Z4002,(R Z596 u92 92),(R Z596 u92 92)⟩,(R u26 Z1296 26),(R Z2219 u123 123),(R Z3232 u64 64)⟩,⟨⟨Z777,(R Z4103 u100 100),Z777,Z777⟩,Z1528,Z2383,Z3545⟩⟩,⟨⟨⟨Z289,Z3827,Z289,Z289⟩,(R u28 Z975 28),(R Z1762 u100 100),(R u56 Z2654 56)⟩,⟨⟨Z473,Z3941,Z473,Z473⟩,(R u7 Z1149 7),(R u56 Z2025 56),(R (R u56 Z2885 56) u64 64)⟩,⟨⟨(R Z651 u69 69),Z4039,(R Z651 u69 69),(R Z651 u69 69)⟩,(R (R Z1391 u92 92) u123 123),(R u124 Z2252 124),Z3321⟩,⟨⟨Z802,Z4122,Z802,Z802⟩,Z1569,Z2435,Z3612⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3670,(R u1 Z39 1),(R u1 Z39 1)⟩,Z868,Z1604,(R u57 Z2497 57)⟩,⟨⟨(R u7 Z338 7),Z3879,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1023,Z1844,(R u101 Z2746 101)⟩,⟨⟨Z525,Z3966,Z525,Z525⟩,(R u56 Z1202 56),Z2117,(R u57 Z3012 57)⟩,⟨⟨Z705,Z4065,Z705,Z705⟩,Z1487,(R u101 Z2320 101),Z3388⟩⟩,⟨⟨⟨Z88,Z3746,Z88,Z88⟩,Z909,(R Z1653 u92 92),(R Z2566 u58 58)⟩,⟨⟨Z386,Z3905,Z386,Z386⟩,(R Z1075 u69 69),(R u37 Z1910 37),(R (R Z2800 u120 120) u126 126)⟩,⟨⟨Z568,Z3986,Z568,Z568⟩,(R u57 (R u26 Z1244 26) 57),(R Z2167 u122 122),(R u121 Z3144 121)⟩,⟨⟨(R u71 Z749 71),Z4085,(R u71 Z749 71),(R u71 Z749 71)⟩,(R u62 (R u26 Z1507 26) 62),Z2356,Z3500⟩⟩,⟨⟨⟨Z178,Z3780,Z178,Z178⟩,Z950,Z1728,Z2623⟩,⟨⟨Z444,Z3923,Z444,Z444⟩,Z1126,Z1958,(R Z2855 u120 120)⟩,⟨⟨Z602,Z4007,Z602,Z602⟩,(R (R u26 Z1313 26) u58 58),Z2223,(R Z3236 u64 64)⟩,⟨⟨Z785,(R Z4107 u100 100),Z785,Z785⟩,(R (R Z1548 u90 90) u126 126),Z2392,Z3568⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3831,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u28 Z984 28),Z1788,(R u56 Z2666 56)⟩,⟨⟨Z484,Z3946,Z484,Z484⟩,(R u71 Z1167 71),(R u56 Z2031 56),(R u57 Z2923 57)⟩,⟨⟨Z678,Z4043,Z678,Z678⟩,(R u28 (R u26 Z1396 26) 28),(R u124 Z2259 124),Z3327⟩,⟨⟨Z811,Z4132,Z811,Z811⟩,Z1578,Z2440,Z3620⟩⟩⟩,⟨⟨⟨⟨Z61,Z3708,Z61,Z61⟩,(R u26 Z878 26),(R u28 Z1611 28),(R u121 Z2516 121)⟩,⟨⟨(R u7 Z342 7),Z3883,(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z1047 u5 5),(R u101 Z1890 101),(R u62 (R u56 Z2755 56) 62)⟩,⟨⟨Z535,Z3970,Z535,Z535⟩,Z1213,(R Z2140 u58 58),(R u128 (R u124 Z3095 124) 128)⟩,⟨⟨(R u7 Z716 7),Z4069,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1494,(R u62 Z2332 62),Z3430⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3756,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z916 u90 90),(R u37 (R u1 Z1677 1) 37),Z2580⟩,⟨⟨(R u1 Z398 1),Z3909,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1103,(R u37 Z1914 37),Z2806⟩,⟨⟨Z577,Z3990,Z577,Z577⟩,(R u121 Z1274 121),Z2175,(R (R u62 (R Z3179 u58 58) 62) u64 64)⟩,⟨⟨Z759,Z4089,Z759,Z759⟩,(R u26 Z1512 26),Z2368,Z3509⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3786,(R Z189 u100 100),(R Z189 u100 100)⟩,Z958,Z1737,(R Z2644 u123 123)⟩,⟨⟨Z453,Z3927,Z453,Z453⟩,(R u7 Z1135 7),(R u37 (R u7 Z1974 7) 37),(R u56 Z2862 56)⟩,⟨⟨(R Z625 u5 5),Z4011,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1367,Z2228,(R u128 Z3247 128)⟩,⟨⟨Z791,Z4114,Z791,Z791⟩,Z1554,Z2408,Z3582⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3837,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1000,Z1819,(R u124 Z2688 124)⟩,⟨⟨(R Z491 u90 90),Z3950,(R Z491 u90 90),(R Z491 u90 90)⟩,(R u71 Z1174 71),(R u57 Z2067 57),(R u57 Z2927 57)⟩,⟨⟨Z684,Z4050,Z684,Z684⟩,(R u28 (R u26 Z1408 26) 28),(R u124 Z2268 124),Z3336⟩,⟨⟨Z833,Z4139,Z833,Z833⟩,Z1583,(R Z2458 u64 64),Z3644⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478545 ok2478545)
