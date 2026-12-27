import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2296178 : Store4 := (node (node (node (node (node (lf 286739) (lf 30239321546787) (lf 6107603027) (lf 3522881)) (node (lf 10805715085) (lf 7449468971) (lf 12913153249393756520478) (lf 3260783)) (node (lf 118209782161559) (lf 103366241058964) (lf 7584210991) (lf 118209782161559)) (node (lf 53328528777241) (lf 105565935550622) (lf 3375377) (lf 53328528777241))) (node (node (lf 10000375941) (lf 127005875364007) (lf 990910679573102740) (lf 3211601)) (node (lf 46730922074131) (lf 35737416622125) (lf 9445746397715736690848) (lf 3449251)) (node (lf 119307280490633) (lf 12282282134) (lf 9445818464107210014928) (lf 119307280490633)) (node (lf 106113677893785) (lf 1153027620231151792) (lf 3326235) (lf 106113677893785))) (node (node (lf 11342651529) (lf 97318121824393) (lf 119311441764505) (lf 3539287)) (node (lf 99516071190675) (lf 106114751783085) (lf 1612345298024710182) (lf 1277980)) (node (lf 15944730714125) (lf 35738221912093) (lf 210014103650366) (lf 15944730714125)) (node (lf 2885984291) (lf 14564335815) (lf 3522857) (lf 2885984291))) (node (node (lf 385055) (lf 90671650296583557193433100) (lf 53332555767837) (lf 3375461)) (node (lf 7822230220957683957892) (lf 434227) (lf 13355938164705535475754) (lf 7822230220957683957892)) (node (lf 10805829783) (lf 4362592287) (lf 3482023) (lf 10805829783)) (node (lf 3557105701) (lf 1941701) (lf 3359031) (lf 3557105701)))) (node (node (node (lf 1335443) (lf 56628540153895) (lf 12470404365078758055954) (lf 3211591)) (node (lf 11879587985) (lf 91277957943850287122169894) (lf 53332690051153) (lf 3375473)) (node (lf 819742003801809042) (lf 103366241058964) (lf 13503521126143666995246) (lf 819742003801809042)) (node (lf 35736342700049) (lf 35738356260897) (lf 3211543) (lf 35736342700049))) (node (node (lf 13221798021) (lf 1384489) (lf 1761367) (lf 3227987)) (node (lf 15944596496389) (lf 62126769446959) (lf 811043) (lf 3359103)) (node (lf 972861642219094152) (lf 1414164371881738266) (lf 811091) (lf 972861642219094152)) (node (lf 123708011454621) (lf 1613893) (lf 3490077) (lf 123708011454621))) (node (node (lf 24740957921293) (lf 1044928033423917192) (lf 15101272277) (lf 3277149)) (node (lf 117110136283283) (lf 106114751766697) (lf 130857454854310) (lf 116560312827956)) (node (lf 88521223348365) (lf 12953559221) (lf 141303352131776) (lf 88521223348365)) (node (lf 11208532131) (lf 1044953874766020804) (lf 3391789) (lf 11208532131))) (node (node (lf 1433759) (lf 97318390243469) (lf 15101304989) (lf 3506533)) (node (lf 47830433718291) (lf 3691405347) (lf 7315742765) (lf 47830433718291)) (node (lf 14966579355) (lf 4362592311) (lf 3178761) (lf 14966579355)) (node (lf 95119098552483) (lf 1941645) (lf 3506487) (lf 95119098552483)))) (node (node (node (lf 4630585349) (lf 10847144912193109418018) (lf 46734814781461) (lf 3342663)) (node (lf 5570224147) (lf 12819226795) (lf 1585320401457348688) (lf 3482023)) (node (lf 18143619768341) (lf 1396149973036711958) (lf 1974385) (lf 18143619768341)) (node (lf 87045020344130017658339344) (lf 1441187619047702560) (lf 3408153) (lf 87045020344130017658339344))) (node (node (lf 1188963496839159812) (lf 1333091880732508196) (lf 1540282755446259734) (lf 3473749)) (node (lf 46730922074117) (lf 35737416605713) (lf 195720318304292) (lf 3473791)) (node (lf 2080612379) (lf 4362575925) (lf 2105581) (lf 2080612379)) (node (lf 123708011454609) (lf 1613957) (lf 3227943) (lf 123708011454609))) (node (node (lf 95118293082253) (lf 3154485291) (lf 1008925627905638552) (lf 3318163)) (node (lf 99516071190661) (lf 132504104607917) (lf 16175145191) (lf 1490998)) (node (lf 8117414157133615890572) (lf 103915996946589) (lf 3227907) (lf 8117414157133615890572)) (node (lf 24741763391523) (lf 1044953874766020744) (lf 3359023) (lf 24741763391523))) (node (node (lf 5435957261) (lf 8707709974640019669132) (lf 1810589) (lf 3424615)) (node (lf 47832446984211) (lf 1482805) (lf 16175177901) (lf 47832446984211)) (node (lf 1318945) (lf 516151) (lf 3178765) (lf 1318945)) (node (lf 95119098552453) (lf 184724396580880) (lf 3440955) (lf 95119098552453)))) (node (node (node (lf 4630814725) (lf 100617059377319) (lf 1531270608053633044) (lf 3260747)) (node (lf 10403111059) (lf 16040583343) (lf 9445746397716005191888) (lf 3391859)) (node (lf 1261025489527685128) (lf 105015642742935) (lf 1657386792662171728) (lf 1261025489527685128)) (node (lf 106113677910169) (lf 106115691421873) (lf 3522841) (lf 106113677910169))) (node (node (lf 11342520453) (lf 1333091880732491784) (lf 118761685827734) (lf 3408215)) (node (lf 46732801187861) (lf 62125695639569) (lf 1892455) (lf 94568469331996)) (node (lf 10404368998033204142098) (lf 4094074909) (lf 25636487262) (lf 10404368998033204142098)) (node (lf 8265006124671624773776) (lf 21878325319) (lf 3408169) (lf 8265006124671624773776))) (node (node (lf 11611119757) (lf 10994736874783114616866) (lf 1810525) (lf 3440993)) (node (lf 117108525670533) (lf 132504104607889) (lf 7449976939) (lf 1753174)) (node (lf 2080595991) (lf 864795044384964764) (lf 3293443) (lf 2080595991)) (node (lf 29140078370853) (lf 1712325) (lf 3424565) (lf 29140078370853))) (node (node (lf 3288604689) (lf 3288719399) (lf 53332690001951) (lf 3391851)) (node (lf 100615582834835) (lf 1387137825643986964) (lf 62129856929895) (lf 100615582834835)) (node (lf 53328528793625) (lf 4228309023) (lf 3244303) (lf 53328528793625)) (node (lf 774711505958748292) (lf 16175079633) (lf 3408193) (lf 774711505958748292))))) (node (node (node (node (lf 141839281831940) (lf 56627600613411) (lf 5704933395) (lf 3547567)) (node (lf 11879456909) (lf 4228243495) (lf 15034212510) (lf 3285391)) (node (lf 100615985488019) (lf 12617949348) (lf 7449960551) (lf 100615985488019)) (node (lf 35736342732817) (lf 105565935485086) (lf 3457297) (lf 35736342732817))) (node (node (lf 11074117765) (lf 819750800968704162) (lf 120960776315028) (lf 3244369)) (node (lf 29139004465171) (lf 62125695688749) (lf 9445746396616225063072) (lf 3187075)) (node (lf 720660063086346376) (lf 104465886920854) (lf 9445818464107209818288) (lf 720660063086346376)) (node (lf 123705863938201) (lf 1153027620231151776) (lf 3375389) (lf 123705863938201))) (node (node (lf 756688309946753156) (lf 792726454291169416) (lf 15101272279) (lf 3359067)) (node (lf 117108257235091) (lf 106114751783081) (lf 1612349146650951718) (lf 1376296)) (node (lf 51129237069845) (lf 33538661785629) (lf 17248952545) (lf 51129237069845)) (node (lf 6644080675) (lf 15638143175) (lf 3195179) (lf 6644080675))) (node (node (lf 148437157003280) (lf 90673421238059478307651620) (lf 1567305453124927516) (lf 3391845)) (node (lf 1237015) (lf 3557187619) (lf 1941613) (lf 1237015)) (node (lf 12819112095) (lf 532543) (lf 3514795) (lf 12819112095)) (node (lf 2751766533) (lf 1613965) (lf 3408183) (lf 2751766533)))) (node (node (node (lf 10872832132) (lf 56628540137507) (lf 1744981) (lf 3227975)) (node (lf 14027071633) (lf 11879702695) (lf 53332690051105) (lf 3408241)) (node (lf 963857191877664914) (lf 1499191) (lf 132507192058031) (lf 963857191877664914)) (node (lf 53328528744465) (lf 35738356162593) (lf 3277079) (lf 53328528744465))) (node (node (lf 1122313) (lf 22542605918217) (lf 1540282755446358086) (lf 3375445)) (node (lf 29139004497941) (lf 35737416605737) (lf 7181492323) (lf 3383707)) (node (lf 972865490711134344) (lf 1414163271698956314) (lf 811059) (lf 972865490711134344)) (node (lf 106113677861009) (lf 5704818693) (lf 3178785) (lf 106113677861009))) (node (node (lf 24740957888517) (lf 1044931881915957384) (lf 123709622493337) (lf 3211615)) (node (lf 86321931657349) (lf 97318390276241) (lf 1071984270166769830) (lf 131953475846196)) (node (lf 6936696433977169445004) (lf 106115557073053) (lf 3162371) (lf 6936696433977169445004)) (node (lf 11476967587) (lf 972891882010476680) (lf 3440941) (lf 11476967587))) (node (node (lf 11678236816) (lf 6936768500368374268044) (lf 1810645) (lf 3539301)) (node (lf 30238650343447) (lf 3691405331) (lf 7584194605) (lf 30238650343447)) (node (lf 12819095703) (lf 4362592303) (lf 3211529) (lf 12819095703)) (node (lf 99517145063587) (lf 1062970472298741900) (lf 3522871) (lf 99517145063587)))) (node (node (node (lf 2483134469) (lf 96218610196643) (lf 51132995510293) (lf 3162443)) (node (lf 82814444134824463330082835) (lf 16040452267) (lf 1585320401457348640) (lf 3506545)) (node (lf 13745439023113) (lf 1396146124410372118) (lf 62129856946225) (lf 13745439023113)) (node (lf 87046200935750735069642768) (lf 11806208975238779502624) (lf 3424537) (lf 87046200935750735069642768))) (node (node (lf 1188972292932182020) (lf 10920688686960707141640) (lf 122060287959238) (lf 3490133)) (node (lf 46732801155093) (lf 62126769446957) (lf 195719646969892) (lf 3506559)) (node (lf 1946378259) (lf 4362575917) (lf 1941693) (lf 1946378259)) (node (lf 7084274890716363292816) (lf 14295801989) (lf 3309863) (lf 7084274890716363292816))) (node (node (lf 10537279629) (lf 3020251171) (lf 6376104027) (lf 3342687)) (node (lf 117108257235077) (lf 106114751733905) (lf 132506789404841) (lf 1572928)) (node (lf 2214846491) (lf 12685058221) (lf 3252619) (lf 2214846491)) (node (lf 29139809902627) (lf 1044953874766004360) (lf 3309873) (lf 29139809902627))) (node (node (lf 2214731785) (lf 8707709976289488437388) (lf 1826911) (lf 3457383)) (node (lf 47832447049751) (lf 11363464594523139899412) (lf 16175177901) (lf 47832447049751)) (node (lf 18144022470681) (lf 516143) (lf 3195149) (lf 18144022470681)) (node (lf 99517145063557) (lf 184725470322704) (lf 3522875) (lf 99517145063557)))) (node (node (node (lf 9463472261) (lf 127005338443943) (lf 12544200348022960848916) (lf 3293515)) (node (lf 1220629) (lf 8781505959783715651750) (lf 8302034753247350751392) (lf 3424627)) (node (lf 1261025489527668744) (lf 104465886920854) (lf 1657386792662171696) (lf 1261025489527668744)) (node (lf 123705863954585) (lf 141300197744817) (lf 3195163) (lf 123705863954585))) (node (node (lf 92919001391241) (lf 97318121824421) (lf 999917878962077846) (lf 3424599)) (node (lf 46732801122309) (lf 62126769446929) (lf 61029808365639) (lf 100066027552796)) (node (lf 87421711769747) (lf 4094009373) (lf 25636487230) (lf 87421711769747)) (node (lf 8265006124671490523280) (lf 15503909063) (lf 3424553) (lf 8265006124671490523280))) (node (node (lf 774704907479523460) (lf 11678343330) (lf 53332555817045) (lf 3490145)) (node (lf 117110136348821) (lf 8855234388183685070992) (lf 7315742763) (lf 1835104)) (node (lf 6375596059) (lf 1564735) (lf 3326211) (lf 6375596059)) (node (lf 24741763391493) (lf 1810641) (lf 3473717) (lf 24741763391493))) (node (node (lf 5436088337) (lf 4228259887) (lf 6510338079) (lf 3539307)) (node (lf 118207768879251) (lf 11363464594523139899412) (lf 7584211051) (lf 118207768879251)) (node (lf 53330676293663) (lf 106115691372719) (lf 3260687) (lf 53330676293663)) (node (lf 810742502000967812) (lf 15101206673) (lf 3440961) (lf 810742502000967812))))) (node (node (node (node (lf 1204357) (lf 30239724216359) (lf 6107619411) (lf 3178821)) (node (lf 10805715081) (lf 7449468967) (lf 14967029918) (lf 3309935)) (node (lf 118209782145171) (lf 12617949332) (lf 7449960495) (lf 118209782145171)) (node (lf 53328528777233) (lf 105015575691422) (lf 3490067) (lf 53328528777233))) (node (node (lf 11074183301) (lf 1035923583082487970) (lf 118761551593620) (lf 3293521)) (node (lf 46731190509587) (lf 35737416622121) (lf 843875) (lf 3219847)) (node (lf 7969714099905612644488) (lf 4228210715) (lf 9445818464106941382832) (lf 7969714099905612644488)) (node (lf 106113677893777) (lf 1153027620231053472) (lf 3391773) (lf 106113677893777))) (node (node (lf 1155085) (lf 1044931881915957412) (lf 123709622509721) (lf 3391835)) (node (lf 99516339626131) (lf 132503030849705) (lf 131407143297191) (lf 100067101294636)) (node (lf 85837127663781805736280084) (lf 106115557138605) (lf 17248952513) (lf 85837127663781805736280084)) (node (lf 2886000675) (lf 14564237449) (lf 3244331) (lf 2886000675))) (node (node (lf 1302673) (lf 90673421238057828838834188) (lf 15101305045) (lf 3424613)) (node (lf 17044108140563) (lf 3557187603) (lf 7584194667) (lf 17044108140563)) (node (lf 14966595743) (lf 35738356211759) (lf 3547567) (lf 14966595743)) (node (lf 3557138469) (lf 1941725) (lf 3424567) (lf 3557138469)))) (node (node (node (lf 1409359877) (lf 56628540203047) (lf 51132995625029) (lf 3260743)) (node (lf 1204243) (lf 12819243183) (lf 53332689952801) (lf 3441009)) (node (lf 963870386419851410) (lf 34638307581975) (lf 16108085422) (lf 963870386419851410)) (node (lf 53330676293657) (lf 11806208975238779502624) (lf 3326231) (lf 53330676293657))) (node (node (lf 22541666164741) (lf 26940786663433) (lf 1540282755446358038) (lf 3391829)) (node (lf 46731190542357) (lf 26941055115281) (lf 6913024035) (lf 3408255)) (node (lf 972865490711117960) (lf 1414164371210584090) (lf 679987) (lf 972865490711117960)) (node (lf 123705863905425) (lf 178126521409540) (lf 3359011) (lf 123705863905425))) (node (node (lf 1206980094371930116) (lf 1044931881915941000) (lf 14564368537) (lf 3277151)) (node (lf 99516339658901) (lf 132503030833321) (lf 127558852591782) (lf 1474612)) (node (lf 8117414157133615939732) (lf 12953559213) (lf 3187075) (lf 8117414157133615939732)) (node (lf 93469629776035) (lf 1044949476048404616) (lf 3457325) (lf 93469629776035))) (node (node (lf 1187857) (lf 8707709976289488486564) (lf 14832803997) (lf 3359079)) (node (lf 47830836387863) (lf 417827) (lf 1639371844329750572) (lf 47830836387863)) (node (lf 14966579351) (lf 4228309039) (lf 3227913) (lf 14966579351)) (node (lf 99517413499043) (lf 1712209) (lf 3359035) (lf 99517413499043)))) (node (node (node (lf 4630618117) (lf 100616656707747) (lf 1531274456545771588) (lf 3195211)) (node (lf 10134659219) (lf 12819226791) (lf 1585320401457250336) (lf 3539313)) (node (lf 1261025489527685140) (lf 1396149973036613654) (lf 62129856716849) (lf 1261025489527685140)) (node (lf 106113677910173) (lf 1441187619047604256) (lf 3473689) (lf 106113677910173))) (node (node (lf 92919001325701) (lf 1333088032240467976) (lf 999917878962077846) (lf 3539285)) (node (lf 29139004465157) (lf 35737416572945) (lf 1603340847549022244) (lf 3539327)) (node (lf 6107144219) (lf 4362575901) (lf 1810621) (lf 6107144219)) (node (lf 8264866511433774596240) (lf 1630279) (lf 3326247) (lf 8264866511433774596240))) (node (node (lf 11611021453) (lf 7181017131) (lf 6376087579) (lf 3375457)) (node (lf 117110136316053) (lf 132504104607913) (lf 15638257833) (lf 131955623329876)) (node (lf 4228128799) (lf 12685058205) (lf 3260675) (lf 4228128799)) (node (lf 2751766563) (lf 876635) (lf 3375413) (lf 2751766563))) (node (node (lf 3288473609) (lf 1433647) (lf 6510338139) (lf 3506535)) (node (lf 10256777031044749778962) (lf 1387141674136125476) (lf 1941677) (lf 10256777031044749778962)) (node (lf 35736342749213) (lf 516127) (lf 3162383) (lf 35736342749213)) (node (lf 99517413499013) (lf 1843409) (lf 3350935) (lf 99517413499013)))) (node (node (node (lf 10000343173) (lf 127005875314855) (lf 1531274456545656852) (lf 3342667)) (node (lf 15944596496403) (lf 1450033) (lf 9445746397716005191840) (lf 3539315)) (node (lf 88520954929289) (lf 12752183462) (lf 1657386792661942320) (lf 88520954929289)) (node (lf 123708011454623) (lf 106115557105825) (lf 3244315) (lf 123708011454623))) (node (node (lf 10268844169) (lf 92919941079177) (lf 122060220711062) (lf 3473751)) (node (lf 83417800140907063963435012) (lf 91882494582086001678942224) (lf 1612349146651181126) (lf 105563585773596)) (node (lf 10604470418) (lf 35738221977645) (lf 25636356158) (lf 10604470418)) (node (lf 1335331) (lf 15436792007) (lf 3457321) (lf 1335331))) (node (node (lf 253969) (lf 1417261) (lf 53332555816989) (lf 3514795)) (node (lf 117110136283269) (lf 8855301943827497287824) (lf 7449960547) (lf 1884262)) (node (lf 4228112407) (lf 4362592311) (lf 3350935) (lf 4228112407)) (node (lf 3020234789) (lf 1941713) (lf 3506485) (lf 3020234789))) (node (node (lf 5436219409) (lf 7449485359) (lf 6376087639) (lf 3178861)) (node (lf 100615985504407) (lf 1387141674136010772) (lf 7584211047) (lf 100615985504407)) (node (lf 18143888220177) (lf 106115691372703) (lf 3293455) (lf 18143888220177)) (node (lf 810742502202318980) (lf 16174948497) (lf 3473729) (lf 810742502202318980))))) (node (node (node (node (lf 1335429) (lf 56628003282983) (lf 5839151123) (lf 3227973)) (node (lf 11879456905) (lf 7449600047) (lf 1843297) (lf 3342703)) (node (lf 118209782210711) (lf 12148048020) (lf 7449927727) (lf 118209782210711)) (node (lf 53330676293661) (lf 1581121) (lf 3277077) (lf 53330676293661))) (node (node (lf 13221666949) (lf 1035927981531652258) (lf 120960574849172) (lf 3342673)) (node (lf 46732801122323) (lf 62125695688745) (lf 876643) (lf 3416479)) (node (lf 972865490711134356) (lf 1414164371881738282) (lf 9445818463007429755056) (lf 972865490711134356)) (node (lf 123705863938193) (lf 1153027620096835744) (lf 3440925) (lf 123705863938193))) (node (node (lf 24740152582149) (lf 8560081976655523119240) (lf 14564384921) (lf 3539291)) (node (lf 117108525670547) (lf 132504104607919) (lf 130857454854342) (lf 1409068)) (node (lf 85837127663781805736230924) (lf 106115557138589) (lf 17248821441) (lf 85837127663781805736230924)) (node (lf 87650737709102135901454371) (lf 15638143185) (lf 3309867) (lf 87650737709102135901454371))) (node (node (lf 1433745) (lf 90673421238059478307602444) (lf 1843421) (lf 3457381)) (node (lf 30238247673875) (lf 450611) (lf 62129722712109) (lf 30238247673875)) (node (lf 10671579287) (lf 35738356211743) (lf 3383707) (lf 10671579287)) (node (lf 3557072901) (lf 1810573) (lf 3473719) (lf 3557072901)))) (node (node (node (lf 2483101701) (lf 10847144907794660253730) (lf 51132995624981) (lf 3293511)) (node (lf 1812127763) (lf 16040468655) (lf 53332555735073) (lf 3457393)) (node (lf 1253401) (lf 1396149973036711974) (lf 16040902830) (lf 1253401)) (node (lf 53330676293649) (lf 1441187619047702576) (lf 3375385) (lf 53330676293649))) (node (node (lf 22541666230281) (lf 26940786647049) (lf 1540278906820018198) (lf 3424597)) (node (lf 29138736029701) (lf 62125695672361) (lf 7315431461) (lf 3441023)) (node (lf 1269787) (lf 1548349) (lf 203416228479026) (lf 1269787)) (node (lf 123708011454617) (lf 1745093) (lf 3211559) (lf 123708011454617))) (node (node (lf 95117487743109) (lf 1400875) (lf 15101272217) (lf 3293535)) (node (lf 117108525703317) (lf 106114751766673) (lf 130857387475110) (lf 117659958689846)) (node (lf 8117414157133615939724) (lf 12953559197) (lf 3195139) (lf 8117414157133615939724)) (node (lf 1351717) (lf 1044953874094915720) (lf 3522861) (lf 1351717))) (node (node (lf 1140957193) (lf 8707709976289488486540) (lf 14832803997) (lf 3408231)) (node (lf 47832447000599) (lf 417811) (lf 1974509) (lf 47832447000599)) (node (lf 14966841503) (lf 4228309023) (lf 3326217) (lf 14966841503)) (node (lf 99517413531813) (lf 62128917192721) (lf 3391803) (lf 99517413531813)))) (node (node (node (lf 2483200005) (lf 127004935774371) (lf 1531274456545771540) (lf 3244363)) (node (lf 10403094675) (lf 16040452263) (lf 1585320401323032608) (lf 3359091)) (node (lf 1261021641035644936) (lf 11437260579116744491030) (lf 62129722499121) (lf 1261021641035644936)) (node (lf 123705863954589) (lf 1441187618913386528) (lf 3490073) (lf 123705863954589))) (node (node (lf 10268778629) (lf 1333091880732508168) (lf 122060287959190) (lf 3359063)) (node (lf 46731190509573) (lf 62126769446953) (lf 195720318058532) (lf 1245208)) (node (lf 6107160603) (lf 4094074925) (lf 140753327849660) (lf 6107160603)) (node (lf 8265006124671624773784) (lf 21878194247) (lf 3375401) (lf 8265006124671624773784))) (node (node (lf 95118293049477) (lf 7181000739) (lf 12765570287955625000986) (lf 3408225)) (node (lf 99516339626117) (lf 132503030800529) (lf 16175145129) (lf 1736788)) (node (lf 6375612447) (lf 12684992669) (lf 3285391) (lf 6375612447)) (node (lf 3557072931) (lf 22146793562) (lf 3391797) (lf 3557072931))) (node (node (lf 5435957257) (lf 3288719403) (lf 6510338135) (lf 3539303)) (node (lf 10256777044239291965458) (lf 1387141674136125460) (lf 1957999) (lf 10256777044239291965458)) (node (lf 35736342749209) (lf 4228309039) (lf 3211535) (lf 35736342749209)) (node (lf 810742502202319010) (lf 1974481) (lf 3375425) (lf 810742502202319010)))) (node (node (node (lf 11074084997) (lf 127005875298467) (lf 120960776315076) (lf 3178833)) (node (lf 29138736029715) (lf 26941189365801) (lf 9445746397716005126304) (lf 3252619)) (node (lf 119307817394327) (lf 12752183446) (lf 1657386792527724592) (lf 119307817394327)) (node (lf 88521223381137) (lf 869299194305052832) (lf 3277083) (lf 88521223381137))) (node (node (lf 11342585993) (lf 128104447402149) (lf 14564384981) (lf 3490135)) (node (lf 86321931657363) (lf 97318524526761) (lf 1612349146651181094) (lf 131951865233436)) (node (lf 1286173) (lf 35738221977629) (lf 210014103650366) (lf 1286173)) (node (lf 2617548835) (lf 13356277897) (lf 3506473) (lf 2617548835))) (node (node (lf 385041) (lf 33538393350181) (lf 51133398294557) (lf 3539297)) (node (lf 7822122132367603810436) (lf 3691421747) (lf 7449960491) (lf 1966192)) (node (lf 6375596055) (lf 4362592303) (lf 3449251) (lf 6375596055)) (node (lf 29139809902597) (lf 1810629) (lf 3522869) (lf 29139809902597))) (node (node (lf 82209907429036952849055752) (lf 3154468903) (lf 6376054815) (lf 3211631)) (node (lf 118208171548823) (lf 103915996881045) (lf 62129856897071) (lf 118208171548823)) (node (lf 35736342732825) (lf 105565935550638) (lf 3326223) (lf 35736342732825)) (node (lf 1368103) (lf 5839167571) (lf 3506497) (lf 1368103))))))
set_option maxRecDepth 524288 in
private def p2296178 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xeec263471587fe03bc216457b8af6018a2a7c54f000519fe2f786a70d59146628c851f09f60ae43a345f38c0617ca2f6c6ab0bd9185604487768b3b14ac2584551820a0c7a1c0c6ab0e290dfe09c80030aa21672034c38100d20dfa2e1c3d70a121854352867e8b3711cc21940018d4a166c2e1813900020962083c107063d20f61f283e704dd20ee020812c87b70f6c1f285228b5716ac03148398136049241bc4f7099d064603181910b5715d435185aa906b019c032838488770eec21d457b8d0615ea419c2df0f8920c61dd84328b7b0be42de8230882314a420884b2905f03ec21b482d820210da415c3ff082d1e4e18f831d01fa1e4a414c4f70a75209e1be837b00d5209616f871090470b4c3b64821820204aa40ec81d0969207e1ff842e903b0ea41e9481b81c620662398436902f0b5c40ac03f0495204e028819f02a1152e351854b0005181e34f86068c770104125456d8d3e15b22afc55f0c75204616483a0901f0bdc38d84168c3b18741eb480d83c208e23f5c4a50f861fac258480b85c20cc417b480985be0c4a403c43f08451dd6190831f052a1dd2402c2190639200e25584ad0dd9200607580e70ded1ffe0f0877a8edf0be429684168b7b1dbc2de47fd81de0c423fdc2cf058201aa2ccc181092d164e35085928acb15942cc45778aee018a179c2e103c20bcc3fcc5d702351fde25284bc82d31bd417d413d82d204f23fac5fb0bca1f122b0c5610b7917860bf80ad0bc11f2e10e87ca8fe7087418e47f184a61bb2380c009012a1c041908295063d145e0c080ad08c2125c20b85170a5212c22ddc6a10b751fbe0e783028fdb0cd43f646178c2e0f5a3f6c17f07211fae33185b88fd3040421c448b891604523f3c18d02291f3604c87cc8fcb129427584b08ec71d8c25947e386b60c723f0c101063d1f7e08283208fbb02cc20c405380a6053a3edc2d50a4d047608e82428fb3135c2934021876200841f547d7842a0c723eac1db04711866199838e8aaf0f5c2ab86188fa7038c3bf47d180b209ca3e7c3af087e107a3e6c1670279165e32e85968f970c8418e80e306b604541c686fb8df6164a3e4c33705c21c4238bc19b0e2d1f1e08083208f8b082418747c3841208c231bc0b305f907f6355863683ef07dc00381fc8f8306ac16983a48f7f03f403547bd86d20e3a354c6a90d561752162c2c500d5184e0698424879f00dc1d983ce858f0b64163806a8a9b153430983d68f7704043bf47b985c20cc417a47b7894a12c20ddc4d5077906de0db806503751ed61ff842c8f67129425f47b18dea0bd23d7c1e10d9918be350862e8f430b243d047ad86e20c423d5c29504951ea627e85188f4f0eec21e478b8c2a0f5a2d4c0db0f15158e2b185a88f4b03343d1c35506091e860f482428acf17dc2b385ed065115762c683d70aba18723cfc4770a791e762b386a90a791e6e06283048f330d54372479788d2068c1fc844f09451e5612581c904991e4e10c806a8f231c6c20c478f8d821e36067878b88de108a3c4c71b05f5199e25986670ac2176c17e478786a607b4184475783da1d5a2d2c6a70b491e163ae82fc8f0713c429b4765859a1d920d9c499094605940d947818b161836341860c8eff0eec21c477d83de1d5a109c1e9057e084c123477b85be0be23bcc2df061d1dc610c87708eef0a343bac16300d51dce10a83208ee30dec18d476f8ac2176a2e6c6910b991db6161806a8d171a2c331c6a70cc507ee126824b039207ea372c6e50ed707ac181476986920c0a1ecc3d107b20f3a2afc55f0cb11d9e1ff84188ecb13c429347418d4a166a2e4c6a70b9117663a085d88ec714a420c47418d42172a316c7410c591d8622c84228ebf176c2b0866709651d6619f875905e61d760d385f88eb7113406181288eb30cfc1c6475786a60c0a3aac3f907a11d4e1fc84a28ea3113436b469787fe129429786970ace18ac20c46658d4219923a7c4470db11d3638f83928e0f0d74383474b8e6219523a4c3710a79178618881150bc21aac2c7474780c60f5c2bb86a50c29042e18e832102d6042a3a2c46508451d0e2ff865b8cba196a3a0c6a70cad1cfe39886888e7b0324182471f8e3e1aa2338c6a10ce11cee06a873986920c1239bc4650896108a2f5c5650bd51cd60c383908e6711840c384928e631aac354472f8ce21a84357472d89fa146a395c47709251ca635785e58d421792393c42d0e4b1abc391c6a10c751c860c683948e3f1aac2fb45df8aca177a38ec1170baf175c35385908e3718cc2ee47198186108a38bc1ad00d51c5634b852e8ad3018c01985750d4615a2389c6110aff018c2ae857e8e23076417a470f83ca0bd2386c1e105e91c2e0c683908c67158c31941cb84e609bc0e5825a8e131984336c6ab0cd91c1e1558209071a0c3c382c5f70e071aac2f047018016089404a83208dff001437ec00903f11bee35085fa8df3051c0a2804b026604c437bc00300c6153c35285768aa7000c2a8c5530aa11bd62ed86f38d22199a378c2df05ed18062b286008ddf1a9c31646ed80060f5c2a8869f0c2d1bae2af85d8834f1a9c2eb4197834e065c03546e989a6087412546e7841212fc295830e8dcb0c0c18281f30182002a23cc20d09fe12fa1b3c0f308f20d9c216852d06211b8e36386df06660d74370c2b3071d) (q (ReplayFast.packedGroup 6 0xd8c27e848b0e7f1cfc28d486b8d1e1b72434c3630e0d19a61b187ec8a5b12cc33586690bbe18cc17c852d0fb9219e071832090cb04cc2a740e583b218dc2ed85cd0bba2134133826300960392431c26704c6013412a854d0ae121861d383a306fa1fea396c53709c61cb2072c0b305c2094c12882550c2e18742a9857f0806024e09980e501252176405836310b9217e1b1880b0662063442ec75d0721216e398848a90b3182c17183b705f212f42e885da90af0d8c3cf485583ba12c2429c4610cb6124a427c1fd0b1d1aae345851a8d3b02b423084168d23116c30e468f86c60e3c38f848a8c7f13ec301448b89fa14ea1eec5590c160ee203fc0ef07fe17542ee81fd0b2e18cc03f416784121294260407f8e2a122c20b401382ce0dc436980130d6e1b5c03f86df02221b1c0ed83490d9a1f242ea85dd0e0617b439885970a7a18fc29d41db89de14da088c34d0f0501fe35b86d700fe1b1c15781110d9a02cc19b81d90f920f942ea85db0d22158411c41118dae1adc08886db05ce0d2429b83dd093e128c239853d08861abc36c85e50ff904462ca81db0d820d3c08884e30a6d1656363807f869a1ae2009c6b70dae1b4c2a385450db61b7c34780b305ce192c34e87030e621eb43bc853d0a76039c100847509f615e401782b903160fbc24485910b2a069c03f82f900261bb2350c5950c36147a34ec0b305e20b9c2ea87af05f11a3e36b86b70da6151c36d85450dbe1b341a4884f03b61b0427581108af311d423d8746891300bc0c5811a83b70b9c19d80ad03021184355869d0d410446173864b02221c0c39887ad061e14f429d80e7040211d427d81db01621bb20edc7ad01ce076c157802f03160fbc08d859500fe011c37641db8f5a03ac3a34111855e0b9c0ed809b014202c40a8814d008a04bc08885e30bde0cb412982550ab61222088c7ad0d1e044408983ef0af112262f286af0a7a11d430e41db8d12163c15782e70c9612240ed81d10a32062c34785e50d5e14f4246851e909f1b4c36685450dbe151c36d82e70d8e211c360884f0d5711840c0864b0b1e19543558493092e179423a86af0a7613ec23d885187de1d1a427c7030e621ff43e287ad0a7a1b64424c6dd01c611cc3d3451982360454017880089131a24330862b0b6e0b9c32588490962179429486af082e14f422d847b091214620e3c253095a071a426c2ad0092099a31fc779040a1eb407580e705ce1f143fe8337064e0ca412a85090c7e1154326859f090204e4355c1810d55212e05981e105f1212625b83ab0d1e00bc15c82388d4b100c20b46a388aa04e2325c2050a020c3c1aec7290a75059e36b86b706ba059c05983311016069c2fc87ed0e0e0e3c1c886c10d8e0adc0c683570dbe1b6c27885430a6d059e35b86d70d9a192c36386a306ba1c1c2fb87310bda1c0c2fe835502cd192e36688470c961a92423c75706a62116182884381ae031400547118bf2069c388484181660bda342c53b065a0a0426f80630d0a142241cc1ed06051d0607187ac8c970d4c0fa83028007000c2e3825882cf0d74199816705ce1f143fe87ad0a7614f407380eb027e0aac1998567064e04bc22a8255029e04e4022859f0e8218fc2bd864b0a1200bc0c4807f07de12023c5c2ab0666159c1c7812f0bf2053c2e4804504cd159e15583330ace0e3a383c2ab0c311ae627a85368d1f0dc4173868f0f591a9635c86d70d6e1b0436682e706ba05fc1a987570fda002c2fb85ff0e06196c18287fd0f8a025436c86dd08860eec36d843d08c21a9235cc6b70d821b34173835d06a61d5c3f6800b0bee1c0c18287fd0f8a025433986d88d5702b408d8115005a00bc347c68f061d1a9e41b853a8d1f081434746a588e6124a1b6c36d02cd1a8e33c82ab0d820d74056817f071e17dc2fd85930d43046c34881148d3f11541bf469d85ce163c2c887030bda16941878167028e080402486f88d37094437b46998a7a1ca43e24691805e00b417387030bda0c3c0b3868f84022002341c5e90c5210ba340c2af0a3d19ee239853c8cf30cd419986b88ce71dfc36e465d84a60c9a0b3c2e704a20c9a04cc16701320432328c0e310710f9616f864505ee0f8e0d385e285c70b8c172855284df0f9441e826f07c6109a1f2c3e507c2109a327c4a70701191e25483808c8b0b7c18845f585ce1c1a2adc5f50ab516d62fa85b48b4317d42d0458d8bea16322b7c5f50add0f5e32883d680c7194403140038ca2000a312c6510c49190e328864e8c1f194430745558d06155231fc6830d01102634f84088b631a7c2d8460b8d3e182a301c6a50f15153e352854e8ae71a942b945758d4615d22e0c6030b81173e30185ce8b5b1a842d645858d4e16122c1c6a70b0515f6353857c8bdf1a9c2f740938cba024a314c65d0c7d01fe348807e8c371a4434745d18d2219ca22bc6ab08ad0a263558288838f1aac0e3452f8d3a14ba2d6c69b0a5d161634c852e89c319ec27045838cf2138222bc64308ad160632384568afb191422b44098c5210221ebc61b07ad0a262e88288838f16b40e340938b0a024a03fc58300fd15e62c0807e80c715f403145758aea018a2acc57900c5000e2ac80028aab1554001455b8ab6000a37cc33b0df11c1e1998706902f135c40b43cf889a0f3a3d6c2e70f5920fe27e87b28eef) (ReplayFast.packedGroup 6 0x79c17c48818ffa220438a42c585ae0b12445c2df06d20c42296c3a9079514ae0f0852d0a5614a43c882f88e270edc305c60b0c2d14b60f0852c897b12fc25e82070e260eda1e9c3f907a502a601680a902352226413831d063e08843df436189d20d82443c405080e1bb2442c0ed01d21bda3f5c1dd055e13ac3f542e985d20bac2a7488388ee14e214bc4cd098e0a5c11145a18652023c09cc3270652136c09c85a10c39220631485e881af1aec06b800a8eff04143bf40c586a20314184487f86e221f6173879f0e521ff243dc827074521e617383710f8a21de394848a82bf04d40af4361894e21520a9c36102a60e4243ac2ed09521612177c2ef08061612439c28504fa08c20a9c15306510dbe17380eb06dd21c630b84a90aa521be30b860b0e8e11fc1db486d8cc61bbc1d581e30ec521ae1b8853a90cf141429d486589f614ea0acc15906511e2e254878a89f313e425e4023874e008c1d147d590c6154c01687d490c707441008230846f08e40df823690c3084411b436f86de0c42257c0a10dd9106627284af0c3a156c20180a10831217e1b182b706620e3a42ec2ad0471214e017817d0235127e1fc849e90970b84420484786f20ddc2bb483783c208c2414c47b0a791e2e0ea84b08e6b00bc0c4811a8e5b061424b45958a3e16541f785768e03072418e46fd866a1cd233dc1ed0fa1118e33d8463082d19260e783088c8f116c24945578c3a156c176864688c7155c324846288af100409a845f0cf6115a353c2a506be0e3a04ec625013a045233dc40108a6105a31fc0b31015057e200845b08ea115a04ec15f013918960aa81570a79173623d809c8b2b18fc28d457386e6159e280853a89cf1234301401380261b0a24dc5ad0d5d0b7629d81ff106d09c6059809386622172041c3630915014e1a6886080470df416340138026008c04186df05ba1b3417086b70dae02cc02981db065e0bdc0d385f901261b4c1b182ab0fda1b1c1ab86c081cb13dc29c405381061b7c16e86cd05c21adc36b80b303b60cbc17b81a70bf2039402986d281cb1adc36b809381660b8419782f7069e1b0404986db0bba18cc2ea87310bbe1b7c17080b307f2127c251847308861b641ff84170a5e14f429c845f094a129c1b985c281270d3c36080b3065e0bdc2ee865b0c66165c07284890d3a0604230847708f6100c08a8271092d020e35b86d70d9a02cc04980830da50396059832f069e0bdc36085dd0302214a049c2dd0d6e1b5c072849b0d9a0b8405984e7065e0d341a786c701261b0228bc4fd0a71024e17b85db0c361bcc2e681d909d612c428f884d0125139e27386cc81271294254809289cf14dc27182e101661ae4363884b03b20cdc2ed85610b9a186c4068263005e094c396851f0127024c1f886250b65039616e80e509370abc2ca40e58dae1adc36682e101660394197834d069e0bdc36386c109361772072c2dd0a6e138c36b86b70d9a0b8405986b90d8e212c3d783370bba176c2cb86330ac2173411c8489078600b4072886285bb1adc36b86cd01660b7436f85450a861b4c42f86da8937060423085970ac618cc08a8145082e0f0c098813307fe039407b84e70ab90b7636b86b70da21b3405980830da6151c36d82e10a621b3405987af05f217742ed85970c66196c37984890ec60f0c24683a90c3a0b7415782a70a2e1b1c2bc857f0d8201640bc83eb07da125216ec2f90bba165c24485db0c36175439885bd03fe0b744338114891b139425384b08787100422d841685bb05e42bf82830a021474246853e83f313ec272851a813b0dd429e409385f2176c30d851b0b7a0a14108408386620adc40581a70bf2014e1b1838e80471adc36b802300a61b7c0ed832f06920d4c1aa86d30d8e1b04155817f015a0e5c2fb85f90bf61cc42d285bb06c60fdc0ee8231047207fc01781f90dba081c101853d0df211cc2308055893e1b6a029c6b700a60cbc1a4835306aa14cc36986c70d820adc1b187ed0bf217f42e486630c3613ac0ee851f04ce024c25b405380461b4429b86b909c61b1c02a86d3060a0c0c012805280ab07741578363066621b438385f90bf6172433185bb04ce098c25b84b10462094c12880150a5608443c585670b5e219436040238da2008c3698349060a0c0c012805500a7014c37e80de80a7210c0e4831d0642209c3e6805280ab0d241828303004a1d5c00580950a621c04190831f04420e6c41380550395008e36886b70dae020c36f85430db60d8c04e86c7055621a42fb85f90bf617fc39885a50b2616ec32d885705ba1b041aa81dd00460f0c36e853b0a7a08e42818507005e15e21e1c21f03f31344414402390860c240a8802303f10b76199818d015a11843f38489028a125c098813304e30fcc07b858d0c4d02760c684f1108e1b0419a80ad08c21fb42fc85ff0b4a1bbc32d8147083a125c049c04507520fb41f540838d6e1b4436b82b701061b1c199886909d607742fc85fb0bfa17fc2e486630b76186c1338263096212dc118851f00e2094c128852b0a5212941d582110b5e16cc2b9854f00c6013404e809281070adc28886b7070e0d4c42386c1066a05fc1cb85f70bf61cc42dd85310a920d8c1fa886b010620a435383c30cf6126a041c1ff0442087c118825b039e09b4138808305b920a641484c890db))) (q (ReplayFast.packedGroup 6 0x1e944bf86d70d8203540c3874d060925fe36c84410dad228e4b387a50d82061c3a7847707fe1d34182809b1145259e36989670db5226644c87b892cf1b343a883310e9e0d8c170896687130e2424948d191a208e2353c2e106622524353815303260d8c03c838e92fb0cf4155838e92f70a640dd497988c202e441547e38e6208743f1879e92ef05d40c185588c1f183c2d9497588b6180a457c477115d0b8e17182f492c31ee4405838f03be25824b9c38b071d25c60bd84928e9b0cbc47983530d8e0aac3a6885692df0304068c0d1001525b632a873110ad25ae39186af10ad25a642f875d8eba1ee24b3c8570d6a18042ef85f312920e3c40587b9014e02ec1c5419f823e067a4b2c36312c71bf438f885691431b3436b83ff12c5070e1ff82e10662215c35a86ad0c02177c2f985850d4e252440582f502a6070c0c780a7114116860ec85a092c3029c1c545a18f721d7443441f38d82061c05c8092833f067c3ba415983d607cc005410b82b21682014c76b060a2584181401f803e00a41e640098012042a4b1c0b911450c6e10e831a91cb08744724961804a002a16cc2d90a4d24ae495800a8ae315c4361495f8fc21b624aec1ab033201aa4adc4710d810d961b282a9071d25660918957819602fc00548ed843e13320dcc0670371185601a88ed02521854012824292ab01640a8490586ae21a436344c98aa2002a0ddc4cf037613223b6c0c712091af619883390d7910861a7876c84d70cb4127826a8217087c08543b3876610824a9c4ef07ee1482084c10908652546232894f875e107a4a6c6d7129711bc360494986c60cc41c84947802215a24a2c0b910151b8619e86e0871705ec1c5472d87de1cb244dc0ef113523e6398866d09fa122c1ad88f90639237e0d0839e85c70b8c17e421191be08424a1c17109e525060c68270927f1cc428b493d86920e9a49dc1d905f915b6018856d0ab124e6104831492430b9c490493783c208d249ac2df06d20c3a090c121003a010a499c1e10f62229a498c2b30d5713ac35587e4925f057408a4915922a1eda496c0cd060124ae10f831c8baf175c08a4929922a229a40dc7030e62222c40d853c924f02cc35b492585be1ff2491c38f0eba1c32490c371061d0b8e05a82e2923f175c17e491d8166105a48dc0a10d49246615c82a70af1245e2d78210922b13f435549138a7a0a1c29c49118b8208e23b7c6ef0edd243e0f6800a8b5713c413941938b56064a486c4a50412130433888c58d5e14f2448c46101720ffc40747d18076048a350c02f07de1a8233dc5291121096e1a8867a800f001c12d461d867e2312279c22900250e5e27987d0838f0bb40e341118a8a04421afc38f072e0d7c0c785588ab7113c1e944f98802100c2ad86110c3a0edc27c452f8ffa17ac297490b81a207cc183490981de225a37dc6fb0229241e2fd8394920b0364005471388ee11d4389468b89d61f9434587a8820f209c083806a92070d3c23885368fcb07943f24811869a2042480c105087905ae190816b063923fe287852482d313ac0f281690f6d23f60f8824c91f701440a748f983fe1eca1b5c36b0a0e14ea451c18708c2228a35dc3710f3d035e35d83550d761e6c181830503d6035a47bc85705ce126a393c3ff08ee21ec27e81ff0e4d20a642388290aed228e451849290f713f443d87b291eb0b9c1b88316807f00fc126438b831e0e2c19381c104ee1bda479c34906c61b4a478c0cf089a1082477c21f064123b6093801d025509262ce82fa810f0914043824891d702ac17b48e986760ca23a9c4490ea508ae1158312813f0784172809f05f121c62538870918312cc04d88c091cf13f425f48e585a60b0c413806b064703f4191475b81f21d6a302c101088210e22a5c54b0c0a0eb2471c0fd0255238609681610251199e211841f01360ea433348df8b62156246ec0410499236e2a1876491b3075c0f382e30a9e028c17b48d783c212da46ac1a511a91f4616687d08207040c19148d5832a01aa469c07500ee147a468c07700e61252467c2df05e91c7607782df01661c7442048cd8e3e1c2a350c18b05721a8408c48cb840a080437b422b8456045a084c16d0211232617485768e9714f43a584928e7f1cfc29d44c7814202c42a7435d899a131c0ff84f706ba1de2463c731110522ee27e88ba918b02ac0bf87f98ff20bf2461c59d05e923061d48426917f140427d874684b707c402b825b04d522f614c83829147228c32b48bb89161cbc26148b9886e0c8414a816f07051fde27e87f6916f026c21148b5887210cc0b680950211145628a853a91671794357879e8c5b18b42494727863a0c841ad80e30e4e14fa2b8c21d064101362ba8571009904360968095021922c6280853e915f0ffc21548ad86d60aa41ca48ab89ca185a42dc85b0d1122a633886af0915184e1d98612851f149c290828f0a1d229e0f087b6912b22542fb4431876a10c214bc4cd03920a5a452c4eb0a351c3616f870c91471bbc20b48a181761bda43dc6710d5e220a3b6c8a110f6209c0ca876d074122860d282d3074d227e230889d87fe105c21586ef0c71226e05983e48a5702cc295489987021752427c42d109e045244bc18102292256398879e8e0b1c141ca4893889a1092448c3ff080613042a78609076d223e1fb83ea911b) (q (ReplayFast.packedGroup 6 0x25cc3dc417b872a125c13e817a837f043c07a85890a9e06fc3dc405d8e0624d4445873105be12a408782bd00b912a605d83ab06be1c6c20e42bd85be0cc415e405d81c610a402e820b0ce50af605382bc831f063c1ca807d092d0d7e05d888c80c31b5c3698061017a0d7c36683530dc90e2e4b7830486bf14b41b48061017a1d3c36386cd08ee1e64360857b0e861cca030c6d706be1b4a02ec5550a9e162c07a806100ba20a21afc52d05be0da43a783ff098203c4079833111ee215c2e984a90d6a079c2a986010be60d7c1c589488ba71ee435488568b3f13f4355457b830e0d041c8436786d20d9a05ec6db017a1b4a2a6c3691035145642885c2817b02f445185150d9a035423584228a7f0cc436c879f0d6a18041c881870f1d145636180930da20da41788515030e0cfc1c885f9034e1ebc4674515817a228c3c745078d820cc40c38391103617da260c8b30c8910d645f853a882b029c352436b86ae1e0a1b3c4fd091621dc39786e685bb0b74490400386620da416f841510be25a432584fb0bee074c0ef87030bda1eb41948327011e000a174c7250a7d0af6201880e817b02f436942ad84121eca05ec0bd0d8505ee03e80630a2a174c15e40bd817a14b436b817b08ee0ab20bdc0bd114614b408786d90dae0da41b385f70bfe1c0c32d873308e611ec174817a86cf0da437e42ad88c20da44b3417b855a1b7205ec6c10d861b5c1b5817b0a5a1b641b484350d6a17ac359862906ce1ac42e886ad0cc61704066835505e2043c18481cf017a0da425287c50dce141c3e181e3056a232221ac3690f3d0dae1b586c28707063c158839486d714b40bd8355019a228c087838308e620c423d847508e61b5c1b486dd0412129417485e70bca15842e886af097e13041b585030c9208c415a886e85d3129410484290f8a24e417580e301ea10d42c483b505d2130438481e287070da436b842907061b7416e87d30f590e0e1b484a50f3a243433083b70c12078c174869883c7078c1c142dd8bca2312156c7310e060eec21d80e305b905ee361817b0dae153436c417b8d8614b436b86cd0f5e19f436e83bb05be0da419887b9059625a415689230baa05ec0c786b5054a1c0c2f6857b0d0a0b7429e859f011e1a8a33ec369041220cc25285e30bce179433185d10d5e229c26084bf0a7a1364389431587761f4c16ec2dd0629185603b84968b0f02e4378452d81261b4220ac33d0e2225f205ec2e707fe11dc42b88f70d6a1ab435984a70dde18a445783b90bd602f44ba8608817b0ffc05e83ab082902f61878311040203c42a785550c12161c1dc80bd11390e0e1d584b2833f0ccc363414383ca0bf2068c3ed0a59024e36980930082050c049819f063607ac06886db063619f40f5c0d5060e242c0f5800a81a3067c0498143063603441de83830db61b6436e86d7080f1c9c36f438389ae0f62068c101010a1dcc068431b818203e40944277858a0b5c07e877511c5050e36d86d30636067c049814304ee1b3436086bd030e1b6410e87e30bee0c7410e832101fa0d6c1c9829d0706087426a824a870700ec4bd806a8637067c049814304ee087419086d901c622843c686d684ef087408087df06361dcc30a800a84af13f449841438d9a1d341c186dd0db21b0419f818708ee12941b182e110ae1d2c35a86ad0d66117430085df0be6161432d839306520c9c20384950262050c13b807d0e8e0bec2bb825703ce153a40cc0d300150e0e049874d0202067c020838302551d360498041033e1d3440c878d0d9a1b7436c86d7094a0ffc170849b10ad206608080850ee6032c005474d81f202fc09446a78f72175437585ed0bf61a9a1dfc2e11131070e1da87f70ce21abc40c851681271b6c3698093033e1b7436181c3084a1b6433e80d5077d19f621286d908ee256436b442582020214477896e8387067c36681c3084a1b040c38363129217dc39888570a7a1b64239882c884b102c0cf813f019e10920e1c6d70d861b340cf8363038619f436c86b5020210dc23983630a790ab61b1867c81271b6c04986d283e70ab44684093833e024c1b181f3019e1b040dc85a192c61b621dfc3050f4a1d340c386c083e7067c20583be8373040445c831e812725ac04d86d701261b6423b88570d6a1acc2ef865b0e661b04066880b0d99024e4b583630dae1b0c0cf8101012625bc3d28321063e1d5c36081ff03721b1c33c818702560aac01583930bf616ec0ee823281270d8c361809b0d9a0cc4405867d05c2168404981f30baa1ad40bd818f019602fc2f6853b06d6018c00583270a06171c0de825892d7067c4b586c30d9a1e9404283050d821b640c3874c92d7067c36186d703861b64042c1010252049c042877492c311dc21643bf86c61b5c21286fd0bee1cc442b83bf0db1109636b894d08450efe0808439086e10941df848302ca049233ec33105c218042ef85f312c20e422a6c1c30d9913b62a6867d09d9191e23a86468ebb16b42f842cb8eba252215fc1e904860afc165806a913f02e444f4383863e06e60b181b90705067e36d86d3033e1d443a7847712b31e94360896d0e65067e3698751033e038c3a788a188ee25ac3da419f91460104205874f08ee22843608321033e08544ac497f8a760dac281857892cf061c3a548a38da61b6c36189671146) (ReplayFast.packedGroup 6 0x2a0b7c16f01050a660bf80ad031d00ce0bb803285270b7c42040d78c02177c1c7839105760aa406b424583ba0aac1b184eb0e0e17e42fd85fd0b9216ec30d884d04ce08e428f804b0062108c1f8423790660f8c386416f8e521eb20abc157032503c611b886080cb0c9c0e2820e804f009c10e80f0804f150c1fc86c309ae009c18380f10073086411d88fe804f150c13083550816043c17f8245004e019406f4027804e00e2032c0650a86025418f877502de14d424f403987f2135c01c801d079a110c1de424589ae0b1401f8219048900fe26b82c5007e01aa0a4c7d7099104a62278041029204a408083bc84ef09dc0fd426188ce076a12fc04109ae0fe42a1855b07c20a3a12dc0ff025507ae01d812c82d708740dd415987da0f2a043c1eb0dba087418e832102d603e40dd829900d6056426a808683eb07d448741eb888a0404042877312dd060e1a0818303d509362a181ef88ce12620f5c2b1072506de1a9817b8eae0e2a0a4c4d70ea904e636f844f0082135c18d815904ee093207bc35102f503c640b831d02d60b1403582990a4901de0ee84eb1229017e0ac86c2803b007401383d28023004436d4033831215da008c3870816103c366836304b601dc0198649002100ce12d813900be00cc36186c10ed6210a02fc05f04b500ce12d8363006601de1a983550d8e03dc3604033870e102c008836304b601740e78309013601dc019845908b613cc0db814901e217dc398856f03d61b7a078c1cf0e161c8414e825f056e1b1c2d586de806701dc0c681ef008e00cc08d870b0e42163c2c982b70e6219640788555092d096e1c3852c845f210c36041ef80ee08bc019872080230e1c2058010805b02c401641cb8902190c2d9419f907a0f9c1ed82930395063e37d83948023004436d405f88c202b41b1818d00be1fb2008c53f002214b409cc3550d820d4c36388f301ef1184056818d0af6017e02f80338bfe196c0c68047006501de0c68489056a164c483405f8bf617fc2c9865b0c2a046a019c4970c8e17dc3988032808f11ec3a5401186c60042019c1eb0aa9004602386c108c214b4056818d00221b7c01986b50d5a1acc30085650dde196c1ca88ad0236107415e818f056e251a019c0110dbe011c36084610a5a02b40c680330bf617fc2c9865b0236191c15e84970a7601dc45f40338cd21b02008c0470d82118429680ad031a144402f86b50d5a1acc30085650dde196c1ca811b083a0af424b818f00220fcc019861f054a15d202fc511008e1b04230852d015a063402f85fb0bfe164c32d811b0c8e0af424b80770aa9017e02386c10cd214b2023c52d00be152436f806f008e1b1a038c79b00521b0a023c2b3031a0e542fb85f90bf617fc39885c90b26196c323807108b214dc27181eb0666011a038c18d0bfe196c32385f70e620af424b83ef086901be23886b880c31e6c014405f84b614b429f81ef0d8e017c35a860100e1017e29f825b00c207bc363845b0a5a0634288813f0a7a1e7c29d847b033e17dc2fc85fb0bda17242c9856f00be0ac4199804709b21a4430b85c30b1a1294177813905ce0bb407b855301621f9a023c26704c6011c037825504a612bc08d419f87061532038c3330e150186296825b0a7e018403886b480c314b412d853f00c2197c038c6010e1607bc0cf4061831a144432382bd092e01842fc85fb0b92164c0f786c7031a155403b807d00e2046c05880a1066614ec133826109b21fc20f7c1ef072d01860c6870b06660af4114806084b71b0c296825b0bee17ec39885bb0ade0ad42ae456f8a7a153623b86d90a7625fc27b854c8abb00bc11c455587e6188430f860310ce15d212dc52d031a14fc1ca829d05561b1c278825b1089153636e84d10eed14fe20786cc8a5b017435b4507850612fa260c8bf0a7100ce24b811b00ee0fcc01984238ade189a207c1250da507ae29d81eb0a7900b6016811a8713100c1c042e3855607643c2838c848f18fc1b186eb0bf61b820f5c47b117d061e0d3876e824b017435b86db12821b5a078c475071214f206bc17505c502f60f48217048d024e226861280bb1b6c36980f100ba02f409281870126035c1b4840f0b421b020c3c18703d60594241418781aa20ea06bc0d501ae0d8c0c384230d9e11dc3b0874a88470354211845901ae061c1b1874b08e607ae41781ea824b017404984410da21b642608187024a0cd4260c6c100ba03c4207c0cf0f4503c607886cc824b0da444a839081e303c4296836900ba14fc1b4878d0a0d03c6296836900ba110436c84c101e20b7c09242e38aee156446c82e284fb04a407188f482f71b0436681ef1259049642b85d30d6a079c30085df0be609f202ec6d70da614b402e8369017a043c372832f06aa0d4c36086c705ce258c37e85f70e0617b4398815f0f5a23a419385cd026609542ae80f480bb0174366406182f614ea02ec52d06d2018405e82df00ba1b6423b83ff098203c407181bf081e17542fb862b0caa049422d8554824b105c249809b02e20104092440f88ee14b41b4879c80bb14b41b482df00c2017422d854d0baa17dc1af880b081e029c2aac8710eba09f20dfc0bb07561e441af405d88520da416f84a900ba17542fb862b0caa105415e81bf0bc617bc13e41bf911606fc49a42bd88f625c213ec3311292)))) (q (q (ReplayFast.packedGroup 6 0x1e52034c6b70082007400186cd070e0174232844b0e320184005821500ca0afc363825703721b740b588bd125501960cd88e280c3034c1d9403380061b0c00e86cd070e1adc02e846508960d8c19882e112d21ee433386df0baa176c253874504c217b437980cf06b20ca4360825d083e04d41d484ed096d007600e86dd0dae000436f83870d6e01742a1844f07f2134401984ef0a4100ce2a1850b0e2e119c251401d8dae000436f80030d9a0e1c35b805d097212940198543003a1b4419880610082135c1fc83d30eca0ea436381e5119e176c37984b509c60a3a00ec6d700021b7c00183870d6e01742a180330972019402084d707f204a43b2801d04ed019635b8061870e113c02e40338d6e000c366838700ba1b5c36181e100021b7c2a183310f7217542ed85ed0de6229c3cb86c100021b7c00186cd070e1adc02e8261006609741b182e106520c9c09a84db09d900ce1c3835880070bc400186b70dae03541c3873700b9000e366836300061b44019801100021b7c13082e706a61b1c1aa86c1065e121c03080690bee060c1c8838f02ea0a842bf80630ca61a1c2d980790d6a17ac2f9806480f314ec29e850907aa137c26e8481064e0ffc3ae406985ce1c0c2f6873112420c9c29d828509be019428485b50d0d0186173800110d217dc2f6873106da0c9c194853b09be04d42e140338022000436f826106a61b1c35b84b90066097c361403385ce1fd443440038d6e1b341b182b50d6e000400881390d6e000436f80110d861c1c2fb87310a7a11cc1fc844f049900060308363000618fc1388331048e0b842ea817f02ee17b43988327065215cc29d853d08aa00cc27d800080c31b340348071010e12e403c842900c21b44008848706d2000c03482e70fda0cd42fb87030bda1cc41b783290ae614f409a81cb00c9021e034808700e31b041aa8070810f018436e86d106d2000c041871f0fd901e603086d106d2000c36c80ef00f212e417387ad110217a438185e508fe18a42fb86af103e06242b983dc80f3018436880030db203bc0b786dc80c301a4361806100f21b02030c35500c101e600180690d860d8c3be86c7056605fc0568341072a17dc398848b0f961b72034c01100d2000c15b810f08161b441b483670dba01e436c80870d8211a42798171072a17dc3818731124214ec0ff808e810f0d9c36e836900060adc0bf83950bee1c0c3988443062901e603486d106d2000c15b810f081603bc14c86c108d213cc3d681710e0901a61b1801100060adc087840b00d201e404386c108d213cc0b88197072a08842fb87310a76023e27b83bb099d021e1b1806900f2004400187ed0bee1cc41dd84430b3614f203cc4b90022121c1858003056e043c20586d907fe01e4360846909e605c40cb839504ea17dc2fc85fb03fa1cc42c985bb0a7a14ec23f84fb010e1bbc23188750226131c2d780f0810f207c08c802f07b901e600182b702fe1fb4056818f0bee17ec07687310b2614f429d885308fa22fa034c3630022000c15b810f08161b74041868f0d6a0cd430086c1072a11a44a1400386c6023c00180690bee17e42f68731034e1adc36086c30f32077c366406986c600442438087011e000c02bc6c100ae01a436880f7066225241c7836500f205ea034c32f06ae0e3c1c886c505760aa4173819302a6055a02bc2b30c31000e1588387010e01a4047836300221adc36082e7034611a417b85f70e0617b439889210a7607fc27b800306aa03340a8814d025e0ca41968333049e1b1c409878700ae031409d8269053601aa17bc5110dc6241442f86cd019a2552158c0870da1015e4ab8056848b1c0c2f6873112ee16c4041806585ce0194490408f810e0d8c36882e7066a023c17b85f70e0617b43988921064e0ca42b980830a76071426f8135041e180c2d7408f866a021c36882e706c60adc1c785f70e0617b439889210f5a0c9c194853b0402023c26f8135048a02dc376400380061b32122c363066a0adc1c785f70e6214ec04386d105ce17b419384df06521c0c3d6808f124208042fc82ff0022121c12282590b8a21b42a941d38e62159a0adc15b0a7903de36186b70dca1b32043c3630d6e021c07b85f70bf217b439881a703a6077e19882b105c2202c3dc853d064e0ca405d81c10635074e36087a50d9903de07b833106c60044243808701ee0e3c15d82a902f7077c1c840f78d6e03dc0bd86cc81ef074c04386b706c60e3c15980f682af055c29e40f781ee1b1a0efc19302ae0b8429e81538cfe054a0bdc32f0f4a05ec33c41d3810e1adc008848706c61b0c36087a50d9a0cc442f86a705c217dc2fc81d303be17b439881a7065214f4158831b82b61a7a043c6b706360bdc2fb85f90e62069c0418087128a1b3217bc33506c60e3c159839102ea01e418d86c70efa1b3417080b905ee17542f68731065214ec09a88be86370d8c3618335056e0e3c2fc81a7128a0cd435b8011090e091415a415787220e3c03c8156860f0ffc27c40d7867e035a01cc23f007101de15780768073087401c42e3867a0b8a17fc3770c950b761b882dc84c3150c130406f86ae01ba177c43f0f750b960d587d0857b14a420d42b58d8e06dc36642b1814e0b9417b42a582fe02b408a418983120aec1ca40f78d8203dc3664087810e004202bc15100ae) (q (ReplayFast.packedGroup 6 0x74c0e641eb835607aa14dc2e5104e0c7a141c28303320b1a14cc3af084d0a5e0e880fa810b1104042428f887e19ca09dc08302750a2e01d812a82fb209c3c941178236045c0be880085130b8419c82f48507008c1d0837b12b90a0610f803b104d09de41383a482870d0c0a1427181c619ca094c2af025109a61cd83231045098607e834f1046237a0aec33905f502261d1828b02c20224035407584120b7c189883302ba1f0c49b827b00ea15b212fc28b044504ee19d813a84af0d0c49d424d83b2063a123c47b0c4a124a122c0ab112d0426084843882e712e40b94239897223fa05ec0bd0db908c614b86dc845b0bbc36e422791de1b72112c4250db9088647286dc8013002436e421f8fe61b7210ec92b0db9086e47686dc837706ec36e421788761b72109c7a70db9083e1ae86dc8417222436e41ef84361b720efc4c50db9076610b86dc83a7087c36e41d187761b720e5c50b0db9071e10e86dc8373134c36e41b389aa1b720d1c4d10db9066e25c8224832f12e41134193899e1b720c7c4cb0db9063626686dc831312e41de41838dd21b720bfc70f0dea1f920bdc3390b0d04f61dc860f041d02be057888c812f025c09e4175808204040ba877112b905de1f782b90a3d047e4ae811f0ee105d6223882082e70ff403384d711fd05c6170832a82df0ddc0e9416b81de2582075c0eb02e604520adc4610b3105661d383a306fa208a08cc62f023101960c0806480fb062c017849700fa08e2037c46d075e23c2007c0ef01660b7c31586350e06177c2b2892506260be408b811500de0a0c115800f00e701cc2b4415785c20e020aac1d9055e0bec2ec826681f703ec21c415388d6076a09dc329064e04c4099869a806703bc019413989fe081c261412983b208c2092c0ab1211046632c872a82271d7c17d40f18c0e188a076c37502b60ca2074c2e103ca0cdc17a40dd86e60c9c140853a81af0bec332859c81a710b421580f307b9030e15780c2803b116c209801c80e301c436640c984a20a22062c4b507560dfa061c1dd0461023e0e880878406071a037c155125d01a6059829301de175a016c5d503fa1c52013c02b02b1007643884b280070c3c188820d04162002000c00108160e1c01386c1129a007400186c700de152429883af00b2223a001c01d0db6000c0c6802d004e1b0400e86db0002000c19980690db210fc2d4402d8d9a07941654027803a1b6c000802708d6253a013c001087e259436c401d80020046224895080031b5c00086df0006007436883690022150c1fc80270d8211a41b586c7005a1b3406483311136233c36c86eb088617ec04384a2805b0d54130402780021b7c368801107f2150c1b4800302fe02b401386cd01920b7c19888cf0eb2175414e866d01ae1b1c27885270a46135c26884f70d860ab436e4027800605fc00086df00220fe42a1836904c20cbc1a986c705ce009c04784ef01860e342fb87310a8213dc29084d709a21b0c2fa86dc804f110c2f080ef0db1007636b80010dbe000c1c3801d06c6009c36681250662150c1fc80c90c6e1bac2fd802d0d8211a41b584a30d8e021e0b880d3071900b600186d7004e1b341c3812500021b7c198854307f2032431b86eb0bf6176c37985d50cda02cc1b1801d02fe0e3401686d9010e1b74062861c81af0fe42a180d389de030a062c4a5053a00ac06286c709e2149c29184d709ee12fc11686c2818b0b8c06186c309c6135c40e40278dae000436f80c50dae004400186d700021b7c00e836307f2150c09f810f070e009c36c808708ce150c25181b300ce0224277850f0a45023e1fc8543011d030e14e82ab0a4e135c361408f88e607ba016c3ff000618dc2ee86330fba0eac48e8597054a117c0748871077d009e00086df07f2000c130832f06a60d5436386c1005a1b0c26b8026805b000c056817f07fe0aac1c685f70bf217ec37788750b26115c1528735005a03a4442855710e2094427485050b05007636b80010dbe007419780c2803b1b5c00086df00060e1c04786cd024a150c1fc83630192007431b86c10baa1bac23487310bf60e4429e817108e6127a064c6cd0f5e079436186c709ae1d92047c6d700021b7c1b1808f018b1b041aa80c384c20042047c00302fe02b41c885f70bf217ec2c9811b022a004407186ef0e6202b422186d90a760ffc415876701d2117c1d5855710ea141428188850dba00bc2b8408787761dfc26888ed07920ec4005408385da1972034c36300d101e602e86c280d3233442b406581561fe2030c0dd0192002a02ec73d005100ce05583e4803b05fc05587850721000e1c380030d9a1adc02e8033003a1b7c3d781e50d860fe436384d711b5015e0618818803b00cc35b80030d9a0e1c02e801d0896119438c806100161ebc361804103ca01a436386d10662015c36e84d5017a084c14e87170f7a17dc2fc8703034e1eb432886f080af000c36686b700660e1c02e87af0d8601a436883690662121c041868f0d6a0aec154860101ae05ea019c6b7070e017400e844b08ca1c6401980610082002c02b86df0a861d4c0cd807880af000c3668033045201943688369070e1adc02e848706621ee416585d50dd61cc42fd8573048a015a032c6b7003a0e1c02e846508961c6401980610082002c032807900d21b7a03cc4d7058a) (ReplayFast.packedGroup 6 0x14da00bc441086d003600680170469040e175838881830ad41d14091835e0b2c19883a306fa209c24281ac811302241d04071887e01c2045c1b303b1020623a8647122601ec123819080e30744339843302da0bd202fc09101de102202ec04b0092013e173813a807f140c12a84e10be60c9a01cc6c30552001c0e380070d86017c154817d025600e40c48769069208f411f805d05ee0f6201cc00705e21b0c02f821903fe0aa4081817d02561adc03887690692060c0c0823f00ba154436b835b08c204143a58473086e24041e083b5007222ec36f40398a8a08e2003c6c302fa040c02f800704320c3c26b83f7047100661878152800f1b0c095817d02060aa402f80070dae07fc35b86df00320d340ce812f102200e40a4887b0db100e636182a9069a067401c86d903e20d340838531009d00e602f81ff10f605f200cc219000e1b7c36b86b7025e00641a788d5073d006636386cd0d821adc05580c0800f1b3410c8007003200e401f4019861e006436384d708421b0410c803904720e94045806b02c2059419c82e103ca05a436c843d078210da01cc30f05ae209a00cc34d102213c402988270102022c01c40078d9a0b8436f86b70166085410c81ff09fa05741ad803f000e002c0a4808d0db20ffc44186b50d5a177c377858505f20f0c3b380191005001e05980c1107e1b1c33b834d000e177c36083391095057636686b7016606c201fc2b5007e0c541d2405f8d860aa4095817d00be057436b86cd06360c741ad817503631b7c36682e1094a122c35a86ad0d62177c2c285d106be0be40eb830682eb205c4134113866e0794089415d80be1b0c154810302fa04ac35b815d063900fe0d8803e82bb209c40b812f8d9a0b84413835b08161b7c0ae86b50d5a177c2f986630fca1b1c1a681bb06721b044a681a500a205440ba876d025e07a413541bb85c20ca4097817511d61b020bac34d08de069447d415d86b6122a02fc6c30552017c0ba86d680bf1b0c15481bb00be1f7c36c817d063a0c840ae81c7869206720ddc7690551040e154817d0d860b5416486df0d8e040c11d87690375040e361817d10460b2436382d50dbe040c0c181bb82e61b320c1c05f0ed105ce17887e50cd6177c0b9417d85521b0c0e381b3043e0df44138823102905d61a4805c82e703a4366416992f202e43c4412b8d8600ec154411f826a04c43a34035806a23f207cc37d0645030617081688077047c0d0803b019e0b3a01dc11f045200ec060805f0d9a060c25281750db21b5c1ff80f912ae07240f482ab0d8e1b7c3f281570cc103e608f81a1030605d436c804101f20cfc095815d904e0c6440b84068257047c020826101f1047e114803b0182017c3668183094a05d436c81cf0d82047c36b83ff017203f40ab85d4823f08a401d80c100be1b3417081830816047c04d81bb039207a415586c702d21b7a08fc44d02fa07ac1bd879281f31dc44ae8122818305d436c80410076073c060875b01f21b3436b877112ba0564091809b017e1b044bc8635023b177c07ec2e102b900fe15a83a48077047407e803b02561d3c08e80fd023e056201dc269023a00fc01d824104ed056602082cb0255047e0c180fd007e04740ac811f008204ac2268173074a0b5436a83ff069e1da435f82210d9505ce413839902e61b7a07ec269043200fc07e4269807e04740ac82c710460e6419140fd81fa0c643e0806a823f047401f8269074a047c4134269807e04740ac82d307321e4a08ec2c30239047e0c18041007e06ac16987c104860c6409587270ea100fe15a803f023e085410c817d12ba09a436c818308ee1da42a286cd0376255c36f86c112f224fc315426982020a2c083417d92ba07ac3df8126823f09a4121803b02f900fe020803f04d2090a01fc7510e9e060c1658041023e07fc10c82ed01fa00fc43d86de85db08541ff8183024625bc4ab86cd0d8208864bc82e10c560bb41c041bb80ae1b5a0b4c33702d1060e0e387c70416019c11081830a1a06ea163c243023a00ec13b41ad835a0b1c17741d983b20ac219fc2cb10750c3603d819109250b0e161895c80f701ec249418f83fe0c34218818e85db1cc40fe84770a5210ac25d8882859f0104226812c80f701ec248419d856a0564176819d10460e8215ec0b707560af40f1429b92ba04b2027c2cf009e09ca083c827100a041a060c0c101f20a6a078c61b0de612dc078851e82070df408142d785ae05ca19ac4f70e7d0cce42d87a885db209c0d88158826704cc09a86ec859b0e841d1819d10450a4616687d884db05b4176408184e609b40408163052201aa198c101035e04ac01e88270fc10cb6306864c8637249c36b4313856a0c4a141c28300450c560ce806a86270afc29b42e5859606bc1724311867604ea155c4d705550a5e2238296861f151415442f7890e11420dac48703690bd6243848285df128436d42ed893a1b6a172c4a30db506b60d686da836306c436d419d833a1b6a0d7c1af0db50b8e22186da8597113c36d42c787f61b6a162c3f90db50afe23386da85770fd436d42b78a861b6a0d4c1a90db50ad62a386da8567112436d401180221b6a158c1d103190aae16a863a855300043694281868a0c1208ec95d043204743b841838502060a152c1d1116903c61d680f107e10a8627b8192839b))) (q (q (ReplayFast.packedGroup 6 0x104165810d02b101be320806f0c71011e0bc804680db0d6c413806d086903b610c81b481c30afc12b40c1835e087c06040df8342048c3e6814a80b7252c02c8150808704ac4ae402181c60a3a00fc37101d9006e37586651185004e19b86cc800b15140d1895307ee00142998545034600140b281ad01be09dc0dc80210a4e0e740e5806b0692001c08f801f0036016c447804307a2111c0094043878a010c07d80ff01c2049a00dc3b107d6006c1e6411f83a2007a010c299075e0fac010805a81bf14d4002403786061ce4121802501bd007e36b86d903121b32002c1a30a8a047c00f8005006e0fdc277895304ee14dc0dc81cb07be0f3402182830446063201bc1a30a8a0fdc2778277006e148208fc54503460fdc277819f04ee047c0dc8521006e086c1e483cd031a08c409081ff0612022636186d104e61b3201bc4f7051a151400383b503a2022200fc28d0a8a068c003800b003e00dc1fb84ef04ee148427b818d076a022604486d70db21b4423b88af06e20ba201bc3f70346001c2a284ef076206e4293852104be077c14182f70791007e2a2828d0346001c0e883f709de096c1d88521079a007c0dc8527039600ac01b81730562088c3b480390d6e09bc36687af03020d0c3fc428d8a8a054a044c82701110a2e2a286cd0692054a144c2df066e0bea07bc6cd069203da143c1a1074d06e60dc87da84b706b44ad853684af06b429b421783a210ca0c7c1e10f62235a072c73108ee03940fe870301de11dc43e818f101106d602c8216822f02ac08b413f827e06d206fc13f01bd038609f80e080b704fc02d414b82961b020a7c14f0d8105360a686c0832b0654360405180a21b02065c0cb0d81036606c86c0834b069436041a183421b020d6c34f0d81051e1a386c0817f02fc36040c7818e1b02066c0cd0d81016602c86c0823f0f7c29b40ed8676047a03ac1e100e9013e19d804e80bb0cec02e40c988c2051a043c2e102a60cbc00386b70156060412b85d50bba176c2f680870ac6158437984a506c203b406486f908ba06b43a3408981120c720a3c0ad0302051a0ccc42900821d3c46e88230332096a140c48f0d22147426c851e84af02ac12b427b8d9a1bc4368415182a21b0213cc2e70b5904be3a4812f11e909ce19b827282f724841f1817a84ef0ff416c4245848a1ada0a1c1430d9909ce38683e31241035622680d484b30d8437641ab8356082a103c3270652096409a820684df02b405586c884d7094c12a86ec800f001c15441ad86ea047a003c2b709de0afc0d682b7057e0c4c1a486cd05c204440f289030d820cbc35b80ab05f617542ee85db0bda165c31986f304d2004436b80b108ae03a4301837106e60dd4368857710a6001a134c4a709d212c208fc32711d2094408f41d9865e0d3c0ec86f0846b173c32040db81b61b0206ac0d50415081e1eb85c6819f033c360418b840e1b0208bc0eb038e045c46985688237062c469811a80330cf400c40978082135c04981fa80330d0c00c86c080ab025c02a41d981561b020d4c1a90d81071e0ec851b04f209ec3bc40d580ce0352061c0c3038e0702029c16500a625741bd82350741092e000819f0da500b60168292846f0dc411b408981120c7a0c1c1830495029620180a5082d097639f859509f61454349865b02b5046608c882a82c30eac0b040b1875602c43b1421f874e20d4146821e833f067c3634035806a1b1a00cc25d0031098614886c684930a04363424790721b1a05ec0bd0d8d090e12e86fe83eb07d436341b7836e1b1a120c77d0d8d08fe3fd86c682230444363423b84de1b1a11cc7a10d8d07ee12e81fa80a30144363423585821b1a110c2c90d8d016e12e805a843f097416d405980b21b1a10cc4f50d8d07de12e81f6842f09cc363421589e21b1a0f4c1e90d8d07b60f686c6840f0d2c3634203868a1b1a0f8c6ef0cc6105c294885481db00bc42e40c98cda21cc14f820701da03220f7c8a9107d06762308477033907ae020824283b30a14143877881170a5c0e881b301160f3c00541c983c20a22006c209055a078433b85df0bd617043ff800d00e9067e27a834d0a8a0b440cf8110838f07fc15041c1855e22920b8c4eb0d010516173838082270b8408940638672018c3a385c708ba04d40a285a30b4e17b4375817105fa070412c413989fa0fbc23b847b097a12ac2bc8713027106ee36c874f03a21fa20d8c3ff01de1a0c3fe41ad858a0b92092c1250156247a0cec62d12f1065e252849b0a2d062617083391121003e059847707fe21f40778715001e0de442787230786062c35784c083071e540cb417d85ce0dc41934175895a080c473405380a61b1a0b9c2d10d8d05b62a7884681830d240d780c082cb0d343634161894a0c1a0a1c0ab028505260a4849682bb11d429c414988a61252099c40308021bb2076c2870a0d03a619d88e9010604ca037c5df0cc6092200cc6d70d8e0524369806f02ba004403886c70d6e0d3c00880190dbe1b6423b84eb03ca0cdc170887f01d21b442ea85dd0bb605f42f687310cb6158437980dd01da030c3c581f3042105761a7801902e61b7a0a4c6d708de1b3406d829880df01bc36b413b80721b42001c56906ee000a097c47301c6085a095c1ef0c75041e3f787b6815302a428c40d581aa00f414d4105856a) (ReplayFast.packedGroup 6 0xc36681e506860b7c05c82fb0baa176c38186f30fca00643618013068604ec018802d0d6d00c600086d3035e1d040ac40198d86000c3668013068604ec16f81e50dae02e417d85db0de61f940d981690db20064043402d805a1b6417182710f5900b616f83ff005a226c38e8069037e11fc1bb807280331b3401886d6802b06cc17181d1054a0ac4180823d07b1004e00086d3002606a40d682b501c20aec1f4805480270004369801300be1b340f280130816000c275894d003200ec11482af00ee07dc00d868d0b961abc0e0817703f2098c1338501049e15e429e80150da20a6406c80c7039a002a00ac2df06f2063c00a804c80771b3420580010da6000c361813b00720b7c01d810f02fe1c3c0d985d501ca011636c81b5100d00ee36186b7034204aa009c00300021b4c00984eb0dae009c03b82af019a1adc01d86d10ed21ce4117800903a61c040e8819306b60cd201dc003055e13ac01d86d908ee0ffc43e816b01de0ddc1bc86410c7218f4350857f0ab2170430d804501421f52022c3ff055e13ac427828103e100ee001807703a200ec2db8689018500ee001807700cd009e0a386c30ed608bc39c40138026009a018c0b303ca000c275803b0ef5004e001810f0d9a079436b831b00620114157806f0112004c31b408983ca13ac2ee85db0c661584379861b078604a43c581c109ce0a1448b406f8a560eac16f87ff0b7a17542ee85db040a080438185970c661bcc0c481790a31011636b810f0d9a0c6c00181e509d604ec0a0803b8baa17742ed87030e62165c31986f30c360f0c08d81c709ce20a2018c1e5000613f403b807f0275009e35b800300021b4c01d808f0d860abc36681e509d61b5c01386d908ee00c4368806f007a004c0d681a10246037c07180450f6a08d4133406f8d9a079404d80cb044e004c071806e80630ffc23b8003055e079416f81bf0112029c04b880d10c6153c304856b077200c4457855f03e5025e1ff84770b6e16e42df81fd02de198c32d80d3003a01ea044c2df03ca1ffc2de85d50bba176c10281fd0cb615840f980d2804f000c366842903a2111c0dd86d100260b7c15781e509d620940c7801b0bb60ea4346856102e2009c406403b8d6e1b3411480010da6023c0d9808703ca00ec0d080410dae04ec36c81ad05be022404b801305f5025e23b81e5000613ac04d80a70176048c07180990f6a053431c81fd0e46116433186550d5e02040a7408f8d9a079400184eb0d1613f43db859f07de1984151866d0e621fdc0478883076d023e308857f08f6145a044c47700021b4c0d085d503fa22bc3da83b501c6231c09184f7049a032a043c1d10d6e10a43a7804107b1000e001810a810b0cec135817c80cf1cc4381874910921eb2001c0030dbd017e06d87388007017c00086d300060bc41a4828b0a8a02140338229006d019e00086d30692151404286c300720b5449e83a102c60e14033813e810b256c0ed405f8dbe017c00086d300060d242a28005018a0a0c368810f05e203dc104837105ce0cec25280850cc21c0c2f6866d02060e0418b832902ce0ffc09883b70f0203d2042c10f05e203dc25281dd03c609a407485f10e7219c42d6896f037a19ea02fc00300020334369402383fe03e2003c1a1035a1514011400380061b34044834303ca000436986df0dae15140028007010e08dc02f86d080cb07944538065023a19aa02fc4a50dae07943a8805f01fa026c05a806509d2025c2598661011e055c44380850db1025e1d4889280cb028c05a82e10686079445386610cd617b404785cf024e154c426825106220dd42ac405f894a07942ed86f309660ea4235841e800f1b3400086d30006031417086df000a129436b8089068604ec1b880070d6e02ac0ec83e50baa17b40ab817d0652095409a805f0c2d001e00086d30dbe1b0c16a809680071b3404480010da61b7c00380050006129405c81e501fa044c2ea85db0756023c0ab815f0de6100c12c40038dbe001c366808900021b4c002846101720d0c0f286c302760b7c14481690baa177436c87030b2e158c09986b701d6032425480650092000a099c4d705aa1d3c02082ab033207ec0ff802504f900f601e820a8113000436981ad0112031636f828d0dad022604486d100021b4c0d680c50d9a1b7c2a2800505061adc29583ab094a1b3400987c905c224cc2ea84e9011e04cc0ab410b800e1b7a044c0c50616000436982290dbe00141048088818b1b3409d80010da61b7c36182d503ca001c2a281ad000a0a1c0a984a50d6e1b5c18d81410baa17742ed86330de60f0c2f687030d9a0b7c0f2801306e21eb4194810b0206020c1b780c4836b1b5c36c843f0549068e06c800a833f07a402b418989120f0c3a38801045612320a4c2410d8504560d988dc81cf045407388010aa6046c1f781491155060e10484a505be07843ff85bd0baa176c33686f3055a144c258415188c202e43ff85d50bba176c38186330ac21bcc15e8074829f21c4258407f894a1dec2ee85db00fe18cc37983c3091a02c442c8616819b051c0668304829701040d98751059e2384411804282831b3409d831b0ef504ae06782ce824f09940a0832a82431eac0c140cb819602fc005411f888e089202ac2bf02a201540a7406f80de1ed2086c20300f103fe0db86b681f7)) (q (ReplayFast.packedGroup 6 0x7f40af86f309ce182447c8018800b000c07f86cd002a102c004800701721b443ff85d50bda00043698151000a1b7c2ed86f30f5e123400840198d6e00540dd83b9115d001e35b840b00021b4c0d080150012000c07f87af0d9a059400c86d1000e1b7c170802108b6008c0d3866306be0be4053801c804700542dc86ad0b9a008c036839e8047000c14e823f004620da010c0150816002435b80010da60064368800301fe1b3417087af02ca00840d3866305f2026c2088585094a00f406f80510415008635b80010da6005435685cd000e1b7c2b9865701020c34036847712bd006600086d30006006400fc6df12b6044200cc00301fe1b3416f840b002a00243d7801f10f200640d386630ffe029c1af801c80331ab400c8748803f000c07f86cd05be12a400a840b00121ebc00f86ef0cc6061c20a84110002005417f858510e211d42be8749026e1acc32d830c803f000c07f86cd05be12a400a840b001200042f185b90cae1ab403a8019092601ec31282ff0321006635b801508e611dc36c874f042d0046170833900060dc40bd817d04fe004200ac2bf00021b4c001816504320412009c221022900460e28206801f080c124824700c1002e06381a280131b0c0058003002a000436980050dbe06cc09d80090d6e1b5c00786d903a20dc4107400b80161b7c27e800300021b4c00486b702761b5c1108013002200560a486cc80231184056818105be01fc25481d70021004e27e86b70006059409d80270d9a02cc03f81cf01d9004623080110d3a10741e1841902c219dc33685650bd61a2408b4011894a18ac31a86310c5e19b42b2861b0cb211e4073400b80021b4c2a28003042a0fdc13040098d86000c0db86cd0dae004400086d3044200240878041036600d431d8087017a010c09d81ff0db2002c16f816508ee0e7c1ad801301c603cc09180bf033a25e444f81850c560f7439888b0802722cc18b401180021b4c0018009036e1b34008874f02760ffc23b82df032d004600086d30022118400181b70d9a02e411080090276004c0e781e703ae07ac0ff883f0cde19d433886ef0cb61abc052872d02da122a009c0010da60044001800909fa06dc366813b01fa1aa443540118da6000c110818b0342010409680cb03d203b2004c6df0d8600e40b984d702ca1514002804102420e82001c0010da60064009801100060054368873901aa01840388008802b000c0098011002a1adc00dc87f0059005600086d300321cec0094003800601dc00a401380021b4c00d80030a2200641a480150dae004c114801f0da200841b882e7004a1adc01d86d905c6074445a810904860c22012c2b506920302010c7eb0005007e15a8349012200da00dc01503ba000c27582af122a1b5c009846100021b4c00c83490452006c36887690e72090c01280370136087408f835b0db2007c3cf401b802a077400184eb055e245436b801308c20dc401586b700361b6423b86bb00421d2c35a80b7030a17cc027402b8e7e140423081810e96011c23a825c8037006c00a4021800613ac35d801f83e21ab200dc00309d60abc1b8873f09ee07740e88447032607fc00d85b70cc21a2411984b702e200ac068401b8e061cc40974019802a004c366802108160064159846b116e0b841a18003055e077427580fd02aa176c025804901e1006600a802100060abc366859f0026102c00f834303ba13ac17080190d6e02ac0a185bd003605542ed86af00921bcc2e685730f16084200cc003055e167c009840b003e1b4400086d3089a00f411686d9003200a604d81ab0259006623b82e100060d0c15781dd09d6006407e81550be21a342e586af0bbe012c02485cd062207e413185730e8e0c9422e84050b01007e1a18003055e13ac41282df003e063c2ed80b501461584431854a8043004c36680150dae008400980b9003e000c27581dd06860abc00c85cb04ce012c131884d0be20b8407e825104a60c442ed83750ac2084441b401f800613ac0ee83430032172c42685f1104a0b7c2ed86f306c2007a010c00309d6019436640198dd6035a00ac0010da6005400c834900f1006600a803902761b0c00980010da6000c366834305be006415a846b06e205fc01480ab00660f9401086d880530acc35b81af0116056413680fa8033004c366834303ca04ec00c8029024a00b603886d880531b0c09d86cd00260d0c00c82df03ca102c00086d30d6e022c0a586d901360bec2ea87310d75006600182df02fd005609d80390d86004c00086d30dae006417883490dca03dc056802d056a0b341ad82e7067600c400a86d907fe03bc01f862b10561d9c22f83ab00520234438875d010900fe38185ed03fa23d40be8083085e094409e403b87fe22040d8852f08fa0ee4253860a802b0d2400a403180260cec09d82e7015a000c27584a5007e00c436c83ff04f21a5c2f883ab01d100c619d800309d610a40188661020d00c625284fd05ce17b43368731028a0ca43fb8541080204c41db832d090100b609d800308c2060401683710676011c3a584750062168c32a80c90e5a017445f85ef0d5a21aa018c18108c20dc43a58475008e0cec2f6873100ba21ac2b98865019214542d2865702b500b6230813b00061294275837105ce0cec01f833303de1d2c1f7820d0af1006636b813b0026) (ReplayFast.packedGroup 5 0x21b5c00680090006002c35b400380060aa40b28001018a13f400a8039001e1b340f0800506720b8400386d908ee220c0cb86b50d5a1ac42ef86630ba20bec2468175016a221a006c00900161adc00182a9001e1b3400282e1067200e40f080010ea200f400686b50bbe00a417d400d855200f43ad8015045a1b643cf835b01260872005c003055200040b280c5001200e400a80030552003c3668005015606040f081c90baa176c19c82e105e617b439886f3005e03742e6848d00c5002600086d70da2002400586cd05520014000800300220594062818309fa02ac006401180221adc15480090006059400080c509fa002c36686c304420014020833906e221ac0f786b503fe17cc11c817d00ae093c11d40118012000c15481650002031427e800b000a1b34055833910d61aa413d40098da2002c3668009000a005400886b7039217541b887030e6219143cf853d01c61b64239801680131b0c00486b705520004001814b033e004a005c2a90002000c08682030da2002c43c80c48017000c36880ff0013006c00a4007888204040e18604800b0aa40018015000e0024002801908d6003c36682e100721ebc005801d0f6e24a4330866b054e0ae433687310bbe05d42e680af013e1bda00ec4a505c2005400f85cd0039007e35a86ad0bbe198c46082f8803b139427e80150ae6145c0ae89190af2214428e802f12221a52005c00304320024001800508d6016414c83af0016107c1f581d3078e0f040c640198006007a008c01510fe11ac08780010089002600a8007000a11ac368887f0f9e1b62003c6b7000a000c0c581a1019e016a002c6d70003000c00c8007000a00540088181015a118408c86d90006102c00086d3001208a400e86cd0ed21ce40fa81ed012a1f7c2a8829503360df417a8212803b00540028011081600240c080ad08c2046436c810f03c2061c33785910cae09140ad849301c611cc09c8212800f000c003801984961b7a003c011000a005420580090da20604056846102321b64173887905fe019c2c7800703aa02a2008c00300021b4c00f8005002a102c004800300021b4c00c810f0d9a0c6c3d782e105f217742cb84890baa1cc404e852b0022103422c845b09e606540d2806b04ea193c3a340198ed21ce40f6822e802300542058009000a043c0f0831b030e1644356848905c202742b982f90bba176c31986f3078612343a34007802a0dc402382e705fe16dc31586550cc201f448d80b10aee232c273847505b9001600180ff0d9a001c05c8015081600243d786b700021b4c0028053061e03f436f85d50bb6)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2296178 : (runProg 6 (evenMask 217) (s2296178,get4 s2296178 0) p2296178).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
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
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h44 h50 h52 h58 h59 h60 h64 h92 h100 h124 h125 h126
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u127 := (R u126 (R u125 (R u121 Z3132 121) 125) 126)
  have u117 := (R u126 (R u125 (R u121 Z3136 121) 125) 126)
  have u109 := (R u126 (R u125 (R u121 Z3137 121) 125) 126)
  have u93 := (R u126 (R u125 (R u121 Z3138 121) 125) 126)
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u29 := (R (R (R Z4062 u60 60) u93 93) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have u63 := (R (R (R Z4166 u60 60) u124 124) u127 127)
  have u102 := (R (R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103) u109 109) u117 117)
  have u38 := (R u102 Z1905 102)
  have good : Claims4 f s2296178 := ⟨⟨⟨⟨⟨(R u1 Z15 1),Z919,(R u57 Z2070 57),Z3619⟩,⟨(R u71 Z362 71),(R u7 Z1145 7),(R Z2404 u39 39),Z3822⟩,⟨Z529,(R (R Z1335 u89 89) u92 92),(R u63 Z2815 63),Z529⟩,⟨Z771,(R (R Z1602 u93 93) u127 127),Z3392,Z771⟩⟩,⟨⟨(R u65 Z66 65),Z961,(R Z2165 u105 105),Z3690⟩,⟨Z444,Z1184,Z2486,Z3861⟩,⟨Z587,(R (R (R Z1391 u89 89) u92 92) u123 123),Z2906,Z587⟩,⟨Z796,(R Z1654 u92 92),Z3449,Z796⟩⟩,⟨⟨(R u100 Z187 100),Z1002,Z2253,Z3724⟩,⟨Z469,Z1210,(R (R Z2618 u52 52) u59 59),(R (R Z3977 u60 60) u124 124)⟩,⟨Z657,Z1514,(R u63 (R (R Z3237 u59 59) u61 61) 63),Z657⟩,⟨(R u1 Z817 1),(R u100 Z1849 100),Z3515,(R u1 Z817 1)⟩⟩,⟨⟨(R u7 Z314 7),Z1097,Z2342,Z3775⟩,⟨Z491,(R u57 (R u29 Z1242 29) 57),(R Z2722 u61 61),Z491⟩,⟨(R u71 Z736 71),(R u29 Z1556 29),Z3335,(R u71 Z736 71)⟩,⟨(R u50 Z879 50),(R u102 (R u101 Z1937 101) 102),Z3572,(R u50 Z879 50)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z926,(R Z2086 u33 33),Z3644⟩,⟨(R u71 Z368 71),Z1151,Z2437,Z3826⟩,⟨(R Z540 u67 67),(R (R Z1339 u89 89) u122 122),(R Z2829 u39 39),(R Z540 u67 67)⟩,⟨Z775,Z1609,Z3424,Z775⟩⟩,⟨⟨(R u65 Z71 65),Z970,Z2170,Z3701⟩,⟨Z451,Z1191,(R u57 (R u50 Z2497 50) 57),Z3880⟩,⟨(R Z596 u92 92),(R (R u29 Z1470 29) u61 61),(R u57 Z2926 57),(R Z596 u92 92)⟩,⟨Z800,Z1712,Z3456,Z800⟩⟩,⟨⟨Z261,(R Z1020 u92 92),(R u100 Z2260 100),Z3746⟩,⟨Z476,Z1219,(R (R Z2642 u113 113) u123 123),Z4025⟩,⟨Z689,(R u126 Z1539 126),(R (R Z3315 u124 124) u127 127),Z689⟩,⟨(R u65 Z840 65),(R u100 Z1865 100),Z3528,(R u65 Z840 65)⟩⟩,⟨⟨(R u71 Z330 71),Z1114,(R u126 Z2371 126),Z3782⟩,⟨Z497,(R u57 Z1250 57),(R u50 Z2760 50),Z497⟩,⟨(R u71 Z746 71),(R u63 Z1560 63),Z3351,(R u71 Z746 71)⟩,⟨Z891,(R u102 (R u101 Z1941 101) 102),Z3578,Z891⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z943 u3 3),Z2126,Z3651⟩,⟨(R u1 Z402 1),(R u71 Z1169 71),(R (R Z2456 u44 44) u64 64),Z3830⟩,⟨Z547,(R (R Z1364 u28 28) u59 59),Z2859,Z547⟩,⟨Z779,(R (R Z1629 u28 28) u64 64),Z3433,Z779⟩⟩,⟨⟨(R (R Z163 u3 3) u36 36),(R (R Z992 u28 28) u52 52),(R (R Z2195 u44 44) u59 59),Z3712⟩,⟨Z455,Z1196,(R (R (R u50 Z2563 50) u52 52) u58 58),Z3884⟩,⟨(R u29 Z602 29),(R u29 Z1501 29),(R u126 (R u125 Z3186 125) 126),(R u29 Z602 29)⟩,⟨Z804,(R u102 (R u100 Z1751 100) 102),Z3501,Z804⟩⟩,⟨⟨Z287,(R u29 Z1025 29),(R Z2272 u124 124),Z3756⟩,⟨Z480,Z1223,(R u100 Z2679 100),(R (R Z4047 u60 60) u124 124)⟩,⟨Z704,Z1543,Z3321,Z704⟩,⟨Z865,(R u100 Z1869 100),Z3536,Z865⟩⟩,⟨⟨(R u7 Z338 7),Z1127,(R u126 (R u102 Z2375 102) 126),Z3787⟩,⟨Z509,Z1288,(R u126 Z2794 126),Z509⟩,⟨Z758,(R u63 (R u29 Z1566 29) 63),Z3372,Z758⟩,⟨Z902,(R (R (R Z2033 u36 36) u38 38) u39 39),Z3593,Z902⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z948,(R (R Z2141 u44 44) u58 58),Z3666⟩,⟨(R u65 Z424 65),(R u71 Z1175 71),Z2482,Z3835⟩,⟨(R (R Z571 u28 28) u44 44),Z1384,(R (R Z2880 u52 52) u64 64),(R (R Z571 u28 28) u44 44)⟩,⟨Z790,Z1634,Z3439,Z790⟩⟩,⟨⟨(R u100 Z183 100),(R (R Z996 u28 28) u52 52),(R (R Z2220 u105 105) u123 123),Z3718⟩,⟨Z459,Z1201,Z2594,Z3961⟩,⟨(R Z621 u5 5),(R u29 Z1506 29),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R Z621 u5 5)⟩,⟨Z808,(R (R (R (R Z1788 u3 3) u33 33) u36 36) u39 39),Z3509,Z808⟩⟩,⟨⟨(R u102 Z293 102),(R Z1046 u5 5),Z2329,Z3760⟩,⟨Z484,Z1228,(R u37 Z2703 37),(R (R Z4144 u60 60) u124 124)⟩,⟨(R u7 Z716 7),(R Z1547 u93 93),Z3325,(R u7 Z716 7)⟩,⟨Z875,(R u102 (R u101 Z1932 101) 102),Z3566,Z875⟩⟩,⟨⟨(R u7 Z342 7),(R u7 Z1135 7),Z2389,Z3803⟩,⟨Z522,(R (R Z1312 u28 28) u58 58),Z2807,Z522⟩,⟨Z765,(R u63 Z1572 63),Z3385,Z765⟩,⟨(R Z913 u114 114),(R u100 Z2054 100),Z3615,(R Z913 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z921,(R u57 Z2074 57),Z3620⟩,⟨(R u71 Z363 71),(R u7 Z1146 7),(R (R (R Z2432 u103 103) u109 109) u127 127),Z3823⟩,⟨Z531,(R (R (R Z1336 u89 89) u92 92) u122 122),(R u63 Z2817 63),Z531⟩,⟨Z772,(R (R Z1603 u93 93) u127 127),Z3395,Z772⟩⟩,⟨⟨(R u65 Z67 65),(R Z964 u67 67),(R (R Z2166 u105 105) u122 122),Z3691⟩,⟨Z446,Z1186,Z2487,Z3866⟩,⟨(R Z593 u92 92),(R (R Z1392 u92 92) u123 123),Z2909,(R Z593 u92 92)⟩,⟨Z797,(R Z1655 u92 92),Z3451,Z797⟩⟩,⟨⟨(R Z188 u67 67),(R Z1017 u92 92),(R u100 Z2254 100),Z3733⟩,⟨Z470,Z1213,(R (R Z2619 u52 52) u59 59),(R (R Z3996 u60 60) u124 124)⟩,⟨Z659,Z1517,(R u126 Z3304 126),Z659⟩,⟨(R u1 Z821 1),(R u100 Z1852 100),Z3519,(R u1 Z821 1)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1098,(R (R Z2353 u38 38) u62 62),Z3776⟩,⟨Z493,(R u57 Z1244 57),Z2753,Z493⟩,⟨(R u71 Z739 71),(R u63 (R u29 Z1557 29) 63),Z3337,(R u71 Z739 71)⟩,⟨(R u50 Z880 50),(R u102 (R u101 Z1938 101) 102),Z3574,(R u50 Z880 50)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z932,Z2117,Z3645⟩,⟨(R u71 Z369 71),(R u71 Z1161 71),Z2439,Z3827⟩,⟨(R Z541 u67 67),Z1341,Z2839,(R Z541 u67 67)⟩,⟨Z776,Z1614,Z3427,Z776⟩⟩,⟨⟨Z141,Z973,(R (R Z2191 u44 44) u59 59),Z3707⟩,⟨Z452,Z1193,(R u57 Z2499 57),Z3881⟩,⟨(R Z597 u92 92),(R (R u29 Z1472 29) u61 61),(R u57 Z2927 57),(R Z597 u92 92)⟩,⟨Z801,(R u50 Z1732 50),Z3469,Z801⟩⟩,⟨⟨Z264,(R Z1021 u92 92),Z2262,Z3752⟩,⟨Z477,Z1220,(R Z2643 u113 113),Z4030⟩,⟨Z699,Z1540,Z3317,Z699⟩,⟨(R u65 Z843 65),(R u100 Z1866 100),Z3530,(R u65 Z843 65)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1123,(R u126 (R u102 Z2372 102) 126),Z3783⟩,⟨Z499,(R u57 Z1251 57),(R u50 Z2766 50),Z499⟩,⟨(R u71 Z748 71),(R u63 Z1562 63),Z3352,(R u71 Z748 71)⟩,⟨Z892,(R u102 Z1957 102),Z3579,Z892⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z944,Z2135,Z3661⟩,⟨Z410,(R u71 Z1171 71),(R (R Z2458 u44 44) u64 64),Z3831⟩,⟨Z548,(R (R Z1365 u28 28) u59 59),Z2863,Z548⟩,⟨Z780,(R Z1630 u64 64),Z3434,Z780⟩⟩,⟨⟨(R (R Z164 u3 3) u36 36),(R Z993 u52 52),(R (R Z2217 u105 105) u123 123),Z3713⟩,⟨Z456,Z1197,(R (R (R u50 Z2565 50) u52 52) u58 58),Z3885⟩,⟨(R u29 Z605 29),(R u29 Z1502 29),(R u126 (R u125 Z3193 125) 126),(R u29 Z605 29)⟩,⟨Z805,(R u100 Z1753 100),Z3505,Z805⟩⟩,⟨⟨(R u102 Z288 102),(R u29 Z1028 29),(R u37 Z2278 37),Z3757⟩,⟨Z481,Z1225,Z2680,(R (R Z4076 u60 60) u124 124)⟩,⟨(R u7 Z707 7),(R u126 Z1544 126),Z3322,(R u7 Z707 7)⟩,⟨Z866,(R u100 Z1870 100),Z3550,Z866⟩⟩,⟨⟨(R u7 Z339 7),Z1128,Z2382,Z3789⟩,⟨Z512,(R Z1309 u28 28),(R u102 Z2795 102),Z512⟩,⟨Z759,(R u63 (R u29 Z1568 29) 63),Z3373,Z759⟩,⟨Z904,(R (R (R Z2034 u36 36) u38 38) u39 39),Z3596,Z904⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z950,(R Z2142 u58 58),Z3668⟩,⟨Z440,Z1177,Z2483,Z3837⟩,⟨(R (R Z572 u28 28) u44 44),(R (R Z1388 u89 89) u92 92),(R (R Z2881 u52 52) u64 64),(R (R Z572 u28 28) u44 44)⟩,⟨Z791,Z1641,Z3443,Z791⟩⟩,⟨⟨Z184,Z997,(R Z2221 u123 123),Z3719⟩,⟨Z460,Z1202,Z2606,Z3963⟩,⟨Z626,(R u29 Z1508 29),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),Z626⟩,⟨Z810,(R u100 Z1799 100),Z3510,Z810⟩⟩,⟨⟨(R Z294 u69 69),(R (R (R Z1075 u69 69) u93 93) u117 117),Z2330,Z3762⟩,⟨Z485,Z1231,(R u37 Z2710 37),(R (R Z4150 u60 60) u124 124)⟩,⟨(R u7 Z720 7),Z1553,Z3327,(R u7 Z720 7)⟩,⟨Z876,(R u102 (R u101 Z1933 101) 102),Z3568,Z876⟩⟩,⟨⟨(R u7 Z343 7),(R u7 Z1137 7),(R u63 Z2392 63),Z3809⟩,⟨Z523,(R Z1313 u58 58),(R u63 Z2808 63),Z523⟩,⟨Z768,Z1584,Z3386,Z768⟩,⟨(R Z915 u114 114),(R u100 Z2055 100),Z3616,(R Z915 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z922,(R u57 Z2076 57),Z3632⟩,⟨(R u71 Z365 71),(R u7 Z1148 7),(R (R (R Z2434 u103 103) u109 109) u127 127),Z3824⟩,⟨Z535,(R (R (R Z1337 u89 89) u92 92) u122 122),(R u63 Z2821 63),Z535⟩,⟨Z773,(R (R Z1605 u93 93) u127 127),Z3408,Z773⟩⟩,⟨⟨(R u65 Z69 65),(R Z966 u67 67),(R (R Z2167 u105 105) u122 122),Z3694⟩,⟨Z447,Z1187,(R u57 (R u50 Z2490 50) 57),Z3868⟩,⟨Z594,(R u29 Z1461 29),Z2910,Z594⟩,⟨Z798,(R Z1657 u92 92),Z3452,Z798⟩⟩,⟨⟨Z247,(R Z1018 u92 92),Z2256,Z3735⟩,⟨Z472,Z1215,Z2639,Z4000⟩,⟨Z675,Z1537,(R u126 Z3305 126),Z675⟩,⟨(R u1 Z823 1),(R u100 Z1859 100),Z3521,(R u1 Z823 1)⟩⟩,⟨⟨(R u71 Z320 71),Z1101,(R u126 Z2367 126),Z3778⟩,⟨Z494,(R u57 Z1245 57),(R u50 Z2754 50),Z494⟩,⟨(R u71 Z740 71),Z1558,Z3339,(R u71 Z740 71)⟩,⟨(R u50 Z882 50),(R u102 (R u101 Z1939 101) 102),Z3575,(R u50 Z882 50)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z935,Z2122,Z3647⟩,⟨Z387,(R u71 Z1163 71),Z2444,Z3828⟩,⟨(R Z545 u67 67),Z1358,(R (R (R Z2856 u103 103) u117 117) u127 127),(R Z545 u67 67)⟩,⟨Z777,(R Z1627 u28 28),Z3430,Z777⟩⟩,⟨⟨Z155,Z976,(R (R Z2193 u44 44) u59 59),Z3708⟩,⟨Z453,Z1194,(R u57 Z2503 57),Z3882⟩,⟨(R Z598 u92 92),(R (R u29 Z1473 29) u61 61),(R u57 Z2928 57),(R Z598 u92 92)⟩,⟨Z802,(R (R (R Z1734 u33 33) u36 36) u38 38),Z3477,Z802⟩⟩,⟨⟨(R (R Z269 u5 5) u38 38),(R Z1022 u92 92),(R u100 Z2264 100),Z3754⟩,⟨Z478,Z1221,(R (R Z2644 u113 113) u123 123),(R (R Z4031 u60 60) u124 124)⟩,⟨Z701,(R u126 Z1541 126),Z3318,Z701⟩,⟨(R (R Z859 u89 89) u113 113),(R u100 Z1867 100),Z3531,(R (R Z859 u89 89) u113 113)⟩⟩,⟨⟨Z334,Z1124,(R u102 Z2373 102),Z3784⟩,⟨Z500,(R u57 (R u29 Z1253 29) 57),(R (R Z2777 u38 38) u62 62),Z500⟩,⟨(R u71 Z749 71),(R u29 Z1564 29),Z3353,(R u71 Z749 71)⟩,⟨Z895,Z2011,Z3589,Z895⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z945,(R (R Z2138 u44 44) u58 58),Z3663⟩,⟨(R u65 Z415 65),(R u71 Z1172 71),(R (R Z2460 u44 44) u64 64),Z3832⟩,⟨(R (R Z569 u28 28) u44 44),(R (R Z1366 u28 28) u59 59),Z2869,(R (R Z569 u28 28) u44 44)⟩,⟨Z787,(R (R Z1631 u28 28) u64 64),Z3436,Z787⟩⟩,⟨⟨Z181,(R (R Z994 u28 28) u52 52),(R Z2218 u105 105),Z3715⟩,⟨Z457,Z1199,(R (R u50 Z2566 50) u58 58),Z3886⟩,⟨(R u29 Z609 29),(R u29 Z1503 29),(R u126 (R u125 Z3194 125) 126),(R u29 Z609 29)⟩,⟨Z806,Z1765,Z3506,Z806⟩⟩,⟨⟨(R u102 Z289 102),(R u29 Z1032 29),(R u37 Z2291 37),Z3758⟩,⟨Z482,Z1226,(R u100 Z2683 100),Z4136⟩,⟨(R u7 Z713 7),(R u126 Z1545 126),Z3323,(R u7 Z713 7)⟩,⟨(R u50 Z868 50),(R u37 Z1885 37),Z3563,(R u50 Z868 50)⟩⟩,⟨⟨(R u7 Z340 7),Z1129,(R u63 Z2385 63),Z3791⟩,⟨(R Z515 u3 3),(R (R Z1310 u28 28) u58 58),(R u126 (R u102 Z2799 102) 126),(R Z515 u3 3)⟩,⟨Z761,(R u63 (R u29 Z1569 29) 63),Z3382,Z761⟩,⟨Z907,(R u102 (R u100 Z2048 100) 102),Z3613,Z907⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z952,(R (R Z2143 u44 44) u58 58),Z3670⟩,⟨Z441,Z1182,Z2484,Z3841⟩,⟨Z577,(R (R (R Z1389 u89 89) u92 92) u123 123),(R (R Z2884 u52 52) u64 64),Z577⟩,⟨Z794,Z1646,Z3445,Z794⟩⟩,⟨⟨(R u100 Z185 100),Z999,(R (R Z2222 u105 105) u123 123),Z3721⟩,⟨Z461,Z1205,(R (R Z2615 u52 52) u59 59),Z3965⟩,⟨(R (R (R Z651 u69 69) u93 93) u109 109),Z1511,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),(R (R (R Z651 u69 69) u93 93) u109 109)⟩,⟨Z811,(R (R (R Z1817 u67 67) u97 97) u103 103),Z3512,Z811⟩⟩,⟨⟨(R u7 Z304 7),Z1076,Z2333,Z3763⟩,⟨Z486,Z1233,(R u37 Z2712 37),(R (R Z4159 u60 60) u124 124)⟩,⟨(R u7 Z722 7),(R u29 Z1554 29),Z3328,(R u7 Z722 7)⟩,⟨(R u50 Z877 50),(R u102 (R u101 Z1934 101) 102),Z3569,(R u50 Z877 50)⟩⟩,⟨⟨(R u7 Z344 7),(R u7 Z1139 7),(R u63 Z2394 63),Z3810⟩,⟨Z525,(R (R Z1314 u28 28) u58 58),(R u63 Z2811 63),Z525⟩,⟨Z769,Z1585,Z3388,Z769⟩,⟨(R Z916 u114 114),(R u100 Z2056 100),Z3617,(R Z916 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z924,(R u57 Z2080 57),Z3635⟩,⟨(R u71 Z366 71),(R u7 Z1149 7),Z2435,Z3825⟩,⟨Z538,(R (R (R Z1338 u89 89) u92 92) u122 122),(R u63 Z2824 63),Z538⟩,⟨Z774,Z1606,Z3417,Z774⟩⟩,⟨⟨(R u65 Z70 65),(R Z969 u67 67),(R (R Z2168 u105 105) u122 122),Z3696⟩,⟨Z450,Z1189,(R u57 (R u50 Z2493 50) 57),Z3875⟩,⟨(R Z595 u92 92),(R (R u29 Z1469 29) u61 61),Z2911,(R Z595 u92 92)⟩,⟨Z799,(R Z1658 u92 92),Z3454,Z799⟩⟩,⟨⟨Z259,Z1019,(R u100 Z2258 100),Z3741⟩,⟨Z473,Z1217,(R (R Z2641 u113 113) u123 123),(R (R Z4014 u60 60) u124 124)⟩,⟨Z678,Z1538,(R u126 Z3306 126),Z678⟩,⟨Z833,(R u100 Z1861 100),Z3524,Z833⟩⟩,⟨⟨(R u71 Z321 71),Z1102,(R u126 (R u102 Z2369 102) 126),Z3780⟩,⟨Z496,(R u57 (R u29 Z1248 29) 57),Z2757,Z496⟩,⟨(R u71 Z742 71),Z1559,Z3341,(R u71 Z742 71)⟩,⟨(R u50 Z884 50),(R u102 (R u101 Z1940 101) 102),Z3577,(R u50 Z884 50)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z940 u3 3),Z2124,Z3649⟩,⟨(R u1 Z398 1),(R u71 Z1165 71),Z2450,Z3829⟩,⟨Z546,(R (R Z1363 u28 28) u59 59),(R (R (R Z2858 u103 103) u117 117) u127 127),Z546⟩,⟨Z778,(R (R Z1628 u28 28) u64 64),Z3432,Z778⟩⟩,⟨⟨Z158,Z982,(R (R Z2194 u44 44) u59 59),Z3710⟩,⟨Z454,Z1195,(R u50 Z2560 50),Z3883⟩,⟨Z599,Z1500,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z599⟩,⟨Z803,(R u102 (R u100 Z1749 100) 102),Z3500,Z803⟩⟩,⟨⟨Z285,Z1023,(R u100 Z2267 100),Z3755⟩,⟨Z479,Z1222,(R (R Z2646 u113 113) u123 123),Z4042⟩,⟨Z702,(R u126 Z1542 126),Z3319,Z702⟩,⟨Z864,(R u100 Z1868 100),Z3534,Z864⟩⟩,⟨⟨(R u7 Z335 7),Z1126,(R u126 Z2374 126),Z3786⟩,⟨Z503,(R u57 (R u29 Z1254 29) 57),(R u126 (R u102 Z2793 102) 126),Z503⟩,⟨(R u71 Z751 71),(R u29 Z1565 29),Z3359,(R u71 Z751 71)⟩,⟨Z901,Z2031,Z3591,Z901⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z947,(R (R Z2140 u44 44) u58 58),Z3665⟩,⟨(R u65 Z418 65),(R u71 Z1174 71),(R (R Z2461 u44 44) u64 64),Z3833⟩,⟨(R (R Z570 u28 28) u44 44),(R Z1367 u59 59),Z2875,(R (R Z570 u28 28) u44 44)⟩,⟨Z788,(R (R Z1632 u28 28) u64 64),Z3437,Z788⟩⟩,⟨⟨(R u100 Z182 100),(R (R Z995 u28 28) u52 52),(R (R Z2219 u105 105) u123 123),Z3716⟩,⟨Z458,Z1200,(R (R (R u50 Z2567 50) u52 52) u58 58),(R (R Z3957 u60 60) u124 124)⟩,⟨(R u29 Z615 29),(R u29 Z1505 29),(R u126 (R Z3210 u122 122) 126),(R u29 Z615 29)⟩,⟨Z807,(R (R (R (R Z1787 u3 3) u33 33) u36 36) u39 39),Z3508,Z807⟩⟩,⟨⟨Z290,(R u29 Z1041 29),(R Z2299 u61 61),Z3759⟩,⟨Z483,Z1227,(R u100 Z2692 100),(R (R Z4137 u60 60) u124 124)⟩,⟨(R u7 Z714 7),(R u126 Z1546 126),Z3324,(R u7 Z714 7)⟩,⟨(R u50 Z873 50),(R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u39 39),Z3564,(R u50 Z873 50)⟩⟩,⟨⟨(R u7 Z341 7),(R u7 Z1132 7),(R u63 Z2388 63),Z3792⟩,⟨(R Z519 u3 3),(R (R Z1311 u28 28) u58 58),Z2806,(R Z519 u3 3)⟩,⟨Z764,(R u63 Z1571 63),Z3384,Z764⟩,⟨(R Z912 u114 114),(R u102 (R u100 Z2049 100) 102),Z3614,(R Z912 u114 114)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z958,(R (R Z2164 u105 105) u122 122),Z3689⟩,⟨Z443,Z1183,Z2485,Z3854⟩,⟨Z579,(R (R (R Z1390 u89 89) u92 92) u123 123),(R (R Z2885 u52 52) u64 64),Z579⟩,⟨Z795,(R Z1653 u92 92),Z3446,Z795⟩⟩,⟨⟨(R u100 Z186 100),Z1000,(R u100 Z2251 100),Z3722⟩,⟨Z467,Z1209,(R (R Z2616 u52 52) u59 59),Z3976⟩,⟨Z652,Z1512,(R (R u63 (R Z3235 u61 61) 63) u64 64),Z652⟩,⟨(R u1 Z814 1),(R u100 Z1848 100),Z3514,(R u1 Z814 1)⟩⟩,⟨⟨(R u7 Z305 7),Z1087,Z2336,Z3764⟩,⟨Z488,(R u57 Z1239 57),(R u37 Z2716 37),(R (R Z4162 u60 60) u124 124)⟩,⟨(R u7 Z723 7),(R u29 Z1555 29),Z3333,(R u7 Z723 7)⟩,⟨Z878,(R u102 (R u101 Z1936 101) 102),Z3570,Z878⟩⟩,⟨⟨Z360,(R u7 Z1141 7),(R u63 Z2401 63),Z3820⟩,⟨Z526,Z1331,Z2813,Z526⟩,⟨Z770,(R (R Z1601 u93 93) u127 127),Z3390,Z770⟩,⟨Z917,(R u57 Z2067 57),Z3618,Z917⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2296178 ok2296178)
