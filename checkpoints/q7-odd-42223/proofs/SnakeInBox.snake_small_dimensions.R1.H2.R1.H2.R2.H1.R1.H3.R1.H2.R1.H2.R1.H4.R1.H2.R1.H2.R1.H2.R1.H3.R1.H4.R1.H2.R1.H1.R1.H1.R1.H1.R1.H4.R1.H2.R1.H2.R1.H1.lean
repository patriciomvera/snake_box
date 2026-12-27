import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s2465309 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 16040452263) (lf 6241869853) (lf 1245208)) (node (lf 10256777044239291965458) (lf 101717107974297) (lf 4353927054535982366758) (lf 10256777044239291965458)) (node (lf 35736342732817) (lf 140200551866527) (lf 549504032302579762) (lf 35736342732817)) (node (lf 56628540137507) (lf 15906611405) (lf 3227907) (lf 56628540137507))) (node (node (lf 92919001325701) (lf 106114751766697) (lf 12913288357932669026334) (lf 98967589650476)) (node (lf 396334361072549896) (lf 102816351084699) (lf 7047258153) (lf 396334361072549896)) (node (lf 1335331) (lf 9445602264933595545760) (lf 8523800679) (lf 1335331)) (node (lf 468396903785332744) (lf 1810649) (lf 3178785) (lf 468396903785332744))) (node (node (lf 3288604689) (lf 12550840499) (lf 9445746397716005191888) (lf 123157516910646)) (node (lf 51129505521691) (lf 1564735) (lf 7449960491) (lf 51129505521691)) (node (lf 29140078370853) (lf 179227241136199) (lf 1007675) (lf 29140078370853)) (node (lf 129204227498147) (lf 1777753) (lf 3162443) (lf 129204227498147))) (node (node (lf 1482899) (lf 1499191) (lf 15772442787) (lf 125358687682646)) (node (lf 12819112095) (lf 96111964126363120197550110) (lf 130307833036972) (lf 12819112095)) (node (lf 125906229436579) (lf 8560262138234951729288) (lf 572024230805094494) (lf 125906229436579)) (node (lf 3288719403) (lf 14564270233) (lf 3211631) (lf 3288719403)))) (node (node (node (lf 2483101701) (lf 26941189365801) (lf 12839366271999406604316) (lf 105563585773596)) (node (lf 100615985488019) (lf 106115288703145) (lf 8781695141208057757862) (lf 100615985488019)) (node (lf 53330676293657) (lf 35738356162593) (lf 2023603) (lf 53330676293657)) (node (lf 127004935774371) (lf 123709085556937) (lf 3350935) (lf 127004935774371))) (node (node (lf 900803498022609028) (lf 797232803100295312) (lf 123710025162911) (lf 117659287601196)) (node (lf 88520954929289) (lf 9224227824150619963546) (lf 128108608659625) (lf 88520954929289)) (node (lf 11208532131) (lf 1613893) (lf 7986798647) (lf 11208532131)) (node (lf 128104447402149) (lf 1761367) (lf 3309863) (lf 128104447402149))) (node (node (lf 11879456905) (lf 12282388643) (lf 9445746397715736690848) (lf 109963645616186)) (node (lf 10805813403) (lf 35738356211759) (lf 16040943787) (lf 10805813403)) (node (lf 55528894308389) (lf 1646665) (lf 17114816747) (lf 55528894308389)) (node (lf 1417261) (lf 48934106505241) (lf 3342667) (lf 1417261))) (node (node (lf 1253509) (lf 531458844581576742) (lf 486445941139456068) (lf 1867876)) (node (lf 14966579355) (lf 106115691405487) (lf 1648386740300103726) (lf 14966579355)) (node (lf 99517145063557) (lf 1794253) (lf 9445881521099734106302) (lf 99517145063557)) (node (lf 7449468971) (lf 8255152219) (lf 3187075) (lf 7449468971)))) (node (node (node (lf 1351813) (lf 26941055115281) (lf 14832738461) (lf 94569274638376)) (node (lf 963857191877664914) (lf 864792845495894168) (lf 1908841) (lf 963857191877664914)) (node (lf 106113677910169) (lf 106115691421873) (lf 1859795) (lf 106113677910169)) (node (lf 127005875298467) (lf 6107619411) (lf 3244303) (lf 127005875298467))) (node (node (lf 918820095555379332) (lf 3959857203) (lf 1843297) (lf 100067638165556)) (node (lf 10404368998033204142098) (lf 106115557187757) (lf 128108541313192) (lf 10404368998033204142098)) (node (lf 15235113123) (lf 1459221259950268420) (lf 17114783927) (lf 15235113123)) (node (lf 8560118005452542083208) (lf 4353827965996922093590) (lf 3309873) (lf 8560118005452542083208))) (node (node (lf 1812127763) (lf 1482805) (lf 7181475939) (lf 109964048269376)) (node (lf 2214846487) (lf 69823350956063) (lf 7315742765) (lf 2214846487)) (node (lf 55528357404677) (lf 3246987285079943315464) (lf 16846119099) (lf 55528357404677)) (node (lf 130303739125925) (lf 6510288921) (lf 3277139) (lf 130303739125925))) (node (node (lf 1482885) (lf 7010591510958326464662) (lf 1062977070778040484) (lf 1482885)) (node (lf 1318945) (lf 106115691372703) (lf 131407344877742) (lf 1318945)) (node (lf 125906229502117) (lf 6241787981) (lf 9408965512754617893054) (lf 125906229502117)) (node (lf 11879702699) (lf 6376087579) (lf 94568200896536) (lf 11879702699)))) (node (node (node (lf 40133852209157) (lf 11215908654132681342992) (lf 53332690001951) (lf 109962437656616)) (node (lf 48929945346057) (lf 549473243359494170) (lf 7047274569) (lf 48929945346057)) (node (lf 123708011454621) (lf 106115557105825) (lf 1040503) (lf 123708011454621)) (node (lf 1384489) (lf 1794259) (lf 3326231) (lf 1384489))) (node (node (lf 1433759) (lf 3691405347) (lf 436900846807679008) (lf 102266795671606)) (node (lf 120409073885339) (lf 106115557138605) (lf 7315742819) (lf 120409073885339)) (node (lf 29139809902627) (lf 15369543813) (lf 2056315) (lf 29139809902627)) (node (lf 10994736881380318609451) (lf 9076798002144061571222) (lf 3227973) (lf 10994736881380318609451))) (node (node (lf 14161240211) (lf 434212) (lf 15504023779) (lf 126457259802696)) (node (lf 4228112407) (lf 69823216705583) (lf 13429720636300764741676) (lf 4228112407)) (node (lf 99517145063587) (lf 119310502125765) (lf 8188166236) (lf 99517145063587)) (node (lf 8707709976289488486564) (lf 14564384921) (lf 3277151) (lf 8707709976289488486564))) (node (node (lf 47830433718291) (lf 9076653869361651826838) (lf 1892455) (lf 47830433718291)) (node (lf 53330676293663) (lf 105015911309487) (lf 1007699) (lf 53330676293663)) (node (lf 30239321546787) (lf 7315628109) (lf 17248813248) (lf 30239321546787)) (node (lf 11745452199) (lf 16846151899) (lf 109961363914776) (lf 11745452199))))) (node (node (node (node (lf 1335429) (lf 16040583343) (lf 6510321741) (lf 139648178307096)) (node (lf 100615582834835) (lf 106115288719529) (lf 131407143526567) (lf 100615582834835)) (node (lf 53330676293661) (lf 140200551833775) (lf 2056439) (lf 53330676293661)) (node (lf 10846928735012546469922) (lf 53331750395977) (lf 3252619) (lf 10846928735012546469922))) (node (node (lf 92919001391241) (lf 97318390276241) (lf 12913288357382577635358) (lf 100067101294636)) (node (lf 48380659310600) (lf 7010609527555859234970) (lf 57731139051561) (lf 48380659310600)) (node (lf 3422855203) (lf 9445602264933595480224) (lf 8523800663) (lf 3422855203)) (node (lf 468400752277372936) (lf 1777861) (lf 3178789) (lf 468400752277372936))) (node (node (lf 5436088337) (lf 12148170915) (lf 8302034753247350751392) (lf 1490998)) (node (lf 17594132414476) (lf 35738356244535) (lf 16040960235) (lf 17594132414476)) (node (lf 24741763391493) (lf 14362935495) (lf 8523833435) (lf 24741763391493)) (node (lf 102816082649251) (lf 6510288983) (lf 3195211) (lf 102816082649251))) (node (node (lf 12147990681) (lf 30239992635415) (lf 1876069) (lf 126458199326806)) (node (lf 14966595743) (lf 96114251527134608856825886) (lf 1957999) (lf 14966595743)) (node (lf 99517413531813) (lf 745549) (lf 572024230805094462) (lf 99517413531813)) (node (lf 3288719399) (lf 1794139) (lf 3285391) (lf 3288719399)))) (node (node (node (lf 2483134469) (lf 35737416622125) (lf 15101305051) (lf 117658213859356)) (node (lf 118209782145171) (lf 106115288703129) (lf 9076843046387410583718) (lf 118209782145171)) (node (lf 53330676293649) (lf 4362584112) (lf 2056419) (lf 53330676293649)) (node (lf 100617059377319) (lf 123709085524113) (lf 3195149) (lf 100617059377319))) (node (node (lf 9887797121270329483268) (lf 864788446912544912) (lf 140202833862815) (lf 123156845821996)) (node (lf 10805780617) (lf 9224218816401005428890) (lf 128108608430249) (lf 10805780617)) (node (lf 11476967587) (lf 55530505183301) (lf 7986667575) (lf 11476967587)) (node (lf 128104984289445) (lf 52232641372183) (lf 3326247) (lf 128104984289445))) (node (node (lf 11879587985) (lf 12282388627) (lf 9445746396616225063072) (lf 117660227125306)) (node (lf 8117414157133615939724) (lf 35738356211743) (lf 9224444023324234498218) (lf 8117414157133615939724)) (node (lf 55528088969221) (lf 44535120453701) (lf 17114816731) (lf 55528088969221)) (node (lf 59926672416811) (lf 5973401625) (lf 3178833) (lf 59926672416811))) (node (node (lf 1482905) (lf 531458844581576726) (lf 486445941139456036) (lf 139653278580836)) (node (lf 12819095703) (lf 106115691405471) (lf 140203773485287) (lf 12819095703)) (node (lf 125906229469349) (lf 1925339) (lf 9445881521099733975230) (lf 125906229469349)) (node (lf 4228243495) (lf 6241869851) (lf 3219847) (lf 4228243495)))) (node (node (node (lf 1613957) (lf 35737416605713) (lf 1826911) (lf 100066832859176)) (node (lf 1253401) (lf 864792845361676440) (lf 7047274597) (lf 1253401)) (node (lf 123708011454623) (lf 106115691389105) (lf 1859763) (lf 123708011454623)) (node (lf 127005875364007) (lf 5839151123) (lf 3260687) (lf 127005875364007))) (node (node (lf 918828892453707908) (lf 3557187619) (lf 53332690051153) (lf 105565196386356)) (node (lf 10404369013426501148690) (lf 106115557187741) (lf 128108407095464) (lf 10404369013426501148690)) (node (lf 8338730055520019054755) (lf 13758963909) (lf 16577781975) (lf 8338730055520019054755)) (node (lf 8560118009301034123400) (lf 4353854988144777674774) (lf 3211583) (lf 8560118009301034123400))) (node (node (lf 5570224147) (lf 3557179428) (lf 6778806307) (lf 117660629778496)) (node (lf 4228128799) (lf 34638576148527) (lf 7315693645) (lf 4228128799)) (node (lf 55528894275589) (lf 3837319124235667931144) (lf 8188166236) (lf 55528894275589)) (node (lf 130303739125901) (lf 5973286937) (lf 3277149) (lf 130303739125901))) (node (node (lf 810733705035399300) (lf 9076653869361651925158) (lf 1044961022799544484) (lf 810733705035399300)) (node (lf 18144022470681) (lf 140200686117047) (lf 139654017663150) (lf 18144022470681)) (node (lf 125905692565637) (lf 7315529805) (lf 141304358772929) (lf 125905692565637)) (node (lf 11879702695) (lf 14967087323) (lf 98966247473176) (lf 11879702695)))) (node (node (node (lf 22541666230281) (lf 97318524526761) (lf 69825498701855) (lf 117659019165736)) (node (lf 17593863946248) (lf 549471593488007194) (lf 7047274537) (lf 17593863946248)) (node (lf 106113677861009) (lf 141300197630113) (lf 974951) (lf 106113677861009)) (node (lf 26940786663461) (lf 1728659) (lf 3195163) (lf 26940786663461))) (node (node (lf 11678236816) (lf 3691405331) (lf 436899747296051232) (lf 105565330604086)) (node (lf 981871590655615122) (lf 106115557138589) (lf 7315742763) (lf 981871590655615122)) (node (lf 29140078338083) (lf 1630279) (lf 1040507) (lf 29140078338083)) (node (lf 96218878664867) (lf 9076770979996205891734) (lf 3211591) (lf 96218878664867))) (node (node (lf 12147957907) (lf 12685058227) (lf 15772459235) (lf 1638472)) (node (lf 6375596055) (lf 69823216705567) (lf 130307900350637) (lf 6375596055)) (node (lf 125905424130211) (lf 128107668906183) (lf 884828) (lf 125905424130211)) (node (lf 8707709976289488486540) (lf 119311441666201) (lf 3318163) (lf 8707709976289488486540))) (node (node (lf 30238650343447) (lf 9076653868811560468630) (lf 4353927054535982596166) (lf 30238650343447)) (node (lf 18143888220177) (lf 105015911309471) (lf 1007667) (lf 18143888220177)) (node (lf 56627600613411) (lf 14832771277) (lf 3162371) (lf 56627600613411)) (node (lf 12819226795) (lf 14967070875) (lf 117657945423896) (lf 12819226795))))) (node (node (node (node (lf 1335443) (lf 8781505959783715651750) (lf 6510321693) (lf 98966515908636)) (node (lf 100615985504407) (lf 106115288719513) (lf 9076870068535266394310) (lf 100615985504407)) (node (lf 35736342700049) (lf 9371810785588483047582) (lf 2023651) (lf 35736342700049)) (node (lf 96218610196643) (lf 1513254010118275088) (lf 3285391) (lf 96218610196643))) (node (node (lf 110512261243017) (lf 106114751766673) (lf 140202833862875) (lf 102266124582956)) (node (lf 10805780631) (lf 9224227824150620029098) (lf 7047028777) (lf 10805780631)) (node (lf 3422871587) (lf 9445602264933327044768) (lf 8523800631) (lf 3422871587)) (node (lf 468400752277356552) (lf 1810629) (lf 3211559) (lf 468400752277356552))) (node (node (lf 5436219409) (lf 12148170899) (lf 9445746397716005191840) (lf 139650191573046)) (node (lf 414348759850500108) (lf 35738356244511) (lf 15906726059) (lf 414348759850500108)) (node (lf 55528357437477) (lf 15436677319) (lf 8523833403) (lf 55528357437477)) (node (lf 129205167022243) (lf 53332287348761) (lf 3244363) (lf 129205167022243))) (node (node (lf 1286297) (lf 34638307581975) (lf 59930162520101) (lf 1753174)) (node (lf 10671579287) (lf 96114251522628260181950494) (lf 69826438324327) (lf 10671579287)) (node (lf 95119098552453) (lf 876635) (lf 572024230804963390) (lf 95119098552453)) (node (lf 4228259887) (lf 6376104027) (lf 3309935) (lf 4228259887)))) (node (node (node (lf 4630814725) (lf 35737416622121) (lf 15101305037) (lf 123155772080156)) (node (lf 118209782210711) (lf 106115288604825) (lf 9076870068535266164902) (lf 118209782210711)) (node (lf 87046200935750735069642768) (lf 4362584096) (lf 2056403) (lf 87046200935750735069642768)) (node (lf 127005875314855) (lf 114912656949392) (lf 3162383) (lf 127005875314855))) (node (node (lf 95118293082253) (lf 1466419) (lf 1008928926708973726) (lf 125355869110316)) (node (lf 7969822190145161576584) (lf 9224227823600260169882) (lf 128108474212521) (lf 7969822190145161576584)) (node (lf 15235063971) (lf 55530236715013) (lf 17114783975) (lf 15235063971)) (node (lf 6789194545579406164104) (lf 4353854988144777773126) (lf 3195179) (lf 6789194545579406164104))) (node (node (lf 14027071633) (lf 12550824099) (lf 1859683) (lf 125356808634426)) (node (lf 1302559) (lf 69823350956087) (lf 1941613) (lf 1302559)) (node (lf 29140078338053) (lf 40136939708425) (lf 17114816699) (lf 29140078338053)) (node (lf 59926672416805) (lf 6510288969) (lf 3211601) (lf 59926672416805))) (node (node (lf 1286277) (lf 531454995955236886) (lf 468429893160960036) (lf 1884262)) (node (lf 14966579351) (lf 140200686117051) (lf 140203773452463) (lf 14966579351)) (node (lf 125905424130181) (lf 15705260236) (lf 9445881521099197104318) (lf 125905424130181)) (node (lf 7449468967) (lf 6376087635) (lf 85772107743256) (lf 7449468967)))) (node (node (node (lf 13221798021) (lf 35737416572945) (lf 69825498701915) (lf 102265856147496)) (node (lf 18143619768329) (lf 1531963) (lf 57731273498697) (lf 18143619768329)) (node (lf 106113677893785) (lf 141300197744817) (lf 1728691) (lf 106113677893785)) (node (lf 1035923583082487970) (lf 1522266157846519826) (lf 3293455) (lf 1035923583082487970))) (node (node (lf 148437157003280) (lf 3557187603) (lf 436900847076180048) (lf 123157382692916)) (node (lf 102815008792731) (lf 103916399665325) (lf 1925227) (lf 102815008792731)) (node (lf 1351717) (lf 15369576645) (lf 16577781943) (lf 1351717)) (node (lf 8560118009301034107016) (lf 9076798002144061571270) (lf 3277119) (lf 8560118009301034107016))) (node (node (lf 1237139) (lf 434226) (lf 7181492323) (lf 1572928)) (node (lf 6375612447) (lf 34638576148511) (lf 7315693613) (lf 6375612447)) (node (lf 88255274378863047984037892) (lf 3837319128084159971336) (lf 999532) (lf 88255274378863047984037892)) (node (lf 130303739076749) (lf 15101272279) (lf 3211615) (lf 130303739076749))) (node (node (lf 1237015) (lf 9076653869361651925142) (lf 1062975421309026468) (lf 1237015)) (node (lf 35736342749213) (lf 140200686117039) (lf 974899) (lf 35736342749213)) (node (lf 125906229436549) (lf 6241755205) (lf 17249059040) (lf 125906229436549)) (node (lf 12819243183) (lf 16846135515) (lf 100065759117336) (lf 12819243183)))) (node (node (node (lf 40133852274697) (lf 106114751783085) (lf 69825364418591) (lf 126455112319016)) (node (lf 48380659310614) (lf 138001528627387) (lf 57731273269289) (lf 48380659310614)) (node (lf 123708011454617) (lf 7121298999747529801888) (lf 974935) (lf 123708011454617)) (node (lf 26940786647049) (lf 14698569875) (lf 3277083) (lf 26940786647049))) (node (node (lf 1187857) (lf 3959840787) (lf 123710025179297) (lf 109963377180726)) (node (lf 981886983818403986) (lf 106115557073053) (lf 7449960547) (lf 981886983818403986)) (node (lf 55528357404707) (lf 56630687899719) (lf 1007723) (lf 55528357404707)) (node (lf 102816082665643) (lf 9076798002144061472918) (lf 3227975) (lf 102816082665643))) (node (node (lf 1253523) (lf 12685058213) (lf 15369789603) (lf 139651399532616)) (node (lf 6375858207) (lf 69823216672815) (lf 130307497500845) (lf 6375858207)) (node (lf 99517413499043) (lf 128107132035269) (lf 2089087) (lf 99517413499043)) (node (lf 8707709974640019669132) (lf 15101272265) (lf 3178861) (lf 8707709974640019669132))) (node (node (lf 47832447000599) (lf 106115288719541) (lf 4353927054535982596134) (lf 47832447000599)) (node (lf 35736342732825) (lf 140200551866551) (lf 811091) (lf 35736342732825)) (node (lf 30239724216359) (lf 15906513101) (lf 3187075) (lf 30239724216359)) (node (lf 16040452267) (lf 1810525) (lf 123155503644696) (lf 16040452267))))) (node (node (node (node (lf 10872832132) (lf 1450033) (lf 6241755165) (lf 100066027552796)) (node (lf 118209782161559) (lf 101717107875993) (lf 9076870068535266394278) (lf 118209782161559)) (node (lf 53328528744465) (lf 1581121) (lf 2023635) (lf 53328528744465)) (node (lf 100616656707747) (lf 1513262256791060496) (lf 3326211) (lf 100616656707747))) (node (node (lf 756688309946753156) (lf 106114751733905) (lf 140202833862871) (lf 105564659515436)) (node (lf 10268893321) (lf 9224227824150620029082) (lf 128108608659657) (lf 10268893321)) (node (lf 3615787041520735256611) (lf 9445602263833815416992) (lf 7986798679) (lf 3615787041520735256611)) (node (lf 92919941079177) (lf 120960776290500) (lf 3227943) (lf 92919941079177))) (node (node (lf 10805715081) (lf 12550856883) (lf 9445746397716005126304) (lf 105565599039546)) (node (lf 50579682598938) (lf 69823350956091) (lf 16846282987) (lf 50579682598938)) (node (lf 29139809902597) (lf 15436792007) (lf 8255266875) (lf 29139809902597)) (node (lf 1053937981860438178) (lf 5973401673) (lf 3260747) (lf 1053937981860438178))) (node (node (lf 12147957893) (lf 279253416822489110) (lf 59930430971941) (lf 1835104)) (node (lf 12819095707) (lf 106115691405495) (lf 1648378493627318318) (lf 12819095707)) (node (lf 125905692598437) (lf 181426532859980) (lf 141304358985967) (lf 125905692598437)) (node (lf 7449485359) (lf 6241869907) (lf 3252619) (lf 7449485359)))) (node (node (node (lf 1122437) (lf 35737416605737) (lf 15101304989) (lf 1277980)) (node (lf 819742003801809042) (lf 833265998702641304) (lf 9076870067985174806694) (lf 819742003801809042)) (node (lf 106113677910173) (lf 4362469408) (lf 2056371) (lf 106113677910173)) (node (lf 100617059360931) (lf 123159329734800) (lf 3211535) (lf 100617059360931))) (node (node (lf 112711552966797) (lf 3691421747) (lf 1144036915530088606) (lf 1409068)) (node (lf 32437539397651) (lf 106115557187765) (lf 128108541542600) (lf 32437539397651)) (node (lf 11476983971) (lf 1459208065542299652) (lf 17114783959) (lf 11476983971)) (node (lf 8560118009301034123428) (lf 4353854988144777773078) (lf 3178801) (lf 8560118009301034123428))) (node (node (lf 7674638256168252833928) (lf 12550824083) (lf 6913040483) (lf 1523770)) (node (lf 2214846491) (lf 69823350956079) (lf 7315742821) (lf 2214846491)) (node (lf 55528894341157) (lf 3837319128084159971396) (lf 16846250171) (lf 55528894341157)) (node (lf 130304007577771) (lf 53332287234073) (lf 3227987) (lf 130304007577771))) (node (node (lf 1482909) (lf 531458844581478422) (lf 486445941139210276) (lf 2080894)) (node (lf 8191210140627843104918) (lf 106115691372719) (lf 139654017663206) (lf 8191210140627843104918)) (node (lf 99517413499013) (lf 5436448837) (lf 9445881518900173848766) (lf 99517413499013)) (node (lf 7449600047) (lf 8255168603) (lf 92369177608216) (lf 7449600047)))) (node (node (node (lf 22541666164741) (lf 11215841098488869093392) (lf 69825498701911) (lf 105564391079976)) (node (lf 48930482233367) (lf 549473243359494186) (lf 57731273498665) (lf 48930482233367)) (node (lf 106113677893777) (lf 141300197728441) (lf 1126035161941164210) (lf 106113677893777)) (node (lf 1035927981531660455) (lf 1761491) (lf 3326223) (lf 1035927981531660455))) (node (node (lf 1302673) (lf 3959873587) (lf 436900847076180000) (lf 1474612)) (node (lf 102814874558611) (lf 103916399599773) (lf 7449976939) (lf 102814874558611)) (node (lf 24741763391523) (lf 15369609413) (lf 16577650871) (lf 24741763391523)) (node (lf 1400875) (lf 8191327264458147414166) (lf 3350935) (lf 1400875))) (node (node (lf 10403111059) (lf 3557179428) (lf 6913024035) (lf 117661166649416)) (node (lf 6375596059) (lf 69823216705591) (lf 7315497005) (lf 6375596059)) (node (lf 95119098552483) (lf 3837319128084159954952) (lf 999516) (lf 95119098552483)) (node (lf 6936768500368374268044) (lf 14564384969) (lf 3244383) (lf 6936768500368374268044))) (node (node (lf 30238247673875) (lf 9076626847213796245654) (lf 1062977070777794724) (lf 30238247673875)) (node (lf 35736342749209) (lf 140200686117023) (lf 1007715) (lf 35736342749209)) (node (lf 1368103) (lf 7315497029) (lf 17249059008) (lf 1368103)) (node (lf 16040468655) (lf 14967070931) (lf 102264782405656) (lf 16040468655)))) (node (node (node (lf 40134926082057) (lf 106114751783081) (lf 12913153249393756520478) (lf 1376296)) (node (lf 48380189523976) (lf 103916399583387) (lf 7047258185) (lf 48380189523976)) (node (lf 123708011454609) (lf 9445602264933595545776) (lf 974903) (lf 123708011454609)) (node (lf 468400752277372964) (lf 1728709) (lf 3326235) (lf 468400752277372964))) (node (node (lf 3288473609) (lf 12282405043) (lf 141302345474257) (lf 117659958689846)) (node (lf 1286173) (lf 851282596235411612) (lf 8255299691) (lf 1286173)) (node (lf 55528894275619) (lf 179226167279687) (lf 1007707) (lf 55528894275619)) (node (lf 102815948431523) (lf 9076798001593970114710) (lf 3342663) (lf 102815948431523))) (node (node (lf 1286291) (lf 846777897163571364) (lf 15504007331) (lf 123159664394326)) (node (lf 10805829783) (lf 69823216672799) (lf 130307833233612) (lf 10805829783)) (node (lf 125905692565667) (lf 7969930299079227113608) (lf 69826438225983) (lf 125905692565667)) (node (lf 1433647) (lf 15101272217) (lf 3244397) (lf 1433647))) (node (node (lf 47832446984211) (lf 101717107974313) (lf 4353900032388126785574) (lf 47832446984211)) (node (lf 53328528777241) (lf 140200551866543) (lf 811059) (lf 53328528777241)) (node (lf 56628540153895) (lf 15906480325) (lf 3195139) (lf 56628540153895)) (node (lf 12819226791) (lf 6510321755) (lf 125354526933016) (lf 12819226791))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x19c633484930cd9 0x17ea339c335074d 0x9a233ac3c307a2 0x19de0bf847d09fe) (w 0x85c2c685e90b5d 0x15042aa4679806a 0x42c485868cf7 0x19f626685548b0f)) (q (w 0xd9c2c085e70b89 0x8bc12a467f8002 0x1a0e11882528d03 0x160600085830b01) (w 0xd42bf85eb0b1d 0x51423545838002 0xc32343c44f0d0b 0x8c412a46898206))) (q (q (w 0x1a36084830c8d17 0x19da347c14904a5 0x5fc13446778a52 0x44c08f803a8d23) (w 0x1a560a082528d27 0x165a34bc405086d 0x9b22c4c0350b12 0x165e294847d09fe)) (q (w 0xed232cc49b0cb1 0xf2c32b4699872e 0x1a760bf847c8d37 0xc3a34fc3970771) (w 0x105c21b46a181fa 0x39402b808e8d47 0x116425484868d4b 0xeee1cb83ba8d4f)))) (q (q (q (w 0x9cc13b80eb0121 0x163c2f585c28d53 0x2ea355c03506ce 0x17400346ad81d2) (w 0x113c249846c8d5f 0x16b62f585ac8d63 0x1ace31782210ca9 0xee22cdc5eb0b35)) (q (w 0x117435746b58a5e 0x1ae6121825e8d6f 0x97a35dc2ed054d 0x87c01d46bd82b2) (w 0x1b0617782708d7f 0x3860fa80e10075 0xbbc361c50904f1 0x1b160c586c18d82))) (q (q (w 0x9a2175c2eb0075 0x95a363c51f045e 0x6140d646c9845e 0x61c12482768d97) (w 0x1b3e19a84728d9b 0x155a368c503054d 0x13542aa46d38a82 0xab236bc53b0dab)) (q (w 0x6340d846d98a9a 0x1b760df81d88db7 0x9d236fc18b0075 0x4a40da46e185ce) (w 0xbf413a41b58366 0x86e10d803a8dc7 0xaaa175c2e905d5 0x14bc2b546e5837e))))) (q (q (q (q (w 0xc0401d46e7884e 0xbe415246e985fe 0x1bae2e1836685f3 0xbe2376c45d08e1) (w 0xbec15342f9837a 0xbee17c803b016a 0x9aa377c4fb0aad 0xa5a378c52505ae)) (q (w 0x14ec2aa46f38a8a 0xd1c25583428deb 0x1be6227846a8def 0x15f62be85c106cd) (w 0x1bee02581f70075 0x11ca37ec0850075 0x11ca37fc16d0672 0x129e22c8335094e))) (q (q (w 0x16d2380c337074d 0xb942dac5930bc6 0xa3419242e5806a 0xa9a381c11b044e) (w 0x1552382c24705ce 0x6ba383c46b09ee 0x14a434847098952 0x1c2e04382768d23)) (q (w 0x11aa386c2310d29 0x27a387c55909ee 0x9a2388c01f07a6 0x171a389c17d05a6) (w 0x174c2c2c3670b0a 0x174e0a181a48b8f 0x9ca38ac33708e9 0x2a40d64717830e)))) (q (q (q (w 0x1c6625484708153 0x3fc38dc01f0145 0x1c7e04382748e3b 0xc32390c177033d) (w 0x17141b3472381fa 0x5ac144825e8b8b 0x1c9e081830e8e4b 0xc3a394c18d04e5)) (q (w 0x163c01a472b841e 0xf3e1e7871c8b1f 0xea38ec2b904bd 0x11fa396c225043a) (w 0x14ac135472f867a 0x61c354452b80fa 0x1cc60a486c88d53 0x1cce03d80770b05))) (q (q (w 0x1cd622a84570cfd 0xc3239bc54f0e09 0x150436a47398586 0x1cee28383a68dab) (w 0x156a39ec22f04d9 0x17241b3473f899a 0x1d0620285568b93 0x2ac01447438a82)) (q (w 0x1b12055c047001e 0x117c28b46c58506 0x1f404f47458a5a 0x16e62f385b88e8f) (w 0x4ca3a4c53b0ac9 0x6fc0eb474b837e 0x13240e3474d82ae 0x1d420983b88e9f)))))) (q (q (q (q (q (w 0x1d4e37782548ea3 0x9523aac53b0aad 0x1bbc34a475789ea 0x1d6637782528d2b) (w 0x15b23adc4d50cd1 0x13a2b6c56f0a06 0x21c056404f8046 0x9cc0c684f08adf)) (q (w 0x15b42b5850f098e 0x89c35f44c78a62 0x1d760a086c88d7f 0x187232cc6590c31) (w 0x187632c84a50932 0xbbe17882ef0075 0x1b7a32cc18b04e5 0x1b7e13a8273010a))) (q (q (w 0x193a3afc3fd0ea9 0xbb419147618a82 0xff43a947638562 0x147428f863e8ecb) (w 0x1da611786908ecf 0xa8e154850f0545 0x164a154c2650761 0x16d401a45938bc6)) (q (w 0xef22f1c2e30b6b 0x16821dbc3b70a0e 0x1c421dec58d0bd2 0xef401a450780ea) (w 0x15a428482a4877b 0x16862a784c3098a 0x17fa3b5c1490cd1 0x1b4a2ffc5ef0292)))) (q (q (q (w 0xff42ab476d87fa 0xfd41f9856a8edf 0x14dc046827487e7 0x170c2f585e087eb) (w 0x4ca2e1c36709ce 0x153c15241c18382 0x1dce0df82a48ee3 0x7723bac0b10535)) (q (w 0x88c01d4777899a 0x17a42ee84d88ef3 0x168a1b3c3670b82 0x40aa857b0bd2) (w 0x22e045827482ab 0x11aa2bdc53b0aa5 0x117409945a389fe 0x38602580e08b83))) (q (q (w 0x19a22eec68b0c9d 0x1df630f877b8942 0x6823bfc67b0c9d 0x15fc000478182fe) (w 0x15fe03e826c8003 0x1602170c5b505c1 0x16d611a8233028e 0x1e0e298854d0ae1)) (q (w 0x11122c9c5930069 0x113c23e4785884e 0x1d8e2b987628f0f 0x1e0a3a7c1fd0e9d) (w 0x8dc378478385fa 0xbe612382f88de3 0x1a1a37cc4930df1 0x91c17d4687892e))))) (q (q (q (q (w 0x1b7e14386de85f7 0xd22c8c5910069 0x165401a458d8b1a 0x16562e88394806b) (w 0x16321cac5cf0729 0x17ac2c5458d8bd2 0x62f580008b17 0x16f22e7c5eb0dd5)) (q (w 0x179c2d345bd8bce 0xe562f383948b4f 0x166201ac5db0069 0x16dc2cf45998b6e) (w 0x16ae2db85aa8b3f 0x123217dc2b705f5 0x9aa244c4890a0a 0x934155448d845e))) (q (q (w 0x101c29e85c48a0b 0x16de2ad85550802 0xbac01d80b50545 0x161c22985008ba3) (w 0x105c2e485850b2a 0x14243684585882a 0x87411285d08b2b 0x153435d45db8562)) (q (w 0x17a62a682a48bcf 0x16022f5c24705fa 0x1a35dc233046a 0x1b62368c24f049a) (w 0xd1236cc24705fa 0xede1db83b90a66 0x1bae1e883cd0bf1 0x17ee1e383d30bf5)))) (q (q (q (w 0x17ee2fd869b0bf1 0x197630183d30cb9 0x19d432f83cb0bf9 0x19041e885f48bfb) (w 0x1a6e1cd83a68beb 0x1e260df877106d9 0x14d415281bf0329 0x91c13882750a06)) (q (w 0x884146831c8f17 0x1cb4042878a8f1b 0xa143c6831d043a 0x9a23c5c2e70562) (w 0x5140d245258a4a 0xde01b82288f1b 0x8a60bc81370341 0x15aa3c7c1790e65))) (q (q (w 0x5f43c747918826 0x90c0ae825e8f1f 0x1e5600b81a08f27 0x1e5e00d81070145) (w 0x5fc24b844f08fd 0x7dc27847998a52 0x42407e860c8f37 0x1e7602a80908c1b)) (q (w 0x27a3cfc4c309e1 0x5dc13b809f80ea 0x16423d0c23f0346 0x9623d1c2cf05a2) (w 0x3542b247a58282 0x175420f40d581a6 0x3dc162830c8f4f 0x1eae22b847e8f53))))))) (q (q (q (q (q (q (w 0x68a3d6c01f0341 0x2723d7c19f0012 0x9f412f47b181b2 0xb742c747b3847e) (w 0x42418742df85be 0xebc03a82748f6b 0x6c07d80a28f6f 0x1a8610786a08f73)) (q (w 0xc323ddc2d504d5 0x52c0d247bd81ee 0x117423a47bf802e 0x1f0e08285908f83) (w 0x1e3e134878f04d5 0x4de09b8179033d 0x4dc2c080170ba5 0xd5600f8354826f))) (q (q (w 0x28a204c5c70811 0x16c410c45c78082 0x1f1611b86908ba7 0x1c72040c0810141) (w 0xb3c185471d82e2 0x83c3da47c7841a 0x99613281a28f93 0x1eea3e5c4fd08fd)) (q (w 0x1c4a3ddc23700f6 0x79c2e14713846e 0x33e06782988f9b 0x1f3e0f681e7033d) (w 0x33e16280cf0619 0x34606880db086d 0x9161ce82450a2d 0xb4e16a82d30b21)))) (q (q (q (w 0x17221cec4bd0a01 0xa6425d80b10b3e 0x135434240b1852e 0x148c20b85608977) (w 0x8e411d8000882f 0x92412580068473 0x148e0e28132897b 0x9cc13a81930df9)) (q (w 0x158a2cfc28505de 0x5c051468589f6 0x23e06f808e8dfb 0x1d4604e8751086d) (w 0x97a370c2470dc1 0x1f460b18241056a 0xa9a3e9c12f038d 0x1dca3eac24f016e))) (q (q (w 0x7e43e94773849a 0x42dd833e8fa7 0x7fc10085688faf 0x1f6607c830c8403) (w 0xacc05d47db8596 0x18e23eec2ad054a 0x104c1db47df8a82 0x116424547e180ea)) (q (w 0x90c13f86a88fc7 0x45c11383268d53 0x1f9e19e847a8fcb 0x1aea3f4c5430ac1) (w 0x13dc2a947eb865a 0x1fbe07f86968fdb 0x1fc600780110361 0x16d612c85b504a9))))) (q (q (q (q (w 0x1fce16782d10d55 0x67a3fac13504b1 0x52423747f78292 0x1fe626785c488df) (w 0x94a3f6c7ed08d1 0x1aec12a47fb8b46 0xc3a3ffc5910ffb 0x1aaa400c2150216)) (q (w 0xc3c3ed82c90216 0x66c12948038616 0xffc2e2480584d2 0x155c2aa8379100f) (w 0x202e29f85569013 0x2014185480d87fe 0x9940504805845e 0x5f40bc858284cb))) (q (q (w 0xffc20185ce82f3 0x1aac26b82168b07 0x155c2ad853d0a7e 0x1552407c58d0b5e) (w 0x85c408c53d09a2 0x203c1ff84030b92 0xb2c2c4858d0b5e 0x43c01d42178592)) (q (w 0x4fc2c0458d822e 0x94c27f846c827f 0x203e0a987fc8b5f 0x11f2347c4ff0d1d) (w 0x1642409c1e703c6 0x10ec21b804501ba 0x214056481583ca 0x1a40034817850e)))) (q (q (q (w 0x1b6e14386da9033 0x167a40dc14904b1 0x13ec2aa459f8a6a 0x207e26a881d84a6) (w 0x101c3fc414f829e 0x1bbc35d85550802 0x100440547f989f6 0x54c3fc82549017)) (q (w 0x10143a947f984b2 0x14dc1ec83ba9043 0x21413c4823810e 0x89c10f82ef0076) (w 0x133c2aa4279851a 0x8d412b48258a7a 0x7fc09942578292 0x1b0c13841fb83f6))) (q (q (w 0x5b40ad800683ff 0x1b0e29d874084e3 0x6c20fac1f50ef1 0x2b2024c1af0092) (w 0x39404840ad801e 0xec04482748ef3 0x2ca044c24b05de 0x18400343f187e2)) (q (w 0xacc2c6831c904f 0x1af612186bc9053 0x17440728737038d 0x20a411082270076) (w 0x9d4139818b030e 0x88612382e70566 0xec22e8c0570ef1 0x92438b47378f96)))))) (q (q (q (q (q (w 0x62c18182728ef3 0x6bc024822a8607 0x3fc202843a8457 0x9dc07582728f97) (w 0xcac196867e81d7 0x20b641288089057 0x125624a844f0e5d 0x1cbe22f8189090d)) (q (w 0xc7c190821f0b19 0x12401481b0905f 0xbbc1fa803a8053 0x6c625487e28093) (w 0x1f8e036805f000d 0xd6e1df835b0771 0x9ca418c5370ba1 0x6c2419c2e7048e))) (q (q (w 0x1f720d8c18d0a6a 0x1552072c2ad01ca 0xb0c3e247dd89f2 0x20d609781948f8b) (w 0xc0a291c24d0a45 0x9343c443038a62 0x1aa600286a88f13 0xdb2110c2830441)) (q (w 0x148a41bc5490a96 0x1314156452388c2 0x5fc13648398a9e 0x1e3241dc22f0a52) (w 0x55c3a544a38946 0x11d23a5c24d08be 0xef4086478d89ba 0xef61428274821b)))) (q (q (q (w 0x20f60a381390b01 0x155c26983ff0d55 0x20fe29d88250dea 0x14123b8c4c50ee1) (w 0xd42f245058a9e 0x210e00d80a09083 0x7bc2b04845820e 0x133437a48478aca)) (q (w 0x20240a686ba9093 0x212e12a82591022 0x17a2174c2e90545 0x1b4437245e985da) (w 0x1b9615b80b90aa2 0x18da292c2d70a49 0x13741b6484d84b2 0x80c0ea84ca909f))) (q (q (w 0x39c17d830503f6 0x1ba423085050a9e 0xbc016836d05d6 0xc37282b7049a) (w 0x136c427402d837e 0x1414208836c83ab 0xc37282b70196 0x137438a41fb837e)) (q (w 0x7540ee42fb82be 0x4d4426430582be 0xb403780e103ae 0x19aa070c2b7037e) (w 0x154c27b853b08d6 0x19a437c866c8823 0x141618586548997 0x13340ed82070bb6))))) (q (q (q (q (w 0x6fc18282c10996 0xb415b80030dca 0x187c3b586368997 0x6fc18284cb0dd3) (w 0xb415b80030dca 0x7d43a644cb80de 0x3840fd80e70996 0x11aa070c02d056e)) (q (w 0x76c0eb84cd026a 0x664374884c83eb 0xc372878905f6 0xadc07087730a16) (w 0x1ddc2aa41fb80de 0x88c10d446b8252 0x187a111c74d0437 0xa8c05a822303f6))) (q (q (w 0x3843c4802f037e 0x38615b80030dca 0x1e220fdc1890e95 0x1b9415b802f005a) (w 0x1fd4099402d8006 0x9340df80e108be 0x14e4235806f0c6e 0xb415b81bf0ee6)) (q (w 0x88e25087f6805f 0x19a2235c51f1009 0x75c10386370446 0x6fc18281770252) (w 0x1bc15b80030dca 0x3840fd802d0c3e 0x176c160850483af 0x88e0df802f040e)))) (q (q (q (w 0x17a417386c90c89 0x195423586428997 0xb0433784cb0bd6 0xdd42e1446b8c6e) (w 0x7d423783e508a2 0x10443a485630f9e 0x11ac2ae853b0a32 0xb0423c86370cd2)) (q (w 0x4d40ed84cd0ef6 0xbc22f81d70266 0x187c126806f0446 0xb418280e103f6) (w 0xadc00186e5037e 0x9bc27a8266805b 0x3861038720805f 0xacc3f282eb105d))) (q (q (w 0x76e11b852483af 0x7d611d807704d9 0x1554111c4fb04a9 0x99e10986aa8477) (w 0x8ea137c213042d 0x5fc0ed4305899a 0x114626a86f88823 0x1aaa235c17f005d)) (q (w 0x14dc38f446f808a 0xece03a83b28997 0x49a282c3e50aad 0x45418e412788a6) (w 0x20c40ff4115850a 0x101c2ad445384e6 0x14e619e83ac8a4b 0xc2a2edc5bd067d)))))))) (q (q (q (q (q (q (q (w 0xdc421c46458586 0x11c0134371886e 0x11e1eb8672804f 0xe9a1fcc3f90a2d) (w 0x9c438446e58026 0x11e1cb80468df3 0x108a384c8150619 0x1b9a211c43b07ca)) (q (w 0x174415347158582 0x5dc16081fe8e3f 0x1d2e0f287fe8e43 0x145a3a6c4a50cb5) (w 0x1b8a3b5c54d048e 0x137423b46e3848e 0x117428b4777866e 0x1e2603680068ef7))) (q (q (w 0x9ea3e7c33706d9 0x196a3f2c2fd048e 0x145a3fbc669093e 0x12a422c86ff097a) (w 0x146c28e8662900b 0x123c37b84868cc7 0x1bde25b87cc890f 0x1fc23e6c4a90dfd)) (q (w 0xea417c287031a 0x11d2088c11b0222 0x1f520b9c33902e6 0x9e40d947d58a9a) (w 0x63413c41b3831a 0x20bc25e827684f3 0x1b02417c287031a 0x64e14281110326)))) (q (q (q (w 0x12f2360c4db08e9 0x2b604383d9015a 0x12f21ecc68b0c95 0x1a289c5130f9a) (w 0x20c603087cd80e2 0x170e42385c30ac1 0x9523ecc2d10fb1 0x20f412c484d846a)) (q (w 0x3d40808590907b 0xc3410a87a2909f 0x952427c84f061e 0x14ec2b14851845a) (w 0xa940fc819490a7 0x4bc152419584f6 0x84c187412f84f6 0x4be097819490ab))) (q (q (w 0x1c9c426883d0e11 0x20d20cac103080a 0x91c152827303f2 0x1594390847e8e13) (w 0xeb61d684f909fa 0x5a60ac8169000d 0x1c8600085a50305 0xc2c020820b0219)) (q (w 0x1784274410d861a 0x1c9e33e84768bc3 0x10e2097c247025d 0x5243414835808a) (w 0x16d43e3884e907b 0x1a3e347846c909f 0xeb242bc1b70265 0x12b41b043ad8766))))) (q (q (q (q (w 0x1b6a1b0c025066a 0xeb21d9c4a904e2 0x20621d6c499067a 0x21c36686db80ba) (w 0x163a366c2870a6e 0x160e40885570b06 0x206616682c70c71 0x5d60ba8161000d)) (q (w 0x1b7241ac0411069 0x1a1413446dd82ba 0x1e1a0f3c1e303ce 0x39c05d468582fe) (w 0x1592073c2a50556 0x4ec12947878fc2 0x2cc063413b8d76 0x10ec02285930b3a))) (q (q (w 0x16764078258818f 0x200a35bc0690d6d 0x1f6e3ed881104ce 0x150e2a184150ac9) (w 0x1f8601f80090ffd 0xcba401c45b08e1 0x204413348598b72 0x7ae0f5847c84cf)) (q (w 0xd02107c20f0945 0xd061a883570932 0x6921a8c4cf0aa5 0x97a1abc01f094a) (w 0x1bb2251c2b502e2 0x82c13346ed82c2 0x97e11f825e84cf 0x5760b7815d000d)))) (q (q (q (w 0x1ca20b7c1690c22 0x157c24046118a6a 0xeb61d68499067a 0x18ba014c7f10051) (w 0x7c0d1415d82ba 0x1ca607b87c28abf 0x9aa385c5370e15 0x40418747c38472)) (q (w 0x1fc6046803a8203 0x1f92371c5310dc5 0x1d5c24647e58a62 0xbee22e82fa891b) (w 0x1b723b5c5310ed5 0x149c24a46dd856a 0x1cf63ab873c892b 0x1a1213cc53504f1))) (q (q (w 0xa0412f4497892e 0x1a16254882e84bf 0x6ca402c5351009 0x79406341b38506) (w 0x128e12084a2818f 0x1a1224bc529092d 0x14d40d945298a6a 0x1a1613f86108367)) (q (w 0x9ee29a818d04f5 0xe9a058c3790161 0x14342a785510f9e 0x1c17d836c905f) (w 0x1a42dc39900d2 0x8540804015802a 0x12b435b86ce8203 0x1fce26987f290bb)))))) (q (q (q (q (q (w 0x18dc42fc06f0c1d 0x1b96372882690c3 0x1e1e2a287870de1 0x218e25b845508f5) (w 0x145a432c5510f9d 0x13442e448678aa2 0xf9437b486989ae 0x1bde37a875506f2)) (q (w 0x21ae288845f0dc9 0x21b61d3833306d9 0x132a1e2c3c50d45 0x1a3a140c23f0502) (w 0x1e9c2e144cb8292 0x4ec2c045c38b9e 0x1a3e0a682588277 0x49a0c2c1850265))) (q (q (w 0x134c2ad41278372 0x1a8e26b855a8373 0x1de23d3c4c90fa5 0x1d3c2b4486f8a62) (w 0x1ab61fd86ac90e3 0x10b2069c0d30f61 0x13c2216c0e907f6 0x1082264c4c903fa)) (q (w 0x16d433c47b18bb2 0xdf41c648738b22 0x21d6340864286fb 0x21de11782310c71) (w 0xd6e1df835b0689 0x1ffa09fc153027d 0x1ed23ffc6c9029a 0x14fc404487984de)))) (q (q (q (w 0x7ec418487b8b8a 0x1e161ea878483f7 0xbf437182b70e3d 0x22a38fc54d048e) (w 0x136c401408b8496 0x21f61cc836c9007 0x1a320b7c06102dd 0x4241878213042e)) (q (w 0x1c562a6871490ff 0x14c42a688710db1 0x160e3d4858290e3 0x1a34069868b05c9) (w 0x42418782130416 0x1c5418640d387a2 0x103c30747158c9e 0x103e07880fd0f0a))) (q (q (w 0x103c38a87390c85 0x164c3d883ae881f 0x1c56305807d0796 0x14fc1c88505075d) (w 0x182c355807d0796 0x135c3ee87148a0b 0xd8e408850506c6 0x1416164820b0615)) (q (w 0x10841d7436386c6 0xeba210c4f90a7e 0x1554434839107ca 0x16242ec84210aae) (w 0x1bc1b143918b26 0x181a1b1c4310aba 0xb2c33c442180de 0xc3c186803f0592))))) (q (q (q (q (w 0xb0c29540a18142 0xf2c1c84593846e 0x84c165866500fa 0x1766282830f061a) (w 0xd8a303c7670c86 0x190c08280f701fa 0x1d9c218855d0c0e 0xe421b1c40f0c5e)) (q (w 0x181e03e83cb0a0a 0x199238ac68f0ff9 0x176407b81050c0e 0x10c42ae864301ef) (w 0x1a0431045d98ece 0x103c1b185d90c46 0x103e037860c86c7 0x189441a854d0f21))) (q (q (w 0x1ed416082c3042e 0x199a10bc62b0d1a 0x103c137c30f04de 0x103c3468666881f) (w 0xf44333440f8c5e 0x103e1b1840e8bb3 0x181e31a87150e51 0x1836282868d061a)) (q (w 0x25e18680970919 0xb2443c860704dd 0x103c2ec82170c1a 0x215210bc3630a5e) (w 0x1f41c8426f820a 0xb2c3de43918cbe 0x9bc43f8390881f 0x24c2fe840f0a0a)))) (q (q (q (w 0x42405043918a3e 0xe44314862b00fa 0x157410b80930bfa 0x1a5c21040a186c6) (w 0x157414a82e501ba 0x18e43ef8582842f 0x82c1098109042e 0x34c318868d0f6a)) (q (w 0x28431186410bea 0x2861b1855d0126 0x1bc04e80fd0c1d 0x85e3ff863681a7) (w 0x9bc282840f01a6 0xe5c21386b500ea 0x4c43a740d387aa 0x9042b88517055a))) (q (q (w 0xb04161864f0a9a 0xe5c213852f061a 0x4c407e88608263 0x84c10b413184a2) (w 0x85a137c2cb0592 0xb2c137830f020a 0x1ad435281310592 0x24c1ea8397084e)) (q (w 0x41404b8636820b 0x1ad435280d30262 0xe5c049842707aa 0x34e42084e8812f) (w 0x28418380970af1 0x10c407b40978c5e 0x25c28f855d0722 0x69204bc6430c5e))))))) (q (q (q (q (q (q (w 0x9f413940a18292 0x126423f40f7847e 0x19e2082c51d067a 0x33c18581e10396) (w 0x4c62a08555052e 0x129a0e5c0df0121 0x204431641e182ea 0x13543834217904a)) (q (w 0xb26250814504df 0x155204bc199012d 0x14ec080880b0fe6 0x5be0b787b286c7) (w 0xdcc29e80dd08dd 0x156c2ab87ef0876 0x10143da81e51016 0x5a21c8c10907a2))) (q (q (w 0x7a42b1416980c2 0xa920f4c2d9052e 0x1bc2f641c5838a 0x16340de82e885b3) (w 0x100c2e242e9856e 0x1592207c8110ab6 0x35e16d829901ae 0x9a414b817710ad)) (q (w 0x218c1b34297846e 0xb6e2aa855706f2 0x17c4210c02d0fc5 0x145c12186e488df) (w 0xc2a246c533072e 0x14643a485630dee 0x159616384e98a76 0x153415284c90ad1)))) (q (q (q (w 0xd4629e83508af3 0x157a2c1c54f10c9 0xcd4393455f893a 0x17c616b87868bb3) (w 0x11d22fac4c306d9 0x94a2fec3350fea 0x154047460790ee 0x116438c4055814a)) (q (w 0x2961f38500811f 0x15541bc840908ca 0x8c43ab86d3104a 0xb432344098a82) (w 0x189a306c7e30d16 0x18ca306c60d0f4a 0x692306c60d00de 0x41c00d843b008a))) (q (q (w 0x9643f080a2834b 0x1c8c18782d1059e 0x7543e042cf81fa 0xadc17480ca8c43) (w 0xba611b82548197 0x1441f580c10161 0x33c18685550aae 0x8dc28f826b0532)) (q (w 0x158a058c5410586 0x33e29d87490dee 0x1afa135c3910d11 0xa66193832105e2) (w 0x15a21c8c011000d 0x15cc37343eb8a5e 0x272311c2ed0a9a 0x210a079c07b01e6))))) (q (q (q (q (w 0x9042f440fb81f6 0x13540a2870e8c4b 0x14fc1ff85528c4f 0x1843b987cc8c53) (w 0x31a316c2b50c57 0x31e202884d1016 0x36401f80090e95 0x274051830d061e)) (q (w 0x207a01fc2590212 0xf6c2b740a38292 0xf6e09f85c48213 0xa921b0c3e106c1) (w 0x4422b7c2e7048e 0x9404381090d8a 0x18d620087528213 0x96411981530cfe))) (q (q (w 0x133c269884d04aa 0x8c4204825282a7 0x93435682a68813 0x116c3604641800a) (w 0x7c3c0465f82e2 0x90415785e68cf3 0xbb42a683ea8bcf 0x12c623c84b087d7)) (q (w 0x12ba1a2c4790689 0x11e41a344af88f2 0x116622c866c868f 0x19c2241c4830cd9) (w 0x11e4277467188f2 0x1216242866c89df 0x19b2245c48b0cd9 0x123c33644898912)))) (q (q (q (w 0x13c623c84f0891f 0x19b20cbc479032d 0x12ac33645358a6a 0x12a6254866c8957) (w 0x19b2299c5330cd9 0x634336452d8a5a 0x117e22f866c831b 0x19b2275c4eb0cd9)) (q (w 0x64433644ed89da 0x6260c4866c8323 0x19b2253c4a70cd9 0x11e430e46a58e8a) (w 0x167e2cf866c8c3b 0x19b2360c6f90cd9 0x14a43364487890e 0x6ce0d9866c8a53))) (q (q (w 0x19b2373c8050cd9 0x144c33641938326 0x1a9e353866c8a27 0x19b2331c4790cc5) (w 0x11e4097427984f2 0xece1d9866c825f 0x19b237bc4790e11 0x184433641b18362)) (q (w 0x1a16342866c8c23 0x19b237cc72f0cd9 0x21ac336427b84f6 0x7ee0fd866c8e13) (w 0x1e7a1adc47906b5 0x784336470f88f2 0x15e623c857883c3 0x19b2246c48d0cd9)))))) (q (q (q (q (q (w 0x11e4264408f811e 0x11e623c879a8993 0x10da336c53b1095 0x122206ac41b01aa) (w 0xcfc3d541898312 0x18dc11f86428837 0x97a244c7570a3e 0x1b8c3e985d103a2)) (q (w 0x189413e80f70ee2 0x14c412382af0bce 0x187c0a0881c83a3 0x20cc07b82830c6e) (w 0x14c4266862f0fa6 0x5062f582470ee2 0x208430787d50f11 0x19540a0854d0ee6))) (q (q (w 0x1896349876284bf 0x22c26f83690175 0x74438e882907ea 0x14c412f863704fa) (w 0x199c38282470ee2 0x73c2a682f90c4a 0x22e32a85eb0282 0x80438784830a2d)) (q (w 0x1f9437183170ad2 0x91c2a6805900ae 0xc5c37140578a62 0x15c35680e50ad6) (w 0x14c4123854d053e 0x188c04840578566 0x208407680050cce 0xc5c142856b10e2)))) (q (q (q (w 0x1b643e988330fca 0x1534270836900ae 0xabc31b82b10a62 0x20e202cc2b30c1e) (w 0x22c02c836b00ae 0x156a02bc655048e 0x1a0431b4059880a 0x15c32182af0117)) (q (w 0x50632a864f05da 0x18920e8c6bf051d 0xdb2100c1cf037a 0x183a12fc38107e6) (w 0x74c33380cb1042 0x93431b874f0402 0xa9c2f3856904be 0xbb42d0854d0b2a))) (q (q (w 0x163434b860e8197 0x73e0e7832301e2 0x7f40e786a50e9d 0x14bc1cb83eb0af2) (w 0xa842a68667085a 0x195417680cb0826 0x1bc32041cf8782 0x7c435f81c7051e)) (q (w 0xf7c21e83210646 0x16842a681cf0402 0xbb402b80cb01d2 0x74419141c78caa) (w 0x1bc06480650642 0xdfc0e3869b0d5a 0xfec074836d0702 0xbb402b80cb0b42))))) (q (q (q (q (w 0x132429640cb8caa 0x1534065856d0ad6 0x1ab2065c65505da 0x93c2b5800700da) (w 0x17a41518509049a 0x1954176854d0196 0x16626680588197 0x1bc04540e98c1e)) (q (w 0x32c2b9866701d2 0xbb402b86430282 0x19ba02bc6550c9e 0x14cc28b40cb9092) (w 0xb407340e9872e 0x32a073c005037e 0x89c027405780ae 0x9340e18184809f))) (q (q (w 0x37c025803a8197 0x1bc2025c32103e6 0xa1c30840df80fa 0xa9c05a86be8283) (w 0x2140ff4185863a 0xa3418a86bf038f 0x7461778324839f 0xb140e9c0f50619)) (q (w 0x14d4124851683e3 0xbbc36f41f388be 0x1b9c1cd86c083fb 0x1840f04201831a) (w 0x56c0b686ae83c3 0x143c1de424f90ba 0x12ac01281b284bf 0xa7e20386a28367)))) (q (q (q (w 0x1642150c2890d71 0x4de09b81a30036 0x13a217cc5351065 0x14c42bc4315859a) (w 0x5ba18bc24705fa 0x20c20b7c1c90572 0x2a436243698d7a 0x1ca054c1110316)) (q (w 0x1362001c0050006 0x11f42ef8379096e 0x13fc37786bb0aaa 0x62e24d851b09f6) (w 0xd9a1bfc2d7052d 0x100c403438187b6 0xf1c29c43bd902a 0x12941e9835487b7))) (q (q (w 0xf761ee866686ab 0x199a08cc1190ccd 0xf7c33343eb8ae6 0xe261c4866687bf) (w 0x199a1f9c40d0ccd 0x109433343f5884e 0x1036215866687f7 0x199a212c4290ccd)) (q (w 0x10fc333438b8716 0xf561ea8666884f 0x199a08ec11d0ccd 0x44c333440b8816) (w 0x47e08f86668227 0x199a214c44b0ccd 0x1114333442b8882 0x10f62238666885b))))))))) (q (q (q (q (q (q (q (q (w 0x199a21fc4430ccd 0x10c41c744418892 0x10c62188574871f 0x42214cc2830531) (w 0x46c0274109850a 0x2a614680a8809f 0xf6a146c49d0cf1 0x151406b44438a4e)) (q (w 0x7a62a281e881af 0x10aa1d6c5210759 0x6ba026c42d009a 0x1c94342818d0622) (w 0x6be11f84a902d6 0x10ae1c5811f0881 0xfe2222c7430c1d 0xbc439643f787ee))) (q (q (w 0xd7a1fcc321064e 0x98c23f44478716 0x2fc039426389fe 0xde01c803680e7) (w 0xe6281850f03f9 0x12320fec18d0d4d 0x16e42e244498e12 0x145a241c32f0897)) (q (w 0x19ca246c23f0a6a 0xd8a24ec3990816 0x12dc1b344ab904a 0x14d40fe44c986f2) (w 0xc34020813083fb 0x46419141318c8a 0x824108873289b3 0xa342af82290286)))) (q (q (q (w 0xea104c17f003e 0x165a089c113023e 0x47e0bf849b00fa 0xed2146c4ab0e45) (w 0x1fc1d843b587ea 0x209427c853f1056 0x146c26a84690aaa 0xcf41e38493089e)) (q (w 0x544196846c80ff 0xbae17582a488db 0xeca249c4990fcd 0x9621d9c5290106) (w 0x1354234400d801a 0x137e2e785e08957 0x14dc17786590091 0x13a615783688093))) (q (q (w 0x124e25c84b70925 0x7dc10d82710455 0x80428980eb0736 0x63437381fd0952) (w 0x12b436740eb8a6a 0x1c1408a845283ef 0x21341c0411585ce 0x96426984cf1016)) (q (w 0x52c3ca42018476 0x1ccc2de841a8297 0x86e03e807b0b22 0xbe2115c1470d91) (w 0x21ea138c283031a 0x133c12985af0fd6 0x58c15042f9903a 0x10c21a41638572))))) (q (q (q (q (w 0x50c11480008543 0x10da0cec19d0432 0xf8433942198542 0x87e10f81108453) (w 0xa8631b86c310bd 0x17b220dc60d0c11 0xa82229c5f708de 0x1e9430f42a18d02)) (q (w 0x14261cd800688df 0x148630f881b0cd1 0x1b6a293c15f0db5 0x127419a85270c42) (w 0x21721efc3df0a42 0xf7c100866902ce 0xeca1efc60f0c5e 0x943668361068e))) (q (q (w 0x940a78668804b 0x1a0432183df08de 0x187c3be84ca804b 0x19401243618cd2) (w 0xf7e032860e804b 0x806334814f0402 0x2044265c14d0cfd 0x100427d82db04b2)) (q (w 0x95424c833d080e 0xd0c0d88753109a 0x9240c3870b0cca 0x118c32d8757050e) (w 0x19430788750242 0x94034805d000e 0xdcc1a745398402 0x124c19e85c506ee)))) (q (q (q (w 0xd144118665078e 0x11d21a7c7570cb6 0x16dc26683738a4e 0x6440e045278b6a) (w 0xe6c003885b02be 0xce425e88370a2e 0xd3c22c8527066e 0x202c33785b70a62)) (q (w 0x194307884f0b6a 0x1a04321846f0c5e 0x80429c861f0e9a 0x8341724025804a) (w 0xc3406c82cf042a 0x196c38883d3061e 0x1a2c12c8135094e 0x3f434081990a42))) (q (q (w 0x62a100c0250c02 0xc3c12c81470336 0x1484231820104aa 0x180407e81990f4a) (w 0x166c0594147804a 0x30c0c180d90b4a 0x24005847d0136 0x204c391880b0992)) (q (w 0x15540e6875302aa 0x1fe407e8757061e 0x48c345884d0d02 0x95427f84fb04b2) (w 0xdb41f986728017 0x12740fb851108b6 0x2c24c865b07ba 0x51c30f8259026a)))))) (q (q (q (q (q (w 0x9430087f90cd2 0x26c00481548017 0x155403a8153039a 0x48c11684fb04f6) (w 0x96412a82c10c86 0x1c8c1878681109a 0x3f40a3861f0016 0x193a004c0250c02)) (q (w 0x53c31784090842 0x2e004860f0cd2 0x53426883e30cfd 0x148c317833706da) (w 0x4d40c3802d0f82 0x1b402f8259000e 0x190c3278379099a 0x8bc11882330dde))) (q (q (w 0x2442682550c1e 0xed2005c61f0016 0x961ea83970a5e 0x193a005c00b0475) (w 0x17c3458007005a 0x183c3d2862f00da 0x193a004c00b0012 0x21cc33787a90e3e)) (q (w 0x1ed42da81e50f46 0x19430082930d1a 0x18bc0cc830704a2 0x2c0ca860e8017) (w 0x11c33283c31002 0x2e34086430012 0x2a016c6830c9d 0x1aec43d400b8eca)))) (q (q (q (w 0xddc2678253001a 0x19a43748361103a 0x2a04dc00904a2 0x2e0cc809b0f4a) (w 0x183c04dc0650c01 0xf3427d8741007e 0x954004800b0cb6 0x2ce06e86968017)) (q (w 0xc3c3448541018e 0x217432d83cd0aae 0x9ac20281030c02 0x30e005861f0012) (w 0xf3404d803f0011 0x4d4061860f0012 0x196c25685d8807f 0x4d4005861f007e))) (q (q (w 0x2022005c2590446 0x155426782f9101e 0xfe2ab849f0806 0x16ba006c00d065d) (w 0x119c12c409b901e 0x16e4201800d0136 0xfc41685570aaa 0x88c004800b0cd2)) (q (w 0x8c10187f08013 0x14a428986110686 0x12640d883b303fa 0x2b2005c2870fee) (w 0x3638580870326 0x12240c6870b0cc9 0xfe143851b0a3a 0x360c682870019))))) (q (q (q (q (w 0x4d40b2826f0c5d 0x9240038021035a 0x9e40c682870496 0x341a181b10cd2) (w 0xe42005c65b0016 0x158c2718487025a 0x20c33781ad0a8a 0x9dc16082f30046)) (q (w 0x3400581410b3e 0x63413882790c9e 0x2e01f82870a6a 0x6b4054802303a1) (w 0x6cc005400d850e 0x4e00984bc8017 0x7fa010c1870db5 0x6b401182ef014e))) (q (q (w 0xfe0108287039e 0x1264043c51b0e6d 0x1afa04dc3c7067a 0x2b61438325102e) (w 0x71a054c21f0151 0xa1c00686bf0622 0x8401f80a90532 0x8c17781fe801b)) (q (w 0x860068287034e 0x56c011c4af0015 0x5b4011403f801a 0x3402e803f000e) (w 0xec27782048047 0x10bc027836b05de 0x10a421f803307d6 0x47440b83a500ca)))) (q (q (q (w 0x10c4056403f8016 0x194019804f05de 0x151420b403387c2 0x1ac433586610c9a) (w 0x138c277836b01ca 0xe417786c5040a 0x4d4019811b0222 0x174084800b001a)) (q (w 0xcc179886e8067 0xccc0958157007e 0xca400a84bd06ba 0x42400681a90356) (w 0xa1c02e83e1095a 0xce3bc8006802b 0xe614382f30a62 0x2b4213873b0065))) (q (q (w 0x17408e838b05de 0xd1c1f0835f050e 0x1de2019c00b0212 0xe3c003837b0e76) (w 0x10c4381403f85de 0x4d40168636809f 0x1ac02782e7001a 0xd7c0198039007e)) (q (w 0x441f0805d002a 0xa1c0118109068e 0x71a005c00b001a 0x4a40da86bf05e2) (w 0x1aba00ac00d050e 0x2c00a800d0022 0x2c05380208017 0x361a1848e8017))))))) (q (q (q (q (q (q (w 0xeea00ac3d50891 0x10c4089402187aa 0xc92011c31d063e 0xe52019c3eb0226) (w 0x7da01cc05300fa 0xc2438d403f88ba 0x3b42788782809f 0xe5c1a180910362)) (q (w 0x1dac0fb80cb0fca 0x11740ad81870a46 0x7b40c14005800a 0xca029c47b08fe) (w 0xf4c38d40338d7e 0x16340fc811480bb 0x2462b782470636 0x1eb2025c04b063d))) (q (q (w 0x126c34e40a7894a 0x14fc2e240a98a3e 0x14bc01040ad8a7a 0x31e20984428187) (w 0x16b4000813f024d 0x1b1c06c858f0b22 0xe72065c22f0e7a 0xf7424e40e5897e)) (q (w 0x119405285c481db 0x134c1298755101e 0x29629d86f5099e 0x4262a7824d0389) (w 0x24417382470309 0x56c01f40918506 0x4562a2837e8223 0x4ec27d814d04a5)))) (q (q (q (w 0x17c208dc40f0aaa 0x7bc0f5412387aa 0x4a616c85f2824f 0x4b6227849f0955) (w 0xd41d880db07b5 0x14c39085a90726 0x146c19e847b03da 0x18a410b84de81b7)) (q (w 0x72423184d50dae 0x3e4085858e827f 0x51e1f284388283 0x4fe096832b027d) (w 0x10d20a6c4150fd1 0x60a0a9c3ef07d2 0x10d2092c1250472 0x173a0aac3ed07ce))) (q (q (w 0x173a0a9c1530a7a 0x49428081551022 0xd34107847d065a 0x4fc23d834b02a6) (w 0x127c227812d0656 0x10ea092c3cd0a36 0x42c2c84147828e 0x20442e4814701f2)) (q (w 0xcac09285a70b56 0x113c09f847b0696 0x146c24f83cd025a 0x1f6c09e818281f3) (w 0x5040a384d50e0e 0xd3410780f90b4a 0x4fc23d847d0696 0x113c24f851b079a))))) (q (q (q (q (w 0xc2a07cc12d0656 0x3e4105844f024e 0x173a07cc51b093e 0x127c236410b81ca) (w 0x4b636b866e824b 0x4b209fc3d50d31 0x3e41a48345004a 0x1fc06d40f98cca)) (q (w 0x84c26a8707027a 0x113c0928495061e 0x3e4395849f078e 0x36e225833080ff) (w 0x164207cc3970245 0xac431741238bb6 0xce2068032824b 0x4b642382190b1d))) (q (q (w 0x13dc27c82a90209 0x4f619e83c70a3e 0x202c43485250b91 0x84c408810d0b12) (w 0x57c317410d8616 0x54e1cc86728283 0x18ba0aac3dd0ce5 0xb0c098415782e2)) (q (w 0xbbc18f4131846e 0x157c3d787d682b7 0x942b0866a82bf 0x13dc1b383ff07ca) (w 0x48a012c37908aa 0x79401282090422 0x155c2aa866102be 0x115c03e807b0676)))) (q (q (q (w 0x19dc2cb848109ee 0x147c0fa80a9092e 0x96300817f0936 0x1c6a091c0350ba5) (w 0x13c09140418082 0x1ec24d82090082 0x5c2e3404183ca 0x16ec2df80010b12)) (q (w 0x79403d8041067e 0x10624d817f02be 0xcd4076865f06d9 0x104c2b0865c809f) (w 0x17ec1cb83b70186 0x1e34027407b8782 0x18dc317807b066a 0x4d4000822b0286))) (q (q (w 0x26419f81a10b76 0x115c19d804107a6 0x19dc03a844d09ee 0x7d42cb80a90902) (w 0x940bf849b0a3e 0x10433b40258c02 0x12040fa80a908ae 0x147c08f802507a2)) (q (w 0x5fc24d85970c02 0x1ac0328604804b 0x13e21184388083 0xdca032c6210c5d) (w 0x1ac31b407b83aa 0x9634080250133 0x2a62f6807d0c15 0x1cb405482bd09b1)))))) (q (q (q (q (q (w 0xfac2b683f5081a 0x14bc1fa83b88153 0x30e329839707aa 0x155c25b840709bd) (w 0x47e2a0880b0aaa 0x204409b821101a5 0x1f406180a90c5e 0x138c08f860103ea)) (q (w 0xb040ed87130f8a 0x9b403a869105aa 0x126c337817f046e 0x147c0bf81db004a) (w 0x10634580408153 0x1c4c01280a9023e 0x2a628f817f03b6 0x16c40ce40c38e86))) (q (q (w 0xd42c781a30342 0x5fc24d8107012a 0x1aac1ca80e4812b 0x39616a823705a6) (w 0x4de00d883504c9 0x1c4c01283ff01c9 0x5fc136807d03ea 0x4dc1b884370a3e)) (q (w 0x8dc34880a907a2 0x1c4c3e280950936 0x8dc34882d504da 0x2a428f817f03ea) (w 0x4d4239866881cb 0x5c10d41438342 0x1e641a481430036 0xd6c19d834506b2)))) (q (q (q (w 0x142c28686b5077e 0x104c332852f0ae2 0x1c4c01284e301ca 0x126c03a86910582) (w 0x5fc11b826d00fa 0x13043ba40178a3e 0x34c2cd83650a8e 0xb5411b81370b1e)) (q (w 0x1a2c03785f281cb 0x5e06180170bda 0x175420180390215 0x13c21d81470bae) (w 0x114132403980fa 0x154c25b80d30036 0x25407280390866 0x180c0fa83d10a82))) (q (q (w 0x1f1401280c3002e 0xb5413681db0e26 0x5fc05482370d22 0x10200bc51f0936) (w 0x1b1a00bc0170186 0x18ba01cc1ed03de 0x2431b4041837a 0x1d6c3bf40458caa)) (q (w 0x19540058874809f 0x2432a40958012 0x30e3ad86f48153 0x24037c06f0c6d) (w 0xa0c43a40d38caa 0x39606982890c6e 0x882085c68b0c6d 0x177415980910a06))))) (q (q (q (q (w 0x75c2ee409190ea 0x34c03780e50122 0x1954004809880df 0x34e23081c08123) (w 0x1de4072c5310cdd 0x20c439182c1058e 0x24430081310c86 0x1bc307864f0332)) (q (w 0x4de32a80090c6e 0x195432781990261 0x18dc09b827f0c86 0x131a098c6550012) (w 0xa0c17983030066 0x193c11f810a8067 0xce1f580328217 0x4de327806f0889))) (q (q (w 0xa5a0a1c2e90c9d 0x5ac418825b08ba 0x19bc16b86d50cd2 0x193c2a0851f07d6) (w 0xa241b482b90c5e 0x51e09881430c6e 0x11d208ac51f0229 0xe841d1843d06fa)) (q (w 0x11041f9838c82bf 0x89c206815f085a 0x1b2a0afc3250d7e 0x2ae18c81130156) (w 0x2ac0af82c1052d 0xfc22e81150cde 0xda428f883104b6 0x193c09882890a82)))) (q (q (q (w 0x50c31b816b028e 0xda415c862f009e 0x4c40a186370512 0xfc061862e809f) (w 0x1bc001815902c6 0x18da001c1310016 0x19bc00188310bba 0x4c402786430066)) (q (w 0x4c3b683a68007 0x193c1ee80030a2a 0xe1a001c04f0c86 0x19941a08049007a) (w 0x14c2c3833d0032 0x6bc09084ff047a 0x17342dd88690b56 0x101c20088110b9e))) (q (q (w 0x1bc30785450aae 0x18bc3ad87c10652 0x1bd4266819902de 0x14640c380290922) (w 0x193c005860107a6 0xa0c1b4825d0cde 0xcc2ee86371062 0xc098865b0216)) (q (w 0x202009c04f0c86 0xeb405780c1003a 0x1bcc14d86ab0306 0x6dc00980d703d2) (w 0x6bc2e085990b56 0x1bd4408875b10d2 0x61c2ab8401080e 0x20c412e862f0242)))))))) (q (q (q (q (q (q (q (w 0x177431b816f06d2 0xcc33785190a8a 0xc32d83d30216 0x193c037860f0332) (w 0x190c00586010506 0xe09b8131009e 0x16002862d012d 0x1c5a009c0930a9a)) (q (w 0x19bc166864304fe 0xb0400182410026 0x6636e862e8027 0xb4420384cd04ce) (w 0x202c10387550dea 0x74002866e803b 0xc3416080130a06 0x183c0498003061e))) (q (q (w 0x1c92002c83100de 0x14009c655055e 0x132a002c0030482 0x135c26882591016) (w 0x95437a82350466 0x19540198874803b 0x7433740298012 0x183c31b88210052)) (q (w 0x7631b885100de 0xb9c12380330045 0x7640de88750506 0x183c410829500ae) (w 0x2432a82b100de 0x1acc0b380030c6e 0x18dc004801d0c5e 0x1407e8012803b)))) (q (q (q (w 0x1bc307801d0482 0xa2427440058006 0x18ac04b40138006 0x190c166866f0a9a) (w 0xb04001836904fe 0x156c1ba8858803b 0x1d6c0a884690b6e 0xad4317845100fe)) (q (w 0x195407e830d003a 0xc037860f0026 0x14334844f0ce2 0xfac18b8874803b) (w 0x18bc15888210cde 0x183c0028669029e 0x18dc004865500de 0xe02011c003003a))) (q (q (w 0x8d426984cf0c6a 0x8c05286f504b2 0x19a400e8637029e 0x146c037860f000a) (w 0x1404a8600800b 0x135c09d80ac803b 0x180400e80988047 0x25404c4005800a)) (q (w 0xa617e8610803b 0x25a019c26b0ca9 0xc54337403f83f6 0x140018261007e) (w 0x7430080090c6e 0x18bc07580c2803b 0x1f441b4829d0cde 0x190c13f86110052))))) (q (q (q (q (w 0x2431b8241003a 0x760028003060e 0x22c00e80130ca9 0x7432a82710c86) (w 0x1552001c003000a 0x7c05381a3039a 0x19c3c98006800b 0x4e15c828b00b6)) (q (w 0x18ba00ec2b90c5d 0xaf43174029856e 0x126112862e807f 0xafa027c2b50c5d) (w 0x76431740538392 0x19e26e862e80b7 0x18ba037c1dd0c5d 0x136c317407f837e))) (q (q (w 0x22e0e484e08103 0x18ba04ac21d0c5d 0x1e2c31740978376 0x2ae396862e814f) (w 0x18ba056c71d0c5d 0x1dcc31740af85f6 0x30e3bb862e8183 0x1e9a06bc4a30c5d)) (q (w 0x200c31740eb8392 0x34e069862e8217 0x18ba098c7930c5d 0x39c317413787f2) (w 0xde0e4803681cf 0x18ba0a1c1730c5d 0x1ec317414783aa 0x4e009862e80f7)))) (q (q (q (w 0x54631e85930cad 0x20220acc0030c3d 0x46c408813b0046 0x1e603c809c8047) (w 0x192021c043070d 0x211c17040658282 0x4b208dc543082a 0xf4406a85cf0b0a)) (q (w 0x4ee2e286bb0eae 0x1794065818109cd 0x86401a800105c2 0x10540a681ef025a) (w 0xf4406a813b0a86 0x6441840358eae 0x4b635488308197 0x8e426868f0045))) (q (q (w 0x16a09dc2430ef5 0x9342c182eb0092 0x16e09287c100fe 0x29628c82310149) (w 0x20c208cc1190c1d 0x57e148814d8262 0x1702031c0630c1d 0x1b2204bc18f012e)) (q (w 0xfc30741398272 0x1c8c07a810c807f 0x19207ac505061a 0x1a086c33501da) (w 0xa7c133413b8276 0x3d4165830f1016 0x58e20d861681eb 0x1be40c485330685)))))) (q (q (q (q (q (w 0x59e1e5866482cb 0x196a0b6c38906d9 0xfcc380416f87a6 0x3e628f80f882e3) (w 0x219a036c06d0c1d 0xabc3b84173848e 0x60e1fa866e8303 0x9d2014c0290c1d)) (q (w 0x9f411f80f70096 0x23421283b88097 0xe7c23a408d8a6e 0xfec33741858a22) (w 0x11640f0800c830f 0x62e00186e88313 0x39a0c6c0030ef9 0x50404b40e7849a))) (q (q (w 0x63e27a8262812f 0x124a02dc14100b5 0xb740f341938a3a 0x66e1eb869e832b) (w 0x19ba0cec54d0cdd 0x152433741a18a5e 0x6a62a5866e834f 0x19ba0d5c52d0cdd)) (q (w 0xbf433741ad8ace 0x6c6179866e835f 0x19ba0d9c2ed0cdd 0xbd433741b589da) (w 0x6ee17b866e836f 0x19ba0dec3010cdd 0x13ac33741bf85fe 0x7161f5866e8383)))) (q (q (q (w 0x19ba0e3c40d0cdd 0x15a433741c98ada 0x73e2b5866e839b 0x15da0e8c55d09e5) (w 0x2dc30741d58aba 0x2d605a860e816f 0x183a05cc0b90c1d 0xaec307405f80be)) (q (w 0x766159860e83af 0x183a08bc1170c1d 0x43c30740c98192 0x2f605f80bc821f) (w 0xc205dc0bf0175 0x2fc0294031817e 0x2fe1fe862680a7 0xaaa0edc3c90e8d))) (q (q (w 0xa403f80e70172 0x39e0d781cc8173 0x77619e83c906a5 0x6840c1819b076d) (w 0x73a0cdc39707aa 0xea0f3c0e50362 0x6020f4c1bb036e 0x39a0c0c2410366)) (q (w 0x68409f40e781ca 0x304418413f8306 0x3f439581588183 0x7b61b7848283d7) (w 0xc920fbc0410549 0x190a0fcc1b1038a 0x73a0fdc64f0162 0x13c06041fd8306))))) (q (q (q (q (w 0x3940e640c1833a 0x69c0e741ff8362 0xa405a82a68403 0x6740df81f6816b) (w 0x6740de80b4837f 0x3ae0758272816b 0x43c08b80ab02b5 0x3940254137826e)) (q (w 0x147c2bf404b8362 0x6560ca812282b7 0x79a0dec1790346 0x6cc0e64187830e) (w 0x2e612680b883ef 0x73c19181c70155 0xc840dd80aa8407 0x32415141bb864e))) (q (q (w 0x45c087803b0082 0x2e60ce80b88083 0x18ca064c19d01cd 0x217c02240e790be) (w 0x45e00f81da821f 0x3240d780eb0559 0x6e2064c0e5033a 0x13c0af40eb880e)) (q (w 0x133c40586aa809f 0x3ac1868555058a 0x13c0fd415f8a82 0x57c060864e809f) (w 0xc3410682150582 0x180407e872b061e 0x2440878669008a 0xea048c1590caa)))) (q (q (q (w 0xa601480b5037e 0x4da05ac0e50259 0x154216410f850a 0x79a02ac1830336) (w 0x2ac0e3808504be 0xf5402a412d83f2 0x3be0e380ee80ab 0x2ea025c01d0095)) (q (w 0x1b8406481870106 0x14c01b819d048e 0x6c4192832101ca 0x14e0e2811d050a) (w 0xdb2041c7310c6d 0xfcc20580250382 0x2ee0e4842d09c6 0x20e0ac80830cd1))) (q (q (w 0x71408e828b0375 0x20c30080c9803a 0x7040e640838122 0x26209bc1ab034e) (w 0x20c3008669029e 0x18e441e86308107 0x181a04cc1b30362 0xc8c1928125050a)) (q (w 0x4740e281c70156 0x254278859e829f 0x7e428781a70092 0x724321828503ce) (w 0x4740e28149029e 0x19a406480990c6e 0xfc19140998122 0x26430040c98232))))))) (q (q (q (q (q (q (w 0x47409640998106 0x17bc07281b1050a 0x24404c81c50c26 0x6c432140998106) (w 0x18c208cc0830122 0x28c334406380c6 0xc840eb86368147 0x7140518063050a)) (q (w 0x264048811d0106 0x1ac02940638232 0x26404180630c86 0x18e30081590122) (w 0x1c4c09187bf0f1d 0x147c32782370f76 0x6cc16084a1060e 0x24432181e9007a))) (q (q (w 0x74147403d8cd2 0x59a041c3250646 0x4842c040998306 0x3cc41380770b22) (w 0x1bf403887b9013a 0x32439886370132 0x20c08981df01e2 0x71404981c70156)) (q (w 0x9432140838c86 0x56a04cc4e3036a 0xd0c332848b02ee 0x2ec1ee83d50966) (w 0x142c0ce864f046e 0x94051c1ab039e 0x138c04c81130c86 0x71401e80830392)))) (q (q (q (w 0x18da01ec6690122 0x32402580838ff2 0x7140d881c70156 0x244031803d0cd2) (w 0x18dc0c5802c8177 0x12c05d81e7033a 0x18c04881c5007a 0x14ac332402d82b2)) (q (w 0x128426a85a30c86 0x6c40c182c1028a 0xf5405f804c807b 0x168c321852b0cca) (w 0xf40a284a109aa 0x71416081b103d2 0xebc27e84ba807b 0x190c33283cb00fa))) (q (q (w 0x104c0c187670942 0x1a1c051404b8cd2 0x26408984d50c86 0x71401e804b0392) (w 0x1eda025c0910cd2 0x18dc27e823f04fa 0x14742d182530976 0x128426a86650796)) (q (w 0xf42098183028a 0x12c07286690122 0xc9204cc063005a 0x44c13e80f701c2) (w 0x1a1c3fd81b50c6e 0x3940a284a1038a 0x71401e81c909aa 0x18c048804b0132))))) (q (q (q (q (w 0xc0ac8669005a 0xd1409f85fa805b 0x12e0d081fc807b 0x32031c7f90c65) (w 0x1fb2006c511072e 0x18a421d835103da 0x28e34184528133 0xc8418f80e30df5)) (q (w 0x6cc0ec81f7039e 0x1f0c2c740bb833a 0xb240ac40bf8bc6 0xfc08740e18cd2) (w 0x43e345845281c7 0xc740d9803f0081 0x1d62020c03f0366 0xf7c20286370292))) (q (q (w 0x44e0ac8669005a 0x17cc2ff87f90145 0x19a40cc80e10226 0x91c01440a382b2) (w 0x1a014c0490c9e 0x1c1405b811380da 0xfc327819d0172 0x5241478683007f)) (q (w 0x24404981590332 0x2de051866901c2 0x334321801b02f1 0xa40cf80a10f7e) (w 0x193c02082070156 0x52412b86830292 0x24405b818d02b2 0xa6051866901c2)))) (q (q (q (w 0x18dc01488210059 0x4e00986008053 0xa2020c85f0051 0x4e04880e10026) (w 0xac062805107e1 0xe142e6858b0b36 0x274068809909a6 0x1b4c37e83cf0f2e)) (q (w 0x1f2c07f8697080a 0x56402083d10942 0x19a401680e10026 0xa602f80068027) (w 0x3e4329402b80da 0x1d54009402d81be 0x18ec01686468083 0xb440c8722805b))) (q (q (w 0x14342a8886c805b 0x19a440d815880a3 0x6f2048c63700db 0x1efc00f871100ee) (w 0x4c28c80e1032a 0x3cc32d86690942 0x5bc0ac83070f72 0x53203bc6010c86)) (q (w 0x18dc04cc01d04fa 0x1de03680e100ee 0xc408483f300a1 0x1bc024831305d6) (w 0x15c098807f0032 0x1c4183883102ba 0xa54030801d07ba 0x104422f40198482)))))) (q (q (q (q (q (w 0x5743278243022a 0x4c07086431062 0x38404c801900c2 0x218403b809102b2) (w 0x20c334401980da 0x6200ec01900d6 0x195400cc01d07be 0xc602186fc803b)) (q (w 0x1804334828d0039 0x74a00ec1590026 0x19a400986ab06c6 0x133c3e381011016) (w 0x1ac03186f501d6 0x6400e80130cd2 0x64022401d82b2 0x43a00cc01d10be))) (q (q (w 0x761ef812901c2 0x190c00982a10031 0xd4426980348087 0x29429d80e10af6) (w 0xd633480130032 0x19a4267859d0b89 0x1fec00c840307fe 0x14633484a10292)) (q (w 0x1aac3df81e30295 0x69401a84d30236 0x1442a9835101aa 0x21840a482570d06) (w 0x98418381590942 0xf4428c86690086 0x4c29d801d0032 0x20fa01ac0e7003b)))) (q (q (q (w 0x643e388010fb2 0xd40ac80130cd2 0x4c00e80a88027 0x6420280408027) (w 0x5f401740138026 0x7623180128033 0x11641ea882f01d1 0x4ac0c2402f8026)) (q (w 0x15c28b82a51062 0x904157819d0366 0x1b0c0d587430c9e 0xd6009830708b2) (w 0x454327805700b5 0x11640ab88310486 0x62020c013060e 0xb7c2e186ab00fa))) (q (q (w 0x101c2e787b901e6 0x1043aa88111016 0x7840b785190a76 0x663218013006a) (w 0x45c332809f0335 0x64321865b003e 0x4c01a81e102de 0x660ac863710be)) (q (w 0x35c42f86c30059 0x129c0ac81990522 0xd6009809302ae 0x10630b83150c25) (w 0x1040b5867d011d 0x194a020c0130a76 0x10e18a8651022e 0xbc02186a10c75))))) (q (q (q (q (w 0x7841fe802d0482 0x10442f86c30aae 0x6431b853b006a 0x704045402d8026) (w 0x23c2398485066e 0x6ac22c84a902d6 0x91409d40358026 0x42c1b681a90732)) (q (w 0x116425486ff0186 0x10600981570356 0x24c020804f0ca9 0x5ac39f808e8083) (w 0x4c13584050c2e 0x1540d681648087 0x1841d28007002a 0x5ac01a84730686))) (q (q (w 0x78422c84a90dfe 0x3f407a40158026 0x10c00a86170c26 0x543508654802b) (w 0x18dc016885f0082 0x1ac30040158032 0x5ca00ac637002a 0x6a40c340198732)) (q (w 0x12b4009402d838a 0x10619a8012806b 0x4a021c45b0025 0x11dc009404f88ba) (w 0x15623a801280a3 0x4a031c4710025 0x584009406780ce 0x1be040801280db)))) (q (q (q (w 0x4a03bc01d06cd 0x11c009407f815e 0x2063e78012808f 0x4a041c6ed0025) (w 0x1f04009408b8216 0x2462fe8012811f 0x4a049c01d05b5 0x194009409982ea)) (q (w 0x27e22c801280cb 0x4a050c1e10025 0x8a400940a3849e 0x2a600e84c8814b) (w 0x36a057c0ed0025 0x444009401d803a 0x2b60568012816f 0x4a05cc1550025))) (q (q (w 0x1ec00940c38282 0x3160a3801280f7 0x4a066c1430025 0x54c00940d18d6e) (w 0x25e04b801281ab 0x4a06bc10d0025 0x624009405b80b6 0x4e0b8801281b7)) (q (w 0x1e8407b82c1019d 0x196c002801f02ee 0x9f4056853502de 0x1d3428c853b047e) (w 0x1ac050860102b2 0x272002c0150c6e 0x9d403a80ff07a2 0x180404ec27d047e)))))))))) (q (q (q (q (w 0x3dc0c88830819f 0x18dc00285350362 0x1f240b14005802a 0x18040ac81990d86) (w 0x209c33e80cc81bf 0x193a070c53b013e 0x1952073c6550aca 0x384074c85f03d6)) (q (w 0x13401d40e18c02 0x102c1fb83d5011a 0x7441b680db001a 0x1fc04b80d30066) (w 0x8fc29a809f10be 0x1b430080a103aa 0x74406d400d8322 0xff429181c3005e))) (q (q (w 0x3406f875501ce 0x38403681910266 0x1ac11f8535013e 0xdb40338054801b) (w 0xe64246402f8102 0xba019c09f0352 0x1b401980e901a6 0x18040c8823f013e)) (q (w 0x14035800d1062 0x152002c0150c6e 0x21d4002400d9092 0xbe3ae8158802b) (w 0x193c368819d0a2d 0x8e40680228067 0x1a2c003805b0c9d 0x1e04f80cd00be)))) (q (w 0x12d400c808100a9 0x101c2e2864f026a 0x16d4345880b04b2 0x27c0ac80070ea6) (w 0x5432a88490a6a 0x562003c0050012 0x1e00280070f4a 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,216056316706820),(1,169),(2,835636),(3,1040486),(4,532533),(5,106115154387097),(6,124257968619647),(9,118761350340704),(10,1491046),(11,56628808704041),(14,477431043625361412),(16,1108003719121911904),(17,6509994029),(18,60480052191273),(19,756693258285949060),(20,10872717340),(21,1327132),(22,986394433548173408),(23,3691421741),(24,831924723866438086159296045061),(25,9076816013238465445946),(26,15638012073),(27,97318054649901),(28,61026586763311),(30,7379382245903326511193),(31,7121267440456820949020),(32,1646789),(33,1925347),(34,1573044),(35,14765711561),(36,106114751537196),(37,9445858983856384753760),(39,1859747),(40,129757942939812),(41,3914958193967011518789530511843357),(42,129757540286628),(43,15905325114),(44,15905595421),(46,40134926139417),(49,129757943185572),(50,119859922100268),(51,15906480172),(55,15906725932),(57,810731505609375773),(59,490950639540076588),(60,396364598112100371),(61,1017933375707750444),(63,13758652460),(64,15705260229),(65,129757942816931),(67,31435871735624143372337174),(68,74356059178275094559613072),(69,129208186863660),(71,129755526758563),(72,129757540327477),(73,36876591398278577418453036),(74,106114751782956),(76,12148056210),(77,463918595274227734),(78,609124837009790507361799217177),(79,1859686),(81,13490266265),(82,120960373563545),(83,7121285486198257819692),(84,499959488263700524),(85,106114751643692),(86,869295895300423724),(87,14698487904),(88,4362559543),(89,3579064701703625629725),(90,7896030721796641849470),(91,13490266275),(92,120960373563488),(93,77380329122718077049356316),(94,981886983751221277),(95,20937734416419512377607104470248980484),(96,855786745685327916),(97,11074297900),(98,15906586668),(99,1004359347591594057),(100,77378373754329411734568988),(101,1062952328544780332),(102,129757539770412),(103,609124837009790507365490761757),(104,1859737),(105,8670771446647633502252),(106,120960977666249),(107,110511858122796),(113,9445602261082954891292),(114,16577388670),(119,57429880105955486069669984),(123,9076667383459068944550),(125,3246811620502199779345),(130,463924643527991334),(137,10872832028),(142,106113677860960),(143,567514579903823901),(146,106115557187628),(147,4353900032388126728239),(151,5071211524843159262822410688315495),(155,1153050709974827110),(156,30240126869539),(158,4538362960727824130103),(159,118210788573280),(168,64684910866706863630016537),(172,40),(180,12148088997),(182,1053962173599522912),(183,13422501913),(192,8744815142966182453374),(193,122609975935072),(199,3837386676579804274711),(200,100616522457190),(201,490951190168395849),(203,819750800968704103),(206,16845856894),(208,16577650814),(211,16846250110),(212,16846119038),(216,106115691372670),(217,106115691405438),(219,106115691307134),(226,141300197212256),(227,122606217838688),(228,1153052361390276734),(229,963858841145106578),(230,9445859000902036734078),(236,106115557187612),(238,31435871731112847029248008),(244,106115691053182),(245,35737148039193),(248,35738087579677),(249,1126015367845797990),(250,531454995149824019),(252,58337460022480482365063264),(255,9445858996500970266750),(256,9445840980455139557502),(257,42540367076643057860340826558803214380),(277,30240126869509),(309,53330676260889),(320,968378385771700377),(386,1941557),(418,13423403111),(419,14362927207),(426,360328107062009881),(427,328789163828871193),(448,269902968419188923580549472274),(452,114912724066400),(478,119687567288489461315674144),(482,4685909894469454659609),(490,14564384864),(492,117660227125301),(494,14564270176),(495,1253404),(505,14832738400),(532,9445723876418527690848),(533,77379443782593027605930080),(547,65289410742128094764662880),(565,463904850170945558),(572,131407344443495),(600,128106527785063),(606,12282388612),(643,83018027180057),(644,14161297540),(666,16577388646),(702,213862125879372),(704,218255339962372),(712,217706389553168),(730,26642653225),(744,117658147291287),(762,131407546106060),(765,117661167190105),(782,109962437927015),(817,14362271847),(822,69825498357805),(826,117657945514073),(829,884795),(833,3959857188),(836,53330676531229),(837,483381),(842,50581092016169),(853,3911115109377417396240),(865,8523620381),(873,753723),(882,990910679371653282),(885,109961364119641),(890,1040492),(891,5071211524843159262822961450909799),(894,396339309344661509),(898,9224241334949502181530),(902,32439150157865),(913,35738288889881),(917,35737148137504),(921,16624427273292065200537604),(922,3800475185030400983044),(925,135804451750084),(928,8188076061),(929,6510043165),(936,4990007617582793082266803685818393),(937,753717),(938,1040476),(940,6174449700),(943,1810559),(944,1523835),(948,463904850171043881),(951,1810554),(974,117658348617879),(978,3557138473),(1015,436900846807261209),(1018,1351733),(1029,745501),(1030,794715),(1032,876589),(1040,6509994013),(1048,1482914),(1053,463901001746030614),(1058,3579064689608527888401),(1060,1941631),(1062,434195),(1065,69826908110910),(1071,1482780),(1082,1490997),(1086,15705202892)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2465309,get4 s2465309 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2465309 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (w 0x64406180d306d9 0x661cc850900fe 0x6a404080650051 0x12f400c8517034e) (w 0x27c06685351042 0xa60d4836c8033 0x7cc28b824b0225 0x21f400a8535013e)) (q (w 0x1bc00388210052 0x54003801900ce 0x142434180328033 0x15409a8065019a) (w 0x1429a809f0102 0xb40e28137018a 0x1c00a81b10032 0x140048655000a))) (q (q (w 0x6401180048033 0x27c3fa80548053 0x6c40e281370102 0x1e00a8007005a) (w 0x1c0ac870d00ad 0x6400280290012 0x1600280090caa 0x6740d981250405)) (q (w 0xbc3214007838a 0x564386864e8013 0x3ba00cc637002b 0x11a014c0bd010a) (w 0x1744097402f8ebe 0x67400281d90e0a 0x18dc18280908067 0xee42f802b009e)))) (q (q (q (w 0x68c1de84e505c5 0x160400d81070b66 0xe406c87330002 0x943b4883b03ea) (w 0x126c115813902fe 0x18da000c0050a36 0x208431b401b8f4a 0x682023c03b0073)) (q (w 0x3fc1e887510d86 0x18041eb8397080a 0x2dc418404d8076 0x21140f780be80b7) (w 0x9403e86fd08d6 0x1407f864302b2 0x1fbc33283c50832 0x19d420283070e86))) (q (q (w 0x27202fc03b01fe 0x17c36180e50362 0x13433186010076 0x18da023c005008e) (w 0x133402a81350eb2 0x34402084050ab6 0x11c03580470076 0x67409286f6808f)) (q (w 0x13600281b101ca 0x35428487a500c9 0xf8402080a500d2 0xdb40f4820080bf) (w 0x7140c181a10856 0xf741cb8013015e 0xff43a986368027 0x10404c800c80cb))))) (q (q (q (q (w 0xbc009406780c2 0x440064013808e 0x2e4288839b00e6 0x11c01d80650082) (w 0xe242fa81cc801b 0x111c1af805503d2 0xe6c039800f0022 0x2e439d85110a1a)) (q (w 0xf7405780410076 0x152007c047038a 0x1e9412c80c5026a 0xfcc31b836d0086) (w 0x1040ac800d001e 0x4c1a38047015e 0x1444033400d800a 0x1dbc023800d0172))) (q (q (w 0x6dc0cb400f8a76 0x130c09981ff039a 0x10a2008c005098a 0x440b6835f004e) (w 0xe6c04c8071011e 0x20c428885150a1a 0x2bc02080b90e76 0x460e2805b07ba)) (q (w 0x13340c087610ab1 0x10c030809900aa 0xff41f9804106da 0xd1c006800f0022) (w 0x1402380af0026 0x5643af805e801b 0x22007c00d0c6e 0x34431b807b00a6)))) (q (q (q (w 0x11c02080a3015e 0x22401440098076 0x29c04a80490156 0x14c072802d03f2) (w 0x47400582850362 0x3400780088023 0x18da004c00d00d6 0x5c000400d90ea)) (q (w 0x13c06180628003 0x2084007c02b1092 0xc31b80090962 0x4e31b866d000a) (w 0x56430080010009 0x1bac18386430c6e 0x1a2c01f40018012 0xe400980010c6e))) (q (q (w 0x401186368003 0x1d0c026864e8003 0xf7c0ac84050d2a 0x3400582850c6e) (w 0x196a000c0130002 0x141c010400b8012 0x2c33285370c02 0x5640008009068a)) (q (w 0x3a009c005001a 0x240ac81990962 0x3ec2c8400f800a 0x49c2da841d0756) (w 0x12e442985610bf2 0x1dc04980a90326 0x1bd42ab880b06f2 0x126c29d851b001e)))))) (q (q (q (q (q (w 0x4c1d485fb02b2 0x1e9400286370012 0x107a007c1590c6e 0x214c2b0833d01ba) (w 0x16d405480930bae 0x1bd440587550cb6 0x146c00483df0c6e 0x6c002853b0936)) (q (w 0x3e00781590002 0xca009c03d0009 0x11e200dc0e50362 0x71c09a81c90116) (w 0x32410380ab06ae 0x8600281b1038a 0x540ce804b0035 0x196c30084b10042))) (q (q (w 0x40ac8199038a 0x3c00681b10012 0xe0200ac0050c6e 0x15541ec84070326) (w 0x4fc27d880b0ea6 0x14426825904aa 0x17407880068037 0x1e9432d86010036)) (q (w 0x340728637002a 0x4007834502b2 0x722003c0050012 0x41416084fd018e) (w 0xf1c043818f04d2 0x1424c851b067a 0x7240c1865b0cca 0x140bf802509c6)))) (q (q (q (w 0x240e281590c86 0xb043b48158801b 0x18dc3218005001a 0x62006c001001e) (w 0x39400880e30176 0x1c00681c5050a 0x217c000c001001e 0x2006c6c3000f)) (q (w 0x20c418400f80d6 0x2418384b100ae 0x5c0cc80050002 0x46321800502b2) (w 0x15f400e85cb0061 0x561b788111016 0x3940d880cf000d 0x5e0008011001a))) (q (q (w 0x2c002809b0cc9 0x9d403a80f702ee 0x340d8828101ca 0x4411f827d002e) (w 0x540ee400d8002 0x9f4056801f06aa 0x340008011047e 0x56002833d0932)) (q (w 0xe5c1ea80830dc9 0x1bd433283fd099a 0x5bc00a84b10eaa 0x2430081590006) (w 0x40058007001a 0xdc0fc4007800a 0x2b4030879d0396 0x8fc13e81b104ea))))) (q (q (q (q (w 0x4fc00880e50002 0x140068009068a 0x600780070006 0x1e42f8003808a) (w 0x193a000c0010ca9 0x81c26682c70196 0x14ec1878555061a 0x180400080fd0006)) (q (w 0x7ac0004009800e 0x2630080070012 0x142005c0d71061 0x2006c041006a) (w 0x32a007c00704d6 0xc3c2fb84cd040e 0xc20287430ab6 0x3c00080070206))) (q (q (w 0x5a402c800c8023 0x44081872b0bde 0xc0078001000e 0xe0c05986aa801b) (w 0x1a2429e820b0426 0x1d04406830f0876 0x101400686eb0bf2 0x1c008800f0206)) (q (w 0x544324400d8002 0xcf409e8092801f 0x202c28d864b0c72 0x1da008c0050932) (w 0x101c31f80158326 0x4436980b10cf6 0x4fc05a80c1001e 0x1c8c160880b068a)))) (q (q (q (w 0x3400480030016 0x3e0028001000e 0x4600180090181 0x160439a817b08f9) (w 0x1e408f8591080e 0x1bf410a81f10da6 0x2430c86490cae 0xc3c39181e51016)) (q (w 0x187400080fd0a36 0x101c00a4017800a 0x185430d86d30cf6 0x5c02e80051016) (w 0x1c8c160800f0022 0x4c000800701fa 0xc0058345027e 0x7ac0028009001a))) (q (w 0x63008001000e 0x806b0005 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1.H1 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h28 h30 h56 h58 h60 h62 h64 h74 h106 h120 h122 h126 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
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
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3931 u56 56) u120 120)
  have u67 := (R (R Z3932 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u39 := (R (R Z4124 u56 56) u120 120)
  have u103 := (R (R Z4125 u56 56) u120 120)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2465309 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R u71 Z1174 71),(R u62 Z2339 62),(R (R Z3956 u56 56) u120 120)⟩,⟨(R Z519 u3 3),Z1423,(R Z2619 u179 179),(R Z519 u3 3)⟩,⟨Z772,Z1595,(R (R (R u57 Z2929 57) u58 58) u185 185),Z772⟩,⟨Z932,(R u101 Z1939 101),Z3321,Z932⟩⟩,⟨⟨Z181,Z1219,(R Z2406 u39 39),Z3999⟩,⟨(R (R Z571 u28 28) u140 140),Z1490,(R u60 Z2662 60),(R (R Z571 u28 28) u140 140)⟩,⟨Z811,Z1655,(R u57 Z3010 57),Z811⟩,⟨(R (R Z994 u28 28) u148 148),(R u106 (R u74 Z2156 74) 106),Z3469,(R (R Z994 u28 28) u148 148)⟩⟩,⟨⟨(R u7 Z342 7),(R u121 Z1268 121),Z2482,Z4043⟩,⟨Z656,Z1553,(R u37 Z2716 37),Z656⟩,⟨Z875,(R (R (R Z1791 u3 3) u33 33) u39 39),(R u62 (R u57 Z3112 57) 62),Z875⟩,⟨Z1056,Z2223,Z3661,Z1056⟩⟩,⟨⟨(R u106 (R u74 Z476 74) 106),Z1341,(R u121 Z2532 121),Z4141⟩,⟨(R u71 Z739 71),Z1574,(R (R Z2803 u120 120) u126 126),(R u71 Z739 71)⟩,⟨Z899,Z1868,(R (R Z3232 u64 64) u191 191),Z899⟩,⟨(R u7 Z1132 7),(R u106 Z2264 106),Z3820,(R u7 Z1132 7)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1183,(R Z2351 u42 42),Z3965⟩,⟨Z531,Z1431,Z2643,Z531⟩,⟨Z777,Z1614,(R u121 Z2938 121),Z777⟩,⟨Z947,Z2048,Z3328,Z947⟩⟩,⟨⟨(R Z189 u67 67),(R Z1231 u120 120),Z2415,Z4009⟩,⟨Z577,Z1497,Z2677,Z577⟩,⟨(R u65 Z840 65),Z1712,(R u57 Z3014 57),(R u65 Z840 65)⟩,⟨Z1000,Z2170,Z3505,Z1000⟩⟩,⟨⟨(R u71 Z366 71),(R u121 Z1276 121),Z2486,Z4053⟩,⟨(R u74 Z679 74),Z1558,(R u101 Z2742 101),(R u74 Z679 74)⟩,⟨Z879,Z1818,(R u121 Z3142 121),Z879⟩,⟨Z1076,Z2232,Z3670,Z1076⟩⟩,⟨⟨(R u106 (R u74 Z481 74) 106),(R (R Z1363 u28 28) u155 155),(R (R Z2562 u58 58) u178 178),(R (R Z4154 u56 56) u120 120)⟩,⟨(R u71 Z746 71),Z1581,(R (R Z2830 u39 39) u56 56),(R u71 Z746 71)⟩,⟨Z904,(R u101 Z1891 101),Z3259,Z904⟩,⟨(R u7 Z1145 7),(R u37 Z2284 37),Z3866,(R u7 Z1145 7)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z1194,(R u106 Z2373 106),Z3980⟩,⟨(R Z541 u67 67),(R Z1445 u124 124),Z2647,(R Z541 u67 67)⟩,⟨Z790,Z1634,(R u121 Z2942 121),Z790⟩,⟨Z958,(R u57 Z2076 57),Z3385,Z958⟩⟩,⟨⟨(R Z295 u69 69),(R u57 Z1242 57),Z2435,Z4017⟩,⟨(R Z621 u5 5),Z1528,(R (R Z2698 u120 120) u124 124),(R Z621 u5 5)⟩,⟨(R u65 Z856 65),(R (R Z1737 u33 33) u42 42),(R u121 Z3038 121),(R u65 Z856 65)⟩,⟨Z1020,(R Z2194 u171 171),Z3550,Z1020⟩⟩,⟨⟨(R u1 Z398 1),Z1288,(R u57 Z2493 57),Z4067⟩,⟨(R u7 Z710 7),Z1563,(R u62 Z2762 62),(R u7 Z710 7)⟩,⟨Z883,(R Z1840 u164 164),(R u121 Z3150 121),Z883⟩,⟨Z1109,(R u60 Z2242 60),Z3703,Z1109⟩⟩,⟨⟨(R u106 (R u74 Z486 74) 106),Z1388,(R Z2589 u122 122),(R u106 (R u74 Z486 74) 106)⟩,⟨Z758,Z1585,(R (R Z2855 u103 103) u120 120),Z758⟩,⟨Z908,(R u37 Z1907 37),Z3263,Z908⟩,⟨(R u71 Z1158 71),(R u37 Z2291 37),Z3941,(R u71 Z1158 71)⟩⟩⟩,⟨⟨⟨Z156,(R Z1206 u56 56),Z2389,Z3987⟩,⟨Z555,(R (R Z1470 u30 30) u157 157),(R u60 Z2655 60),Z555⟩,⟨Z800,Z1646,(R u60 (R u57 Z3000 57) 60),Z800⟩,⟨Z970,(R u121 (R u106 Z2096 106) 121),Z3430,Z970⟩⟩,⟨⟨(R u71 Z330 71),(R u57 Z1250 57),(R (R Z2460 u64 64) u176 176),Z4034⟩,⟨Z635,Z1537,(R u37 Z2706 37),Z635⟩,⟨Z866,(R u106 Z1758 106),Z3105,Z866⟩,⟨(R Z1047 u5 5),Z2219,Z3635,(R Z1047 u5 5)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58) u154 154),(R u121 Z2516 121),Z4109⟩,⟨(R u7 Z722 7),Z1568,(R Z2776 u56 56),(R u7 Z722 7)⟩,⟨Z892,Z1846,(R (R u62 (R (R Z3183 u30 30) u58 58) 62) u190 190),Z892⟩,⟨Z1124,(R u106 Z2253 106),Z3754,Z1124⟩⟩,⟨⟨Z497,Z1392,Z2594,Z497⟩,⟨Z768,Z1590,(R u57 Z2924 57),Z768⟩,⟨Z919,(R u37 Z1913 37),(R (R (R Z3316 u120 120) u124 124) u126 126),Z919⟩,⟨(R u71 Z1167 71),(R u101 Z2316 101),Z3948,(R u71 Z1167 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u71 Z1175 71),(R u62 Z2343 62),Z3959⟩,⟨Z522,Z1425,Z2633,Z522⟩,⟨Z774,Z1597,(R u121 Z2935 121),Z774⟩,⟨(R Z938 u3 3),Z2022,Z3322,(R Z938 u3 3)⟩⟩,⟨⟨Z184,Z1220,(R Z2408 u39 39),Z4000⟩,⟨(R (R (R Z572 u10 10) u28 28) u140 140),Z1494,Z2663,(R (R (R Z572 u10 10) u28 28) u140 140)⟩,⟨(R u1 Z819 1),Z1656,(R u57 Z3011 57),(R u1 Z819 1)⟩,⟨(R (R Z995 u28 28) u148 148),(R u106 (R u74 Z2158 74) 106),Z3488,(R (R Z995 u28 28) u148 148)⟩⟩,⟨⟨(R u7 Z343 7),(R u121 Z1270 121),Z2483,(R (R Z4046 u56 56) u120 120)⟩,⟨(R (R (R Z673 u10 10) u30 30) u142 142),Z1554,(R u101 Z2729 101),(R (R (R Z673 u10 10) u30 30) u142 142)⟩,⟨Z876,(R (R (R Z1813 u67 67) u97 97) u103 103),(R u57 Z3117 57),Z876⟩,⟨Z1060,(R u60 Z2229 60),Z3663,Z1060⟩⟩,⟨⟨(R u74 Z478 74),Z1355,Z2541,Z4142⟩,⟨(R u71 Z740 71),Z1577,Z2806,(R u71 Z740 71)⟩,⟨Z901,(R u37 Z1875 37),(R (R Z3233 u64 64) u191 191),Z901⟩,⟨(R u7 Z1135 7),Z2276,Z3823,(R u7 Z1135 7)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z1184,(R u106 Z2356 106),Z3972⟩,⟨Z535,Z1432,Z2644,Z535⟩,⟨Z778,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R u121 Z2939 121),Z778⟩,⟨Z948,Z2055,Z3373,Z948⟩⟩,⟨⟨(R Z270 u5 5),(R Z1232 u120 120),Z2418,Z4010⟩,⟨(R u74 Z583 74),Z1498,Z2683,(R u74 Z583 74)⟩,⟨(R u65 Z843 65),Z1724,(R u57 Z3015 57),(R u65 Z843 65)⟩,⟨Z1009,Z2188,Z3506,Z1009⟩⟩,⟨⟨(R u71 Z368 71),(R u121 Z1277 121),Z2487,Z4057⟩,⟨Z702,Z1559,Z2748,Z702⟩,⟨Z880,Z1819,(R u121 Z3143 121),Z880⟩,⟨Z1080,(R u60 Z2233 60),Z3689,Z1080⟩⟩,⟨⟨(R u106 (R u74 Z482 74) 106),(R (R Z1364 u28 28) u155 155),(R (R Z2563 u58 58) u178 178),Z4157⟩,⟨(R u71 Z748 71),Z1582,Z2843,(R u71 Z748 71)⟩,⟨Z905,(R u101 Z1901 101),Z3260,Z905⟩,⟨(R u7 Z1146 7),(R u37 Z2285 37),Z3868,(R u7 Z1146 7)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z1196,Z2382,Z3982⟩,⟨Z546,(R Z1446 u124 124),(R u60 Z2649 60),Z546⟩,⟨Z794,Z1637,(R u121 Z2943 121),Z794⟩,⟨Z961,(R u57 Z2080 57),Z3386,Z961⟩⟩,⟨⟨(R Z298 u69 69),(R u57 Z1244 57),Z2437,Z4019⟩,⟨(R Z625 u5 5),Z1529,(R (R Z2699 u120 120) u124 124),(R Z625 u5 5)⟩,⟨Z859,(R u106 Z1749 106),(R u121 Z3039 121),Z859⟩,⟨Z1021,(R Z2195 u171 171),Z3608,Z1021⟩⟩,⟨⟨(R u1 Z402 1),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R u57 Z2497 57),Z4071⟩,⟨(R u7 Z713 7),Z1564,(R u62 Z2770 62),(R u7 Z713 7)⟩,⟨Z884,(R Z1842 u164 164),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190),Z884⟩,⟨Z1112,(R u60 Z2243 60),Z3746,Z1112⟩⟩,⟨⟨(R u74 Z487 74),Z1389,(R Z2591 u122 122),(R u74 Z487 74)⟩,⟨Z759,Z1586,(R (R Z2856 u103 103) u120 120),Z759⟩,⟨Z909,(R u37 Z1908 37),Z3300,Z909⟩,⟨(R u71 Z1161 71),(R u101 Z2304 101),Z3942,(R u71 Z1161 71)⟩⟩⟩,⟨⟨⟨Z158,Z1209,Z2392,Z3991⟩,⟨(R (R (R Z567 u10 10) u28 28) u140 140),(R (R Z1472 u30 30) u157 157),(R u60 Z2656 60),(R (R (R Z567 u10 10) u28 28) u140 140)⟩,⟨Z801,Z1652,(R u60 (R u57 Z3001 57) 60),Z801⟩,⟨Z971,(R u121 (R u106 Z2100 106) 121),Z3443,Z971⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u57 Z1251 57),(R (R Z2461 u64 64) u176 176),Z4035⟩,⟨(R Z647 u69 69),Z1538,(R u37 Z2710 37),(R Z647 u69 69)⟩,⟨Z869,Z1765,(R u62 (R u57 Z3106 57) 62),Z869⟩,⟨Z1050,Z2220,Z3644,Z1050⟩⟩,⟨⟨(R u74 Z469 74),(R u74 Z1320 74),(R u121 Z2519 121),(R (R Z4110 u56 56) u120 120)⟩,⟨(R u7 Z723 7),Z1569,Z2786,(R u7 Z723 7)⟩,⟨Z894,Z1852,(R (R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64) u190 190),Z894⟩,⟨Z1126,Z2258,Z3756,Z1126⟩⟩,⟨⟨Z499,Z1393,(R Z2615 u179 179),Z499⟩,⟨Z769,Z1591,(R u57 Z2925 57),Z769⟩,⟨Z921,(R u101 Z1933 101),Z3317,Z921⟩,⟨(R u71 Z1169 71),(R u101 Z2317 101),Z3952,(R u71 Z1169 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1177,(R u62 Z2345 62),Z3962⟩,⟨Z525,Z1426,Z2641,Z525⟩,⟨Z775,Z1604,(R u121 Z2936 121),Z775⟩,⟨Z944,(R (R Z2034 u39 39) u56 56),Z3324,Z944⟩⟩,⟨⟨Z187,Z1222,Z2411,Z4001⟩,⟨(R u74 Z573 74),Z1495,(R u60 Z2667 60),(R u74 Z573 74)⟩,⟨(R u1 Z825 1),Z1657,(R u57 Z3012 57),(R u1 Z825 1)⟩,⟨(R (R Z996 u28 28) u148 148),(R u106 (R u74 Z2161 74) 106),Z3500,(R (R Z996 u28 28) u148 148)⟩⟩,⟨⟨(R u7 Z344 7),(R u121 Z1271 121),Z2484,Z4049⟩,⟨(R (R Z674 u10 10) u142 142),Z1556,(R u101 Z2736 101),(R (R Z674 u10 10) u142 142)⟩,⟨Z877,(R (R (R Z1814 u67 67) u97 97) u103 103),(R u57 Z3118 57),Z877⟩,⟨Z1067,Z2230,Z3665,Z1067⟩⟩,⟨⟨(R u106 (R u74 Z479 74) 106),Z1358,Z2548,(R (R Z4143 u56 56) u120 120)⟩,⟨(R u71 Z742 71),Z1579,Z2817,(R u71 Z742 71)⟩,⟨Z902,(R u37 Z1885 37),(R (R Z3234 u64 64) u191 191),Z902⟩,⟨(R u7 Z1137 7),(R u37 Z2278 37),Z3824,(R u7 Z1137 7)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1187,(R u106 Z2366 106),Z3973⟩,⟨Z538,Z1437,Z2645,Z538⟩,⟨Z780,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R u121 Z2940 121),Z780⟩,⟨Z952,(R (R Z2060 u103 103) u120 120),Z3382,Z952⟩⟩,⟨⟨Z287,Z1235,(R Z2430 u103 103),Z4011⟩,⟨Z597,Z1499,Z2689,Z597⟩,⟨(R u65 Z847 65),Z1728,(R u121 Z3036 121),(R u65 Z847 65)⟩,⟨Z1017,(R Z2191 u171 171),Z3519,Z1017⟩⟩,⟨⟨(R u71 Z369 71),(R u121 Z1279 121),Z2488,Z4059⟩,⟨Z705,Z1560,Z2753,Z705⟩,⟨Z881,Z1822,(R u121 Z3144 121),Z881⟩,⟨Z1089,(R u60 Z2240 60),Z3690,Z1089⟩⟩,⟨⟨(R u106 (R u74 Z484 74) 106),(R (R Z1365 u28 28) u155 155),(R (R Z2565 u58 58) u178 178),(R (R Z4158 u56 56) u120 120)⟩,⟨(R u71 Z749 71),Z1583,Z2850,(R u71 Z749 71)⟩,⟨Z906,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3261,Z906⟩,⟨(R u7 Z1148 7),(R u37 Z2287 37),Z3939,(R u7 Z1148 7)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1199,Z2385,Z3983⟩,⟨Z551,Z1447,Z2650,Z551⟩,⟨Z796,Z1641,(R u121 Z2944 121),Z796⟩,⟨(R Z966 u67 67),(R (R Z2086 u33 33) u42 42),Z3388,(R Z966 u67 67)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u57 Z1245 57),(R (R Z2456 u64 64) u176 176),Z4027⟩,⟨Z628,Z1531,Z2700,Z628⟩,⟨Z864,(R u106 Z1752 106),(R u121 Z3040 121),Z864⟩,⟨Z1022,Z2217,Z3610,Z1022⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R (R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58) u154 154),(R u57 Z2499 57),(R (R Z4075 u56 56) u120 120)⟩,⟨(R u7 Z714 7),Z1565,(R u62 Z2771 62),(R u7 Z714 7)⟩,⟨Z887,(R Z1843 u164 164),(R (R (R u62 (R (R Z3180 u30 30) u58 58) 62) u64 64) u190 190),Z887⟩,⟨Z1121,(R u106 Z2250 106),Z3752,Z1121⟩⟩,⟨⟨Z493,Z1390,(R Z2592 u122 122),Z493⟩,⟨Z761,Z1588,(R u57 Z2922 57),Z761⟩,⟨Z910,(R u37 Z1910 37),(R (R (R Z3311 u120 120) u124 124) u126 126),Z910⟩,⟨(R u71 Z1163 71),(R u101 Z2310 101),Z3943,(R u71 Z1163 71)⟩⟩⟩,⟨⟨⟨Z159,Z1210,Z2401,Z3994⟩,⟨(R (R (R Z569 u10 10) u28 28) u140 140),Z1477,Z2657,(R (R (R Z569 u10 10) u28 28) u140 140)⟩,⟨Z803,Z1653,(R u60 (R u57 Z3002 57) 60),Z803⟩,⟨Z982,(R u121 Z2109 121),Z3446,Z982⟩⟩,⟨⟨Z334,(R u57 Z1254 57),Z2468,Z4038⟩,⟨(R Z650 u69 69),Z1540,(R u37 Z2712 37),(R Z650 u69 69)⟩,⟨Z871,Z1773,(R u62 (R u57 Z3110 57) 62),Z871⟩,⟨Z1051,Z2221,Z3645,Z1051⟩⟩,⟨⟨(R u106 (R u74 Z470 74) 106),(R u74 Z1331 74),(R u121 Z2523 121),Z4113⟩,⟨(R u7 Z725 7),Z1571,Z2798,(R u7 Z725 7)⟩,⟨Z895,Z1856,Z3211,Z895⟩,⟨Z1127,(R u106 Z2260 106),Z3810,Z1127⟩⟩,⟨⟨Z503,Z1421,(R Z2616 u179 179),Z503⟩,⟨Z770,Z1592,(R u57 Z2926 57),Z770⟩,⟨Z922,(R u101 Z1934 101),Z3318,Z922⟩,⟨(R u71 Z1171 71),Z2329,Z3953,(R u71 Z1171 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z1182,(R u62 Z2349 62),Z3963⟩,⟨Z529,Z1428,Z2642,Z529⟩,⟨Z776,Z1606,(R u121 Z2937 121),Z776⟩,⟨Z945,(R (R Z2035 u39 39) u56 56),Z3327,Z945⟩⟩,⟨⟨(R Z188 u67 67),Z1225,Z2414,Z4002⟩,⟨(R u74 Z574 74),Z1496,Z2676,(R u74 Z574 74)⟩,⟨(R Z833 u145 145),Z1658,(R u57 Z3013 57),(R Z833 u145 145)⟩,⟨Z999,(R (R u106 Z2164 106) u122 122),Z3501,Z999⟩⟩,⟨⟨(R u71 Z365 71),(R u121 Z1274 121),Z2485,Z4050⟩,⟨(R (R (R Z675 u10 10) u30 30) u142 142),Z1557,(R u101 Z2740 101),(R (R (R Z675 u10 10) u30 30) u142 142)⟩,⟨Z878,(R (R (R Z1817 u67 67) u97 97) u103 103),(R u57 Z3123 57),Z878⟩,⟨(R Z1072 u69 69),(R u60 Z2231 60),Z3666,(R Z1072 u69 69)⟩⟩,⟨⟨(R u74 Z480 74),(R (R Z1362 u28 28) u155 155),Z2554,(R (R Z4149 u56 56) u120 120)⟩,⟨(R u71 Z745 71),Z1580,(R (R Z2829 u39 39) u56 56),(R u71 Z745 71)⟩,⟨Z903,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3239,Z903⟩,⟨(R u7 Z1139 7),(R u37 Z2281 37),Z3854,(R u7 Z1139 7)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z1193,(R u106 Z2368 106),(R (R Z3976 u56 56) u120 120)⟩,⟨(R Z540 u67 67),(R Z1444 u124 124),Z2646,(R Z540 u67 67)⟩,⟨Z787,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u121 Z2941 121),Z787⟩,⟨Z954,(R (R Z2061 u103 103) u120 120),Z3384,Z954⟩⟩,⟨⟨Z293,(R u57 Z1239 57),(R Z2434 u103 103),(R (R Z4013 u56 56) u120 120)⟩,⟨Z605,Z1527,(R (R Z2694 u120 120) u124 124),Z605⟩,⟨(R u65 Z849 65),(R (R Z1734 u33 33) u42 42),(R u121 Z3037 121),(R u65 Z849 65)⟩,⟨Z1018,(R Z2193 u171 171),Z3545,Z1018⟩⟩,⟨⟨Z386,(R u121 Z1280 121),(R u57 Z2490 57),(R (R Z4061 u56 56) u120 120)⟩,⟨(R u7 Z707 7),Z1562,(R u62 Z2758 62),(R u7 Z707 7)⟩,⟨Z882,(R Z1839 u164 164),(R u121 Z3149 121),Z882⟩,⟨Z1106,Z2241,Z3701,Z1106⟩⟩,⟨⟨(R u106 (R u74 Z485 74) 106),(R (R Z1366 u28 28) u155 155),(R (R Z2567 u58 58) u178 178),(R (R Z4164 u56 56) u120 120)⟩,⟨Z754,Z1584,(R (R Z2853 u103 103) u120 120),Z754⟩,⟨Z907,(R u37 Z1906 37),Z3262,Z907⟩,⟨(R u7 Z1149 7),(R u37 Z2290 37),Z3940,(R u7 Z1149 7)⟩⟩⟩,⟨⟨⟨Z155,(R Z1205 u56 56),Z2388,Z3984⟩,⟨Z553,(R (R Z1469 u30 30) u157 157),Z2651,Z553⟩,⟨Z798,Z1645,(R (R u121 Z2945 121) u122 122),Z798⟩,⟨(R Z968 u67 67),(R u121 (R u106 Z2093 106) 121),Z3390,(R Z968 u67 67)⟩⟩,⟨⟨(R u71 Z320 71),(R u57 Z1248 57),(R (R Z2458 u64 64) u176 176),(R (R Z4030 u56 56) u120 120)⟩,⟨Z631,Z1534,(R u37 Z2703 37),Z631⟩,⟨Z865,(R u106 Z1755 106),(R u121 Z3041 121),Z865⟩,⟨Z1023,Z2218,Z3613,Z1023⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),(R u57 Z2503 57),Z4106⟩,⟨(R u7 Z720 7),Z1566,(R u62 Z2773 62),(R u7 Z720 7)⟩,⟨Z891,(R Z1844 u164 164),(R (R (R u62 (R (R Z3181 u30 30) u58 58) 62) u64 64) u190 190),Z891⟩,⟨Z1123,(R u106 Z2251 106),Z3753,Z1123⟩⟩,⟨⟨Z496,Z1391,(R Z2593 u122 122),Z496⟩,⟨Z764,Z1589,(R u57 Z2923 57),Z764⟩,⟨Z917,(R u37 Z1911 37),(R (R (R Z3312 u120 120) u124 124) u126 126),Z917⟩,⟨(R u71 Z1165 71),(R u101 Z2313 101),Z3944,(R u71 Z1165 71)⟩⟩⟩,⟨⟨⟨Z161,Z1213,(R Z2404 u39 39),(R (R Z3995 u56 56) u120 120)⟩,⟨(R (R (R Z570 u10 10) u28 28) u140 140),Z1481,(R u60 Z2661 60),(R (R (R Z570 u10 10) u28 28) u140 140)⟩,⟨Z804,Z1654,(R u60 (R u57 Z3003 57) 60),Z804⟩,⟨(R (R Z992 u28 28) u148 148),(R u106 (R u74 Z2152 74) 106),Z3449,(R (R Z992 u28 28) u148 148)⟩⟩,⟨⟨(R u7 Z340 7),(R u121 Z1265 121),Z2475,Z4042⟩,⟨Z652,(R Z1551 u126 126),(R u37 Z2714 37),Z652⟩,⟨Z873,(R (R (R Z1787 u3 3) u33 33) u39 39),(R u62 (R u57 Z3111 57) 62),Z873⟩,⟨Z1054,Z2222,Z3651,Z1054⟩⟩,⟨⟨(R u106 (R u74 Z473 74) 106),(R Z1336 u122 122),(R u121 Z2529 121),Z4140⟩,⟨(R u71 Z736 71),Z1572,(R (R Z2800 u120 120) u126 126),(R u71 Z736 71)⟩,⟨Z897,Z1866,Z3231,Z897⟩,⟨Z1129,(R u106 Z2262 106),Z3813,Z1129⟩⟩,⟨⟨Z509,Z1422,(R Z2618 u179 179),Z509⟩,⟨Z771,Z1594,(R u57 Z2927 57),Z771⟩,⟨Z926,(R u101 Z1937 101),Z3319,Z926⟩,⟨(R u71 Z1172 71),(R u62 Z2332 62),Z3954,(R u71 Z1172 71)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
