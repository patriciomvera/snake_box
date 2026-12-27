import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2458807 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 15301640259) (lf 286725) (lf 286725)) (lf 12819226795) (lf 16980386011) (lf 141303419248833)) (node (lf 5436219409) (lf 846777897163571348) (lf 128108608643271) (lf 3359035)) (node (lf 53330676293649) (lf 106115691405487) (lf 68727060930637) (lf 3375485)) (node (lf 11745419427) (lf 1044945627757707400) (lf 974947) (lf 109962437656616))) (node (node (node (lf 4630814725) (lf 139651399532616) (lf 4630814725) (lf 4630814725)) (lf 62125695672337) (lf 12913153249393756454942) (lf 3514795)) (node (lf 29139004465171) (lf 1531963) (lf 7047274537) (lf 3211591)) (node (lf 11476983971) (lf 106115691421873) (lf 132507057823917) (lf 12885426183)) (node (lf 8560118009301034107016) (lf 5436448837) (lf 8523849851) (lf 13892943916))) (node (node (node (lf 40134926082057) (lf 126459138850916) (lf 40134926082057) (lf 40134926082057)) (lf 132503030833321) (lf 7181475939) (lf 3424537)) (node (lf 50031738724379) (lf 106115557187741) (lf 132506789388489) (lf 3318163)) (node (lf 55528894341157) (lf 1614019) (lf 110620845065368920025317422) (lf 1597464)) (node (lf 1053944579064422562) (lf 1695943) (lf 9372081034554964132026) (lf 126455917625396))) (node (node (lf 112711552966797) (lf 12148170915) (lf 13134568226422340206660) (lf 3522857)) (node (lf 6375612447) (lf 139100905971869) (lf 15906726059) (lf 3375473)) (node (lf 99517413499013) (lf 8412634141899923931268) (lf 62129856913457) (lf 13087506460)) (node (lf 8707709976289488486540) (lf 1522266157645053970) (lf 140204578824415) (lf 12885450816)))) (node (node (node (node (lf 1335429) (lf 16107044931) (lf 1335429) (lf 1335429)) (lf 1450033) (lf 1843405) (lf 1157563658807279808)) (node (lf 10805715081) (lf 12819308711) (lf 1071984270166999238) (lf 3350935)) (node (lf 123708011454621) (lf 140200686117039) (lf 68726792429613) (lf 3473789)) (node (lf 10920688686960707141640) (lf 876621) (lf 811059) (lf 125355600674856))) (node (node (node (lf 10000375941) (lf 15435874383) (lf 10000375941) (lf 10000375941)) (lf 62126769446929) (lf 17114587355) (lf 3178765)) (node (lf 10182728842672787832836) (lf 138001528627387) (lf 7047258185) (lf 3195211)) (node (lf 1351717) (lf 141300197728441) (lf 139104127590605) (lf 15301640199)) (node (lf 58827831877675) (lf 7315496973) (lf 8523833435) (lf 131952938975276))) (node (node (node (lf 110512261111941) (lf 131956831289446) (lf 110512261111941) (lf 110512261111941)) (lf 106114751733905) (lf 15504023779) (lf 3490077)) (node (lf 18143888236565) (lf 139100906021045) (lf 1080992019110461608) (lf 3424613)) (node (lf 95119098552483) (lf 55530505183301) (lf 140203907735787) (lf 15033171992)) (node (lf 11068262641749675245580) (lf 62128917192777) (lf 25502392442) (lf 105565599039546))) (node (node (lf 647199) (lf 1482805) (lf 13134568226422339960868) (lf 3440941)) (node (lf 1318945) (lf 9298023808193998979228) (lf 15772442795) (lf 3482023)) (node (lf 6641602578041397330052) (lf 1035941177416278210) (lf 13577312605488242360368) (lf 123155772080156)) (node (lf 3288719399) (lf 794697) (lf 1153061709118423230) (lf 13893107776)))) (node (node (node (node (lf 1089541) (lf 17046683715) (lf 1089541) (lf 1089541)) (lf 35737416622121) (lf 2072781) (lf 3227907)) (node (lf 14027071633) (lf 1466535) (lf 1071983720075411622) (lf 3473729)) (node (lf 2617548835) (lf 17114325167) (lf 132507057873125) (lf 3408255)) (node (lf 10920940892388331929608) (lf 1679555) (lf 2056371) (lf 139649252048936))) (node (node (node (lf 73735) (lf 16913129596) (lf 73735) (lf 73735)) (lf 97318524526761) (lf 1585320401457250336) (lf 3211535)) (node (lf 12147925125) (lf 7010609527555859234970) (lf 62129453998121) (lf 3342667)) (node (lf 55528357404707) (lf 9445602264933595480224) (lf 9298240007368016167084) (lf 17046683655)) (node (lf 102816082665643) (lf 1679557) (lf 16980599019) (lf 105565196386356))) (node (node (node (lf 24740957921293) (lf 139654083887216) (lf 24740957921293) (lf 24740957921293)) (lf 8855301943827497320592) (lf 15504007331) (lf 3359011)) (node (lf 1279039888305586188) (lf 106115557138605) (lf 1925227) (lf 3424615)) (node (lf 125905692565667) (lf 125907840344261) (lf 140203907735727) (lf 16912449560)) (node (lf 97318390292645) (lf 114912724066449) (lf 16980484285) (lf 12482895930))) (node (node (lf 13825851536) (lf 169328347742228) (lf 1044961022799544484) (lf 3244337)) (node (lf 53330676293663) (lf 69823350956091) (lf 68727060930667) (lf 3408249)) (node (lf 1368103) (lf 5436416009) (lf 132507057856689) (lf 138548935098396)) (node (lf 7449468971) (lf 1794139) (lf 141304359002337) (lf 131954281152576)))) (node (node (node (node (lf 4630585349) (lf 125357748158536) (lf 4630585349) (lf 4630585349)) (lf 26941055115281) (lf 1135030266031079580) (lf 3326211)) (node (lf 3422724115) (lf 12416622761) (lf 57731273498665) (lf 3195205)) (node (lf 11208532131) (lf 175926223028272) (lf 130307900350637) (lf 10469212167)) (node (lf 8560118009301034123428) (lf 1925315) (lf 974951) (lf 11543273516))) (node (node (node (lf 22541129293829) (lf 126458870415456) (lf 22541129293829) (lf 22541129293829)) (lf 132503030849705) (lf 15101206689) (lf 3326223)) (node (lf 1261025489527668744) (lf 9224218816401005428890) (lf 128108608659625) (lf 3359067)) (node (lf 29139809902597) (lf 565315) (lf 1957999) (lf 12080021528)) (node (lf 129205167055019) (lf 647239) (lf 17114816731) (lf 12080242740))) (node (node (lf 9887797121270329483268) (lf 3557187603) (lf 57731139264549) (lf 3227943)) (node (lf 88521223348365) (lf 139101174472877) (lf 109412288176133265261609002) (lf 3211631)) (node (lf 125905692598437) (lf 125907571875973) (lf 9372026984762365821102) (lf 98966515908636)) (node (lf 130304812884133) (lf 132505178546321) (lf 14093884496544902529086) (lf 126456320278586))) (node (node (lf 3288473609) (lf 103916265447573) (lf 108203214782563847118798918) (lf 3424565)) (node (lf 35736342732817) (lf 69823216705567) (lf 68726792478765) (lf 3506553)) (node (lf 11342766243) (lf 128106595131529) (lf 9445818464107209818288) (lf 102265856147496)) (node (lf 11879702695) (lf 1794203) (lf 141304358772929) (lf 647235))))) (node (node (node (node (node (lf 286727) (lf 15302418532) (lf 286727) (lf 286727)) (lf 16040452267) (lf 2072795) (lf 1157564759124345056)) (node (lf 9731940489) (lf 828761849185206420) (lf 131407277777095) (lf 3440955)) (node (lf 87046200935750735069642768) (lf 140200686117051) (lf 68727060930605) (lf 3391869)) (node (lf 15503515811) (lf 1044949476249731208) (lf 974899) (lf 11274936360))) (node (node (node (lf 10000343173) (lf 15033172047) (lf 10000343173) (lf 10000343173)) (lf 35737416572945) (lf 15101321435) (lf 3547567)) (node (lf 29139004497941) (lf 11585104751532957909034) (lf 7584161893) (lf 3227975)) (node (lf 15235080355) (lf 141300197744829) (lf 139104396091597) (lf 1597447)) (node (lf 1400875) (lf 7315529805) (lf 8389615723) (lf 123156845821996))) (node (node (node (lf 79791760533807327459983364) (lf 131956697071716) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 106114751766673) (lf 6778806307) (lf 3490073)) (node (lf 120409073885339) (lf 139101174472891) (lf 132506789388457) (lf 3490145)) (node (lf 55528357404677) (lf 1630403) (lf 110621361578709332567638062) (lf 13422362648)) (node (lf 1417261) (lf 1827023) (lf 2072701) (lf 131953475846196))) (node (node (lf 918820095555379332) (lf 1532083) (lf 13134568226422340206628) (lf 3195179)) (node (lf 4228112411) (lf 139100905906333) (lf 16040943843) (lf 3408241)) (node (lf 125906229502117) (lf 1630279) (lf 62129856716849) (lf 109961632350236)) (node (lf 8707709974640019669132) (lf 1613973) (lf 140204578824383) (lf 13087801408)))) (node (node (node (node (lf 1597573) (lf 16107724912) (lf 1597573) (lf 1597573)) (lf 26941189365801) (lf 2072801) (lf 3162371)) (node (lf 11879456905) (lf 1564857) (lf 1071984270166999206) (lf 3375425)) (node (lf 123708011454609) (lf 12819325103) (lf 68726792233005) (lf 3539325)) (node (lf 10920940892388331929636) (lf 745551) (lf 679987) (lf 126455112319016))) (node (node (node (lf 11074183301) (lf 16107044943) (lf 11074183301) (lf 11074183301)) (lf 91880723694654925561987088) (lf 1144037465621479630) (lf 3244301)) (node (lf 99516339626117) (lf 105015911211163) (lf 7047258153) (lf 3244363)) (node (lf 29139809902627) (lf 7121298999747529801888) (lf 139104127590573) (lf 15435874311)) (node (lf 10994736874783114616866) (lf 14027432133) (lf 8523833403) (lf 138550008840236))) (node (node (node (lf 110512261177481) (lf 138553901154406) (lf 110512261177481) (lf 110512261177481)) (lf 132504104607913) (lf 15772459235) (lf 3522845)) (node (lf 15944730714125) (lf 103916399599773) (lf 1049465172316979368) (lf 3457381)) (node (lf 99517145063587) (lf 55530236715013) (lf 132507192090799) (lf 15301640216)) (node (lf 11068532859376786292772) (lf 62128917192721) (lf 208915598884972) (lf 12482797626))) (node (node (lf 647215) (lf 169328347856932) (lf 128108474179749) (lf 3457325)) (node (lf 18144022470681) (lf 1564735) (lf 16846250155) (lf 3359091)) (node (lf 8412526040113757855906) (lf 1646665) (lf 13577312604388730732592) (lf 125354795368476)) (node (lf 4228259887) (lf 6510157849) (lf 1153061708313116862) (lf 123158187999296)))) (node (node (node (node (lf 872488965) (lf 17047249022) (lf 872488965) (lf 872488965)) (lf 62125695688745) (lf 1679517) (lf 3252619)) (node (lf 14027202705) (lf 1564839) (lf 1908841) (lf 3522881)) (node (lf 2885984291) (lf 1144019871287689390) (lf 139104396091627) (lf 3441023)) (node (lf 10920940892388331913224) (lf 1794253) (lf 1859763) (lf 98967589650476))) (node (node (node (lf 319495) (lf 17046683727) (lf 319495) (lf 319495)) (lf 106114751783085) (lf 15101321425) (lf 3244303)) (node (lf 98966516703364) (lf 9224227824150620029098) (lf 7047028777) (lf 3178833)) (node (lf 55528894275619) (lf 9445602264933327044768) (lf 9298240007368015970476) (lf 10469212184)) (node (lf 102815948431523) (lf 1941709) (lf 16980599003) (lf 12080144436))) (node (node (node (lf 24740957888517) (lf 139654889193596) (lf 24740957888517) (lf 24740957888517)) (lf 1466419) (lf 15772442787) (lf 3178789)) (node (lf 88521223397517) (lf 106115557138589) (lf 7449976939) (lf 3441003)) (node (lf 125906229436579) (lf 112713432342661) (lf 140203773485287) (lf 17046683672)) (node (lf 103915728511147) (lf 132505178579089) (lf 1153060609606910140) (lf 13893058618))) (node (node (lf 1187857) (lf 103915996995733) (lf 1062975421309026468) (lf 3326257)) (node (lf 18143888220177) (lf 69823350956079) (lf 62129722712109) (lf 3424633)) (node (lf 56628003282983) (lf 128106595147973) (lf 9445818464107210014928) (lf 139648446742556)) (node (lf 4228243495) (lf 12765696389844703002650) (lf 141304359002305) (lf 138551351017536)))) (node (node (node (node (lf 1409392645) (lf 126457259802696) (lf 1409392645) (lf 1409392645)) (lf 62125695672361) (lf 1826911) (lf 3350935)) (node (lf 5570207763) (lf 12953526441) (lf 7584161895) (lf 3227973)) (node (lf 11476967587) (lf 175926223028256) (lf 139104127639725) (lf 11274616839)) (node (lf 8560081976655523119240) (lf 1925339) (lf 8523800679) (lf 13087637548))) (node (node (node (lf 22541666164741) (lf 131956428636256) (lf 22541666164741) (lf 22541666164741)) (lf 132504104607919) (lf 1153045214564843680) (lf 3178773)) (node (lf 1269787) (lf 9224227823600260169882) (lf 132506789404873) (lf 3211615)) (node (lf 55528894308389) (lf 581699) (lf 62129856929895) (lf 12482723864)) (node (lf 129205167022243) (lf 778319) (lf 17114816699) (lf 13893009460))) (node (node (lf 95117487743109) (lf 3959840803) (lf 59930162520101) (lf 3309863)) (node (lf 12684861589) (lf 139101174472861) (lf 16040960235) (lf 3285391)) (node (lf 99517145063557) (lf 15369609413) (lf 9372022478413690945710) (lf 102265050841116)) (node (lf 6936768500368374268044) (lf 132506252353681) (lf 14093884496544902398014) (lf 131953878499386))) (node (node (lf 5435957257) (lf 101716973625493) (lf 108203214782563847118798886) (lf 3473717)) (node (lf 53330676293661) (lf 11732417495893935505438) (lf 68727060930661) (lf 3539321)) (node (lf 127004935774371) (lf 1044949476249747652) (lf 9445818464106941382832) (lf 105564391079976)) (node (lf 12819243183) (lf 16846151899) (lf 141304224686305) (lf 1597519))))) (node (node (node (node (node (lf 286739) (lf 15435874371) (lf 286739) (lf 286739)) (lf 16040452263) (lf 1794205) (lf 1157564759124213952)) (node (lf 10805715085) (lf 846776247694688404) (lf 131407143526599) (lf 3522875)) (node (lf 87046201075363972919787536) (lf 12953575599) (lf 62129722466349) (lf 3416479)) (node (lf 1035923583082487970) (lf 647245) (lf 1007715) (lf 13892911144))) (node (node (node (lf 11074084997) (lf 15301640271) (lf 11074084997) (lf 11074084997)) (lf 62126769446953) (lf 140202833862875) (lf 3211529)) (node (lf 29138736029701) (lf 11585104751532957909018) (lf 62129454227529) (lf 3342663)) (node (lf 15235113123) (lf 141300197744801) (lf 139104396091565) (lf 647175)) (node (lf 32438747504683) (lf 5436448781) (lf 8389615707) (lf 125355869110316))) (node (node (node (lf 79791760605864921497911300) (lf 138553766936676) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 132504104607917) (lf 7181492323) (lf 3522841)) (node (lf 14631010459) (lf 103916399665325) (lf 128108474212521) (lf 3514795)) (node (lf 55528894275589) (lf 1859779) (lf 110621361574202983892762670) (lf 647192)) (node (lf 26941055082509) (lf 1958095) (lf 208915598884972) (lf 138550545711156))) (node (node (lf 918828892453707908) (lf 1466531) (lf 13134550210374361710628) (lf 3309867)) (node (lf 6375596059) (lf 9298023808194401632412) (lf 16846282987) (lf 3441009)) (node (lf 125905692565637) (lf 12027628456416746422278) (lf 13577312605488510992464) (lf 10469629980)) (node (lf 8707709976289488437388) (lf 1605780) (lf 1153061709118554334) (lf 109964048269376)))) (node (node (node (node (lf 1597603) (lf 16912449603) (lf 1597603) (lf 1597603)) (lf 35737416622125) (lf 1843357) (lf 3187075)) (node (lf 14026940553) (lf 1515687) (lf 1044962122311188646) (lf 3408193)) (node (lf 123156108116112) (lf 17114325179) (lf 110016382146554406048989228) (lf 3359103)) (node (lf 89464347790445215167578120) (lf 876623) (lf 13651140118577370775602) (lf 131952670539816))) (node (node (node (lf 13221798021) (lf 16107823216) (lf 13221798021) (lf 13221798021)) (lf 91882494582086001678942224) (lf 1843297) (lf 3326221)) (node (lf 10537312389) (lf 102816351084699) (lf 7584161865) (lf 3260747)) (node (lf 55528088969251) (lf 9445602264933595545776) (lf 130307497500845) (lf 16107044871)) (node (lf 10994736881380318601250) (lf 1712333) (lf 8255266875) (lf 139649520484396))) (node (node (node (lf 92368641532036) (lf 139653412798566) (lf 92368641532036) (lf 92368641532036)) (lf 132503030800529) (lf 15369789603) (lf 3178785)) (node (lf 1279039888305635348) (lf 139100906021037) (lf 1080992019110232232) (lf 3359079)) (node (lf 125905424130211) (lf 11953832472922519257092) (lf 140203907735783) (lf 15435874328)) (node (lf 11068532859376786292748) (lf 101553310987325458780586000) (lf 25502392428) (lf 13087752250))) (node (node (lf 9961593105864873607174) (lf 169328347856916) (lf 1062977070778040516) (lf 3522861)) (node (lf 35736342749213) (lf 35738356244527) (lf 9224444023324234498218) (lf 3252619)) (node (lf 8412490009117514285188) (lf 44535120437257) (lf 132507192107241) (lf 126454307012636)) (node (lf 7449485359) (lf 794649) (lf 1148555359906676926) (lf 125357211287616)))) (node (node (node (node (lf 1409359877) (lf 13422420040) (lf 1409359877) (lf 1409359877)) (lf 62126769446959) (lf 2072733) (lf 3285391)) (node (lf 7674638256168252833928) (lf 104465954128038) (lf 62129454243941) (lf 3547567)) (node (lf 3422855203) (lf 1581121) (lf 132507057873069) (lf 3539327)) (node (lf 92919941079177) (lf 1925325) (lf 16779067570) (lf 102266124582956))) (node (node (node (lf 581639) (lf 17047347326) (lf 581639) (lf 581639)) (lf 132503030849709) (lf 17248821471) (lf 3260687)) (node (lf 18143619751945) (lf 9224227824150620029082) (lf 132506789404901) (lf 3244369)) (node (lf 29140078370853) (lf 9445602263833815416992) (lf 9298226494919463764140) (lf 11274616856)) (node (lf 129204227498147) (lf 1679501) (lf 16980598971) (lf 13087703092))) (node (node (lf 42334217805837) (lf 3959857203) (lf 8634112179769926238370) (lf 3227941)) (node (lf 10805813403) (lf 139101174472885) (lf 7315742763) (lf 3244397)) (node (lf 99517413531813) (lf 15369576645) (lf 140203773452463) (lf 92369446043676)) (node (lf 103915460059301) (lf 132506252353737) (lf 2089087) (lf 123157785346106))) (node (node (lf 3288473613) (lf 99517816152213) (lf 1062977070777794724) (lf 3375413)) (node (lf 35736342732825) (lf 69823350956063) (lf 68726792478821) (lf 3449251)) (node (lf 10846892702916925472774) (lf 128107132035271) (lf 9445818464107210014896) (lf 94569274638376)) (node (lf 7449468967) (lf 1827035) (lf 141304358904033) (lf 139650862661696)))) (node (node (node (node (lf 2483200005) (lf 131954818023496) (lf 2483200005) (lf 2483200005)) (lf 35737416605713) (lf 69825498701915) (lf 3449251)) (node (lf 1220629) (lf 106115288703145) (lf 62129454243881) (lf 3293509)) (node (lf 12013838499) (lf 1441187619047604256) (lf 139104396091621) (lf 11543085063)) (node (lf 8560118005452542083208) (lf 1053962173398220994) (lf 25233899624) (lf 109962706092076))) (node (node (node (lf 22541666230281) (lf 138553498501216) (lf 22541666230281) (lf 22541666230281)) (lf 106114751766697) (lf 1859683) (lf 3227925)) (node (lf 32437673631771) (lf 106115557187765) (lf 132506789404841) (lf 3244383)) (node (lf 55528088969221) (lf 680003) (lf 69826572574823) (lf 12885426200)) (node (lf 1053937981860438178) (lf 909391) (lf 16846250171) (lf 123157382692916))) (node (node (lf 95118293082253) (lf 1482931) (lf 59930430971941) (lf 3326247)) (node (lf 6936696433977169445004) (lf 103915996946589) (lf 15906726115) (lf 3309935)) (node (lf 125906229469349) (lf 13758931077) (lf 1974385) (lf 105563585773596)) (node (lf 8707709976289488486564) (lf 8265082710607389065360) (lf 141304358985967) (lf 138550948364346))) (node (node (lf 3288604689) (lf 103915996881045) (lf 108203214755541699262988326) (lf 3506485)) (node (lf 35736342700049) (lf 11732696719070832476190) (lf 62129722662989) (lf 3187075)) (node (lf 11745435815) (lf 936859236700815496) (lf 9445818463007429755056) (lf 11274838056)) (node (lf 16040468655) (lf 14967070875) (lf 141304224686273) (lf 15033172035))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 15436636262) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 16040583343) (lf 16980336797) (lf 1157564758318907584)) (node (lf 14026940557) (lf 846777897163456660) (lf 131407143526567) (lf 3277119)) (node (lf 106113677893777) (lf 17114341567) (lf 68726792429645) (lf 3441021)) (node (lf 1384489) (lf 745549) (lf 1007667) (lf 123156577386536))) (node (node (node (lf 13221568645) (lf 15302516836) (lf 13221568645) (lf 13221568645)) (lf 62125695639569) (lf 17114603743) (lf 3227913)) (node (lf 29139004465157) (lf 105016045559979) (lf 62129454227497) (lf 3162443)) (node (lf 8338730055520019054755) (lf 106115557171377) (lf 132507057627309) (lf 15033171975)) (node (lf 32438613270563) (lf 7315497029) (lf 8389615675) (lf 126455380754476))) (node (node (node (lf 92918464454789) (lf 139653278580836) (lf 92918464454789) (lf 92918464454789)) (lf 132503030833297) (lf 6913024035) (lf 3391773)) (node (lf 1286173) (lf 103916399665309) (lf 132506789159081) (lf 3391845)) (node (lf 88255274378863047984037892) (lf 1613893) (lf 132507192090855) (lf 1695768)) (node (lf 59926672416805) (lf 62128917192781) (lf 208915598884972) (lf 139650057355316))) (node (node (lf 647185) (lf 12550824099) (lf 13134568224772871192612) (lf 3391789)) (node (lf 6375858207) (lf 9298010295745849426076) (lf 16040943787) (lf 3457393)) (node (lf 125906229436549) (lf 15503794375) (lf 13577312605488510992432) (lf 13892812828)) (node (lf 3288719403) (lf 1818822) (lf 1153061709118554302) (lf 12885549120)))) (node (node (node (node (lf 13020446852) (lf 16913031292) (lf 13020446852) (lf 13020446852)) (lf 62125695688749) (lf 16980385997) (lf 3195139)) (node (lf 11879587985) (lf 1564851) (lf 1071984270166769830) (lf 3440961)) (node (lf 1335331) (lf 140200551866543) (lf 110016824868412175078228012) (lf 3383707)) (node (lf 10920940888539839889416) (lf 12175328519692063703106) (lf 2056419) (lf 138549740404776))) (node (node (node (lf 7231862348606289805445) (lf 16912449615) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 91882494649641645491191824) (lf 6510338081) (lf 3162383)) (node (lf 12147990677) (lf 138001260044443) (lf 7584161833) (lf 3293515)) (node (lf 29140078338083) (lf 9445602264933595545760) (lf 139104127393965) (lf 16912449543)) (node (lf 96218878664867) (lf 15906513101) (lf 17114833147) (lf 102266661453876))) (node (node (node (lf 109960827576452) (lf 138554572243056) (lf 109960827576452) (lf 109960827576452)) (lf 132504104607889) (lf 15772475619) (lf 3277089)) (node (lf 1279039888305635340) (lf 139100906021021) (lf 1080992018976014504) (lf 3408231)) (node (lf 99517413499043) (lf 13758963909) (lf 132507192058031) (lf 16107044888)) (node (lf 11068532859376786243596) (lf 132505178579145) (lf 17249050861) (lf 109963645616186))) (node (node (lf 1433745) (lf 1387137825643986964) (lf 1062977070778040484) (lf 3178801)) (node (lf 35736342749209) (lf 35738356244511) (lf 1941613) (lf 3375481)) (node (lf 8412526040113757855876) (lf 4899512329) (lf 132507192107185) (lf 131951865233436)) (node (lf 4228243499) (lf 598041) (lf 141304359002353) (lf 126456722931776)))) (node (node (node (node (lf 2483101701) (lf 123158724870216) (lf 2483101701) (lf 2483101701)) (lf 35737416605737) (lf 16980222109) (lf 3293443)) (node (lf 1812111379) (lf 12953526453) (lf 7047274597) (lf 3178821)) (node (lf 87650737709102135901454371) (lf 35738356162593) (lf 139104127639781) (lf 196615)) (node (lf 6789194545579406164104) (lf 1794243) (lf 1040503) (lf 105564659515436))) (node (node (node (lf 1122313) (lf 125359358771296) (lf 1122313) (lf 1122313)) (lf 106114751783081) (lf 15101321377) (lf 3293455)) (node (lf 1677893641) (lf 9224227824150619963546) (lf 128108608659657) (lf 3342675)) (node (lf 55528357437477) (lf 1597507) (lf 9298240007367613317292) (lf 11543085080)) (node (lf 129205167038635) (lf 663631) (lf 17114816747) (lf 109963242962996))) (node (node (lf 9887797112474236461060) (lf 3557187619) (lf 1876069) (lf 3211559)) (node (lf 10537361557) (lf 106115557073053) (lf 7449960491) (lf 3309933)) (node (lf 95119098552453) (lf 13490495621) (lf 8855513644349823500462) (lf 94568469331996)) (node (lf 95119232770189) (lf 123709085524113) (lf 14093884496544902529118) (lf 125356808634426))) (node (node (lf 2214731785) (lf 103916265447589) (lf 1892455) (lf 3391797)) (node (lf 53328528777241) (lf 69823216705583) (lf 59930565189677) (lf 3473785)) (node (lf 10847144907794593103878) (lf 128106595147913) (lf 8892402629997261095088) (lf 98967321215016)) (node (lf 7449600047) (lf 2056411) (lf 141304358904001) (lf 13423370312)))) (node (node (node (node (lf 4630683653) (lf 138551887888456) (lf 4630683653) (lf 4630683653)) (lf 62126769446957) (lf 69825498701855) (lf 3482023)) (node (lf 29138736029715) (lf 105565532881064) (lf 7047274569) (lf 3342661)) (node (lf 15235063971) (lf 175926222913568) (lf 132507057823949) (lf 12482723847)) (node (lf 8560118009301034123400) (lf 1679437) (lf 2056315) (lf 11543371820))) (node (node (node (lf 40134926016521) (lf 139653010145376) (lf 40134926016521) (lf 40134926016521)) (lf 97318390276241) (lf 6913040483) (lf 3408153)) (node (lf 32437539397651) (lf 106115557187757) (lf 128108608430249) (lf 3277151)) (node (lf 29140078338053) (lf 811075) (lf 69826572574767) (lf 548888)) (node (lf 1053944579064430763) (lf 1712335) (lf 16846119099) (lf 125356405981236))) (node (node (lf 95118293049477) (lf 12550840499) (lf 59930162274341) (lf 3457321)) (node (lf 4228128799) (lf 139100905971885) (lf 16846266603) (lf 3342703)) (node (lf 125905424130181) (lf 15369543813) (lf 62129856946225) (lf 10469531676)) (node (lf 8707655931444491223180) (lf 8855446076609906966672) (lf 141304358985919) (lf 139650460008506))) (node (node (lf 5436088337) (lf 846777897163571364) (lf 108203214782563847118569510) (lf 3522869)) (node (lf 53330676293657) (lf 12953575611) (lf 62129722662957) (lf 3219847)) (node (lf 15503532199) (lf 8560226109437932765320) (lf 1007735) (lf 13087604776)) (node (lf 11745452199) (lf 1843419) (lf 141304224555201) (lf 15033983072))))))
set_option maxRecDepth 524288 in
private def p2458807 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x27760be829493b7168433c49d98af615f41d984db0739275e24d84ad10352756256874293a70bac29c85d893a30fd41f349cf82fe25843a549678b2e259a4e6c3b113970eb41bd48a58a7222924cac30500e118764ca861d04d527260a081350f1127164e284b3093e1e2a4e3c34106860dea4e2c7810942206a4e1c24911c927061888070937f0f141df857a937b098c16082b49377092403849b98a12140c42149b7879215aa4dac4af0b3926ce260846c936311244cf49af84960cca495c57d0ae6093c11d83c500e119e633c892b0b9106f627381bc935b057c23749ab8366049a4d4c24d134f012c0cf49a58b42176a4d1c6fd0c16001a34dc6ed0d3526862b486f58de61bd437246278dda189a4cfc54d091126760448023009d266e14e82868d631ac41c7467784da19dc05c499984be0b14142499785fe0a524cac5870b12172c432c6cb08c5197e432865e9327171c45b856a9323090c1198070845708ac337c66f00d923c62e286cb91e21b2a4c7c2d104fd25ce27d85c68c8b25cc41046238c4619124c6c68d063518c6318806c93170fb43a94989887e11e24c3c2eb0665261605782808c3f187c32f498380da1acc37e862e93030a644bfc17f052925f616f896f82aa25ba459c813116525ee14b827e92f3057414e827e92ef058c1424975896a11ba4b9c3ef0ea51aae355838e92e303d418d496f853209fa4b6c1a305452176409885c92d7089418f496982b211ba4b3c5991099259625c846e90fb131c2be48718b5e204c41a85b110e11b160bc82948d5b0d6c2394615871e1854356406180c207920e0c1ff02420702321c6c50c850d661ac84708c8321f4320461d8cf219ec30e861f0e0e1b2c4ad496384aa22724a4c449097225224b0c44906ce12dc246495f897206624aec8870631256e23185850b8d2566431826a82df098c17f82b482d705ac004816e92af0fe40624955857a097c13f42fd80da0bf4343c6350db61a1a4a9c8670b8d254604780708c77001c054860b0dfa18ea4a7c44906aa12dc238494b8ec612b43b7493d82be0d7c238488b911624e649e8762911724e4499876909261d9c3b0888b06ce252c3b783d506f625341a7839d0a8e113c244494d88460f9a4a5c3670926128c3b583e706aa10cc1bd488b8eda1da424d876f092e1dac24987670ec2222a4a4c14d08dd08e611c807091170d5444589478a222516225846c928715340bf848a92830c1c244858f0bcd24fe2a688ea927324e4499876891ff16bc47f49399272167249ec3ef0e6524ee127823b00e124e649a87730b321db4213873307de1d8c49bc36707cd24d62cb859c8d4f023c0fe80708c1b1834353838e92670fb43994931887e118a497c2b507fa17b2496c5a10b8d24ae37a8706925316ac151487990f209aa493c551047215ea492c5870b9119260d8864892470d5423649218be622ea48fc44d08dd2476354838e8c930c2c15946218c42192248dc15d0505246621385e8922f0d9c3e0491583660ae226ac30100e106b60e481cf09aa06b247ec8fd11d9244e45a87008dc30c2403846cd8dc21b32488c1b303b9243e120815903412436431859c92171124236490985be241e0a78284920b14ac23747058b320d9c3c546478e0a191a481c31f119e09c2480c4ef0aed23fe2a685e691fb1b2c2ce861f0ded21fe43f831e91f7168447cc5090b8d199e33386f091ef126c47ac693063d23ce2d385c891e31ba438448ef86aa11c2476c43f092e1192475c3070bcd23a6007834106860e020fdc1fb00e1239e11b817d033d219630f867a8c97188c325466b8dd219aa363c8650d8d239611b807091c71b8c470c7050d8d237e0a5827e91bb0c0c15a48db84c209fa46cc35508e522561ea86010af91a4e34988950b39235e1b3848c8ccf1c1433348d5847a055414e819691a7234c11e82410fe1234e3cb824b0f51234629585d2919f218434646638dfe198a466c1550f49232e24b859c9193126c2ce46c98dea1b223e6c7cd001d231e125857a918b097413f48c384ba0a12460c59308e122fe22985948dc31c3c37048bd80da0e3c31886ff0d5122ee2d785d29173221c18f46c38d8a1b0a45bc7030dc5228e45a86e08e1b228c38646d18dea1b42453c7f7114d22d6387870c9167217413f48b18dea1c4a457c5b50b2922b637a86f29157112425c848a915303d418f48a782a6059c00748a58836175a451c70f0d152286136867f8c4619fa33bc6770e0a18fa375c4ef0b8d1636375858c913f02bc14246398d4a186e036861b0c71227609a826a913705041354899820e01c244bc10b00e1225631186fa912714840b1846e91231484237488f90da1c1a446c25504d9222e1ff84090739222618d88878d1a1c0e3828702910b1c3c3664883898609340d0808d0af9220618d887f8de621f637a868e80a703440668053017e02f4309c00700da183c37f86308c23001c309861090f7118c43cc67b10ef1ba4365487584aa09aa439c6230d2521c62018411073921be003838f0c221bb4355486d8c3a19e2435c5a70b8d21a62e3859d10cf1c0c432c7050de1218e37888618e0a19da337c62f0dfa19ba155c2cb0556078242fc2d702120cc242ec14b02b6003a42dc4bd02fe067a1ccc399001d216642b88410936210a42bc4a3092e212242ac21f0631) (q (ReplayFast.packedGroup 6 0x85c3dd4ac184220bcc18c4abf8976263e228818309151b5e0b1898e8a1b05dc0c641af835e07721c7c50d071e1b5a55ec7270ffa22f255dc22301fa0c7a55cc843106e17d44234ab5956a2ade16982d10ead2ad614b825d04fe2ace0b381631563054c357412d888604b2557c82510021ca445e4aad82a61ada555c30712312aa610f87748ac322d443985d90ac20c62553c29712760cd2552c0ef06352a8e07e8616954311341a24a9f889a11ca09ec03b027a064a0c8c1930222064254ec17703212a6e2cc8478953305c454bc25d052e0c1c14a498393060f32418c831001a002c37f4a95915a24d2549c0ff06352a461788a33844a0c623a3c5b30b621d1c0058a32904f2a2c4134a8f8432064a546c5250a5e20b2545c51d0a5220b6416800d0016003a413c843104e148c006800b0d81299e2928a66951305c423d4a878f5214743d24a858ede14743b54a83843608943cb412d825a118a4bdc25d12f528ce3a385b10b6628ca540c2d514e129fe12a82a494fb03ec18d40ab81561bf253dc8e702c21c3a53cc7a302c620da53bc2f1146929d616a82e10eb929ce02f86b894e3097414b828094df29b442885fb107d29b62f885ef107529ae1db83bd0ad129a616f82e10ead299e295884294cb0d142ca4a638bfe17f441d4a6181de0bbc18d4a5f84220bb418c46bb8d76108252ac3bd0776175a20fc5ab083e295229fc5ab05ee14fc2ec4a5d87de1f923c2c7850016003435b4a5b85e2290a52cc7ab02c2053c37f4a578a7a166c2eb4a5585f2176a4d9c3511365294e21485e494a3233c1354a3985e225c23f4c7e91471293e44682f1149d28be0058a2e93d304d44f44a4f919e0c6a526c2f305ea185a525c43f0932118a3ddc0ff063d1ba63dd86e8949304dc2314a4781fe03d43b448e391c6159a522c42b07cd290e2d58a3e9483122424682050ab11c362d582f106321c3451fc59b0a7a176251ec11f0b2928c60058a30822f069c223811680a3086402881ce94771e843d48523146f002c51b46e9801a002c3744a39801a002c376454180da1b742a0466584c2053c13f41ab878e22f2003c0070cca06aa51bc00d0d5d28d610b83189467003437e4a31801a1f32517c00d0da51afe35f8420945b06943094a2b843615aa514c21f0ad5289e2a98488944b03ec0664a23906e12ac3c34a21906e04cc50fc7fd10461c9c3094a17842a13c445e49c78aa6113c27649318ea60fb441f491d8e1e0fb437e48dd9016204e3a4880f87de205a405c3ed100f0fa43a14803889616523ffc267072d1fee06185bf12611fde12b82590c211f8e1af83e48f6b098c186879b8b760aca3bfc5bb11b91d863c484fb0f191d061fc85bf072e1c8e13382b88ca71d5409d876a873b268c30886530d56141c0a3436987820da21b2c3b906760d92006c00d0739002e005839c801f202c007470f8ffe003a37fc80f001d1bf63a0800e8ddb1f8c00746e98f6a003a373c807001d1b4e3b0800e8d83200c00746b99026003a35bc77f001d1abe3cd800e8d471fdc007469d8ff6003a344c723001d0e5e1cb800e86870d0c0074337866e003a1c8c391001d0d061a0800e868b0d1400746198d121862339c6890ce51976344865c8c5b1a24316438f8d820e3a036c6c100d9001e36080068d331b0434e46598dda196232ac6ed0ca918f6376863c8d2b1bb4351466d8dfe2472307c6ff0c1d198637f86988c5f1bf431746518d2a198231bc6950cd918ce37486e687e71c3c1f941178e1e045a26cc6d309b10fce35c83f2867b1adc19e438f8d5e0e3a08bc651022d01b631b806c8c5f18bc03646178c6601b2003c617000d186630c8006937f11242ca49bd937e271a354c3bd0d5124be2df892e9353166446448cb8b32232a498c2ff1379243e26389a89213125c498464984c61922473c26112111a9e261890e87c30a6c4734177806605da0bac03302e90cf619e83e08a870ef42a14541877a15022a2c3bd0a8910861dd8420869b0ce41a6404580620112021c03100850d9601a8364879b0edc1e643dd861a285a1e2c3c50d4d0efe1df83dc87bf0efc1ef4557878a155a215c3c308550d861a083608ab30f142ac4455868a11522adc3c50ab50da61a18368837b080c0de4a1d81ae255a50dc3070bf20cca50cc36709110ade15b806c942f16ec2f648b184b2095c09c86108c6b17642b382130bae159c073822705f718d417d460f8c1e001a379c6f311621762342c4ab095e210a340c1b503b902ee47980bb0e160a9434a868483f71c3c340408f811e07ea50ac58f0915284e2c484628c17001c0a3860b0dfa194a2c6c70f0b1928460d982b2941f16f41594a0d836a049a354c38f0a821aa437f86d894172694504c8b50ddd281e20d83e6940b0fdc1fa85e8876b0ecc1da81e09407172444782709403164414a49ff8bea24624fec4af126927e613182cb13f127ee13189f98b7a06dc15949f78a92179a4fac5a112a624d24f9c73502761d2a4f8c307107d08fe118823f00e127be123823500e127b6290847493d7031415a464d80da18bc37e864c8db714840ac84748d0f16842e446358d0e01b215bc6db0c690ac615b8591056127a609d87a493cf0fdc1fc82b493b3149c2bc49c7938e27624f2c2bf06060cc24f1c4bb0a9a15ea4f0c5490a2a15e24efc4ef08e9) (ReplayFast.packedGroup 6 0x270c0bf84bf11ae164c0bf84bf17092ef6262846c97770d544a2c4c512892ee61af84730896100c208800a960f12e458343e18a2e174a11bc3e102fa08dc5dc802503312ee6037804f07c106765ad804f03392ede131817d06160a525dac14109fe2dea5d9c249008e06825d8c32d065e08dc44c49139226290a5d7c45102f6122a460c15b0e1d009e011802711820a0a5d6c349069621ba5d5c57d16ee15ea26cc5bb061a179a0d4c53b035213625d4c14b02b61bfa5d3c57f0b8d2e9605886fc8d9b1b342b24ba3852617b25d0c3e5068e2c9c2304b9f87ca0ec41b04b9d85d62e0a5cdc14b02b6003a128c19916b609425ccc17d06220a525cbc12905052e560cc8025033d2e4e2718594970709943624b7996f22e0a5c8c12f0c212e3e281892c970b0a540cf804b132926ee13182ff052a05f44dd8b84914b0d9c50c88a507cd2e36024815f03412e2e0a5815b0df9237e13088de971316d412f82c905692e1e1698a70970b0b0444c832a97070a5413286fe97030d9c1c04b7f85fe0cb25bec3090aa2179a5bdc43f092a118a5bcc1790dfd2dde26d855a96e7012c0d0461382020c5c151811303ce184a5afc4250b7217a25aec26506852d6e0cc808b03392d6606282b8945f11240af814d068612323b3c767145d2d4e25f8b5c969b16d42df8830946316e42ca49a382a6236a44ac00b0165219628a86808fa70d5c1f247d185ba227a3e5c13b04b2027c137471f8b4613d42e34045808a191e5a987d48803219447d4045808a1f243e5871f0c8e17fc4d187d30b3a124c25484a30f9e1f6c12588950a46144c2008a308f971c7c32380450f92115c3e584930952125c25187cf0fb21f6c125889516b61f442a383b30a691f463e484930952128c3e787db112a14545a647cb96b2167238fc71f0f961f4437d86f10cfe1c0c20587dd16aa04cc0a2892504da028430885cd0a0e13d45abcb3f0d552d56492826a96870504284826b1617161c2e349a38b2e1f7c4388aaa8c8f1cec5bb873b01461de409d84ab16aa1f3c34b859d169e191c3ec46978df619fc13846718a9223aa312c9a30d2e0d3203ac8671259011639d8b77161604ec3bc80450fb22d5c25f864700ea1a3c45686248c8f165c3ef864386ce2baa03ac0a3161604ec3bc80450fb22d5c25f807504da218437886258b3a2d0c5af4075961604ec3bc8141008a1f6407a831b063e07ac10480a316ae12fc0a281290e3e1f2c3fb867102fe066c01b80b90c7e190c32386f900ea1674251822c808b2c2c09d814502662d5c1b5871f0f96166424b859d0df621cc33f86230c961cec05180f504da0c7c12c860f0c4a01d402280b896172c2c5b98b570926125c25187d90fb61cec5a18b7787da1f525a1c3d50fa60d9c5b2837b129a2d0a5bac46508c60e9c1a64b7390c224343788b598b322d643ec4b0b961609c203ac0f900ea03420f4c1ed03d211ea47fc5ef11fd25662c08589095604ec4ac859c96e304cc0a287f70c1e2dbe050826c96db09ac2c4846496d304ec5b44b6b826618425b4c14104592d9e25a890a96cb151c2278a1896c7092c14e819896c3151c227848a80c309040304b5f89461f6a5aec367091d2d6e30083d50af525a6224852112d101ee03c807b0ad50f16183832f078a0cb24d8c4b513612d662ce85970fbe2d4c3ea842707ce0d9c5abc7cf16ab0fbc39d4b5387da1cea5a8c4270bea17925a7c599094216725a6c7d308120ffc5184b4b822209aa5a4c5a309f2171a5a3c7950a121f5a5a2c2610f992d0e1a78a3095ef13ec57b4b41813a02e259fc5a50b912c761118b1c967b16142304b3b84e209ac05287f6967318c430b860f0fee027c1364b37942609aa59ac12913d92a2629c8a88966704a41384b3185e60bd445e44f189e22cc250bc215142e22f4598c5a30b8d2cbe45a89a4965b19fc1354b2b804600ac0ce48b184da22c41384b2196421e52594c4950b3614f44c44b278d961732592c53d15c52c8e168897a964305440b287cc963f10fc4784b1d82020c7a2d4c44f0b290f2e2d485d683570f2c0d54b1b8afa15cc0fe855a949704ec5254b19879212c42b448cf919e09b258bc4ff0acd2c3605182708d9b1b3423c4b01961a144c58048e5962a2654472832c962b041c1248334962716c42e94b11828209c2587c35f005611d2586c5d30b622c063e9840316012c2e051873a961305440b2839895ff0a0c1f2826115fd2c1e224848c960b0a641414b038b621652580c41114612bfe1af834095fb0aec15982c101892bee078831a95f305141374a1184ce284211cc24d04712bde471846095eb055412f82c504fd18e623d847902e618e41b24af387aa0e0a578c90d04d92b2e051826c89ef13dc5654aef84ca0d021b7c36f00320fb4021834d0cc218924ecc24707a62762576c35507c92bae21383e695d322e42e64ae785ae0cd2572c2d30eb5228e2eb88a30ac92b8e49688b7916e159a478cad70a1223c2570c5c7116e159256fc4fb02762b762e38adb911e09aa56cc24505a20cd256bc50914912b560b189ec95a7140c10d899295a31d6416b87929563059c55848a9844a22a2567c0bd01d6033255ec82315792b361b3881695971104524454b8a9615e2564c1f503da062a563c44108c12b162a485b70bc92a6e1de83b9087a112454d88289587))) (q (q (ReplayFast.packedGroup 6 0xa442c08583082a0fb441c8769106e288c18380a3027623fc137883b0cf621dc621846309de3162647c00d00161b9a630cc671916166414883ed0be6104441c8449060e23ac2ca85e90aa609942148c60991b154c4754c8b87da20f2627c581189d24fe2fb893e99130d6c2968474928317dc1b3854d09762502643c3570681321621383e70e0a0fbc3c048cf8b2a28c42db800c8523233c1488c850afe160c2e4870b0e0e19fc456826d014610344454c8587de3214205881e990b166420586431095320e206876c85270a4c2f54c8186aa0f542608383081a0f9401180b298ff153425d857298fb06dc3da429185222dd263dc3ed0fd50a4663d82910afe160c1f6883d106e04ec33c826a98f7166414883ed107a31e641c8c7798da237263ac5bb18dd31ce1aa84b706ce0e041bd8bf3179131c600686a298df098c2ca4c6d8afe160c25b8449129e31ae491812909de2b72148c29111b931a625984af10390a461488b7587da1e1a148c59905221a7e1f688388523233c1b582690b02160c1b383e7085231a4635829107da20dc09d8415148e1da4051826f0cee19f433d803d0076188443b8b7501a2118c34f83a90c5a240c10b8058852316bc20887e90aa6113c24882910b2931ae249868511fe1534149848e98d30d9c1aa84b707ca104420a8a271129233e2cb879118ce19142cb896706ce253461f88cf081a1dca61fc367156e30fc1a781d498cf165c4984c659382179c2a8807098c715fc4b943c5878a23aa630c00b0e1d317e0ac87a6914313ec4504c5d843e1eea62dc54d0915316641e87a305b2248262bc5b90f0922865d38ba10e1602744504c558afe309a4f4c9c913d21dd2629c703174d31462758126919f165c46787f4962b15fc2e443c187822c52608c3c1182124561e0891491af0f0446b4bff87822ffa5fdc3c117f52f161e08bc492a30f044a84bb987822ee244ac3c1112926ee1e089ba91cb0f0447248998782226211cc3c104712a9e1e08aa680170f04005423f878208fa006c3c1001926561e08994811f0f0404749c187822702370c3c10dc127be1e089ee92770f0449d48978782225a26ac3c109a901c61e08070970311242908922919f233c428435380920d4c5c04c4f827613ec2314c4d8782279c0058a6492bf28bc4af4c49897231224e1c3c11385312e27d8ae098931124517893d0339067e0468093033d311e4ed826a8a6f113c2de8536965b160c596487b8b02160c09d84a709f621ec1374c438b02310a622c4a708c5310e27f84a7149126461e08990988302240264c3f89760f541bd465f8b06197c0c948cf8b06028c46788a894a3160c528831e987b15fc2c18ade98771dc42098405106130e620a840308221d9a5bac58116e930de1b383e707ea2912080c10104520c7a61ac4fb094627d2619c21f0a062b8a618c5990b3930be28085cc985b13ec4fa4c2b8a06171a5f2cbe504e130a6519868d184f1c0c2e44c25826a09c2611c13310dd30860b1899897bf14244344b8782ae2f7a4cdc15513350f0e0578b8687830f041e183e6980f16646034c1f89de27d260ec2f10635306e14c8af4918b0a64462487990f2118a603c497180d3066062816e982f12ac60ac0750b39304e2cc886892a7254c5a74bb1853a237a471c21f09fe2ed424a88e2962b0b0458a84d5176130465db8070910f0c6444388fa981f1a143c64c0d8f7e12ac3bb4be197c22dea605c84102761f02594c885116a2ca452b8c0986c6281a4d5c17b13551a5e2ce813b0d2d301e2ce86c7121130161f6875098071f0c11287768d5b054429686ac98031e1c112883a97f714645fd4bff8a5e146c0064bfd829e1f425fdc52d00192456004891504ce104c006845317f316f42ca4bf781ae0f925fac4fb08d12fce1ab80ad07c92fc62368bef805a0d025f6c923102d240e05180f512052fae1d985d297d32184381892504d92f9e12f828097cb029c3fb49158596030c2df87ff12292f8e25786c9115a118c2c089b48f370c0c3cd430186020ac25f0c53d11c50ebe2bd83af0ae926960b187d08e470bac4d241bb83761c8a5efc05f03c92f762ed81f70bad2f6e03686dc93ef16dc4fb4bd9823e05a2391c5bd0e452f5e288846e97ab06c40ed4a0f89c2283a5e9c5130ba52f4609d839c979f19fc59d43138a0e1732100c295024e080418945c194ca0e641cb85c0979b04e409586108c9b147c28888308207193408149ab84ce11440a489aa975b15442ba4b8d8a4e14544184537836e14542a384ec8a6314c41ca85368c6b295431a4a178452285a5bec339175906ae1db81aa91af0a6c46b49bb853626ea472c29b11c9189619c8624945f12e45174237853608da030c52700c12d9e12a8aca822f096c08b46818a321a025b2c4c517192b462fb8b7c92eb11244ba49b38a3e26ca51dca8714752ade25d8b64951b14745b34a8b956e2b42543c51b1519299e28b8a8a946f299c54349c78b6e271a513c44f144d1e863d08a36969b16f45a64b4584be2d12340c1510d0120d618c831f05da040430b41d5906a002c0ea41218242061232fc65f04d52f2e0ad8282979302340264bc78a36174a5e2c3ff081200320eac835001a1ae20e8c05b004a07540e882b5012a03540624bc3858616d44ab82b4978309245b94bbf85fe2e16131829491af) (ReplayFast.packedGroup 6 0x6dc0ee422d8cde08b2203c417080e1a7a673c44b08dd33960bf88aa99c71fdc13549df8252277a654c8730cfe0c7c5af8ca899c31c4466fc7030d0d33762c98282993703b45144b718896326a4d6c44b0a2e26b24e5c28302ba272a514c6310c2e2dc458c44a5894a13fc1e48a289313125c4c44cdb82b60a1a5eac23117a933663fb812f04d5335e2288267115d333607d8ccc99ab12ac2ce4cd38b263132668c16502a20d02488c14f1221333e0a981670dcd32362018c8c999b22243434ccb80fe040a664c25f115d331e2958c54955b059c556437786ee0da2153c1791706113410082a7024d3316251883691c714f44714cc386aa13141c048798b0e161443c470d844a1c325eec8730cfe2b02309c6fb0cfe2234309887496df0b143d54ac195822d7e5af825916dd2b065608b9f06362f7418f4ad7887e126456b4cbf86aa13041bd4cb9859209fa657c257074f0e9c3124ca98446185a653c149047e065a460c14b1181328e307865702e931de0a5815b0dd9184e00e825505e216ac37786fb03f621cc1528c1d0c260c62639c83718db059c0a9870e98ab16d46574c3f84c60acc14a812183fe048261ec217063d2f9602287d697bb088c5264b9f81da03e430b4b5f979a2c62596c2f515f52c665f2826a955716d42e946a997ba1aa42eb49cb8506056c5cf48a1853205fc12e8451029608022f0c5b10b51120e2288ca686ff0094016837e852302c4532403f852216643a68cbf0bc200fc0bf848305221d3c14885e1197e109c49b87430b02160c25689cb0e962aac45087509557102c2f049cb807e178465f817f1156154c25c8449195100fe01f82910e690d4e2c9835318d9184e04b86128bc30a4465f803f0bc21cd24a0c4110d3d00fe01f8cbf128217e4148830716be17e455584090d3d25363d582d70ee125064a6803f197e0a443a4875118ee1d2c61e874f1282201a468c2d911a1253665f85af007e17cc14885830e92253449f88eb05b21d3c29c8737095e04d410d889d0cf6187c43b86330316310c58c81710e9625843a1494d997e00fc2f985af05220c1c5558a0517d61a7e005800d0df9190e2db85b9001900fe0c382910afe00fc4f98b2d0e16190c20585c90ea1190e1488749007e32fc321874f11ba15341b38ab7157e12ec1f386fd08520d5c4e5800a8c870a4439e818713e61574112894d0d3e0a4e20a8732807f0a4465f873d030e09a414f8c73084e190c3a1803f0e9e153425a85f50526328a01fc291197e31cc205875118aa1a3421384b307ce112438b873f0e8a00fc5198129026a0bac39b8cb906be0ffc61f8cc18a3211ca65cc6fd16ba32e2639c291089232fc639874f0a9a12d450c88dc98e70a443a4822511ba0a440c38c73129e1ccc094869e997f165c148875293c70f644f14cbd92760cca65dc5b9085217b265cc183052932de1af816508e5294e2dc8a52920b05644824b1581f622e458a4cb5801600343604cb3836e271a658c405192132be16685d2995b1e8c28d8c4e995708e442d4a5198ca197e2b98093812615d201fc2250afe160c135865f14a219ec436803f0c3e1a3c383818b1466171c27881f301be140459f88bc994f060c246461381e2184a64ec8b70b8d253614887350ea21d3c61e874a8d3f03ec5284353897224f2148c3530d3e259c213829107ce0da44a685f516a3131c1ea823907fe26f24a6c3530d3e1664205884b129a21042c1884918c61c2c33f826d142b028c641494d86a61a7c4b38427052209a41f3836906aa103426283e508120ffc0598895089624f2241c54d097a28521a9c94d193a0a4434f842706a60f9c6528ca70aa61534241848516a232a621383e7127a2f141a14ca78d3e0a440bf88ab194612f45a8c3ef10322d4440e4ca587de207a651c48b089e32861ff8c3e891f12f42a6848e96a316042c184a31141285650a8b50929b165c148817f0d3e191425f8367091a2534227840903a9327e2a9844f09213276205869e878b17cc2d783c498cf0b6c472469f98ce166434f4c9b8a2e11ca633cc670bc20a4264cc59302fe12345ca8b5c992f16dc40145e191ba0d4e0bf8367097e2d4c1f3848d144e10a42f0859308a229941a9800a990b12e4224893d190932362088c4e9917322c42184a91039322e25684a3103132162ca8c6d82fe2d745834c3b987230ea5bac07901712b7e64884709233104443dc40303a90a462cb82910f2232145ba829185222b7c43d83070bf22d7c21389190b6e30fe2048bc500160d0c1f34aab8b6e323243dcaab19162b7c2cb8967108e10341ff8773014621ec4288c3f0c892aae6368aab0b7216dc56f8269081210346488c93912a0f92555c29115be2aac636cc8b0b2e259c636864499172b7c1488c9319162b7a649caab0b5e16dc2dc840910612aae2fc8aaa9917165c2058852989f002c006870e95bf319c2cc82910d3e313c6338adf0b72322c2d788dd096e0d9c4e684189917166434f8c9318ce0a44627c58319160fb441b8a23027609ac33d8877189e20ec4a088dc992b12cc25588189917319c56f85af191531e63788c598e0623ca0b4c00b02d12b7e63c8c5918ce1664148857f0b060fb441c8837127e2b7c41d4c7998b216641f68c78992716641f6883918e62372648c35f06b63186006834098b3319c6308c8b0b32)) (q (ReplayFast.packedGroup 6 0x1d04075841108062c0c3f440eb8f2e1f243bd8a830fda13fc253873d0e421f9c3f087f30b4e36346b485cb01d603cc38587070e1218dc32886c90c66072c0e78b7b0ad6069402a806d1306196c28647418dda1d046b38bc518f5363e25386c9115a310c2ce4d8d81ee35a252ec6ed015e297463d4d7987da1cf26b4c5090b4e172c385864b0c6e014402981a50416072a52ec7f10fda1cf420587f30a120ffc5e28d670f92169c2e587070d9224243f78ab714b9359e2de8b589a5f1c1c3788ba70b392f8627f8be099ef086c6b44c7b98f61cf267ac179194d32c62618cf4928712f44a14b4799ee25ea4cfc4ab0b2e167437887030df621cc2d08d2b167e34bc434495b8a12256a016c25d015e00b464b8cb0805b09742028413005a267c6bc899f168e359c45f8a649af302bc5e58bf313892f2e12e82991795359e37384970d812d1e2db8643001632d424b86e6933f124c2d48a650016003465a858f0686128c4cf8d66805b02bc12e8405082600b42d4800b001a0d041f2402d882a1034057802d058e0b741f28d79168e1c1c456859d0b32362e41c8d8987da1d325a3c5c90b9a169c5a34d79868e211442587ab1af2361e47688e10de2232a6bcc25d025204dc6bc402d84ba104c44f8d85081a247412e889f005a02bc1f24d858c8628f26c1c94f02a6059c1a14d81895621a22d4c5b70b5135fe0ae84c30341047608c811d052935f612e8297052935ee09d81929af333ec1414bdb88262a942028a6497ab0ef45ed854294cf299c09f8b3a86bb164c49e8396805f0b2c0ab805f17aa0d740178070996332c41f24ce78a32339a6bbc15916e127b6263815906aa27b2118cb5b046206626a0cc911a81123e0bf848e9aeb23cc447888c9ae70a441414b6b829a0662543c413080a313a533c7f704da027c66c4a3b828a2daa4ffc30d13fd011e5438a3b0a261ea2017c04702ae00ba43ec3d910f9209e53388270a26210a6b8c30d052935be44485c692df09744b748b385c2097414c88b29adb126c23d4d6b8dca342a101c4e70406155a6b4c4a7026e062a6b3c5b70b72002c321800e93df27bc2bc4d65856a17a46b1c3fd018924be49780c49ac313ec4ad425b94aa168441741a784b6069c494490784c2241a6afc1611185357628987669ab70a646874d59915a2d3a38ac5a10e161c5449689010bb1336666c86109a93144434f435186a23522379c59709461bca6a9c13b12b2119224ac4951aa535161aa84c502ba11c4576858f1ab1221e6a288869ab311341484c61869e31826abc9150dcd35561aa838106f60234026802315d9354e29e8d0a957b141c55e4d518b4225ca6a7c2f505e608b26a6c13b10e9352e2d88c8c9a93147c23a4d4384be350a4d2c25d13492f3e28584f90d612a962de8802930b098c14c8984910f23ec0a088870e1608345e788731549351e0a084009a8b0bcc17a88fb02821c2c5e788730cfe0c7c59d8a9c9a870b1c44f4d418a3e11b269fc0b10e1d34f62df85949a7716fc6484d3981ea028c5274bcd98b21a32503c8b5140e295a458cb3b179a027c4584bcf91f608743858bcf0c2d34de099814502822184381826d125a1c7c59f8259073934d605886fe9a6702c43694985858e2612698c0b1001d34be2838b309a5b085454e44018a1210025ebc44b17ad34ae11180f89a53112c28889229a0b02b437e4cf9887e2e8258fc499163d2aa624f8497103100d601a803308f91b7e32e86de89d303d44548aa9063d0496274812508a92996005800d14c9241625c890481c30c6c18c807d01c107461c981d0854f05341534983876e260a5f1c21b1a0913ce27d8be2835313cc0d44ccb84be33e2153c265054d08061328200930700c44c14be1892a2f822d6c3b7199506a62d681a8882f0b3420b4911858a24424b4c4b512d12e0625a8b808d5b11343564d27807e26d2692c187138932362058c8c97630b545d8499b85a2266a5c6c5251719193628e864c97fb09845fe490588922412691c4af0e69348612c826c9a3f12b44e743a38ace15a41d183cc9a2708a407cc0f9063d08c6118807099cb1d34672874a918b055416e88c48ac31c042b0870a8de716842ce86f30b3a1bec4398d1310d1273e3a689cf0e85347634788ad1369346e2928c5499fb03bc67e4c9b90e619fc18c831b0452085464d4d19843e240a638c00b18e1345e277892c954705844cc40e181c2040a54ec0ef154506460c88a9c9a2b1a3c18c4d138abe0c6219fc339067e118200bc0170171260e01e80411305341624e8d049a2315ec2be85130ab5343e263823916e605f40cc4b73898e08e45b980709a1b05e40cc4b2b96560672685c21f162d34260a98167001d0cee19d833f08f127ae1cd85bd13d5341e2818b249a0b04dc27f8be08d9723ec28486cb1211340e3bc82c70ea934063aa815b0da52ab60ae8aac96df2dbc3ee82df0f292dbe1648b6e99ef33dc67fc1550296056c3574cf78eea058467b4cfd81fa18c248fc153123d33ee14c878e9973097c65c4cf9858a058c13f4cf7829e1ada67ac5210af9240629c890099e70104259819294f7097453d828499e3097414c828092fb09744be4467867e0ce4233880099df2c245b840ab85c2237c0554ceb84ba33aa676cb8b050533ae5c5827e99d307cc23d466f827604d41c744178a36) (ReplayFast.packedGroup 6 0x2f16132859496ef17cc4754b6b865e0cd412784d496830f6403784c70af62ddc43e49ff85862dfa180c17916d5034e44c83010362034c0f04857845a22c430b479b8982248a349c025012913ae12f879a876310246d7436181620a1a1a7c9c306690a261a783b101621b9c144829704ba09fc33288df1346047408f87a70f16210418385950956259c2cf8bdf109616cc2d88411191d0d3e1d880b10dce0a243a6825d057a0b54168827d0fb2212c3d3834f06c2259c2758841089a2a7c2ca83b31b5513ae2d3850907da20e45e284530b2a13ac09381791b021e2a1b0c0b10dce043c04e828907861db43a6829704ba20a4402872b060e35f45c181230f1616546d883b3081211cc41c8841026e36321a7c74d06c20d3c5a04361876202c4373828904ba0d8442683071b6235f4091859486c30a2416887a705aa212c15e87d9076209f4058874d10ae21041b0869310b212ac6ad878a90af0d545a046938b2e169c5ef43b185120a5c12e8a7105060f9415e82d505a20ec43ec884b0f4e169c6678bef1082052c6c285090f16259c6c0428985121fbc12e802d0eda215c579884b13fe1e2c14c8b991b5a09fc14180b10dce05e40388d710d26012c67a82e495e736246ce48578512362441c825d192e215c0588bc50dcd215e64b83e507fe3242144c7ef109a259c12e8af3016202bc373876d0e9a0a2414c814b0d2635144208c1b0b3a343c42b4c1b8df621cc51c87d91972306c425469396821d32144c7ef15e61d34057876d01ea02c4373884d12ce362441c878b0d2631ac22682890d1e22b42ce849311de2712144c44d01ea097451c8c3d0fb21e9c16286ad199606cc6d7812705120aca635c9ff1b691a4e4b38c6b199e1e9c4208c3d09561a4a579c74d1b1220e45798db58816212a579c7ef109a362441c83ef103610341f2876d06aa21044ff8c2d15e61e2a6d6c14b02b61b9a635c161029e1b9a5a0c3ef10352bce26385a108120ffc20685c9191e1db438588730c4628e457987d906ae36bc131859508a60d02579caf3006e1d3407a8b4107c9306e378870311f6306c3d34c2d9092215c6164c5f98d61e2c01f859f0b1e36b43ec8daf1a7636d424984c310d22124277850318be11ca6dac58f1b6936b66d6835b007e163c63c859d092636d61d9846c9b5b31ac3c5803f1b6221346d58dad10920fdc6478bbb13ae36ce6b3859c984f309c3784db18b7216dc6474dad98d61e2c261858f1b5611b4237814d17dd36ae26f83f7191d31ae2e1859f0b1e061c6d68dab092612bc4e28849136636bc3ec825518d623ba6d7c5bf0b7a323a6d5c03f1b5536b6425803f108212ac6d5c59d0de21c0c2cf85c89b5316241364da78b3a1bc43818bfe97f72fec54f4d8b8e06238409b895a93ff362c38588731b4e08944ff4da79b4e0c7a6c5cd8b1b4f03d43a64d8b9082369c4ffc9ff1b15369e255822518c623d24ffc849108212ac4ff8707115a16744b38d91884e364465049ff8b921a1c2cf85a7109a27fc3ec4da5895604dc61e868d11c21c0c4ad4c0b908212ac3e08c0b007e368e2ce8da18df61bc433f8d9f8e062d526cec40b1071366e134840d0eda34e46ccc7d91a5b098c1f7881b06aa2a942048c9387fe324a59dca3b16753486526831b1a5a0c6266ec0af19e1219e43385cc993312ec2a38574976712bc01f81351765027e04f8d209767140c135858710d125962248964945b057c5d94929897a32644bf42a586be059c66e8472817b16ac1528929017a02fc5164d9784aa2bc601f8af08a83232426bc5410e99001e0f8801d12520a942ec84d70226025c0034b93884e0acc2f485ed0bea080a4c3c43b0836176c4e18986942f16dc5c985e681f313c459f8c2f117a285c07c4c6186ae31826cac0c505611a663d2839d0f4d09d61aa803f124611cc249812904e9196e0bb834d0d32196a6c9c135031513662a684d89b23109c2fa8ac49757022c03783d9175535a6163875c9a7716f469d4bff8a06173234dc69b0d692d861ec857a8a83339420585408ac3245439b454199ca165c3a2873f0e2e1d442d085410e7210342e487330e161c1c5ee88ad0e6a16740bf8b608a8333945ff825d19ca1504178873b07fe102434f844f17f115062d085970a8233842ec454199ca165c23b8d670b3a16843a2871707fe10242e4869f0e161584268887306320c6c0f6807d01da15026b3ccdf0de127564ea874e99cb23742ea8c3698ef268c5d24b6189260ffc204869f18ee1d2c2518b610e9d31de249847708ae2d843a784ad0e862eec26d8ce497ff103439940e585f20a9407285da95570b0c5554bf5880625025bdc2d512f52c0e12a889a86030b2c44c81b106012a0e07d831e9237097414c891a91fb128c5fa439d892e23f2017c6f10e06249438b873f0de21c0c37d867f11e61cec5a187370e3e115c3a2826b04da04ec0a289f3026617242d285a10ea600bc1ce85cc805f027405087330596245437e802f080a31f40054a5d852a243c4e0466985be053c5ff81e48a1b13fc6c7866903950bde27d850c83e30bdc15181f10bb103ae075802b01661cf41f6840d0fd5260e25e8c5a90f300fc3a0c4a30b39143601f84a310f221a213ac90d04e1069601f859c81d700ac04e812904fa09d40578c770dda1d740878153029e046c08f879714ba)))) (q (q (q (ReplayFast.packedGroup 6 0xfbc48e8b5307ca1a8c20686b9013a1b4c2cb85a101ea172438587070c4622b42ce849311d200dc05c47a78e3e027c5a189250b92173413587a70b4a04cc5e84b5386862bac48e4b5192760cc25a0c40b123926be2a883090bd511de23b89ae963711dc5a0412588ee0492583c4771755080e23b82028513326414444d989b20a224b2c96505112be661b828895e73394144492992520a22566cd830511250e4a182889307260c14445a98b520a2234cc4770d312afe62d8288891f123c1444ab788ee344249bc93705112a365d7828893032604144497f92fe0a22482c9050511293e66b8288948311dc692437788ee0dda517c477187d17862f082889143228414448ab91560a221a9c3530511289e659828893c7278c144496992d20a2250dccab0511259e23b8966943331fc1444a15993e0a22505cc85051124fe49f82888907120c144412188ee04824afc95f0511275e5c08288938f312414448d791ae0a2229bc537051126ae4d58288914b229414449c596a60a224dfcb07051126c65178288931f11dc58d498d94320a224baca410511242e485828892c32adc144495792ea0a2247fc8ff0511253e5468288929326c41444863959a0a2242dcabf051121664c78288909b271c144484b944e0a22424c477138921064df8288907325241444829929e0a2240dc961051105ee0bd82888307060c144436786ce0a222a7c54f051115562aa82888aa7154c14445478a8e0a22242c48505111146228828882ff05fc14444bd897a0a2225cc4b9051112fe25f8288899711dc26544b7896e0a2225dc4bb0511061623b81848aaf11dc2ab449189220a22245c48b05111236246828889131224144480588ee21622a6c54d051112062408288890f121c144445588ee1152227c44f0511112622482888ab711dc2ad44c988ee13221b4c47706d11fbe42d8288896b12d414444cd88ee13323ecc1fb05451f0612f82bd0efd058e0b1844b19811e9e0528af88f1717dc2f4476d8836282a3a6c5a710d11cae24d8c128dcf349c4318bb28dbf1b7c2a2467989f621a22d6c5670ad6037c0fb85ac87832cfc2788c2f10c219e20dec5bb0bce17a41d881bd1ac60ac21d8c2671ac60ad2185c6fb0de219fc4708a12846b08d45d6428985122bcc425428985120f043c5829f030e1fbc3e0874d1b1220e401f8829100a1cac37388491b1a1db405180f513ae210450a85f5109a293c44387d907de1e9c40d823907aa131c1d8830b00e6255c436867f0d1e1c546a7831e92af03d4051809f04e228ec69b8a4d13190c2e1318071061606c44ab82ba942b0a243a6878b1b1220e4373884907820a7c1f78b511035275e37388490f16286c3f746e79b1220e414487c10e9a28546c4883905120f043c5829f13ae1bc438187c10fde1bec33f826d0b0e25cc420888d0fb2170c37349d78aba0a243e0874d1b1220e401f859d10b2275c1aa840d07ca34b404e8d750fb12b9e2d38c2a8f170f043a68d8910720a243e0840b081a212c3b680a305362fa46ba878b0de21f645738d2d095621024d7c2070ab50f065c983c10f1626bc4248d891072302c5738493138a10241ff8d29191d302e6c4883917261bec33f8c8305121f043a68d891072031c5b38d9897270a241e08af31096302c3c54b0d826a2c324d7cd89107226bc6da4ae7851206943e049af85121f0441488050e56349c37d86f10cfe1c0c2788d8d0eda2cfc617867996be1aaa1e0c2890f822bcc4258679078221044c3c879112f13ec43343c1930e1f641e087ef15e60a243e08d8910721b9e3a68d9b109a1b9c0ac842715d60da42628ce719411b9e3f782890f82362441c884b0e9a366c4268c5f04c60c3420682e9172519e614487c11b1220e41e087ef0e9a212433c89af108119e64248af31096362441c86790b42225a33cc849130e1f64579884b05121f043a68ae709de14243d382410dce1db433c8c2d814600fc138845d0b3a2e565f486f08dcf24541658b870dcd2b9e4c387d907821fbc579884b05121f043a6803f0b8e21a43858493095219fc311881b15ce04a40a087a70482068401b8049172a355c3b64b95814603d405c4ae785121f043a68d89107228541384a1b85121f043a68d89107226be6cd8896930f2bcc42585a705121f0412a8d8910721d3450a8d9c912f364442643c1985a362441c8897047a0f043ec82bf066a0cb408584d487830a243e0874d1b1220e46168897047a261c3b6803f07822d9a4c3c10915cd225e14487c10e9a362441c87a7142a0a243e0803f1b5609b41e0c67510c222d4378859d09261d341f7881b185a362441c83c10fb2270c4c38897060a05f45c18b950dcd261e6c4883905121f0401f83331436265442683d70b56261a1e0c74d185a362441c8289078234b417f8bb710b2225c4d74dab985a0a243e0858704aa1f6417f83c11b5a0ccc197824b058621246d5884a9b5b0a243e082550fb2362441c8bb7112d36ae14487c10e9a362441c803f0aba140c4348d2d10b130b614487c10e9a362441c85ff0c0217e4425884d0b4230b44208d8d0eda028c6ce82551b31367614487c10cf209b26c6cd89081a20e26c2c5af060e17cc2f440078b56001a509c89b028213fc5094d8185fe098c1594bc785b22f1a667c2251505332e4e1832a98d728ec3554c1b889a) (ReplayFast.packedGroup 6 0x20f402987bd0b6a0b2464685170896174c303879b101d0ca641e85af051220dc02987bd04ba200c64642898e920a24194883d00a61ef412e80b70f0e091c34788ad169e0dce2d48c8c8653014c01687bc851302dc3c384ab107a20fc2cb859d0e921bec4398415048f291c61e420b8a9a179205bc0530f7a20f405b897d0f4502de1058247106e128c05b87eb0aba1d2410f8289148e237418f868f0d2222b43198baf1a16166429c832782fe2712144c83d00a61ef41708cdc848f20f464680530f7a057441e8b7106aa2372105c0530f7a0a6441d80530f7a082c0a582199a1e2372105c0530f7a34fc5e5870e822f1c3c4608360816f014c3de883d05aa23044bd4053907a100c029407780fe2bc2029c24700ee20f43d187eb00a61e1c3a480b70df619fc60580c716ce1f542da82c3183102de14d8749007e02dc41d8a630496319c4ff87690faa2d9c33a888511ba323446b84c70b62144c5dd852910fa15d441b8c650a7210fc52280bd86c611e205bc03f11ba232446b40538e92014c13182650faa1c3c1f7881706ae258c43086f1030e00fc64683e500562dc4511859c80a71fac05e8053016e20ec53188dd191a16c42898a170b2a174c52284e3064e15e41ba8574816f1fac05e80b70b9e218437889fd107e285c64640b7895e1fac05e8053007e0ca42ce86fb0cfe258c3ea85b502de10540624053807e014c257859d052a1bec0b886511725014e09a81870e9220ec53185cf0cea19f433d86210c3e237442a8295127605c4196833313fe062c0c782db01d21f5410c820b016e1da439387fd104632342e88053022e0a2205ec74904d21c9c3fe882305d60c1c17f8305132a20fc3ea8073085609544b183ef0cea218440b81fb0de227f441d8a63049e0f641f38863156e0dcc1f284150ed202cc00880bc8247048c14a48558f0e12845118355129d173e4b1889d0faa094c16182ff1556283c646452f82fe257a294c49f092e205c5dd8836834f145c5dd40bd834e02f2123c83d00ee091c64643a588a22f12123c7eb05b216c412384150ed214a41d2878710761f5401f8c5b10c21bc4464859d120a3312294c2d90bfa14946a585d2874b0b6441d852f124220fc4fe86fb0cfe323420a876918be16c416c8247836e360203fc0a30e9101de41e807f0f0e091c41d8c01095e00fc5d686fb10e619fc32880770f461c9c3fe882314660c7c17580df074a09ac094813b106e14ac6468b7119ce10541aa8769099a2b045ac883f14be289c3ea43a584aa1f5416689fb191901de09a8855187a22745c98271032607cc06f825704b201dc00a8a1e848f091c2898c8c848f1e1c1d28787048e15742e787d50a5220fc53785af0a9a294425d88dc8b9f14dc64645298baa14a460542478e4e1ff44118247169e1bec5ee8c0a848f0e942ae883f14de16bc646854918ca091c2bc83d911b90e963d18135042e1d244818c0a80ff20f403f83a50b9e302a536c54914a1173e3a480a30b9e1e8c46e884d106e14745dd8c8c909b00fc24b890d1621173e12085cf191a105c41cc1570ccf052438745cf882a1da412085250aba1f542948a6d191a15242ba853b898e204a294c83f1a721d221d2c83d00fe23744b08c8c839b120c387407f907a302c03f883b007e0e943ea853b120a12e422487a3039a1bec2ce8529095a2fb20e6c25510e619fc6898855144209ac44682ed027e04bc0e6453b84aa20ec01f87270ffa208c41b8baf09461bec6cb88730cfe326c05080a71a26288429d826a874b01fc41d8315007e0e943038c8d0b9e20e4513884d106e1e8c0d18baf043e13fc0a08667039520e628b84b912ca242c41c8bee874b031c41d803f074a30fc3d1821f0a521bec4398c368a532ebc41b851719190e9641d803f18aa1e8c64683a50d1e22b45d7859d106e12b45dd8816874b087c0638c3680ff01fc1d284150ed200fc41d88c90df621cc063852918aa1e8c10f8c37863e291c3a44529907600fc46486fb0cfe1f5461b888c874b01fc01f883b11921bec33f83150c0e0e943d184150ed214a41668c5f8faa316e5b3874894430bbc076831a8a5332342948c7d0fa914a6646883b0df621cc20a87691a2619fc39387fd1046223443a801d014204a4294883719360bbc29dc2ed144114a66bb8bb915de325a1d2c03f1076232437d8873043e0c7c1d28c0a82071c9c3fe88231672040a1d2c0f50e9107360508a1e80ff00fc41d88c90dee18cc37888e10df618dc33f887309361c9c3fe882309de14bc3d18a13043e215441b831f0ace15ac06f85170a5214ec0fb807f189e0fc445e83a5039a073c089813f16721d22297c1c30a5d31263da812518e914be2978403195930fe28d8c8c986f1d240518c0b882a1da25e8c23913c52ece2a684bd14a12ebe3a0883a975b26d441d4bab865e0cd412789949727086c6c94a09941223225c0c36907cd2d6633f8ca916be2e7a4e9c18310b225464e9829483f30cbc0fc8950855b0ab43ed491d836624545ac4531838614c21fcc2ab07f10ed6133800e855b1fc415683b509be36021fcc40b10750ed615687f105fe0ac41d983f910590abe0a08c06855b1fc4270826305fe0ecc4f3882c85570fb43a741d185960eb41d9805f13220ed40f282ab03620abc15681d100e123a637e86a38d462d0437f46a38682)) (q (ReplayFast.packedGroup 6 0x8c0aa825d053213245c189c119ea012c46e402380a6170c01187bd076202f432f819d048e1e1c3d187c1005a0a6417281168f47197c57c88dc848f06743ea8749017a1fac01187bd0f46206c1238a771489206e029819d0faa169c32f87490f460ec434687030b8e0fbc2778509102e20dc407c4490f35067632f8a6f00a602f43f587490f462614523819d0f0e369441b881b101d067601187bd04be29bc0ce898f107d067632f83b1097a29bc01187bd14f620dc224815d127a260c14c819c930b008c3de898500461ef46a1802d107e165c63689c48cbf1d2405e87eb00461ef402987a30cbe1e1c2508b4f0df61bc44398d8b048e20dc016883f14ee1f546368d428cbf29bc01187bd00a61e8c32f88370a12125c5608c13107e169c3ea825d131f0a646b8465f80461ef405e83b100a6170c0ae84c317ae28f441f860515d213bc23a898f06aa0d6c1df806f0ab6197a51ec3b10986008c3de815d030e29bc51e825d053229745954ae980461ef40ae859900a60ec460a849f102e260c2c98d44958316842cc849717bd2afe12e8b04947b008c51e87bc94df008c3de83b111ba29bc41b835509820f9469f84eb82a613aa537c0230f7a29bc02987a30a12125c21f8c07174204dc69f81790f0d29be537883714f620fc46e83b1156f12ec49b836712c210a44e68c4e94f7014c3d185090baa165c60a84a915f2205a537c0230f7a060c69f8aed11b9227e12e8297050502f601187bd017a0f0c3b440bd80461ef405e80530f46142441b83b104ba0a5c44f8a6f0991227e01187bd017a014c3d1850918e502f601187bd076202f444f815314df113446e8983898223ba05ec89f0762008c3de8837017a20fc2cb8983138a28660a5817b097a2d8a4c1c05300461ef449687070d920ec43d18ad712121e1c0948d5b11b91f06228817b130502f605e88368b97060c54b40bd876217dc02980c70b8623745318419079e0ecc50c8599092e10fc18387c10bd617a429c859f0b961c0c1f386cf01791f061d885f714321e8c02980c700461ef46b187c112761f542be85a7098e2c7c3c34a63860e281251ec91b0f0d2306254887d102d227e01187bd1a7e237464383e48763008c3de83b111821e1c41d805300461ef41d8889f0f451a6e1d0834d0d360f3244fc50d18e5132669f8282876320ec3d180530992227c1d880230f7a140c3a48d3f05060a5c3f5821f01ea2ba244fc02304ba1ef2264c0230f7a20ec3b4825d00a6008c3de87a30a06227c6a184c905a61f5438587eb10e6087c18c82f114890ec61d888dc8993014c6a1886b0fa90ec601187bd00a620ec3d183b118da230441b850d0f0d0ec641d80230f7a0ec43b484c90f0e28f42cb8a45805a20fa51ec0530f46218e2578da68993218c51e84c9098a20da431c36b0b3212fc43144c990760ec42648768947b0ec43b4883b099213ac41b4a1f853a2552264c05300461ef425187a30a0621a42d38d430fa90ec61b580530f4620ec28183b1106e1324286878710c627c6251886790ce1672431c59908a205ec431848c8a1b128c2818d8b1b1e34ba264c3b1106e1e8c01187bd04c220ec4f88787099204dc10d850d08a2068c507c183024d27c63d184a30e9212fc2cc89f10fd6167410f80f510fd27c601187bd00a61e8c14e89550faa169c615870102f235f459489f091b70a7446d43b18f46014c06380230f7a20ec281874909d6124c26284b70f0e2d3c4fa872b0df620fc2cf85a710e61f5427483b10fd513ae22688ee87630af418183b109d6080c2f649ff898a0d624e2c0530b421e8c41b8a2317bd257e24b843f1a8d25664ac88f0929f14240a084970c3920f61318d708b9f1c0c585889c8047014c3d1826911ba008c3c381350dce20ec41e84c106aa0f9404e827110da1c1c2e784ef0f36221e23a8b0f17b120f60298787026a20dc511828d8a121872011c8dd00a6008c146883b0a0620f2146c8dd004621b4383867b10ee1d24029828d106e1a1c41f888709de1732443c8dd06aa0f94263879b08ea2c3c08f8b528b9f1734029428d80a6208c3fe87270a120504484887d06ce1fac2478887107d008e3a4805310461ff439385cf1076008c41b850902822c0c13887d501461da44dd87eb110e301c41f8367091d008e263826906aa0f9404e826d111a09c412987d5025223bc2c78bdb0166008c11c8d0f051a066a2e7c0530a06173c41b835507ca027413682710b0e04a43958828920707cc0c4487d82fe0a6c125890f132a24a22a1c1f70a8521565188c90907b014c348c86d0e0e17322e7c14105ed14a601f88c886eb12d42248abe86e715342f3432997de0f92144c2610e1d02de69f83e480a7014c6a5883c80a720f402987bd016e1fac16a8a71016e1fac41e80530f7a34fc13082d5147a25ea05bc8dd06ea1f5405b83290df621cc14487870e920dcc02987bd107a1e8c16f80af0ed214a42088c8d080632b45894529947222a4537437580a61ef441e82890f460b7c12f85b506e634fc201891c86e7014c3de883d05121e8c16f8a7a8653014c3de883d016e1e1c194883f169e09741b94329907a02dc49a8787095e173a144c0b70f0e20f41448837065220fc1ba87d514ee1a3c45685291919173e42a883a8a53165c28b844b175a1e6c46e437586520c543a48289106e) (ReplayFast.packedGroup 6 0x66c0f1cb550f79066e0cd802283c301843c38023025204ec3de819b96460f940cd87ea83bf017c41d802309820d5459a802300be20ec260835507ca2b5404e82710f7906be2608d548337166403087870932014c2ce86f10e061bec439802310461ff439380af1a7e1da43a480f5063e1c7c18d821105d6267c0cd883f0faa16ec1628a1080130024059415780a61fac3a480610f0e055c3de81af107e16640308787093236cc02941af8b3201843c384990b3a1bec4398023005a1da4523831f06360844175819b0faa036416285bb14221c3a0cdc0530b3201843c384990b3a1bc4381871f167e1bec4398d2b0b4e288455e895282af166424c80bd8b3a01fe37887030df619fc09d8b5480bf008c03f87eb00be1ef41688a7100be1ef403f87eb00460b4405e8d3e82070b4453840d981622a8a05ec14f12f501de0db85bd1b01017e030878700a6208c3fe8727017a1f54042883700be01da042c4fb094e04ec30e40778ed2021403b405f80461f040b2805e817b014c0308787010f31e4693407f80c21e1c03f87d5010e02f43de807700a601fc3ea80610aba30040ab831f0f0e021c05e87bd01b20bbc17680c710c2223443a801d0256040c55d874882af01fc3ea8bcd00a503662d38c28817b014c011802d134a20fc41b82f10de5021e029807f0faa169c03087870046070c41187fd0e4e1da404387bd0e9222a4346868f0e0622b446e8973169e20dc53c8828810f02143468a5f14422d6438580f8810b1c0c1e0407f84c60c542ae80610f0e008c02985c30c1201fc34788ad1a4e27f43de883f005a0b142dd830d1ac901fe030878700fe014c0308787107e359c4fe407f80fe1da4454874880ff0c3401189f9150d017e01182cb0f82017c0f18a8680ef1bc4693406180a602143ea85a7017a1fac03b883b11ba018441b84fb0e56235a030c8dd00ee20ec0308769010a1f5401180bd0fd605643a4807f0f7a09540518af1093620a203fc02302b22c8a03bc0231072021c41b8077017a1fac2fb80850faa01843b48023047a01fc06c829d0f7a1d2401f8b6707de19d440b8885098e012c1ec89e30af6066c24b843f1511036603f806f16e6204a03fc07700fe02f43f580230a2a149c62785b901772b44038407f8a7601dc05e87eb0bee0214011823d046a15d403f857c810f01dc05e87eb0bee0214011823d02b214842618cb1046a15d403fc54900e2021c04681df0382066a03bc0610ed202143ea802300fe02ec3de80d904aa20dc4f6881712d2127c03b40d9817a1fac0c38023022e1ef403f883f010a1f540308769017a1fac02988230ffa1c9c06c84971181045e0e182d1168d036612a85970b4e21a457889350a0e13d405380a10df61bc433f870310ea2cfc611407f907e01843b480850faa20ec05d87bd00fe1c2c33f8c5a80ff014c0308769010a1f5401f802310d63544277883702b2259403f888d10c21bc446440bb804602f43f582d1053a045c168815511b5021605e87eb004602143de8155143d021603080bb021a02f43f58023057e0a6c11e82ff065a098c4bf89fb00c21da40378089010a1d2405180d9107e17dc3bf8557125d0366029803f004602f43f5823d0b86175430186a7106e125c49a8c150df613bc33f8b3303c902ee05e87eb00460afc11e84c9017a0bfc3f54061817a01843ea8023122a1fac16b823d0e1e055c02f81db036e2a1a030c023017a1fac16b806111c9029663c852880c3018431f87bc80c302f43f5805300c21a0c0fd886d0e022234435809d014a0784100883680c302f43f580d900c2029619280ba80c30954029803f0b4e1d2401180bd0fd60b5c3fe8727035e21ac380870b0e0e19fc456809f111a21d40528129040220dc099861910d2237443c849708b220ec4b0858d00c2313c1f8833c83c3014c01f8023017a1fac11e84fb10760a6c4948497039906be01180bd0fd60b5c11e84c9004602f43f582d7047a13bc5c388990e1e05240d740d980a6008c05e87eb05ae08f404e888d10da1c1c43584ef170e078427080d90cce0792270c023017a1fac16b823d09930a6c19541e189de095402985a700460b5c17582a3034613240f040bb80a60bac01182d70176132602e8994817709542d380bb01b902f605e8748851321a42c38af0839b31e42ce40bd804620e405e802305121ef401f84c9106e014c27082cb0faa31e42ce88dd0926125c1b38bf30399138605e80230f4620ec12084e10f4d1f0601189150e1d1e9e0118a8710ca1c3a270c02300be2e1c0ed84e1150d0a2601182dd015e1f446af82888f47132441b80bd00a6008c41187fd0e4e197c46287bc8cbf21e437d86f10cfe1c0c3d3463f918a008a264c0bd040323740118159098a339c54341e3836e14640f140bd80a61da405e87bd0146080412388370046014c1d8883b13da23721d8cb950a51091e051803f092e167457886fb0b0e19fc10ccc2d10d1080601182010faa26ac10c81570e1d08660bf8023043200dc123823f0335091e25f88dc84331da405e87bd0146014c52386770172161c31f88610e06171c2778c2d043108063b480bd0f7a028c0cecd7500a502f618a802302aa02f40ce825d053205fc2648af508a2080210cc965106d067605e883f004605543b4829915ea1f5451c868b116a296c10c883a817b))) (q (q (ReplayFast.packedGroup 6 0x77e0cd81df084e07844194201833617e4415838f03be08d440a835507ea01843dc8605105e109c1f28409106602c41dd82010d3a112c277815308e517e60cd85f906aa13044a383f508120eea0f0c6050c32096a0efc597084e20ca0cdc5f90336077c20483550982251c1ff83ba833707845c0860503c216644128497087e066c368871304b620cc36788e103be102441783d500460ffc1dd85490bd6023c4f0857b0f3e131c56b878283c3077c20481e107fe25841dd41e183be10240f0859710662b142a68a530775078640a882503be12a4302840907fe181c1dd86ef158a0782303c1df08120ffc1dd8ac5126a20ca0d2c4b703490e3e13a84a3104909d624d849300c21ee40d284ad10290696566835510520e041bd815d02ce2f22030c38d07160e14035806900ce08d403088150c0e069424984af09461e0c557844904e906961de83b7071e0692303c235102a0184302882f071a0e2c1c2806b00d2019c27784fb155e0ee625b84491245077e41586090f720e341c5838500d601a403383e70c0e191c1b4859903be2abc1aa840907fe0f941dd80b108961a7413081531006137c23941df8c0a20bc1de83b9076e077a323c3670bf118fe1f280b108120ffc34e83bb04c216a230cca950e25182611a8061126e2052303c49b095a0d9c40a460583c6102a301c427158918061ea857c8bff2a9c085893b0bf7265419645f9846a20522fac4270bc917c627d89f08ad316845ef41f18b5607c2072c5ab01c915060198ca287270e4c6a0434f85360d3a29dc5f7135d145e26186da805f17f4017442d885a180a086c42d0219106621684188a1f10b4303443b885a18221dfc42d077d0f7e21683de885710b421540238876008a085c10b0045108e211802287ff0ffc01144398872008a1edc3db00450f5e1eb802287ab0f540114437886e008a219c433004510962128022884f109c0114435886a008a204c4090045103e207802289c317d4011440d881a008a24cc6010045102e2058022891b17ec01144598be2008a1f8c5f900450426084802287b317fc01143c1927615ea017c5ef0bf600ba13ac829127a09d21ddc00d00161a721c7c6f50ac90cf61b3848c864b05644b24275829a1a7211ac3ef0e8908061dd83bd076e168445141e1906622d412d41df89f610fc366406180c2008c0ef83e91029077e0f0843f104a16142c4843d077a0edc1aa81df1056126c4d486f70c6615a42b284ef177a11cc3c1821b0f3e05940a8869c83bf1e6c4c184ef0a3a04a456e882e80c3078421f882504d2077c4158c8100c220cc1b48aea83bf078421f8825088e16142c483bd076e00fc24d82010fce077c46486fb0de21bdc33f87030c6615a42b2821f071a0e14135826d003a051c32a86d50b92143a100c49b00c220cc0f084470b120ef41dc83b7007e17e43a285290dde1bec37b88850cfe18cc23f830704021e7c2b4820910be2b2c3b242018ff201ac392889d04d6027c09f8ca280c300fc0f0858514aa1c4c456843f104a23245a780611055078601f81e1104a125c0cd88850dde16720f0c1e1105600fc24d819b110a1bbc294406180c21e0a0f1c3ed0e8901863a2806107de2054261826908120d544a3840d19250786134874507da0fbc0118c811029077e250803f169e077c37788850335077e2c4843d03be20ac5a786fb0cfe22743cf85210e8a1e6c1f7881483bf12841de83b7044a26845a7419b87720ef423c41578a36289a05bc48912ea136c485405397d6146c43d402f98f6008c1f6802f0ea21d4c46e80530e6602dc1aa83e517ea027428b80db889609d205bc02315e61d1438b873f0e96232c37d861310e619fc3238b2d14fa2a0c13185b505d607ac4578a29024a087415982cd0e6d014e01784150ea100be02980610ea62bcc05b874b005e232a05bc8dd06aa104c5fb83e5080a027406d8d050d3e35d40dd864680c30fb4011405f98d60e3a029c023016e017c030888f00a502de01186f10e0601861f686870ea5017e011803f11ba222c1f689310e7e1c5c3a2873d0d0e333417980fb09ae150438582f516b2232c3a788730c961cd43a58a8313da2bb439b809d038a0342029c02307da2374498873f0e2e1d1439e87330d0e33341798b1909ae1c2c38382f516b2185c43988ad0e6a040454188cb0e9e08743a589ed0e6d008e0cd802300a6170c030805f0c0a07840ef405f91ba017c41d80b7156d0186030805302ae359c41f415780c2014c3788703016e017c41d84d911e61f52030c8dd00c2055c511819b016e017c41d8935107e15341f2896114a631820f0c8dd06d601843c38157106e04ec01f8a2300a61c9c2ce861d0df61bc4283867f11c22db41358271003e095c12c862483bf040c3de419b80c2055c511809d106e1e1c0cd87bd007e1a5a0cdc19b0faa02dc01180b11a7e2d14228814f0366283a0cdc0b700be20ec0cd87bd1a7e077c41f854d10b623720efc05300c2055c511819d9ace24d20cdc09d0339055e05b805f1076008c29084b512ae334448540b791ba01843c38b4f0df619fc0ef88370de2238401180b7068e23b4094813b0f7a2c8c0ab40b780c21e1c5a786fb0cfe077c41b802303c2066c0f1814f016d078e02980610f0e2d3c37887030df619fc0f1419b83c2014c0308787169e1bc438186fb0cfe) (ReplayFast.packedGroup 6 0x30c0e881d481a70afc4c880d301b9074648a81d10d71037648a80dd00561ae2336c91514e60792029c87100a6174a30ec1410c391616017850e80bf170c02f4219807e219a02fc03f10a62044398888f0f5a086402f8da10ed216743c884930952125c410886f10ba1ae202fc50709ea13ec01f845d0b3a1bc43818b3f00be09640508af08433214c01f87310d2204cc2c288210be208644284585807e12a42ce88690de2161c2c285a30b4a23845788461014219b210cc13b0f22214c0e1821911021d4a447c1410a121a42440c9ed108e125c1f681de84331eb401f859d0df619fc3a980a304da27b42c38219108d21be024835706ce0e0242ec17b08a20cf2348c6910a5f09c4128c0a30ea508e626288ee83fb05fc2d984b90a5e07f411c823f1362094242dccc710ab143c205483b8ea60a6442d831510aa20ec423891b01620a9c351483b9076217455f483b90b61d4c05886a302f20a6442a827d1076217c42988b30ee603d44be87ad12ce125c47a8209043e066442884c70c8920ee42d829910be214c41d831504ba22844378871052121be3a9885b17961a8a42fc85d05321d4c42d8855062a2afc05886a310be0a9c423485f90b61d4c55f80b10d4602bc3b980f5053219145c182eb1a1e0c6c428868d09f6314c2f8485b90be216c429485f90be1fd242dc7f5131621bc42d885090f726544ee807090b7126442d486f84ba157443787ad0a0619146a288d7108e2014100843f174202c435c486f830e045a432c5090b99217e14e82d510a9216e3a9864507da0f541ff882290af05741aa844908e1215646f885d06c21ae241fc40d0ee520ee42e8cb8904b126456c42a3897a2092010c021003e09c2113c14116d900e611380390325079e11488f48227095437786fb03f621cc33f82a306320c6c43a888d013e079c08986ab003a184241cc3db00e120de28189f4906b2fbc48548338b4e2b4a1d5c46d075615ca3d1c2970f4520be26a82b29057109410545698b2e15a2412c44f0a8e05fc2454817884e08d440b424d849a2c6a411c4c7049626f240dc3e9084d205e29d8070902b050c1a584649027270c085833481832654085834e817f02fc06086ce8033128c00c859c8d37128c49a80199b1e1bec37886e50ca2238400c456b93860cb200cc4ff026e086c0c984690ad601ec00c836d86da1a6a3fec155053205fc25e824103311fe61778afa8fd7109c1f3471385be22ea231c71308c51fa6279870712e5133e1b384ce8fcf165c60b47d586ce2742276c4ed12e11f46440859c8f83042c03846c789f613cc38385c50afe16143a086c718891ef62848c068f730b0408483308f4f24ec19647a392760af45bf479f8b761806181845a8b1b131c300445b884e17a204dc03f1476116c12c858d013609b23c3c5a10dab282451f44ed8e3e1b5208dc4490a8e2f5c4a385110b7a13b408d8bee8f0711241aa83ff105206944eb89b3128e05a23b4c7450ea50ff61fe842a8e8b1d141f783ed030e2d3c3b489fd126a124c3bf881d0f060fbc49a849308920fb41ff88a717ae2b7a3c1c9fd103a24d424984490f6e103444580a30d0e1c2c33f8c2504e21e7409488908eff0d9c6aa47698c8a1c9c0d28d270f8d1d961aa89470e9310241ff81d48e8b2d3c39289b507da1c9c49a868503be3252393c64510a2077e1b381df07cd1c961f6857f007e165c3e38645108e0d9c1f381df10a213ec20685c50ee61c2c383887309e6363c45481290f5a2c8c3fa4713887a1c3e12e85948deb140c3788703174e369a030c06116ad017e030805e8cbf018432f46f380c2215a36dc0611a4103e603080f88dab01844cf46d180c22f3a367c06110dd1b360308b308d63018467e46ab80c22a72070c06101c11a9e0308a28845b0184116466f80c219ba34ec06119511a5e0308bdc85f7018417d461380c2184a347c061173d08ae030822a8d07018441a466d80c22df2333c061167118e603086388c8f0184526463f80c222f2306c0610c19185603086148c630184336462f80c21ac230dc0610c350ade03082b68c2f0184318406d80c201b2304c0610c5d181e03086aa8c0b018430b42fd80c20bf22d9c17f11550ef61f687348777042c4ca43b782a60e421c7c5b10b660e3c5a0841100190e3e2d985b10822002a1c6c7e90717003400588e8870b031c0594169801a05a21bdc991066909d6213820a84b70574466423587ae042c01142018532052c0bc8b83132a270c025819683c70f540f0c4bb06ce0dea0cdc25d097205744bc898102fe0c840cc406b86ce25844e88c6080d312ec4c64067897615344c6406183c6066c03083f1093220cc4158597071e0782030c605105e066c1de83b7040220cc270882b00c21ee41c780670afe166412e863f00d2312c41240698b52112442a40678336080441984e110560e3c2ce819b040220cc270882b00c21ee43f3838d07160e14035806900ce0ef41db86ef0dee2214319825b155e09d45358565153608942778783046a057446c881484b7181441783bd076e13ec2518564840318142cb825b19c220ba0efc4bb0775066e100882503be124c1c784ab0952125c4158783102a0f540cd85470c0d066e1ea819b0c0f08e42bd419b87aa066c2a785f907060fd463045f9809601c21ddc3d508460d9c4b08c6106f5)) (q (ReplayFast.packedGroup 6 0x18d43ca886b0e161c1c33f88ad10ea04a428087a9048e0c54469829b0e6e06641f6817d11b918d63d685a10f52091c18a85c70e0e22b428088d305361cdc1f68bb711b914063ba87450e6d0e7e12389150c2908ae32b87ad007e3052052c6570f5a25d43d580a5186a1e92040c7870a7a295c0738080814b195c3d6803f119225d43d586f10e060e7c05240818c6a159c2b281eb010208aa1cfc7ab04c623cc3ca40a58f4200fc3d688c90dde221405288410a7a14040b8839f08f5140629e87a1007e091c46486f70c661bc438186fb0cfe1bbc45a80a5062a1e6438e829505361dd447585010e4a1d5c60d880318f21e5420982c1189923ae2d0803f10d618d23d0c247095e126c3ba817f0f412326123859d13fa2324251877502fe1e943d0c29b06a60a521cfc43d0b2902961c787ab014a1dd44fe8c790e3a1e64052877513fa1bec33f87ab0de21c0c3ca85bf0b7a1e841cf87250eae1e542df85bd08261e82052c591048e00fc14d80a50e6e25fc14a8795093614f4294817113761bbc37d8757110a19fc0518da908f502963d58247053602944bf4667985e1c9232bc6570f52199c2d785bb0f561e5447580870ee923ae3338591048e0c1c14d89150d432e643504667922a199a392cb3f16be13c430346a19386236a333c24707e20c1c22d46578cce195a338c93b0af1195e12386710f42195c3d586a10f4a23ac01f858f0b760e4c3ca849303991a8632b87ab048e17dc392893f09b2163c3ca89430eea12ac35046718bee16dc3384725892e195c3d588eb0b761c92475c247060e24542fb845a8e4b1e54350c03f0399199e12385f714c5195e12385f70b5e36144758549085210443d0460f9576199a276c5bb124507b60fb81ed0631091e39287a50e6e13b41f7879d07da00fc206840b0eae1eac2f887a9048e077a0fac43f092e0fbc01f859d073a1bbc37d81450266221433f809f0c1e1a8432b836508f211f40fa81748e4b1cdc4d3826307da1c921d3c09f0a82095c5a5402184d62db459b825704b200841d349a78e6e25a427687ab07de0fb43ce8795134e1e944d5c35507ca02746ba49a78f3a00fc3cc871d0cbe1ea463c89a18b3a267e24b81de89db1cdc27683ef0f39263e3ce898587de1cda276c97509d9260e0c1845110b925d639b896987da102a42ec4bb06791e5e25f885c8d33113411c44ed8f2e1cdc3c9825d0f5613b414c893112d20fb46a287a50d3202c413e86a302f235c43d685970be2356c3d4469984ba351455f812907ca0ffc1a38c611226166434c49698f2613b4498873705ca25161f6840c92630a6446f890b19e113b63cb87ab0e6e1e4c3ba89450eae0fb427687951262169c21383e706ce309c5a744ed87da1dd412e84ec928b1dd439b8793005a24c63d587ad125f359c3a244ed89da1c961ff8aa508121e82276c3ed0f4a13b40ef83670f520f9c2f884270e4913b625580f507da1e6438e8599169e17c43e886fb0de21ea417588730e0613b43d689298b76138422d492389c20dca48ac3ed0e6d10ae1b3842b07cd244e2278bf8910f221c1f2490b81621aba477c9fd0ed2214a472c4c50341236e1f888da91bb126446dc7c1066523664ca832304992336195832d085a1f02462c4c51912339c1ff889515d9230617f8263058627aa45ec91315cd11de2bd857d09b611da45dc2d50ad5228e2298c510b29226e14d89951386269a0ecc241093218540ec857c844f29a43b842038a0e18fa04cc5bb061a098c15982b51ac60262070c25505e216ac2cb86ef0df607ec45a88730c26176c0f880e081931bec33f88730dde07ec60e820301922232101c5ab05e229fa04cc2031145007e0a08599109a0e7400f85990b3a1bc447086fb0cfe0504426889b044e242404c8cae914717b41ee85b703810fe6205884e802f005c1fc884e838f0a7c5c240178556005c206876e832b0fbc3a7411586d21faa00bc74f007e202439680a301ea228c3c688bb032a1bec37888730cfe188c381831f013e09c413681150b0e171c61681c7002d06562ce83ef103a0d9c1c08cc3137e065441448bb91461e34063874f04d2091c42188bb10da1c1c1f7881d07fe0d541f284090b9a2254277894491771d3c123884311461e3405180c704d209c409488bb093e20741ff823915da112c20488949177028c136858704e2045404f872d1012091c07a803f0b3a23d443486fb038e188c00bc0170c15228e3a780a3114622ce5a784a10de22bc438189249147061c451874f007e22cc43086f10b3a124c3bf8c689167028c0c388a304e204a441488ab87de2072453c13f0d9d228e3c6803f1086303c05e48a190ea1fe409786110d06224610e820d0c090e062498805181e322c42e836711220cf44c6820500e2012c1c08357001d224622787d506ce2734416488f87aa15ca2b0c73b0e661584682488191020af46b4488195ca1f2243fc73d053a1cd2437c15f13fd216e224846e904302c437e873d17621cd23fdc87f11151afe058839083a319940e84691915a222a336c02f1a35187642d802f198d15ae14d83d9018215aa30ac29b0496185424c832c8c2b126406041d78c2a1afa0e8c6d302c20d8206ec5090c39034e14d817f177d01de15f807701a60ecc3fd81d481a7034c15f89910cd9034e17f80dd057e0ac40eb80d281bb) (ReplayFast.packedGroup 6 0x3ac14045a5884e08d2258c509008d0ade2cc8988820b0adc32781048753102465a424582ce1ae20f7c245057e0cc20e5c499125507262818adc82a3054402341ad8e8612c43a74189801a002c1a140f187e216e421285a480af224c023404388a20d12009c21710e60c7c0788b1d0632194433f8963026a00040c4803305f9000600082170f762c7418c8a83026a07bc00987090cf62d52009c031026a19ac0e481cb00260ea427c80570c5618a439f87f715b62cfc3064001963a085c3dd831f01e200c43028627026a185c331800107d2010a000c001002a004c138867b10da19ac38388f30359205610d8d068f6f0564023456591ae1d0a222c391072e10620d5c1ab0ac906a622281a88dd30d7c5b8435386a625fa368c5b302fe0d4c4a8461b8632087430d8b3f0da21732048c3ed08160fbc3db83ed0d761ec404887c707e2180c2db85b908121ba2048c7c507de1edc1f685d501221efc1aa83ff07ca103420486870dd21c1c22588ad0e8a1ddc43780b281231f142d085970baa1aec3d883ef0f6e0fb440a8887087e02443e1849907aa24ec4fa84ef0eae15e43bb85390e8a1bbc44288b508f230242eb40918b420242443c3ed07de1edc40a87c50b42165c0ef86790f851aee1f686bb081a1d6240ac49710291aee44387c70f8a0fb41ff84090d0e1ba4385870710e622b451c87450f5e1ddc13185bd0d76200c3df48878f8a0fbc3db83ed084e0f9c48b8599081a1d6407a83ff08121ba41d087c30be2126c3df88f5192e112c601886f16b920560ef84a30f851aee3e285a10b2e0fbc3db83ed0f6603d42f887c307aa077c26384971826167447a87d109de13d428386ef0de2082417a88b50e0615dc59f85390c621aec2eb47ad82fe271a05bc449016d1eae38f863e8f53091402347a7857e011a316c5a10e0e171202cc0590c5a18ba3d2cc55008d1e864e082948f3b1a5430241e187aa11a4484834703c11e6e4b7804686c3061c46f83608f330b6402343eb87d61cca38ec76b0e3a1dc42d389730f2b1a44383471d8e3a1daa3c9ca7505b21d64581804686c334041b086d28eeb2f1c61c471d830e1c743ac8bb11a022dea38ec73311161bec33f8b03008e0b6438e473787d21d8a38ec3ed0ad51b865b38be480f716d403d46af81462c420b7c263115d031615f82d90fb901ee13182ff02de01ec4f380c4883b0fa421f859909520dac61886ef0df61bc444288730cfe238401a8c3d083a23d43e8821d07de0da4175873f0e6a0f9c21386af0ea61ce4323814119c51abe14c825d17062e944e5441d895220521e5c41d079507de0fb8ce88cb707cc0ba46578a9a29421dfc13f04d5024e04983be8c6b0fb43a14607829a1a621e3c3c70cb501ee14d807b05fe332a1f0c5b107c1180e21385a588b608d4370450187aa0ffc26089bc86af0d5c05883e4899f1d0427d84a30de221a44708b3c87431384301408f811e008a1cfc4270045080e255859d0df61bc443987031a56173438f8b3f04050dbe2a985ec86db1134133859484b711242388473096a14ca123c461158e10fc2a241ff8b46169430341f989321e9a08fc93b11b902960fc832c80f73604131889903fe265a023c247014a1e4c0238d7d014a1e4c08f807b023209f4194407b848e02943c9811f05aa1eac15e87950b4e01ec0238297113e02c439b86af07de0fb40c181810f3a23742cc87a90be21cac3d284ef06aa2a7a08fc0a50f26091c538897b0232242a03dc24700f624ec3d4407b8412047c3ba8047048e02943c9829704ba12bc12d87a5073e04a42678a7105aa0af43d5879509f6169c2e389930e161c1c3848295023a1944364863302e21abc47e818d00220e8403d836f06d9133e0238247014a1e4c14b811d12150e7e08f8775095e02943c98247052e2dec44f89550f5602c43ca84fb0e6e1abc2d385c70e0e304c45685cb0e89096e08f8775095e02943c98247052e26143ce835515622dec44f895510521eac05887950d5e169c54f84ef1825093646e806f10f5047e12380a50f26097414b887b014a1e4c12389850f3a0a5c124804b023e1e9412d88e4823f091c124806f014a1e4c49882d50f560af43ca85a704ba011c4c08737052e0fb446d88dd0f5a1ea4048c97316521c02023c0a50f26091c18387ad05fe1e542d5859705d6093437788b50bb214e41cf8a71126225ec4858ab1023e046428087ab0806011c3d486d510b2133c2484047932a157449d85fd008e2a9c04885788a03091c17f8c790f290e7e2d586f10e060b542e487aa849b02943c98247060e1eb44ba87ab126a26143ce839f064614044ca830704ba1c946a2824d10090e7e052879312621402052c657014a263c3d6824705fe1e54175839f0eea18d438e89fc8c6b1dd43d6803f0f521c742ce8501095618d451b87aa8e3b1bec33f86ef116a07ec12a803f0f321c7443a800711190e7e3d6824705fe1e542d582eb007e1c9436a87a911b20e7a392c17f097e226a052c737014a25a43d5422b8df61bc433f88e100410296052822b0e4a263c123831511a61ea439b84ef07da1d5e24c858c8e4b195c05285010df619fc115872513d21dd43d286f111c2263c3d484ef0c6a1c741b580208e4b1ea42778269131e13041aa88870f3518d625984ab09421e7440787a48457195c052822b0926))))) (q (q (q (q (ReplayFast.packedGroup 6 0x38439d826300121d4c0b78733192e101a0b7c2150e9e038439d840b009a03ec0b788f50412089410f8735008e056420b8bf482df08543a7816f1a450856004875301c21cec18685af0451044608087f90d06085430240e1852601a439c825500121d4c2d7840b009a1c5c39f80fb01c205bc2ce88f50fa22bc437786fb0df20bac0f582ef014e028444288730cfe1b0c43a88a102221d3c114c5ef0bce100c20885490d3d04460238187081603ec00487530b5e1c5c39f82290d4e1d2c3058905088e044423d85390ac617b420d843082df05bc3a7849b095a128c4e7416f892600243a985ef02de1d2c13a84970e8623fc5e889c082df00243a985ef0b5e14741ac40e1881603ec00487530e2e1cfc39a80e11a4612cc250816f0e9d03862ce88f50fa21bec10882ef0d3901a6205804d00d21cd4070874f1a46089413e80fb11e909f60048753005a1cca070c0090ea617bc070873304fa011c292871284fb102c07d821704f903862d782e101c109f6004875311ea12cc250816f854e1d0a034c25d053201a467640ab843e128c47a4069881600243a9897d008e02ac39983ab01f6013413e80690e9e087c47a849b02de2e92034c2990bde01a41cf43ab853233aa055c29905c202ac67840698bde356c0348742873f16bc2f3825d173225fc2f4839f0a9201c45c184290d3e2e2c2ca8523110611521cfc5af0bce285c2ab437f80121cf21a9c72506a50d76125875709de242443e408f884e023c22d435994da2fd2034c3070e7a27041758069093e01341f483db06ba0e7a13ac06906d60da440d83e680d3153426c873b00d21d4413a858f0b6e16e44a1869f0e6a12cc1ac874b1036169c02685eb138221a44ec84b086b312d428f83aa84eb206c10540698b5e0fa413a404d807e165c2cc87390ea60974026874f0a9a01a43a885ef14a616a44a042a78a9a17bc52985af0976258432b85230d3d022e4ec804680d301343a785970ea61664034858f011609d627082748117166401f8739009a1d3c2e185970ea600b40348451100e077c1ab844480d316642cb8753009a1d3c2a6808b00d21d0a045c5970ea600fc39c825d0b3216a4518869f07d21022026c5970ea601343a1881b01150a2e2778503156611ca045c08b007e1ce412e85970ea60f442cb875305160c1c39e808b007e1ce412e8599005a1ccc51885a90d3e0a9c39a8225162a1022153c5970ea6166401f873904ba022c2ca85e3061a1cec175857f0b0605fc2d9874b171625cc55f8701174a07ec4b681268517165c3a9828b07ba17b42f58cbb0e7616bc2db869f08121d4401f873904ba16644c08735009a1d0c2ae85970ea60a9c1e4843b1066172c1ac8046851701343a183e905150d6637e82d102c225ea145c5970ea616642a9803f0e720974045828b0bba1652145c5e90b72067e204869e8117165c3a985990b1e022c0cf85ed090a0f9a0cfc5970ea62704175803f0e7216640458359152e1cf40cf84490e96163c1458483090212141bf85e50e6a1164112875112ba318a241c08b07cd0dfe5c58b5a86b3163c2438ba2833f0134403408b8b2e1d4c026881b0e85020e0b384b706b101362478599007e1ce42cb8753033e1cd41b3825d054e1bf402185cb0906060c248873d096e14e4112874b0106159c02686e28107010c27d83d0809b0a9c2cc803f0e72165c3a9819f0e6a1bf42e5873d06ce060c02184910a72120c25b874b09ae011c12e82250b021c0c2aa837f009a020c0458c630ea228c433445558e960d1c57b83d18ea216bc2ca437f8b2e1d4c2cc8367030612442aa8a15007e1ce412e837d00e20f441bf44d79b1e35aa247c03f06ae1ce21bfca310d3d067e1b3825d053205fc3cb84bf0f42067c5ad837f0df90a9e2cc82a70e9e128c68f8d22854f165c3a985990a9a0a9c1b38743095212cc3a585b30e690a9e2cb87530b322524247874b09561cd20b7c49310b2120c2a6836713a903862f78bd3080d032606480e0803f112438740098012102c004801f17e905362d88bf4803f0fa43a182a70e7200240b7874f029a135c38b873f0a262eec3a584971196007c30980470cda1cea153c2a700110d7607487d0829b00240a68739054f10442058bf50e8e0fa43a183571682098445f416382c6011a0a6c73500121c5c39f86270df6105434b873280131d4426b80090e6a12840ce40098ea205bc3a784d70baa0c54315874b029a0f940048ba505320a9c46f40098ea21684315874b09ae05bc3a7814d0b921c2c43983e5013a130c4a38517062a1ce4327851f0d3e0ffc20283f71aea1ccc17480090e7629f41ae82eb18990536261835506be0d6c3a1836907d20f9c211869f0dfa05345eb464f898611d41f28129013a280a315c4d70c33125c0ce416f82de135c3a885d1893606720b7c4d7093605bc39d82f10c32290a0b7c55d09ae175418a85b50ba21d2c327840b0a1e05bc31585d28c9f0b24166873911c6011a2e8c55d0ba2102a315c4dd17e917462e8874f0e6a18ac1c784d70e1a1cec131880317e918ae39a85970ea218a66b389b48ba31d3c2e8875109ae0fa429e849b0e8630cc1aa84c5008e056460f84748ba3175418a850f07c20fa43a18bf50ba22eea1f0c3e117e9189e5a784d68a43148402346178ffe1652306c21f18ba2a0c39940eb84fe) (ReplayFast.packedGroup 6 0x145e28b80468a5b27b4023452b934a011a274c1c309d1149e66380468a4b24140234523994e011a28fcc89008d14764cd80468a373084023451992ee011a28acb8d008d14165fe804689b31a0402344d79422011a258c6ad008d123e5918046890f2c24023448595b2011a241caf5008d120656a804688ff1b5c023445b9322011a229c9e5008d11164fd804688632664023442b8c92011a214c8e7008d107e46a804680bb0174023405b80b6011a119c233008d01960e18064836f06dc0234407838614ca1e8c51b008d0f1628c8046876b070c29a41b38366011a171c2e3008d08f611e804682db070c0b641bf838606fa1d5c52d008d05ae0e1816a83bb077402341e583ca011a172c1c305c90b9e0e182e685d3145402342df8a4e011a16ec525008d0b5e2958046859b0b3402342c5858a011a0a4c149008d053e0a7804682c30584023416582ca011a120c241008d090e121804685a30b5c02342cb8596011a15fc2dd008d0ab6168804682b3070c174415585fe2efc15e80a4807b00f45474123824605641568155109e1d3c0ac8123078a1dbc18a801701ea1f0c12f829912fe06c457a82eb10a2011c0fe85a1137235ba156c0d30fe106c6186897e82b305643a741958a1633640ff415982aa213c0ac8805033a06520d1cb951269065609181950f86005c3f883ed10a216ec1f88600832b05644028155109e1664091859d0de21c0c0d182c5008e26e42e6415982460f143b7815904be065407a83aa82b305543e18017076a011c469815902461f0c00b87f1057e0fb415082ad03ba06c414d82ff04c60b7c46643b5878a1dbc3e180a302460f442c98253076a2bc4249893c87a31f0c00b87f107da0f4416f885087a3055442783c50ede1cb440480a30b320f442ce8af1182a1bec378825904ae142c27c867f0e0609c459f88a687a3005c3f88155109e0f143b780a30926127c40e829b0d0e1c2c33f827102522f0443d41958246097c0ca83ab8fe20af44bc4195832a34c448d419582ba166434c881d093e06543e841d39222011a0cac2eb0246097c14c86c482ab05541d58195024505560918155032b01ec3f841558246005c3e182c902a9048e15583d1024609940ca800f0fa62072091c1230536074c4bf8725082d074e09183d10e9e0f143b78195103a107c3e180a3080e2bb40e9441f832a207409183d1030e2a0408b8d45109e011c42181d3137233e21e8c74f07a222aa20bc19510390f4604e87db07a209743e1840b1aea213a203cd970fb50f4609182df10a21f6c3a783c50ede102c42786870e1619fc5b387c3040234c21e5c15d15fd081e103855686b3201446b42df85360c1c35041d38536322c402872512fd048e15587f10246005c3e181a38532055646f8d3106b1048e3f880170f860a643f880170f860f143b787db0e9e03d41e882df02aa213c2d3825d157e02c469881790246049c0d181d30332124c5ce80f512e21f4434585830fb1048e00b87c304ba048c226804305d616641e543e188a628321e8c3c508160b921e5c8050fa10f164a2874e8757005c14c87c2873f1f0c00b87f086b32e6c143434f871e2342180c1b1008d0b6601f84971b45076e0ed8046854f01a43a841758d2a19641b2817508fd0a4e048873884fb0d5c3604275904a011a114c3d5098215f20dac5190a5a20b20d4cbfb008d05be5768368829b1c0c333410d85be011a070c21b162d01a60da81a90e960d54034874f09820432034c04d00d21cf4070814d008e09d40d4874b0e6a348c0b78739082a08a439d826305fe2f0a0b7c29702dd09d6691873505aa0b0c39c873b045324344b142158baa10aa0d4c14d008e038439a813700d206d439e840b17ea100c2d882150352144c26d874f16ee086c3a98be10855085639a84ab009a0b5416187390e76243443a41a997ea16c4201840b1242174c3a985fd0e9e2f8c215414d836a01a439e82d9042a1d2c0d4874f0bfa14940a685d2842b0d546778bf48353038469180690e7a06a439c82d9009a115c4f9859d0df619fc43a873b05fe08a20d4c2d9035106d60978742835713fc51541a995020a5c3328ba482df31dc540412f87d2102a086c94717e90386034873d00f61cec07082d505b21ce4023810d0e962c0c43086f1009a167424b84a90ac90436034873d053604343a7824b09860c045fa89ad0df90436034873d00f61cec07082d50e72095416d873305b2011c14d804d08161c5c39f816f0df604bc33f875304d60c1c094841117061bf437484030d3d0386034873d00f61cec14d804d08161c5c39f83c50ea6043439c80e10e960f842fe874f02de06a40238415025e1cca0d4c1590a5608f45dc81dd17ea06d437e416f85360fa44d483530e8504be12a85ab0dde1bec37b88ad03f622d433f863301ca07c4368887504da14f424d81a9003a04bc05083cb0d9e14140d5410d830e208454040e1881601a439e829b078a03843a7824b005e0cb41a789950112286c58d880681c301a439e807b0e760a6c1e287530816105402687410df619fc5818047047a1bbc45a853f083e07ec251825505361c5c39f873310ea1a9c578800700e60bac086832a80f70b0c03d4069809a00243a980690e72038439d830d042a1d3c0b7874b0e82128c37d86f10cfe23845098047059a08a64fd8bf482df)) (q (ReplayFast.packedGroup 6 0x99c228834c8227222c37d867f12c6353443a876b0252044c3b781198a42255a089c88b0df619fc6a6876b12c612c44398a910ee6190c1d240c98f2e24e2021c03b019101061f78762807716ac1788112802304640c8804100760984228801111161bc4381875d0086091c4578770848f222c37887030df621cc51a82eb0e662b0c27680778d0e1dca021c75b00860a0c3b882f110d61dcc284818306ea1daa020c03b04c211440a7818307c2049c0d98277187500ee0088247007609ec03b848d11161bbc45a875d0eb617bc3b982f10b56010439b427b8b8614dc61d42478ee200ec123827783621d6a123c0d90da500ee3ae82a90022046444586f10e06238437d865105321d5410b803b048e1dc412e82850e6604a46798763034a1dac255895a848f0a643aa821711161bec439824705d609da123c2a905321d54021825f050a04a41234277863a1ccc07f840a848f0a643aa80431712195c10b888b0df619443998cf30ec6102c1fe8936831703fc39940438eb60a0c17582f111fe1dca01dc0110eba0a0c175803b059223fc3ad82f10ee500ee08c875d00220a0c39982eb04ee222c37887030df621cc3b882e5158613b43b9892d11f613bc4ab876a802304643ae876f008600ec3ad827b0ee20b242da824704be0aa414282990eaa0044420816c8023087c257888b0df61944094818b0dee18cc37888e10022059c3b58d0b09fe310c0d58019094a2b2409683c708d1091e3b78043048e09ee44581fd0eaa199437a4247848e1dc201dc03b0321091e1308451071e1652021c1190086064614c875480871d743b78119048e0b1406c819101b2097c13d82a900860d360d98a0e848f1d7401d875a832314d4369406d8b2e14fa020c5970bb6106c49b403b844a12bc44586f70c661bc447086fb0ca221cc38c896b0632297c17882ef0e661eec55d86b10d5601b430486610cb21b743598191008200ec3b183a3034a15143b5838909a60d34123411991161bc4381811903a2089c200c2c5052323cc3ad41b198f2222a08cc1b10eaa1d7414182eb04ba046414a4283842e19a208cc25d0eba06c43aa82910ede046410b888b0df619440b8818305520a0414182e50252062c25584b30ed62a144078762855302c43518ba4852304643ad821711161bec3288873095e07f453b8a350ee21dcc175825d0b5e0a540b8818303160a445cb4119842e222c37d865104be0aa45f3827f0e6602c409486a3008633cc08c876310ba1dbc0fe8cc90ee10aa612f821711161bec43982c90ee228d4175829502e2060c0fe876f055212ac259876b0ec6112404186d28553097c44586fb0ca21bc46c5818b0ed604a422484b508e20f8c14141fd895e1bd20d8c3610cd60b243b8825f08c6160c3b784bd036225fc0bf8773055230440fe8595121e2d6c3b5843d0ec604a425484008cd70d8423185830ede0b942e182a31875160e2c1876e88c70d840fe876b0cd613ec23182c50eb61e5443544638cd6170c231466b8eba0d84113821f04ba25fc17586698d223452231c36108c60b92332c493094612b43b588570ec5118e1b082c90ee2120c281825f036225fc3b982a9171e07f4383876b0d92128c23146638ee60c0c1f881bc8caf16d4164865685bb00bc16e8bb28cb70d4c3d646578bde082c2e98beb07ea3572324c2410b1918ae24c8baa8b4705940a886d2840722041b040f791161bc438183950b9230ea074c5c9124a17342d1866f04d501de16e810d071e174a02fc3ed01ee214c1018649108e017c3c884ab0e8a1bec378867f11c218ac3fa80e90f8e04ec59b827110ea142405187df00ee1dca074c20301ee214c324805f0f2218ac3fa87450de2211c07484ab052e362c13a405f8c9203dc429885f00be1f1a0d4c151035118ae07a883e81ef080c20a877301ee102a101c3ed0405146605885e30b2614620b0c16111d1080e31587c710761e4420588530e8a080c37d8873187a1fd424c86570f461f7a32bc62b0f8e20ec3c8840b10a61d1437887030406169c32488f9108d192632486448407080c2058852840718ac3e382030c9f0ab4538848f0162053c35c42038fea18ac3e3883b0f221d1437d8873081a1dcc18f821112e20bac2ae86450e4e19244b38847040629843ef82c5088a1d22101c8110e62080a11bc24b09860a6c11b88dc805300a4059462b87da1914315864989821d92315c3ed0816214c02fc3ed108e017c41f462790c2027c4308703167607fa30ec4d502162daa0ffc5c9062607fa23bc49908ee23720f4c1230f1901f601f84970b3a1bec439843f06321f440f4807d16d1150e2a1865b08f5184e2618bd688c709741d28463052204a455f45c1858a0ab43e4456595660b5c23943d1816217021a7c3d11871096e2d88564808f0d3c02341b5836a011a0f7c1ef008d07660ec8046818b031402341c38386096a305c8c5008d18063ba804680ef01dc02345ed93de011a0e8c1d1008d178e65b804680a7014c02345dd8c3a011a2d4c66d008d160e3fe804682af055c02341038206011a06cc0d9008d160648e8046847f08fc023437b86f6011a08bc117008d05a60e18168864b0c94023457f8cca011a2b2cbc7008d14de29b80468ac7275c02341bd838606f22aaccf5008d0f861f080468a6b241c02342318462011a299cce7008d) (ReplayFast.packedGroup 6 0x2d66b3888a80fb09dc03e893304ee16f42df80b481bf31e43ad40b588121d9a059c88b0de21c0c01f85970b321d643b9844901fa1c3a03ec44918dd010e3d38a9f0366099c69d882f04860772020c45b03c900ee54581d0802b01043b840119266004400a876b11161bc4381886508161dc2008c03b11161bc438180410ee21004020877111161ccc6b3877300821dc400a876b008613d427d875d126600ec44586fb10e61bbc44280110e321e6c3aa8c490eb62aec5308a5f17aa0adc1b187ea80eb074c154404380761d74020877111161bc438180150ed60044603886b02521d6c21882a90366010c3da8772808701043b8807511150106499840a8077222c3788703007617343ac803b008200543b5875d11161bc4381871f0df619fc3778885002210fc24b85990ebe13ec283862f0c621a1c074865d0ce61b6416c807d0266150a020c88b0de21c0c59f403b8ee2102c3ac8771002a004401d82cd032231242c2403b8eba1d6401d876f11161bec33f8873002a1dac00884970ebe1c643ad8d9710ea044400e8133038e184201dc7710eba222c37d88730ebe1c642d4802f0eb6010c3b9840b187627dc175818b063500560088599002a02d404e803b09de148416b876f0ee2126c02082890eb1010600a803b05ae1dc41d583c50ece13bc05a875d0552222c378870310d61d6c2df836c8077005405980df00761d64559847300821cca01dc773002a1d743af871911161bc4021870300761d6a06fc0b5013a037c3ae40b3816a027400a875d0166037e225844d05521d6444586f117d230ea059c5e301660aa412e84b1119d01061aa8040816b005405a87591566146c3ad825d050a06c411340b58eba02d43aa888b0df619fc439875f0e32037c3ad873310ea04e40958a5f14c2183a06fc7190eba004405a875511161bbc37d8873110a12842cc82a101de04544b5811901be175463a843d03ee0bf4080816f0fd504563ae80b50eaa222c37d8873022a2aec39941158ede02d407782eb04c609a43ae875511161bec33f80110ebe1c64399829f1162191c3b985bb107a048415d8c1b1ac606142a883dc81df1c643af875d016a1d5444586fb10e619fc00a8a3306360c6410882230e6603bc37940b592361d6400a87b7002202d43ad81190e660fb430581148233222c3788703002a1dcc01dc5dd007502d6445891b0eb21d743af871900861dcc1f2835f15de325c64885b918361b4a054c147000b001405440159266102c3b880150eb2004444581130ede023e05a86f10e061dcc07e84e10fd60da41ea808f0a01044e2cc849b1b4d03f62c7859f0b7216dc2e38c910ece13bc23980c982ce0eda05ac6f10e06102c01dc6870ee100564998269002a1dbc20581590eba222c37d867f10e61d7c38c80c900760c64175873314ce03f4355864705da02d2064c269002a1dbc20581590eba222c37d867f10e61d7c38c831b0ff603244488a670e65032617582ef05ea02d63ad877309c206f201dc75d08161dc444586f10e061bec439875f0e320c5c01d80ef0e6500ee106861a802b00443ae888b0df621cc2cc849b1b4e1dc4306840a802300443ac8015007602d409a81410eaa1dac25c8449127a1b4a05ac75911161bec33f826b04a605ac44586fb0cfe09ac2c386f10e062d0c2e3876b09de140c224876f096a2fc44ab403b80221d6444586fb0cfe00ec43a875b016a1dc413d8191081630e40ab850e816b00443ac888b0df619fc01d8d9f0de100ee094803b016a1dac4148119129502d60648773007602d4008875911161bc438184570946194c3b781130ee221ac0c9875a822716bc16e40c9807602d43ae80110eb2222c37887030ebe1c64021875b125a1dc4064827b0ed6128c3b740b5892604a4277845d10b61daa01dc0b50eaa04a401d8593048e1dc4089876b033a046c3b989430edd091e01d8591016a1d543ae80110eb2222c37d867f10e61d7c38c85250ed6098c3ad80430ee60b743b7840b022228ec0e3c09f0e6506461a787a4807702d43aa81290eba00443ac888b0ebe1c640c8876f02321dac39981930eb600ec3b989430b1e0b7463c877083271d7c38c876f0e66222c378827b0c4e1dc20c8c0b50eaa04a4089876b023605ae3b885e11871046e44b888a8227222c3788703089212e419285250a6624f428f84ef0ee21d9c2e3886b0b3e185c3ad40b5825200443ac81870ca620a43b183ef0eba04a40088759030e194c41487630892005405a40c980221d642ee8157187102d60c3865311161bdc31986fb10e61c6436985e309de14843b78225146625ac4db85ac802b1d74008875911161bec328867f10e61d7c38c810f08a203243aa81130eb6099c08d876f095e089405a834d026a309444e8c3d002a064a05ac75d01921d5408d876f044a12bc08780110eb2222c37d86510cfe21cc3af87190252064c0b58c25113a30f400ac01504b202d431d416b825203243aa811b0ede12bc3ae80110eb2044c3ad81510ed6293c44586f10e0623846b0877082371d74008875901921d54089875b11161bc438186fb0cfe0644094811b04f62d543b8411b83221d74008875901921d54089875b04ce11440b584b502360e4c69e816883231d74008875901921d54089875b03220a0c1758183038d06463ae80110eb203243aa81130eb6))) (q (q (ReplayFast.packedGroup 6 0x45601487050fd5042624980b30f1206941aa83ff022607a44a3810188121e1207ec7eb005103de366850b1829015e1de805701df102c3c74057877a015c2cb80290fd61c14039c78107de1cd202bc2a1062a00b406385c305ca1c6c02b827904e60aa439a83ef01ea1e0406f87890be207a40ef84970fa223d417582ef05da08b414a8073030201c206fc35507fe06a202bc40907fe23cc3c28707115a167424980df0f02212425684a9089e07a402b878881bf2bb43c485f1092e077c0f4402d80220b4c3bd8d0305c21e3c2d3802d0052165c1788ce10bb610342e4842f111100b60168010817712641ea83831276078c58384770af626541028d7c816b01c40c087a08167128c0f484a9133e1e0204cc82b0051023e094818c80bf0b440084029931600a201dc29b0cb500a6205864500761d4c02f81e900521f1c4298791011e211c262840d0022028c04c87f505360d4c24d89a915e21bec37885870cfe1c0c1aa85c713be09c204cc0110ea6023c42380290f8e026441481130c1502660948d190f6d023e01487c710221cc432f4089881a004203ec2550b4e072201dc03b0ea601ee4a2801080ef21840a6403b807600a43e3803f095e167437d867f00ee211c09d852e80ef00a43e3803f095e167437d867f10221cc45af865110e601dc429807d0fea28cc4b5807b05d61a3c52f81f30fbe2e4c166844480fb00a43e3803f095e167437d867f00fa0944612407d80ee214c023898b07b101ee03b885300521f1c01f84af0b3a1bec33f88110e622d7c3288873199e28cc4b582eb0d1e297c0f987df1726098c16689e7081e075203bc0290f8e204439887690df61bc433f87030cce00ea014c83b0f2201dc42987690df621cc03d80290fea1d4c02f88a910a100a603b88530ea6017c428883b0f221da4378870300520a5c3278ae70fbe0af44aa89a3048901ee008883b0f2201dc429876900521d4c02f885103fa14aa03bc9690ea5010e1ff838a8053211c021807710761e443a9805f0052214203bc64f0fe9014e08480108087211c41d87910ea6017c42880290ea6017c428883b0f22010c42988ef09f61bec37888730e0622a443580110fbe141406c88e880871d4c02f8315021a2154029403b90a2017c3a94029826e12ac27f821b1b1e301c372856700521674477803f0f8e09742f08918805313fc09b86fb0de219444708cf7159213dc09686df02ed00566a680448023004401d8754802300543ac80430ede00a400883150e3a0a74101403b80ee1dcc00a875900861dbc014876b11161bec3288011052e2a5c0b88cf7007501de00a8759002201f400a875900861dbc014876b11161bc4381801109fe01dc16a892d0ee101de014876b00861dbc27f80150eb2128c44586f70c661bc447086fb0ca201dc3aa8cf70d362f8c07081ab149205c429c83c9087a12441b38762802b0054014807b0ca61d543b580430d8e1dba03dc0430ede0044014871d0eb60bfc021876f002200a438e875b0ed6222c37888e101a6098c14d807b176a0a5411e87a702fa0264466408789321f040f74043811e02cc043875b00220bfc222826300861dcc04485a113ce03dc3b340b3811e0224043875b00521dac44586f10e061bec33f801116861d6403b82ff052e25ec538811d005605b2047c0870eb6010c3b980290ed6222c378870300220b0c3d388fb0ee1021e014876b11161bec33f8011062a021c3b88793011300443b885fd0112174c2898c3a81131dc42d88c3a80ef01dc008408791161bec33f86f10e0600a43b580430ee602043ac801111f601f6545807c810321d4435845d033901f614b81d080870044183807d00521dac0218755095600442fb888b0dde22141b985e7087e14e4040859908f62a643ac408180521dac44586ef110a00442fb83730bce14e415b836313ee28143b380bb07a6093c02187550de2238437d867f0ca6292c47684ef068e10442be877109962b5c43a837d0eb602240f7407d8b5e1dc42dd8276808700442fb804301021d8c4fb8a0500fa1d9a040c3070021010e1f5804280fb131c63083cf124e17e41c14077853a0d82021c42700860044183802911161bec33f853b0f16236c2dd829b052e1d6c3ac865310e9010e49d801080831fac40b8368805301040148c390ee1010602080290ee2222c37d867f002201dc3b181a70eaa010c3ac896311821d6a03bc0290ee20fac205404380220a5c16a8a81134634ca020c01108b600a43b882d7002230ec22585e30f321364369402980521dbc04785211266004424c87a9045224e2014c08f00222ad43ac80410eaa021c014875a8083222c378870305220044047823d0f6e222c3788703016a24cc03e84ef03ba0c043e0807707e2114a014c07d09de023c05a85a3002201040088043156a1b4c01487e280fb0a8403e849b011e02cc499888b0dee18cc37788b500220c5438c80df07e21dcc2d0808081bf222c45680df0c5a1dca06fc9330f3e0042047c88b0de21c0c047886b0eb602d44998011125a198a047c88b0de21c0c37d867f0ebe1c64281876f011e1d6406f85c9124a0efc0ca40e9893218740fc40df91161bec33f81c6811f01f4499808f111502d644586f10e06004418a80b511e6220205ac88b002202d43d380de816b24cc00880b50ee60fc42e1879f05cd) (ReplayFast.packedGroup 6 0xbd409f81ca83472e3c10f88b881ef079c0d18113108500ce07a803f006623d41f783ed01e2128c24b80f68067028c1f783ed01e200cc10f884d01ef077c00b403387de03c41f6803301ea028c01f81af002e102c397880d0042077c014849701ee1f442ce81eb05ea1bec116862316e906be1f680f50146076c01081af005101e601480f503e60bd40d881eb045a01e40fa81f98e161a1a0fac0a30c4602e20f9c03f063621cc38a41e387fe005c06d81db03c507b607a8d39035e21143eb82630ba2244c1d441e3881a1024008838b01ea34e40d78845034e174422741af807e00cc251880d0e5e06ba0d3cc6f0fad036e1ff81dd01b500861f780f103c600841ff80db881a1024008838b0146036a010c3ef01e2008442281a703cf0e84021c4090085069e00b81a702362e52010c033101a1cbc3f581a306c6125c0f9884f03ce26a437786fb0de22214439867f11c20adc04f802103da157c51d86ab063d07ce1d081ef88120ffc41841e7887e125c019880d007e213c4d481e7180d078e1f780f1007e13bc1ff81dd03c600cc40685150fd6068c427880506c6301c21f89a903cf04ec09981450dde1bec44288730cfe0adc23e809f03da15020f1c3ef01e20ffc0ee84ef007e21140d184090b9a0e2c38383a1115a20142ce41dd87560f141c541db82ae102a053c4590051028605380a10d9d029614b80a51af907561ca839283a31664250821711e9072e5c8889083930b2c00841c7858e0042033c06700510706251803f0616167202ccb3f0e3e0c4c02c41bd915223d4346870318c506e618680288363175449741af83ce21e437d867f10e61b6c04f8a3b04e1063e1f6800882431384014410f87fe0d541ea84c1197e251c0874033807e09a418a83ed07de03c409084fb073e26841f6831504d2048427d839f00663682090c3ed007e063c00b8879023a1bec2c3867f0241063e0c783ef03be03c20c7c03f092e219a019c13b07de03c4019845f031e1c6c0fa81de831f00fc22e859d0de21c0c27783ef01e2050432484e10d0e00a2019c03f0672133c40481df07aa253c24b839d0b3a04ec37786f10efa22144708241098e0cec480833e806300c4019818e835703d404441a7807e15742ce85291916068e21389368127024c2b94195932a0c841ed857c83270a5c24c85fe83231c1c68b418d878600420c5c3c50bc506162a78839039505ee413864d109d05de375895682eb03c43a1416f8a2231c20b6c98304f9055e1f68068829b098c69e412d880a0042095c3ed0e9503a615e80e8822f107c11e81c103b503c61f6814d12d2207c1ff840d18e2004409587e501e200a408b8293014635d43438be90f9e1c2c37885bd0cfe09b4129812c822f05341f683ff18e2045c225812b0fca03c40148969103e1a1c38388ad0e8a1e0414e815d0796184c1f1881d08e2000c25c411782ae04ac3f280f100520fb42068011029a0ffc6388969103e05b434389130e161c1c33f88ad0dc21d141498781053a272c1e8814b022d05b640c8969103e04ac3f280f10052165c1f6840d00220da455483e7083610dc21a816b0526000c14b881d04ea24ec47d83330e020bac597416b8146068a0abc59104a6164c4b4881f02561f94078802907da1a1c385867f02421c3c149412b87da05341ff8c71025600a421387eb0b6e0da4227836f051e1652095c3ed12d2207c0a683ff18e2103400881570d0e1c1c456812a82af055c01486870e1621cc51c87cf04c62a920abc4270fd616dc64b8369051e0dba0a6c3ed081104e614d887a825b200c095c5d50e8a24d43c08aa90546322a090c11b04d9045e0bd88a281e30fbc1f683f101e21fac1b4811707fe102463841178b6e154c2fa40f187da109c09080f10b6e0f9c087c4090311000e1348003021e045a001c26907de0fb40018117825600a2001c49b0b32170c2ea85a10a7a04b41568503102a2c942e381170442083c3808003088e221445a847914ae28fc1b280e70f3904b653880b1068604b421a83e6821f0a4c087849b0b320fbc1f68629022f14f42d081170a062c9457085c70442083c3808885116a05d452b8a3f0d6a1af407383cd070e1082096c25d052e05541e8412b85260fb43f5836902420d5c2048643068504861f88602823b128c33c411b8146022205bc4b706ce212c05b41198f521e9c04387b903723652084c427005103de34b86fb169d02ee64a878109521e2205ac49709421e22057ccb5095231c2036c7c10872152a02bc1170eed01060578010805b01cc016877b05aa1e3c02081e9055a0af43bc8ae70e0222d414b825d06ae015c39a83ed0d6e0dac0f4871b021e01b401483f10b4a02d2036c49b0b322b9c38088b5110a140c45e806d0a7a2c9417c81750442181202bc93708361adc2e58183005235f42cb8722808300b43bd829700e6015c0208acd035d010602b825d00e612ec02080290b2e00b43bd82bd0ef20b543c785a7055a1e2447d8701116a274c1e8889f06ae05b202bc3bd00e60104014802d0ef60b543c782ad00ae2b043c4405786aa130405d4041805a0ef43bd85f7084e0e84020820b0812315a016c07300ae1de4164878f058a00b438d877d0e6a0fb407a810902321bec37888730e0625c4274831f16922cfc0f4821d05d6077c2cc80f7125200a208cc9350b3a)) (q (ReplayFast.packedGroup 6 0x120c24a884f098e1bfc0fac14b1a19073e2cb859d0df621cc3a881c70fba0bc45498088838f01040c3825f038e33ec14041a78b2e01b43e8817b0ea203fc04440cb908a128c24b84a90702207c60281de80db0bac06d403d8932102c05d836107aa10241ff80cb127620c427284e300da008c01e870f0f89032e24c80bb07aa19c201ec08908161d44065843f0f1e04dc25580bb0866069c2cb839b09322c3405186750cfa19ec44286210c3e00f41f7893b0af214e427284e703ea2b3c3ee826305fe2bf20d3c499045a19c2065c40b08120ffc41880cb0242080c16940cb881602ec20483ff1062151c06587f309320b741a940cb8816165c04480cb0f1e02cc10b88f502f703d43a840cb881610241ff82a3106102ee205855d09de09cc1ff80550e5e20340bd8515108a02ec06587f301120dfc07a81df0b2e125c603859d0fa223d409881430df60bcc17a821d038a192c30280cf01a2025c30840cb81120ffc02a8515081615740bd8845076620c426d80bb060e1e3c09b84ab09de009c3e28751161a19ec43b81e0817701541b040af87de1d4202ac3ff04e60ecc27785a10b8a1c1c456893500aa02bc06585110175032e63884b30f0902be1d983ff04e613bc2d085c50e0e22b449a8055019602a46a482a3015d05be054837e81972aa424f816e80ab022413984ef0b42171438388ad126a1c2c43983ff0766043c02a81df092e32d43f684df09ba0dfc51c81a6816b0b6c3bd4055821e0f54044827309de16842e28707115a24d424986c90e1618dc33f8701116a0ffc2cb83b30816157424c8027137a208c60682090f5208ec05a89c9076a1f040e78c4708ce09c42688023019601542c5841b07e61aa2139c3ff04e615bc2b682e907aa04844de427382420ecc168820b04060c82132c7c104ca09ca174c12107660ba4288830f06360c86084827d048e0e3218dc30f07ea0fdc014430f84ea08a2174c3ff07660c3c174818901f90c3e20583b3061e0ed213ac36901f909ce24c843706361f02027c10904f9009e1a1804f052e009a027c3d509320f02013c3d5093215c402780230642009c044404f821e0ffc1a1830707aa0ecc02782e918c2002c0c48c4106f9013e20583510769009e0138357021e0ecc1a1840b086e09d41da806509be13741ea84990c5624ec2bd804f04e61652027c49907aa24ec19983e506f202544ca4027869e0d0c277840b009e0d840398027155227d21b0c40b06a5013e027835381521d42027ca41183d009e24c829d0496130c0ae8d7f004e013a1a7c34f06a3137426f870e869f0ffc1a183b30816002c0c4800d068a0d341da84b509110d0e26d840b07660d0c1da83ff021e02a434f434386860d3615681928687136c1d9833b87fe0e32161c05305860cd2192c26500e10c1e26383d50932231a0d0c121061202641834029824200a2027c57b03420f6c0274199897a05fc0cc43218932091c19988dd086e0c6e122827c86231b2c3a5430f8242137c26d82d0860b082c1018cb485232654182832107b60a442bd430d848e0a22185c2c303250c262c7820b04060c1e0c48488860717f4097887104520bf6123828285f31cd439c89630e7504be097840b08060852163c5fd166e13bc5558045058e2c02097c40b025e18d2176c4bb16c10b9e37288ad13510b962518d0a85c7005c04842e188161fca16ec4bb111d0b6e0c382db0fda1cf405484b70efd0b6e6bc873d027602a40ef87f108160bdc3f9407f895601fc49a42cd940e1c020dac1fd03720a0a0d9c1c9036606d406182b885930b341648b030f910b660e481b9145d0b4e13c82d1821200a2103c029040e0a220acc2e90bd9020637d86f10cfe1c0c04040c7818e0562167c0c705c90afe063841880cb031c0324063818e018a008c2bf00210b36171801080bb017400840d781ae0042056c0ad0021041e08380108597105400842c9859e0042160c2c100210b1e16d801085870b4c00842bb88260042061c0c30021035606a8010854b175428742a18baa10b2148c5d50ab50a3e2ea85588053179401442898bd200a2141c5e7005109f62f5802884f70fc401442798aa600a213bc30f00510996184802884a30c44014424f860600a2123c307005109162a88028845b152401442298a9a00a2113c5f7005108862ef8028841f17bc014420d8be600a2105c5b90051080e2db802883fb16ec01441f984ca274a0fac0350c710656191819483e7166c36a41ed89821e0a0f5c4ab1aa5079e2cc8d6c816712ac05940e1894e03820f1c5a10bb1072e14c8a1a82ab0a5c0aa41b584ce1602041c449010506c6125875683370a6c0cd41af81620a920c5c44b031505ee22b817a822313041a840f78a4206d2078c0b11795036e12e8980816f1e644a640a987de03c204fc255002e21cc33f811104da09ac31e8655003a02a203cc01700d100ce308889080431094014401787da00841f780f1021e005c06d821f07fe0d5401f8269081a10245768011112a03d447b80b680430fb404480a30066027c010802907de0fb407881db108a01e42ae85d103da078c1fd893680f31ca401481db108a06c43c480f510860f54263824100f20c7c66f868c8043027c0ed83ed0041027e4b4803310021ca407a80a3108a0fb41f780f101ee00a40fc88730cfe0c6c18f8271013e) (ReplayFast.packedGroup 6 0x22c0cb80f504761f441758251045a010a128c16d05061024014423b81ea000c25588090e5a06f43ed823b0422088c183824d8b4e16740c887d110d21bc417784f50e062cfc31f423b81ea000c255830711e906f60fe81b9036b0b1406c84d70d45065e12e800309561cfc38b874f009a065c2ce81910e761bec37888730e0634ac5108a5f167e1eaa045c003036a013404581fd0372006416280d909ae1bf20dac225095603d40de408b809a1cec2d3811c8053082c101838a8043094403883db01160084014419783fa06e40da82c50452135c0cb42338a7206d20d9c1b305c6056a0d9c1b3042f0e7c0e3c12102b106ce04282928323141c433416d85c20644090816c832305b40acc40902560cea045c15901160e32014c0290416080c2f682df071905b63f8873d05ea000c25584fb10cd056e2058750829f01342ce412b840608b416840d581aa01c205dc1fd02d9000e095800280f7089c25d82ed075e08ea001c1c7108a02ec2d081b3042e0a6c001826301a60bfc10e823304960932001c1b3042e1d2c0e388450176053c00187bf00f61b840ad886d032206c210ec29b05fe1e9c1308bb70f81056e03d80030f7e06cc0ad8216836702ec0e3884500061efc03d87890e9606cc4ed8b0c8367053c00187bf038e211403d80bb0f12200439480771086085c24c87a907aa0ffc34382f3137902ee05d81b30fda047e14d821d048e09ec14d87c102fa280408f40bb80f6000c3df81c7108a20043948789042e091c03b8109017501de69380770de1035618080d50561098611e84c8842f1fb40d9c0030f7e005c3a541a3807e3474667419389ba136c4c6416d84ce06ca0adc7d704aa1d2c0518af106b202a20a7c0a90e95047e084830c8183008418640038006085a015c37b0776068a009c2d5041a0292001c74b00261fb414b80130fda000c1f6849900560c8c08f88050181047e00987ed00060fb413d802b0932047c156402b80261fb400183ed093209ec53881930056056c3608789029e1a1408fc9b913e9030606d86850f11000e1f680130fda097405480c10f1204e446b823507ae000c2118823108503061f682730152097400987ed01820af43eb85a7055a05b414a86c1030608cc0c0811e8467210c4dc872a82db004c3f682eb048e26542cb82350eda05b210ec9c30439029612380a481830fb4060423186f6041c22d85fa8183004c3f680c103460dec00983bb0fd9068e196832f04661f020c9c28704fe02c413086c08183004c3f68193137205543eb886b0e0e22b405280130fda064c42180c1048e27f43c441978b2a0a0c116845481772ae414484090609004e09583ff081232d4205884500261d2c14080bb060a1654227811309c62ae416840bb80f61d2c07a812b07fe102465a840b108a004c05d85970d0e068c054870b0e0e210c1ea8873115a28e418f859d0fae082424985bd0aee138c387407b80f61d2a0adc15b02961b0205cc2510529004e0098cff01720044020828505021d2a05cc01319fe0a6455f809d05521d2c0bc80f5047e065c01b8b8305d602e4320897082c333fc14c8abf055205e4118401384ba004c065c011008214d40b0828480271d2c1f6830701961f5c162874b042e0fb412e878902da1bec37888730e0622a44b8884305d611142e4859f0b42165421584d708aa004a183c59705eb166413bc0fd06ce02a20b6c9b507de2d3c421816d1031032e3a582170f1223cc3858707015221cc45688a9169e032a04cc3ff0812003447983e10e0e35640c14013824207f411485370132004c65a421583fa09dc10a4217908a071e4b4874a8027022c038400190e628d410b86510002240c00940938126071c3f6803f0b3a12a44b087e4812725840e38547072a1fb417a87f30816144c0178093097a02d217ac6f10e061bec33f8081168614dc3e442f38e0e124c54a42e984060a2211dc229064a0c2411d42db85d61d4400b87c5053203c45bc42d389820d5424040bb817614c215cc10905110a0612e82e284e70d5c054426d845a0e3202dc05b07660eb434981e4847708a41138282843b091c13d8332842b0c0415940b7895a207c251884509361124249833d095e1e3c24d817e815f237c69a4007807e21142ce80090e5e02bc11587f3028208f400382550fba031414d8bbf16fe0bfc0be832b016e1f02003c7f3007e167437d867f04da1d44051829b028200fc2ce86fb0cfe09b411e86ef000e022405bc1290542343c40f4007816e22d40fd880d0e5e0cd4196810705d6135400387dc80db1f1400b8750801301b41718008839f174c20185b108220e320e3c01706fd05ee14c817a83570e5c1c6417b91be0aa466d88e8819705b4421406d819601b2092c7d50429032e4b4800880db02bc40f8597019601b42ce86fb10e61e3c422875107da06ac42781df06ae022407a8a39187a1f745a28b6f034e1c3c09282b9143a230c1f2812902f506ae34d8225011203d451c831d0fba0bac0d382c501b2135c37f41a788122d320bdc3471b0d01b6065806d0b2e167437d887311ea0c6417887dd0ea203d40e3406d82f6207c42281a705e201b418b841d16de1e6a0d3c0cb034e165c2ce86fb10e61d4454981aa834f165c3e8417b819621142cb859d0dee18cc0c381a7039e05ec3e888f505e2082467d87dd01e2)))) (q (q (q (ReplayFast.packedGroup 6 0x26e048875080cf00841de801b00b2019c12380da80f3004c033c29300f2000c01080670956026a033c0790006016400d802100ce07040f4406780ce026e06e8c0480cf08a411384930952026c2c7830900ce0ebc1258780813708a411382fc80f3000c02c801b00420c0c0e082aa80db08a449d807a80b30084001806d00b204dc3de8c0480b3000c0368059003600841f68078812f03c437f4079892e10fc39a87510a120fa43a18ba104022e92035c32d00d60cd2036c0590027004c00d406b820e0c9202cc02100060164149894f180901660ab8020806b14245938ad68037006c02c40338456167200dc01b1016008200dc021000601b4059809b003600cc2ae84ff07da01a421d87510b9a1c24319817b05ca08cc16740338042000c03680b30136006c0918033098e00d407d8497023e0452019c123098e03ec107806b092e166401988f509de08242018575082209b2035c4c7006b08a454682a900d500ce07d84970b3223d42cc8497087e03ec46587d1180e1bbc37d86f10262050c0e288850c96238406780d1006a0cfc0718097006501b6059809b0036008400180ab024601e4065806c815703ec05583ed009901e603c829281670b2c04d801b030e008400180bd024601640708751002e0a0407f87c507de207c67d80b30202125c08ac59905b61f42070c0cb01c2045408fc599092e14244334115808201aa080c5f90395038602083e90e8603c455f814b0d4501ae03583e48197142406582af0525032e114832707da1ce43a184a901b902f6001809b003600840e0829307da2e2c05e409b83b600841f6875100b2006c01080030196026c25487430246125c11483268137048c12083e9022a1cfc38b8743098e026c05c81610e71026e08087170e7e13bc01f859d0dde1bec378822b0cfe1c0c09481ff0136169c070873a822b086439c8743098e0582080c1150e7103860e481e500ba098c07540cb800601342f840bd80822afa053c70310d61cea00dc02107da006a052c2a91185006e034801b01230fb401040599af2008200dc7350ea21cf4010800300b2097439f8717095601342ce86fb0de221cc32587031b16006c06540598006024439c401b81f629f459f871f063e2c7418982110c7e038c51280cf00360162048c4ab007e02f2010c40b0041008e00184a307010086010811f0045021602287ae8047008c010827b02120c341058203009f10244184023809e008413d8003010a008c12380910eee05041f782f70f0207a41ea810904fa09140aa4091805a0292011c003010a013c010827b01c2091c084827d061a082c10180a7048a1f0405480910045029e13d830d0406082c05380e1826e09ec27986e501c214e412382830b3e1fa2042c02104f602140b681e9021204cc13e822d061a082c080416d804209ec001810900860c343bb859f02b300fc08e4133848e0082042c04f010a0424010827b02660c320aac7c1004504ce101820b04f602a4048802304ca04ca048c3ad07aa20b2042c04f0006008413d8043010a02420a7c45b029d013e0ad81590042000c39a8247009e1d3c0aa8739052e099413d8cbc82ab1cd409b84ab0519013e12384ab0a1209ec373821b0e72055439d85a7193a14e4027415982b6000c010827b00861ce412389870e9e042413e830d045a082c0cf414f80a6017c1984145840609e414141338406029e204882c811b0ca444f4043855a0292010c40b014e00840c38043002e0a0404687c519f603c40bd808902660b3c0fe81b90b2a2e0c1a24133850202cc67f8abf00e20aa42aa804b0151023605380430006008404480f50266071c2848123011a087c45c8ba682670b8c09980a90be2166425f81608267071c091411580221e6a046c0ab0245010e053802100061d440218509011a1ce414c825d011205ec16781fd0372165406d8b83087a0aa424b8ba0811b000c01080a70ea2010c0e080dd129e048c2548229054604843a182dd07660ed2021c0430e7233fc14c825d02c22afc05982a902f22e0c08480fd00e2148c025899d011a0ddc01182210749010e38b873f0112261c05c8123092e0a8c021405580aa1632075c1c9042a01c2053c021000604540448133014e048407587f28267102c04481150042000c3f9815901d7048c09980f104ba0a6407586ed059e06e45c14133930e1ec208ac2e1004204cc001873d022a05144d48276828b13ec378870310d617043cd413380061ec44c38115838e1fc205cc03f02661672059c17d0171008601080ef022a00843bd80890006051409080b303d10516001811500421dec044814f016702cc6d38c630e1621cc2748734822b008407780210e6a000c0a2812103d21d8408a89f0828b00843bd8735000605140a7c15903d1051600b8777037a1de42d3811d022b0454054413383221bc46d087030266051459f871f0d9e028412c8af081172cfc0504021800612ac010815b02da02240a780a70242022c427414f800612ac010815b02da0224205808b02b2213a045c22501ea0bd447a402182da022400181b301160084090874f060e03d46d2872d101212ac47a87d10422088c175824d0fb607f40da4021811205b400184ab004236946c580f50de2053a010c003011205b40d9808b032e08ec130859904520084128426182da000c04484ab0366) (ReplayFast.packedGroup 6 0x340198735047a0a6c11882a10fde066401281490df900ce3a88013000612ac019809d008215846cb8738806700342cb801300be000c081873919aa020439d82ff088a00aa017c0ad0df900ae15d812d0d3d006e4ca8071030235f2004c5390bd9001e00680090b2e000c0038d6719a9002601e8013003600ac004829280570ab40818297069a15fc698401b8036001c00184fb0fce0032011c103052e15fc5d2401b8012004c01a8015855a0a5c247802b07b22962004c007000612ac0068597001224d437d86f10cfe23843818089027612ac0f5819104e209ac59f871f0672028c12b87170141002604483610012004c205884f07aa12643d4836b02b6000c003813b095600342cb83150146006c00a80450cea19ec12a88850c3e21dc0ef81e1087e23b427783470af214e423d82b702e60d8c1b2837d0d4a00dc33986771af603cc117401b8f4e0bfc04381a7085500260ad836101120dac0018007001a27f437d867f0f961bc447086510dde22d409d84ab0b2e0c540518875081609bc39785870b12095c622846509fa189401c813d0426157c2ec85d701ce0bea003c00d0006006c003802300121dea011c0070026015c003840b0f1e006c4c38002800f006c0018033007a008c0034009986a0022003c013000e00d4205802e800f006c00184a3001a004c00387990ad500d620587c4806730d40064023803600342d08597023a000a00dc01b0066000c0f4899f033a003200dc07303d2012c00d80330026008c006837f081600d400b86ba806b000c0ef84970fc21c8401a87b08097006c0b7800c80870aa4376401b83d212640098241006601540f480130086006c054873880371264156851d19fe0a74074801b090a204c2bf80b10d7e26741cc8063022d010e01980a900061d0c25487170e7e000c01ac0b9011100ce0f4840b001a0024170878f08161d44205801305360fbc40f83d5098e0764687402f855a147414e80ae804733fc6ad4019892e235a009c019002615740114019806a004c0068597000600cc00c803301de010c019802f00a2207c12e80f1011204e4085824907ae012c04a840900c901460178043006622ea021c033007b003400482e0806b0fa41f7815a805f0a4c00181c10025009e4c68193067a08141474013802600f4011c0230069006e24c829d04960b0a009c013015200bc0ef803d001a2b040014013801a00f42d080030a1200bc009801b062a12642cb80270e2e1cfc39a81370956010c3a180591b1623ec47887110e021c2c38385890882110c0fd864b0c6e1b243d1805108d21cec1a38349069603940f883e5017e041404e80cc80b3004c017830b0035010e01781df0006009c39a8137007a0c4400640278036009c3a1800d000600f42548568807b00bc1fc802f001a00241708043007a000a021c02f0816003400482e10026010c50c8096808700bc006800905c2004c013836901e2097420583e708462ea437f840902f2228c4184027805e004c01381b0806b00342b48002805f0aac009803307da00bc001800d0d0e1c0445a85970b420fa401a8735095623c421e87430976229201ac0350e6900be1f6802f07d2010c00681250e85010e125829d0006003434387070d920fa4284843f092e11841a383e50e862e9426381f480670fb4153401b86fe0032009c2930036004c001800d008616844af88fb00b21c2c0f4867f0066050443a86af010a034c39a40438026006c006800905c20fe40ad80030d5e0fbc33d88770282102c40f803d06ba000a019c00d0006257c04984090675006e149800d000600cc2d0805903d2000c00685a107d201641f6895f00360082019c00d000605042cb80330042301418184970b3a1bec378867f11c221d4163403380060504006859700461cb41f4803280270a4c00680030026168402c804301110166255895880870034009800307d20fb44af81e9005e006e39a887d0e85004e00680030012006c00982e107f2061c01e4013802600340978c048027000c0a080130556000c006859719aa1bc447086fb0cfe30144b184ab02820b1a009c00d0012004c3f8401b801a00240f4801b00b2102c0ad87f300861e3a02cc01b03d20034017812f0f1e1d44021c87d194900be006802187da0dfa00dc003092e003416580070f1d004e0068003092e00242cb87f30b3a301c01786fb09de19fc16481ce801b024400d80590026000c006802100861d3c156825d009a12ac36381cd02521cec14281fd049e135c5d24043844e010a010c01b062a004c43f8059055a1cd428e88df1749004e0488013000612ac006818700b2006c39c873f0e2e27cc01f80b9048e167402f86fb0cfe21d439d81fd0176098c075806b0486041c02d839080270034009800300421ce439f87170171004e00680590036000c03d8013044e07a439c8735047a019c04d873a80cf017c12780670655026e2d3815880f7006c14d873480d70ad415980c3036e1a7a033c24f00be041c06a402180b2006c00184970952008c03387428027017c035823d0e69003601083ed001a004c3a8400d801a026a03cc44f04f2122a006c05900360834438825b0c021044201800b001a0d041c283e480db0fd4103406784521ea403d405980ce000c02c850d004201e4602405980b20aac01040598042016400d806d1015)) (q (ReplayFast.packedGroup 6 0xecc1c1824b07bd00ae0158088805f0274079402b831a3014017829307da040c39d802b01e6035c16081ba8067163c2c9805914c900be1f68027805e03ca011c2ff05822d4200fc3d9008d004e0e4813b04a6161c0758869047e0174019401180f6024c418400b8016102c0ab800b8026002c39f808d0f66005c3f0803500161cfc05480d507da037c09e8336801b1bec378867f0b9d002e008803f002603840058751001a007c39a88630e9e08a40698489007a0d9c405401f8ea2004c0808147045207f43a7801f00c61cea006c00b0ea2004401f80e1001a1cf40138039004613bc02b809f0e9e0534691874d0e75008e39a803f0026038408281310e8612cc2ce86fb0cfe01ac1ff85950406008a006c717006e1cd400680398e6a00fc070803909de015c03d80930e9e1a7c4da814d014e1bc201cc1051015002e0088013002e002c01c87f3016a04040a3822903fa007c09187c900c704a403e40398016004401ac2690026091c01b83ed007209ec0a280b9081205a4085400b8022005c00580b5004f004c070817f01ca051c09d807904160212005c0110026091c01b83ed007209ec0a280b901a201c403d80f70f0a002c418868900ee053a011c0b900c604a4068813110ea01ac2ca81fd0f99004e013873f12d2009c39f880d0026005c3f080370efa01bc054810f00461b9c4044013804e1cfc00987b2804f009c2058157004f004401f806f004e1d441bf85a1006e1cd401a86e70e9e043c3a184b3126a21a437884ef0e06019a01ac37f006e1cd438b800d801a1d3c03b8088804f01bc00880e1006a0fbc40f810501b6043c0134035802e024405a817f015e00d2048c0e1006e01c427789f50152124c07c802680e30414054406781c2034c0c2815500ce21645f7406f824a202a035caef04c6018c055812910e9015609b813102820d041f18428809b0154091403d81c2054c11481210256068201ac0d50151009605b8934803f039407080e30122136c0388406803302440318493183d0046149803d002201bc00f8352802301ac00880e104ba00940408183006a006400f80a5011a013439a874f035a369a052c299022900d61f08084804b0384105870e8023023c066825d00d6006400f80e1011a013439a87170e9e06b439e8da7004a004401a873a811b097400c808c811f02c4021408d803e02a2042c0b9071a01ec031402d8ef600b4052406b80d605bc00fc10501aa04cc00f83b309be101a035c06b02dd020e14c83bc80d70384069808302a6012c0a580ef035500f6149803d04ba0a5c08b808500d60d4a042c06f06a6038408280db004d01be0378352810701a4042809080df034c0a580830dfd00f6149825d052e045c01e806b048e35f40c180a9174a0232035c25d0032041400f83b30406101a01ec293007a168412e8297022e03a401d80e10b2e03b463480a90e9e1d0c281821b171e2b4c57187010e1614e445a865106e2023c0358ba50102060c09388a30036255403781be80d7227c03583e4811f03a401d829701c207e42458ba502e2023c44f40039542000a0acc2d30005007e00f800282230444001415582ee000a0a9c1d5000505460c58002821f043c001409f83ba000a003c007013d052e27580028293146400141479416000a06fc0df0005050e11b800282831594001413d82ca000a09dc7b7000504e62438002826f0b5c00141339566000a023c047000504c62f1800281ef03dc001412f8a4e000a096c1510005047e0b18002823b0a2c001411788fe000a08ac7ad0005020e04180028217070c00141078c0e000a082c3b90005040e4d58002820316cc00140ff8472000a07cc1ed000503ce576800281e321bc00140ef928e000a076c1a5000503a60cd80028193032400140e58972000a071c96500050386224800281bb342400140db896e000a06ac8290005034e25a800281a306a400140cf835e000a066c91b0005032e516800281872a7c00140c18a2e000a05fc52d000502f66a280028177247c00140b99922000a059c51b000502be4d88002815b2d9400140ab9642000a050cb0f0005026e4018002812f24f400140958a22000a049c3c5000502462388002810f057c001408582ce000a040c153000501fe003814680f70eac001407186b6000a035c46b000501a61af800280cf11b4001406588de000a031c4730005017e23a800280b7113400140598896000a02bc52100050156261800280a30574001404b86aa000a022c4c5000500f60018297033600ec2cb81a5007a165c009859d09661d0a01ec003096a168437786f1116a1c0c0fc892d09de20d44ab403b805a25ec5568002807309ec10580c0806f00ec0014035844a26d447a86fb0de203b4439870314be03e2012c00304be146c2ca8ba51a7616fc0d44023800611241dc84b70ac6009a00cc003089212d411481d506121652009c003034a02a2008c00315660042006c003093212d429087a9030a15d2003c457000700dc0098007001a00840038157000e0034012800307da0fa43a887170e8601fc05c80190e69004e01c8013006a1ce415680228023010400888c28073003401a837e804b001c012818f001900960128d79000d00de00383ed0e7d0096012803587da001a019c4ef03c90096034800d004a000c30c8750804b01a4009805f000e) (ReplayFast.packedGroup 5 0x5c00cc7f113521f841f68034801f003c0444003821a000a00bc00906fe003c08780a88023013402b80c1003200aa007c0090041003600487c5002e1fca004c009004a00340ad4009804a002412e8297001e091c13d82950022002c08482b904fa080c10285568023009413d824700120a5c084827d1276091446e400f8016002412e8297022e16840088369003e004420b800b001e002412e8297004a00441b480a907ce108c204893b0d3e025404d80cf09ca1bf42bc83db0035003e00585a10012097414b811700220da4007801f859a2e3a007c00b003e127c0048297004a12640088123099a27d427780cf0176003a00fc01102e9003600880a880130024012801104ea002a004c02500220d840058011003e00ec2508935004a00d40058011003e00ec25089350de21c0c37d86510cfe00941498009026a0034135803104e213e428582570116008c08d874e8047061c008802301520be2011c0530932008a004c00b0526007c25089350df619fc37788b50b421664012801106d202a43a783e70932015c004840908461a7c019811902a20e6409c873b00d60262004c05709320bac4ca85d907b6002201dc0a90e7d00d600585a10a7a166437786f1116a1c0c0f18a57167e13c46178034803f00ec0128011003e0d8401fc00b093620da00fc01100e6009400f803b00220d4c005802500220da42d080a9043a0f9c39d841b14ae3164388403b83d200440398025009a126400881430c2a002c1488095032900d607381d6805701a41a040258022202a00cc05b025a019200ac00b073601b2008c01508160042001c13700aa0524001401582ae004601a80470016004400c80350096043c01d884f0f1e14f424d801507ca086c05886ff0102030c27782e70acd00460088035008d004600c87510f8a00d4015804b07fe043c42780250df619fc5b387dd00221e3c58682ff018a1114027401180161f1401286fb0cfe1bbc442849b0a7a028c2cc880d030e01140088af104e2161c2c4813f03e6079c0fb83a68023004409d805e80770a7401e4019801600d408783ff009600ac2048047007e0d5c00180390076006429e849d023a01245ff821b116d0126099848e8033043c02580dd003100fe079809d007e0a4c459800a807f03cc0f4803f0525011e20483ff04f603f4084823503120c94174403f8016126c0b587350016126c0b5869f00b203c41c2403d80a2041c01c858f0b2635ca01acc05005600d402580f306ae000c38783f7057e1afc1d980c9018500e602880fe806b00ac079809d006a0a4c01bc00b07da22cc39a403581e6012c022829b070a028402480ad0196))) (q (q (ReplayFast.packedGroup 4 0x241f6873907d21d0c1cf80bf005e00da002c2cb000e00140444007801a1d42002c00b0012003c00889a90de21c0c1f68739000a0a7c00d4005801600644d486f10e0630bc39f84f100c2195431e87170df619fc24d8599001e061c003873b00262bc4135801d000a01fa008c00900161664007839f07da004439a829f0942167437887030037006c479873a8037002c0fe82d88033002c004801f0036006424d85990816369c3f9401f8016007c00d8021801e09d4004804b01be023c1f2401f8012006c20587f30012002c39e801f0f62028c1d88018803f022400dc0091af1006600580090fe2003c6bc8017821e09d2007c0090016166c1bf8017001e006400d80f5003e126c10f88f4803f002c0e881e88037002400c801706fe1fc401f89690fe50066004837f0036000c00c835300960fb408f81ee8033002c0048017001e00641bf80f50036008424d8133003e166c2d0878711ea0bc43958209044a1de427781d30059008600580090006166c42781e90b42128447a89530fa2082427782f10fb6036405981d30085007e004837f00320a0400d80bd0151006e004837f05c60066004801706fe006c0058009000600643f9401b801600243d8837f001e005c3f889a90df619fc5b387c90036003409782a50815006e004800b06fe) (ReplayFast.packedGroup 3 0x14000800f0226005c1cf40018002055c00340018012002c00c80050b86000407d83ed018e074439c83bd02260fa4091804d0e86012c07781070032003c079809d02062fa439d868d03fa29f417586fd010e025c0888cd28003002c00285990032003c1f68739001a1cd4250859d026a000437d400d87da202c0838026800b0034002840b000d0016005800d000a003c00f873f0e2e1ce400e80770e6a09d400c83ff013e004a00fc2e300310076004800d001e085a006c00d0037076c0034013827600460258010801b002c00c80050b320fb439c83e90e86012c006849b0346219c1de84ef02760046022805e801b)) (q (ReplayFast.packedGroup 2 0x26a000c00b0006008400040039016002c00083ed0032001400180fb03a21cd4041803c8007002c1f68019000a03ec2cc800100061d4400387350942073443388f50e7613bc10480750165001e40580090002000c0998019001e056401c80110876163c00a809e800b202c000804101e5000600d80090016) (ReplayFast.packedGroup 1 0x2c002800302b6003c0008113002e1d3a002c00300320a041ff8019001e03f420481890052))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458807 : (runProg 6 (evenMask 217) (s2458807,get4 s2458807 0) p2458807).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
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
  intro h28 h30 h44 h58 h60 h64 h75 h91 h106 h107 h110 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u76 := (R u107 (R u91 (R u75 Z529 75) 91) 107)
  have u73 := (R u107 (R u91 (R u75 Z535 75) 91) 107)
  have u79 := (R u107 (R u91 (R u75 Z538 75) 91) 107)
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u107 (R u91 Z3041 91) 107) 121)
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have u105 := (R u121 (R u107 (R u106 Z2093 106) 107) 121)
  have good : Claims4 f s2458807 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4091,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u71 Z1169 71),(R u110 Z2358 110),Z3310⟩,⟨(R u7 Z344 7),(R Z1337 u122 122),Z2623,Z3589⟩,⟨Z778,Z1581,Z2767,Z3873⟩,⟨(R u91 Z954 91),(R Z1868 u108 108),(R u57 Z2920 57),Z3987⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4113,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1198,(R Z2404 u43 43),Z3337⟩,⟨Z446,Z1447,(R u60 Z2656 60),Z3644⟩,⟨(R u65 Z849 65),Z1634,Z2792,Z3909⟩,⟨Z1022,(R u37 Z1906 37),(R u57 Z3106 57),Z4007⟩⟩,⟨⟨⟨Z161,Z4153,Z161,Z161⟩,Z1221,(R u57 Z2493 57),Z3434⟩,⟨Z609,Z1529,Z2685,Z3756⟩,⟨Z882,(R u101 (R u65 Z1692 65) 101),Z2829,(R Z3947 u76 76)⟩,⟨(R Z1075 u69 69),(R u101 (R u71 Z1997 71) 101),Z3155,Z4029⟩⟩,⟨⟨Z293,(R u121 Z1270 121),(R Z2562 u58 58),Z3515⟩,⟨(R u7 Z714 7),Z1545,(R u101 Z2736 101),Z3826⟩,⟨Z907,Z1761,Z2866,Z3967⟩,⟨Z1126,(R (R Z2086 u42 42) u43 43),Z3251,Z4065⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4095,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1182,(R u110 (R u106 Z2366 106) 110),(R Z3316 u124 124)⟩,⟨(R u71 Z365 71),(R u91 Z1372 91),(R Z2641 u123 123),Z3613⟩,⟨Z800,Z1588,Z2771,Z3877⟩,⟨(R Z991 u28 28),(R u37 Z1876 37),(R u57 Z2927 57),Z3993⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4122,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1202,(R u107 Z2420 107),Z3372⟩,⟨(R Z462 u42 42),Z1477,(R u60 Z2661 60),Z3663⟩,⟨Z864,Z1645,Z2796,Z3927⟩,⟨Z1032,(R u37 Z1915 37),(R u57 Z3117 57),Z4013⟩⟩,⟨⟨⟨Z183,Z4158,Z183,Z183⟩,Z1225,(R u121 Z2516 121),Z3456⟩,⟨Z653,Z1533,(R Z2695 u124 124),Z3778⟩,⟨Z891,Z1724,Z2834,(R Z3953 u76 76)⟩,⟨(R Z1097 u30 30),Z2028,(R (R (R (R Z3181 u30 30) u46 46) u58 58) u64 64),Z4050⟩⟩,⟨⟨(R u7 Z315 7),Z1288,(R Z2567 u58 58),Z3530⟩,⟨Z758,Z1552,(R u101 Z2745 101),Z3830⟩,⟨Z911,(R Z1814 u67 67),(R Z2884 u64 64),Z3973⟩,⟨(R u7 Z1135 7),(R u60 (R u44 Z2240 44) 60),(R Z3260 u123 123),Z4069⟩⟩⟩,⟨⟨⟨⟨Z35,Z4101,Z35,Z35⟩,Z1187,(R u110 (R u106 Z2372 106) 110),Z3321⟩,⟨(R u71 Z369 71),(R u91 (R u75 Z1381 75) 91),(R Z2646 u123 123),Z3617⟩,⟨(R u1 Z814 1),(R u91 Z1597 91),Z2780,Z3882⟩,⟨(R Z995 u28 28),(R u101 Z1890 101),(R u121 Z2941 121),Z3998⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4129,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1209,(R (R Z2459 u46 46) u64 64),Z3384⟩,⟨(R u106 Z486 106),Z1494,Z2666,Z3670⟩,⟨Z871,Z1656,Z2801,Z3937⟩,⟨Z1051,(R u110 (R u101 Z1936 101) 110),(R u121 Z3136 121),Z4019⟩⟩,⟨⟨⟨Z261,Z4164,Z261,Z261⟩,Z1232,(R u121 Z2529 121),Z3477⟩,⟨(R (R Z678 u30 30) u46 46),Z1537,Z2700,Z3787⟩,⟨Z897,Z1750,Z2841,(R Z3958 u76 76)⟩,⟨Z1103,Z2050,(R u110 Z3204 110),Z4054⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z2591 u122 122),Z3547⟩,⟨Z768,Z1557,Z2755,Z3859⟩,⟨Z917,(R u44 Z1836 44),Z2898,Z3978⟩,⟨(R u7 Z1145 7),Z2276,Z3293,Z4075⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4108,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1194,(R u110 Z2379 110),Z3327⟩,⟨(R u1 Z395 1),(R u91 Z1422 91),Z2651,Z3633⟩,⟨(R u65 Z840 65),(R (R (R Z1628 u28 28) u30 30) u64 64),Z2786,Z3897⟩,⟨Z1018,(R u101 Z1899 101),(R u60 (R u57 Z3001 57) 60),Z4003⟩⟩,⟨⟨⟨Z153,Z4148,Z153,Z153⟩,Z1215,(R u110 Z2476 110),Z3390⟩,⟨(R (R Z567 u11 11) u28 28),Z1498,Z2677,Z3733⟩,⟨Z878,(R u37 (R u1 Z1666 1) 37),Z2806,(R Z3942 u76 76)⟩,⟨Z1064,(R u37 (R u7 Z1971 7) 37),(R u121 Z3143 121),Z4023⟩⟩,⟨⟨(R Z270 u5 5),(R u57 Z1245 57),Z2545,Z3501⟩,⟨Z689,Z1541,Z2722,Z3820⟩,⟨Z903,Z1754,Z2856,Z3962⟩,⟨Z1120,Z2056,(R Z3233 u64 64),Z4060⟩⟩,⟨⟨(R u7 Z340 7),Z1326,Z2615,Z3566⟩,⟨Z772,Z1569,Z2762,Z3863⟩,⟨(R u91 Z945 91),Z1860,Z2909,Z3983⟩,⟨(R u71 Z1161 71),(R u110 (R u101 Z2311 101) 110),Z3300,Z4081⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4092,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u71 Z1171 71),(R u110 (R u106 Z2361 106) 110),(R Z3311 u124 124)⟩,⟨(R u71 Z361 71),(R Z1338 u122 122),Z2626,Z3593⟩,⟨Z780,Z1583,Z2768,Z3874⟩,⟨(R u91 Z958 91),(R Z1870 u108 108),(R u57 Z2922 57),Z3988⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4118,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1199,(R u107 Z2409 107),Z3339⟩,⟨Z452,(R Z1469 u30 30),(R u60 Z2658 60),Z3645⟩,⟨(R u65 Z853 65),Z1636,Z2793,Z3912⟩,⟨Z1023,(R u37 Z1908 37),(R u57 Z3110 57),Z4010⟩⟩,⟨⟨⟨Z163,Z4154,Z163,Z163⟩,Z1222,(R u57 Z2497 57),Z3437⟩,⟨Z635,Z1530,Z2686,Z3762⟩,⟨Z883,(R u101 (R u65 Z1698 65) 101),Z2830,(R Z3948 u76 76)⟩,⟨Z1076,(R u101 (R u71 Z1999 71) 101),Z3158,Z4030⟩⟩,⟨⟨(R Z295 u69 69),(R u121 (R u91 Z1274 91) 121),(R Z2563 u58 58),Z3519⟩,⟨(R u7 Z719 7),Z1546,(R u101 Z2738 101),Z3827⟩,⟨Z908,Z1765,Z2869,Z3968⟩,⟨Z1127,(R u110 (R u106 Z2161 106) 110),Z3252,Z4066⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4096,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1183,(R u110 (R u106 Z2367 106) 110),Z3317⟩,⟨(R u71 Z366 71),(R u91 (R u75 Z1373 75) 91),(R Z2642 u123 123),Z3614⟩,⟨Z804,(R u91 Z1590 91),Z2773,Z3879⟩,⟨(R Z992 u28 28),(R u37 Z1879 37),(R u57 Z2928 57),Z3994⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4124,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1203,(R Z2432 u79 79),Z3375⟩,⟨Z483,Z1487,(R u60 Z2662 60),Z3665⟩,⟨Z866,Z1653,Z2797,Z3929⟩,⟨(R Z1046 u5 5),(R u101 Z1932 101),(R u57 Z3118 57),Z4015⟩⟩,⟨⟨⟨Z186,Z4160,Z186,Z186⟩,Z1226,(R u121 Z2519 121),Z3458⟩,⟨Z657,Z1534,(R Z2697 u124 124),Z3780⟩,⟨Z892,Z1728,Z2836,(R Z3954 u76 76)⟩,⟨(R Z1098 u30 30),Z2031,(R (R (R Z3183 u30 30) u46 46) u58 58),Z4051⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R Z1310 u28 28) u30 30) u58 58),Z2583,Z3531⟩,⟨Z759,Z1553,(R u101 Z2746 101),Z3833⟩,⟨Z912,Z1818,(R Z2885 u64 64),Z3974⟩,⟨(R u7 Z1137 7),(R u44 Z2241 44),(R Z3262 u123 123),Z4072⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4102,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1189,(R u110 (R u106 Z2373 106) 110),Z3322⟩,⟨(R u71 Z370 71),(R u91 (R u75 Z1384 75) 91),Z2647,Z3619⟩,⟨(R u1 Z817 1),(R Z1603 u79 79),Z2781,Z3883⟩,⟨(R Z996 u28 28),(R u101 Z1891 101),(R u121 Z2943 121),Z3999⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4130,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1210,(R u110 Z2463 110),Z3385⟩,⟨(R (R Z487 u73 73) u76 76),Z1495,(R u60 Z2667 60),Z3689⟩,⟨Z873,Z1657,Z2803,(R Z3939 u76 76)⟩,⟨Z1054,(R u110 (R u101 Z1939 101) 110),(R u121 Z3137 121),Z4020⟩⟩,⟨⟨⟨Z264,Z4167,Z264,Z264⟩,Z1235,(R u121 Z2532 121),Z3488⟩,⟨Z680,Z1538,(R u37 Z2703 37),Z3805⟩,⟨Z899,Z1751,Z2843,(R Z3959 u76 76)⟩,⟨Z1104,Z2053,(R Z3206 u122 122),Z4055⟩⟩,⟨⟨Z334,Z1320,(R Z2592 u122 122),Z3551⟩,⟨Z769,Z1562,Z2757,Z3860⟩,⟨Z924,Z1847,Z2906,Z3979⟩,⟨(R u7 Z1146 7),(R Z2299 u46 46),Z3294,Z4077⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4109,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1195,Z2382,Z3328⟩,⟨(R u1 Z396 1),(R u91 Z1425 91),(R u60 Z2652 60),Z3635⟩,⟨(R u65 Z843 65),(R (R (R Z1629 u28 28) u30 30) u64 64),Z2788,Z3899⟩,⟨Z1019,(R u101 Z1901 101),(R u57 Z3010 57),Z4004⟩⟩,⟨⟨⟨Z155,Z4149,Z155,Z155⟩,Z1217,(R Z2486 u108 108),Z3412⟩,⟨Z599,Z1499,Z2679,Z3752⟩,⟨Z879,(R u37 (R u1 Z1672 1) 37),Z2807,(R Z3944 u76 76)⟩,⟨Z1067,(R u37 (R u7 Z1973 7) 37),(R u121 Z3144 121),Z4024⟩⟩,⟨⟨Z285,(R u57 Z1253 57),Z2548,Z3505⟩,⟨(R u110 Z697 110),Z1542,(R u101 Z2729 101),Z3823⟩,⟨Z904,(R u106 Z1755 106),Z2858,Z3964⟩,⟨Z1123,Z2057,(R Z3234 u64 64),Z4061⟩⟩,⟨⟨(R u7 Z341 7),Z1328,Z2616,Z3568⟩,⟨Z774,(R Z1574 u27 27),Z2764,Z3864⟩,⟨Z947,(R Z1865 u108 108),Z2910,Z3984⟩,⟨(R u71 Z1163 71),(R u101 Z2316 101),Z3304,Z4083⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4093,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u71 Z1174 71),(R u110 (R u106 Z2362 106) 110),(R Z3313 u124 124)⟩,⟨(R u71 Z362 71),(R Z1339 u122 122),Z2632,Z3596⟩,⟨Z783,(R u91 Z1584 91),Z2769,Z3875⟩,⟨(R Z966 u67 67),(R u37 Z1873 37),(R u57 Z2923 57),Z3989⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4120,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1200,Z2411,Z3352⟩,⟨Z454,(R Z1470 u30 30),Z2659,Z3651⟩,⟨(R u65 Z856 65),Z1642,Z2794,Z3917⟩,⟨Z1025,(R u37 Z1909 37),(R u57 Z3111 57),Z4011⟩⟩,⟨⟨⟨Z164,Z4156,Z164,Z164⟩,Z1223,(R u57 Z2499 57),Z3439⟩,⟨(R (R (R Z647 u69 69) u73 73) u79 79),Z1531,Z2689,Z3763⟩,⟨Z884,(R u101 (R u65 Z1704 65) 101),Z2832,(R Z3949 u76 76)⟩,⟨Z1088,(R u101 (R u71 Z2000 71) 101),(R (R (R Z3179 u46 46) u58 58) u64 64),Z4032⟩⟩,⟨⟨(R Z298 u69 69),(R u121 (R u91 Z1276 91) 121),(R Z2565 u58 58),Z3524⟩,⟨(R u7 Z720 7),Z1550,(R u101 Z2740 101),Z3828⟩,⟨Z909,(R Z1787 u43 43),(R Z2880 u64 64),Z3969⟩,⟨Z1128,(R (R (R u106 (R Z2167 u105 105) 106) u108 108) u122 122),(R Z3258 u123 123),Z4067⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4099,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1184,(R u110 (R u106 Z2368 106) 110),Z3318⟩,⟨(R u71 Z367 71),(R u91 (R u75 Z1375 75) 91),(R Z2644 u123 123),Z3615⟩,⟨(R (R Z806 u76 76) u79 79),(R u91 Z1592 91),Z2776,Z3880⟩,⟨Z993,(R u37 Z1880 37),(R (R u57 Z2929 57) u58 58),Z3995⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4125,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1205,Z2435,Z3380⟩,⟨(R u106 Z484 106),Z1490,(R u60 Z2664 60),Z3666⟩,⟨Z868,Z1654,Z2798,Z3931⟩,⟨(R Z1049 u5 5),(R u110 (R u101 Z1933 101) 110),(R u57 Z3123 57),Z4016⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u76 76),Z4161,(R (R Z188 u67 67) u76 76),(R (R Z188 u67 67) u76 76)⟩,Z1227,(R u121 Z2523 121),Z3469⟩,⟨(R (R Z675 u30 30) u46 46),Z1535,(R Z2698 u124 124),Z3784⟩,⟨Z894,(R Z1734 u42 42),Z2837,(R Z3955 u76 76)⟩,⟨(R Z1100 u30 30),Z2033,(R (R (R (R Z3184 u30 30) u46 46) u58 58) u64 64),Z4052⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z2588 u122 122),Z3534⟩,⟨Z761,Z1555,Z2748,Z3854⟩,⟨Z913,Z1831,Z2886,Z3975⟩,⟨(R u7 Z1139 7),(R u60 (R u44 Z2242 44) 60),(R Z3263 u123 123),Z4073⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4103,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1191,(R u110 (R u106 Z2374 106) 110),Z3324⟩,⟨Z386,(R (R u91 Z1389 91) u123 123),Z2648,Z3620⟩,⟨(R u1 Z819 1),Z1606,Z2783,Z3886⟩,⟨Z999,(R u101 Z1892 101),(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123),Z4001⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4131,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1212,(R u110 Z2464 110),Z3386⟩,⟨Z557,Z1496,Z2674,Z3691⟩,⟨Z875,Z1658,Z2804,(R Z3940 u76 76)⟩,⟨Z1056,(R u110 (R u101 Z1940 101) 110),(R u121 Z3138 121),Z4021⟩⟩,⟨⟨Z267,(R u57 Z1242 57),Z2537,Z3491⟩,⟨(R u110 Z682 110),Z1539,(R u37 Z2710 37),Z3813⟩,⟨Z901,(R u106 Z1752 106),Z2850,Z3960⟩,⟨Z1107,Z2054,Z3211,Z4058⟩⟩,⟨⟨(R u7 Z337 7),Z1322,(R Z2593 u122 122),Z3563⟩,⟨Z770,Z1563,Z2758,Z3861⟩,⟨(R Z938 u27 27),Z1850,Z2907,Z3980⟩,⟨(R u7 Z1148 7),(R u110 (R u101 Z2304 101) 110),Z3298,Z4078⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4110,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1196,Z2385,Z3333⟩,⟨Z440,Z1431,Z2654,Z3639⟩,⟨(R u65 Z845 65),(R (R Z1631 u28 28) u64 64),Z2790,Z3901⟩,⟨Z1020,(R u101 (R Z1904 u69 69) 101),(R (R u60 (R (R Z3074 u28 28) u58 58) 60) u64 64),Z4005⟩⟩,⟨⟨⟨Z158,Z4151,Z158,Z158⟩,Z1219,Z2488,Z3415⟩,⟨Z602,Z1527,Z2680,Z3753⟩,⟨Z880,(R u37 (R u1 Z1677 1) 37),Z2811,(R Z3945 u76 76)⟩,⟨(R Z1072 u69 69),(R u37 (R u7 Z1974 7) 37),(R u121 Z3149 121),Z4027⟩⟩,⟨⟨Z287,(R u121 (R u91 Z1265 91) 121),Z2554,Z3506⟩,⟨Z699,Z1543,(R u101 Z2732 101),Z3824⟩,⟨Z905,(R u106 Z1756 106),Z2859,Z3965⟩,⟨Z1124,Z2059,Z3239,Z4063⟩⟩,⟨⟨(R u7 Z342 7),Z1331,Z2618,Z3569⟩,⟨Z775,(R Z1579 u27 27),Z2765,Z3866⟩,⟨(R u91 Z948 91),(R Z1866 u108 108),Z2911,Z3985⟩,⟨(R u71 Z1165 71),(R u101 Z2317 101),Z3305,Z4089⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4094,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u71 Z1175 71),(R u110 Z2365 110),(R Z3315 u124 124)⟩,⟨(R u71 Z364 71),(R Z1340 u122 122),Z2633,Z3610⟩,⟨Z798,(R u91 Z1586 91),Z2770,Z3876⟩,⟨Z970,(R u37 Z1875 37),(R u57 Z2925 57),Z3992⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4121,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1201,(R u107 Z2414 107),Z3353⟩,⟨Z457,Z1475,Z2660,Z3661⟩,⟨Z859,Z1643,Z2795,Z3925⟩,⟨Z1028,(R u37 Z1911 37),(R u57 Z3112 57),Z4012⟩⟩,⟨⟨⟨Z179,Z4157,Z179,Z179⟩,Z1224,(R u57 Z2503 57),Z3452⟩,⟨Z652,Z1532,Z2692,Z3776⟩,⟨Z887,Z1712,Z2833,(R Z3950 u76 76)⟩,⟨Z1089,Z2025,(R (R (R Z3180 u30 30) u58 58) u64 64),Z4033⟩⟩,⟨⟨(R u7 Z306 7),(R u121 Z1279 121),(R Z2566 u58 58),Z3528⟩,⟨(R u7 Z725 7),Z1551,(R u101 Z2742 101),Z3829⟩,⟨Z910,(R u107 Z1799 107),(R Z2881 u64 64),Z3970⟩,⟨(R u7 Z1132 7),(R (R (R u107 (R Z2217 u105 105) 107) u108 108) u123 123),(R Z3259 u123 123),Z4068⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),Z4100,(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73)⟩,Z1186,(R u110 Z2369 110),Z3319⟩,⟨(R u71 Z368 71),(R u91 (R u75 Z1379 75) 91),(R Z2645 u123 123),Z3616⟩,⟨Z811,Z1594,Z2778,Z3881⟩,⟨(R Z994 u28 28),(R u37 (R Z1888 u5 5) 37),(R u121 Z2939 121),Z3997⟩⟩,⟨⟨⟨Z87,Z4128,Z87,Z87⟩,Z1206,(R u44 Z2442 44),Z3382⟩,⟨(R u106 Z485 106),Z1493,(R u60 Z2665 60),Z3668⟩,⟨Z869,Z1655,Z2799,Z3935⟩,⟨Z1050,(R u101 Z1934 101),(R u121 Z3132 121),Z4018⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),Z4163,(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,Z1228,(R u121 Z2525 121),Z3472⟩,⟨(R (R Z676 u30 30) u46 46),Z1536,(R Z2699 u124 124),Z3786⟩,⟨Z895,(R u106 Z1749 106),Z2839,(R Z3956 u76 76)⟩,⟨(R Z1102 u30 30),Z2049,(R u110 Z3198 110),Z4053⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z1312 u28 28) u58 58),(R Z2589 u122 122),Z3545⟩,⟨Z764,Z1556,Z2753,Z3858⟩,⟨Z916,(R u44 Z1833 44),Z2889,Z3976⟩,⟨(R u7 Z1143 7),(R u60 (R u44 Z2243 44) 60),Z3292,Z4074⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4107,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1193,(R u110 Z2375 110),Z3325⟩,⟨(R u1 Z392 1),(R u91 Z1421 91),(R u60 Z2649 60),Z3632⟩,⟨Z833,Z1614,Z2784,(R Z3895 u76 76)⟩,⟨Z1017,(R u101 Z1898 101),(R u60 (R u57 Z3000 57) 60),Z4002⟩⟩,⟨⟨⟨Z141,Z4147,Z141,Z141⟩,Z1213,(R u110 Z2465 110),Z3388⟩,⟨(R u44 Z561 44),Z1497,Z2676,Z3706⟩,⟨Z877,Z1659,Z2805,(R Z3941 u76 76)⟩,⟨Z1058,(R u37 (R u7 Z1962 7) 37),(R u121 Z3142 121),Z4022⟩⟩,⟨⟨(R Z269 u5 5),(R u57 Z1244 57),Z2541,Z3500⟩,⟨(R u110 Z685 110),Z1540,(R u37 Z2716 37),Z3816⟩,⟨Z902,(R u106 Z1753 106),Z2855,Z3961⟩,⟨Z1108,Z2055,(R Z3232 u64 64),Z4059⟩⟩,⟨⟨(R u7 Z339 7),Z1325,Z2594,Z3564⟩,⟨Z771,Z1568,Z2760,Z3862⟩,⟨(R Z943 u27 27),Z1854,Z2908,Z3981⟩,⟨(R u7 Z1149 7),(R u110 (R u101 Z2310 101) 110),Z3299,Z4080⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4112,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1197,Z2392,Z3335⟩,⟨Z443,(R (R Z1446 u76 76) u124 124),(R u60 Z2655 60),Z3641⟩,⟨(R u65 Z847 65),(R (R (R Z1632 u28 28) u30 30) u64 64),Z2791,Z3907⟩,⟨Z1021,Z1905,Z3105,Z4006⟩⟩,⟨⟨⟨Z160,Z4152,Z160,Z160⟩,Z1220,(R u57 Z2490 57),Z3433⟩,⟨Z605,Z1528,Z2683,Z3754⟩,⟨Z881,(R u37 (R u1 Z1678 1) 37),Z2815,(R Z3946 u76 76)⟩,⟨(R Z1073 u69 69),(R u101 (R u71 Z1988 71) 101),(R u121 Z3150 121),Z4028⟩⟩,⟨⟨Z290,(R u121 Z1268 121),Z2560,Z3512⟩,⟨(R u7 Z713 7),Z1544,(R u101 Z2734 101),Z3825⟩,⟨Z906,(R u106 Z1758 106),Z2863,Z3966⟩,⟨Z1125,Z2061,Z3241,Z4064⟩⟩,⟨⟨(R u7 Z343 7),(R Z1336 u122 122),Z2619,Z3570⟩,⟨Z777,(R u91 Z1580 91),Z2766,Z3868⟩,⟨(R u91 Z952 91),Z1867,(R u57 Z2919 57),Z3986⟩,⟨(R u71 Z1167 71),(R u110 (R u106 Z2356 106) 110),Z3306,Z4090⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458807 ok2458807)
