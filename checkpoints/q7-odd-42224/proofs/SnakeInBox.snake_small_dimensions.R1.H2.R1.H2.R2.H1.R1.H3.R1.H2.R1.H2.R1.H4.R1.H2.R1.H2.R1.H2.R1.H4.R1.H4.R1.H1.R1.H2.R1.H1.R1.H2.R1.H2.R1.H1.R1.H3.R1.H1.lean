import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s2295018 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3195197) (lf 286725) (lf 286725)) (lf 3557072931) (lf 5436448781) (lf 16040943787)) (node (node (lf 5436088337) (lf 3457383) (lf 5436088337) (lf 5436088337)) (lf 59926403964965) (lf 990909030104334484) (lf 111225344864161882050265136)) (node (node (lf 118208171548823) (lf 126455917625396) (lf 118208171548823) (lf 118208171548823)) (lf 3557187619) (lf 123709890978005) (lf 9372081034554964132026)) (node (lf 1302559) (lf 68723570745373) (lf 123709890961569) (lf 3358995))) (node (node (node (lf 11074084997) (lf 3162443) (lf 11074084997) (lf 11074084997)) (lf 56627600613411) (lf 15906480269) (lf 7315497005)) (node (node (lf 12013707411) (lf 3457393) (lf 12013707411) (lf 12013707411)) (lf 3288719399) (lf 1777753) (lf 974899)) (node (node (lf 88520954929289) (lf 1884262) (lf 88520954929289) (lf 88520954929289)) (lf 1387141674136125460) (lf 9298167940976811344076) (lf 69826438225983)) (node (lf 14966579355) (lf 17114325167) (lf 15772442787) (lf 3391773))) (node (node (node (lf 10268778629) (lf 3490133) (lf 10268778629) (lf 10268778629)) (lf 57727112241161) (lf 132506252353681) (lf 69826572574827)) (node (node (lf 46730922074117) (lf 3441021) (lf 46730922074117) (lf 46730922074117)) (lf 16040452263) (lf 1794139) (lf 1859763)) (node (lf 10404369013426501156891) (lf 1396180759026647062) (lf 12913288357382577635358) (lf 70927023743073)) (node (lf 10805829785) (lf 14295801989) (lf 108203214782563847118798918) (lf 3424553))) (node (node (node (lf 918820095555379332) (lf 3318163) (lf 918820095555379332) (lf 918820095555379332)) (lf 10994736874783114616866) (lf 51132995625029) (lf 131407411994799)) (node (node (lf 117108525670533) (lf 102264782405656) (lf 117108525670533) (lf 117108525670533)) (lf 11879702697) (lf 1810525) (lf 8389615707)) (node (lf 85837127663781805736280084) (lf 138001260044443) (lf 70925010329633) (lf 3547567)) (node (lf 2886000675) (lf 15638143185) (lf 7584161833) (lf 3391797)))) (node (node (node (node (lf 1335429) (lf 3277119) (lf 1335429) (lf 1335429)) (lf 3557105701) (lf 6241755149) (lf 7584194667)) (node (node (lf 14026940557) (lf 3457387) (lf 14026940557) (lf 14026940557)) (lf 90673421238057828838834188) (lf 103367511432038939215151126) (lf 132507192107241)) (node (node (lf 117658348617879) (lf 1523770) (lf 117658348617879) (lf 117658348617879)) (lf 417811) (lf 121510733455517) (lf 14020102025499227553852)) (node (lf 2080595991) (lf 1564735) (lf 1013431976714764448) (lf 3211543))) (node (node (node (lf 13221601413) (lf 3293515) (lf 13221601413) (lf 13221601413)) (lf 6912532515) (lf 53331750395921) (lf 139104127639725)) (node (node (lf 7748434236364146507923) (lf 3359091) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 4228243499) (lf 53332287332377) (lf 811091)) (node (node (lf 119307280490633) (lf 2064508) (lf 119307280490633) (lf 119307280490633)) (lf 12148170917) (lf 9298154428528259072156) (lf 115457138711704186097745982)) (node (lf 8191210140627843104918) (lf 1144019321196232862) (lf 7315677221) (lf 3440927))) (node (node (node (lf 1155085) (lf 3424599) (lf 1155085) (lf 1155085)) (lf 10920940888539839889416) (lf 6107603027) (lf 69826438324327)) (node (node (lf 46732801187861) (lf 3359103) (lf 46732801187861) (lf 46732801187861)) (lf 26941189365801) (lf 6376087579) (lf 8523800679)) (node (lf 102814874558611) (lf 1482905) (lf 123710025162911) (lf 3187075)) (node (lf 10805813401) (lf 21878325319) (lf 131407143526599) (lf 3195179))) (node (node (node (lf 148437157003280) (lf 3490145) (lf 148437157003280) (lf 148437157003280)) (lf 102816082665643) (lf 48933972254741) (lf 1080995317913796782)) (node (node (lf 7822122132367603810436) (lf 139648178307096) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 97318390276241) (lf 68725718605909) (lf 8523833403)) (node (lf 88521223397517) (lf 1126004372998013082) (lf 70925010313249) (lf 3227913)) (node (lf 11208532131) (lf 1044949476048404616) (lf 16175145129) (lf 3522869)))) (node (node (node (node (lf 872488965) (lf 3195205) (lf 872488965) (lf 872488965)) (lf 95119098552483) (lf 14832771277) (lf 8389533805)) (node (node (lf 7674638256168252833928) (lf 3211631) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 130303739125901) (lf 122610110881943) (lf 1085498367919587536)) (node (node (lf 13745439023113) (lf 139652204838996) (lf 13745439023113) (lf 13745439023113)) (lf 12148170915) (lf 123709890928797) (lf 139105000063196)) (node (lf 6375858207) (lf 69823216705583) (lf 1859683) (lf 3473689))) (node (node (node (lf 1122313) (lf 3244369) (lf 1122313) (lf 1122313)) (lf 127005338443943) (lf 15101206733) (lf 139104127393965)) (node (node (lf 46730922074131) (lf 3539315) (lf 46730922074131) (lf 46730922074131)) (lf 7449600047) (lf 119311441764505) (lf 2056439)) (node (lf 7969714099905612644488) (lf 4228276247) (lf 69825498701915) (lf 1148555360443678942)) (node (lf 53328528793625) (lf 12752126112) (lf 7046996005) (lf 3359011))) (node (node (node (lf 9887652997286160605188) (lf 3211609) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 1400875) (lf 12470404365078758055954) (lf 13503584176538450182190)) (node (node (lf 99516339626131) (lf 3473791) (lf 99516339626131) (lf 99516339626131)) (lf 62125695672361) (lf 16846135515) (lf 974935)) (node (lf 120409073901723) (lf 34638710399019) (lf 140202699579551) (lf 3260675)) (node (lf 10805780625) (lf 14564253893) (lf 8781695141208057757862) (lf 3375405))) (node (node (node (lf 11678236816) (lf 3391845) (lf 11678236816) (lf 11678236816)) (lf 102816082649251) (lf 12544182333624451366932) (lf 62129856946225)) (node (node (lf 2080579607) (lf 126455112319016) (lf 2080579607) (lf 2080579607)) (lf 132503030833297) (lf 53332555767837) (lf 16980599019)) (node (lf 88521223348365) (lf 33539064504349) (lf 106390194929471084095471648) (lf 3244301)) (node (lf 12013854883) (lf 181426532859980) (lf 7315742763) (lf 3473719)))) (node (node (node (node (lf 4630618117) (lf 3211591) (lf 4630618117) (lf 4630618117)) (lf 774711505958748292) (lf 15906480325) (lf 68727060930605)) (node (node (lf 1812127763) (lf 3342703) (lf 1812127763) (lf 1812127763)) (lf 1062946280693907596) (lf 9076798002144061571222) (lf 1085497268139327664)) (node (node (lf 10330573015638421454856) (lf 1835104) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 1482805) (lf 139103053717709) (lf 16980476124)) (node (lf 12819112095) (lf 11732696719070832476190) (lf 7181492323) (lf 3244315))) (node (node (node (lf 1188963496839159812) (lf 3375445) (lf 1188963496839159812) (lf 1188963496839159812)) (lf 1384489) (lf 132505178579089) (lf 1135037413930401964)) (node (node (lf 15944596496389) (lf 3219847) (lf 15944596496389) (lf 15944596496389)) (lf 11745452199) (lf 123709622493337) (lf 2056419)) (node (lf 50031738724379) (lf 7986274327) (lf 69825364451415) (lf 1148553160883421374)) (node (lf 53328528744465) (lf 5704818693) (lf 1603338648525766692) (lf 3506467))) (node (node (node (lf 95118293082253) (lf 3277149) (lf 95118293082253) (lf 95118293082253)) (lf 58827831877675) (lf 14698602707) (lf 140203907735783)) (node (node (lf 99516339658901) (lf 3244417) (lf 99516339658901) (lf 99516339658901)) (lf 11216124826914795126800) (lf 14967070875) (lf 139654554501334)) (node (lf 1286173) (lf 94905178124557991190806554) (lf 1843297) (lf 3350935)) (node (lf 8264866511433774596240) (lf 15638077637) (lf 1908841) (lf 3178801))) (node (node (node (lf 2214731785) (lf 3539301) (lf 2214731785) (lf 2214731785)) (lf 1053944579064422562) (lf 121510330785941) (lf 62129722499121)) (node (node (lf 5838725143) (lf 116559775957036) (lf 5838725143) (lf 5838725143)) (lf 16174686353) (lf 68725718556749) (lf 17114816731)) (node (lf 990879889489084564) (lf 68723570860061) (lf 123710025212113) (lf 3244303)) (node (lf 24741763391523) (lf 15705260236) (lf 16040960235) (lf 3391803))))) (node (node (node (node (node (lf 286739) (lf 3244349) (lf 286739) (lf 286739)) (lf 29140078370853) (lf 6241755205) (lf 15772442795)) (node (node (lf 5436219409) (lf 3539303) (lf 5436219409) (lf 5436219409)) (lf 59926403964941) (lf 990910679573102740) (lf 111225898279995991998988336)) (node (node (lf 118208171532435) (lf 131953475846196) (lf 118208171532435) (lf 118208171532435)) (lf 3557187603) (lf 139103322218715) (lf 2072701)) (node (lf 2214846487) (lf 11658617006051033448476) (lf 123709890896033) (lf 3490067))) (node (node (node (lf 13221568645) (lf 3195211) (lf 13221568645) (lf 13221568645)) (lf 3154452519) (lf 8707854109071898083468) (lf 110016824881924623630434348)) (node (node (lf 10403111059) (lf 3482023) (lf 10403111059) (lf 10403111059)) (lf 4228259887) (lf 53332287348821) (lf 1007715)) (node (node (lf 10805780631) (lf 139653412798566) (lf 10805780631) (lf 10805780631)) (lf 1387137825643986964) (lf 8265136760400524181660) (lf 115457138711704186634747998)) (node (lf 12819095703) (lf 17114325151) (lf 128658297348258) (lf 3490077))) (node (node (node (lf 10268844169) (lf 3539285) (lf 10268844169) (lf 10268844169)) (lf 26940786647049) (lf 1080987069898653840) (lf 69826572574823)) (node (node (lf 46732801155093) (lf 3473789) (lf 46732801155093) (lf 46732801155093)) (lf 16040583343) (lf 6376104027) (lf 1728691)) (node (lf 10404369013426501148690) (lf 1396180759831953430) (lf 123710025195735) (lf 70926889525345)) (node (lf 123705863954585) (lf 116561924366468) (lf 108203214782563847118798886) (lf 3457321))) (node (node (node (lf 918828891648401540) (lf 3375457) (lf 918828891648401540) (lf 918828891648401540)) (lf 10994736881380318609451) (lf 51132995624981) (lf 140203773485231)) (node (node (lf 117110136348821) (lf 116558433779736) (lf 117110136348821) (lf 117110136348821)) (lf 132503030849705) (lf 53332555817045) (lf 8389615675)) (node (lf 85837127663781805736280076) (lf 855786745484361882) (lf 53332555800657) (lf 3383707)) (node (lf 6644097059) (lf 15638143113) (lf 16175145191) (lf 3424565)))) (node (node (node (node (lf 1335443) (lf 3350935) (lf 1335443) (lf 1335443)) (lf 2751766533) (lf 7315496973) (lf 62129722712109)) (node (node (lf 10805715081) (lf 3506539) (lf 10805715081) (lf 10805715081)) (lf 90673421238059478307602444) (lf 103367511405016791359471638) (lf 132507192107217)) (node (node (lf 117658348609682) (lf 138550948364346) (lf 117658348609682) (lf 117658348609682)) (lf 3959840803) (lf 139103053766813) (lf 14020102025499227422780)) (node (lf 6375596059) (lf 4228341807) (lf 1013431976714698912) (lf 3375385))) (node (node (node (lf 11074183301) (lf 3342667) (lf 11074183301) (lf 11074183301)) (lf 6912598055) (lf 62128917192721) (lf 139104396091597)) (node (node (lf 1220629) (lf 3391859) (lf 1220629) (lf 1220629)) (lf 7449468971) (lf 1549291054346960920) (lf 811059)) (node (node (lf 14563877013) (lf 2080894) (lf 14563877013) (lf 14563877013)) (lf 12148170901) (lf 9298167940976408625308) (lf 115457138711701987074490430)) (node (lf 1318945) (lf 1564849) (lf 6644342821) (lf 3490079))) (node (node (node (lf 24740957921293) (lf 3473751) (lf 24740957921293) (lf 24740957921293)) (lf 10920940892388331929608) (lf 5704933395) (lf 69826438291503)) (node (node (lf 46732801122309) (lf 3383707) (lf 46732801122309) (lf 46732801122309)) (lf 62125695688749) (lf 104576584825608357357961242) (lf 8523800663)) (node (lf 120407060603027) (lf 1384601) (lf 140202833862815) (lf 3195139)) (node (lf 10805813393) (lf 15503909063) (lf 135805726941383) (lf 3244331))) (node (node (node (lf 1302673) (lf 3514795) (lf 1302673) (lf 1302673)) (lf 102815948431523) (lf 51132995510293) (lf 1144046262788374702)) (node (node (lf 7822230218758660702340) (lf 1277980) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 132503030833321) (lf 68725718605853) (lf 8255266875)) (node (lf 121506840682651) (lf 1126002723126591642) (lf 106390194929471084095537232) (lf 3326217)) (node (lf 11476967587) (lf 1044953874094915720) (lf 131957033582760) (lf 3359031)))) (node (node (node (node (lf 1409359877) (lf 3227973) (lf 1409359877) (lf 1409359877)) (lf 99517413499043) (lf 15906513101) (lf 7584194637)) (node (node (lf 1204243) (lf 3244399) (lf 1204243) (lf 1204243)) (lf 130303739076749) (lf 122609976533143) (lf 1085498367919587504)) (node (node (lf 10330320810210796666888) (lf 1753174) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 12148170899) (lf 139103322218701) (lf 16980590828)) (node (lf 86441664369572614550798358) (lf 69823216705567) (lf 843875) (lf 3490073))) (node (node (node (lf 22541129293829) (lf 3293521) (lf 22541129293829) (lf 22541129293829)) (lf 127005338427555) (lf 16174948557) (lf 1135039063399416012)) (node (node (lf 29139004465171) (lf 3252619) (lf 29139004465171) (lf 29139004465171)) (lf 11879702695) (lf 15101272279) (lf 2023651)) (node (lf 1269787) (lf 3422871575) (lf 69825498701911) (lf 1148555360443678910)) (node (lf 18143888220177) (lf 1613893) (lf 7315431461) (lf 3391779))) (node (node (node (lf 9887797112474236461060) (lf 3359067) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 32438747504683) (lf 14430150867) (lf 132507192090855)) (node (node (lf 117108525670547) (lf 3506559) (lf 117108525670547) (lf 117108525670547)) (lf 62125695672337) (lf 14832853147) (lf 17114783975)) (node (lf 120409073868947) (lf 94905178124558541550665770) (lf 1008928926708973726) (lf 3285391)) (node (lf 123705863905425) (lf 14564335815) (lf 9076843046387410583718) (lf 3440941))) (node (node (node (lf 1187857) (lf 3424613) (lf 1187857) (lf 1187857)) (lf 129205167055019) (lf 12544200348022960848916) (lf 62129856913489)) (node (node (lf 5838675991) (lf 131952670539816) (lf 5838675991) (lf 5838675991)) (lf 11879653521) (lf 68725987057741) (lf 16980599003)) (node (lf 121506840682645) (lf 68723570860085) (lf 106390194929471083827036192) (lf 3326221)) (node (lf 15235113123) (lf 1794253) (lf 7449960491) (lf 3506487)))) (node (node (node (node (lf 2483200005) (lf 3227975) (lf 2483200005) (lf 2483200005)) (lf 810740302977712260) (lf 13758931085) (lf 62129722466349)) (node (node (lf 82814444134824463330082835) (lf 3375473) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1062944631225090188) (lf 9076770979996205891734) (lf 1007735)) (node (node (lf 10330573015638421438472) (lf 138553498501216) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 33538661720085) (lf 121510330736797) (lf 2089087)) (node (lf 14966595743) (lf 12819325103) (lf 6913024035) (lf 3277083))) (node (node (node (lf 1188972292932182020) (lf 3391829) (lf 1188972292932182020) (lf 1188972292932182020)) (lf 22542605918217) (lf 16175079633) (lf 1135039063399170220)) (node (node (lf 29139004497941) (lf 3375485) (lf 29139004497941) (lf 29139004497941)) (lf 12819226795) (lf 14564368537) (lf 2056403)) (node (lf 50029859659795) (lf 1396149972701069334) (lf 69825364418591) (lf 9408965512754617893054)) (node (lf 10625473221738958618640) (lf 1459212463857246212) (lf 1603340847549022244) (lf 3211559))) (node (node (node (lf 112710479126669) (lf 3162463) (lf 112710479126669) (lf 112710479126669)) (lf 32438747488291) (lf 14430134419) (lf 132507192058031)) (node (node (lf 117108525703317) (lf 85772107743256) (lf 117108525703317) (lf 117108525703317)) (lf 97318524526761) (lf 14698569883) (lf 2056315)) (node (lf 15944730714125) (lf 105015911211163) (lf 53332690051161) (lf 3449251)) (node (lf 1335331) (lf 14027366537) (lf 7584161895) (lf 3211569))) (node (node (node (lf 3288473609) (lf 3359079) (lf 3288473609) (lf 3288473609)) (lf 1417261) (lf 990910679573217476) (lf 62129454063665)) (node (node (lf 10256777031044749778962) (lf 131952938975276) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 1466419) (lf 68725718556701) (lf 17114816699)) (node (lf 990879889489084556) (lf 33538661785629) (lf 123710025212065) (lf 3260687)) (node (lf 2751766563) (lf 1679437) (lf 15906726115) (lf 3440955))))) (node (node (node (node (node (lf 141839281831940) (lf 3277117) (lf 141839281831940) (lf 141839281831940)) (lf 24741763391493) (lf 5167947789) (lf 9224444023324234498218)) (node (node (lf 9731940489) (lf 3359083) (lf 9731940489) (lf 9731940489)) (lf 90673421238059478307651620) (lf 1761367) (lf 111225898279995991730552880)) (node (node (lf 86871620378770) (lf 1474612) (lf 86871620378770) (lf 86871620378770)) (lf 483379) (lf 123709890977949) (lf 70926889492541)) (node (lf 4228128799) (lf 11658900734477227950124) (lf 1013431976714764496) (lf 3522835))) (node (node (node (lf 10000375941) (lf 3244363) (lf 10000375941) (lf 10000375941)) (lf 6912548903) (lf 1712209) (lf 139104396091627)) (node (node (lf 12013723795) (lf 3506545) (lf 12013723795) (lf 12013723795)) (lf 7449485359) (lf 48934106603545) (lf 1007699)) (node (node (lf 10268893321) (lf 1966192) (lf 10268893321) (lf 10268893321)) (lf 11363464594523139899412) (lf 9298167940976811344028) (lf 115457138711704186634747966)) (node (lf 14966579351) (lf 140200551866543) (lf 7047241797) (lf 3522845))) (node (node (node (lf 11342585993) (lf 3359063) (lf 11342585993) (lf 11342585993)) (lf 57727112224777) (lf 1728595) (lf 62129856897071)) (node (node (lf 29139004465157) (lf 3506557) (lf 29139004465157) (lf 29139004465157)) (lf 8781505959783715651750) (lf 6241869907) (lf 1126035161941164210)) (node (lf 102815008792731) (lf 11437512784544167936022) (lf 140202833862875) (lf 1729453183866896480)) (node (lf 15100813471) (lf 1630279) (lf 108203214755541699262988326) (lf 3506473))) (node (node (node (lf 253969) (lf 3408225) (lf 253969) (lf 253969)) (lf 10994736881380318601250) (lf 46734814781461) (lf 140203773452463)) (node (node (lf 117110136283269) (lf 126454038577176) (lf 117110136283269) (lf 117110136283269)) (lf 16174686383) (lf 68725987057755) (lf 8523833451)) (node (lf 85837127663781805736230924) (lf 1126004372998078634) (lf 70925010313305) (lf 3178761)) (node (lf 6644129827) (lf 1044953874766020804) (lf 132506789404841) (lf 3473717)))) (node (node (node (node (lf 10872832132) (lf 3547567) (lf 10872832132) (lf 10872832132)) (lf 3557138469) (lf 100344827939109294114897932) (lf 8389501035)) (node (node (lf 11879587985) (lf 3195245) (lf 11879587985) (lf 11879587985)) (lf 97318390292645) (lf 103367511432038939215052822) (lf 132507192107185)) (node (node (lf 1253401) (lf 126458065109076) (lf 1253401) (lf 1253401)) (lf 3959840787) (lf 123709890928845) (lf 14020088513050138345532)) (node (lf 4228112407) (lf 4228341791) (lf 1013431976446263456) (lf 3408153))) (node (node (node (lf 13221666949) (lf 3440973) (lf 13221666949) (lf 13221666949)) (lf 10847144907794660253730) (lf 1513262256791060496) (lf 139104396091565)) (node (node (lf 15944596496403) (lf 3424627) (lf 15944596496403) (lf 15944596496403)) (lf 4228243495) (lf 123709622509781) (lf 679987)) (node (lf 14563942553) (lf 12148056213) (lf 1826911) (lf 115457101795695841518534718)) (node (lf 18144022470681) (lf 1564833) (lf 7315726405) (lf 3522847))) (node (node (node (lf 24740957888517) (lf 3490135) (lf 24740957888517) (lf 24740957888517)) (lf 10920940892388331913224) (lf 6107619411) (lf 13503521126143666995246)) (node (node (lf 83418980732527781374738436) (lf 3408255) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 62125695688745) (lf 14967087323) (lf 1040503)) (node (lf 120409073885339) (lf 12080971928) (lf 140202699612375) (lf 3227907)) (node (lf 123705863938193) (lf 15436792007) (lf 9076870068535266394310) (lf 3309867))) (node (node (node (lf 1433745) (lf 3539297) (lf 1433745) (lf 1433745)) (lf 129204227498147) (lf 12544200349672429731908) (lf 1144045712696983726)) (node (node (lf 1237015) (lf 98967321215016) (lf 1237015) (lf 1237015)) (lf 11879686289) (lf 53332555767885) (lf 8255135803)) (node (lf 121506572230805) (lf 9224227823600260169882) (lf 106389051217826615441096736) (lf 3178765)) (node (lf 15235063971) (lf 1044953874766020744) (lf 1925227) (lf 3408183)))) (node (node (node (node (lf 2483101701) (lf 3260741) (lf 2483101701) (lf 2483101701)) (lf 95119098552453) (lf 14027432077) (lf 7584194605)) (node (node (lf 1543675923) (lf 3285391) (lf 1543675923) (lf 1543675923)) (lf 792728653582860428) (lf 9076798002144061571270) (lf 1085498367919390896)) (node (node (lf 10330573015638421454868) (lf 126458870415456) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 12550824099) (lf 123709890863261) (lf 16980590812)) (node (lf 10805829787) (lf 8523341871) (lf 876643) (lf 3522841))) (node (node (node (lf 22541666164741) (lf 3342673) (lf 22541666164741) (lf 22541666164741)) (lf 95668787273890) (lf 14027432081) (lf 1135039063399415980)) (node (node (lf 46731190509587) (lf 3449251) (lf 46731190509587) (lf 46731190509587)) (lf 12819243183) (lf 14564384921) (lf 2023635)) (node (lf 32437673631771) (lf 4228177943) (lf 53332690001951) (lf 1148555360443547838)) (node (lf 53328528777241) (lf 5704884293) (lf 1603340847951921220) (lf 3424547))) (node (node (node (lf 9887797121270329483268) (lf 3391835) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 32438613270563) (lf 14698586323) (lf 140203907735787)) (node (node (lf 117110136283283) (lf 3539327) (lf 117110136283283) (lf 117110136283283)) (lf 62125695639569) (lf 14967070931) (lf 17114783959)) (node (lf 981871590655615122) (lf 94905178124558541550665754) (lf 1144037465621479582) (lf 3293443)) (node (lf 15100813465) (lf 15638143175) (lf 9076870068535266164902) (lf 3457325))) (node (node (node (lf 1140957193) (lf 3457381) (lf 1140957193) (lf 1140957193)) (lf 129205167022243) (lf 12544200349672429617172) (lf 62129856913457)) (node (node (lf 2080563219) (lf 1376296) (lf 2080563219) (lf 2080563219)) (lf 16174686377) (lf 53332555702301) (lf 16980598971)) (node (lf 121506840682637) (lf 33539064438813) (lf 106390194929469984315408416) (lf 3162383)) (node (lf 8338730055520019054755) (lf 1925325) (lf 7181459499) (lf 3522871)))) (node (node (node (node (lf 4630683653) (lf 3260743) (lf 4630683653) (lf 4630683653)) (lf 1368103) (lf 15906611405) (lf 8389501005)) (node (node (lf 10134659219) (lf 3408241) (lf 10134659219) (lf 10134659219)) (lf 1062946280693858444) (lf 9076798002144061472918) (lf 974947)) (node (node (lf 88520954929301) (lf 139653010145376) (lf 88520954929301) (lf 88520954929301)) (lf 11363464594523139899412) (lf 139103053717661) (lf 70927023825007)) (node (lf 10671579287) (lf 12819325087) (lf 15772475619) (lf 3326235))) (node (node (node (lf 92918464454789) (lf 3424597) (lf 92918464454789) (lf 92918464454789)) (lf 57727112241189) (lf 15101206673) (lf 1957999)) (node (node (lf 46731190542357) (lf 3391869) (lf 46731190542357) (lf 46731190542357)) (lf 16040452267) (lf 15101272217) (lf 2056371)) (node (lf 50031738740763) (lf 1396180759832051750) (lf 12913153249393756520478) (lf 70927023841393)) (node (lf 10625756950164884652048) (lf 14295867589) (lf 1603340847951675428) (lf 3375401))) (node (node (node (lf 95118293049477) (lf 3211615) (lf 95118293049477) (lf 95118293049477)) (lf 58827831894059) (lf 981902380739747986) (lf 140203907735727)) (node (node (lf 117108257235077) (lf 92369177608216) (lf 117108257235077) (lf 117108257235077)) (lf 11879702701) (lf 16846119067) (lf 8523849851)) (node (lf 51129237069845) (lf 138001528610971) (lf 53332690051105) (lf 3482023)) (node (lf 2617548835) (lf 15638143173) (lf 7047274537) (lf 3309873))) (node (node (node (lf 5435957257) (lf 3408231) (lf 5435957257) (lf 5435957257)) (lf 33538393350187) (lf 990910679573217428) (lf 111225898279995991999184976)) (node (node (lf 87421443301523) (lf 1409068) (lf 87421443301523) (lf 87421443301523)) (lf 434227) (lf 68725718491165) (lf 16846250171)) (node (lf 990878240020267148) (lf 68723570810925) (lf 123710025113761) (lf 3293455)) (node (lf 29140078338083) (lf 5436448837) (lf 16846266603) (lf 3473723))))) (node (node (node (node (node (lf 1204357) (lf 3326269) (lf 1204357) (lf 1204357)) (lf 3020234789) (lf 7315628109) (lf 1941613)) (node (node (lf 10805715085) (lf 3441003) (lf 10805715085) (lf 10805715085)) (lf 90673421184014633310388236) (lf 103367511432038939215151174) (lf 111225898279994892218925104)) (node (node (lf 117657945956498) (lf 139650057355316) (lf 117657945956498) (lf 117657945956498)) (lf 417827) (lf 139103053766869) (lf 14020102025499227553884)) (node (lf 6375612447) (lf 11658900734477227884572) (lf 8302034753247350751392) (lf 3178773))) (node (node (node (lf 11074117765) (lf 3260747) (lf 11074117765) (lf 11074117765)) (lf 3154436131) (lf 62128917192781) (lf 132507057873069)) (node (node (lf 14161240211) (lf 3539313) (lf 14161240211) (lf 14161240211)) (lf 3154468903) (lf 53332287348761) (lf 1007667)) (node (node (lf 10268876937) (lf 139654083887216) (lf 10268876937) (lf 10268876937)) (lf 1387141674136010772) (lf 9298167940976811278492) (lf 115457138711704186634616894)) (node (lf 14966841503) (lf 140200551866527) (lf 7315677253) (lf 3359007))) (node (node (node (lf 756688309946753156) (lf 3408215) (lf 756688309946753156) (lf 756688309946753156)) (lf 10920940892388331929636) (lf 5839167571) (lf 69826572574767)) (node (node (lf 46731190509573) (lf 3539325) (lf 46731190509573) (lf 46731190509573)) (lf 1450033) (lf 6241869851) (lf 2023543)) (node (lf 120407194837147) (lf 1482921) (lf 140202833862871) (lf 3162371)) (node (lf 88521223381137) (lf 21878194247) (lf 108203214782563297027211302) (lf 3522857))) (node (node (node (lf 385041) (lf 3440993) (lf 385041) (lf 385041)) (lf 96218878664867) (lf 51133264076869) (lf 1144046262788374758)) (node (node (lf 6641530511650192507012) (lf 1245208) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 11879686313) (lf 53332555816989) (lf 8523833435)) (node (lf 88521223397525) (lf 1126004372998078618) (lf 53332555735073) (lf 3211529)) (node (lf 87650737709102135901454371) (lf 972891882010476680) (lf 15638257833) (lf 3506485)))) (node (node (node (node (lf 1089541) (lf 3178821) (lf 1089541) (lf 1089541)) (lf 3557072901) (lf 14027432133) (lf 7315742765)) (node (node (lf 14027202705) (lf 3162479) (lf 14027202705) (lf 14027202705)) (lf 130303739125925) (lf 103367511432038389123694614) (lf 132507057856689)) (node (node (lf 18143619768341) (lf 1736788) (lf 18143619768341) (lf 18143619768341)) (lf 12550840499) (lf 139103322218709) (lf 14020102025498287898684)) (node (lf 6375596055) (lf 8523341883) (lf 1013430876934635680) (lf 3424537))) (node (node (node (lf 13221798021) (lf 3178833) (lf 13221798021) (lf 13221798021)) (lf 127004935774371) (lf 1513271052884082704) (lf 132507057627309)) (node (node (lf 29138736029715) (lf 3506547) (lf 29138736029715) (lf 29138736029715)) (lf 7449468967) (lf 14564384981) (lf 13651140118577370775602)) (node (lf 14563877001) (lf 99517749035156) (lf 53332690034775) (lf 140203773386943)) (node (lf 53328528793629) (lf 1450145) (lf 7315726373) (lf 3178785))) (node (node (node (lf 42334217805837) (lf 3539287) (lf 42334217805837) (lf 42334217805837)) (lf 11342766245) (lf 5839151123) (lf 13503584177088541573166)) (node (node (lf 86321931657363) (lf 3441023) (lf 86321931657363) (lf 86321931657363)) (lf 26941055115281) (lf 14832853203) (lf 974951)) (node (lf 102815008776339) (lf 1531963) (lf 140202699612319) (lf 3252619)) (node (lf 15100813469) (lf 14027382981) (lf 9076870068535266394278) (lf 3326251))) (node (node (node (lf 1433759) (lf 3375461) (lf 1433759) (lf 1433759)) (lf 129205167038635) (lf 12544200349672429731860) (lf 1974385)) (node (node (lf 1677910035) (lf 116559507521576) (lf 1677910035) (lf 1677910035)) (lf 16174686381) (lf 68725987057749) (lf 17114833147)) (node (lf 121506572230797) (lf 33539064504365) (lf 106390194929471084095537184) (lf 3195149)) (node (lf 11476983971) (lf 1044953874766004360) (lf 7449976939) (lf 3424567)))) (node (node (node (node (lf 4630585349) (lf 3342661) (lf 4630585349) (lf 4630585349)) (lf 99517413499013) (lf 14832738501) (lf 68727060930637)) (node (node (lf 1812111379) (lf 3309935) (lf 1812111379) (lf 1812111379)) (lf 1062946280693907620) (lf 8191327264458147414166) (lf 1085498367650955440)) (node (node (lf 10330573011789929414664) (lf 131956428636256) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 12550824083) (lf 139103322218653) (lf 139105000063196)) (node (lf 10805829783) (lf 8523341855) (lf 811043) (lf 3195163))) (node (node (node (lf 22541666230281) (lf 3277139) (lf 22541666230281) (lf 22541666230281)) (lf 126455112851618) (lf 132506252353741) (lf 1080994218401956012)) (node (node (lf 46732801122323) (lf 3187075) (lf 46732801122323) (lf 46732801122323)) (lf 16040468655) (lf 15101272277) (lf 2023603)) (node (lf 32437539397651) (lf 7986470951) (lf 69825498701855) (lf 1148555359906676926)) (node (lf 53328528777233) (lf 5167947781) (lf 1603340847951921188) (lf 3457315))) (node (node (node (lf 95117487743109) (lf 3490139) (lf 95117487743109) (lf 95117487743109)) (lf 58826892337187) (lf 14295916691) (lf 132507192090799)) (node (node (lf 86321931657349) (lf 3211649) (lf 86321931657349) (lf 86321931657349)) (lf 11215841098488869093392) (lf 16846151899) (lf 16577781975)) (node (lf 981886983952621714) (lf 94905178115550791936065562) (lf 1144036915530088606) (lf 3326211)) (node (lf 15100813457) (lf 14564335813) (lf 9076870067985174806694) (lf 3522861))) (node (node (node (lf 5435957261) (lf 3506533) (lf 5435957261) (lf 5435957261)) (lf 1053937981860438178) (lf 121510330785989) (lf 62129856716849)) (node (node (lf 5838659603) (lf 139649252048936) (lf 5838659603) (lf 5838659603)) (lf 132503030800529) (lf 68725987057693) (lf 17114816747)) (node (lf 720662262378037388) (lf 68723570860077) (lf 123710025212121) (lf 3211535)) (node (lf 1351717) (lf 1925339) (lf 109412288176133265261609002) (lf 3359035)))) (node (node (node (node (lf 10000343173) (lf 3342663) (lf 10000343173) (lf 10000343173)) (lf 2751782947) (lf 14832738445) (lf 8389500973)) (node (node (lf 10403094675) (lf 3441009) (lf 10403094675) (lf 10403094675)) (lf 1433647) (lf 9076798001593970114710) (lf 974931)) (node (node (lf 10268893333) (lf 131956831289446) (lf 10268893333) (lf 10268893333)) (lf 1387141674136125476) (lf 139103053652125) (lf 69827243663455)) (node (lf 12819095707) (lf 17114325179) (lf 15504007331) (lf 3375389))) (node (node (node (lf 9731907717) (lf 3473749) (lf 9731907717) (lf 9731907717)) (lf 57727649128487) (lf 16174948497) (lf 62129856929895)) (node (node (lf 29138736029701) (lf 3416479) (lf 29138736029701) (lf 29138736029701)) (lf 12819226791) (lf 1008925627905638552) (lf 1859795)) (node (lf 10404368998033204142098) (lf 1396180759832051734) (lf 12913288357932669026334) (lf 70927023841377)) (node (lf 10805829789) (lf 13758931077) (lf 1892455) (lf 3408169))) (node (node (node (lf 112711552966797) (lf 3277151) (lf 112711552966797) (lf 112711552966797)) (lf 10994520702001000833058) (lf 1744981) (lf 140203773485287)) (node (node (lf 99516339626117) (lf 94568200896536) (lf 99516339626117) (lf 99516339626117)) (lf 132503030849709) (lf 9224371956933029675162) (lf 8389615723)) (node (lf 85837127537679366701088780) (lf 102816351084699) (lf 53332689952801) (lf 3514795)) (node (lf 2885984291) (lf 14564237449) (lf 62129454243881) (lf 3375413))) (node (node (node (lf 3288604689) (lf 3424615) (lf 3288604689) (lf 3288604689)) (lf 59926672416811) (lf 972894631594852500) (lf 111225898279995991999184944)) (node (node (lf 118207768879251) (lf 116560312827956) (lf 118207768879251) (lf 118207768879251)) (lf 3959857203) (lf 105180088500219139439820828) (lf 16846119099)) (node (lf 990879889489035404) (lf 68723570810909) (lf 123709890961617) (lf 3326223)) (node (lf 3020202019) (lf 6241787981) (lf 15906726059) (lf 3522875))))))
set_option maxRecDepth 524288 in
private def p2295018 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc40984787859a0b541ccc3990f0e01a23bdc8950ef50da621582d50d090d8e1b486bd06c52ad617e8a1e9567134c558817700ba275a558c4d109a60d9a4b2c43f12c92abe3178694955b1b743934aab87120ec2554c39f07612a9e2f186590d2d14a60ac8528954b195431386949547278c03882dd07612a861e584948f870c8c3e18246953f0e241b24a9d8d5211942dc4a9b888e11ba54cc63d0d2d1f8e36e87e2952f1a5c34c841d152b17e41fc4a93899e133424a4a91882e10441f24a8f8712287a4ddca630eb60c7a4b3c2fd12cd0bce17989ba8e7302ac19047378e721ac439b4a8d8d4a11b2295c4470915149629583f30a492a2e350869f14f1282619087e38fc628243854a898c0209da543c21104d60a52542c26b03e92a0e0a4817895030bfc1b9832494ff1b7439f872694fb01640e3817e8e8f22dc3a38004902722cc409476991661da24d8c56f109326c44244a7b85fa02ec5384a79864229de4b8846e94eb1b8c539c4f70e1520ae41583f094e30c844bb811294db12a40618a6c94df0c3c19749758412178412647e18952030c277811b12ea1f8251ac5930bba286c51a85b694db046c4bb832094d70bf41a04a698d6a11ea533c453095e11f24e4c3731391299623f86c3065d298e35386ab0e1a298643a85b68b3316642cd893894bf13bc2374a5d8d4a11ba52dc2fd1431296607880ef128d295e104895985fa0c8a41dc37312b11f863f0883b14ab0c8c356846e937f14b424f47c3937e1f0a529c70d14a327f42374a4f8e1229364c78686949703cc368833e9493072c4e04a4785da0b7403847d985ae1f6403449c3836a15d243ac9c310e91e5630887088f1f22d43c747618ec21e523bbc77700d10c7617f8209063a29164bb811a9487164c2e04a4192820c9251fc6bb08f604ac24049338342055a3b1c7630da203cc499475d8eba1f0a51ec00b04f128ee20984110e311f0645a87c094731bbc4954825904a0fc251bc975107528d643887be9467157408a4a318b721aa42384a2f818611c2516c1b5023528ae0e48719084205fa514c2f50d3121662f48698840b0814126482790b21d4e1f88753104d289e111838b0679289615c81ef04f11e4e43587928eb71f8c3f2875b0eba230443a8a238e1a1a8c2db4a2186de0bfc4b34a1f8d9e089419e49e58dc61cf41c786cd13ca1c2250ec5b70d461c2250dc5dd044a091a422c8cb108928661be831e942f027c404c4d302a91e1e3bd8895101102360cd808d00e1033600280cd0e8e22dc3c34a158c4a1a424b9c9730fed232646488cb0fbd284e4a688ba85c70b8c03849cf8dde273a508c2f905ca01c2410c43f00e10ade04682b700e11d263a4882107e1283e2c985b6941b10ac3434a0b8dba1c22504c8b51181281e2fc866b05860af41b2472b888e1222394c72b0d361ca2502c6e906a5280e35086a70e4d28064a0831e93ff082448249fd918220f645a883c93f71b341c7833e93f3190c33e49f78796127a3d1c82307e11d7e3af87a293eb09ac1b549f381b627c628e845308f927061cd89c093ab14cc393419986ce0dac0cc89d493df0b6c03849ed8976036c09849eb8d7e11f24f4c6f10de60fe24f3c4c9098e15c24f2c727131622ea4f1c3a1074601c24f0c74309de15d24efc97108e12776135829693b71b0c1c4836693b325c419249d7862e0c5400649d5857601c24e9c213065d1e8645f87a093a3106420b8710939f1964399481d912a20724e6c3cb0dae126a4e5c6dd0c3e1c224e4c6e30e15271e3588366938b0a2c4de87089387228c46149c1873a01c24dfc75d0fc91e963b087a4937b230c3eac8a30fa926ee170807093732274438c8bf10e126de1c08375121526d631687129367115423e43eb87da0fac20783c293631d6c43349af86fe13dc0b249ad8696239a4d5c37f09f61c323cbc8b90f2d269606a89a491f70b9c17a88fa8f9322e43e449a9869623d24d3c4bb121d269622b80a890e722d443949a3896a244a4d0c2f50d2d267e4c58862933b105c38c499b929a1ef24ccc38f0e4d265e08a87eb8fd6232c3c5499580d20fc43bb88b91045264e28e871493231bbc389486990d621a245ec56f117a22fc432498f92a622724c6c98b113521fe45a887e8feb1d843fa498b919623224c4c19d014604124c3c5330add261622984989307147438b4981919e1fbe45a87ee92ff233c4bec8b510911fa63b087e892f7114c24a4979822e25de3f08975917e1e324b9c8cb117525c642087e692df13ec38548a991521aba4b6c06900761dd445b876492d7038c197477f89c21c1a3acc0690eb21dfa4b4c4f70add259e101831e92cb0164048496386fa2586106831e81fb03f4054495f84120c7a4aec2ff0e1a0c844adc937118121063af884092b30bfc1904957806202424aac29d053207ac13c4953917e22f24a8c6cf0b26081c11285b70b86253e437887b919621ea4a6c8cb0fd5252e003800b043107b60f685a2929305940b0804d026e04d44a3c00500d21d2c45c8776928b05940b08055026e1dc43a7c0050e9b1d3c3a649438b6e25063f2893f914621d249ec2fd064124ee45f883a927300141f8874d1166209249bc75b0fc524d6371870892671fac19f4931917e1f823ecc775116e1f62497c35b053124b611586450b8513d621384f50ae9) (q (ReplayFast.packedGroup 6 0x2e9e1c6838b0ea92e9618986c49747230441e84749743165459946578cae1a525cfc183031e15ba5cec8910c992e6e186844b105125be371837912dd2e662ca85b4944f0c145134b81860a03c45c04b97904a165c3a74b598f462dcc5ac8994972b21c449d83b9041628c25c9c305171d2e461c78724971f0e3c1ac47dd8fba0b625c6c44908d9209e320872489ff209c27f4b8b83120d525b8c4f90c2f185c38349f78b2e2dc231fc6d713ed170631f85c097132e1c3a78205806a08125c3c1f9043e091a5c2c33d15d20cfa5c1c035041609325c0c38d067d2d5e5a68b570c261e8a5bfc6130c1216cc4158757089602c42384b7d87fa10b25bdc2cf04992de601b81b302350a1e029828696ef0b1c1d84b7585fe2bea5b9c397072a1dda5b8c1fb0b6d2dbe0db857496431a1c590842b0eed2db6271856e87ff0ffc1fe847496d72d9c3d14b69884e13b42b54b6788de100c2384b658e961eea5b1c44911512d8622484c308dd2d7e22484e30a62132a5a3c4c916bd2afe374818f168d061e0c281870e4d06f655f81bc96bf02643a64b5d8dd214dc5a34b218d0e19fc2138b2096b71ba41c88b598c8e1c925abcb4d0b7a0ed43d14b558c7a173a5a9c61310492d4632186c90e452d3e04f80ea969b18242ca85b696971124271846e96931904304867e968f0e4c3934b4590d21f125a1c17f004e08625a0c5b7048e164410e85ce931b263433f4b3f8062046a517c5b910f221dc3f4884106461ab45174b3d826e0d5a59dc81b06020f1c19185c11673214c3f24b378b2617742db4b35885e1d244174b33840e16da598c8450f152cbe4dc867e914b21a44524b2d895202f4278846e96571ba44ea4b29801203a2593c6e9163d2c961d985b89647138c276882a964319043d149d58d96275258fc6c90c861c923d7c0f3088e12943f687f312761e4c426846f022e045440584c3006e061c0de853f101a1eba58ec75510360f2258dc6cf044a177458d4a3381e6111c25487df0fce21143c9884114652c6e2c985c49467202c519846e96331c64312862b07f22c5e3798714962b18b438c4b1391660c8a588caef11f92c3e034877b0f9a1e6c130813f06b12c36298853713292c2e01b81b902352c2608d8115006e29622cdc2550b361eb2583c03504912c1631e89508efb112c077877c96070b3c025828a9603112c2374aff8d9a088c323833d15fb260439240d181be03440064afb81860c8257cc0ef02292bde213899495eb0f1424b4af38be6001600287cd04c12bc61c786cd060a27ec574833c95df1c5438c86f10de62bb631883f895d3088c5744aeb84a6251a574c21f14b12b9e1038a3495cb045c3f589fa95b71fcc426848a95970b443434a898d9a0cf20cec6d30cbe1732051c19d0146042a4e3c0590529232e35d847c917f09ac4b283f891730c5c56583f8916f10f404848b585fa221c19088b392621fb2458c043087e0242180c30106061d3a457c8ad159a0a6420d8480915b107420c848091571bfc440836691471bec1b2403d807a0242450c2dd05da223244ac5951151223e35b89c6911b2704038814506c5222e18a836a91131b0c240488785fa0cfa442c2fd067917462e886b30ba922060a9800c90d70a64430c62707f1202e3688a888eaf202c3ab48079016201a3e7c80b0f9d1e76405879c8ee7202c3b9476b90161daa1f8c86107e101a64308068800b2184002483390c220ca3a8c8950ea1205644a8814903722cc40d47a391721e8a3a5c8b90e95216e45c888c902322e44084801917220023b7c8b90edd1dd645b877490af22dc447480d916e216a0c9c80d0325026e406809a8f8f20343e347d7901a1f5a416c8b510591eae45a87aa905322fc41447b1917e1ec23d3c8bf0f4d1fe645f87f88f6721ac3d9478190d61e023bcc86b0ef12136435884c8f6b228c3da47a991461ea242ac8a31141214e45188808f6f232c3db44cb9196132a3d6c8cb0f591e0e46587828efb232c3be46af915e1aba41bc8b10d5d20b645686ae905322ac35745f7910e17da3dcc88b0bed1ede44285f68f6b22242fb44cb90a6132a3d9c85709951ec642a84ca88a320dc228440d905a10321f8c82907e1079e3dc81e68f5b1ec40f347ab8f6a079a3d4c7b703cd1e9e3d981e683271eb40c947858f52064a3c1c7a703251e063d5819281371e1404d477d8f02026a3bcc783013501a63be80688eeb1dd403447558ef201a2002c75500091d463a880048eaf1d5c002494986ea25224a8c5dd12a12a262528ada9457147c515492d8d9e24b24fdc30513f5285e15e8a8882db05b450b4ae38c862b862c985c295bf29743854add8dae0f2c2e64adb888e03cc244477b8ef601a224ec4fb09392b6611882c48e971d2c002426d84da0a5a56bc12701211ffe40687fe95ab0d543ef87f791961fda569c6ab0b6d2b4617480709153232c45442df85e20b7c0384acf84d60d924b2c6fd06c91e6602189648e9b04fc002874d0f31208e1f8864d104622e44484acd883a107c14c4a5194a21c2a565c6fd04de0d92564c6550e652b1e208841d0d292b160f886c4958714ec29c899495832a742364abf957e01a20ddc06903762afe3ba88b70f5d2af6036806b07512aee06188e89413197c399449d86fe03245044497892e1ad424e4ab98dae0f2c24e4ab781da) (ReplayFast.packedGroup 6 0x1df22d0c5a117a118ee277873f0dba1c2c45d898b1782128c42284470d9614cc24388c1107a11b4462886913aa0ac4395818d0ade15ac040875510360f241fe8775105e190c21746358c6a0fd431d4b218e822c82620c42b1881300e3a08c0297c71aa45f1498f8e86263a087c4a3021d2fee3688bfa97b7032c5ed4bc98e7a2f22507c6bf19410d1637483448bbf177c5074c178012305a45fc315117d29d61bc8a748b370c2c2cd477d86121df215dc6ff05752f4618a8bd096bf1b9c5af4c538bc6314a576c62915d906762ce819c916f016445b45c18892112c3ab881f10560f1c2e04c37806e00d461b4b1385fa030c58983409967292c658c7f5106d32be03c896c995b1f1c1234cab8bba164c11282fd041216e44378879129a21ec3f487c7068222142e1831f048e092407c82b106e601ec1cc4ca984de0daa653c6290e2532963a1870e994703cc2538be8915721d4386467992b61c3a33bc6790ced108e487845312250a3602b8007005e0084146828f06ce0244211816b02a91246249849107cd07ae1cd836b03d609da15dc153062e002c00383f711560aec1b54bd981c20032577c5330a622f6247ccaef11f131861008c609373185464e89b913f1328623d847d005a02740064c9f8d86125264ec20d0c2a31fa3dac7b511a131ee63d88cc993709643db4c2798ca309a64cc1a7093d325e22384fb017a294a520c615041a290463f4bb98e1a230441e8873177132561be820d0649324e509870699230ecc647c42500620fa24c7c61109de19fc4c7870696570e3c5954c8d8dea31c2645c4e10e29322623e8c8781aa003215dc2bb04ed32163088c7e99071b345b98777190314dc3934c7f8b26176c2db4c798c221b7463c4c7d8d922b8a1a2c6cb01e60e3c1a2898113a931e638386c918f131ee4a989ca98f3190c45d887b18ed0d16182838f068931de2c985db0b8519de57b86770f6d0f562e783d50bad31d606d84bb09052476412825d0ea9008e01183c2923713ec5d74917923a246c39e891695a3032405d88e2856b0ad45684c7389ee22f2539c6dd14e531c6187836698df1a943914ad585fe1b8c56a8a1898db18ac31283f88bab1b5c2f383cb0ba931ae1ba835484db189c1364c698782299261fcc3f0681319e52e870698cb1b7c306870898c71aa42da4c618b662dfc224847098bf139c298856e972f16545cb4c5d8da631724e7c6ef18961b4c4e78a1107422082407c747101e0eea62ec66507421cca62dc2a50542170a62cc6d3139d315e100874e98ab08242de4279853a0a543138278989f072c6274c538ca6167456e4c518ca616742e74c4f837e01c2553c17902ee107c0314821954e312c4104c4d80f601f43434c4b8cb21b4c39881a70e65312603e80790ae5311e351870c988b0bac3494979894a03cc17e80c312f22bea621c85d0a7d31060dc82d502321a1c42a8790928f088c10f8946987f08ec08b4c3d834a041261dc94d10f60d042e280ed078a126a61cc547092a125c35d845b020a068c39a4c37979a1dda61ac4cd152d267e393899f0add30ce30681fb127126364c687249863045c617c0b101821d2a616cbcd06812bf636685d30b9a087431e8afd110930ae1048a349853262c58f4c278e161c2420384e51049309629a852f1329308e308820912ea1efc498887115a72b4c18f4a0f8c2208245074a4d949a1c3a610c5b5183f1a8c3834a778d4a29da60ec5e10412091a60dc25f0f6d30663238641132922f645e870a982f085402e829d052a17fc13c4c15836a25a2609c3b31823138423d4a438bb61b243218a4295c7176c5714c0f876616d24cbc997110d303624d8495034a02740824c0b882e0f0a5fbc7f30fde21344678bf698131dd43b6805298031b946004c07888e121a5a9c60916a53016229847a9807190c58f87290dca2c32600c6e713292ffe283847c97fb1b9c3914af788562bda5fdc0f3094e292c356848897f31aa42dd4b3784122cda5fbc4890d4a27525fac3c509192fce356869f17092fc630a867e92bf0bf44af49f98e8227e23f5c3410fd6045a5f7c44708de121c49d884697db030c45a4a2f818628ba5f5c489166204525f4c1b502292f9e361847c97cb20b44604be38d3e111c22585c50e9620641e34bdd85722f725f0c20f06452f6e00a801717b52b3e18a8ace97bf0c5c0a48366976b292c5da880a97bb07bc13b42e385ee0b8a517c209145e1aac3548bdb93be0c8a5ecc3c710362092517c209145d2f5e0cb81048217214c3f840a5814a042a0f8c6b70d8217342eb85e703e208d25eac0350172046a5e9c6a70e492e863078ba097a309d40fa4bcf840e0b4430a8a34979b0c1c184874a90230eec4088766955f0bc421c8aae936312a44d8880a97971aec24a4bc99416263c33f4bc78f1e219a5e2c2ef07612f0e5df861f127e230c3844bc18d9614cc3914ba38c220824384895b063d25be05e84fb174625ba5dfc61f16652ef61608234977728dc08b4bb98b6a1aa423645f186aa02641a983550be22ede09f879d1055293e30c82d1149d2ed642687f2976712a42778ba30e0d2ec6189831100192ebe2528a9a93c312a421581b913c12eb609a81ad02c1043e27784470d9614cc52f8489021e15ba5d5c38f060a2cac4c08a4a975312a452f4b27860a0e3c50f8981164d))) (q (ReplayFast.packedGroup 6 0x32742ed8b2e9117049c0048071028a2a9a093c8dd024d199e0c6811486bb335463f40eb8012002c08f80ea824f0d741fa82b5001209ac6798315001622844518299052a2b3431784130426199c09389c1039605fc48b80ea824f09ac67988a1052a084c0f4835d0532104c56682b50012002c162888d189e02440bf812701d50d761358cf306ba33ba3d9c99b14350d76679826b001227d41fc888b028a27bc45f838919e20c54474835d1142228c46e829511ee23c40fb86dd0e7a1ecc642435d99e609ac1ae8213116d0d76679826b11d217841ae81f7116f228414a435d91d200244fa83f90c0e33cc13588bf071217b467882b5062a076c45088a311ba0d744e047b3985221ba1aec1cb00e61ecc63f8a7d0b7a240448689230d561a7435183b9076a1cf467c87ed0f7e22744668b8506ba1c9c4728cd9116e24523d9c86f13161ecc48088ed120d1ece43c87e910de23cc4918cff0dba1eca479c94d156923b636e873d163d23a600489f507f2189c3038cf304d6222c0a289ef117e0e2447988a111ba0a54676891f03ee084c2c9890319d216da1a1c5e104160ee4673433b86861a8419d48e38fca24dc49f88c1143922de02188b691bb084447a891111d20c541358cf3056a33c445082950426238c476855911ba07dc14c8607114624140ed895905fa24ac48787df0fce1f9449b85e10e7a1b344c5875d127e23045b88b4d19ce1c1c23083b909c213a40bd8b57105604cc42e87570ef203dc07a8b590a7a0b5455683351839244600489f504d62284679886b124923a618a826b19e600244fa82b519e208444508295042621ac47688dd1146076c055817f159a0fe445f85ed138201cc47a8925071224143d9c7b311d21cf455d891091d30bf42f080ab02fe138414a81f70532181c3838cf911821fb4466887319ce29f400e869d19fa2e1419f88e9012a1c9c0c789468f670bf42f080ab02ee04cc0bf84e1052a07dc14c860702b20434493870719f2230446287ed10e6339c53e801d0d3a1aa467e833f012a03343ab8947076a063c3d9882a924f1cf449548ed91461b7449548e391ba00244fa826b114208446798295042621ac15a8315114633c438188e302fe02ac47686a30dba249c48388f70bc2295c4a08a7c922f0ec456b89c091db237415a800904d633cc4508295042627d4678870311c605fc05583151146084443589170532181c47a890f123213bc38388c70fd2295c48248e3959a148246ec00913ea09ac450821119e60a54109886b056a271c18a88a319e21c0c0e781c9189e0e6c1628acf117e18f436d83fb122e249448c829503ee0a6430388e311de23b452a88dc91c70a540fb82990c0e33ac47488e30bc213bc4c78707117623044c58873169a29f466c869d0e4533ae482890f14ab030c27784a90e0e231c46087e9107a295248bcceb122e249a682c9770229245e3818743122d33c600489f519e22bb44944d0381e6122a67ec6ab0d3a0cf2678c26b19e633be450829894931bd438949578186239a1aec299052a181c0fb8687049a10944ab42b599e224a41358cf306ba0a64303800913ea0c5467782b5042221ac52488f50712241449285e111462704495807303961b7439e86cd05fa2bfc67c87ed119a221444387270e4a063c320877b0eb2217c67e8707118e23043f4887314ae315400e8095128d33f60c784e1098605fc41580db09e6239c079853c99f324c44a98a570e0e02ac270817e949309ac5244cf3801227d402f8cf3117d0846117821093df2a1c174c2e913dd29f614c82950c0e07dc2db42b584d60ad4524cacf001227d445f86bb149222844574a4984d60d8c0b3826b06c6051452383b086bb09ac45042b599e6292467c819f06ba0ad4543435d862a33bc6798a4919f20d7467e826b14f934064928611125129f668188a313820d3406d8a7d09c223d44958921124a34044944d038dea264a655c6d119553406112877499ff295c4804cfd862a09ac1b2836b033e33cc00489f505be21aa67dc6dd13a933e6135800913ea05ec4458cf78a360fe267ac2fd149533ce02c89c099e300244fa86f50a3a2bb438b486b853218bc4354cef842625aa676cced0bba178448f4ced91e6176c4784ceb8e7e245a674c2fd1942287a673c6110b7933961de851b08f5271e0f481ef0466271c4464ce38e26107438a4ce18d361c22544c38f1511337e4bb832693eb053437f89d713e92a8e0bd8059154531860618be118c20c8a66ec0c308dd2e560608b9499b702c45804cd985aa0b3458648a3873e228a66bc39b06c533563218b2e99a71a5c209869299a30ddc1068ad4999f13bc23a49c58c3e081c4e24ccd857a0d8a665c72705621c8a664c1b9006e046244bc069112d331e37e8cc5873609cc1b24ac98dee2b22633c93b12a6319a661c5e90d2533062ec8692997f24ec52a4cbd86fa187c1068a8091171bf44454a818dc62a044ad870c997709a414a49658bfe259265cc6250e2532de30e84f30e1d32d636985d10b9a1ae42cf8c5d0469084618a859f04222a1263cc5dd18f132863fa887887d7011c1f54c798b261b3c1128a57167217125aac21d16a9310613786270ca61812611c4f10192111c2518a7886db1bf42ff836c96b31b345ac4bd1806e31023bec5e11845043e39f810e8eeb1cf463c472b8162) (q (ReplayFast.packedGroup 6 0xb6c65d4ce190e216e266ac6110bc21c1c43a8c54996b1fa44af419f86ca067c1b54c9f95ee1934411889908521d6238ec71d10512c0605b8b00833f067c0aa4c8b8dd223b44c0872698b30c5c0a48ca907f131162258a7895c308945704c17844a23b2603c2a1054a2f4e5e9833c93bb084c4ee4b6d84162db25efc217065d2f662ee8ab50b261fb4498887114ae11a42dc4bbd80fa15d25d1c6b7193d2e2e064893c924f249c1e446c7829a1b1a2e6c5d30b9a07a45de4b6d877216e254dc20d064d28ae251890e921b243424449e38bd2278a510c6a70d463352504c84111a5278e21f83ec89b709440fa445d89b61172377c2cf0ddd273e2c985dd177d264e2998488917b14c45b646ef98920932363c50b02f117c627880c9153512462998c06838307ec3a7419d971617c2010c021005e0fa2090cd07033a239c36386ef12521b34495899303a207240ea81c113e6278c47589190cca3174406873706fe1ae435d86fb0df20fe42a989090242249450885e319a5048629684f703561a6c363874314ea22f446284a110d215c421283cb139a175c07f8121046612441df800c9327067447386d112260d2c47a86cd12561bbc49489cf073e24241b98992939f067447386d112260d2c47a86cd12561bbc49486c71412264e4af87e5127e273c4c94a0987620dcc1be890911fa1bec52385510e69264666983f8901b1bdc50446ef833a239c36889a3063206744738cff069623d44ff86d1122628ac67f8991073e24240ce88e70dde0d2c47a86d1122621e43f48a21101a23f2515c8f519da264e5d18924932326444878319033a239c67f86ef069623d44ff86d112261b1c3998c590e6a197c492854d07f2264c52b87e5127e33b24c9c0ab019228ac4754991863206744738cff0dde0d2c47a89ff0da2244c363899112be264c3f283f7127e33b44928aa998da1c4a551c61b009e0a2a550c2f90d31273e2f089ce95170dfc4754a6194c21c224f9c1d1038201c24f7c5e5188927ae47e862f10c1267628f88ea93271bbc22989f508f60f2c4e88cf712f52036406871291d3108c23f480d8d8e18c431483f90a9a116455044b1896227ca3ccc0d7019e0032350c2f1038e1e62047c691011e1a4a21ac80d0ed90676683819d0d9a24ac0868d0b096623a215ac0d317b106766838cff1326243c06189190952322c0ce8a8b09c213bc38a8928833b33fc4c9890f018624642548c8b056a1a7c350819d125232d45d4837306fa23ac421890911fa1fa41cf821117be0b9c191800d03ee017414a8269189e2aa20cec6c7056a33fc4c9890f018624642548c8b0da2244c0868c5d0632179c1e5819d086a1cd41d1839f13c60bcc484837106de23ac47e8c4f0a3e305c02c8aa3169e05fa21ac5510a9a01c41fc8045086a0fa420c899c8a3f142c28f83f89327341c6858cff12320ad44c9892913de04343638ce10bca196422984af079630344f54ce192520ad44928d010e86338446387e9127a02ac05d88eb08a612bc1e585e719ca11f40ce850907f133de2a683f893df0dfc1b9837d11d6242447e86fb073e08445ef82e7001a038410a805d052a09bc1348c4f19ee05fa4c9c2b5021a1b1c4f749918dde264c475837b0a0e2644686c62911f90f4623e83d1090127ae2578add17ee27aa4f7c453095e0f2c2f38495181a06742a689ef08f9339622984af19c9337622d86c4856b0ad447a4cb58d3e1a8465a42b5856a33fc08686d112261b3c25988e9124132d627d837f14f13106217856a939f1a7462042b58d9a24ac48c82b5018612a44e78c8b8d3e1a8437786fb12522424277837314f1273e25480c306321a7c35089ff06461f9c4208ba919ba322c49442b59232342c48786cd125612bc4e782b5124a341c5d1c3cb0cb2178c65a4ae385f210fc54b42b592521b3449583190d3a1a6c337874313fe340457185e1174602ac05d85b706e60df44758873121223f4460839f056a1c1c27084830df62f7c4f8c3c10019273e25786cd12560c6435089f113fe0c8c3f2893f19da24944e78d0699db1a742f08ced0b6d33de2848cf69a171b4448945078e2a338c28383f891c7238c18f48e9879623a2684c3c10905341e367892099ff1b344954c2989de1d0c6144ba38d361a843a18ba299d702ac1d98cea99f307a411a4cf38cb2173a678c6070e2533b6303899099d713842414ce984421ea266cc6ef132530f661e849499ab250c18f4c41841218442db402b80be0a54566802b02fd30e623d802d08f927c605580bb13e223aa614c90717512fde62985e3079625ec54884cd07f12fb61e083e489af135c36247e38fc60c7a5b7c59d0dfa3102597c37317452b8e34e86a104121784308894306452b5e4b88322954f1a745534abb8bc216da553c6150bc22cca544c6f50e2d27f648788eb0a3a24a24fac50713df14641fc49c78a662fda4c7c42b16dd25de4038386924f1d5c40f4923815e02fc3ab491f81e62fb248bc9470681245630c870883d707ac1b34911844a2b8a486c6a516a1241e4fe87069207165c3d64901822e25dc52b41ef83de08d247bc203064d23ce01c87690ea90f7624083dd08f923c6112833a91db0c1454448e98daa30e2472c2090491237604a8340825304a400f8046917f0c24077834091471fe43f648a18412280459b488d8c2a) (ReplayFast.packedGroup 6 0x126a499c4d91265106e014841b0785005607980c305fa048441c8843129a1fa43b08cf506820c8c08b81150cce0ab461f8015195d03fe22d80ff093522ae27b87431b11041e08389ce8f032c643c086f113e9077e3748355140a04d409b8aea83bb1cfc63d8886820f187c45540978722006c50283550e4a17cc0ef8097000902561c8801b071e27ec4768a050e4a02540ee8af2813b0274083411d823a02745eb4d9f85fa22826cec0f31a7d366e10e880c94c30eec13287cf102d1016310828b080a16f2486c6cb108a262c48648e391c628843558a609b330b541254b918dd22e4241bc593044a20da6cbc4fb0e0e231405e884108e9365637188a8882b108420a869899db1cfc6764d9386fa33b26c8c0bb1945078e39f81e2922f0c145c089169b1f111c6be878d12762cb241bc8370fea0d026c6c867130d357e6af8d7c93a70c444e949b1813e0d9a0f1c4ef0d9a1b742998447138e03cc4d8880b072e0e540dc884f108e1ddc3fa893b175203040f1480190020e0a6c5c2d5059a26526c4c61907021c3a6c3c6df0c1a1c1a56fc93b12a62b7a6c2c43f0d2d360e37e86c491bf049c46f4d398dae114c36283111a71136e18886c48727087426d418b87260d540c587269b030bfc106836f063d35fe4e0896499df09bc6774cd7989e09a466b4d7d817a328a13ac27506c90e461c8835305561c92679c6d319e535ee2f88671143535e619288731aef1aac55d4d7587e60fdc31b4949836a13dc1ba861f0dc61c3446387a50fae2c0c4a4825305920a126b9c3f307ee18e26b8c489090e03e458e422185a208826b7c7230e520a8c6004d6d81aa29ba50ec61f1439063e0c788849ad708241264897912e193a682cd051279141e65385069ad327244ad883a8f0332e428345358a6a04d43c04d519aa224f262bc20f18ad355627684e308d635524dfc445137d359e0be808702f1359660f85b69ac71c1c3518aba9ac318f42f84d5f8f1a24ec48dc0bd12353576182810a9ab710fc42c440b82ca102c3864d0f88420fe23d4c4ed1a1d170e2968bb48b3316642e185f30f51011602283e883cb1b440f2410b943e042c58d41e58dc6129422380f3060a0cfc5da8cb30fda1fe449d835303ca0d52313c5bb07721d322fac3f90a7f189c47e41e58992062c2fa81e50a7e21746178b6a952b338c54a87129a77180415e866884431784103824683f307e4110859a882713c40b0403d882600f2178c43905e234ea333c1850ccd078e6178bcd03c620a26acc0c315f612946a8c0f31a0934ae3ef8845101532b62ee89cf040e32b443c4bdf85c6354206fc0df17bd2fe60188d2a83c71a740f1834088e72fe42394d578a5a202a481c263120535565cb85b89aa70c2c12a8a049aa301140484d43855e1c92619c6fd1a852e365c68b970b7230cc2da4ca98dfa32a20fec74f060207f450c4b8d89d22e326a7c5e90d2d353619e833f045608a452c4d4b826605824c3c4a7130d2b865708920938f03cc2538533138d352623d8d47877a0fe26a2c6bf0b3e34e2691c6dd0f29271e4e38a4b1a462fea6a1c5ff06d5291605d8a45064d321e0728c869a8313a42248a5096ab1b345aa4d3f817622d269ec0e102fd34ee31786989a7330e46444d0981ba342269ac02f001934b64af88b3156932c62c98cb1143d316628d850918b1346e30e85b48c0704cc68d445d8c0607cc2d140a7814e117268cc183030e1a9c19f4c8b8f3234d2631c3050dd234b44764bd393162534323822317a5280e4c5894d03160624501833e97ef0ed43098c628b83111c2e0428d87e60a321aec2d106b92b862578bf68d3f1b3464545f18d9e2b82251c4a30be1124625184908b831a7c2e04b3b82422cea146c06b051932ce3688cb286bb17741ae4bf78dae2fda57fc39515fd322e1c78c8a8cf30df433c4cfb80ea34624dcc5db13712b561bb8ad4932f04844cb48b5824222d2570c5dd15c129ce39f8a7289231b2c248491f8da2247a488c6c912212c4e0908b1295030dcc54049e3808a278a443c73f19f522160908886901b048444242b98da620320f7c2b903dd34de354847286070c0c1904d3582fe01740064d3389f218743834d318c5a292257dc2fd15f534be10b8a6e9a5b0d4c0f0822c98b3316437e83f893a327441e14c6398c611ca695c42507cd34a610b821300190d76103861506b9349e2c985dd16652d564a6898b11da2d543924d25860a2422068c0d111d5348647e8d2111d5348e4bf8a029a2b030468a4d21824e0342672cce50e0d347e566841f158e347615e8954966314ac59881169a3709441ac4d1980223022688c30f06c92ef602a815e8fc3030c25484ef197e21940dc8bbd0fc131064ca8d11169520d63ac8b0d106a31023b5c2ad0b850ffe2548575023601f41ff842f00761dac41a4d178dea1c52624cc490231345601a811a9a27112c4544d1190861fa44ac46298c5209bc14b4d0f876a11d23fec7d50ff9342e3188716997f24c465f4d078e961d9c01d4c45860631123dcc7930f7133fe37385310e4d101e20184070b7919e64b1861f0cf133de67b852a8f671ecc50f4cf790320f22676c96312b6272a5ffc45517fd339646089df90e620f45fc846c8197032c1dc89df197525c606583b9197625c423a4c45816e311265dc0cb17c12236321888c85b7)))) (q (q (ReplayFast.packedGroup 6 0x114c6f34dfb8776204c4124811902200ea69ccd451a710046008840100a90c8609082ff06421f7c4a68b811466292c6ac8979071637e603c81bc92af255c4874ac3886e163a2e2c44716ce2b0a073c15901cd135e35583330b89135626a84d69bef10f40eb858c9beb0e8c2a587369be70f2c25983e49be310ec1f24def895e351436b83cb18a62a4c6a34ded9a8e0fba6f5c50d0b1d37a621d84b70a860f2c6298d4707c9379e1e58dce9bcb144c38c4de388761a6248cc9191b47143c38a4da18b0a163c0cd81d71ae301c4508865b0d2d193625e81d50b1d166639f864c8007000c2cc4c798bba31e26a6c6cf1a99318e1c78c629ac71b446b848378d9e20da658c6cf196135263088d6292e71b8c4b943918dd20e420c5c6e903152cbe3718b2e9a33061468c4bd38d9a2f4a0ffc1ff1b41348e3668da2938f1b444e34a038d9a280a5ecc20917b131ee0e48c7a97bf01ac5ef40ff896a03fa5c8c6cd1721266636689989a131cf46914919896e35222acc4bb1a1112fe2ac84be83b315640ec45278ab2149a291c5590a4514862ac85208887156422145558ab215522a9c5590aa514962ac85248b1b163448c45878b0e24622c5c58b123116262c489188b0b161448c458f8b1e24620e9c1d31231075e0eb89188387070c48c41c5838a24622a1c5431231141628289188a07140c48c45018a0224622c0c581123107560ea8918895b12b448c44b38966246225ec4bd1231160e2c189188aff15fc48c4441888224622bec57d123110f621e8918887710ec48c457b8af624622bcc579123115262a489188a97152c48c45458a8a24622a3c547123110de21b89188a1b143448c45158a2a2462289c513123110c621889188a23144448c41cd839a246228bc517123115de2bb8918897312e448c450f8a1e24620e7c1cf123112de25b8918942b194c50a4de185ea0ec26a4c6bb0de21bcc6a44ddf8dae0f2c2e9448d894e123259cc95f167217c2246c0f3091932061bd8960984b15d42b7808318492d561c78b5487a7199c64043cf87a60f3c23f4d2f81ca34ba6ecc6110bc208244714b4190e62d026b4ca631bb1359e36b83cb181931660a48c58812b0bfc1b986e3024227246b487e3117625343fb898b012906666b3819902f1377631e85d69b2b0c146ca4821942220826edc373126937663ad8324920f13ec483891a81ff0f2c07f4dd78cb21cc26eac4af139935264fa8d4896cb046c08b81b314b108b647689fb045a03bc5b24dd385fe0dc418f4105820a37460d181970761350e4e0836695370dec54d4a7386e20c9242dc37f14e5188e42d862291e7089417e812106822ad40c68a1b11ca0a8c03d88f298f308942c982fd0242030c589895918f21f0c07980f10fbe1f941e3887b0eba207c62d88e5006e1d620cfc00b04d6049c0cf463584f618d2624c533138e03cc1ca8397091a312458e492f88a61b5c36248f79a8620321b0c8ad0c650ace159823483bf0dd40ef428d86f623da015c411083a01740a2816b148e00ac14e892f04d20d841af828d00e1061e29b81870add373e257849497d302ec5f44dcd8062044a6e5c13307123232022c5e9087e01126e4c0bb06fe24f261ecc3d0935371e296872c9b8b19741d087369b8713ec064837f0b7e0c943f389371082230469dca5d0e1916fe35386ad14a511762df845c95d716fc69d492195d6248269ccd39124133ce679892096ab2d544904d459a8a24822e6c5cd124127be4f7892085730ae44904ab9957224825b7cb6f124118fe31f89208423084449045d58baa24821eac3d51241317662e892095fb2bf449048219042248256ecadd1241314e629892098a331444904c4b989624820f8c1f112412d065a0892095b32b6449049cd939a2482119c233124108c61188920845f08bc49043cb8796248232dc65b1241199633289208cbf197c49046538ca624822e4c5c91241198633089208b3f167c49046d38da6248236bc6d7124117962f289208bcf179c49045e38bc62482334c5bf0cd1175e2eb89208ba3174449045cf8b9e24822e9c5d31241196632c89208b97172c49041ed8b7e07b22d1c5bf0b4516762ce8920879b16fc1e6466d8b7e19b211bc5bf046d17ae2df85ea8db316fc36c4dc186f625064b08941193936fe1d882e706992e2e1b88b8a964b1d3c5924c49837231225f0c0bf17c136f60dc8574964b200c1c149b58d6226d2499c1f71649027e04f8932922b1b8c48a4097863e1ba404b4dbb885636e616a86869ac7231443b8d6294ef184452b8a7714a936de3aa899518ae2d326dacc57104936ce60c8d6f0cfd36c60b38cd69a831b846a04daf85fe0dcc18f4ced86fa33b2350c1c90d4227045e24c5998b205e2097c3e9025e0f924d2c313134936b637084e50e0d186630c8aca9b570b441024bd3872a2f4a4ccc6e91331193632688990a6214dc64f882309e615d40dc8758922b0ddc48a499381e6264a6d4c1370e55369e07881ad022936963f68a4a9b471d044e34da18b2e087c12a87ac9b1b13c44e14d89907a36324a4c207129125ce1aa89730e1134f602e8d3c98f7036c0bf4a1d92a621c41038a1c98eb080c52d4a45836a2912511c87112a6288a5ebc1b9006e15d4041824c95d7178c32986928607146c1de8c7482030404098412b815e0c0a08fc12b023e) (q (ReplayFast.packedGroup 6 0x16d452c8747059a1914417867f0d021d0c5be4bfd8d9e30ea5b3c2ff06e2308a4bec0c30a66111c36584a90e82348c079880b05fa0054519839717d6212c4be832308e22d9c6308b4b0372215446785b11b65070e0e1858c8c2f13cc30b4a0d860a0e3c5024a07999602043bb49818dd20e3c60b89810e5927e6277870693db1b341cb8b73128e30b233bc0c10ced276617788fc93730cd46cc8b0714b1260e46788c10d9a0e3c39e8aad0e0e14b4270858892f71dcc415488d8e0e1b84717476b89de24ec438895319b636b47174677816224e230dc90511d6243c484891306e22762305c593076a17022acc0bb1535138e27185748a5f14c45fe44e3898615ca258c4e308d90f56236844b0783112449c427d85621daa0e9c2d31419021635d86f10de6351c2404083921e23f4305808511ce020c48c8cd903a612bc4bd41d391fa0834473891919b21e040e989251256048428e89131756242413e86f513060fd41de830307820d945038bdd07aa02ac258895887ab0ef424188ad0d7e1ad41ea44b1894e1f7c3f388450f2621a462443c1862a0ad4444427d924a336449589190a3a27a44c186370bfe09f4181c3891a4509f61b2827504fa1b0c15a83c1090109f64eb8364810b243c28e84b101b631ec0e483030ab2018c0428179014627b2041c91919b21e040e9892512560bf40908643111a32742c989b90bb6250416982cb04fa21bc43c8873084e21ec4c58e65113e290c6b78c010cee14bc041460b921e147448280e30c1612041de89e90e29182e35d87148107190c1e3881f1036182c4fc867f0106109c3ac83971805182e305861b15de2ff44124e73841a16f2738cb4b127109d637e831504e939be4b683951a99307635c859d0e26338c31b4903929a307446e801305aa240a736c6d7092a2e8c35f86bb0bae07bc1b24e6583620e5c73249c389ee270a198c94d108a0cc41a04e6b97aa2c224bdc4531ace2ffc4bd4e698a1a11ea661c4d90342154a47dc66f11f6330a6f4cde91c7525ee36b897a9cbf1d2c72f4df1896e37c2733c453095a11f2481c94d05fa29ac406818d0eee1d543e4874b18ae240a732c0f1140614dc0c94e638776007400b811a9be706846f94e619b0e1c1c30e882a83a3074417c80908f0f06343c34d1b8dbe1b84412401b8d52112c68d8b8c8027004c00d824891bb0c2446e4b25860e2c923ecc67f0fb219f22c3c52d0b0d344e1848d129cbf2dcc5c24e5d8e461c941cb853c9cb728441d8497b88a612bc4bd4dc5839e144471d47d981061f626c1cdc51682162a602c4ad180927c64f88482845f179c11748bd8a621b9c45e8ccb0102061c0dd497b8796273472d897a929f16746c145df844a177c4a78c7c9cb706942aa4e5996162f1c4f04e57844a29aa03bc3771a1222ec46388c10fae21cc03b4e55809a012c0efc30503bd394e1a388f497bf10fc5ef4db58c1a18746da4e51894a187c64b49d9894603244ec4e4f8bc633ca5b0cb6716c2310e3d18c429c9b04e409a899494830bfc5204a7385fe29ca0efcd5303bd392e3088ca49c9313342a94a4186de29020e9c9250e8224aa0e1c1d3038601c2723c457001939160e98e43887a16324f8c45713e108be2cf822f1bbd39066ef8ab9043a03b453540dd81ba01040984e3f861e10ec34886970756259271ec43b0b1538ee25b8e398876163a4bbc977105538de6b8858a9c6b05441b14e2588761a42470c44f01ee122246fc081037615ba46dc8e111b6237c15a49b182f200940bd40a1814226c2040c0810add2fd610e833517ea1742198c6ad06621222040c0810ad537e631e85d099bb04546fc811687330e5439242ad8c3e389203cc335055a02ec49e87e70f26369c08b8d0500f20e62189c31319b938ce32886809a6f087c5b28ae9015a04640d6894696db0c5c6a1814f00e1031e06383b91a6e2db2718c74f172e07ec183821f0f4d38be6c389f70e0e1a8c2da8b6d076a24e2716c75b12bd38ae4e083b090130d941b5839d101138a60b58cd69c4f275c6a14a778e8629da52ac4a909de030c52a86a715ae297253bc4a909de030c1048a76960f082c5834e25841a238a535c12114d530c652c8c310eed366601b8d98956f0bf44728ab70681388e10e8c509c43189470fca390e2538762f4843b07dd386e3a18dd880670b54019824c9baf27041b24c5d8a8a375a410cc5d104138662c885d69c2f140c28983f89c2b07142a4858c983317a417a8a9697930ddc49a4b5b80e635320c5c5890822163203bc98b0fee0ddc36e873d0c2a081c16885e1149e2f0c4e28aa7174227dc20285bd17921aac354807716b600640c58c191812077c70984eb0e42132a709c137027224e242cc2eb10b135864298d610d29347668e82989c230fcc1fb86329c1f1b5c1e58a929c1b12cc2c24c5f98be2cd216fc2df0d292d060e281d700e11f063e08b40893303b419a8dc70931382e0e783b08fc71cfc3f14e098fea27ea4aec6e312b9381e0e785050b15378e2f48de28fc70dfc27b87e283331bfc0a681989c0b1b8c0834df389b215526f4c43b1ae12a4621d85e309660f2c6b88df30b1e0fb454880229ae3075c0e28d709b9f114c36b83cb1b9e178c6f44e03826e02b40b04e018362265240ec81d10bd37fe0eb82f90761375e3698dd69bfb007408b4de78dae) (ReplayFast.packedGroup 6 0x239c13c80f31496054c02e802500521fcc48788eb14ca1e4c25084b7199234da06fcd29125624241c780df001a20bc0fa8ddf04ce04644894153888e03cc52584a515b50466484892b05de0cbc1a480ab11ce03cc57284a1094e10ec5a0858d0762069c1d440df92120c1417780090692239c06f891307961744197865b004a09e206fca4b0fe61e4c007800901be0cbc47580ab190e2d94252890e803f23f449582ef043a0d2418788e7023234a40a9828f1a5e243c00f891303c634c4494401f861e34a414783cb0ba20cbc20a802d003e1a2c1f4428f801a20bc542415396de0bbc21d8d710d3218b4317892907f226c44758153121e140471d415388be0bc208cc8fd0692239c1878b6f05de046421d86990c5a18bc49483f90dfe054c4d8836b11d60a3c6b6890f05e32a4427d80bd12c6244a08cc8fd12560d2447382ef0d9a087417883b10ac206ac4898533094e03cc08c878b129a21144c5848910162fec352890f10121e0439f892885e323f41a488e7061e2dbc17786cd0712270421f82f10d321a5c1fc862d0c7a1bfc0a9892906d61b7439f828f0e4a35b453788d5121e02ac6908761095228b22b0cddf08b61ae463889891be618fa20acd2913ba0a74012800c856b049c15a8d3d18b2003206ccdaf012a13944e4405b8bc2249441082410bb2089410e82390ac2036402d41dd871e0ddc0ee405b9256016c47589050c4a105461144dd8876193220ac381082a244c6ef8927121e2a4405e84a909de1cfc0da8adf0f1a046a20ac3810dba39444878de903331b7439f81b50a66129c639405b920a189449583490e06056413d805b0332377c1e586c10b3e1744068865b065e313c5a1419992261c0c13d88e701e6066420a8909071e0ddc4fd81dd0fe6073c6e28e3d109a355c4874415861e350c1b582f9087e072c34c817b1ae617fc687419982661054484830f028a28440a68199189e196c662899083330514508830f02b20ec40cc835b01a20cb42cf81f483330514508830f02fe06643298cc50d2e022403844158dba0c141c7837713f6228c1aa4199861e06640a283f91422105202dc92b0d9a1ae435e86b10692377c2e985cf18a2239c48983c50cb603cc627897f02f20cbc0bf84dd1296009c38083f9001a016c445497f8156038c598890e8c4b2c6449440d98ac224142f08925104208fc11e85d9044a189447580d91252147c3fec6f119710366495821d0c3e03641c4838f0ffa2422404c6cd0a66129c5e0863d17e91ff618786dd09c21ff439f87071176262c4048367111e1ae42e78ddf0c7a2f04489480982d6051472d40d98c3e1384404890906ee03644de8a0e90131b7427086cd0692239c3fe873f0e0e271c45d891313160f2c6fc87248ffb141428a83f90ca638fa06cc61f0dba0c141bb8a0f051622ec024894d0fee27ec1aa81330ffa073c6e28a9102ee244c06c80f311cd1ff64a689fb01da262c1bb86dd0d9a1cfc0ee8a7f1656244c29686bf0c7d1b1e32983f88c4b1384410892b047e08f43128909071e0dd436389290c3e30b450746c7904224ac31289090dd20e3c2f089250d9a1764112821d0f02243c36387130d721ac44f48ddf0ba6173c6f28913078a18f429984910fa325fc39646c78bc22494410892b0f02189448483750dd20e3c18284e10d9a08fc11e82250446181c63684c10a06133c26686c704b21f44581828b009e39544118b0d0ff2233439647d1921e1ba418286cd0fa21f4c4a689fb01da18fc4898447145622a42d289de8d8f28143fe82848c4b05642b0890504f61784492830f0d8e0e0449486f50f0229243128c6d0576134c558880903d60e6c1978349165209da507c6dd0c3e1c32363c561120a0c3c410892b09c209ec2f08925048208fc11e85d9044a088c10e86c7121e0d243c08ae111ce24a448986dd0c3e1c3446387610fae2c0c1458285009a094469b84a70a02143457183f90dfa375a363c905061e0564270845f0d8e244c1a488e7017a258e07984a517762eba363cddf07962a4435c859f0ba2149450b8a95057620222b0c27b0bc22494410892b0bb2089410e82fd12c624a436389131bbe0f2c62986b90d82167c2e8863d142e249c4878a911632138428f88eb19020dec06487df0fce1fdc4c5875f0ac224241b584d315291586366838f0dd239545c8872d0ac20592493c59f0d7e12bc6ea8ae1141d1b1e11285d9104224ac2f0892512c624a436389018f02243a363c8211256178449282250bb2258c49482fd0482087c22f8447120231240658c43180623ac0e48533124e213c3f48d8114ae242405586f50d8e2aa2493c6cd092223844934c438876075425e8c4298931284515843b03aa310e50a8e170b1d240622f88e712ae03cc252890092c70bf436e8d930c3e258c1be873f0fbe24dc21d8845118235c438684e11c76163c2c5890f152212f461dc52d1226202c4734b5585fa1f8a4d8c6ff039e14140a6817b136201647134b2b93162d5459586d7122530b645d88c70fee1f5c72a828a939324dc46087df0fee253417e873f0dba0e3c1b989c91bb627ec279819c98470d244734c0386f6308a5bece6907f12086112821d0bb217844928cf30d72312c4104b31894a2cc2247cc43091d20be2cf800c8d03364405d8cde8c8b08942f08b071b32164c077861113ee))) (q (q (ReplayFast.packedGroup 6 0x2d94626896c982306e4626811a86d3224c3aa865106d12a8e00b88e481070dec04188ea8a231444475409f813e162a490c37f09f603246b4420385a2080c551401b90e224ec277892108da082c00d4bdb896e132471c4aaf89c62dfa0e7c1cf11d524d65578bda855f24241048dd285470de449a42a1855e19fc15082a31019303e5a08aca981717a46c24acf88aa2b3a5a1cc5716852fee2298dd495b3196c1348ad89207254c4388bbf0c3e307a154c20905fa25342cb821f101a1eb4154890297e3081c11086251576087431e8e18912b1bac44a4bdd87062a0e403882a94fb1cf41ae4963926221c44a9832318aa33ac383479984de0a62093c37d06e600ae47389090392049c516879912c6003402e8177029a00ac1fc853f14f9258e18b8149146e05dc02c805f1382258c1fc4a2d824e1e645418a2c90eb18443ca8875157520064008b7295b72b6c196847e97b718b438986f105de27a25e3c2070c3e0e045114bc59a562bea5e0ca111c152eee1c78d2c973f04fc3cb87768643030c1904199870206625bdc3811ca12dbe10386e90bba164c1128c17071e0c143f687f119622e544298be304aa1e9a5a1cc27196e346a595c61d076a13e462385ba9653187c6e14b158556225a009c5dd00252bd62778d3a953310fc54c4aed841231e2225c74f03621d5205ac44b016a11ba518cd89175d182e1dc860a87ab2d342de8a310b72184c6aa859707a92b961dc80c114612b864448a8d0901261e0da8987178e328a56fc0e5042e31a256dc2170426391a567c6bb154a067c7234a8d93a62a3419749f193e211f2566c95310e2164c3088c0f060a1b8c1bc88290e1a11146084a8d842e391a322c6450681241e39e8611120d23f63788a8c8833106420e847a85df0bbc47e42f185e223f2565cbc511f90ad615a88fc84f709ec6ba4ac184f63072041c27b01050b7e16f88fc957b342c47e485990b223f2559cd1d11f92abe69888fc954b34bc47e419f833e23f2174c2e911f9084610888fc951b329c47e4a8796de23f24dac9b511f927be4f788fc950b36fc47e402b805623f253eccef11f9299613d8d72929709ec4a549d393a623f2283c50711f90b6e16d88fc948f2bb447e4a37995223f2516cc8b11f9285e69488fc8c5318a447e4127824e23f2435c86b11f9281653e88fc93bb2b3c47e41eb84f607aa15dc27b057509b613688fc84f309e447e49d184f62f7245cc8b911f926f652388fc93632c5447e4991959a23f2457c8af11f925fe54388fc92f709ec50b4963956623f24aacaa511f9016602c88fc80af015c47e4291852223f2133c26711f90b7616e88fc84df09bc47e4293852623f231cc27b0c7118de13d863680bb017447e426b84d623f2173c2e711f9086613d821880c709ec031427784f609da493c95511f90a6e14d88fc85330a6447e405f80be23f2318c63111f90a5e14b88fc853b0a7447e462f8c5e23f2316c62d11f9085610a88fc8427084c47e4217842e23f2175c2eb11f90bb617688fc89af287c47880ed15ea135a490c4ef127621c45608cce91bb24ec438846f0d522cca45bcbf31659228e37a8364911700dc5bd48879992251c430c9ed0675209e4ee88fc90430e245ad89c08cd30b0c3344809888e02f418283711aa236744bc81b3035a0e2c5ed896c84d309a447e47dd8dea0c541388dd6855f0abc158880c831f06440c74295852a23f203fc42b0d0a01fc2b847018dca209a140c2d1059e225a13fc3770dc60c141128a1f0fda1fc43fc89530eba0d4c386828104fe091a009c2250be2082444187e90fea1f1c52b801311e50efe1df89d08d6701a43ee46a18026237406642ef8c620bbc68f8b148c9b25344c588ed0e4a08746ee462585a22fc230dc6151595158618288a8899310ec2f18d7088b72abc47e44578bc62b72200c95312760ed45468d32844f0e2c113880c802306d43c9875f10d2046c0b281610ade15d403a8011080213244bd44158d621adc359892f12250f461c08a1c838710ec0e143cf873a38d2178c1271c52072c6278cd71b6209a40a48169116e34d444484810d76375a0c9c98b129a14dc1cb8b9f140634640c9428f8b3a1b5c2fc82418796175a11ec0f3185e33da08ccc2f1031037e51b80de822f1374266858c81bf03cc252811680b72d5406c401f904208f42ec8225047224ac2f0892500b623f4177801f120a0bf401488e701be24a408c843b03aa12f426e8c350b19046617e88fd0fc61cfc47580d90d42242206fc2ef162a18b4621878112421a4c34c851f0cb610cc21f89f307f201c41d884cf099a0e740d1863f0c3500a6086834c803f178449288211256016c47e82ef04821764112821d0472007c48480290692239c06f89130dae377c1e5845b124e17444878a910c7a196c254811907620ea40818c9882331ba41c786cd0356313c47580bd15ca046c076878b093e262c6e340df800e24ac48486e9071e0c1417786cd021a292c3f788cf01be174431e872d0a5a14cc21d8d710b1a0ec42c584b7157a302c02383e881bf292c3f788cf05de1b341e28153121e1e0406a845712520f3c1e888870d32143428088608053208449582250bb209042f0892500b6007c484838f060a23f417786cd043e088c10e8d2901be1b0435b83111762377c2e985cf001e0d2448983c50cb6) (ReplayFast.packedGroup 6 0x71e0e388ea83930724475451d8a3a23aa067c0cf11d5034e06988ea80bf017c475451b8a3623aa0a6c14d11d505ae0b588ea82df05bc4754147828e23aa0a2c14511d505a60b488ea8297052c4754149829223aa1d4c71b07511b6638d86d88aab1c6c2aa466d8e3619b2335c71b0cd5155e38d85568e771cec49547318e6224aa39ac73512551cce399892a8e6f1cdc495454b8a9624aa32fc65f1255153e2a7892a8cc7198c49543a5874a24aa1d3c3a712550e8e1d1892a87430e84495454d8a9a24aa2a8c55112551996332892a873f0e7c495465d8cba24aa32ac6551255196632c892a8e5f1cbc49546d38da624aa37cc6f912551bde37b892a8dab1b5449546fb8df624aa4c2c4af1309301e389871909a21bc420b83f892c708244b14acd86ea30b2503c5db1599260e0c38a06847b1b4411e4809894a2022479c6e31305170610488f289af1aa42e044998d9e135a0c9c6cd0325077e1ba81de86730ce424c4bf58d9a397219bc33717e90cc6368833093030e5460342a58d922602140c2a50501100627c840082a71b440a949078dba241a4aec37312b931e62528c96802b129400a4b2f85fe2cba60fc6cd1a312c8e2788b229023373c54846eb8dd6307a101c37b0405186e2f0861a8c4b178431241c3897a070a30bc7430c2d12c61bf8d3e861711242584017802e2042156c37d055907fe18581fe981712a46c64a03872e280a17bc2f718150bbe1fa82ee833f0c540cf48e18da2238206ec4bb01b931ce25e8e4498d70bdc6ad4c699c8e3222567c30f159d1f7603687dc81ff1b5c07f4af3990e22b255ec2ab15e5102e27e840a8a8b151449545198a322af2311c373121e255c277895c85b30b6431187da98bf164c2db85bb0bb20ecc6f84c5d841a0df452d895b141d3166303861f0e2624a204bc98b0fee0bfc1b98121012e20ea591c0bd036a05922f7c3490696241463a88f4822f12f421d81d5022d0ba62b38b230d0a17bc343405780d60ba402b821505392f965f287088a8f151c495428d81760a325cfc3f507ee1482546c391173e0d5249ec93d12091eb625189a284ab376c178423f840e165c12a830b13ee1eb411f8284861b1d544ca874f04b20c3459e476f8ede014a361c6c31519314623e8be7151904be3458689025d31364958925189a27aa5aec947048d194e27084fb0ca623aa54cc6bd065d05fe0bf88ea94ff196c15f85d092870dbc4a149c3871227041d58a990e4916662d68ccf108620f43b0886716f2317c4e1451f836a12a405e8d9718ce0ecc3c688650236323c4e1446d920a0c3c4948d1714922ac4636446389e213bc28f88ea827f254c49d87f9071e0c1436684a90dd202f406080b111d611b441484630a3e1cfc53f8b5d1722361c09f82ab0b31147e28f892898931cfc730446d8d52165c2ca85a50eae2c8c23641198792165c08c4c1f8c1e326a28fc7fd0a3e2c625e0c319069909160908244916723b419d8a9f12111fae47688b3171505e60bc88ea848b0bf400f80c301e6129458982450fd52b5625985430b192a2e38688bb129a305a093c10d024e2a2a550cbc111d528b62ac8904930f272c4aaccb5118d250e4af88b311d9221e21f8aa085e30d2448242b589ee1cfc29984a701e6261c4e38c15017202b41cb886310da25343b0888681b323ac39f890513fe036415a82f112110ad65aa88eb0e7e036415a890891b30ddc484450b8a1623aa284c50911d5193635a86bf0dd219323adc26916822a12329c1c9145918161a9835504c204e460f402b86320df41bf837311d600a401541fd84120e2462189290b3a194c0fe892b0eb627044848daf05721f7c12885e3129a181440686b11c451d6e22082f90d290ae61b98c491b5d07f621d8df514221c6c62189290cde1a5434b86070bb207f41c4839f12120dcc46c82b907f618bc10682ad14b62b543a287e50eb6131c46b893f186a1e8a15cc2b90be92366621892906e615147038d8311d61384280895d0192243a15ccc4312520dcc303866f041a18e41568a5b15aa17b43a287e50eb6131c46b893f080e1e8a0fecdf514221a5c2ec86950c0e310c49487370a8a07f41fc82b912aa164c106894314b507f66fa8a110d2a1a5c62888e70bb2181c38d8c43125219bc317837d041a0ab43a288d903fa1f9449f85b70b26178a0fec37d02560c9c05f81fc98a307541d84ac9925608244af87df0fca25343ae8ac90da617741128cab154623ca564c95f0fbe25345648389101a34b410e859d1c9d313e27c861d0e19313637c8c5c9887310c281c503162d312e2a18e0c91ff02f405d88fe823b065c08e8e670211195e5a085830cad31263ef87f71419311e17a8de298871ff46368de507f130d62ca860f0b6d30b61a98c6b04a6393253cc0c3094a111c2df8a78971f0e5c590488d85d2085414a42a984121e7452b80b709de17843088743024236b46c3888d127221bc43c87c705511e7630887430fca24dc49f88c115761a8c4fc42db842a0b6a071c0e311d504fe36e8305071e2e3c67f813f0f3a39824b5c96b11d5309e4e08362877f0f941f683bf004511c635485a508e12ca61068b28808b01140384c1f87e21f3254dc0c9153522960c388de8ad722942b540a581460dac1b181a3014930760c887d881b7036c47547638ec622ea5b2cda70542)) (q (ReplayFast.packedGroup 6 0x25946bf8b41073a11042ab80910b1905d61a48c4302ea181c494890906f205ca0bac41d0a0a05d42fa41a392261294473417589c2310c4948909122604b44738a0f071e0c143b141099252242413f88f481bf01b403583a91bfd02462bf8581083a310c187803f07ee17e44b28d7f186614a41d5816f0d2e0f8c048403f883a0d241878c4307f2134426984cf0a021414558836b1a86243c1cd83ab075a0e74220810901be05d4004803f04ee0a4404840df857602a414880ab012200c4494891311ce037c48d4175801a18e413541739252244c47386dd18f104a634b843b03ba074407e84cf099a1a4c09481ef168e05d4532817282eb087407e89c1057e0ea40d183490c7e24a4484891311ce1cfc1a24173968e03f429284cf09a61a4c30384e1043a0ec40df817302ea01c414a82330652085c00680a901da24a445986dd0e7e324a0eec1d1099e14242808045046a01b403782bf07620d240ac41d1825207bc0e88235057e03f434b82ef0d260ec42c1852702d62e741b183f90a7e24a448481dd12250bbe29085830761074634b80fd062207a421d852712d61482094c0fd0da619642f181a5158e1a5c0a887330e620e84266857919f208d40948520834b19643698a1107461ccc37c86f707f210cc20e869082a31be4097c6f707f104b646c892882530c44022812388f20cba07ec0070cb21b4c51c873101fa133438a40fd800e19643698a390e660e8c50883a100e203f41fc80071c41040e484836f120903f631584390d29022e25781a480472cfc1f440078116001c1e582ef0de61e0462180fd000e0f2c1e282ef0de61e04621890f0e2a0d2447384e10a1602f448986cb0045022e00382ef0206022c08186f30bc61c5418784d3099e2ac46a186c5075610fc2e4869682071bcc35b85cb0e2a134c5588d4307562d1a045c08b0c5a001c1e582ef0de61e04621810305f61c54285890f1226300c482410385de1bcc081806b02a2350a081c00714220bbc379810313822d1c2e48b17099e1b12081c6f315621c5207ec71501fa142a045c2ef0de61c4a011c53314562fba003c2ef0de6001c38a84d30a161c4c36b86b50d6e0fdc3c085e31886008c25f83bf087e1a2c6a185d1144a03f41a3808b00120faa011c2ef0de6001c38a850b0dae1adc3c08c43069203f455889c107562d1c1a482ef0de6001c38a84d30a161c4c36b86b70f02178c621868b025e0efc1ef841b03a2350c07e402187ca008c1f6400785de1bcc1fb87130e2a18b428584d3099e00844e88007008a022e3c085e3188608d4159806d00de29fc1d8836302b20d240968123139a03f2022c59f1589001e01082ef0de61c5426684cf0f02310c1188007093e011403889e3069612fa022c6f30e2618b41fb89d10e2a142c1e78c43068e03f2003c2f5000e01146e88070808b01ac1a58108800f0bd41f98a93096a001a010c2ef0de61c5426684cf0e260fcc3c085e31886174432d868d0d160efc010834b097e18fc003c105000e040c1e1804480430bbc37987810bc61c4c2e8868b077e1c5426985d30d8218b41fb859f0cb609dc1b5868d099a133c28583f31886022c006802100e204a41a48105093e12fa094c02d0346127c07ec90f122624245b38904805b0ec44f9834c80430084035803f07520fa41d8802d13e60cbc1a6408b800e0f0c1f480fd00d6022c1d483b081fb001c0388047025203f2177c7fd1552167c2f186b10db61bd437883f9086618ac1778887180e179434887d107ca0fa42e985cd0252087454c894391ea24244a189048fa318f43c08c43078a0f2c3e847fd8f02178c6218a95142a1ff41fc84330c561a4431e8ce30d721ac436d86f50ba60f143e8c90f12262424365853309220e3c3e84a15942a10cc3fe83f8942b178c50a83f90c5617941598698952b178c62983f9086618ac34885e50cb62a5411a8dde952b1ae454a4b9d97f632046f34391871e1fdc4c58391141a354c5c882590e962e7260dce53120928a649a87150e26138430388dc8bcb17945144b478bc636121acc6e906b22d1c39349858daa151c4c24a0180b205ea4d9c52d01da18fa3edc05902fd185e2f18e248acf08245008c548ac7082471642d78a1226ca156c0db0a22120a00bc6110e121c1c30b8dad1bb6176c15685930cfa10ac2b1856705ae1e2c4378c850b6a0c6c00b811a85af176c33f85930242253443d82a118ee0b5c11487db0f92306c3d14c1d8c8622ec461887b131621544968b51183a2c7a5ffc26b033e05341b54bc789c22f1c2884337931621143a0812101e614cc2538337091218f46374337908a253407985331a460cdc53541a588a62fec6f38d67034a2ffc2aa4c8b8a3a1c52644c2fd12812436486878a8937126c640c1a50aa931ee0a48a36814f1b140538366985b22ec46387e9012d2d961ca83970ec23372495c05f053923ae5e98e6a8cd31cc4334873485c70b8c6a7471b8cba1cca0ecc0bb16c905660ac81d88a470564291452782b2149a074c15901d114960ac852480c30564030415582b205520bbc17711d505ee0bd88ea82fb05f447541cd839a23aa28bc51711d5145628a88ea8a0b141447541bf837e23aa02cc05911d505d60ba88ea80bb017447540d781ae23aa070c0e111d5059e0b388ea82e305c4475417382e623aa0e5c1cb11d5) (ReplayFast.packedGroup 6 0x19a1edcc35031e2d82051c46102ea0d3428881cf0972036c156858f02f20f6c051446188c21a24487892908ee242418286e30dda04be2a386d5039e12cc6fb858d0b12085c2188505025e1cd2376c8f51226111c07988370da6073c3768389076226f42a587350df21bdc1fc85150862162a376c44701e620dc2528a4b19661fcc3d78597109a08f223bc39f08ed1a26014846088cf0ec44de854b0b11118661188e7120a073c47a8929121e27fc230866f13b200ac1d88389073e085c1d08d2d00b231340fe892688c324a417e8121124a34042f0868912120dcc6d789bb1142159c3ef87e509c213a42338461108a24fc5ab84bd103216241e4852d0a8e121c48946898df60e7c1d88b77137a30ac2a586d30e690f7e21d86891bc50ace1ef82b300e107360e68e42874f151c36a86fb020a0e9c39a46d98cb227ba355c33b0d56007c5df46cb840e091c3de87bf129a21c467e8bbe80cf1d9c448803900ce01f471941c380de070a0b3c16700e11a5e4a986970e1d1b062f089248d631bec2e543cf87be0acc1e7817e81471624098854701451a5e4a9887118421c1c6c383b50dc21b8c5ee468f849a091c1118cfa874f0b0c1d38070874b1bec1d2871a8d1b178c5a3868b99a60ea2344c0090b0918e621d85e30c2e00246d041c38a96070a31ac1cf073e3782315c39f06c917fe1ab89e70e99059e37d89dd04d20acc1b1831702d605a40b388891a6a0a522fec4a91cb117ee0d88537133d17d605581788bcb152c4de45d38dda26522e8c5fb0bf22b722e5c31517fd1726318892a85230534500817b13820a441b145a3931218fa2cdc4b30aad160e114859a8b030e7c3994015818600522bfc217076115ee10b8734802b00545d745258a2e1c6220fc41f053914862c580090d29092e43d894d095e12646f3411189b6092c4a3811110c1092e4a384d10495136e5858a5f15e220045f944d193021aca267c7c70ec22e1c5c480ad1cd512fe0a28aa0892f1bec39b83650e6a2bac3694479861e0aca0bac4b702e911de18782b307be26f403881cb07610ff636b830f06c631c451b826903de1ae4335824087e71bec39b87330daa330a1f7c51b00be05fa1f5cd43028a01c21f2c1cb00e10f8e36287330caa168a1efc6fb074e0f7a159c6fb074a0aca1efc14506cd0f3e02c807087870a6414b802700c10ede21f869487531b4c10b8151057d0db637d89dc86d71dec664803701de1d4410f81fb04910d16004863485df151c39a42bf8cb21cca159c26906c909de18b814906cd07a61fe8dfa83bf03b45fd41a5895e34e47078b9c82eb038c2888c5082530e3c0ef83b71599048e49b887315a5042639b854b142101165a083a1008904162a380918daa1cc201fc20d1375002662189290012241421d860709c200fc26985010a0a045c487895706fe239c4ae8a791212244c2598ad51c2a2d041d6834d199a0b8a01fcc4312520024482843b083a181c27089eb07f208341be85f9137607742ec88f50d2e177450888110992244c01f88e714f2243c28884b7145a163449b854b1182283a01fc43b083a0fe42fc84e10c0e310c4948009120a27ac1be820d1376176434b8a1105ca070c62e854a8013310c494841d057e0024005803f03ba23d4112809113d614a465681cf16ed024630384e1099a134426985050e6e31c436e8344808b15ec0ba8b40807f0afc0ee8009007e177447a403f87120eb401f839f188624a401f82bf08760d24005890f03ba002420e8c43008a14fc1fc850515aa239c489890906f20792022c4e1021100fe1a4800b057e077421d80090c0e310c364803f11ea2b5449488e713d608944a88ae7139e192c167886f10f225343e3833d06762c1c1838a5880170afc0ee8009083a138462185010a22011434783490122002c2a388f5125227ac1c081a4801712dc0ee843b188616345a083ad07f21cdc47a853f0bfe0b1411b800b04ea04144db8497078a06940944091857e0024022868f0a02077420e82770af62d041d6873707f217f42fd85ff058a08dc048831103d2048a13bc2bf0012011434785d9096e14040ee843b0b1a09dc2ab83b107120e7c28084e1188604244f54277834e0ec2022c4b703ba10ec34b8a111c2a0f345f68044834b1b74083412992160e3c6ae40918db2136c11b400980120afc21d85e30d2e204401f81a4808f1b4c3994009868e178c00486d30dae1adc13b853f057e10ec26484b70d2e16345088349034e06841b688f5188614444db892912121384023801f11da1fb44a98a0e808f0c141c788e712262f1c6d240458a0210ec25b8ae3008e0fb2004c2770bf617f428082bf083a178c2e781dd096e04a45718009008a11dc04880478692011a094c2b3025109de20e8276857f10742fc82770bf210741fc868b0d120afc32c8d7115aa00fa15fc34711ea141426984cd057e1a2c30384e105de12842c683ad1682197415e86dd06c60d16484837915150bbe282890f0692239c05e834711ea134c15f868b0d1a17e430384e105de19b416182bd06c624241bc8c1704fe1fb2177c8e70cba2d0456a891301e6246c41c894d155623c215fcc43125109fe49d89531a7509de28083f8842f0e8c1d0807083bb17a421d89a083a314141fc41758cba1cda048c43b0bc60fba01fc90f02ea0c3c01f83f7198e))))) (q (q (q (ReplayFast.packedGroup 6 0x1b4c2f381370cca09fe35c85ce84fb02742f38dec848b075c21e858f09c23064680870c84771bec3ad836506c60c5c0aa4233868e241208ec21703ae0e7c484838902ba151c2968045047208cc48981c301e61b4418287ed0fe621344708489089a306c498811d1b6a36ba119c39f12121b8c10b81d70e5e05742a380450942244c252890f038610f417b87ed0b1e34044a984e10a220de4386415d935a011208ec3730dc624c43fc895310760d5438680ab02660574270817882131b8436f8dfa815b073c1d840a38c2a081c0918a210ff61f4c1a9820304b22b3204ec6d30dee197c399409b8a1a2b0a031c80d048e09241c68244808b018c0228929013a028c1c088f508be0354084809b0b261b3c5e789cf044a17744378879129a1f1c1a08b070d4e2f345e188d70e89026e25b86ed096e043408e891301aa0e0430f82070bc2026c2de83b3015a04dc35d86f90dee2df209bc4b70da61ccc39a86650cbe152c2a28b4100e20fe421e8dea815b12dc10b81c303ae10f43f68bc70b1d026e16886d110de21e44a687d70f8e2c0c1428dab04a2070c0ff8909060a245c056844f026e026a0ffc6fb1a21070e1c4839f1a4a292a084c8f50702187c4828a2d02420bf43ef87e5129a1d7449f8341003e39cc0e1856281470274494804500c6239c25c845f05e20e0430f88f5040e0bf40ff88a10dd90276051892911ea0114031827d120a0424484830501aa027430386111a0208cc4ec86cf044a0d0421d8d610fe1027606a810912121b8c1bc830511ea027411985930d9e08942ee8837068212dc22287ed10e2254c2da8c130e1908ce49281b393b21964346409d81aa0424484830511ea02743678225068212dc50387ec81ab03b407989851225027647a85e1021224243718379060a043422f811d122603cc36884b715be2ec415689f7013a1c3427084eb09fa35146288c6901560cb406a820b035206cc3c5823b0fda1fe41aa8357071209440fa823304fd08ee36880f314960d041c4823b022606ac23341b3860a25343fb834107260d5a0d4c1371c26203c5cc40d581e617846738abb169a1aa43d18dfb103200d41e480d50f161ef40898b83035a362a06ac6d101e625344228b81091d02761568bb1021a047448986d101e6042448486e306f20c1445d88c7129a1fdc3b08a4b06820e2410e809d03ee082c11d832f015603546438113105e07d40d98251167a245a04ec5e1021224243718ce715760ecc2c88adb065e321c04e81f504a2099c1ab8b4102660ec44de854b03510ab65d8810d023a244c36880f3021224243718379060a21bc439894d1182292c1a0870d071208742708d4518a231a419681f504ce09fe5a08466823b12b408e850d0a020fe437b865f020909f6051810d1781028e0318929184624141bf8121008a239c25c88f513fe117c4af87df0fca253443d875d0146184468086890b26089469685dd1cae286c13e88e5031a091603d86b2814723d4611890506fe257c3f2893f13fe2cdc0ff8925014631344ec8659198107fe47a837f12be1f9449f8b370fbe211409088e703aa178455d8b4d0ac61aa427084eb09fa16243d1852d0a8e20644288913079212ac243411d8a8e261408e858883872e8420184eb014636ac6fd40a384120dfc47185630b6e1d1427584fd0b2a1e8c46b404580c623d4494890f0146308c0e183810c3e081c48780bd021a13ec0228909073e0c3c0ff8dff074e244c0d18b7b123603cc368827f0b7e1a8c41f87ed127e0d0400f85b683ff249424b85e10a5a151c5118913108e202a0e1c06311ea24a448780a3184604244848305008a181c68089d908761a6434a85e30c7a19742f88b4111060ec43fa8a8e808b1b8c1bc890f09f631e43868913117623042a3887b1b5221cc0e18925096610ec02241c39226151c36a85e1068627dc3ab84b3103e37dc1e3821716361cd41e58bca82130e7c18784791682303c1d885e5092d028e47a890513fe0dfc05180c9124a070c08483270fce10ec420891b1226151c25980458b0a01142c641c38c3e2ca449084a10bba1a22084c8e7124a137421d81c300120b7c31e80130cb1029e49280a384121784308892080c7073c05180a70a220424017c0e302fe12dc2c78be7090610f4218832f005e018a084c0a70146042449441e58c3e0df410685e105a200fc091877d0fa600dc01a828b0812014c3b8881306020eec2b341098c3e24141be88f5039e31d43f2893f0052144447384b9055a163c2c483b3081e151c2a28c5507f2244c2f08ac91249029e05181cf048a243c47a89290692239c097891301e6111c053892503fe242409683050dc6079441b83890cb204241d841ff8df60e7c18784bf06cd029e4878913094a111c07989290c3e081c2f08bcf014e242409686e303ca0e2c1c681ff186a16f44fb83b507b6294c66e84e90f2226543ae888a87b71294235823d1446211a0ffc305094a111c368886f10ee21140ff8895108208f45b0880a814f1b4c37d839f061e18ac2c0897b0b3e029a122c0a3120a083447a8929121e31d41be87df0fce1f944a68841127e04bc489844708c209142528bc501860f6a230c2fd06fa187c45088e7097a1184376c9250d13196431c446198ea1f9442a893f05fa0df430f88a1041a178416883430ac630d43be84e916ae) (q (ReplayFast.packedGroup 6 0x1bec1cf830f06ce2c141f9416b929a177410386cf044a28d444588bf160e0b1c0b5890903f21d3c13842b187ee149a138c305174e3532048ca390e26181c1158091124a0b445734091808a28e414088e7045609c438986070e2a1e04636890f099a25446c7863d0122244a138c375179e2492115ce53015d063617a816b873e1bec1e783b10d6e223c0e5836507e60fac138897a82cb13c405e80b51ce102be48280af02ca24a430f837d1b3d05960578905050205941bd85dd041a239c14687df0fca25343ae893f11162e8464e8d2d1672395c158818d112d05960578bcf14720dd449240af91ea0a04022822b015e0426482837b041a164c49488e7017e187c27b81b501761f9c3f289370ebe210449f88c102ca0efc2dd870d009a013c22f8108815f241410680af124a327443c87e9017f241452d8928815f2414106859305ea239c494861f06fa296c3ef87e70fca24dc3c98841127e23042dd83b3077e117c1ed80ab015e02fc1f28909073e0f3c1d886b5111e05ac24043e58dc61c342798583101d0f6e1ed83e512120e7c1e783b10daa06ac6a8891287cb04846ed8d951502131427985691a0a354473180ef102a11421edc4a712261b541e789091bb61b8c2b2870c879f1bec1cf83a507621cd40cd83e4877f255c48784a915e908ae1408045120a08ac49282fd1b82241464e88790fd228e41068c8b076f24144ab8958845724143c082fd11ce28e410681210b26255c487895909521f7c3f38a33129a210448987a916961b541d382f30e621cd431e8389073e085c19e833f121201cc11580f10dd626521d3ca3907421c6a1bac7131632142c636432786ea13dc702428186920d2c140832687270e8c10b8a11076d0a06482837b021a23d410682fd12be004c69687df0fca22844a6875d0c1e395c50d818d05010c9e1a58327179e23d2193c34b124a23d41938929139e21e43f485ee864f24140e4810d1472004c31e832707621cdc508854f15510c9e4828389073e040c696415b8512056c1ab407d8ece217401d854100fa15b2180c96d18610bde06d84bb05ae351a179c54d0aa231b4635807085e3114c25784571bde11fa122c6d30b3e1b1211dc6d5122508a618b8c7a81af1b4c22c854d0796127a067c0d7019e0032080c4b5020107a602e800c830b036c5f380f883070bf415081bb030a060c19f41c78da60afa07cc0f9079d04be42a861a823b36b42ba8d8703d23082082c5910b261b4c36240f9838e0aca07bc63d0cb2189449240478cca011a04fc60b08e901e628b817f013e05ea022c04501ee0d2c4738347047228e46d18105023a01e4097890912262414404890e80f3011451c8105023a03dc1a38da301f20d2c473834f045223fc4898905121e03cc252820d06f622d403c8b12845308ec114410581ee0d1c0228a391b4603e41a588e718860e241cf83ad05e21c641798547020a162c2fc824485e7244c482890f0206247a178c39f01ee0d1c0228a391b4603e41a588e7188624942708517121223fc15b81051c2e2414520865e85df28045a7817e856f244c4828015121d03de0228c43147203dc07c82b70e6e0ab63898ce305590ade0228a3901ee047462182b70da617ac1e687151b4615dc2bc83be856f03e40228a3901ee1ccc62187150a260ab438940f981f20112156c5f90c6d09f65248ce30c6d091651d863681ef011451c8da3073e0e24621890901ee239c07c87130e2a243c47a89251c2e0c145e785f90da60414398815d8b86244a07cca390a06291c38940f7808a04bc1cf89091472368c10b80730712310c1a488f5124a243c48286c1055e0c14064812106e21f7c3f387e5014622d44a68841127e0cf46398a391b46243c2a385451226291c07c80f70e32251c27080c6825f28e428b8714808b0114494411d8daa0bba06ac2e7015901160ae811d01aa1cdc0228347120a04bc05d8dc90fce210413e8909055a244c48d890f096e37dc12289251a02257427085890b0a07145a082b70862199415e8663148218cc1e142ad808a047406a815d068e2414097827d121202ec36a87350df21bdc1fc84b3048a10c4680858509c2257213ecdc90fbe25341bf82fd02420d3c37d87350d6e1b5448980f31b3a0d0403c84a1092e091617a83de825f011408e8347120a057406a81cf025e244c114890906e60c844878511096e1622114c6fb0c6a1cd435b849681ab01141c4839f02ba035448980f3073e242418286e3042e075c1c48347038624143f683731b3a247c45a87f9121e02ac1aa8511026f04cc0bc40d592120c143718347120a04841b9812f017612c46e480d50fbe24dc487894d0fee230427d833d06a626ac6278cbd03c20a9c3068604823b04740ae8547008a14b448980f30452187c09b86e306ee09145bd890f068e12dc2a582f30a8a24141068d8107621f940d58b410afa24fc53d82f10062249463f827c848b011411dc54b05e602b209bc61f122624241a386fb120a0df45e282fd041a243c4b087e5127e04dc1e68c9d18be2492114c547008a057408e89130da203cc086854b05e615142968347015a24141bf80bb178a0bf46e4890f0fbe1f9449b894d127e23041a0821d0476242437184b7048a01c415685930452365422782f1124a34042ed8c7f12ba16d410784fd101d0bc632e81dc855b) (ReplayFast.packedGroup 6 0xdc43a38a6d0eca00ea00ac2fd09e212a44b88015036a256465f87e70f1a2194420811b022a369c23a87a9169600c403e80ed07661e8c2f383cb01ae17b41f48a3b07f1028e48788f509e2060433782e709e224145688a39032207dc10780a30762239c15b86d50e661cd4575819b052a021c0ac40a385fa0e7c4848b8b0fbe253405188e6832328e44ac87e5127e33c463f4181924a239c31689b5056e0e9c51c8c6b05e615ea0b1c03f00ce011448289a902c6243c07e89250bc213c406486d3041228e452b87df0fce1f944a687f70ebe210449f84a3018e2fdc5a68181008e1cd44f983b1137a1544489418185fa13c40648389073e085c406890900e6087c1118371128a18140d785d282c726a40868045121e056e27880af8192177452b87df0fce1f944a688410eba24fc06385c081470e245ad821680ff336c03f844b0add019e01f80671251024625485db0b2625643f387e51466210449f87a916962d345728b3b1049019e51c805391fa013e4ce8714807f02bc02782d10bc218541038091008a019c3a1803f070213dc45583d1149a352446388c10f7e2274215842710821f5c4398625050a0a2c55d8b4d0b7a0aac02686a90ca2224c409876907762cb401c824c807f013c0338045015e00fc04880530692117c05141438d761be437b83f91a8e146c24041378a360fe2051c7430e060b442f082070da6239c07b86190c4a109c31e80a3121204b43718875143a271434e87ed0f7e2e0434740f78e860b442f08615040e229c44e87c710e2254c4818205169a16f46d684f31bf5014e027804500ce1d0c05782d10bc2185410380910da6243c2778903113a18640e9862501ee109c051890906ee1b8c48a8875138a231c46085950fae21cc142834304a6014c328808d90ae1db2033c0671252013c33780af047200fc04886d3008a28e43898ac119c60ab438a86370e661cc41d183a11c9224bc1888235051d019e09b890f125200fc057804f05a2178430a866f040e08e404886d3008a28e4389871511ce338c156827b09c212a431b87330e620e8c1d0855307960a3c0f8821d19f2091c19787bf01562372027c9250286187c381813711ce02bc10380910da6011432c80a3121204b4371808d121e060403384f7036a1c3453188bb118e23043fb87a50fae21cc7018b03047e2ccc4a486a90172056c3a782530eaa04d41aa81630322013c2658b9680cf04dc473814301221b4c32c80a31212011401f80af011a243c0c08703025a038c32c861f040e178c34681a100ce0b1c17c87d305160ea4024851b02fd068632c86d30bc61a3416387c0830300fc0488659015e1b4c02285d90d1a284417c83a307520afc21986bb0d2222b457980ab01c6076c4a4408d8da6196405189090dc61c0c096861f040e118c254870d0bc61a3445d88c711820b1c50882f905ca1f5c41e887313be0a2c14283a3075208fc1dc83b50092096439b843302ca0684046869102f710740bd4143812224a407e8924826f0d2401f40af9ca600fa051c6fb0b01019e32c81bf03962844345403f80ce02bc48280a31252011427b861f06f60244369803f0bc2249432c868d14220e8c15f86db0df61c344ad82ae814702bc04880fd124a28e448280670da6011409b80a3121104de04880fd1472050a051c615041a0dec4b387e5127e2aec354875d0442088c2f08ba105a22e1c3ef82fd02461f4c145804d04062c0c3fd8a210146384c1c4838d0e6a0c3429684e70995019e0578905012201140338137030106361be8dd883031b4c49488e70302242437d839f057e249453b81e483030df430f88e7041a188c3718d8108be1f7c3f2893703ca1f5449f88c1124a08fc5e4870d0cb2139427985690aca1a341638a1105160a140c0825304b233ec4158923063904de03380af120a24a41be80910da6011409b89090df60e7c15f8e1b124904de0228091041a187c1be85ef031a243c06d89371182072436986e304aa1c343a184e1124a196409b809d0e660bdc51f4137871204dc668418d926e2304369879d09de249438686590db61b8c0fc4067947205ac057823900ce0d320b5c70302d5019e48282fd021a024407e8925147202bc369806712120ab42c040678bc20b4430a820d06de360409185670fca227c3e983b507721d7449f828b1ad62e8403a876f00cd02be47a818d015e2414022892909ee0bf41138678831b23d40578905041a01141a580bf11ce24a43f387e5126e187c1be88410faa24fc46083bf08be089c3848ddb196e31946d686a3121220ac2dd818d0f9e24946fd800100320a2c14482cb04c9089e4948091008a1d0c492865905ea1a320fcc5811211050e1cf809d04f902be48282fd015e0dec10689a911ce02ec19287df129a01140a1890f0d02108c489809114721b4c0fc809d0e6a27d42a6871107f212bc20c41f985fa0484048838903be0cfa0a1c5590fce21a4420875f0f261f7c4a6837b041a1a0417e80bb036a13c42548b23082629b462289711b4e2d2c025807d12da1e5c3a58227028502be47a8a390e0602bc0b5c9fd0e2902be4d488e7012203f45608a39120a0834022845f01860edc51989130bce0ab456e4091815e02440b58e53124a0b441128cad125105ae04880af0502011447389290c3e08ac4e7886f10f21f1c0b583271212))) (q (q (ReplayFast.packedGroup 6 0x285a001c32d053a000c01286fb014203a2037c6d50df2153439a4003853a0a5c043802502b20184074806f07ea28f2000c2250d9e357c2548389073e24241bc86e3060a287c658810b02f61fb43f88449078e00040fd887112a6214c40c8b2b00061e8a03ac01d007e24944ec80cd121e038c3618075076206fc0e580710cba05c434a869307c20f6423f4075803a038c01f807502ce14244f540cd807e007449280cd00aa01444ec803b002a011406e83b1037e072c038865d01c205c407c81b282e31cdc4f586f9099a1364399817d0d6e0a4c19740f9803a00fc49286cf008a005401d805500a2033406e89d9076206fc0e580710cba1cdc29681ab09de11dc48486950d2610942b68863108a03e4405891281c30cb4068817104ce0a5206ec45f08ee27643818217075a016406e80e102ce05dc26989ea81bb085c02c838908ee242418286e313b20cac19680d101ba0a540ed89eb03e61be40bd86d30cb21354398417b844a287c65887ed0fe22e544298be280eb007401f847713b2085c1d0805900ea249a0b4c3050b2608942da886f10f2253445487610f8e2e041a088bf160e0dac079845082cf085c1d687da81f31b5418280150dc601542c9822507c222a42228bfc81c3085c1d083ad00b2249c5cf817e81bb2764196829d00b205c42bf40cd807600fc00e8045094212a4253890f1226108c0d980e315be1b5416b814308fe274c5d889eb1a8e0f8c03ac65507250156729801c807b13bc2548c6710ca30541bc86e314ea25bc6a08c79118e0ee43d28bad1646150421a80548077308c00ec905003a00f400a8045007e00ec014c239005100ee1bf84f70076184465288c70fd2372201dc0bb06fe06d427b892511ea24f43ef87e7126e1e4c3af88c11b22058448981330daa00ec48486fb073e277456583a506ce1cd40cd83170a9a01c400689eb00ad00ee05d81b5135e0dfc27b816105fa04843718e0312ba04e420586070c1a1b643d187530b261d9c6ca8451095229b44b88075007502360b4836280c70384006403d807a08e4014801c807b00fc00e8015008a018c33786110e86023406689090d6200f40df81cb075e01c4159816704d20c5c1b18169052a07dc0068a55042a23ba01ec8f5007e1ac437d82e701ba0d9c15983650292053402c826f001a0fe401e805681bb00fc17386b1002a1c0c18b800d00ba085414e82951c2209bc1af817b07f1033600a82ff06e601143a186111bb6231c3f4831f040204ac5f088c510d2230c42a88bb0fee2534371803f011a048406681ab037e072c03888f5053e1d2c5c08777085603743ec8abd0bfd03762ec85db0da61994118827f008d033647a8015008a1d0c308803f011a0b9c1d8408d87120e7c10b83ad12120bf402c83731bb625cc46381330fd21ce40bb4063807e007400a8045124a23d408689d903a624241b98063150a06ac0df81cb00e2197417188fb0e6e181c4f586230a1211542a68913094e3544055848107ae0b5a031c217075a01645ef402d92a621c46b2401d91ce241406b8015008a007427b837f12be24dc4608e4b120a08e401f892513b2018c48486fb073e27740e3802d046e09a432e82c480c72494028803f002a0dfc4af87e50eba1f7c4a682090242289c03182250365014601f85dd0365007600a803f008a07240f28743165e242435880cf003a13840bf81a101f1007600a803f039207940228743165e24241cf82090e8635244348611165e060436989090d62033c37d85e1024201443838cd51176231c46088c3129a1fa43e3887310aa295c5a689f70b6e00742c8808d121e269c35080cd07de061410e80930a1200341fc80dd04de197c12080a4811b00741508121016e11a43a7836900ca063c0c1856e80a318443a18b2f03021b4c48486b1019e1bec2f0820902421a8c55d886f10f225343e38051121e269c1f78185156e142410e88b907f20034137859d0cbe037439d85d709260292028c5e10c2208243518abb10e6227c3a1886f129a0a8446088790fd21b7c597818105fa32ec1548427076a19f4343840d0ca20b540468050830308241128c2b030220343c38a6a83d30bb44de82dd028a2db40f4817683cb08e400a803f124a276401583b1071234b40d94167873e06fc0e5816683a70e7c1e78a850d6e072c15941a180ba275a06bc9a911cd005600a80d71251064658587a91696265452c8c3f1699035e7298a39007e338c38a88fd126a011428383f91846014c492890f099a178425481910da61cd41c4821700e6035c3c5878d129a24ec5ca88b681af02f425481b51afa045448980ed01ad06463348d8f047501f608a80ef14b21d3c608842b09c62d4a00ac01500fa24a20c0c5930fda1fc4438875d10a635ec55d4163844a164c17e85e10412295c3e187df0fca21ec49f85f10ce22aea03ec03f1472141a00ac0151251019e22289b2802b058c01f8067008a241400a890f00fa1b4c1048ad1007e28e40228e1f0c0e18c438a8523099a1cd41c4839f12120bf453987df0fca25343fb893f01470dc41048121101a289c00f821f0ace16dc51083b50b2a181203ecaed11cd0056051890f11ea0b9c27886d3120a2b4451c88e7056e00540fb820100fa027439a854d148e0fe420f871880fb0bf427884a912e206d41c4839f042e265c484807301de) (ReplayFast.packedGroup 6 0x243c47a89250c3e1c0c10681210b260d2c08488e7017e02ec3ef87e70fca12dc0ee8c4710f6262c4548793127e18f42fc800914ca111462f8d471c7629a41e283cd1c3a06ac2e383391b99011630f80c91356256c64a400f801e00f4494403f97760002007c929120a000c1bd820d124a310c07e84f10b26003c2ee8a9b0fce1f943af8841127e349c0638ba10c4200fc47384a916462cb40b282830d5a33a201fc10d015d003e4928c43120a000c00080fd09e203241bd820d11ea0bf44ac87df0fce25343c9875f0696239c2548da7164625c4522804b1cdd000e01f8905001e000c492890f008a00ee0e7803a808b0df4000873f130d00fe4828003001e24941be861f000231d417e8ced18ba1f7c45081cf09c213744088845187638f201ec901124900766218924801f24a400180010472249407e8225001e250a001c925003a073c001890f0077144471d4003803a24944828003125223d400081cf05fa0bd41068a1918ba1f7c27084e909f2253401d8909015a0d2c1c489c111ce110467a858f0966244a01dc20d05fa28643ef894d00020e3c4fd82b919a2096404c8189176d007648280031252000400ac2fd19d9000e482892511ea083462180fd06961e042c988e7121e255c1db84a90fbe1f9c3f28841127e1ea45a58003001f1bd41ba40038fee253448282fd041a0484000890902061ba41c789fb06aa06746898d531702189a000c0450076011c00a84f700021d0c308803f003a0154086803d121e000c369806f0d86274c00789090df60e7c1878c71154a253c5378881131207dc04783f91a9221cc1fd884d11821c1c34d86a51a36351c5fd881b08fe244c1e484a11a05003e48786c3036a13dc2f087430c220de4371830514ea22ec46388c1118623143fb87610f4a21cc42a8e0313ee36ec03f82c7059a021c0a8808f065e2ec40078adf0e961d3c52c84af0eee2e9c29a8912811f07dc19481051575021e4fb83fb115e0ef4128847f06ae12845ea81a880ff18442f0874314ea230443989f7036a0de427b88c70f4a380c46188550f8e22ec3fb86e3149a2e0c33f8427157a06a41ab406f836a13dc2f087430c220434055806d094e328c3c6878f10e2254c016886704160472036c90f1226108c2578d668007007401f8045002a00ec02a8001008e00f448781b509ee17843a1861100da242437d8acf00060e7c0ff830f18e22a9419789d304de11740fb88810d8a321451a8d4907f21b5443982cd10d20fec48988c1094e361c61240038df602ac64381db00062772036c743060a01bc53a400387120e7c10b890900e6000a01ec1b509ee17843a186110cde02f42548d5f0bfa1dac489878d10ca227436a8115023625a427a80ed0a5a00f448486fb073e07fc39d863d15d619fc31f8243088a35244208b2c80a3142426c8178808f000401f801d00aa00ec00a804508ee2424028806d121e038c3618075013a011c1d883ef137a0fe40a386f90a12153c26f4047808a00fc00a801d007601540008477121201440368075121e038c0df81cb00e2050c0234075921e038c18286e30bc21d0c30886cf004a0e2c03787071b5a13845708c51076612840b4406f844a1b3c45d88c71182230c4a687c710e62154322406d860a1b8c2f087430c220c6427784a913f21a5c46087ed10ca227441e887313c2336c1a189f70e9e09c45d386d317e62e14614869d01562aec0fb8a990e661cd431e852d0cfe0b3403f405188ee242418286e30bc21d0c308831907120e8c10b83ab075a01cc02c80250da6014448780e30d86059c1f781770a120fe40ab86f70b3a2e92028c3050dc617843a1861109de27e434b88bb11821fb43fb887306862fcc5c28c290d3a02ac502860302ed00962c98a1f0fda21c44a985b513f21c1c1d9890f09c2038c570400180aa00ec086803f003a0054022892513b2014403a8001121e023c1d880250cb2071c04e87370df2066c4f583f902b210e416f4025807e007449289d9008a005401d805500a201d4000890f011e0ec40da810d0b261b3c112806f0d86274c012815900e601b404380a912121bec1878c7107e62a9453783e30c7a003444081f70daa17c404988b91226220c43e83fb094e03cc3b087f510e22f541a085b9060e203a054c34f06f21b8c0668279071a0e2c0fb86b30eb2286c51a88990f7a183443d864f0be100960cb8195004a269435b8a17065d01be643832d00de0db4484406f990e09b40ed80ab044a06d427b810d06f21b8c06e85f10c7a1cdc296819b02b2021c054845b053a0fe4303806f0e1a244c45d84a701c303cc19840dd8dc60de4441887d0f4a1f1c4a9816108162c1c386860d1c25023e0da84f7124a27643818389073e0e8c10b83a1121201cc1bc86e301521b0c06686d30cb2023c30389eb0e1a1be445d8731129a15340e18912811f116c04782df0112249c15883dc819b0c1450f87ed0fe21fe4429835306aa17c42f98135162902a603980ab190e076c188821304da000c32c845b07f21be422a824480070c143718379044a287c3f687f10f42254c3ae840b160e2512000c07500aa00ec00e803f124a01444ec810d002a011422f8d5f122606cc36a8001076201bc4f58003004a056421f80870d2a0a7432a8ab3142e07b437d8312804b065c0cd81950e6a1af435d8a990152)) (q (ReplayFast.packedGroup 6 0x83400080030e8218540258958813712a451783b902420bf452b87c30fbe1f9c3f28223043e25343c98841127e06440d88b088113243c254810d120a255c0018001041a1d0430a83b700971f7c3f387e5129a262c3c98841127e21545a585b718220a845ab86a31905010600580238006176c2f085d900020434482820d0e8218544878957076e23d44be84a90fbe1f9c3f28937122625344c58793108221a449f885507961ea423885bb07660ee4020804b01121a0c212855f0045010625481210e82010404d867308561c8c39486e5072a0e5c620409b89522d2c3a086830ae6191c32081b91c01022631e87211b361752025c53709520b2c1698675161a0c0460082570bed01063a082d30cf619d42b981b11add002e4738003135a002c02588f5120a24a44878041122628ac22380010a66000c168820d0e820bf40658089016e026c4ba8b870e9620643b383c90072124442486ee8137111c00085330e821ef43df87c5108a2f4c43888691ac63554040408985fa083452b87c30fbe1f9c3f28223108a21a43ae86ef1ac5010600180010e8224141e584b50392026c08186f505fa03fc487820d0cde027404484e10a1626742f68041020204c4056855501da25c45d18cc707d601cc057886f10ee25344208885160227b2057c00100061d0430a8b330b7a1a8c1d983b515fe0f9c58684250ad6186a020c041008600344e08274815b0bf425a81c90002000c3a08615020204c42aa80ed1746331c1f58073015a39cc4378879129a1fa44428a57197602dc4f640ad876611a41f38a57084a04bc3f240898dea12d41e5800102f205fc0a2814d0836155455c81250e2e0f9c21080890885027637a84b50dae0f2c06780eb023e0c543ee8ab908b20fac035855481370bf4168820d0c2a259c2b381230fca0ecc44f875d0c362fe44ba404b8002000c3a0835d01ad002e2f088f4800724940258003121e12dc00584c917b618e404d85010d8d002e04e804b0006243c01d8381001623d425b843b00021b7430f8703020e273c27084eb09fa21bc71d858510f6071450880ad0aae29945828694815b10ec25b8585090a30142a18d470bda1e8c40c83c71635000e02580ad021a000404e86dd0c3e1c0c00180af070213ec0b98811020e394a057c04b087602b4086809d000600040e786cd068e23d405785e31022244c0d180f3017238dc296880b109e211c3b087f510e227ec48480cd0d560cfa066c1cf07120e541cb84bf0bea337205cc04b013a1c0c1a285150a0a1b1c30b40af840e012c21d809d0c3e1c0c0008951146a18f41638695076214840048a65034e166c2c740ad9846000a005c04b1886000c000843b03ba311c00584b714ca17e471d85851a8e07146028556813b012c04cc01d1251023e3748560810f0f2c03fc98b129a0e3c4cc89fb0c9a26ca02ac75312721e6c0a0872a8097249402588e700aa021c03f808f121e13dc00086dd0702041c0cc89130132003c484409980021cfc1c089cb118e1f5c30f82071606230443988bb129a08fc57880b91291023e27b80010dba0e04083873f0332244c30f85e30796147a043c00100aa1cfc36e861f0e06012c473800300fe081c043890f01c6023c0498a0b0e0e36b409684e109e6026404e87bd10de222c61a85bd0f460ecc5b98481138e108a04ec90f01c6000436682070e7e1b74422898b013a21e43e38e65111602b4299848d19962c72056c90f0002003c489409d813a243c103861f00022efc2de86a9076602a42118480813b243c25084a7084611f204cc90f040e000404c800f0f1621bc48984a7138e03cc1ca839719921d644ca88170b2a16ec1dd80351bf9024e48780e3040e000439f861f11762304422887301260c3c04c8bbf0b7a164435483b3013a02a44898423082a24bc4a784810dfe04da054c6cd1325027648784a1094e23a204cc001003e003c48984a70a6603844e3409391761cfc4638e650f8e262c3fb894d0d9a1b743818909025a0c141c7897311da27ec67f8099003e222c546408f840e000439f86dd0c3e273c4a88a3510de21e4439864b0c920b3c73288c10eb21c1c6d684f31055021e000807f00aa187c39f86dd13f2230443989cf107a012c47388bb108a2314434810f1226314c2f184a90006118c66d88c70f8e262c4a6820719ca0ee411c87030d9a021c049808f13ee2f5c72f408f8c3e000439f86dd13f222ec02588e70952231443488c703261d841038ce507720ed4460801f0b4a023a049c30f0d9a0f2c36b84a90e7e1b743568bcd1752260c055852d065e173435c86bf0b4607aa047c6cd129a12a419e834111520e542328b0b106a296412b87aa810f1b34484812d060a0e4203fce530005015602588e7000624a401e84a900a206d472980fd0bba0c6402880bd00021b241128b6f121211b437a838918b228a457387ed0f1a0b2419e811b1b4e30da028cb1906ea1bc44ce404b8692000a023c129000101165ce80511bcd003e22986d7079612bc5ce82bb1879000e0008925120a000c00780470096015436e82fd18ba01142708bdb121d01be25c81d50136045c36386388097000442d804b118d01564e7887900971fa414685ef11cd011e4928001001e1b740018905041a0bf4022890f008e1f8c62e84e117b5011e4828003001e000436e82fd008a) (ReplayFast.packedGroup 6 0x20e4421883f107a21ec3b0885510ce24b403e402f8002190c2ed87410b261b343748b91005e233446884ed1052214c26b40398b9227a4314804e805f000432185db0b261b343748b91119a234449d882910a6027a00ac0030c5a216421989e90e25003e2f38ddf0baa1674161866a80170b8411882730cc20b12001c00b00061854000800f0dba1cf41c08795118e230446187d710e62154017845f002a081c16885e100ee27dc31289c5050a2e842de84050c8e0134530402f801e000436e800300160e0439e8795118621544608873118e1f5c45d8615121e005410382d10bc201dc5278b03068627dc3128285080a30d432382650f961f343a7883300d20fc409d8b5f0859005600a800f80d600040018929005e011c48c8741001e1784168800b0c2a1b3401c89090dea06941a4891311ce14cc25380f3036a348c5e88395072e1d5458e84cf109e123201cc06b0002000c494804712321d0401c88e717560102035c001000624a402389190e820d740074047925200bc00782390016000c33780470a0601b448486f5061e345c524827d1afe30cc035816d02aa252c197406d9252000402380030cde00bc007890f001608e40368ac10dd20e3c182834911ce02f4013891309660f2c36b8079043a175c15686bb181a30f44a58a9880f3000c0008221133623b2036cbcf0005011e017800f0006243c0058c2309e206d405e84a90bc2185446e878d0f7e2c2c08a8d1515d2088201cc349005f002c00789050072117c1bd80030bc20b44103861512ce0bf401781230ace1f9406280b30fa61d741018b87101d00e60058905001e243c064802f80061854103837b05a200bc3e9828b009a0a1458182030ff61784000896705fa1f0c51085670fbe1f94111821f129a1d7449f89751742011c13287cb0f9a1f243b4874f00d20fc45b9803901ea04ec0d6818f0f0900be49b8d78801f394c0078929005e2462025c1df122500be005890506f60834000802f01ae043434080418116244a017cc890005003e47a8347001d009e25284470002292c5da815319661fb429c83c90b2a24ec5b588188047164c0008643060a1ba436687f710f6262c047835514861cb42248135078e207429e402187961b3403f8019895206d427880bd0f1620e4431811b08ea3244605400f925223d4001890500160dec17e820d121e032419287e5127e32742f387df129a000433780d7001e008c48984b307962b0400c8e411bca1c642bc802080470bf40008447178a247c4bc8d59094a032c29d8395195d003e482890f0046012a005c001001e073c001800b0e7a009c288806d031a00bc48240159ca6000c00a8000804f000448780410d9a0d24473800b000601b403b8909061e17841038a7d001e073c39e80791226129422380f301260cbc01388bb118e21145e987c71016122c445853b1639009e07980010d9a000c03b820714fa08e439e86dd0c2a2dc438384e109d205fc013821903b6020c32386410cee0212041c0f3094a000c31280831136211411e409380020d2447380f3094a1b3400180770bc2081c53e873d0dba185405580d103b6020c3238641010a22ec46388c1108a1f1c41e880b11161712042c4a505a22dc438384e90f4620ac40c87730f9e0f24132852b1662213c01b80350fae0a1a041c0010d9a000c2f082d10c2a18944c68b65114d01e6000890f00820d24005800300da01dc484830f0bc20b4453e8239001e1cf436e848509660f2c36b8085065e252c61e86bf0d76020c2eb863d0c4a226c44e898b120613a403c40858006000453e86d7069201dc484830f0bc20b4433780d1065a30342cf86bb0106175c0fa85a1057a19aa041c239043a07bc54f86ca80f3000c2f08207000218945fa889d10ba21c45ab406d9ca6010600080030016005639e86dd120a0df40208794801f000c000800b0e7a1854036845f002a29f416885e100ee24240c689050692239c00780f71226024c3128d231b5a191c5c740158016394c0008015120901b6001800b00021cf436e8615121e13bc4fc88bb1182230c462898b10e62154434806d00f2081c2f08619154e2efc4fb8dbb0c4a30d421386a90c8e2c341a488e7095230a4617898280f3394c036c0030c2a0004005873d0dba243c4fc8041918e1fa43818905041a02fa005c00b039e24a428b85250e2a345c4f48431084201e200ccadd0ba2377c160866a8017006400580e308be24a44fe808502d50066482820d0242002c22f800100061d0430a892913fa020c02082d10bc22884091889f0fa6233c30d86251b762d2414584270c8e2c34393800105fa0e5c2b3801918110106482845f0002000c47a82fd01ae04344a089610bce1f7c19b891300da299a005c00300160104494890f1ca60d2447384a900060b4400087410c2a1b3404e89130a66111c69180a901e60e541cb884f108e212c5e887590eaa1f1c42a80af01622e22057c44709520b4430a8beb05d2237204ec00100061d041ae861507961b5c04e87bd10de226c5f8409d8002000c3a0835d07961b34168861517a601fc48480ad013a21e44398e65113e2c8204ec00100061d045e982070c2a2ccc4fb85bd186a1a8c1dc83b5013902b64c58b5f1b9633fa04ec98b00021d045ab80550113019464140418bc2394a005c00b00820222025c0c30952)))) (q (q (ReplayFast.packedGroup 6 0x187403c407d921201dc1bc84fb004600043748c2300fa31e438689131176020e4a68001005e1b3460b8a910796249439e807e80fb000c000890900ee1c0c01186070c1a187468089d901be01f43fd887f00c501f60018c2306f2000403c88391236244c27d80bd0f3e2eb4182838f13b21ba4506835504a204e41e18753086e217c34a853d102218f41524079860a00041c786cd0dd2000c4a687f7144e23b410f860480ef000c49488fd1c2e2c42011c02309f6394c48280c9107601b64ae87df0c1a18743fb80608047000447380bd18360dc45ba87df0fce1f944a687f7108224fc4948c43124a01b42708baf0fd6283415381e100de008c116820f077211ca037c6130c12018617f837100021ba4001838f0fd62834153806080db310c492800300020dc45ba87e5127e1f7c3fb894d0e32181c1c787eb141a247c01182a703c2318c11687bb041e0ee43e485bb0b2a0982011c001071e008a033c9fb071e2afc1ac406388761a5434c863d0be2178a027cb7917a6369c4ca404d800224e43a5870116920b545b94035800600042c98643125a1f62018cc6901ca27c2017c02f0006000401884b903aa0d2401a851101b6013c26e804d120a2424492873d165d00d6018802f0006013401a8925069227fc482810d00661f7c3f2894d0eba24fc03785930bba08942e08aa30b7101860f0860480772704565403580020d24482837f00ed00ce1bf895e806300c401d89250062019c48281cf0006144425b806d00f20dcc484804f0156236c01780010e7a18442f0820902421b7422f82fd14ae258c57f87e70fca24dc3c687bf119a24fc4608b4d19ce2aec4fb87070d52101c27f84c709862ab41cb89b90ef2203c0198035037a044a018c06d005e000c000806111ce018c484807d120a24944ec80310876037c280850d00121a541e1860107f101f6000838f06f200fc25880ed01e62fec489406380c212dc017800300c62414567892513b200c421d85010a1a002454b869507f2209c2ec85e30c7a180464385930be20a5c23f887d03ee0ecc6704063805e08e45e0406180da00bc00085e10c221cf4041890518460184484830506f20e3c15189e5117614b44a6824b00f901860018083120a01b4000873d0c2219bc25b86dd0e0600bc56f830f00c21384280850d0e0e0fe445d806b04de1bf451b887b001a375c4c4814f122237dc5fd855680c3000c5678adf00c611ec109826b077a0214413829b05da0182042c0031c2201ac319408380da0dfc03c407d9496244a03cc02f00da000403bc73d1bb101b6001804c80d71bf40cf406986820cec18489ec80cf000c0ba404f9196172c027402f91ea0d2c017406395be31a2017c02f000600044738e53120a0134308873d00aa14440e780631212376c1c78c2c80c70b9c0208047009d0156000837f1b92256c684404d809a24a2027c17f02f201740a4800c809b143c588404781a6018a020c5cb12fe1bfc37e803980be0fe2017c02f11e900c625b8adf0076276471d8c691682075c1098267052a0a5c3178060805f0d2c492800305d602644738e53120a0bf421d803b096e17a462383df06fe02ec00489eb17b638ec2a181ab12260f3407983ed006229c2010c49b0929006600180010dca1ba44bb401591ea0004007873f0dba26a448788e709de1b3425480190c2227e445d88c5131621a40c38233121e239c30889f9118a21a44f084a909de230441e8cdb1186215443988bb129a255c17e87a9169600541508db6803308cc4d488e7121e003c4ab8019001e243c27789a911ce12a417e897100021cfc00180950dba12744ab83190d9a2ecc667860d0c3a20e442187e91cca0edc10085a916c6015200cc4ef09520bf44b880010d9a1cfc36e8019040216cc2d589f918ce22ec46388c10fda1e3443288cd1a26399441e83ff18ae1d2c0dc875516e623da00cc4a900021b34277873f0dba295465f860d0b4e1fb44668019072a23da00cc4ef09520bf44b880010d9a1cfc36e83b5003208042d989f9117622a468983c0803312a4277873f0dba1f8465f878d10ca23341e98834802b12a400a8bb3199e16bc56b40158b6216b452a400f91ea24a400a82330bce000407e89250e82243c4d488e70952030c17e897d12260f2c00784f1004200644b8802f040201043d480390c820592020c1b5108620f43b0886717d2046c4c780ef1a0d00e600086cd13161d04297820105fa12a427889710186000c59687a9016a29745bf86a902ca315c39287b70f960e5412f402f89e206d406184a912b232fc3f3878d10ca21045f4856f00ce2cb2007c9a911ce243c00080fd124a25f448985e7005e003c484402f9352239c487800112fa244c1e586d705fa030c18c874109521b34374838f00fe2bf43c587df1072226c2c883b70f522d2c6308201005e32ec01c89990e02157457c893880731ba436688d5119a1fd43ff8b9b170208b43a6893904ba2e4a017c201018612a43d480010dd21d044b885fb160211d462b85b1127230443208701123a1ed2007c22f01fa000c17380010dea00e410a824f001a003c13b40159252005449289a911ce243c00086430bb61d04254800305ce0d1c48280c305fa02440fb820f040200bc4848039036a13c40208b2d08ea2d2c5bf860b110621ec3b087f511360762020c5db0b26) (q (ReplayFast.packedGroup 6 0x23b4484830f13860cbc1d88a170b9a072c0a486b91a8500be00a801d11ce00043668009095213bc39f86dd0e0624946808a770bc21dac4fc87ed0f1a219446688bb118200bc0c389e117a621cc06080b10eaa27dc3a740578012000439f86dd0c3a0ed45d940558fda24ec63385ad08e901366908908807f005400f800909de000439f86dd0006235446687f51276254c20088ed007d0126200813f007f27e46c383830b5a201418587528047005400484a90002000c01f804d0046218c4368865129a1d84024404d802a002425480010006235446687610fea012649d8b9509b5008e01f80230c3a183400a80010012078c36684a909de1cfc36e8003030e012449d8953172a336c5d48b4b18921ab43d188251272201c40c8e3107060f1c1a8825b1722042c411404980021b3400480030fda1e345858835144e0e541c18cff150500fe011801500021b3400484a90e7e1b7400180c1016200fc431886d10ca21a44a6898b0ec21f1c732893b003604442d385b308ca00dc66486af0666092201fc0b10182008c00a80010d9a002425484ef0e7e1b74001803b11aa233446787f50f8e006c2d385b308ca2f5c4168af1164900ee05880c100021b3400484a9002a13bc39f86dd030e00ec2cb81fb060e00e44148871153900ee05880c10c3a183400484a909de000439f86dd185e24e4298898280731efc3f680010d9a00240018bd709a22d72011c01500021b3400484a909de1cfc36e80030ed627e43f6878d0f7e219446688c1030e20f466d802f0182008c08884291b7900be00480010e7e1b744fc88c1107a0054254800317660ee426d4023802a0024000873f0dba27e4460887313ee12a4277883d19b61dac46686cd10ca061c45d87bf0f1a1fb400180c1171a04443a8846517ae20142d5808f0705007600e801588be0054004401d821a002427780010e7e1b74381834913fe2414090801d06fe049c4928d010f3a178466a8d4913f200b41da83b910d223044ac889d119a21cc05b846913ee22f4026401d8692241400484ef00021cfc36e89550e150026004802f121d0026001800903aa007401c8023124a276401d80591161008e00e8003001200040ea8039007e24a4329834900ae27fc48281210e7a18442f08023005a02ac46680270a2a141425e83f90dfa01ac0f483b107122704556852d039900fe28b85250522291a01cc00300120d2402b8001120a032452b87df126e21ec46080770dba029c4d589d90c0e018a00ec0030002007400483491212015c4ff890505fe1ba40ea838f009224a41b98daf057200fc3ef87e5126e09444a687f7127e23044fd8b2b1a1224944ec83b100aa1c34303819d03fa0a64260803880ab24240048349120a012449483730002015c4ff8daf126e2304684892509c21372024c0030092007600483491212015c48282af0fbe1f944a687f7127e015c00180090692241417f8001071e0154051892900de007202bc9a9001101560648b8b09f601b2011c0010dba1cf43088707118e23043f488731aee0c8a004c023039e000c02a823900120d341878d21004e145428283f90dfa09bc0358c7b146e07a450b816f0529009e0bf817900be01740a4814d07f201ac006400991ce000401181cf000624241c78305004e015c00489eb0876162c56a815c80af242402a80010006276421d80630d32220c2f187f5182d009e02a88e7000201dc36e8703124a340439e8b27004e244c041805711761dfa013c30500020e3c223802702a60464659405780ee249402a85e100021cf43818d01060a0e3c36688e70046073c04184b310de226c2c788f3068610943f78db91709015603b8703005e008c0e7800311ea0b9c06a834700aa24244e0839d0082016402b80790a2a0024319826f111a08a4006407980b22804177835b1119015e02c829900ae09bc177851503a1015647388f50002008c0e78003068e2414061807706e620ec1908937122623046848925188e27ac21d8ad48093145c588402380aa08e41a688e7017a015403b8023000601e4024807d001227ac21d8c4b0346244c48d80f31072210c42287611016045429681ab0b1501f618788e7017a08e400086cd09f61b743818003124a1cf42f089070e0e244c45d88c1118621ec4c5883d10e6215448880c717ee27dc259808518660ff4319839b083a2d0403e4085800221ec488898b0bc21b3409989890e562ae44e6804d0a5a1114265407d87122704556843d0b0d0126011807700aa239c03c8001000601244ec843b00c61a5434c887d0bb2178c43885930b6e07dc14b826904de19b2024c0bd0472000436684fb0dba1c0c0178003124a1cf44838707122622ec463887b13161e9448884b3009201f470785290822062c70a852d137a2aac556407d896616242c78549087a26f471540498002000c0d581c5168226f41cd826907fa0a64099804902bd01e618780bd00021b3427d86dd0e06000c3038d0113b210ec0318695110621f443f863d0f4a24ec467891b122612cc03c807d159616341c48dc680fb27645a083ad0cae09a4558899107f101e600086dd000616142c7852d03562d041d6872304d20d8c3828d4a80ab01dc47a823311ce23d400086dd00aa37244928937118226ac3038c4680472424011807709f60de403e890501920abc4ae87df0c1a) (ReplayFast.packedGroup 6 0x244436b83cb00410046011801f14120042011c5e1169a02f400484f1095200043518a5d157620e442186130ec2013a010c4a910f221dc3b0884110d20454237856f01da26fa00fc5e1017a0024254800116ae004441c884317a61d845858c82802317845a680bd001213c425480150002000c06380b50f5211bc0b28b970ea60fc4356821f100a1f3457f838504c600440f3401b801200045a580ad107100160048001002a24a400287410035001600a8929000a006e0288924800b001c001845f002a24a4004800f0036242400284e1162100162f080090952000400f820b03f6001446a88cd11a623443fa893b10d221545788dbb085606e45574005803e07ec10580010dd20c1457f838f0d9a0024001870119fe00844a687f713f6019c0778004804307ec10585e1001212a400088391136336c5bf874b1b76320a00fc0010d9a002425486e9071e17ec1828aff164e1784001801d129a1fdc4c588ed13f62e443808cff043e03bc64f8b0f006e06e416a8575168a093200ec0010d9a002425486e9071e17ec1828aff0bc21ef441c886310de2f5c66d8ae50eee251c5ab85310d3d006e37a80528033002422f8015001e178400380010d9a12a4086820912ae0bf404d8a2f14ae0b3416a83b507721f7c3f387e5129a1e4c49f8b85169a199c6204007802a24a4004845f001e000461189050032006c3a0892502b6001a00dc0031846241400c80c9001213c422f8015001e27fc494800102b6295c00387df0fce1f944928bd30ebe2104434893f10aa17840638b4d17ee006c37387490eda007403281af14062ef200ec0010dce17840048c011b162bdc0db86850e3e15c200dc0151252308c482800908be003c00c80c914ae1f7c3fb87e7108200040ad8007124a178427887e5127e2fdc4ff8b4d00c2242437a84a312260f2c36b88e70f5a21544348bd31316048400d8b570112178411c800900022d646c58af700e606dc34289c10ae218f42968e6c8037262c0048001098214c422484cb19fe008409989da8033000c61189050242002422f8015001e27fc47380011252072400c8741124a0bf44ec89b1000e0ec427085930bba0e2455a8bd90fda32fc4388a9d0e3a004a00cc8e70002117c0e48003184624140908009002a003c4ff892905fa006449289d91362001c4ce85930bba08941d885ed07121ecc55a87ed0fe221c43ae8853166e16e44728c5b076a01ec16c40198006308c48282fd11ce000422f81c90012005400789ff1252178400c84e1003a2424593801b126221c452b80b71976355200dc0010fda233400d8998803b1bd42e580cf004d0066004845f002a003c0018c23120a178417e89ff1252000400c8a2b1226007449888711976295c18f80b7153a11a462a85b90c261a8c2cb8b970e9e1d2c29887b110061e241c38999027a235407d8e08803b239c0e4800300021fb443e88cd122203fc00d899912121bd42e580cf001a009c0f4805d133a34343cc40199846241417e89710012117c00a800f0bc227fc494800100320c7c3ef87e70fca25344c58bd310d21d742e0801b0ade307c46f40199846241417e89710012117c00a800f0bc204844ff8001003a24ec4388cbf16020f5454e83b5003e1b9c00c401f802a0004004800315fe20a42cb8b970e9e14c440187b1070e266409e88d310d2237a00ecc23120a0bf44b8800908be005400785e1024224a400087ed0f7e219446685c1117a006c5b4856f0102006460f8aff0375006e0018c23120a239c00480010a5a14cc48989a30dae0f2c55c8495174603b435d845913f62214523890907122a241b2826f1339005600e88e70012000439f801f017a13bc0da8a311226008c337802b002a00bc1bc801a802b005400480bd00ae06d425484ef00021cfc36e85d90bba0f2c28f860d0b3100ae00a8009017a015c25484ef00021cfc46a88cd11a61d8449d895310d22de45a58d87166a302a00dc0010d9a02f402b800909520054277873f0dba000c015893b12a62e5400d876b016a2cb45a58d871cc22e5c2d986ad12721f3c10f87a704c60aac1cc402b802a002400086cd017a015c0da84a90e7e000c3f6878d0f7e21945bc8da7022a345460584d101de2ba42178247038220c2011c00900021cfc36e87031a0200ac4fc401f801213bc00086dd0e7e008c38588c70fd222ec4c5894d002a18ec489801d11ce08e457d8905005600bc2ec801f0bba0132017c66f001213bc00086dd0e7e1c2c46388bb09522314434801503261b34460883d19b61d844c5894d12a600bc5288b0b08ea1ab41dc8b8500720e544f681fb14b100be337800909de000436e873f0e16231c3f48afb120a22ec25488c510d200540c986cd118220f466d898b12a602ac060803b00722ee40fb85ab08ca2f9417d832e8057002446388bb003a239c2548001118a21a400a84ef0e7e064c36688c1107a336c461885510e6253438189251a0217845e983431b7627dc4a38a5900d1008e004801d11ce12a400a823909de000439f86dd03c6244c017866f0056241401185d9003e177401f804900aa0136001800111da013403140498012007447384a9002a08e4017802b0cde008c01f85dd003e1764482800103c6244c277873f0dba000c05580630fda1fcc49d895310d20122031c3cb0dae000c4ec80010d9a))) (q (q (ReplayFast.packedGroup 5 0xc00780111ca6241400480010e7e002c49288f5002a006e484838f06e6016c04a84e51392025c09588bb168500564ec8a870422011c00a800d804e0fbc28483f88017003c00886110006394c482800900021cfc47a800b12120e3c04a8ddb09ca22ec4e480968017000c173866f0422011c00d81bf0396007c1d680711c22002c13483f906c6017c0a482db0019006e00380030012000401383b100560c0c48940119252001c00780030012000436e873f0022177400d8905044a0074492802112120e3c182869f02160094306861d15dd00860178020803b000c00280090cde01d448480290041006e10483190012000439f80030bbe016c48482390006002400080d9124a146c28489d90035004600480010e7e001c0078003003a24140718023124a00440df81cb00e2196c017890917560bc4489402f839606fc03880e3075a274c552801f04d200344f5814b06c5004600180e30012004400040238002038c004873f000e19bc011802912122eac4898a67005700240008509173900a60df81cb00e2000c07186c3061e007c66383608047000c071800900021cfc008c02112122eac008402181c60fbc4e98aa5061e009c006850918f60fe200fc1bf039626f44e0807104d2023414c401d800e0c6401440078032239c003800f184624a44d4800900021cfc48280030392036c1f782390bbe27fc06c892500b614244ec890900370fe44f5826f00d60a5c435805d0435001e0038019803214740018b108033001400188f911fa267200ac1bf039601c44e08ad8800f035c004800112521cfc00388e7039200140048001121e036c008c0451225001e00189290012000461189050412016c4848485000e128447380030392003c00880db0a3614241fc86fd00d609bc0f480a5076204c402189c0800f000400489290006308c482820900b62424003800f0022146c2848925150e0fe2003c009000214cc00340118002002400180d9001f001448740078bc2308c48282fd00021b743088aff11ce000436e80031846241417e86cd000a00244d3890f01b2258c2708865119a2292002c009002a00040018929000a1d040034005802a24a40018005000f24d44924005800a001c004845f002a003c00086cd036a02f42788a31122612a400c80110dd20c145938aff079601fc3c5801d03f639aa008c00908be00540078007000a13c40da80bd000228c4489801f120a1b3425489291212006c00881fb0046297401040239072210c3b088ea804307ec10580bd001206d427884a90006000405a87a908de05945bf8b970e9e1ab432087cb15fe097c3dc8e6a803f0024000886f10f6) (ReplayFast.packedGroup 4 0x22c49440118002001c004885b118e1fa4019800d9b92035a005c001000a00240018e5300160034494803d0e822c9c484800f8dea141a006c0011ca6001c004873f001a242460b8a1314e900360008003000e002427b8e53044a1dd449289d918460ad4489800508461cfc36e85dd0b2612bc006886f11761c1c3038827190e29bc499847e801b00040018007001213dc72982250eea24944ec8c23056a244c00284230e7e1c0c2ee86cd129a21ec45f8b1b078e206400681db104e1d2c303820b160e00b43df400d90f62534257830f1ca6177400380090062321c23f84170a4e133455883890931002e0018c2300020014004800b125200f43a0800d12262eac4e3890907122a9437a830f191a228c28c89dd110209bc1fc400d800200241a4808a801700043668c231ca60024003873f056a244c005890914ea021c45d400b984600047298009000e0ad448980090002069437f8b9c800f0064494800900021cfc0018007001e004472989050016005449288f5003627640208047001a06fc0e5801f00e227044f58269029a0d8a006c9d9004e003429f826f053201640b78c26802b000432185db0c22164c004873f0dba00140018c1d1a121c1c00b889b114e227443d898b0ec221c463e8b1f16a2321419a855b0aba0c6c08a400b800e)) (q (ReplayFast.packedGroup 3 0x2432001c009000e06d40018001000a00f42ed86430e8223d4173848500221f7c3f2887b13162154521852f078e206c5a980350a6e0e5c0788a030f05004625784530dea001c48280bb021a000c002803d0bb60bf42c98be112b207dc31489f51512299c23d8c390c0e039c1d980a10b6a3284410400d801624140008007001224a442d88c70fd20032007c00b120a00540008011000e00140048929007a1d0400782af12121f7c374838f129a262c44289d50095003e0058905000600440078928802b035c000800b120a00444948009000a00f447a8007002a244c6c8878b0bce0cda00ac00b120a002408680010022) (ReplayFast.packedGroup 2 0x5121e003c00589050002001c0028009000608245aa8929007a058c32180bb0025000e06b800f00020034002803d0c8600243a0800b120a1b340088913002a000c4844015800e241405d800106e22e44464893c802300040048741000e129c2998d9101e6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2295018 : (runProg 6 (evenMask 217) (s2295018,get4 s2295018 0) p2295018).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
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
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h27 h32 h50 h58 h60 h92 h94 h100 h122 h124 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u91 := (R u27 Z1341 27)
  have u28 := (R u92 Z1394 92)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u96 := (R (R (R Z4076 u32 32) u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have good : Claims4 f s2295018 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3599,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u50 Z873 50),(R u37 Z1909 37),(R u101 Z2742 101)⟩,⟨⟨(R u7 Z343 7),Z3789,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1083,(R Z2168 u122 122),Z2882⟩,⟨⟨Z526,Z4029,Z526,Z526⟩,(R u57 Z1244 57),Z2356,Z3155⟩,⟨Z705,Z1520,Z2474,Z3401⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3661,(R u65 Z64 65),(R u65 Z64 65)⟩,Z921,(R u101 Z1941 101),(R u50 Z2772 50)⟩,⟨⟨(R u65 Z421 65),Z3829,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u7 Z1135 7),Z2223,(R u57 Z2922 57)⟩,⟨⟨Z577,(R (R Z4159 u60 60) u124 124),Z577,Z577⟩,(R (R Z1311 u28 28) u58 58),Z2376,Z3231⟩,⟨(R u71 Z746 71),(R u96 Z1588 96),(R u121 Z2532 121),Z3452⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3713,(R u100 Z182 100),(R u100 Z182 100)⟩,Z980,Z2057,Z2808⟩,⟨⟨Z455,Z3876,Z455,Z455⟩,(R u71 Z1174 71),Z2276,(R u121 Z2943 121)⟩,⟨(R Z623 u5 5),(R (R u27 Z1365 27) u28 28),(R Z2408 u39 39),Z3272⟩,⟨(R u96 Z790 96),(R u100 Z1753 100),Z2615,Z3510⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3756,(R Z295 u69 69),(R Z295 u69 69)⟩,(R Z1046 u5 5),Z2122,Z2845⟩,⟨⟨Z484,Z3944,Z484,Z484⟩,(R u96 Z1213 96),Z2329,(R u57 Z3111 57)⟩,⟨Z675,Z1493,Z2445,Z3339⟩,⟨(R u1 Z823 1),(R u100 Z1861 100),(R u50 Z2660 50),Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3610,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u50 Z879 50),(R u37 Z1914 37),(R u50 Z2754 50)⟩,⟨⟨(R u71 Z364 71),Z3806,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1101,Z2193,Z2886⟩,⟨⟨(R (R Z544 u67 67) u91 91),(R (R Z4062 u60 60) u124 124),(R (R Z544 u67 67) u91 91),(R (R Z544 u67 67) u91 91)⟩,(R u57 (R u27 Z1251 27) 57),Z2362,(R Z3180 u58 58)⟩,⟨(R u7 Z716 7),Z1553,(R Z2484 u128 128),Z3424⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3668,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u27 Z932 27),Z2026,Z2788⟩,⟨⟨Z436,Z3833,Z436,Z436⟩,(R u7 Z1143 7),Z2236,(R u57 Z2926 57)⟩,⟨⟨Z587,(R (R Z4165 u60 60) u124 124),Z587,Z587⟩,(R u92 Z1316 92),Z2380,Z3235⟩,⟨Z754,(R Z1605 u91 91),(R u50 Z2548 50),Z3463⟩⟩,⟨⟨⟨Z247,Z3719,Z247,Z247⟩,(R Z994 u28 28),(R u57 Z2070 57),Z2817⟩,⟨⟨Z459,Z3880,Z459,Z459⟩,Z1183,(R u37 Z2291 37),(R u57 Z3010 57)⟩,⟨Z631,(R u96 (R u92 Z1432 92) 96),Z2415,Z3318⟩,⟨(R u96 Z796 96),(R (R (R (R Z1788 u3 3) u33 33) u36 36) u39 39),Z2632,Z3519⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z3762,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,Z1051,Z2132,(R Z2855 u103 103)⟩,⟨⟨Z488,Z3959,Z488,Z488⟩,Z1220,Z2335,(R u57 Z3118 57)⟩,⟨Z680,(R Z1497 u94 94),Z2451,Z3353⟩,⟨(R u65 Z840 65),(R u100 Z1867 100),(R u100 Z2692 100),Z3570⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3633,(R u1 Z36 1),(R u1 Z36 1)⟩,Z891,(R u101 Z1933 101),(R u50 Z2764 50)⟩,⟨⟨Z386,Z3820,Z386,Z386⟩,Z1112,Z2203,(R Z2906 u128 128)⟩,⟨⟨Z548,Z4139,Z548,Z548⟩,(R u121 Z1270 121),Z2368,(R (R Z3205 u122 122) u128 128)⟩,⟨(R u7 Z725 7),Z1568,Z2488,Z3436⟩⟩,⟨⟨⟨Z141,Z3691,Z141,Z141⟩,Z950,(R u100 Z2048 100),Z2799⟩,⟨⟨Z444,Z3841,Z444,Z444⟩,(R u7 Z1149 7),Z2253,(R u121 Z2935 121)⟩,⟨Z594,(R u27 Z1353 27),Z2385,(R Z3258 u128 128)⟩,⟨Z765,(R (R u96 (R Z1656 u94 94) 96) u128 128),(R u50 Z2557 50),Z3477⟩⟩,⟨⟨⟨(R Z268 u5 5),Z3726,(R Z268 u5 5),(R Z268 u5 5)⟩,Z1023,(R Z2086 u33 33),(R Z2832 u39 39)⟩,⟨⟨Z472,Z3884,Z472,Z472⟩,Z1195,(R u101 Z2310 101),(R u57 (R u27 Z3015 27) 57)⟩,⟨Z641,Z1449,Z2427,Z3323⟩,⟨(R u96 Z801 96),(R u100 Z1846 100),Z2643,Z3527⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z3776,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,Z1060,(R Z2141 u58 58),Z2863⟩,⟨⟨(R u27 Z499 27),Z3994,(R u27 Z499 27),(R u27 Z499 27)⟩,Z1224,Z2342,(R u121 Z3136 121)⟩,⟨Z689,Z1506,Z2459,Z3375⟩,⟨(R u65 Z851 65),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u37 Z2710 37),Z3577⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3644,(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z913 u114 114),(R u101 Z1937 101),Z2768⟩,⟨⟨(R u1 Z398 1),Z3825,(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z1126 u94 94),Z2219,(R Z2911 u128 128)⟩,⟨⟨(R Z571 u28 28),(R (R Z4150 u60 60) u124 124),(R Z571 u28 28),(R Z571 u28 28)⟩,Z1288,Z2372,(R (R (R Z3210 u94 94) u122 122) u128 128)⟩,⟨(R u71 Z739 71),(R Z1577 u32 32),(R u57 Z2499 57),Z3445⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u36 36),Z3707,(R (R Z163 u3 3) u36 36),(R (R Z163 u3 3) u36 36)⟩,Z970,Z2053,(R Z2804 u114 114)⟩,⟨⟨Z451,Z3868,Z451,Z451⟩,(R u71 Z1167 71),Z2262,(R u121 Z2939 121)⟩,⟨Z609,(R u27 Z1361 27),Z2394,(R Z3262 u128 128)⟩,⟨Z776,(R u50 Z1732 50),(R (R u50 Z2565 50) u58 58),Z3485⟩⟩,⟨⟨⟨Z287,Z3746,Z287,Z287⟩,Z1032,(R u121 Z2102 121),Z2837⟩,⟨⟨Z478,Z3889,Z478,Z478⟩,(R Z1206 u32 32),(R u101 Z2317 101),(R (R Z3050 u91 91) u124 124)⟩,⟨Z652,Z1473,Z2435,Z3328⟩,⟨Z806,(R u100 Z1856 100),Z2647,Z3545⟩⟩,⟨⟨⟨(R u7 Z339 7),Z3783,(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1075 u69 69),Z2150,Z2875⟩,⟨⟨(R u27 Z512 27),Z4008,(R u27 Z512 27),(R u27 Z512 27)⟩,(R u96 Z1228 96),Z2346,(R u121 Z3143 121)⟩,⟨(R Z701 u94 94),Z1510,Z2463,Z3385⟩,⟨Z865,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u101 Z2729 101),Z3591⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3601,(R u1 Z15 1),(R u1 Z15 1)⟩,Z875,(R u37 Z1910 37),(R u101 Z2745 101)⟩,⟨⟨(R u7 Z344 7),Z3792,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1086,(R Z2169 u122 122),Z2883⟩,⟨⟨Z532,Z4030,Z532,Z532⟩,(R u57 Z1245 57),Z2358,Z3158⟩,⟨(R u7 Z710 7),(R Z1521 u32 32),Z2476,Z3408⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3663,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u27 Z922 27),Z1957,Z2777⟩,⟨⟨(R u65 Z424 65),Z3830,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u7 Z1137 7),Z2224,(R u57 Z2923 57)⟩,⟨⟨(R u92 Z578 92),Z4161,(R u92 Z578 92),(R u92 Z578 92)⟩,(R (R Z1312 u28 28) u58 58),Z2377,Z3232⟩,⟨(R u71 Z748 71),(R u96 Z1589 96),(R (R Z2537 u97 97) u114 114),Z3456⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3715,(R u100 Z185 100),(R u100 Z185 100)⟩,Z982,(R Z2061 u103 103),Z2811⟩,⟨⟨Z456,Z3877,Z456,Z456⟩,(R u71 Z1175 71),(R u37 Z2278 37),(R u121 Z2944 121)⟩,⟨(R Z625 u5 5),(R (R u27 Z1366 27) u28 28),Z2409,Z3278⟩,⟨Z791,(R (R Z1763 u97 97) u114 114),Z2616,Z3512⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3758,(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z1047 u5 5),Z2124,Z2847⟩,⟨⟨Z485,Z3951,Z485,Z485⟩,Z1215,Z2330,(R u57 Z3112 57)⟩,⟨Z676,(R Z1494 u94 94),Z2446,Z3341⟩,⟨(R u1 Z827 1),(R u100 Z1864 100),(R u100 Z2679 100),Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3613,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u50 Z880 50),(R u37 Z1915 37),Z2757⟩,⟨⟨(R u71 Z365 71),Z3808,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1102,Z2194,Z2888⟩,⟨⟨(R (R Z545 u67 67) u91 91),Z4063,(R (R Z545 u67 67) u91 91),(R (R Z545 u67 67) u91 91)⟩,(R u57 Z1253 57),Z2365,(R Z3181 u58 58)⟩,⟨(R u7 Z720 7),(R u27 Z1564 27),(R Z2485 u128 128),Z3432⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3670,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u27 Z935 27),Z2031,Z2793⟩,⟨⟨Z440,Z3835,Z440,Z440⟩,(R u7 Z1145 7),(R (R Z2249 u36 36) u60 60),(R u57 Z2927 57)⟩,⟨⟨(R u92 Z588 92),(R (R Z4166 u60 60) u124 124),(R u92 Z588 92),(R u92 Z588 92)⟩,(R u92 Z1317 92),Z2381,Z3236⟩,⟨Z758,(R u96 (R u92 Z1637 92) 96),(R u50 Z2551 50),Z3465⟩⟩,⟨⟨⟨Z261,Z3721,Z261,Z261⟩,(R Z995 u28 28),(R u57 Z2074 57),Z2824⟩,⟨⟨Z460,Z3881,Z460,Z460⟩,Z1186,Z2299,(R u57 Z3011 57)⟩,⟨Z632,(R u96 (R u92 Z1437 92) 96),Z2418,Z3319⟩,⟨(R u96 Z798 96),(R u100 Z1799 100),Z2637,Z3521⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3763,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1054,Z2135,(R Z2856 u103 103)⟩,⟨⟨Z490,(R (R Z3977 u60 60) u124 124),Z490,Z490⟩,Z1221,Z2339,(R u57 Z3123 57)⟩,⟨Z682,(R Z1498 u94 94),Z2456,Z3359⟩,⟨(R u65 Z843 65),(R u100 Z1868 100),(R (R Z2695 u114 114) u124 124),Z3572⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3635,(R u1 Z37 1),(R u1 Z37 1)⟩,Z895,(R u101 Z1934 101),(R u50 Z2765 50)⟩,⟨⟨Z387,Z3821,Z387,Z387⟩,Z1121,Z2214,(R Z2907 u128 128)⟩,⟨⟨(R Z567 u28 28),(R (R Z4144 u60 60) u124 124),(R Z567 u28 28),(R Z567 u28 28)⟩,(R u121 Z1271 121),Z2369,(R (R (R Z3206 u94 94) u122 122) u128 128)⟩,⟨Z728,Z1569,(R u57 (R u50 Z2490 50) 57),Z3437⟩⟩,⟨⟨⟨Z153,Z3694,Z153,Z153⟩,Z956,(R u100 Z2049 100),(R Z2800 u114 114)⟩,⟨⟨Z446,Z3854,Z446,Z446⟩,(R u71 Z1161 71),(R u100 Z2254 100),(R u121 Z2936 121)⟩,⟨Z599,(R u27 Z1355 27),Z2388,(R Z3259 u128 128)⟩,⟨Z769,Z1712,(R u50 Z2560 50),Z3479⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3733,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1025,(R u121 Z2093 121),Z2833⟩,⟨⟨Z473,Z3885,Z473,Z473⟩,Z1198,(R u101 Z2311 101),(R u121 Z3036 121)⟩,⟨Z644,Z1469,(R Z2430 u103 103),Z3324⟩,⟨Z802,(R u100 Z1849 100),Z2644,Z3530⟩⟩,⟨⟨⟨Z334,Z3778,Z334,Z334⟩,Z1064,(R Z2142 u58 58),Z2865⟩,⟨⟨(R u27 Z503 27),Z3995,(R u27 Z503 27),(R u27 Z503 27)⟩,(R u96 Z1225 96),Z2343,(R u121 Z3137 121)⟩,⟨Z691,Z1507,Z2460,Z3380⟩,⟨(R u65 Z856 65),(R u101 Z1891 101),(R u37 Z2716 37),Z3578⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3645,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z914 u114 114),(R u101 Z1938 101),Z2769⟩,⟨⟨Z410,Z3826,Z410,Z410⟩,(R Z1127 u94 94),Z2220,(R u57 Z2919 57)⟩,⟨⟨(R Z572 u28 28),Z4151,(R Z572 u28 28),(R Z572 u28 28)⟩,Z1305,Z2373,Z3211⟩,⟨(R u71 Z740 71),(R u96 Z1581 96),(R u57 Z2503 57),Z3446⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u36 36),Z3708,(R (R Z164 u3 3) u36 36),(R (R Z164 u3 3) u36 36)⟩,Z973,(R u100 Z2054 100),(R Z2805 u114 114)⟩,⟨⟨Z452,Z3873,Z452,Z452⟩,(R u71 Z1169 71),(R u100 Z2264 100),(R u121 Z2940 121)⟩,⟨Z612,(R (R u27 Z1362 27) u28 28),Z2401,Z3263⟩,⟨(R Z779 u32 32),(R (R Z1734 u33 33) u36 36),(R (R u50 Z2566 50) u58 58),Z3500⟩⟩,⟨⟨⟨Z288,Z3750,Z288,Z288⟩,Z1034,(R u121 Z2106 121),Z2839⟩,⟨⟨Z479,Z3939,Z479,Z479⟩,Z1209,(R u101 Z2320 101),Z3105⟩,⟨Z657,Z1487,Z2436,Z3333⟩,⟨Z811,(R u100 Z1857 100),(R u50 Z2648 50),Z3546⟩⟩,⟨⟨⟨(R u7 Z340 7),Z3784,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1076,(R Z2164 u122 122),Z2878⟩,⟨⟨(R Z515 u3 3),Z4013,(R Z515 u3 3),(R Z515 u3 3)⟩,Z1235,Z2348,(R u121 Z3144 121)⟩,⟨(R Z702 u94 94),Z1517,Z2465,Z3386⟩,⟨(R u50 Z868 50),Z1905,(R u101 Z2732 101),Z3593⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3602,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z876,(R u37 Z1912 37),Z2748⟩,⟨⟨(R u71 Z361 71),Z3801,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1098,Z2170,Z2884⟩,⟨⟨(R (R Z540 u67 67) u91 91),(R (R Z4031 u60 60) u124 124),(R (R Z540 u67 67) u91 91),(R (R Z540 u67 67) u91 91)⟩,(R u57 (R u27 Z1248 27) 57),Z2359,Z3173⟩,⟨(R u7 Z713 7),(R Z1522 u32 32),(R Z2482 u128 128),Z3410⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3665,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u27 Z926 27),Z2011,Z2781⟩,⟨⟨(R u65 Z427 65),Z3831,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u7 Z1139 7),Z2227,(R u57 Z2924 57)⟩,⟨⟨(R u92 Z580 92),(R (R Z4162 u60 60) u124 124),(R u92 Z580 92),(R u92 Z580 92)⟩,(R Z1313 u58 58),Z2378,Z3233⟩,⟨(R u71 Z749 71),Z1594,(R u50 Z2544 50),Z3458⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3716,(R u100 Z186 100),(R u100 Z186 100)⟩,Z986,Z2064,Z2813⟩,⟨⟨Z457,Z3878,Z457,Z457⟩,Z1177,(R u37 Z2281 37),(R (R u121 Z2945 121) u122 122)⟩,⟨Z628,(R u27 Z1367 27),Z2411,(R (R Z3289 u32 32) u60 60)⟩,⟨(R u96 Z794 96),Z1765,Z2618,Z3514⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3759,(R u7 Z304 7),(R u7 Z304 7)⟩,(R Z1049 u5 5),Z2126,Z2850⟩,⟨⟨Z486,Z3955,Z486,Z486⟩,(R u96 Z1217 96),Z2332,(R u57 Z3116 57)⟩,⟨Z678,(R Z1495 u94 94),Z2447,Z3351⟩,⟨(R u1 Z830 1),(R u100 Z1865 100),Z2680,Z3568⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3620,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,(R u50 Z882 50),Z1931,(R u50 Z2758 50)⟩,⟨⟨(R u71 Z368 71),Z3811,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1103,Z2195,Z2889⟩,⟨⟨Z546,Z4135,Z546,Z546⟩,(R u57 Z1254 57),Z2366,(R Z3183 u58 58)⟩,⟨(R u7 Z722 7),(R u27 Z1565 27),(R Z2486 u128 128),Z3433⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3674,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z940 u3 3),(R (R Z2033 u36 36) u39 39),Z2794⟩,⟨⟨Z441,Z3837,Z441,Z441⟩,(R u7 Z1146 7),Z2250,(R u57 Z2928 57)⟩,⟨(R u92 Z591 92),(R u92 Z1328 92),Z2382,Z3237⟩,⟨Z759,(R u96 (R u92 Z1638 92) 96),(R u50 Z2553 50),Z3467⟩⟩,⟨⟨⟨Z264,Z3722,Z264,Z264⟩,(R Z996 u28 28),(R u57 Z2076 57),(R Z2829 u39 39)⟩,⟨⟨Z462,Z3882,Z462,Z462⟩,Z1189,(R u101 Z2304 101),(R u57 (R u27 Z3012 27) 57)⟩,⟨Z635,(R (R u92 (R Z1444 u91 91) 92) u124 124),Z2420,Z3321⟩,⟨Z799,(R (R (R Z1817 u67 67) u97 97) u103 103),Z2641,Z3524⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3764,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1056,(R Z2138 u58 58),(R Z2858 u103 103)⟩,⟨⟨Z493,Z3981,Z493,Z493⟩,(R u96 Z1222 96),Z2340,(R u57 Z3124 57)⟩,⟨Z685,Z1499,Z2457,Z3372⟩,⟨(R u65 Z847 65),(R u100 Z1869 100),Z2700,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3637,(R u1 Z38 1),(R u1 Z38 1)⟩,Z902,(R u101 Z1935 101),(R u50 Z2766 50)⟩,⟨⟨(R u1 Z389 1),Z3823,(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1123 u94 94),Z2217,(R Z2909 u128 128)⟩,⟨⟨(R Z569 u28 28),Z4148,(R Z569 u28 28),(R Z569 u28 28)⟩,(R u121 Z1279 121),Z2370,(R (R (R Z3207 u94 94) u122 122) u128 128)⟩,⟨(R u71 Z733 71),(R u27 Z1571 27),(R u57 (R u50 Z2493 50) 57),Z3439⟩⟩,⟨⟨⟨Z155,Z3696,Z155,Z155⟩,(R (R Z964 u67 67) u91 91),(R u100 Z2050 100),(R Z2801 u114 114)⟩,⟨⟨Z447,Z3861,Z447,Z447⟩,(R u71 Z1163 71),(R u100 Z2258 100),(R u121 Z2937 121)⟩,⟨Z602,(R u27 Z1358 27),Z2389,(R Z3260 u128 128)⟩,⟨Z771,(R u50 Z1729 50),(R (R u50 Z2562 50) u58 58),Z3481⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3735,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1028,(R u121 Z2096 121),Z2834⟩,⟨⟨Z476,Z3886,Z476,Z476⟩,Z1201,(R u101 Z2313 101),(R u121 Z3037 121)⟩,⟨(R Z647 u69 69),Z1470,(R Z2432 u103 103),Z3325⟩,⟨(R u96 Z803 96),(R u100 Z1852 100),Z2645,Z3531⟩⟩,⟨⟨⟨(R u7 Z335 7),Z3780,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1067,(R Z2143 u58 58),Z2866⟩,⟨⟨(R u27 Z505 27),(R (R Z3996 u60 60) u124 124),(R u27 Z505 27),(R u27 Z505 27)⟩,(R u96 Z1226 96),Z2344,(R u121 Z3138 121)⟩,⟨Z693,Z1508,Z2461,Z3382⟩,⟨Z859,(R u101 Z1892 101),(R u37 Z2719 37),Z3579⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3647,(R u1 Z44 1),(R u1 Z44 1)⟩,Z917,(R u101 Z1939 101),(R u50 Z2770 50)⟩,⟨⟨(R u65 Z415 65),Z3827,(R u65 Z415 65),(R u65 Z415 65)⟩,(R Z1128 u94 94),Z2221,(R u57 Z2920 57)⟩,⟨⟨Z573,Z4152,Z573,Z573⟩,(R Z1309 u28 28),Z2374,Z3213⟩,⟨(R u71 Z742 71),(R u96 Z1582 96),(R u121 Z2525 121),Z3449⟩⟩,⟨⟨⟨Z179,Z3710,Z179,Z179⟩,Z974,(R u100 Z2055 100),Z2806⟩,⟨⟨Z453,Z3874,Z453,Z453⟩,(R u71 Z1171 71),(R u100 Z2267 100),(R u121 Z2941 121)⟩,⟨Z615,(R (R u27 Z1363 27) u28 28),(R Z2404 u39 39),Z3266⟩,⟨(R Z782 u32 32),(R u100 Z1749 100),(R (R u50 Z2567 50) u58 58),Z3508⟩⟩,⟨⟨⟨Z290,Z3752,Z290,Z290⟩,Z1038,(R Z2112 u97 97),Z2841⟩,⟨⟨Z481,Z3940,Z481,Z481⟩,(R u96 Z1210 96),(R u101 Z2322 101),(R u57 Z3106 57)⟩,⟨Z659,Z1489,Z2439,Z3335⟩,⟨(R u1 Z814 1),(R u100 Z1858 100),(R u50 Z2651 50),Z3550⟩⟩,⟨⟨⟨(R u7 Z341 7),Z3786,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1078,(R Z2166 u122 122),Z2880⟩,⟨⟨Z520,(R (R Z4014 u60 60) u124 124),Z520,Z520⟩,(R u57 (R u27 Z1239 27) 57),Z2349,(R u121 Z3149 121)⟩,⟨(R Z703 u94 94),Z1518,Z2470,Z3388⟩,⟨Z869,(R u37 Z1906 37),(R u101 Z2734 101),Z3594⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3604,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u50 Z877 50),(R u37 Z1913 37),Z2753⟩,⟨⟨(R u71 Z362 71),Z3805,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1099,Z2191,Z2885⟩,⟨⟨(R (R Z543 u67 67) u91 91),Z4033,(R (R Z543 u67 67) u91 91),(R (R Z543 u67 67) u91 91)⟩,(R u57 (R u27 Z1250 27) 57),Z2361,(R Z3179 u58 58)⟩,⟨(R u7 Z714 7),(R Z1524 u32 32),Z2483,Z3412⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3666,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u27 Z928 27),Z2025,Z2783⟩,⟨⟨(R u65 Z431 65),Z3832,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u7 Z1141 7),Z2230,(R u57 Z2925 57)⟩,⟨⟨(R u92 Z586 92),Z4164,(R u92 Z586 92),(R u92 Z586 92)⟩,(R (R Z1314 u28 28) u58 58),Z2379,Z3234⟩,⟨(R u71 Z751 71),Z1595,(R u50 Z2547 50),Z3460⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3718,(R Z188 u67 67),(R Z188 u67 67)⟩,(R Z992 u28 28),(R u57 Z2067 57),Z2815⟩,⟨⟨Z458,Z3879,Z458,Z458⟩,Z1182,(R u37 Z2285 37),Z2999⟩,⟨Z629,(R u96 (R u92 Z1431 92) 96),Z2414,Z3317⟩,⟨Z795,(R (R (R (R Z1787 u3 3) u33 33) u36 36) u39 39),Z2620,Z3515⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3760,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1050,Z2128,(R Z2853 u103 103)⟩,⟨⟨Z487,(R (R Z3957 u60 60) u124 124),Z487,Z487⟩,(R u96 Z1219 96),Z2333,(R u57 Z3117 57)⟩,⟨Z679,(R Z1496 u94 94),Z2450,Z3352⟩,⟨Z833,(R u100 Z1866 100),(R u100 Z2683 100),Z3569⟩⟩⟩,⟨⟨⟨⟨Z35,Z3632,Z35,Z35⟩,(R u50 Z884 50),(R u101 Z1932 101),(R u50 Z2760 50)⟩,⟨⟨(R u71 Z370 71),Z3818,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1109,Z2196,Z2898⟩,⟨⟨Z547,(R (R Z4137 u60 60) u124 124),Z547,Z547⟩,(R u121 Z1268 121),Z2367,(R Z3184 u58 58)⟩,⟨(R u7 Z723 7),(R u27 Z1566 27),(R Z2487 u128 128),Z3434⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3689,(R u65 Z71 65),(R u65 Z71 65)⟩,Z947,(R (R Z2034 u36 36) u39 39),Z2795⟩,⟨⟨Z443,Z3840,Z443,Z443⟩,(R u7 Z1148 7),(R u100 Z2251 100),(R (R u57 Z2929 57) u58 58)⟩,⟨(R u92 Z592 92),(R (R Z1339 u94 94) u122 122),Z2383,Z3257⟩,⟨Z762,(R u96 (R u92 Z1649 92) 96),(R u50 Z2554 50),Z3469⟩⟩,⟨⟨⟨Z267,Z3724,Z267,Z267⟩,(R u92 Z998 92),(R u57 Z2080 57),(R Z2830 u39 39)⟩,⟨⟨Z467,Z3883,Z467,Z467⟩,Z1194,(R u101 Z2307 101),(R u57 (R u27 Z3014 27) 57)⟩,⟨Z637,Z1447,Z2424,Z3322⟩,⟨(R u96 Z800 96),(R u100 Z1845 100),Z2642,Z3525⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3775,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1058,(R Z2140 u58 58),Z2859⟩,⟨⟨(R u27 Z496 27),Z3990,(R u27 Z496 27),(R u27 Z496 27)⟩,(R u96 Z1223 96),Z2341,(R u121 Z3132 121)⟩,⟨Z687,Z1505,Z2458,Z3373⟩,⟨(R u65 Z849 65),(R u100 Z1870 100),(R u37 Z2703 37),Z3575⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3641,(R u1 Z39 1),(R u1 Z39 1)⟩,Z907,(R u101 Z1936 101),Z2767⟩,⟨⟨(R u1 Z392 1),Z3824,(R u1 Z392 1),(R u1 Z392 1)⟩,(R Z1124 u94 94),Z2218,(R Z2910 u128 128)⟩,⟨⟨(R Z570 u28 28),Z4149,(R Z570 u28 28),(R Z570 u28 28)⟩,(R u121 Z1280 121),Z2371,(R (R Z3209 u94 94) u122 122)⟩,⟨(R u71 Z736 71),(R u27 Z1572 27),(R u57 (R u50 Z2497 50) 57),Z3443⟩⟩,⟨⟨⟨Z158,Z3703,Z158,Z158⟩,(R (R Z967 u67 67) u91 91),Z2051,(R Z2802 u114 114)⟩,⟨⟨Z450,Z3866,Z450,Z450⟩,(R u71 Z1165 71),(R u100 Z2260 100),(R u121 Z2938 121)⟩,⟨Z605,(R u27 Z1359 27),Z2392,(R Z3261 u128 128)⟩,⟨Z773,(R u50 Z1731 50),(R (R u50 Z2563 50) u58 58),Z3483⟩⟩,⟨⟨⟨Z285,Z3739,Z285,Z285⟩,Z1030,(R u121 Z2100 121),Z2836⟩,⟨⟨Z477,Z3888,Z477,Z477⟩,(R Z1203 u32 32),(R u101 Z2316 101),(R u121 Z3039 121)⟩,⟨(R Z651 u69 69),Z1472,(R Z2434 u103 103),Z3327⟩,⟨(R u96 Z804 96),(R u100 Z1855 100),Z2646,Z3534⟩⟩,⟨⟨⟨(R u7 Z338 7),Z3782,(R u7 Z338 7),(R u7 Z338 7)⟩,(R Z1072 u69 69),Z2148,Z2869⟩,⟨⟨(R u27 Z509 27),Z3998,(R u27 Z509 27),(R u27 Z509 27)⟩,Z1227,Z2345,(R u121 Z3142 121)⟩,⟨(R Z699 u94 94),Z1509,Z2462,Z3384⟩,⟨Z864,(R u101 Z1901 101),Z2722,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3651,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u27 Z919 27),(R u101 Z1940 101),(R u50 Z2771 50)⟩,⟨⟨(R u65 Z418 65),Z3828,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1129,Z2222,(R u57 Z2921 57)⟩,⟨⟨(R u92 Z575 92),Z4158,(R u92 Z575 92),(R u92 Z575 92)⟩,(R (R Z1310 u28 28) u58 58),Z2375,Z3225⟩,⟨(R u71 Z745 71),(R u96 Z1583 96),(R u121 Z2529 121),Z3451⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3712,(R u100 Z180 100),(R u100 Z180 100)⟩,Z977,(R u100 Z2056 100),Z2807⟩,⟨⟨Z454,Z3875,Z454,Z454⟩,(R u71 Z1172 71),(R Z2272 u124 124),(R u121 Z2942 121)⟩,⟨(R Z621 u5 5),(R (R u27 Z1364 27) u28 28),(R Z2406 u39 39),Z3267⟩,⟨(R u96 Z787 96),(R u100 Z1751 100),Z2594,Z3509⟩⟩,⟨⟨⟨Z293,Z3754,Z293,Z293⟩,(R Z1044 u5 5),Z2117,Z2843⟩,⟨⟨Z483,Z3941,Z483,Z483⟩,Z1212,Z2325,(R u57 Z3110 57)⟩,⟨Z674,Z1490,Z2444,Z3337⟩,⟨(R u1 Z817 1),(R u100 Z1859 100),Z2654,Z3563⟩⟩,⟨⟨⟨(R u7 Z342 7),Z3787,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1080,(R Z2167 u122 122),Z2881⟩,⟨⟨Z523,Z4025,Z523,Z523⟩,(R u57 Z1242 57),Z2351,(R u121 Z3150 121)⟩,⟨(R Z704 u94 94),Z1519,Z2472,Z3390⟩,⟨(R u50 Z871 50),(R u37 Z1907 37),(R u101 Z2736 101),Z3596⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2295018 ok2295018)
