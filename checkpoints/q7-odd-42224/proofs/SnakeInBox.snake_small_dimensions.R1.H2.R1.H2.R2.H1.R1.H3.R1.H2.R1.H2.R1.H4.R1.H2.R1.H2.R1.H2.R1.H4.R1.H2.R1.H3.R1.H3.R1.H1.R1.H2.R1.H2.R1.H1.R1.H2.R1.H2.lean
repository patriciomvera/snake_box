import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s2288878 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293511) (lf 57349) (lf 57349)) (lf 6375596055) (lf 104466155389082) (lf 9298167940976811278492)) (node (node (lf 7379454313395251101828) (lf 17046757502) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 810740302977712260) (lf 5704818693) (lf 61029808365639)) (node (node (lf 46730922074131) (lf 13423247432) (lf 46730922074131) (lf 46730922074131)) (lf 102816082665643) (lf 663631) (lf 679987)) (node (node (lf 3246879172297385738248) (lf 17046683727) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 97318390276241) (lf 48934106505241) (lf 3285391))) (node (node (node (lf 2483101701) (lf 3342675) (lf 2483101701) (lf 2483101701)) (lf 53328528777241) (lf 69823216672815) (lf 140202833862875)) (node (node (lf 253959) (lf 138548666662936) (lf 253959) (lf 253959)) (lf 100616656707747) (lf 44535120453701) (lf 15638249640)) (node (node (lf 117108525703317) (lf 117659958689846) (lf 117108525703317) (lf 117108525703317)) (lf 97318390292621) (lf 123709085556937) (lf 8523849851)) (node (node (lf 32437673631771) (lf 139654889193596) (lf 32437673631771) (lf 32437673631771)) (lf 34638307680295) (lf 123709622509721) (lf 3178773))) (node (node (node (lf 1105927) (lf 10200743943) (lf 1105927) (lf 1105927)) (lf 123705863905425) (lf 140200551866543) (lf 3579091739248066953248)) (node (node (lf 2214731785) (lf 139648446742556) (lf 2214731785) (lf 2214731785)) (lf 31339370061863) (lf 8560262142083443769480) (lf 130307833036972)) (node (node (lf 30238650343447) (lf 13422362691) (lf 30238650343447) (lf 30238650343447)) (lf 3288719399) (lf 51133264076869) (lf 16980484317)) (node (lf 981886983952629915) (lf 855785096552431766) (lf 122060556427418) (lf 3309861))) (node (node (node (lf 40134926016521) (lf 13422362631) (lf 40134926016521) (lf 40134926016521)) (lf 2751766563) (lf 140750240546976) (lf 9445746397716005126304)) (node (node (lf 14027202705) (lf 100067101294636) (lf 14027202705) (lf 14027202705)) (lf 128105521160357) (lf 5436448837) (lf 1144045712696787118)) (node (node (lf 118209782210711) (lf 13893173320) (lf 118209782210711) (lf 118209782210711)) (lf 16040452263) (lf 122610110881991) (lf 140754603065534)) (node (lf 88521223348365) (lf 12416524441) (lf 68725718556701) (lf 3244349)))) (node (node (node (node (lf 1106053) (lf 3244363) (lf 1106053) (lf 1106053)) (lf 10805829783) (lf 68723570860061) (lf 69825498701915)) (node (node (lf 86321394720901) (lf 12080840728) (lf 86321394720901) (lf 86321394720901)) (lf 25841275035683) (lf 918844288368394372) (lf 531485236082262054)) (node (node (lf 46730922074117) (lf 14362771542) (lf 46730922074117) (lf 46730922074117)) (lf 129205167038635) (lf 1712335) (lf 1745077)) (node (node (lf 84122774184073) (lf 126458065109076) (lf 84122774184073) (lf 84122774184073)) (lf 3959873587) (lf 53332287332377) (lf 3178761))) (node (node (node (lf 4630683653) (lf 3244383) (lf 4630683653) (lf 4630683653)) (lf 10625756950164884652048) (lf 11732696719070564040734) (lf 140202699612375)) (node (node (lf 1302673) (lf 12080873500) (lf 1302673) (lf 1302673)) (lf 127005875314855) (lf 396356904081195016) (lf 8255299691)) (node (node (lf 99516339626117) (lf 139650191573046) (lf 99516339626117) (lf 99516339626117)) (lf 130303739125901) (lf 941365585509941392) (lf 8523833451)) (node (lf 10404224882845128286226) (lf 2287648496959042666518) (lf 119311307448473) (lf 3227927))) (node (node (node (lf 581639) (lf 11274616839) (lf 581639) (lf 581639)) (lf 1335331) (lf 9371806279240076607646) (lf 436899747296051232)) (node (node (lf 5436088337) (lf 102265856147496) (lf 5436088337) (lf 5436088337)) (lf 2066251531580122365960) (lf 12175328519692063703106) (lf 8523735147)) (node (node (lf 47832446984211) (lf 14227767363) (lf 47832446984211) (lf 47832446984211)) (lf 7449468971) (lf 396363501956268052) (lf 69827243532351)) (node (lf 51129505521691) (lf 3825655849) (lf 53332555816989) (lf 3309863))) (node (node (node (lf 79791760605864921497911300) (lf 1695879) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 2751766533) (lf 565315) (lf 876643)) (node (node (lf 1812111379) (lf 109962706092076) (lf 1812111379) (lf 1812111379)) (lf 8560081976655523119240) (lf 14027432133) (lf 7382630448)) (node (node (lf 7896026205551422750854) (lf 126457259802696) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 26941189365801) (lf 999917878962077846) (lf 141304359002337)) (node (lf 990879889489084556) (lf 34638710399019) (lf 123709890978005) (lf 3162431)))) (node (node (node (node (lf 1204359) (lf 3178833) (lf 1204359) (lf 1204359)) (lf 14966579355) (lf 1423205656064114716) (lf 69825498701855)) (node (node (lf 112711552868493) (lf 13087473688) (lf 112711552868493) (lf 112711552868493)) (lf 56628003282983) (lf 98530627489893313900199942) (lf 130857454854342)) (node (node (lf 10182981046451145187332) (lf 17047126142) (lf 10182981046451145187332) (lf 10182981046451145187332)) (lf 1053937981860438178) (lf 1712209) (lf 974935)) (node (node (lf 88520954912905) (lf 126458199326806) (lf 88520954912905) (lf 88520954912905)) (lf 3959840787) (lf 6510288969) (lf 3178765))) (node (node (node (lf 13221568645) (lf 3211631) (lf 13221568645) (lf 13221568645)) (lf 123705863954585) (lf 17114325179) (lf 9371954918371161129118)) (node (node (lf 1433735) (lf 13087506460) (lf 1433735) (lf 1433735)) (lf 6715398561535624495238) (lf 119310502125705) (lf 16040960235)) (node (node (lf 7822122132367603810436) (lf 12482895930) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 130303739076749) (lf 5704933395) (lf 8255135803)) (node (lf 102815008792731) (lf 4353710855362368028694) (lf 977398781112287384) (lf 3244315))) (node (node (node (lf 1630343) (lf 1474567) (lf 1630343) (lf 1630343)) (lf 6644097059) (lf 17248542897) (lf 141302345490641)) (node (node (lf 10805715085) (lf 13892911144) (lf 10805715085) (lf 10805715085)) (lf 252227970163589128) (lf 1925325) (lf 8523735087)) (node (node (lf 87421443301523) (lf 15033172035) (lf 87421443301523) (lf 87421443301523)) (lf 11879702699) (lf 1761367) (lf 572024230804963390)) (node (lf 51129505521685) (lf 101717107974313) (lf 53332555767885) (lf 3244331))) (node (node (node (lf 92919001325701) (lf 14362402902) (lf 92919001325701) (lf 92919001325701)) (lf 99517145063587) (lf 1614019) (lf 7181459491)) (node (node (lf 5570224147) (lf 123156845821996) (lf 5570224147) (lf 5570224147)) (lf 1400875) (lf 14832738501) (lf 974947)) (node (node (lf 18143619768329) (lf 14228774996) (lf 18143619768329) (lf 18143619768329)) (lf 3288703017) (lf 1777753) (lf 141304291885280)) (node (lf 2214846491) (lf 4501284810151336230938) (lf 139103053766813) (lf 3350935)))) (node (node (node (node (lf 1597603) (lf 3293521) (lf 1597603) (lf 1597603)) (lf 18144022470681) (lf 34638576148511) (lf 105784551419033653416149022)) (node (node (lf 918828891648401540) (lf 116558433779736) (lf 918828891648401540) (lf 918828891648401540)) (lf 88858040197222780681601030) (lf 7896134315035445444742) (lf 1071984270166769830)) (node (node (lf 99516339626131) (lf 109963377180726) (lf 99516339626131) (lf 99516339626131)) (lf 216197523944275980) (lf 53331750363153) (lf 8523800631)) (node (node (lf 7969822186296669536392) (lf 138553498501216) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 101167217803412) (lf 123709622509781) (lf 3244303))) (node (node (node (lf 11074183301) (lf 3342703) (lf 11074183301) (lf 11074183301)) (lf 123705863938201) (lf 17114325167) (lf 53332690051105)) (node (node (lf 927837191354318982) (lf 117658213859356) (lf 927837191354318982) (lf 927837191354318982)) (lf 1384489) (lf 8560262142083443769540) (lf 139104127639725)) (node (node (lf 1237015) (lf 123157785346106) (lf 1237015) (lf 1237015)) (lf 1062944631225090188) (lf 1744981) (lf 8389607484)) (node (lf 120409073885339) (lf 855785096552431766) (lf 4501428942933745877018) (lf 3211553))) (node (node (node (lf 40133852209157) (lf 12482723847) (lf 40133852209157) (lf 40133852209157)) (lf 11476983971) (lf 17248493729) (lf 141302345375905)) (node (node (lf 11879456905) (lf 126455112319016) (lf 11879456905) (lf 11879456905)) (lf 97318121824393) (lf 1925315) (lf 131407411994799)) (node (node (lf 118208171548823) (lf 16912449603) (lf 118208171548823) (lf 118208171548823)) (lf 11745452199) (lf 4353854988144777773126) (lf 141304358887615)) (node (lf 88521223397525) (lf 101717107875993) (lf 53332555702301) (lf 3178801))) (node (node (node (lf 110511187435657) (lf 15436144742) (lf 110511187435657) (lf 110511187435657)) (lf 99517145063557) (lf 5704851525) (lf 6577225764)) (node (node (lf 10403111059) (lf 12215287862) (lf 10403111059) (lf 10403111059)) (lf 10994736874783114616866) (lf 14832738445) (lf 1007699)) (node (node (lf 31338296188937) (lf 15435874383) (lf 31338296188937) (lf 31338296188937)) (lf 97318524526761) (lf 53332287348809) (lf 3219847)) (node (lf 2080595991) (lf 105015911211163) (lf 139103322218653) (lf 3293509))))) (node (node (node (node (node (lf 286725) (lf 3342663) (lf 286725) (lf 286725)) (lf 6375858207) (lf 12550750362) (lf 9298154428528259072156)) (node (node (lf 1155085) (lf 85772107743256) (lf 1155085) (lf 1155085)) (lf 810742502000967812) (lf 97926090784102505085681668) (lf 56631493189671)) (node (node (lf 46731190509587) (lf 1474639) (lf 46731190509587) (lf 46731190509587)) (lf 129204361732267) (lf 647239) (lf 549504032302579762)) (node (node (lf 3246879176145877778440) (lf 17047347326) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 11879686289) (lf 5973401625) (lf 3293443))) (node (node (node (lf 4630585349) (lf 3277149) (lf 4630585349) (lf 4630585349)) (lf 53328528777233) (lf 69823216672799) (lf 140202833862871)) (node (node (lf 385055) (lf 139648178307096) (lf 385055) (lf 385055)) (lf 127004935774371) (lf 40136939708425) (lf 15638003880)) (node (node (lf 99516071190661) (lf 123157516910646) (lf 99516071190661) (lf 99516071190661)) (lf 130304007577771) (lf 114912724066449) (lf 8389615723)) (node (lf 50031738724379) (lf 34638307680279) (lf 119311441666201) (lf 3227925))) (node (node (node (lf 73735) (lf 10201653272) (lf 73735) (lf 73735)) (lf 15100813465) (lf 140200551866527) (lf 436900847076180000)) (node (node (lf 3288473609) (lf 94569274638376) (lf 3288473609) (lf 3288473609)) (lf 26940786663433) (lf 8560262142083443753096) (lf 138554371571884)) (node (node (lf 47830836387863) (lf 13423370312) (lf 47830836387863) (lf 47830836387863)) (lf 4228259887) (lf 51132995510293) (lf 140754468831452)) (node (lf 981886983952621714) (lf 104465886920854) (lf 1810525) (lf 3162407))) (node (node (node (lf 40134926082057) (lf 13422878792) (lf 40134926082057) (lf 40134926082057)) (lf 3020202019) (lf 140750240481440) (lf 9445746397715736690848)) (node (node (lf 7674638256168252833928) (lf 102266124582956) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 128105521160329) (lf 6241787981) (lf 7449747505)) (node (node (lf 6715326495144419672198) (lf 116561655005256) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 16040583343) (lf 122610110881943) (lf 140754602934462)) (node (lf 121506572181645) (lf 833265998702641304) (lf 68725718491165) (lf 3277117)))) (node (node (node (node (lf 1204357) (lf 3260747) (lf 1204357) (lf 1204357)) (lf 12819112095) (lf 68723570745373) (lf 53332690034719)) (node (node (lf 95117487743109) (lf 100065759117336) (lf 95117487743109) (lf 95117487743109)) (lf 30239321546787) (lf 954875284410613892) (lf 531481387455791142)) (node (node (lf 46731190509573) (lf 15033860192) (lf 46731190509573) (lf 46731190509573)) (lf 102816082649251) (lf 1695943) (lf 16913170612)) (node (node (lf 101715094462613) (lf 138552693194836) (lf 101715094462613) (lf 101715094462613)) (lf 3691405347) (lf 5973385289) (lf 3211529))) (node (node (node (lf 4630814725) (lf 3277151) (lf 4630814725) (lf 4630814725)) (lf 10805829789) (lf 12819325111) (lf 140202699612319)) (node (node (lf 1433745) (lf 100066027552796) (lf 1433745) (lf 1433745)) (lf 100617059360931) (lf 396360752573235208) (lf 7449960491)) (node (node (lf 117108525670533) (lf 12482797626) (lf 117108525670533) (lf 117108525670533)) (lf 97318390243469) (lf 1008921229322190992) (lf 8523833435)) (node (lf 10404368998033204142098) (lf 4353710855362368127014) (lf 123709622395033) (lf 3277079))) (node (node (node (lf 1122439) (lf 11275395112) (lf 1122439) (lf 1122439)) (lf 2617548835) (lf 12819308721) (lf 123710025212121)) (node (node (lf 5436219409) (lf 11274838056) (lf 5436219409) (lf 5436219409)) (lf 252227970163589156) (lf 1695949) (lf 7449960495)) (node (node (lf 47832447049751) (lf 14228676692) (lf 47832447049751) (lf 47832447049751)) (lf 4228243495) (lf 414377900465750036) (lf 69826438225983)) (node (lf 51131384569883) (lf 3825655833) (lf 68725718605909) (lf 3326247))) (node (node (node (lf 84122371432581) (lf 14227767303) (lf 84122371432581) (lf 84122371432581)) (lf 3020201989) (lf 581699) (lf 811043)) (node (node (lf 3422724115) (lf 13892943916) (lf 3422724115) (lf 3422724115)) (lf 8560118005452542083208) (lf 14832771277) (lf 7382630448)) (node (node (lf 1253401) (lf 138551887888456) (lf 1253401) (lf 1253401)) (lf 3288719405) (lf 122060287959190) (lf 17249067261)) (node (lf 990878240020267148) (lf 33539064487979) (lf 139103322218715) (lf 3211583)))) (node (node (node (node (lf 1335431) (lf 3211601) (lf 1335431) (lf 1335431)) (lf 12819095703) (lf 1423205656064000028) (lf 69825364451415)) (node (node (lf 95118293049477) (lf 109961363914776) (lf 95118293049477) (lf 95118293049477)) (lf 56628540153895) (lf 98531217785703672605851654) (lf 130857454854310)) (node (node (lf 86321931657363) (lf 102266795671606) (lf 86321931657363) (lf 86321931657363)) (lf 1053944579064422562) (lf 53331750395977) (lf 974903)) (node (node (lf 6789122479188201341064) (lf 138552827412566) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 101716973625493) (lf 53332287234073) (lf 3244301))) (node (node (node (lf 10000375941) (lf 3244399) (lf 10000375941) (lf 10000375941)) (lf 15100813471) (lf 12819292335) (lf 9371950412022486253726)) (node (node (lf 1433759) (lf 109961632350236) (lf 1433759) (lf 1433759)) (lf 8486285992611741450374) (lf 114912455598217) (lf 15906726059)) (node (node (lf 7822230220957885309074) (lf 13893058618) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 792728653582860428) (lf 6107619411) (lf 2072701)) (node (lf 120407194837147) (lf 4353710854812276670486) (lf 1008925627771322520) (lf 3277083))) (node (node (node (lf 1122313) (lf 1474695) (lf 1122313) (lf 1122313)) (lf 3615787041520735256611) (lf 17248542881) (lf 141302345474265)) (node (node (lf 11879456909) (lf 116559507521576) (lf 11879456909) (lf 11879456909)) (lf 252227970163572744) (lf 1794255) (lf 69826438324327)) (node (node (lf 100615582834835) (lf 15033983072) (lf 100615582834835) (lf 100615582834835)) (lf 11879702695) (lf 52232641470535) (lf 572024230268092478)) (node (lf 51131384602653) (lf 101717107974297) (lf 68725987057749) (lf 3260715))) (node (node (node (lf 110511187370117) (lf 15033171975) (lf 110511187370117) (lf 110511187370117)) (lf 99517413499043) (lf 1630403) (lf 6644342821)) (node (node (lf 3025491222364862709779) (lf 126455380754476) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 32438747504683) (lf 15906480325) (lf 974931)) (node (node (lf 31338296188951) (lf 14362992726) (lf 31338296188951) (lf 31338296188951)) (lf 3288702993) (lf 53332287348821) (lf 3162371)) (node (lf 2214846487) (lf 4501284810151336165402) (lf 123709890928797) (lf 3178821)))) (node (node (node (node (lf 873787397950718084) (lf 3342673) (lf 873787397950718084) (lf 873787397950718084)) (lf 53328528793629) (lf 69823216705591) (lf 105785658228184424664121374)) (node (node (lf 918828892453707908) (lf 117657945423896) (lf 918828892453707908) (lf 918828892453707908)) (lf 88859811084653856798556166) (lf 8486430125394151096454) (lf 130857387475110)) (node (node (lf 117108525670547) (lf 12214460470) (lf 117108525670547) (lf 117108525670547)) (lf 270240719472721932) (lf 5436416017) (lf 7986798679)) (node (node (lf 7969822190145161576584) (lf 139653010145376) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1499191) (lf 119311441764553) (lf 3260687))) (node (node (node (lf 13221666949) (lf 3252619) (lf 13221666949) (lf 13221666949)) (lf 10805813393) (lf 17114325151) (lf 53332689952801)) (node (node (lf 1187857) (lf 123155772080156) (lf 1187857) (lf 1187857)) (lf 26940786663461) (lf 7969930299079227113608) (lf 139104127393965)) (node (node (lf 17044108140563) (lf 126456320278586) (lf 17044108140563) (lf 17044108140563)) (lf 1062946280693858444) (lf 51132995625029) (lf 68727664771132)) (node (lf 102815008776339) (lf 104465954168998) (lf 14967087323) (lf 3326241))) (node (node (node (lf 40134925950981) (lf 12483354682) (lf 40134925950981) (lf 40134925950981)) (lf 93469629776035) (lf 17248428193) (lf 9445746397716005191888)) (node (node (lf 14026940553) (lf 138549740404776) (lf 14026940553) (lf 14026940553)) (lf 128104984289447) (lf 1925339) (lf 140203773485231)) (node (node (lf 118209782161559) (lf 16913031292) (lf 118209782161559) (lf 118209782161559)) (lf 12819226795) (lf 4353854988144777773078) (lf 141304358756543)) (node (lf 88521223397517) (lf 12416622761) (lf 68725987057693) (lf 3211569))) (node (node (node (lf 110512261177481) (lf 16912449543) (lf 110512261177481) (lf 110512261177481)) (lf 99517413499013) (lf 46734143692805) (lf 6577225764)) (node (node (lf 84672462880915) (lf 12483723322) (lf 84672462880915) (lf 84672462880915)) (lf 10994736881380318609451) (lf 15906480269) (lf 1007667)) (node (node (lf 2066179465188917542920) (lf 15436734566) (lf 2066179465188917542920) (lf 2066179465188917542920)) (lf 11879702701) (lf 6510288983) (lf 3227907)) (node (lf 4228112411) (lf 104466155389082) (lf 121510330736797) (lf 3162439))))) (node (node (node (node (node (lf 286739) (lf 3162443) (lf 286739) (lf 286739)) (lf 3468267126628559306774) (lf 33539064438813) (lf 1826911)) (node (node (lf 9887797112474236461060) (lf 92369177608216) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 810742502202318980) (lf 117111747322053) (lf 61029808136231)) (node (node (lf 15944596496389) (lf 1695924) (lf 15944596496389) (lf 15944596496389)) (lf 102815948431523) (lf 778319) (lf 2072789)) (node (node (lf 3246879176145877762056) (lf 117661971955796) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 11879653521) (lf 53332287332425) (lf 3326211))) (node (node (node (lf 1409392645) (lf 3342685) (lf 1409392645) (lf 1409392645)) (lf 53328528744465) (lf 11732412989545260630046) (lf 123710025162911)) (node (node (lf 9961593105864873607174) (lf 92369446043676) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 100617059377319) (lf 44535120437257) (lf 1925227)) (node (node (lf 117108257235077) (lf 126456051843126) (lf 117108257235077) (lf 117108257235077)) (lf 95119232770189) (lf 123709085524113) (lf 8389615707)) (node (lf 32437673615379) (lf 30239992635415) (lf 123709622493385) (lf 3277077))) (node (node (node (lf 188423) (lf 10469212167) (lf 188423) (lf 188423)) (lf 15100813457) (lf 140200551833775) (lf 436900847076114464)) (node (node (lf 5435957257) (lf 12080971816) (lf 5435957257) (lf 5435957257)) (lf 31339370061861) (lf 876621) (lf 1957999)) (node (node (lf 47832447000599) (lf 1695811) (lf 47832447000599) (lf 47832447000599)) (lf 7449485359) (lf 414379549934633028) (lf 2089087)) (node (lf 1286173) (lf 1515577) (lf 53332555817045) (lf 3211559))) (node (node (node (lf 79790579942186610048679940) (lf 1695751) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 24741763391493) (lf 1153025970560958624) (lf 9445746396616225063072)) (node (node (lf 1204243) (lf 11543273516) (lf 1204243) (lf 1204243)) (lf 6789194545579406164104) (lf 6241755205) (lf 901200)) (node (node (lf 7895918115861830975622) (lf 117661166649416) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 8781505959783715651750) (lf 122609976533143) (lf 1153061708313116862)) (node (lf 720662262378037388) (lf 1531963) (lf 105180088500219139439820828) (lf 3309885)))) (node (node (node (node (lf 1335429) (lf 3293515) (lf 1335429) (lf 1335429)) (lf 10671579287) (lf 1423171021246398492) (lf 69825498701911)) (node (node (lf 95118293082253) (lf 102264782405656) (lf 95118293082253) (lf 95118293082253)) (lf 56627600613411) (lf 1630279) (lf 531485236082032678)) (node (node (lf 10182728842672787832836) (lf 15436513382) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 129205167055019) (lf 1827023) (lf 1040503)) (node (node (lf 88520954929289) (lf 139652204838996) (lf 88520954929289) (lf 88520954929289)) (lf 3691405331) (lf 48933972287513) (lf 3227913))) (node (node (node (lf 10000343173) (lf 3318163) (lf 10000343173) (lf 10000343173)) (lf 123705863954589) (lf 12819325103) (lf 140202699579551)) (node (node (lf 1695889) (lf 102265050841116) (lf 1695889) (lf 1695889)) (lf 127005875298467) (lf 396360752573218824) (lf 7181459499)) (node (node (lf 117110136348821) (lf 13087752250) (lf 117110136348821) (lf 117110136348821)) (lf 130304007577765) (lf 5839167571) (lf 8523833403)) (node (lf 10404369013426501156891) (lf 4353710855362368126998) (lf 1008925627905638600) (lf 3326231))) (node (node (node (lf 1237127) (lf 11543085063) (lf 1237127) (lf 1237127)) (lf 2885984291) (lf 12819308705) (lf 123710025212113)) (node (node (lf 2951695242168969035784) (lf 13087604776) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 216195324652584968) (lf 1679555) (lf 8523735143)) (node (node (lf 84023517438318590189256710) (lf 14362001475) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 7449468967) (lf 414379549934518292) (lf 572024230805094494)) (node (lf 18143888187405) (lf 3825541145) (lf 51133398294557) (lf 3162411))) (node (node (node (lf 92918464454789) (lf 14228185172) (lf 92918464454789) (lf 92918464454789)) (lf 10773096719422698307588) (lf 680003) (lf 7181492323)) (node (node (lf 5570207763) (lf 116559775957036) (lf 5570207763) (lf 5570207763)) (lf 8560118009301034123400) (lf 15906513101) (lf 655408)) (node (node (lf 18143619768341) (lf 139651399532616) (lf 18143619768341) (lf 18143619768341)) (lf 3288719401) (lf 118761685827734) (lf 17249067233)) (node (lf 990879889489035404) (lf 2287666513556575436826) (lf 123709890977949) (lf 3277119)))) (node (node (node (node (lf 1335443) (lf 3244369) (lf 1335443) (lf 1335443)) (lf 14966579351) (lf 1564735) (lf 69825364451359)) (node (node (lf 112711552966797) (lf 10201194520) (lf 112711552966797) (lf 112711552966797)) (lf 56628540137507) (lf 98531217821735768159698950) (lf 1071984270166769830)) (node (node (lf 99516071190675) (lf 12214362166) (lf 99516071190675) (lf 99516071190675)) (lf 1417261) (lf 6510223437) (lf 8523800679)) (node (node (lf 7969714099905612644488) (lf 139652339056726) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12416622757) (lf 6510288921) (lf 3162383))) (node (node (node (lf 11074117765) (lf 3285391) (lf 11074117765) (lf 11074117765)) (lf 88521223381137) (lf 12819292319) (lf 1843297)) (node (node (lf 1695903) (lf 13892812828) (lf 1695903) (lf 1695903)) (lf 8486322024707362447494) (lf 128107668971721) (lf 16040943787)) (node (node (lf 7822230218758660702340) (lf 116560715481146) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 1062946280693907620) (lf 5839151123) (lf 68727731888189)) (node (lf 102814874558611) (lf 105015777091735) (lf 6376104027) (lf 3326235))) (node (node (node (lf 22541129293829) (lf 12214255623) (lf 22541129293829) (lf 22541129293829)) (lf 11208532131) (lf 12416589985) (lf 141302345474209)) (node (node (lf 14026940557) (lf 117659019165736) (lf 14026940557) (lf 14026940557)) (lf 97318121824421) (lf 1925327) (lf 110621361574202983892762670)) (node (node (lf 118207768879251) (lf 15435874371) (lf 118207768879251) (lf 118207768879251)) (lf 12819243183) (lf 52232641470487) (lf 572022031244836926)) (node (lf 51131384569877) (lf 12416639145) (lf 53332555767837) (lf 3309867))) (node (node (node (lf 110512261111941) (lf 15033491552) (lf 110512261111941) (lf 110512261111941)) (lf 99517413531813) (lf 1613893) (lf 802884)) (node (node (lf 10134659219) (lf 138550008840236) (lf 10134659219) (lf 10134659219)) (lf 58827831877675) (lf 13758931085) (lf 974899)) (node (node (lf 18143619751945) (lf 15033172047) (lf 18143619751945) (lf 18143619751945)) (lf 3288670225) (lf 5973401685) (lf 3187075)) (node (lf 4228128799) (lf 4501275802401721630746) (lf 139103322218701) (lf 3195205)))) (node (node (node (node (lf 1089541) (lf 3227987) (lf 1089541) (lf 1089541)) (lf 53328528793625) (lf 69823216705583) (lf 105785658223678075989245982)) (node (node (lf 253969) (lf 123155503644696) (lf 253969) (lf 253969)) (lf 88859811120685952352403462) (lf 8486466157489704943750) (lf 128108608430249)) (node (node (lf 86321931657349) (lf 13893025846) (lf 86321931657349) (lf 86321931657349)) (lf 270242368941490188) (lf 6510223377) (lf 7986798647)) (node (node (lf 7969822190145161560200) (lf 138553901154406) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 34638441930803) (lf 119311441764505) (lf 3293455))) (node (node (node (lf 13221798021) (lf 3187075) (lf 13221798021) (lf 13221798021)) (lf 15100813469) (lf 105015911309487) (lf 53332555735073)) (node (node (lf 2214731789) (lf 126454307012636) (lf 2214731789) (lf 2214731789)) (lf 31338833174565) (lf 8560226109437932765320) (lf 138554371817676)) (node (node (lf 30238247673875) (lf 138550948364346) (lf 30238247673875) (lf 30238247673875)) (lf 1433647) (lf 51132995624981) (lf 68727664771132)) (node (lf 120409073868947) (lf 104465954168982) (lf 14832853147) (lf 3178789))) (node (node (node (lf 22541666230281) (lf 1105987) (lf 22541666230281) (lf 22541666230281)) (lf 1351717) (lf 104465954111648) (lf 8302034753247350751392)) (node (node (lf 11879587985) (lf 139649252048936) (lf 11879587985) (lf 11879587985)) (lf 97318121808009) (lf 1053962173398220994) (lf 140203773452463)) (node (node (lf 100615985488019) (lf 17046683715) (lf 100615985488019) (lf 100615985488019)) (lf 16040452267) (lf 4353827965996922093590) (lf 140203773386943)) (node (lf 121506840682651) (lf 12416622745) (lf 68725718556749) (lf 3178813))) (node (node (node (lf 110512261243017) (lf 16912539772) (lf 110512261243017) (lf 110512261243017)) (lf 810742502202319010) (lf 4899512325) (lf 557092)) (node (node (lf 1220629) (lf 1474627) (lf 1220629) (lf 1220629)) (lf 10994736881380318601250) (lf 8707854109071898083468) (lf 811091)) (node (node (lf 3246771085906328846344) (lf 16912449615) (lf 3246771085906328846344) (lf 3246771085906328846344)) (lf 11879702697) (lf 53332287348761) (lf 3252619)) (node (lf 6375596059) (lf 12752216234) (lf 139103053652125) (lf 3211591))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3195211) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 10805829787) (lf 68723570860077) (lf 53332690034775)) (node (node (lf 9887797121270329483268) (lf 94568200896536) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1368103) (lf 117111478853765) (lf 531485236082262086)) (node (node (lf 46731190542357) (lf 14228553812) (lf 46731190542357) (lf 46731190542357)) (lf 129204227498147) (lf 909391) (lf 2072757)) (node (node (lf 88520954929301) (lf 123159530176596) (lf 88520954929301) (lf 88520954929301)) (lf 797232803100295312) (lf 6510288981) (lf 3350935))) (node (node (node (lf 2483200005) (lf 3211615) (lf 2483200005) (lf 2483200005)) (lf 10625473221738958618640) (lf 11732696719070832476190) (lf 140202833862815)) (node (node (lf 1187975) (lf 94568469331996) (lf 1187975) (lf 1187975)) (lf 127005338443943) (lf 396360752573235268) (lf 7449960547)) (node (node (lf 117110136316053) (lf 138550679928886) (lf 117110136316053) (lf 117110136316053)) (lf 130303739125925) (lf 1008921229322191048) (lf 8389615675)) (node (lf 50031738740763) (lf 34638307581975) (lf 123709622493337) (lf 3211543))) (node (node (node (lf 319495) (lf 10470088732) (lf 319495) (lf 319495)) (lf 8264866511433774596240) (lf 140200551833759) (lf 436900846807679008)) (node (node (lf 3288604689) (lf 100066832859176) (lf 3288604689) (lf 3288604689)) (lf 26940786647049) (lf 876635) (lf 7449960551)) (node (node (lf 30238650327059) (lf 1695939) (lf 30238650327059) (lf 30238650327059)) (lf 3154468903) (lf 414379549934632980) (lf 69827243663423)) (node (lf 18143888236565) (lf 31339772715033) (lf 68725987057755) (lf 3227943))) (node (node (node (lf 79791760533807327459983364) (lf 1105999) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 3020234789) (lf 140749837828256) (lf 843875)) (node (node (lf 1543675923) (lf 13087637548) (lf 1543675923) (lf 1543675923)) (lf 8560118009301034123428) (lf 6241755149) (lf 901168)) (node (node (lf 7896026205551489900678) (lf 123158724870216) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 1450033) (lf 122060287959238) (lf 140203706269886)) (node (lf 990879889489084564) (lf 34638710399027) (lf 105181121531399715726917660) (lf 3326269)))) (node (node (node (node (lf 1597573) (lf 3342667) (lf 1597573) (lf 1597573)) (lf 12819095707) (lf 1423205656064114732) (lf 53332690001951)) (node (node (lf 112710479126669) (lf 10201096216) (lf 112710479126669) (lf 112710479126669)) (lf 30239724216359) (lf 56630687899719) (lf 131407143297191)) (node (node (lf 10182981046450943836164) (lf 16912908412) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 129205167022243) (lf 1958095) (lf 974951)) (node (node (lf 119307817394327) (lf 123159664394326) (lf 119307817394327) (lf 119307817394327)) (lf 3959840803) (lf 5973385241) (lf 3326217))) (node (node (node (lf 11074084997) (lf 3342687) (lf 11074084997) (lf 11074084997)) (lf 10805829785) (lf 12819325087) (lf 8265145767599913156766)) (node (node (lf 1302663) (lf 10469531676) (lf 1302663) (lf 1302663)) (lf 127005875364007) (lf 128107668906183) (lf 549499634860179498)) (node (node (lf 6641530511650192507012) (lf 109963645616186) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 130304007577741) (lf 6107603027) (lf 8255266875)) (node (lf 87421711769747) (lf 4353683833214512447510) (lf 1008925627905638552) (lf 3195163))) (node (node (node (lf 1368199) (lf 11543830572) (lf 1368199) (lf 1368199)) (lf 2886000675) (lf 17248542905) (lf 123710025212065)) (node (node (lf 9731940489) (lf 109962437656616) (lf 9731940489) (lf 9731940489)) (lf 252224121671548936) (lf 1794253) (lf 7449927727)) (node (node (lf 84023517546408279781031942) (lf 14362894422) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 7449600047) (lf 990910679573102740) (lf 572024230805094462)) (node (lf 33537319477269) (lf 12416639157) (lf 68725718605853) (lf 3195179))) (node (node (node (lf 110510650499205) (lf 14362001415) (lf 110510650499205) (lf 110510650499205)) (lf 95119098552483) (lf 811075) (lf 6913024035)) (node (node (lf 1812127763) (lf 117659287601196) (lf 1812127763) (lf 1812127763)) (lf 8560118009301034107016) (lf 14027432077) (lf 1007735)) (node (node (lf 13745439023113) (lf 14227767375) (lf 13745439023113) (lf 13745439023113)) (lf 26941055115281) (lf 122060220711062) (lf 17249050849)) (node (lf 1302559) (lf 4501284810151336230954) (lf 121510733455517) (lf 3309887)))) (node (node (node (node (lf 1597587) (lf 3260753) (lf 1597587) (lf 1597587)) (lf 1318945) (lf 34638576148527) (lf 69825364418591)) (node (node (lf 918820095555379332) (lf 13892780056) (lf 918820095555379332) (lf 918820095555379332)) (lf 56628540203047) (lf 127008023060679) (lf 127558852591782)) (node (node (lf 117108257235091) (lf 13087719478) (lf 117108257235091) (lf 117108257235091)) (lf 33538393350181) (lf 6510223433) (lf 8523800663)) (node (node (lf 7969822190145161576596) (lf 126458870415456) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12148056213) (lf 5973286937) (lf 3211535))) (node (node (node (lf 13221601413) (lf 3309935) (lf 13221601413) (lf 13221601413)) (lf 10805813401) (lf 17114325175) (lf 53332690051153)) (node (node (lf 1695919) (lf 116558702215196) (lf 1695919) (lf 1695919)) (lf 8486322024707295297670) (lf 128107668906121) (lf 130857723322538)) (node (node (lf 7822230220957885309060) (lf 117660227125306) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 1062946280693907596) (lf 102157552558725185994768402) (lf 8389607516)) (node (lf 120407060603027) (lf 105015642742935) (lf 6376087579) (lf 3178785))) (node (node (node (lf 22541666164741) (lf 12214919222) (lf 22541666164741) (lf 22541666164741)) (lf 11476967587) (lf 17248493745) (lf 141302345441489)) (node (node (lf 10805715081) (lf 123156577386536) (lf 10805715081) (lf 10805715081)) (lf 101716705222823) (lf 1794243) (lf 140203773485287)) (node (node (lf 100615985504407) (lf 15436636262) (lf 100615985504407) (lf 100615985504407)) (lf 16040468655) (lf 47834326425623) (lf 141304358887647)) (node (lf 3394471143134332141580) (lf 12416639129) (lf 68725987057741) (lf 3326251))) (node (node (node (lf 92919001391241) (lf 15435874311) (lf 92919001391241) (lf 92919001391241)) (lf 95119098552453) (lf 5167980613) (lf 802852)) (node (node (lf 10403094675) (lf 139649520484396) (lf 10403094675) (lf 10403094675)) (lf 10994520702001000833058) (lf 15906611405) (lf 1007715)) (node (node (lf 31337759285257) (lf 15034081376) (lf 31337759285257) (lf 31337759285257)) (lf 11215841098488869093392) (lf 48934106603545) (lf 3195139)) (node (lf 6375612447) (lf 4501284809600976371738) (lf 123709890863261) (lf 3227973)))) (node (node (node (node (lf 1409359877) (lf 3277139) (lf 1409359877) (lf 1409359877)) (lf 18143888220177) (lf 69823216705567) (lf 123710025195735)) (node (node (lf 385041) (lf 126454038577176) (lf 385041) (lf 385041)) (lf 96218610196643) (lf 1646665) (lf 15638249672)) (node (node (lf 99516339658901) (lf 116560447045686) (lf 99516339658901) (lf 99516339658901)) (lf 97318390292645) (lf 101553310987325458780586000) (lf 7986667575)) (node (node (lf 1269787) (lf 139653412798566) (lf 1269787) (lf 1269787)) (lf 34638441930775) (lf 123709622509769) (lf 3326223))) (node (node (node (lf 7231862348606289805445) (lf 3219847) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 10805780625) (lf 140200551866551) (lf 436900847076180048)) (node (node (lf 5435957261) (lf 138548935098396) (lf 5435957261) (lf 5435957261)) (lf 22542605918217) (lf 8560262138234951729288) (lf 138554371817644)) (node (node (lf 47830433718291) (lf 139650460008506) (lf 47830433718291) (lf 47830433718291)) (lf 3288719403) (lf 46734814781461) (lf 8389361724)) (node (lf 981871590655615122) (lf 101167352037526) (lf 14967070875) (lf 3227941))) (node (node (node (lf 40133852274697) (lf 1597575) (lf 40133852274697) (lf 40133852274697)) (lf 24741763391523) (lf 140750240546992) (lf 9445746397716005191840)) (node (node (lf 14027071633) (lf 12081004588) (lf 14027071633) (lf 14027071633)) (lf 101716168319113) (lf 1679437) (lf 1076488969238724782)) (node (node (lf 118209782145171) (lf 17047249022) (lf 118209782145171) (lf 118209782145171)) (lf 12819226791) (lf 4353854988144777674774) (lf 140754603065566)) (node (lf 86322065875085) (lf 101716973658265) (lf 51132995575837) (lf 3195197))) (node (node (node (lf 7379382255801213173892) (lf 17046683655) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 774711505958748292) (lf 5704884293) (lf 1892455)) (node (node (lf 15944596496403) (lf 1597620) (lf 15944596496403) (lf 15944596496403)) (lf 96218878664867) (lf 1695823) (lf 811059)) (node (node (lf 3246879176145877778452) (lf 16913129596) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 11879686313) (lf 5973401673) (lf 3260675)) (node (lf 4228112407) (lf 12752216218) (lf 9298167940976811344076) (lf 3227975))))))
set_option maxRecDepth 524288 in
private def p2288878 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2dee0af83bc958b14b45624b798ba62c645624b7789da038a5bac1b507fd2dce18083fc96e30c141fe47b1860e096a3bdc1ab000e1dec3d84b6f8c0a159a5b6c5750b1e226a5b5c16107792da61eb83bc96cf13dc27c83368cab117432a845e944f0f645134b65809a013c1dc4aeb92662baa5b1ca6f032d2d8603e819c96bf1c8439b4b5d8ee211825adc15707792d66358876096af06fc1ff4b5588620ff25a9c6170c26277a5a8c69b12f52d3e58b8544969b12342b64b4b88ba119c218877096931d143b84b478d8a1b923dbc7b701492d1631f84a10ab12d0e43886050ad12d062c5858712cd089e05282270f6f1e5441e87b6967f0b8c25d4b3d8a221b143754b3b850e1b1434a4b39809a012c4f54b37884e1fb63f680a48f3720d43cd4b3587c6117254bc70d152d2cce2c3858f11392cc627b85fe965f161c2ba898e965b16f41ff448b88e2122a595c41508c52ca62188462964f085c2314b25838a180a591ca2d01720dec2314b218a5a15d42a24b1f86120ff258ec41507f92c6e2a38b198df21cda58bc6fd0a7e19e258ac28705cd289e1de83bb02ae289a589c15303252c4615283ba961f1054362874e961b084c05c4b0b8b76159a53ec70d14f92c2627884eb0971276636289d893fb1184233821313f92c1e21a843301712c1623a84b8960710545304b01870a27f2223c445088e02e257fc15b03352bf603b80e295f71be42a24af98de6151a57bc48d15eb14b42ae4af389b617fa578c5170dd92bbe02982ce8593014c1644aed8e421cea575c85b01712ba6302856a95cf1ad41884ae58b162a2a571c30504b52b860da81e695bf01ec1764add8a66181c2ac4adb8e421d423b9c83d0ee6001a3fbc83b0fed2b660a2818095af01f41764ad5827a06023c6c83b0f1928261ea8a0895a70dfc22f4ad18e4e176c39d4acf87b60e62407c80f09912b3628c84aa940b0efc1de835f14092b2e09c817e959301f425f4ac78cda19bc4dc4ac58ba6151a561c4970d212b0637c8546957f050409e89ba952711e45494abd8c0a15ba55dc2a113b92ae60a2871f07590fee0d883fa956f123c3454ab587060dec05c47d986ee1f640524ab384421922558c59315312a061e68a808f2f1e5c0524aaf891e2ab63338686955703dc0e14aa98422070a553c0a5102220f43ca4aa585520eea551c35f08912a862ea8546953f06140bf805d0ef12a7608385d50a8e1bf433b4a9b8a5a151a54cc5170c912a5e3898928901320242644a958a5a1512549c6670ce92a460ad856c951f11e433e4a6f81f229ba546c5d515112a2e33c86fd0a912a262c284790a992a1e0ad83bc950b11d42a64a838b1a2a06031818494ff08dc0f64a7d8e1e267a53dc09503d929e620a836708b906360c682e494ef0a841dd4a7584ca0b4a405c8230f0313243c0880a94e7025419d4779871204f40a08713000e1ddc3bc8797014a29c61478417075529be10681c294db018c2cb818094d71cf4534c6f70ced299e184833894cb145c2554a6382b60efa530c71d05260eaa4e3c45f08ce10ec4e34a5f808a011c1d74a5d8e4228ca402c6770dee1ce23c8c2930595021628a851d09920214402883d0f210a1621583fe84fb09f4006828494b716f40df47ed8f3620d43f64a5981ba02e252bc157017129560398487097d294e06e835701711dd63ba880509912946366860d0ea5293e3338676949b20fc3bb4a4b8a3a1bb2524c49d0d3a12623aac52d0ab51d4e3aa86ef0ea5291e37a86fb0ea128e61bf8a38948b1c6420d83ac94871bec39d4a3d860228f250cc3db1431290636686e4947f125c2b74807900e132251ec43d07f91ab635683f69477188c3b14a3984de0b9251bc3050805282e2168a0a946b0c0421683fc946718343a84a31840e288e1ff84030416288a517c5a902420652516c439087602e2515c5d30c9128a621583bc944f0a9405c4a25860a0cd2511c35b0171288622383bc943f125c2b64a1d8e421ce250dc7270e7528661bf827505dd285e15083be942b10dc3b04a13803628462388473097d283e233845d086e1dc2506c333066a13ec04b4a0b885e02e2504c2a51405281e1aa8a05841602e2501c433077128062ed89ff88161cfa4fec37d017127ee21883fe93f3102c202893c89d3130425f84e9091527de24b869693eb1e9c3d7c83f0f5d27ce1bf827507b60b924f8c5d50b0e15323e7c83f0f9d252e4a5801a93df21b44b880b893db14b42ba8548925b24b442d801a8fa720d43e949eb8b56090c0cd49e98e0e279e384898a93cb08440df49e388361d424f0c6cf0d8e277e05284c90f2e20fc40349dd87760efc109816493b7083407c816293b318143a649d78bc21cea4eac5e10a8d274e05280690f2a20f43c449d183620ffa4e7c71d0d121bfc1d749cd8b861cda4e5c08d06751e7e4018787814a1e1c3cf49c98bb6190a15bc259056d271e11d80b8938b08cc12280b8938711d42a449c186760cdc12b8312937f0f6c22f49bd8016005413f49bb800e02943bb883f0f2d1df6003877b8efa1dea4dcc00709921dec41d8808936f1c9c39c49b582960eb23ecc795107a1f624d9c3f9066d26c611e8462935f11e42a249ad84ae0c4426cc4d9003526ae14b86cf0d1126a62ad87010759269e28a85d90c9126962e486070c85268e4c2857b130d) (ReplayFast.packedGroup 6 0x9843358b170e0530e61b88bf18dda1b9c28a8bf0986f1cb420e8c358da21d3a616cc2d0e020e3c1c88c338a9212043bb4c2d986230746168a8a9863098413487770a621c0c3398548985f307433e8c2d88fe201a613c8d1184d30ae3628692985309ec1cc4c27801e006400b881e984b0d9c2334c23882a1172610c605183f1b3438a874c902f147c40b87c8826b03dc09a4c1d8cd219da60dc52f0b8a151a60cc3bf089e0f0a60bc6c90dcd305620f87509287003c4a14c13843a05fa608c46708c210d455a4c0f98162642606c28702720f0a605c52d15412ef60078bbc981301140218180980f1234362869097a324145e84c0584ce19da601c6b10dbd300648e8019001e005c41f4aa18b12041c5504bff86be0aca5fec72d14652fee3968b9097f31a4434b83610dc12fde1b88af097eb0d5c36f4bf38a2219825f8c6c9100d28ce38b8a3297231c545c84bef8f062fb63ff849297d71c741498be98cce1a2a5f3c47915152efe0078bbe97cb14443764be3814a1e6c3ea87b305f206ac1fb4be18c1218444ef4bdf80ba08940c24bdd80c60b4a5edc3c7030a05fc02e8abe97b3015c1674bd78a6204f40794af98b1218d41e3822115f12f561b882d297a714c42a34bd18032005c007883c979f22c449b447b88f612b25e6c13914892f2e28a89de97931aac5e3c0070faa0be25e2c1ed03d204640e149f581de06ac4fa814c9787106c38c8389078e29145dc83aa97831f5c17c4bbf8032005c4964bbd8032005c4164af9820e06140bf805700ba2ef42ea86490a9a14042348bb915f20eaa5dec95112ea266c5dc8bae94cb018c2c98a64928700644a14bb9851e2ee25ddc82b0c312ee61458abe976f0dc43764bb58516097c1674bb38a061e7c24a4bb181520e1a5d7c71907552eb610680f902d12e7e046833296b710ac1eb845d16b62ad254cc37f07c2117252ec6bd0675292658f80169423213c2c1883a92bf0fe4228833692b70ca4193803e92af06e4142406d80da038a1fdc37b07060fea3ccc145027a1df43bf88090f32254e3348702929f19ac38143fb94160fec05c494b8e7e1ce42e785e30e4620220dec1bd09ad251e4b883050612003c4a1c017108d245e20a843114ba260a47fc301060a1fc405c4779808a1de2473c591153123360578a1091631c7c5cf401b90ea006a448c87d1161213e4218890907f215c41f483d90a620f2423c86d129520ee438883a906b21e441a482d908e20b2410c8811041207e425881e903b213c40e481990c6206242fc50b1491137643484dc88e7014423942b7809e0ada24ec50b0939126628584988937142c24d47f190d21fc224ac5030929124e28184928923140c248449588d61252249c46b09251246235849089bb217c26e401980321372007c00f09b9005e00b84dc8037254c00d48b192b6006a448c891003520fe48b801a907b23fc00d483b929e006a41ac957003520b6458801a9043257c00d481f919a006a40ec8e7003520664a1801a8fe3251c00d44d789ae006a239c47300351336266801a88e311c400d47858fe21e123f3c7f10fcd1f5e3f887d68f971fc43e547bb8fe21eea3dac7f10f691eb63f887ac8f1f1fc43c744c9905a1322052c82d0149001e41680068ff320b43fc4817905a2062400c82d10011dfe41a877e901b20d440b4537907614da3e3c83b0f8d1efe41d87be8f5320ec3d447a390761e8a3ffc83b0ffd201e41f88068eef20fc3bb47f5907e1fd23efc83f0fbd1e5641e87948fd320f43f447cd907a1f323e1c83d0f851fee41e87fa8a6f207429b479d904214da3ccc81f0a6d132640684c8814b1e7405247958f2a02923c1c7990149001e3c180068eff1dfc00347858f0a001a54fc3c9153d1de61e58778968b15e45a249fd809a27f255fc045157d02162808084958f11bc5634a6d8aea2a6a518c3cd14d9284605a8a3089d3284427449d38086274a5cfc577173d26ae38e89aa94ab16a452a4a678d72299a524c473149129161c48a44853b011c14e4299808e0a6214dc047053514de23685368dab141c36a461d8a0a187230cc5050c31186e282861a890711a42414069808601a2033c04300cd01960218064892b012424a44938092124a248c0490921147e280851e829f01140a7414d808a0532597c43f0ecd294e2878a528103012c040407f809601fa294c5090a5114ae284852a8a4f14242934165809a05920b4c04d02d1058e026816282cf01340b342b786b20ada15ac04f05690ace02782b28dbf143c36f42b1809e0ac24d1cb2f134518c62868630891311c424446e18a1e1b82319c50d0c6518be286862e893b11cc24e449988e6126224dc47309352b9e1ae8ae693b701344ed4b958a1a14245ca4b3d945a1db43138765167a19825d5c5110dd52ea63668ba78cce1a225d2cac10e752e8e3b68ba18c46197a5cfc52d028a156a564c49715911e6e3cd80a4949b05340038a4d0f4d2e6e3a786e706da2e6a5cec5310e052e6e3a686e704060dd43f6c7ed08492e660a283ae8eef1ddc0034b978c0a2b6a5cac65d12ed12a623c84a897270a1c5a84b918d9a1d3a5c7c293059d2e36237870289871a842614b8b8dca1bb4364837513bd2e263628688970f18143b34b858ba61cda5c1c6350ee12e063938b7e940f03745034b7f8ba61cea5bec6ff0ced)) (q (ReplayFast.packedGroup 6 0x21ec18a86ef014631a44d0870d0e5a107c61c8c3b0ea21d3c083810102121df40fe86c90fa21f8417c841307e531a64bf887d03de2ad42c7876d1972266410e817f01fa041c45f81ed011a28b422e83cf19791bbe18a858f127a25f44ac887b0dde26843b8870d0e5a30dc31a8c6906ce0dd46628cc10f061d4465f8c5098d30f343868c370e5a25f44ac887b182e326c07e81070202042461d88bf0efa079c3e887e10f06067c17c841300ba0fcc1698cc504ba115c1cc46ef927a25f44ac887b0e8a1db44cc8cc906da0dd43cd87830f2e20ac377810102121df454ac66b191d1bbe1e6858f1836318c6178a950dea1bbc379871304d22a846344cc98eda26642c7887d127a25fc65287310a5e171460d8aa101fa22fc0f381ed033e02342dc8a2d0c0a1d9c36286e6952b201c630847f0ba22a5430e4cc785f20fda64dc3cd0b1e1c3461b8c5d1935331620a841b08ba330e1e7892699831e0c3cb8c2d197f04040848c3b0ef932f64938713071232ee20c83ac997304e40a08cad124d32de08089b8996b163c080813b02fd32ce6178caf90621b52652c3cd12fa256443d8caf194932c61e78437077532be13482610dda14741e6858f12fa256443d86e70dda145463d85310202151c31e8a9f02fe249c09c8cad879e32ae21b83bc99530e443be4ca78dce1bb41a68aa7954e147a652c2cb05a601743738c2f069a1e5a5d0c97f0032003c00b889085130a245d04ca3811a28b25d0c9e9120d250e4b8894285130a246444af98ae22ccc5d08b6c85132be41448c9099430dbc1694c5380ba087c0c245618e221d52144c28918a603f40838ca10e0e22a4485890510a607b40f3856106ce0dc4231846711be0f8c0468b068ac31d1437686e70a221b1436686650cc224342df82110c66167c2b086a30d21328608380fd0e1a163c3968c41186e30f4383885111fa22a40f68083189231343cb4c538e1a163c1e6872d188230dc62e8c0918721e5c3c3882f18a6319420a8c9b193f0d9c2314c538b1e0f343868c390e5a30dc6208c5d18aa314a632cc5518821d443a78c510c321b242968c64993730243c3881b0f2e315439686ed0dce31ac28f86c91506201c0d187b685130a2407e81070e0e214c482891111521d0c0f684fb19361b1435886e70d820d9c0468a2d08c5326e3b08a15145a0f8c069846685131c1c4888289193e1b1464d86e6993f1d7c50a8605121623e431188b11211327646f86bb0d722f42144c9110512326e1b38c9988ce118c21b83e28513163c60d891118aa1bb437385010a2a1b1450a8c990d96201c05188f90e260a2264cc58f079a326410e817f028223e264cc3cd0b1e2f7c6318c978e2623e257ccaf91921325621184210f2d324e145838b075e05bc1684c918e0e23ea647c2610ced323608c81291259322e0ff817e95f32be4644c7071111321e111864897e31bb45f8851d0f2d32161398a730031320e62885471903208c2f34c7f859600841684c7d823204a44274c7b8eee1df43cb86cb101131e603182ce98ef2e341c4891498eb19bc3454c73808a010c0c14af98e0e2be2638c76b0ede266a637c5010a0e1baa635c4e309c21532634cc090f2a02943cb87dd0fde10a46048c1d04c2099c3bb841307de0fc435580ef0dce0b1c0c04c6786da0d3c3734c5b86da1bb2356c6ad0e05253e407878507db0e3c4a74289879a316c1b687fd05121bec37c83ec98b70db4031851705a20d3437543ed8dce163c60d8c5510460f341b6880f0fce2a842a3834f0d9e0d241a683ab09260b2c13386ed082618dc31e83ed0ab2316c0bf4289904e1e9c1b6858f079a302460d8c670a5a14c430e8c6918c2015c2c78c1b18aa0a244074c6983020b44147814e8513163c62a83cd0f0a0a2413082ca98cf0db46048c1b18aa15244118c6918d6319c381838f0efa2024636c6cb0dcd31ae02b802b05a531a61c8870318cf0db4373836d069a19cc1654c638b1e0f346048c1b18aa1e5c63186f90e5e3196411880698c7163c1e68c090f2e31546254c618a2a174431f48238a8e13942a445e78f02208c2f34c5d8b1e0f34386805d030a03240638bdf013e315461c8c0905a21bac16986cd0496317438083890722152414e802b18bf1ddc3e24c5d849631543968c3118b31f144138c590539316e60d8c5501de053c3d387af100e06ac2e889f109c219220d1c52f0346173462885b898b31cb420d8ab90ea2315e628861898ab11b4234854898a70f342c78c090f2e1cb43868c4a989f0d9c1654af995f230fe3b5891095f30f34386872d1882313c57c80fd020e042447c88fd115229145e1816d0ede242c0f68083187d2be62c783cd15f22f7c3b7890a95f3163c1e6870d15f230e63968c45182a05fa57cc58f079a1c34604872d18821d1447c88fd0712106c5228bc30ede1d443a783ab027a000c4858c510d920a3c57c8be318721e5a628c52f0b6a151a627c39b0e1a1cb42c783cd1882214447e876f121630f461b8c4d0f4e1e5c02e82250a3a2f7c0c18647020218340a74c4d989604040848c3b0eed312e60d8c2c9893089461f4c478a5e171430485b8988716dc6214c158e5a080460a4c4583ea07dc3a847b78f6e08a2621c0ef0ef5310628385050e992e362368b8c987f01741ba851d019930ee1c78c3a987b1cb43088c149877) (ReplayFast.packedGroup 6 0x1db4488870d083a03f408081090a7a07b40f3877d011a024c04a8249071e31cc41e870311f206dc0d78ac7160e005c55a80b9121a0c0c36c8c9a883b1c9c39b85cb0ba6326420e8c9318950fa648188fd10a2102439387370ba6242c3b689110e1a30dc36486e70e9a1d3c1ba820307d21e0c61886af02020424338877c99e32c1c22e4cef88361d3a676c41b07ed33a665181ec99cb031c0c24c8f8a5e151220ec807104e203c3dd858f079a323c3868c3b045210740bf81850ea2015c30c852d027e253a618c3cd0b1e1edc3cb8783030a015c3348c310ced333e43f895d13bd330e612872719861ce42038409116e333c07e81ed03ce25c443688ed116e03f4651891f07120254049808d010625bc4a4886b079a1c9c3998ce5130e1db44c6870d16be33a4522841b02da0eac1458cea994702341e78b07194533ae61b8389148a106c0b78c15027a1d442da880b17c6138c1ba80cc99d31a943648ce119cf0d9c3734ce5812a024c046808312de21b44b8894910d60f3439387330c6a16543b88a2d1946312422b83cf0e6e247c2eb85c70e260e2467086a5199b333466f8ce3843a05040c14ce190da25c44a181b70366211c05c827305fe1af419a4cdf871233344ef8cdd86da0a3c1684cdb8b2e258a62dc3cd0e261c9c39b83890b2a2f7c2eb85c7199a316c0c24cd98d921d3a161c18105860eba667c40711da10243938ccf130e1db44c6870d152a334466985710b2e160c4b1898519b21d445fd86051312125c2b34cd990da25c420a841b123e0f3c66bc45d16d62ad2405c80b0bc9334e3868c3712de21ac1e68c8f19a6335664987b699a725bc4a4886b079a05fc0c2813900ae017454f8797123e1f3c3bb83cf05f20e4407783f7082a0ef2668c6690d921abc1f4874e999f25bc4a4886b079a1c9c39986350b2a1dc45ef8a950e6e175c2e384290fde316e10e863d18b6277a3f7c3cd030a015c6674429879a165454a8bdf0e8a25bc4a4886b183a09a4667821d0c7a1b943768c5b0d5631ec16380a5072206043f7813d01de10a41fb4ccf879a25bc4a4886b02fe2a7c09c8cad123d330e3938cc30e71333602e805708f6106420b89de999322ec08c81290035330e2048ca51992330a665c063095533260848101194a1c9c64c873718c6172c2a18c4b19262a5433a846f0cd2203c3dd8785014208a2661c4090e4e326439b8c630b9632e60f88c4a994b1c9c5c24ca387320cac22e4c998bba1cda649c37501921bb2639c28b19260eac1d7836d06ea07fc4ef4c6988da11a42a24c658dda2f7428f4c5d83fe07e41fb4a5f94be21520f8c3cd0b1e2a546048c5518ba0db41ba87b703e607c40c08057058e19dc60e86ff0de21bf4079894e98971c9c39b85d30b9617746258c638a02141c3724c4b879a163c54a8c731896040408485430cea11bc33489b898970f342c78a9518e631546254c5d879a163c37686e7019231740f981f11462060428f8057102a1df41c8853101e5317611487b70f721b2c4034c4b879a163c541817f030a015c02e8c4b06da0b1c33b8c1d0de21bf44ef8cb5129d312e37686e70a3e205440988110efa201c09d86cb0f2930ee6048c5513bd270e07e89c2984b0a2446d83f58e0e23121f9c6c70d0d0a261f9828907ea24f253ac9cb160d25f6377877d0ef3015c53a46ef84be0a2c165447b87562ee41d643f591420f344c5858f08f61c3439683f5083e305461e8c450ea226640c186050c2e018c32f89930b3e25aa1fac90f0e1a0f342c7897d12b21de407e8107021222fc0f3819f07ea0dd46128bc319850fd60838109020203f461b872d12fa256443d86ef182e31a461d805d0ee6001c16987dd0faa097420982f907320fd41e78389124d1de64be887b0b1e1c3461b8c5d0f3620ac3cb872d0ef2319420a841b19991de62c7870d186e21ec4be8c5d0f2e1cb44ac8c4a88f722841e6898b1342332423d80fd020e243c45f81ed198a249c1c48c630ef232e465d4c6390fa25fc1b3837108c6328c47a4779921e041c45f8cc5124e03f40f680830212040466483cd0b1e25f44ac887b19261df43bc8c491996266223dc98b1142268466483cd0b1e11ec4878cb9198a05fc49381f507120eb223dc9a11142262c652836719320dd41b68367134233241e6858f12fa25646128c63079e118c4cc8927082a0e241d58ab9075a0b0c4c98bb91746188c2cf866112d6144423d4ca5931622844d08cc9079a163c65289991142332c4c54cc5886e3312666ccc308c1332e43e897f12fa256443d86ef11ea2cf405d838308c6105421b892707120eb41d58cbf17712f16054808d03da2f141c984cf09b6297259ecb3d16453296487858f183632944d04cc98e26249c21b8713124e243c662c3cf08c13306248868a997f015c65ec26905a532a6169824b05a1326e1578364991f1c3461c4c698f0e1e0c3be866b04c230ec33c872f0e6211fc4074c4d853a0b42618c261195230c21f9c289121e0a2445083cd1316163c49e83f311ea0dc462682670dce2f741658677149e1b144b582870de21bf44ce869b091a125c4c981430ab931361e6858f12fa256443d86ee8ef30e2438983cd0f061de414783ae8ddf0dc413386e717ba0b2c16986770cfa0d3402e86f10dee11fc3cb8c4d194d0fce14488a1079a262c2c7893d12b2))) (q (q (ReplayFast.packedGroup 6 0xdb43b28b030da907c60d9888d079a24d42c78931125621640028c2503e21be439a87210e461c942a38545127e03f4083810102123314456891303da079c20e88e306e21bb44be84e110111076456892b10b224cc42d8315011a103459187e1035e1df4124841c83e3223449a81f10852238a2f2c669180910a61e6858f126224ac42c8c9906e21cdc37686e70ba6172c28889390cc218141c7893f0e1a1b2456d88071012105423083cf122632544be810109890e3e3028cc50c462f3c48941f1926a24cc42d8429122607c445685e10e6d07c618a81c5081a1f843f28713193224c449588590e6e172c26486a5071e09243348c1d196e09a429d8c650ef906ce0d988890366241c61281f1136d0b0e2308467070628b20f8cc25000a06cc1e6858f13ae22a44828853120623f4428840711be1c9c64c81f107c623e423084670e260e245388c9b082a0e0c55a83ab14c228b4107828b1222079c3a8874f01fa1b246288cdf100e2f7c62c41f1880e237c429890513ae22a43938b85121607c44888c99120623f442887370b960b0c2f286c9191a203c07e810102121e140f681e70492024c046883d160e06bc55a89b08bcb1b9c65c874e83e310dc0f889b085871c343888911121210dc31189b10cc20d9c5f241b3984a1c9c00281b31086226444b82c30ae2162c5998b6d15f2199432f88931146181431285250172179444583cf160e0eec1a984648bcb1c344f142c3936e0b0c44c44c783e6080432142c38e4e225c4218407110e10a444583c90e2632645388389081222544478737152a2e142e5889d098e0eb4161880f0f6a1f5c17c83f718ba1792161c897108610a444584c707121e6416180bb06ea1b9c59e86c911450b0e44a88410f361ab43d9853d01ce0b0a3ccc38918ba30540a586ab1146226c372862317e51ab644a8841111e30b43cb45e581de06aa263c8971086105420d8463114607c61b38383167906ce0028c2503e21c9c0d985710b2e16542c18963130e2614332865f174614943028625131a27bc386874d15b61b14366841b1312247c24b82af0d35131602e8c9303090fa602b8180858706ac35641b392e221b41e687270e72101c4768429123e1c4c20488b70e6e25bc4a4886b0e662a5416180fd03da079c041808d012602540d986a507d2261c262846306ce2ad4376821117e513161c4896f10da25c44a4886b082a28b41d6898d02da33aa1f4c3890b8e175c6248ccc836721b44b8894319c206cc55a42c3879a2a544b8886d0e4e1ce420388ed0852247c1c48713081222dc39b896f129221ac39983e9130e1314669898d0fde324c1618b3d01560e0c5e289c685870db416181410f6d13161e68a9507121c4c26384c5183a17941348825153e1e643dd8c93045207d41d643e98e4e1cdc39c896f129221ac2e385d707d2316a214c3cf18210fa621483e91319330e0948119108d07c60f88c24973b0e445ce4cbd869a0d1416549d78e4e10244eb4cb986ce2caa65bc6690ce929c61c48a7099370e240a08cba83e30f3439387370bba172c63181f1191a03f408081090a862a5433e867504ba1bfc378846f0732203c3c283cf14bd323663187270e6e17742e585d30e72102465c4c6d8dfa1a2a625c36d18d907c663187270e6e17742e585d30e721024625866903e2150c33a4a75901219ac3be4005800a223449a8a75184931f61d382d0986b201c64a8c3513bd29d653a8a1d0e7e24fc2e9876d127129d62c783cd14e931ce2988c65871a1c0a53ac9311256216454a8c650e6e1bdc37c8a7498cb2a54498892b0bc2174c39a85cb0bba24e43b6893f18e60dc41338c2f05a6204c02e8c6498e710343f187d30f022f063348c170d920db417b86ae94eb1c8c39286750a8e00a423f8cb6883b3234496809303d90e3e4998c8d03da079c0498095125a06dc5df41a5855a1a4a002cc25071e226444487270e7200141e4888b112e210c2038409110e220c67480fd18fa09240d242c594ea11720d2c3c9080e102444188951082223c39387370ba6172c2ee889d0eda228c20e82c50e1a30dc4078bc103490b161e4888b078a162c5b68541112619d433e866704ba0b1444f83990dce125c63e86c5055a1a6a0d2c80f034a1e14618c48104d22a2a0d2c80f0f9630dc1c88531034a15243818b8b13be032c06286e70d9a19cc563c29d059900163938739083a10244418407110e1c9c64c8897112a223c42187370ba6172c44e880f0eda1f5c451870d186e2a5417c800501fa079c0f6819f1946222c338c38919d9001644a888f0e4e326439b85cb101e1f5c3868c3705f21f2c40385d3113a221c44b8841108600143c28ac703de107c60a8671156a1d4452285710b16181444588930cba0f3c2928cf0958f2254420888f17161e5c06580c5197919c661b841f182a1d445fd8a4503fa0a741fb87010a9200ac01182ce800b1c9c64c87370b96203c3eb870d186e0be440388270f96174c00281a50aea2e2c3cb86190196031456d874d05a2106c366829c800b30dc40787d7100e00141c8853105f2152438181a517161e5c06580c50ce60b4a0d2c391083e06941fb441d8e4e1cdc2e9889d0eda228c1f4c70d19a10e3e6128cc3120e1c9c39c83e9081222a44828853120623f4428840711be1c9c1e68c990e6e174c2e5890b1012) (ReplayFast.packedGroup 6 0x36762c28c60931f1c7c4c749e1808a27825a9c50516a5068e39881a297c314145f0463b8a0a18ea6b2c3d51ac92b162b98ac49a630f546ce4ccf88d234c25e7c015179d26064c08cce85130ae41444a059aee281255dc01315752b462048ad097af0e345eb4d0d878e3432623c72b188d15862ba8560976701245d948cd815223326d1c3cd1189330e0968cc2977f24cc5df44b180a212c242fc05110bd1276028849c8937014424d4da183da079c04981b5104133c64c1800f19e10fce29785310f0a0fca6cfc25905650fce401880f09220fca687c05d00ae343a6b1c5bb0c65356639887029a5f0c242014d0d85263432694c0a900ee05a40cd4cf19306006400b88208acb282c1fe43278d721d0a01ec08b001600f4017831f064e0ffc07184fd03ba06fa2b1c5650ac612ea632c42d0806095c1884b3d891e31942ae44af870a35621b5c56f095e15aa0b9c3cd118a36441e2817306d527de154869d13ed18ee306860916790dae2ca890119e2241442888fd12060dac48386e706ce18ec48682a90d3a358a31dc70d0dca147428a86e70736199c5d38687149e34a4143824b19720a6420a87c9077220040528139092218443aa436b8e1a14e448088fd12061b9428a836b0e9a1bdc394872b0cee19d43ba802b1a5d0dae31d863706d533c636286cd121a0aa434e869286d7190c302860d1212166c2b3848d092e2ab4486417986d61b9a0bbc12b023620f20b9c595079a23146c883c502ee241c6cf821d044205e41128173115233c4482885310a223f44818d6511f61cb428b870d186e12b4255847717661834498855b0a6633ca6cfc5170b2a241442986350e8a1c1448787710c92176c4548d9d9b1e2ff45834d9b8e0a243a0bbc5950a2e11e425681771a8927766bb89dc8933014424c4d99960e2dac05c4d9788560eea6cac2a5087a0eea6c9cd57077936461e588f89b1f117c230837d1a4936360838a8c9b170a8c3494abb802a2aea28cc5190c8d36260da81ea9b0f199c55b4d858a3212b26c1c47708fa26e26c0c3bf04260eea6bfc7210e9935f609c8af485eb1b1c17a86ae9af7119c22f84391a4935e638e83b29aef013402783be9aeb0a9422283ba9ae709dc1774d7181ea0ef26b7c90f080e237a6abc0f91aad358e6b183bb05da01ec5834d6588560ef41dd82a51aca0e1405c820d050935b636686e693b3125c56189d90acd35ae3908b909ad309c413c88209acf2b9c3b349d5820e27526b2cd2508b9358e025804f05d93586215845e9abf1c6464a87970c221d426aec7170c1a1d541cf8a329ab71c545d44d5980f60bba6abc20d02c9355634984af0d35354e02c81849aa30ab41df4d4f832e00b40cd4d4d8062122a5dec5e10fdd0a060058015050112c6258849894b322d45de4207840e296234cc69d092e1a626a5c93f081223021afc35b06be096a6a4c50b0a1a15ba6a3c40507e1344e68983ae9a8b15246a1c6fd0ce917262e486090c85350615483be9a7f054c1df4d3d8a2e18fa53ac66914e934ee1f0838506fa2c1c05c83c182ae0f0269cc15b0b3a15b269bc38508b934d62e187429a671724304863e95cb11e45724d318ee634be3f984829a5b1b7421c876085d30a1c1744d2b833a08240cc4d29868a0d043444d2788f227b2692c23b045602e2691c1e703ca13e404c4d218186347e06286ec9a3b07240bf4d1b886e118422f8cfb14a5346606280c10c8d31b663685589a2f041c536461b904e186a68ac225030526ee147828b1375344e15f8180969b0ebc34581391699343638e81450b02123c6864c2d878e30b2688c5890ba6190a687c9c70f2d34361d78d0b8e021572684c1811a0f040408487769a0b04040c04c7d878e31f40c14d03938e0eba680c053033933fe307860713bd33f637b867499f708241de4cd3847608ac5838cd299f3338433a4cf78b86151a67ac7230e7133ce36886c913bd33c628b8a4099d71acc18949c984422722674c2870d192ab638a86cd15592abe38b86cd155d338637b873699bf0ab41e14cd3956a117a668c5170c8d058e2b68567042a03d40b14ccd97221bdc3434c8d8e523232662c52d0ab132e63668b910ea61ca45f04c8d8e56277a2b4c1390ad1319637e868698b71cac3a64bcb8a3a2f2a62cc1450afa2ae4380855a985b1c04379847a980f145c37541378df224c2099c133001604da5fec23b17e70e142334be593562afa5e7c3d115752f164898727124d2e963fe849097470d6412c8310967b12443ff88088f3f1a2434382910f3e1242591c20902c52c0e02b810503092be637d874e94af0f5c58383bb077a0abc52b4a9b87a60efa515c30f04b527860a1813f1375272e13383710f21271e1c5838d0eed26c624187f50f15263e0a283b092df1b6c3b049318e2e18343a648958e2e1564603874c90db11e442dc6750dfa15120d9c8bd025206ca412c8ab025220fa0afc15f143d1fbe2bb8a9a8f77162428e822514551ed635387028f331bb4373851d0a2a278239ac41b17f91ab633084b50cbd07c604c81f0871f259c24b898e83e304640f641b3917a046441a4005836623ec0d9888d000a30940f8838e885317845d2438f879a0e3c49a441d8706272a1c7c93112561ce450e873f0df61c8c392893f0ba6177466289390992244c1c788370cc2144437286ed0d8a)) (q (ReplayFast.packedGroup 6 0x132c05a8bbf057202dc05684b7098b08dc1ee845d073237941c344b789aa134c26580b5177e3734158811f057202b46a48973046e0f7448b83990326065c4bb802f0b56020205ac2b109a602d41f281c1038629bc48282370226002c15c850b015a143c1ee83990326065c12e8081096e293c348897a8563373443489330e4e2734262898309aa21a405b80b509a6070c00a83131b9a24cc3938a6f03821ccc15c850b0996143c39c86bd080e24144758e0504ba293c4bd869b195a0ac2262c4d510d202dc05a84d30386005418980e5038207146e689330e4e225c1e6898f033e1ccc4a2886509961c344828de3080e23ac35e8a950e6e170c702825d183a19f42728e07098a13fc3be8dc31c0513fe61b894510ca13fc40487830b6a3054622841f0409381e4a288650052150c3bf87a5021d381615c83390e12076c0024de38e723732434c8691209263e6f1889691ff26ec1d74869912e263c26980b509aa132c4348a59037e03e447f4e038e1225c2635c5e1163523fe6e6870912e2352408385e114da25ca434c3fd079a067c6e682b9128a21a443284ff016e02d40568b751bd21c244b8858f1c0603f409481d90fe223fc12488eb070e0dc4231845d0dce1bb458d83cf0ba6172c48e897717ae1db44c186c90ef231ac4dc4e038572142c05b850d0a1e0e641e7891d1bf21d9c34d871313062ea44bd4de9816e135412b8de90621263e20a8897079a3734285850f085610c448e89db13061c845c8897b1a921a6c4b98287131d37366e6897e98cb31941ff4ba985262ea2700c23708b937fe11086429bfb1be460f4dfb823e0e626fcc259056137de09c855e9beb0a4c1d44de5863e09cc13d8de5080137ce07e8df184ba2b3a6f7c27700660cea6f6c275159d37ae2ab868a9bd309cc13d87f09bc7142c28685710b06378a6f3c3b70d3537960da87f0965f134c26a850d0996143c3938721177e2cbc4c14de38ace25ca6f0c0e7075d377e597891c9bbb08f43304ddb871a04f41d74dd98a862f6a5d7c389175d373638389049b932ff45058d8e946f145c37246f58b9626e21d8c269090219f21d4c3b10dea0ea20c5c2ad19be062c1dd4903860a37240098dcd146e0fec199827304ba2d5418a83e5038a23f448189071222372c50e85cb0bba10343f18c1d0f01375e38b89089bab1bfc37883aa9b8f2ab460f848d16dd28de0098a37060a37241fd8337066609cc6e3890e9b9b1c24382890f060a1c245b88dcd04b6097418a81c51baa2d544884dd58e1a1c8448188fd082a0f945af8a1d081a2b6c3a787e30b6a1b2433e84e50f0137366e48013060a09546e64dc99b922dc2571c2a315c5374e38488c49ba30ccc6e7c25d0ced37361fd83329b9729a439b4dc9802602345054dc78d761ae400c4dc597222432566c06115992ebe20d8bae95e713445794a37837228da6e1c10918612f4e0808bd2922b116400248258eee1f1414e433186621afe384891e8663071438389271b72248c11e8dc30d7e24a419888c71b8a1cdc64c85cb122a0e6407e8119104a351423c89191236249453cc6cd172229e4373491b85461a7412d82e70d260df435a86e0922b246c42a891504ba09c413c8677183a19f441f866b101e120407287849b8b15c42c7858b1116246408f8b608d7f1c1c4938db90d7e248a6e1c707124e36e449187210d7e24a26dcc5870ba636d66708b1b0cee2e7e07e8ae184ba0e6235fc707124e215c48e823d0eda1184161843111c215964898bc51b790cc615c8707124e14e40e28857123a24a43908b85124608f4198825d04ce0e64470811f023220945af85c3000a0c141fd8b9f0ac90cc638389271b6a1afc489823d07321c1c49389290e422b840f68739080e2384195808d06621172570cdab12511afe11e8707124e36d41cc89290e422a5c48d8855122a0f946e1888b139a08f4383892712521c8454b8857123a07b40f38ae1006a06e441f827304ae1afc1fe841514161d3c04786c51b71370e390858f079a2d7c5be85c30bba172c0f3867d183a2a545cd819f090214ec2a1880f0da213143c289df027603ca6dac9290e422a5c15c8539038a246c42a891501fa047c08c88251b6a222c1248b8516be163c49185c30bba172c618823d000a307426283e5101e2e6c3c28cf3188a32d26e0c42d080136fe296860d0e2e15626dec4070e71021604283189b770bfc199433190ae24740f681e707320254049820f064a09cc19880b9107e0d8c0db8db98d6e30026dbc4790b1635126dac3cd11f2047c4454db38ea20d3c3a64db180ba060a186c42d061a0ff26d7c301066536b60dc83fe811308ec04481ec9b57170c5af4b0d81ce060a1aac04b08ce11841aa80d916192b8608a823915c136a63c788029b4f09cc13d889095c709bc5714c2b850e30aa6d2c1b90b81329e1f08077032530d638c8c3498df011c6374c8380ba3452620cc55190518ee235863a979f004c5e74bd782022f5a361c04f00a21a5235fc6bf09a21b0a4a7c469129d2e6e6208b9a986b310461a4b8b98c62e2a637cc6f194d1e666378798990714146414d13878e344a4bec3c712f931ee2838c7a88f70f1c23d4d0f8086343a6c1c4691b0535762b98d5c99e7141c6794bcb8a022f2a67fc50519fd26a638f89a89377011c4dd4c2d88da30b262cc71f18b1) (ReplayFast.packedGroup 6 0x11fc2a24e5f824620b272ec2751bf51cee2e5873a9cb72e8c5abc4db16ad396645282791059395e72b827504e209e440e4e57918609ec139881e9cab394c5b28399023e048c1de83bb07fe0ff40ab825909ae06fa729c153077930ae5d78c2b0e9d394672888be9c5338a42a64e4182123902728c1291121393e1ae89c0990332045604e4d914a230c48181190252207a725c7e7101d392667986e49c8f0d2c3444e458f1e206a721c51518f5346668c81829c83015c0c24e3f8fee120a71ec6b906120cd271dc47f0a9938e62e885150c9138de33486ae9c6b139433e4e338b2a2ccc44c4e3184ba19f2717c11502462082716ce2d15e9018603089ba9c5b1ff42494ccd8d9a33323cec7850f3938ae20487389c5303f41cc4d8f8b0e2a22283c24b0535141628385050ea531b66c783988af315e42478c6c9c4f18342bc8d3c9c3b0ff470e84029c071b347014e2599e632343a74e238ea61d443958cf29c4314b4298814c9c3f01cc01f4e1d841e06fa614c1231851386e0da8d2f002d15a6149868d139e12342b44e1985262e9a70bcaf9075528961398a249c0f09a47034e1598fe019a709c045008e0ea2244c037091107c60f884929c231c8464c8cf29c1f1dfc3d2810c9c1b11fc33e4ddf818e377a705c4810a8938261d583ad029226ea703c4810cf1381623c88e88e8f1c0c3a386889c071a2437b8c1e9b9b285c6e64dfd822a054c0cc4df79bfa156a524c48f149137a60258198949337dc5244de783fe156a6f2c6671809378e0ad8199032e035c44b4ddf8196191a548c49b1521377613782e506f20e0405c4dd784e209e400d4dcd8246006a5ffc27104f2211a524c5590df21bf43a88a490d152a6e5ff8a9a9b3f0ff41dd894d86b2367a236c46b08da253430685589b93123c4594d99808a01242af4c878096321a6c7c27b003535ee30685609acb047441e4bef882a0eea28cc2230a31200640087c88a07140c5f7486f808a012457a886e969f024c4234a8988f22d3c54447a18ee61e826a4c0a90416064c69dc02f0101335e089811d107510f6157843d0785277600a89dc8033375c488400f801e006466b4a0387ae346c1578a02940f0aa45034d318c5a1d8a692c6290ecd346e11f822f0171336e0ad8a2899af005c4274cd3832e06740ac8077017132b65968da4888f0f642234ca3855a1a5a223cd77088e22d211ac0790469321e03c80b8846b08d40ce4c858b1e336a42fc69b10be1a4a50ac76b142927f61ea89fd009e365a608c70f0e22264251dc76d14752e560078017003220ea5c9c017001e006400d4b5b802e00642384b5194de0792597c0170032003c41a49dd855a2772583c4870a9d2c0602680510ad9285668d8a14956b2a4c4cb414f8f4e053a52bc1ff030529261438a2d882a0ee2513c6490b6a1872056c0ad1b91240e056890286ab02b41aa4a23815a2c02505c0ad1af50b1605682c4840f02b41034a07815a34ea502c0ad1b1d27f60568d64938b02b46cc498f815a34c24c1c0ad19a525fe0568d24858702b4161497b815a295a4bbc0ad190925ce0568cd692e302b46514961815a3042007c0ad001d005e0568016928b02b45244933815a2ad21fdc0ad07f500660568018923b02b45ad491b815a2c1a48bc0ad140d111e0568446920b02b451648d1815a27f245ac0ad144d225e0568a0490d302b44e24865815a288a3f8c0ad141502e605680b88f83174c4d7450f83ca07b42de81c28a1b02541998b67007207b2284c64309c6191a27fc4750979135628e8c8689970f2c55c44b793b60ffa0f8c785100502d611b8a98815b2414056870712fd02b626a80ad130612dc39389d7116a1cdc05689830a1214342e185d312ee1db46ee40ad920a1d1439984ff0ee218d40568571016a36ac5ca40b58e8a1ccc27f87710486225c2c78e02815b02d41ed87450e6613fc3b886350e1a1c84384873712e2170c2f088b5047a2e5428780ad073203f408c81291a8a1fc423c853b12c2167c48d8bcf12f62474366866717222e9c1d08702815b02d405684cb04e209d413c81f10fe1143e05a83db015a132c08f8dfb1bda07b413c809889ff135427f89770a171c845c244ff89fe1424286823d1b56198227fc4d5098a22d226ac9710e122412269c0070f8209b205ac0b511a102de2478558816b02dc15c84ff09aa37e426980b513f6260c48e87130a16143c5d48b5089ab134c05a840289a724146e680b50572134c26a84cb12661c9c434840914b21cdc2e1870912e22e14432897691d704a404981ea90d324cc4db8dcc89ff24146e6870912e22cbc27f8983143a2d7c5c285c312ee02d46e682b909a6135426582851266102452c8865847a001408f81e689ff143428784370ecd0ac62f1873e816b3734158890509a6132c26a8a59016a1c2425b8971130613162f08b5e896f135426984cb10d10ac648284d509a6132c05a8bbf05620ae425b83c9123a10ac26244b78562047c26a84d3099602d45df81b510ca142c28784b709fe0f4c1cc825d1bd2293c1fe8de712f513fe26a84d3099602d45df8865096e23ac4c1813905620ae448e84ff1b9a1c84285850f07522e445c948eb89aa134c26580b510d32efc286850f08621d9a432c50d0a1e1c343898ddf130513fe20a84c5823e02dc05684c4896f0ac408f84d509a6)))) (q (q (q (ReplayFast.packedGroup 6 0x36f44794a918e12275c4c445138a2629f44cf83cf150e10540ad8a910b46126c7698b970add2a4643c83cf150e246c11f815b033601e45484b13822a2c4a78bcb51156e23ca54dc3d3002a054c54d83bc9a3f09e441a4cbf91e62d4613d827310690d963a283e507362d4446c83c906c92d460e28ded04ea06cc0ef81d90666117417f8cbe86cb0e6c0cf83e50e8a0c544bc895510ee2ebc1478b51113e08dc08f846708ba0d9465fc20f08912d4620d871907121c845d7828b148a326c1fb874f027a1aac17c8bc70faa32fc1ba80a486cb1c4c6f688d907921c8419e831512f221dc1c4841b175e29141fb874f050e0a2c60a82f10d8a1b241b282f9089e1f541cc80a504ba0dd468f82d28cab08f443c865503da25c44864655847a21e478c8655086a10ac48d84331266023423381e50a1e03e400a890d1bda0acc60c46559e3217dc2f68b2f047a21e458f865506f6243478b897116a13c661e7890c9e2f19541dc837f056609541cc890c9e2b08041d64f1387aa29da725c28303d12ade133880483e3156c2ac813f03e12aa639387368d1b338437c87230e4a1514602873f08fe392c2064579993211e4755405b8e220a4c2478579156e2b74346860f0dfe19bc3368dd5075e0d3c0a4805a89eb01f434e82ea891716fc5544037806e13d42454f1186da0dd43cd4acd82aa15b2289c4371d45016e56689df0f2e144c3bb805b095507fe233845f047e1fc20a6c3af075607fc0a64b3f967e12e2591c18701ea2c8a5adc487090a2d6a787c90f081222a2786c711121109f613e825510bd141e15f85069bef1c5c6fb4f0b8d9e0a443464f0986ea0b42677c72d19dd3c1e249814915e93c162ee85449a2b017c68a4f03842a158c0b24be7828a14b42ae88b1075e2ae41458293051e080c281849300ba34243fe48ff8712326c47f4a899b862a245f381011d613c0607b83fe9dff0dd41b689de9dfb1c8c39b4efb8fee205277cc3fd1d861d8277bccc3116d3a76306855e97572eac25e4dc18d8e3a72141c97f060237020a8c30f07f9002e005801502a20a0c08a81929deb15d42968ef30c2620244dc87ff0292124c2ae4ef38aea14b42b08559029207c2778c55b0ab2052c2814eef86e23afa5f7cd5b17220a1c5f74eed8e9a1d4c1a18c8c9bd301346f44eeb84120592774c407136d3b9e45d8875126608dc2334ee584aa0eea55bc711156d3b8e1e783ba94af07d452b4ee1828a264a76fc3010dbd2af655e8cd09dbb04a408c88209db70e242654eb18ba217142a18eb09db301442b788709acf359c1fe4c2d9b8630b42a34ed783d603440f34ed58b862c6a769c99d0e0e24325f6cbed10113b46484870713253b3e28886e4977b041c5de4e859d0a15ba766c56f06d6126a742ce850ad538ee2e88e3a9a171c7c6854ecb84c21dda764c38d1d8f0e2c4dc4ec5887e0eea619cd07186513fe02984fe9d871ad41ae86de9d8314bc2a34ebf84ce0b2a75ec8bf0bee2662645c1f519153aee0ff82030ac13ad668389c71d6a1c0a75cc711198927962df89e49d6f03f40948a6d10752e8e35a8ba29d6b1bc412883ae9c4b1c942e58e249d67177439f473b8e4a1cea758ca750cf13abe16381829d5b0a7c12d4eab991e29d433a4d899b12025470d4ea992062382753c90d092e2422647c5cb191d3a960088009109d3a8e1e98a86852f0eac1d68297052a2afa750c685075131663068c5881df03bc0bf4d0d917222ac68688bc9d3f276c2e04e9d8cda1a1a685c1451a1530ae38c8c2a9d370a1c6ad4da79b4e23d274cc4890a9d342e6858ab89d2f20b415688bc9d2b16d429985589677051457c8b3b07512c1e0928b0680c3016c0304e6384f2398a749c049008e1a2a748c0c105a53a3e3e588389d1b264c0ad88a09d1724ac3968c769d1311a423786789d0f0f445524d4187a2350257cc71915f22ae2742c59f093539d62bb8af50306018c02e8502935f16344d785dd1ce93a0e08a88189cbf397c1cc4e8183e6311437d83ac9c2f1b441478e169cd307f40fc8a4707591a6648686991201389629785b89c3311fc7344aa78e0e23e21f9c52d07e500f6267803c8ad31c742b445018a022a9a6dfc71d1c3115ce2b98dbe95931a745644e0989d613b43a143f38de60fca282c5051c49320638f8e08807b02a401e4b658e4232022b4c3c90ad12a9e0218aa68af31c6c2bc4915857224524b9cb6512e5380e38a8e02999b1c546664a7588de29d26a4c2131a912cf638d8b3c9cff0f345ee4da19206368217ac72f05e9001615c80049cab0f4c72a4ddd80263772564c5a315912ea638a8ba89ca70f4c72945038092140a6c3c71b1b0d37f61e98dfc99b70f5c66d4ca7847e329a6b2c11f1ac938ce31a8e329bf30f746fd448989ea12221acc3591bf1152e37e854a9cfb01340b080b89cf7271c1d64e79824604544484e5d87be3972640c7290e561be46404c0d981a060a73bc1b716c539d62c684791a8a19d4080810914e939ce33a8cb70cd6375440387c5053539c63e28e71075939160338e450a3d300635d8c009ce30ea41c5829a995309a43be4c4d99523132728c8bf02323942737c24f053539b6234846f0ce939ae03182d0954f01740318aa6847308e408f819c9cd3350c2a54e6780ee06726b2c1131ac9399612e8a4e9cc709c44484e618bbe) (ReplayFast.packedGroup 6 0xade289892504720f2c38982b7117a064420a84c301fa0e6412e8b1706822df41d543418b1e1514261810906821d6e5af899e868311e423f83cb0e260d9420a897912aa21e42188905127602ec1c48c9b07da0eb455f8b85068231ba261c3cb0b1e1c4c5e9841510f229b42a3854d13221c04297847f08f212041d683ab12d204e414384c311b22d7c4cf843b120a288c5fe807b0eb63b3417644c387961c4c20a8701075625e44aa887705163c8215bc2390b1e144c4928191082a25e42f08107056e236426180bb18590ade11c81070bc2163c289892507961c4c0c884150986151c2a6870108f20eac4b4828700f627cc4ff88f28473064444f87091da6262415b8365047222f44a683650486119c261838311e619662058738898721e43f889d7127508e60c88ed306ca0adc3848989113e08dc08f8df908ce2e144cb823911b20b745fe88d103250d963938721127610c44cf4239856e227c11b846706ce37e412e87091312144c49283c9151e25a42d582d300a608e215bc7091312227c0c88879056e265c1b2893b0fe2130c45e811f1bf2097454789690b5608d2261cb7f13110d9644f8ed3056e265c3b6899f032211442298513124a28745af8409080e170c45e88f3023e0d940f342b783221c244c48ed3056e267c2188658856f18d43838b488323130c43c89d1056e116c50288bd0e1226245118233132e17540c8889f0b12041c58d8ed2856f1c244c489d110f220d44bf8869117a265c2ea82b713a2144c2618ded164621e441a897f117a1c244c48869132e17540c8889f0b12041c10b89250796303c0c28d8d0c86014c4b4860506d6286241ac45f03221c244c489d1015602cc41a8399153a23cc5b588bd048e2dfe3b7876d133a13144cf4b6b838a07846dd81b2953b20d41cc80fd0322227c384898913a22a7411e89970b1e2de476948358322130c384898913a209d413c827111e620d454e823d16ea265c769893b0e4e101c5bf4a9d816602ac45e82470ede1db44ce899f141b102c50e419189861c244c489d10a2621e411b82431a3622f44cb837d0baa064415bc8f313fe3b4a0c8c23f046e09d46f681230322283415b89f28987274443c8b6b11e6130c44f82370486346c45e89971da628d4568893a89872dac47987091312274443c84c3117a25fc11e8ed3146a265c32ccca51275130e384898911b2144c49283c70b1e370c4e8821712f22554083818518a605fc5418053028a2ee44b48991197e2a2c165847506ce117c54e89970b3e19642614cbf820e163c28989251b86085c4bc895510f209845ed833d10d21c1c4cb899d0baa2c6a5b5c8d90e1226244e882170a2624944bc895510f22dac44f8cbf132e21a411e833d117a041c133858f1516120454a8bda997f2364133870913121c1c4ce8bcf8ba6372a5b5c9d1046e22f412189970e0e28044ce4ac58e4e101c39e49d18e12262422e8707133a27442f089d712760ff41ff88791d8627fc5af88f3133e24cc108876693a3118422e8707133a22f44c48879158a265c3b6899f0e422dac46c837f144623cc39c840713a224ea5b5c989158a22f41b3897912aa21dc50e8b5f0b8617742e583b1152a305c37689b909921dd407287e510222dac49d8005080e32fc6fc4b6b85720f941fe840d06a20c541338a8f070e2d4605d851e958b22f44bc895510f2174c2c38b850e4e24ec1ff81b114461a3446c4ab38436190a54dc5d515651956240877c8a27195449d842b0a260f3c1428a9b158a0a841de8d5702a6347c72a4ac58caa24ec1e78d969537195449d842b079e367a32ac6551da529f62338461086a288a32aca7d0ca92a462f08a6c94fb1c9c53e8a911e362362548ca7d0e4e0ae41e6889f0e72101c4798a9b16a129f673e8a7d152222f253ec5131bf2227c1e68bcf11b119562898655158a265c73e8b6b11b21c245e789891bf229f2562c51313220f3c3848399131203f45624e7d95223c8a608c70913112dae2898c110e4e0f3c43c8b6b133e30dc73e8ee3077a0a1c155813910d2144c4c883cf12aa21dc22e870906ce262464c8c1705a21bb42b080c516a539f62898c111322255443c8877082a246c56d874f0176184c30b87091c2226225b5c3cf10f210dc3b68ee3055621a423046558e4e1ce4203840911e622f45a88709023219544c4894d970a265a289c3cf1da6144c5bd894d1dca2d4441a88f304f223646cf893b080e3c5a4a6c3cf0a260ef47718ed316d623644a68f2705560ff473e893b1e4a22f411d897311e6101c55b4f259da6144c7718b6b129a3c92793cb6b0a263b8c4a68ed31e463c9678e83fd12753c8e1e781b307313c763938e2a96d70f3c2898b7b1dc63b4c383887914ee0a9441a8acf036604a40198f1d14bb2dac5118a7716f60a141fe8b57037e0c442678a5c9e3b2a4449d4513879e3c74289839894fb275c45e45138a2610ac49d8a911da5144e43c84350a2623645118f1d12360f3c0d982a105ce0b9403d869e8a273c747698437133e10ac49d872714fa21e448d84150a26227c38489890b1e0f3c4bc895510ee370c56d89d7193222f41cc823b01fa06cc0028c510492170c5e98f219dfa26e278eced3086e267c215893b10f2246c289870913123c7446c89d7117a08ec78fcdab00093c76769842b12761c9c78dc2751e33)) (q (ReplayFast.packedGroup 6 0x1a9422a899f0ed62674346851d0a2a22f40fd88f30f722f2c64d886883f70dc437786e70ef21b5455f8833106220e473d897d100e1e1c64581fb01da1c942e3860b0b7122f6289892503221c4c1e280cd07b623642278a71051e0db449d83fd06123afc479468d8a2624940c88713078a03341ed88d9089e2edc47987b90d1a29c4434cb1f12751ee60668455133e1dac4ce8341132e1d6e39285c70e6d1a360c883db11b2033422a899f0ed626741ee889f0682265c2ca86a512f2255443b84c38dca1bb436a8375106220e440387870bae08743244455940a3b4a1d2c3710ef10d962108e16861f00bc07141b38e5a278a066c19107ba0d04383899d019a265c44f8595117a2b4449d89c903661a344cf41b3932e22f42ed8b5e819b1d6c28989250e261c1c4ce83a503662cbc26187b91b5a267c20a8adb0c0a36942f780cc836706cc1d28513124a1c4c1a089970e0e26744aa887910ee1a94186897f08c610541b284310fe2267c05d8adb0c1218444348c3483671d6c1d281c50e0e26740c883db08aa112c6d683fd165e0c241a8830f070e06cc4a680d303da36ac4cf43a58eb6144c49281910e260f141ee889f0682265c2ca8707133a0f6c46c897912aa21e443b893b0e4e326c5388dbd11e600944cf83a512d2118c1b3893312de1a944c48d31132126260a28c830f0e20e436a8c070dd6140c56e8bca92df2cbc5fa862b0ec925a61d2887712aa25e4289892503220f141ee889f07b623641a089970e0e267449d8025133e1c4c2ca8c9b0eb621e410b897f12de26440a2896892df25bc3b18629165d0e9643b895512f2144c4928191078a0f7444f83db11b20d044cb8707133a24ec012899f0e4e36f447983a510f224141ca841c804b1c4c2ca802510d3175c5af475b90d21c1c4ce894d12761d6c3938f188eb71d6c434894d09a20e940c880951312112c21c89c093130e94268875b012a28ec43489890ec928ee7618bf5066d26264c48191078a144c492871307b623641ee889f0682265c2ca8707133a1d6c434894d127629c464d83a512aa21e443b86050c5a24cc2318a73042e097432186470b8e30745e5498983220f1428989250e260f7444f8341132e1654267875b10d2253449d8c9b09a20f6c4c8814512d2085c2318bf50eca181431788b1016602a44c48387025a17ec53d494d88623be2434c707133a28144cf40cd90d22622012c721193629c420d8a45175e2b6c3a7813d051618243648cf313722f2c77f822517be017401280cc90d30d044a6475b83220f7444f8341132e1654383899d117a176c56889c912761d6c346c60516aa10c47618764874b06441ee889f0682265c2ca8707133a0e942688a05133e21a439b873f0e4e0d9449d8b550d1a22f44e4840b0c0a23cc76f87648d1b25e44ce8341132e06441ee889f0b2a21a439b89550e4e0f6c46c81c50e121a344c44869868221a44cb4a058682265c39089d1970a30421d2c707133a0d044cb83a510d21cdc5af836516b2267a1d2cb2f0e0e26741a08997074a21a62e98c108f7306e44fd44c38e4e0d946d6893a874b1c1c4ce873716be1c9c1b2899f12760ffc2df876286833b4c0c883dd113e130c4348191078a144c49283db11b218d41ee889f12f2255443b89d10f7204f40a289910e120d044c48c99140a39041d284151476267c2108a951d56376439b43a590d222f4289892503220f7444f87b9028a264438483db11b208f41a083a5153b273400243a58a2624940c883dd113e05144c881390e260e944cf8b971d092816289892503220f7444f83c507b623644bc887702e2281466e87b6940b06441ed8c9311b11ee64e8886903220f14289892507b6236431a897910ee28144b487b907520a3c66a49698a2624940c8871307b623641ee889f078a255443b817f0306018c02e801f12d22bd460847b993a221a40c883c50a26249438983db11b218d44bc895510ee08a654e83af19aa027c1b6822918fe271c3dc4a9d86963352502c9d110d206441e28513124a1c4c1ed88d90c6a0f7444f897912aa21dc4c887091312281454e83af069633540bf81831c82017408089ba953b18d44bc895510ee0e841c4893b074a267c2108d0f05a2060c06387b6940b18d44bc895510ee0eb41d4828f1a1e33540c149d183220f1428989250e260f6c46c83dd113e25e44aa88771936050449d89d113221c241a083a5131232644cf8423188a2b6c3a783ad196a390430a86c91d8d07de0a0817f191607dc4d449d18a2624940c883dd113e05041e283db11b21c244c488b11d7607dc26583a903060afc5be486983220f7444f886913222ef4608421f843e36c24b4c4930a061ff41478d0290d30d0439b85e1182120d628081848a7b050410c817e8987163c60843a5886228ea1a0c72106ca28ec4cf42b788122bb20c8c1911da508e667981788323304411c858f0a2624940c882b7068214f429d8d448683172c2ee83cb0b1e1c4c1b2841512f2255443b83410e060eb43358669027a26e424081090a910d061e5858f0e26174c2e583410bba0d9420a897912aa21e443b838b071a0e941c48c3312761f1421887f1133e02ec3a78a47069a0a6c3cb8dc31d5607dc2a1817e8683163c1e58713082a255443b83a90756050409e814507160e24619893b104e10c430c8a47133d) (ReplayFast.packedGroup 6 0x2644383887d009e20843b6865f0cc216c425a849f07420c9a027c0090022004c2d9882d10ae2704752870710fa22c4296885d10ce010430989af05d6002400880130b6620b442b89c11d4a0f2c0a289910e0e21f43908c991162184c29688750e2615741938229009d0e8642b88b10b6a18140a2852d0026002400885dd009e20843b686610a221b9436286c30eca024420a8ea0809f215c0a280b100a2013c42e88670e8a1c8426e8af9074221e424986950ffa1b8435288068453215c45885b50c0a00240088013105a08f4431852d028a157431a885d10ce0104356876f0eda21f444085dd0e42185c26e8af908420e8443c869d109608a473a43a1939e0e84341870289bb217443386c90d9a2fb2193c2eb1322215c0098009002216cc41689c11d4a22c4302823d10c6154475b81ed064e1ab43b7876d10fa2d7c44044bd8fc61032193c85700260024008882d13823a941e58b2108ea29b4084887517a6218c458860505d608f429c8713014e014402584bd097e148432b80991432212c0028da509ba0c9c421887c9323170c590847910ae1c4c43a82eb0b66004c0048011105a270475283cb0b862f4c2fc887d14da04242a88eb71086212c6f88dca9087215c42e804117ce1bfc1c58389148630143f7c77d13a116ce3f785b310851fbe5de899c8b670bac025804d04860f740c989eb01fa349c43142eb90a6004c00480110036264442389e30baa0bac3f785b301fa29b443885a3151a218a2d9c0130012004400d887505d60f744cf8991108e278c2ea804b10ce010402681930732085c12e86490c86138430284811db229b430381030b65267e4cf8013002200244c888470036278c2ea887515f6004c00880091322211c4f1801b10ea219c0208c9913e2040c0858eaa93c700240088013105a0bac4e0c2370096004c02688531aca0f740c9434b8596030c16742eb85d6004c0048011140a21c43f7801b0696166c423885313821c1c4f1887c8697214c1a587ee85d7214c00980090022006c7528a3b108e0bac502804d0e0e21f468886051db128ee17580090022004c00d8a0510e21fbc2cd886310ea01440268abc9423018c5c745b394ea19da175c7ef10a60bac1a5c7090b650bae42980131d4a0d2c0b8816d10ae04f40048011003608741128a0510e21c4c43a83cb0fde2174433859b108e0bac4258a111b8609844dd847b157e0d0c1684a1190ae217443382cf1b862ee2175c04f00960f6c17582e505da1a74732809085d7012c02783db10ea306c433804106ce2844175825d151619dc37684e1090229d2508c85d00821a743cc80908697004c75288570e260f2c3f783ad075e0d2c4c885b28697004c004801100363a9450288710fde166c423899f044a219c10e804106961e5c42b88750796013c025885d0026002400885d317a628445c0840710a620744f9884b051626ec68383e89423174c10e8867044a01041a58b5f166d28163f78551132216ba400c49310020a6a4f7c2251a31265e527802b0ce91fbe3f78b0110e11fbe42980a7016202bc3f789798e1227ba3f7c01312f23a944cb800900221fbc00d49d18fc210323f7c85707961fbc42988b10c1a1c1c43e860f0c0a14b40a287bb13a22ae44f1c6fb0e6d2746009800900222084429870710fa040408488570e260f2c05880af014e21744338041082a27445758b370696359c1d783150dfe0e2c33b8c6709a52746084885710ba219c02084170e4e3ad43cb499780260024008801b016202bc05389971383174c4cfc853133b1c1c43e499793de2646384885293130f2c0a08c1292f3214c0098011001225e4423801b009601341ee819b1bd2085c11b80fd105a175443a8051009a29b45a1864290eb15c402880130012013400888750ada284243ac57110ea25e6429812707ba37a243ac0130012004442385870b16163c43a886310862ce41ee885292df10545c8485790a6215c1e78d7692d303dc245495586aa065a4a6c3e103fe11841c287f092773a3c36a49258ec21d8c4928ae707f9249600a89e507fd243629d87028123024448648f380fa056c22a8a091a35236648e8a3d1a3522f606084aa913f1c94404487788560ff2434c51d06ea1bb2419cc9b17be29c45d98a648f730dfc50745198a2e34cc713860d0bb2191c28c821b19e63bb4375478f8eb633d450e873f0bae201c657418f9a36063c504468d80fa0f8417745138baa2aca261ccf31dda1b9a22ac5a315fd07660ec8282889f119c23083830fe10d062158f1283f70f840ff419192fe0a0c18081db066d03363c7883881233b4c066819107ba227c1a089970b2a0f141ed88d90a262494389897912aa21dc39987710e8a024447989d1176e145428e83710ef21b9c37d872308f60d3c0fd40918682265c3ad844f03220d044cb83c507b6236428989250e2625e44aa887701220a3c1b68c7f0dda1b9c28a834f1d920eaa048c44f019a0d040c887330ee21d141ee889f132e16541ed88d912f2255443b84550122144426144559796130a227c341132e1c8c4e8409188aa0644066845908ae113c1ee889f0682265c2ca8513124a1c4c1e2887903de338c64d805312760ff44fd8b71060202e40718091011606f459744558322033422783dd113e0d044cb85950a26249438983db11b20f144bc895510ee))) (q (q (ReplayFast.packedGroup 6 0xe3e4788999071e242c57989fe871f259c4858cc912162bb448588f112ae22744a888730b1e0e6456783c5079e235c49183710e26272c133899f05962df41438be70dce0e3c362832692cf242c00a8acd12ce2cbc46b8dd70e12261c56780fd1b6d2cbe4788957113a0dc4590c2671cfd2b364858015133223c44ab889d1642375c12b88d7156e0f34203893916aa2b344cd4b219642235c47883711216255c44e83cd133225d44a886e70e12261c13385e51bca2b0c6e58cbd0daa172c617883096432c8445d8b3b0936199c4858249133223c44ab889d12ea25444398a4f167209ac18b84070dda1b9c38489390cea138436686c7130e2b3c4cd858f01fa27ec00989fd033e2cbc4dc4b3b96722c8445d890b11e22664203893907b612bc3f883ff061606c405c4b399332242c1248957113a25d44a88873143a1ce44cd86f70e4e1c8c39289390cea19dc39f8709005613944c389b913f60d040cf8b2f97ae248a591c7390dee19d433b873f0562252c01585e11c7d2c860e288f11332102c485899912ae23c455b88d71603003400a8acf0e1204c24abc90b12ae2664580873911761bdc6e78df8963308fc7334b0f81f2065a580c9990e7e2bce2f08aed8e12261a4abc957121623c44cc8733080e102c49c88bb086208dc6fc811f07ba2d543848b7508ba0d4412b83111bae26b41c38af30111255e48588f113321ccc4ab8b01117608dc6fc811f1bae1c245768407127206d46328af303cd2bb65768998960323c44cc840b15db28744cd469d89361a724abc90b12ae248c46b83c9133623c4566c7091586261a4abc90b07a62664566815302ae255c57687270e4224e44cd842b1d8a396c43b4aeb9bae2baa57fc23f0cad2bb6478899912ae196445d495792162b340ad815707a623c44cc8733046e37e44ab8ee91271255e215895708c23b943178d670ee12b3648583d311e226645668407145224e2566c90b11e22bb43338acd15fa301446b4afd87a6329c48d83bc959b242c4cc811f024e22ec566898695db242c478899910c62bae55b88d695af0f8456b4ae387f624cc19081b113d52b362f0873e95930d5c1c34ac384ce19f423f83710dda099c43989510e1a2a3c16582d3180a19f454a8d210dee1204637851f188a20543c6877d196a019a55ec49715992ad6384807d1682261a559c59b0b652666485870713312a964e7845c94fb2ebc522829b027a317a0dec1bd07fd29ee3f883fe94bb0aa41dc4a5393062582521c287077528fe18b86e694770f8422883c1139d2206366848f19d22202516c51b1765288e22e83ff0362273a50fc3d910b928662888bb6834b0ab40d28b0f0775285623083530412037405c4a13889e07fc117893286170c2c7564a0b870a2bf2503c2cf062e0b42502c015060a240c70e4a038fe202e4466845c8013002453e494d80122532479c00911e5236600488d8831f00240c741d980120762227c009089d07ee00481fa832300240c849f7801229724f5c0091c950a0e004828293c700245ad41ff801207fa4eec0091429212e004884a93b3002468d49d18012334a36fc0090dbd02b600480ac939f002451149c58012282a162c0090589081e0048206938300244e2498f8012263a4c1c009130525fe004897e8587002416146578012195a4b8c00912e125860048960837b00240de4933801224ca238c00908e1135e00484d69367002450944d9801213621fdc00907f5133600484cc923b002448e491b8012246a48bc009122d24160048904916b002445a49af8012294a432c00910c91fc600487f08173002405c49ad801226b24cfc267151d26762488c7483bb370c0098bd3137100f600484eb09ee024c0d881dd1266143419d89b3060200f405c499192263aa4455497b8c22311432149798b36159a44ac3710dcd220624786cd167a04e45168ccc809b174c58c804c8cff19fc5fa427d8cfe3b0a048c27d012113d627a809090fb19fc60148798cfe343243acc2b012121c659d809090cf362c04848639a82024242fce8701212176552809090af19fc6cf443d887a0242429cd510121212e50380909087277404847c18cfe2ad236fca0301211b7665180908db32b2404846d790be02420c5c18b01211b0e4fb80908d5b28fc04846a18cfe371234fcae301211a764ec80908d37355404846979a5a024234acac301211a4e5fc80908d23337c048468f912a024232bc97b0121057e0af8090871f0e3c04841a5834a02422d9ca1f01210abe1578090854f0a9c04845858d1e0242151c2a301210ab61568090892f125c04845298dba024226ec6d70121127636c809085530aa4048449b8d3a024215ac67f05690ace33f82b2874319fc36f43278d360242175c6930121074634b809081631a4404840af8cfe1272053c67f0d41014633f869e809f19fc24d404d8b0a1f02025c4310ec10106231846106fe0f8a009c5cb1d81002642980a7016202bc0048978802307440c14009809e21c4175887510ce0104009804b1d4a0c9c080810900121c1c580887d0b3e1c842bc8862801321c402880130012013400888210c4615ba193c2eb009e21c4580859f1b6e218a025c04b009a168412183dd033508a62778528809f14b42a8853905d621d442b87130026002400885b3105a08f44e08ea507960514458855d0c0a) (ReplayFast.packedGroup 6 0x1494122801a92a30f4413882a114ee360448d89cf00f60b924a2c49712f124e632f80df0cb5248e2fa8742921709e40918ace91ff1c343a648f38b56090c32944c398c6130a46bc3c717cd22ee1e388fe913f1c7c77942978e3a0a5a38ac7151491220638a8880913b1c7c778487583ea3a021b2c71906c921ce38c8e68831b0f840c640b78e3602da38bc7171d391f062c98d148f73082c67d477b87c22c623b8c5a315791dbe11f8a0a8edb1c6467741b38e3206ca3b4c3d711e500261ea80088ccb17bc6d246638156276231ac5a9160d16b631a85ac8b5f18d42d742478c6a091a300c6350c0117fe31a85fe8a5718d429545278c6a149a318c6350c6118be31a862e8037198c00d465d8cba006a330c6610035197e32f801a8cb7196c00d46538cca006a120c24100350916122801a845b08b400d42318462006a119c2330035187e30f801a8bdb17b400d45eb8bd6006a2f4c5e90035090e121801a8b33166400d45a18b42006a2cfc59f003516ae2d5801a8a4b149400d464f8c9e006a326c64d00351896312801a8ca3194400d46278c4e006a310c6210035188e311801a8bef17dc00d45f58bea006a290c521003517ce2f9801a8bf317e400d464b8c96006a2d3c653003516962d3801a87d71da400d438f8eda006a11ec23d00350bde3b7801a856f169400d41bd892e07420c3c5971995034620d88748037006c384890a80370adc49c81871336261c06888d7071e26644ba895110e610c45b882f7117617841f5801b037a03944a284df152a0ec477e87370efa227a1f5c999130e0bdc45d85e1071e242c13d83eb0dea2ccc58d46f587ba30a21f5c0fd020e0e641ee889c85ef0adc49c818713360e3c2188b7116ea006c04983eb07f60c0417b841d017206c44fd42f7856e24e41c78187133610c45b88b750036024c1f583fb06020c242bc89990e660c8c17b8b2d16610fee1fd83328af308ac4bf89331b5d0fae15b8939030e266c1c7843116e22dd400d827b12150e0618f83fa85ef0e3c04981ed13d600b40d881b901722ddc5c9418792160e3c15b83eb070226643908987030e034446b8c990e1a0c544ba8951079e248c1b2873916be2a5420685cb0fc61f4c3c082f70d9238da1f5c999098a261a1c0c999130e1d143998771056e24e41c78381098a22ea1c0c44f045625fc499842d08bd0ade4cc8987071e1ccc15b8381113a1dc448583dd1852275c45d8ee7046e37e408f846104e6084c10780fb00350e060b58987056e266c4cc873307ca034446b838f12ea2544439890b0b1e1dc44eb88bb07022d7c49185c3079e260c00242b792160adc4cc8727130e034446b8c990e1e25d44a888730cce0ec439c87c1152a1cdc5ce867507e6172c381894f07d61b1c35742b781a2235c4cc8727130e0e3c4ba895110e632644eb88bb056e0f746148dfb04ba09cc60e801b0762039454a86f50e6d0ade4cc898701a2235c15b892312ea2544439889d16660e063938c9907ca0ec454a87370b86001410b8a9f0202150c75542b7871e2664393843712ae3b8c1578739081222ec664873712fe170c4b881ec845f390454181010af107762a386fd0026153477e847903ba201c14687fd1981061e1e280d111ae0e3c4cc8733079a0f2444e890b1246061c499822f02ae10d45108b5c830f0e3c4cc8733141e08fc4ec891b08be394c3b88cab1dc6061c1558c6c81a30e3c4cc873301a20f1415b88bb070222741e5890b124609d41cc8acd06fe07843dc4381856e2b0c45d437987020de405c418d93b20a940c68a08856f0adc3bd838f1332242c6f680fd024e31ac4c342b781a2227415b83cb12450ade0e280d1078a0e3c4cc890b04ea37b43848b01130e178455a802d003603d415b4ab593320e3c068890b078a1c244c385e104ea07145808ded0e6627cc4d182b7945232ac49c82b71335268e152837f01ea0edc098845d1bde00cc775833313ee33aa3bdc90b0ef62ccc576477b81a20e3c2b883c513321ccc55a877b12460dfc6f689f302460454143801b053e096415189d908ba119c0cd84150ee204e45aa8939071235e23bdcab50ae203441e28dfd0e12268c0ad8dcd1bc503464cc877b1176034449c89d715da242a4dfc37f137d03461c7837f13321ccc48583db16960e3c1bf890b07b609d451a8a03015226643bd88bb0e12261c2f08ded0e66034419d833306122d7c4cd89fb01ee06fc26786bc95d7125c0b1477b871e07143bd89391206242c566c38f199237b23bdc9990e4e2b0c44e838f038a0dfc4a88873121609d46f683db01fa04b466489870492163c0f0845d082a2b34178825913e6014c0c28181002607cc09c8a1712460e2409e83f70ef612046a24acd871e0dfc1ed82751bda071466481e108ba0ccc12d808d050e0a844828923175e266a0f0c97f03c236ea561c38f1cba242a432ced710ca079a4eac0890171259e4be82d100ba1e0a4abc2ad19610e3e485838f15d923c627084831df6147a1c7c38f1332242c4788967080e102c49c88bb13aa255c46b49d593321ccc6eb83db015a06d44fd877092af2664478838f12ae22744ea825d12ea25441e683711bca2b0c39b86e70b9632f42f28cb293ab0974534496792ae2274485858f071e266447889670df21c9c39089d51272266c45d89fb036a2baa4b3c7391331)) (q (ReplayFast.packedGroup 6 0xc0a34bc02511da21ac252c4a509fb0f244e584ef86e2099c17f86ed0dce0b4c65e85e50cfa145c28a80230daa120c3fc8836894b0f241b8826705fe0d9437682d3180a19f428b85150a3a008c37b84830fea2c6206ec337126a009421583cf1ac211843dc80dd139e0e1c1a983ba872710ec48289cf048a119a1aec91b048a002219bc02511da3ba44f4430387b6117c2308233139d0bfe133837105a619f43768d210046129447841e1893202c20dbc4f10c05035e11982451266241422f40258e0e262c06b89350e4e078439c8409116e0094469827507b626fc1bf8bfd066a082c233402581ae24d4383898b0e4e1ce420488b712b6247c38987370b860784277886b12920f2453884fd0d2e08f411b875b0bae226464d81b7138a00944c641b7916e08dc44c823d12fe256c48f844d05fe0cec19b827b04e60e4c181884703d606dc4a142ff81ae24d41c488b710d62524041809318921e6c4ef87b312ee0cd4178835d05fe211c07281ab19da1d844c6497784ba307234bc46707ba001227ec37b12fe00146fc832b122d13be383898b01ae24d4393869709fa13ac277851103c21c1c4c584df09a2133c06b893510d625244ad891f0e26245c44c83cb19361bb41b38a7312ee097413a8cc311a607b460e823d0eb62d0248bc11f14fd13f60f087071316035c52988b7012a24d439387370b8613f448b84751c6229cc1bd837f12fe00144694a538e0e262c06b835b9e3a24d2105c20b06b50cb6727833683c327a40f0832d11320f7416189d908720dec22f432d81ae24d4393832d0d2f38ac45b432d82d6078406b893512b6247c38983cb19360cb416189c5045624ca196c0d7126a1c9c39b85c312b6247c0f0886b12920f6c469800512fe08f43ad85d70d2e36fc3cc86c71681078606b893510d625244c68a53081222dc4ad891f065a22641e58baf16be0a1c2e18b4f03c20f6c4698005004a08f20f0c3991986096c0f0832308cd2d3e1e5876d0d9206cc2da886b1292097413a8e3511a60094405432d87ba37e411b832d08cd294e50e898c9427133c26d86bc92b70f3c52944e3892e2c2a06bc4e301ae22da271c94709c622624a3c3dd1425035e4f4895b131a36ac06b44e38a02247c1e584e28a0310ac5a744e392b626344f4894710d625245af8a1d0b86178c2ed85cf03a607542718415137e234c5a7891f08460d945c585110a02196c2b88184969f0f3c227845f0f7224ca271c95b131a1c344f48a1d16be07542e785db0bc61c84435894915b61d3c36886c90f0220ac27189bf11a62d3c6798b9703de247c49983cf1ac12d3e04e8c530b061862271c9e912b62634217842b1266247c10384e307b6234a4adc94708621d8a4a3c94713d2256c1ff49c98466091405c495b928e27ec4c6842b123e1c6420a860515b626324a3c60513d2251c4c6895b0e421054215891f0e321d424a3c9470095256e10885bf0c622dcc05c8933048a118a4a3c75d07fe0844302875713d224cc5aa8b29060227644bf80b9113222dc1228e331391245e08f809514fd23ae1498063142239ac5da826506d20dbc5244865847a118a1adc35b017113ce3118762840f113c22f82450fe1035e4818cc310ca2d3c6c4884704f623ac04981b1128e081c19d833309e60c044ad80d70171081e48b8b73040d251e4a18947163e245c1994b4f9206079c0f681b5169d138e39087190e9e1b2456d836510d625245af85b509c62e5c5d8c0bb0fe1138e27284e31c6a19d437682bb1ba92e5e54a89df101208041d686ff071a32a433b4b938b062612432c1b910c92e3e0ad83d70486066c543c07912362a1a5c0c12716ff0f740cb4b7789062dae3fb8808936326c40344b65860e1ae419a4b5d8fea120a5adc6b918012d663be878296a71b140584b4b81821eda117cc63045d077663181dc92cf318c4b34b2398c62c8a28ccc630a311e3e631878e804b318c012405b98c6016a5a4cc631de92d0e6318f109683318c77f48bb98c622ea544cc631511179e63185e6967b318c7584b3b98c63aaa4dccc6313710a5e63182969673318c739406198c6018259bcc6316c92cce6318c8c94eb318c53a4b3198c632023f6cc630fd9089e631822687e7318c1f94b2f98c6343a3eccc630fb12cb66318d829633318c6af4b0798c632e24ddcc6313752bce6318b3693c3318c4f04aed98c62f923cfcc630f3d2b366318bf08f6f318c3db447b98c611ea561cc631929277e63189de929f318c4a7480b98c6202a55fcc63185d2af66318c3a8993318c264477598c61dd23c0cc630f01201e6318806901f318c407478798c61e1a3cdcc630f351e5e6318796814b318c052479598c61e5255acc631771202663188088f07318c3c14a9f98c62f6a541cc63178529366318be29297318c4a54a4998c62afa4e9cc6313a509561eb83bf16d210cc12a42b3975e291439a828b1499095612a82b292470bdc4914a2198aa14b44118b52941f091448d4a0b85ee1d0a059c0b31761282629284ba933302343f841e192fe0dec0f042c592060b1422e84351236023419983070d7a133c27b89989337116c0f04999838607a24c3c5390b1e3b5400246838e26163c29681450e06157434183ae930718746318829104e1ffc40384911b8125e6383892692eb167c03e8243033611940ac89ce92af) (q (ReplayFast.packedGroup 6 0x214447e83c50c1a158439a814b11f636747138e230baa02ec45487f1046e288a2b9c4e50af6027447e860d093e28cc39587290ae6124c3fe8c61100d139604e84e514661bdc390870712d611e433a44e5813a000c38384e50f2b0f2446d87898e423572272c09d0c1a126c2b98753091a2d4a04ec745013a1c2438380bf9706009204ec60d0e26241c3828adb121d018603e85a90339000e62c860d0af615443898e1308da26a45198753148e052c0a486f90e561ca41d58559069a1a145e5863f013a1e54052889d16661e243e484e5095a018403280030535027630687131c261d4c52383ab069a027205ec0bd017e191a4ccc0c90c7d027604e857b0aa211b451988630e561ca45e586ec931f145c69e8cf309ca12b2481c22719a1218e3068dde8dd3290c6ad435d87aa0bdc004835d031308cc4e7845e806722946f68709031200cc07a86e8831337b413a83db16020a8450b818902ae3772019c3db0e0e37b413a882d024600ca374c3db077e218c65582871ab62302019c37f005a00cc6f782e506660a944d186b314520c4a2bcc3e50009152e06b82c28a1b05fc5a5818083ef2114457814503ee05fc0c080c10f6e33cc210874e89a31c8456d874f075a1b241008781177510762ee85cb0e32106c2c783cb0996326c56d876d18ae1b241fdc78110550cc647c833111550e063ba878886830f541548d96864b1b543744321828a05043c18a490ffe2672162c9c71cf60eac09e828b0eed06ee53d81bb01710a0e08584810a96381a13dcefd152a1cdc37b86751c0e11fc4dc41e393b206720edcce3137507661fe8403085e296a0c8c9030322134426d83091c36208404981e307f506460c88ae303b6076413d8cf1037227ac0468a7a84f7240c04a81e9036a06c441080390a1a00b419d830109da038c05c41db8322240c6d0828303b606d42bc882103c709ec488419187020a0c0c884f719e216ec0f18cad133207920f1c3810506078c162419187020a0c0c8841d0fe2263c2008321058906461a0838108020c940c843818372270467841918702064416249c1920606d401e8820931f240c19d809316ea2082147c28f079a0db416543f984d22f621e8c589078e1c4c6e183f9059609846ed877d07a21ad43c1898f183605bc63383a8931f1bb472186e687f30f1c38983d10d6a16246e1836d058e30741fc898f183638ec4c48b40931f16241e3816f02ea2cf41d783a90c86080c59743d1878e1ad42c48dc319c60f44168826106da208e5248d090f2d1ad602e8f0887f314c408088231836262455e43d199c60b4c167836d06ea0a2c5248d0513750d0648187f1011a10b44bf842f12660b141fc81b5037220842868cf0858b240c0f28edd1221066605683d103321c1c4c789fd134224fc1a083991dba046453b845108a60b1435a4341815a06644fe893f0e0e268413a86b483331c1c4d089c1015a0f442158199050a0d041dd82a51452355c07c8d69104227dc0198398938324fc6a589b69337246c58889c0815b02b444bc7091319096653a8674815b0664451858f112e096438389a11336066445183db01fa150c0838ded118223dc0568ac5127d266e1ed8afd16f2230411e80ad08ce24fc1bf86b59dd223da12ccb73033224a444b847912da2a5c57e88c1133623dc774893f172e096412e8d69072e293c24d86b4972f273c1c281b114f51ad60da8b7518ca100c07d842f0d6a1a540b3425987b60e6407e8edd1636174c11e845d06be3ba449f8a0300f6149407182e503be0964201499b8332228c57e88c10796120423f83db10fe09d41bf8ded01fa3b744cd80131636240c22e853b127e10543938389075a1c0c09e8a7495fb0664451810718d5225e0cc88a307b621fc38389a1191e351407e810902020e6412e867b0dfa3c1453a419996e61c244c683df15fa25b403e81990ae225dc46085e10e66275c39f893f081623dc6f6837f1c5e28145098a2483332bf44b6807d0e1226341ef889712ee23045cb819892ef047c4bb419995fa25b40cc84750e122634240847f12ba21fc5e180fd1c5e2f8c5368547049219a44ca83f30db12f0e57e896d112e01f45e183df14fd2f0e384898d0332120423f83df178623042ea870713423bf45ed8be392ba21fc07e8e2f1d82151c12485311371115622a815b0cc5225e57e896d0e1226342d585a3132a2f0c46085d514da03f45f18b728cc7198c44b4be38e1226345e188c10baa0f7c5edcae11b952f0e384898d07be047c38389a1170a2ee65708a6883330664460867d14e709746fc419995fa25b4384898d033203f45cb854c83331c244c68199132a14b45cb8544833301f41ef85a3033205545394b978bc22dce38389a0969f162c23c86751b6e19f465b86fd0cd6009c08185450f0a17342ef880e95fb1c244c684791b6e37cc33e4a7f84860672539cd69159d294e08a815315f9283608e8113104101561ba805505a51f3e3cb8a4d0f9e16dc663465b8c0a144432d49c58fe20ff24bbc237033923361438326852f02ec14b47f58cbe1c56275801a8d2f15fc30687148cf3101c49a433784d611f433c40dd83de273a012c337126a037448f869711a61fd44c6802511da0f6c05688b7141a27a23fcc3db08be118446689ce8feb247c34b88d313f610c41ed876308be08444e747b98862) (ReplayFast.packedGroup 6 0x157405b88070286186a1dfc2bb0dcd0ede1eb83cf11110d4607881450a6d0c7e1c789c908c90b6e22e845f1706272216cc3d5086a246c4e78ade85430f4c2d08de2831f02e464382411412066c2468d7c831b01c46b94091886a0f0200cc6330cb90026004825d149e006201ac07d0b56066a004c0350012157c0c64035806a0a940c78091006a0a944ec83d9033601dc48d88b4831f27641ec8157076e2a9201ac3d9147600d41724091831e15c400c83d905b216841c785ab0b4a0bdc16d845d082a246c215807705ca0a841db819301fa02441a883bf063e258c440898c877f35ac506431f95220c7c66688c086a326545fd8936863f2a446e442db870a114445a42d9831e00641ec82db06a2273c1c28a3b02ae111c4cd82a105b2064c2d68125063d0d4600c82db031e0f6422e891b00ee0144177431f809e34e418f42db80321da405785a900fa063c2b883d9077e0d9c4e783851476055c223828705420b6c0c980fd06a226544c28cd70d9a22e45d585d515090d465c1870700320d445c143bf8ed201f400c818f07b211741728437050e2e0c38383bf06a30d4461f43bf9ab626521a8c60d1c050c7e08b883b10321a5c41042798b7618ba048c9a112d622044c9403580ee246c0c6845c80330f64154884b00320b9403b865680330aa41ec86570156006442f8a5304e209e45318437063d006612e82a907b2287c5318415086e00d413780910d8a00644888a690e9d00d615483d914c6287c21b83bf02a6195c11f80ab10960c7c01a806d0a222d1c15486d6863f136437086d68463090411880b885930904292801a84a3149432941f7854606f209bc8a9017a220c0a283cb148a160c42288af0e261c1c45f87210e1222dc0fb88a51b86094439c8b5f152a10343f087e30efa04dc1c681011a2509460fb88a50e1222dc38388bf04ce09420fbc0bd11060f2c38488b71162184c38388bf0e4232642c1884500061c4c5af81f701fa150c0848101159e29d412e867a83ef1c840fb4251817a220c1e588b10c2e1c842c18145108a22bc00182c9063e2cbc0c1825105a50c7e2108cbd15f10b2605e8883079622c430b8583028a211445780030e262ae434188d708422f7473a825186de1eda09bc6771c6a1bf433487810c26156a05ec8a90e0e22a400180bd078a0f2445282430e1204dc07e812304a216ac03e819b02721c4c45b857515ea27b4246847509d212ec24d85111481094607e88b71a4e22ca09bc709116e090c0a581371165052e2d58b60826f11e405fce31073102f645f8a1d0e4222a442280030e260f7412180bd08360e245228baf080e06cc3b68bfb186e04e40a581490aaa229c36487030e1230a412888b70f9e326405d80bf0326065c6f685ab010102f600188a907ba090c3908551073622b438488b7193204dc20a845d06ce02f460b86e70d9a02fa05ec3dd08ba1c2445b839904ba0ffc1fe8bad063e19f423c8193017a01e44594137800622a450e83dd04861c844568709116e326442288af0aa21c4c1cd8adb0e9e2e4430b86130d92384440780bb0fce103418a80bf0fe202f422e40bf91522114457871301fa048c08a89ed105a09246938481169102f61ee839914f60ff45d68351032606ec01789ac814b14d40a4855a8007000c30680bf014a0e7c2b040a58af6183405f88b10006106c2728137014a105475c8561017a04e41d3893d117e22845ba8df9046e1d1c08f83dd1cc609740c983670592236a05fc0bf09c90e8e38488b6873b1c2444c40bd8e2618342bd8d7f00060e8c2a8846d0e4204dc39a84210836139c20880bd10c6175c2e3839d0aae1c0c2b986a709261ffc404439d9b32156c1d785350d0a124c3fe88030fbe201c3e586ab0e72103418c824b053609943bb413789ca04dc1ce85db13d10e7627281370e2618341ce8d7f13d10e7600184230af6183438984e5073a366421084110c8608842a8846d0e6a1424273c60d0746108421185030ab21a1434041378e2615ec3068003074636642a8846d0842108c29685d51d7204dc2a284110c7e15cc2708b330e050e760528003083610543a2839d0f2a1e2449e8b830ff10e761e58003073e0e74052842108461c4c4f385db0e4218342bd8411171a36642ad8d7f0a66139a05fc0a50e8a1c2405f49038e12234a3a3c3dd1c011cd63a280a5170615ec3068cd1042e145c001841508c60d9c37645d98e1200922afc37d13b1139647e8851014a243c39080030842108c2bd893116be171c2eb8cf310c62b3209bc4110a5a15145a2889c814b15ec38980a509ca000c2108423026e218c525451987ba0f6c442450995ba139a208c9990c8504de3068d990aa211b42088503113a2b7409b84e78d9233cc5e585090c7e176411344118c1a36642a8846d0a32240a052c4e500061084211860d0af6154438983cb028a11b46cc855b0abe27bc37c85330a0624c40528063131d029630681450e2615ec2af83cb00060e8c1d784e50ab61be44988421084636644f780a50f922b0c3ef85030a661544236873308360a6c737824b1c4e146467984e7159a104418d87d887471c041d1855a8d031a041d745598c1a1bf42b985588d0337ac3a345738dee1a0449844e5800618342bd8df7074e380a04ec70511a5000e528800309ca15cc480871307920f2c04e8889118a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x108429946938d260e3c47b87b5091a2ab23dac6930ace0e3c47b82f711ea1c84610469385ee23d41c78789092e00bc453840911c606f434a86931746136c2018e1d01f216ca03dc52500f613023c4c78911bd1e561538ad689e7167c31184f312ae24123c4c45111da1c1c47a844708521ba447485710b1e15d444388ef07ba090c3c488f7071e188c4ab890512ea119456487648f131c1c50e88f48a1f0874211850e8ee716ac53f42c587961c4c1498dbf17d6376c24887fd058a1ddc4e3834f04c20ebc1a583208ed32c0c54f41e387ba049c03c81e2846708cc4d7845e8e7b16fc108862e8e7733f439c47358aea10a2374c58708511aa635487b48daf33fc44e46a79b8226e22aace1505a1143e0a088730c220812186c4830052008c0c242dd824e0f7c030402f91be155411e88df03ba238421485710b1e221c08f8df907ba00bc0a5825d12ee1d1c461805306ce0f241694235892e159a04cc1b1061a02e2017c8df005e1c2447682dd0e0e23d2017c8df07ba37e42b8802f11d2162c2ab402f846e06740178197042608d403e87f11a4626f4537850f099e02622b4ce030c0a15a234bc6e5068a1f62339c7c70f05195659686748a9307540e9817e8a7f1b54264883689cf19d465b86670da9111e2c5842991be0b760ee88e109ce230c16e80fd0e262394426854904ba009c13086550a8614fc23f8673088e1df41cc83dd110e041c34b870308521cf234bc7230e4a2022223c1010206111c443465585ba1524013825d109a350c2a285dd0bc22cec45381011bf2221a2a4c67d05ba150c6e5401f803e009c1674537871a3782273c2dd01fa0f6c5ed80bf8a8602fa214c1dd11c22394426838907161fba16ecb7918d614dc21488df0caa23dc39081dd11c21c4c472884d114e0b74443841d16be10342ee85cb0fc21f8c3c086691a8a139c48642dd8a6e10a446f865511ee15241ed811f029638146a2400b939e0b74005441d871210745af465587b60e3c3dc830311c624142048bfd114d14ce37385330dc910a646f84290a6e19541ed873b057223944538399023204a440e824919ea3acc39c8d45101229a424087bf04d9195612e88048a9308f426288a68a6f077447088c307921c4c472884d1636174c2f088a70a6e221c11e898707ca152467a8c4b081a1f8c3ee86550282322c0c083ad00ae0e2c1c687728cab2d0c3cd86ed1a4203240c24549963617842e985dd0026239426487e507ca0774470840d143a23dc218838f0ec613cc30288b111dd14de0ee88e111862c6c2f088a70ba617742e1801311ca213411b8db70762351454a88e90a76237c2d5811f0a6e20244dc84e703ce067c079813916fd14de5398c1c89cf1c041c5838d0caa1522223cdf9114d0e5e3a6874f084618620eec1dd079e237a0eec397088e077412e85571c0a19f21dcc4371dc616b46554397872e111c0ee825d0aae237c3838bcf11e90e5e22381dd04ba1a5c1dc839705ee23d429b85c31b950e5e1dc891b072e167c4ab8605086e23dc21588e30e5a1c3420a875087730e5c1dc84e711ed0ee61cb859f0d2e221c1dc82f711be111c0ee8b7b11ea1c843a2825d1dc6395c14383cd0596371c1b382af05b50ee6230845f13920d4c77188de872f111c0ee83b9072e237a29bc5570a72105421b8433085623dc4e488e3000a1cb429b88c2877323bc34b83b9086e23dc388855711ca213446f87070d0a23d21dcc8ef110e1a9c1dc88f68d4f155c4ee838f11ea11845de823d114d0ee644384470aae1a9c47a82f706ba118422f88c3042e272411e83cd06a6229c1dc810715951a9e47788870aae2ef4453823d08ba237c1b388a70e42111c0ee8d6d1dca3b8c39b885f04fe0d4c2e180b313a91a5e22381dd0aae239442680090b562e3c12188ef0e2218cc17b838f11ea23dc342845d0166063c1c383530772054c353819d005e1a5a353c44703ba00e434bcee51039063e29685ab015601e40c789c303391a16390841512361d443a780bb0c26185c7084633848616ac5c7846108ce10dc21a891b01c20b246b18652888f155c2b8858f0b0e111a0eec1dd0c6610dc47b842b11c6246c11d88a70e5a237c3838e2b11e918ce0ee843711ee10ac471872d0e1a246c05d84150aae239442686330ea21d3c61e86091c221a0e33d88f48d0319ec5c1463383ba10dc47b86330856238c39685570a721a0417b88f511be0e6407e87390812229c08f81291a8a2c6c40e8e050b86254400288c28d03077421b88f70856238c396870d123610542ab846701c21d4430286610b86237c383839911ea03f458d46338c6619ee38388de8c67077421588e30aae23d446f83990232275c45341dd83ba237c30dcd71073107760ee88de8b5b285422f42ab841202e20eec5570a722394426870711ea0e6407e83bb0b5a229c08f8129110e207453b82ad0556230c387885712fe238c00287270b8629b464c81dc8b5b1c1c47a839901fa155c2f08b1b0aad15ce1e68c788ab302a403f455791be155638488ec8a6f2e4416cc2a909360b620f0c6a303c114ce06587d88a131ba442e44e7871e13ca272c6670d9a2ab433a84a10dc911b6343868b069a0a62228c70911bd07de24d81f6888f15d42c5888711de2e3c47443d98176246a1e0c11b025613320a1c6b50f6d02de2c0848f1d2a) (ReplayFast.packedGroup 6 0x16546df829307920e6c10b817105a20d9c15c86e30c7e170c00287091669219614986b50c8e3344371885798fe0c82426c3890792298420a866f9b7e1b141d1c76b0ec1007e1c483c914c210541498baf1b7e1b14009801f07460f1e34989a087471c4c1e48389075e0e3c3b286230746188c1c4871307920ebc64481451da10e8e77088a0803f004c14983c90712298420a8baf003e26841d1891080632134017401f87920e2453084151b7e1b141c7876080271c4c1e482930e4e004c00f83c71c560e241d7813905720e3c40e82430b4a00c45c088a8806316942f981210ca6153c0ca84b301b600c404043c7975e26343848910803f1c4c1cd872718ee0e241e48293075e2ebc6df801f078e228a00fc29307120ebc53084150e4e1b14774802f1c562192009c71307361c9c63b83890792298420c841505260ebc5d78a711b7e1b144eb885719323ba401788651b7e1b1c14983c90e26228c2c786b5130214bc00987030cde007a432c38f0eca188c313893310ca21ce4418145117102f6121838f106e02f242bc713079236fc1c4839b14c210643938c7702d60a4c1d786c719321eb433387028f5b14bc71087ad101d21364998462909723043a389109077066c07a819c906f0f74161481d804a241a40dca270c8d1d1e6fc874704ba313a3e5c2271c71007e0b7816d003e31f41a18a488f6b1e1c40d4393871e0e4a223c667155a26ac223479f8e1222223a9c497064d0e4e1c983028e3b246c22f468787121c0a340c5250b6119b623f8afb193118ee2058ab6868b1bb41a286e4893b1b3428b851d0a2a1a0431d8e030ea61d3414886f70df21ca45998687100e12745d2463b8d9a145c28e85150c1a18443cf866d17c218ec78546658c22108c263887310ea08122bbc1451a0e38b2255c5ed095513ce0a2857703010f1e14983c707f21ad454a8a4906da1b3c37344d78e3a2d320edcc8303b513364b185d312d512ee15780b8896f133426b85fe895712ac2fa8ebc89572e842fc8a5885eb19b417a431f863e1f2c3b1449d8c1e379a064c0c911790fee6e18c990bc2172c4dc8101191614321e0c5d70e6d030e28b880713be1ff424a84ab01862bc216dc01307f6315a0bbc5991b8d02262c789070e0a165c4808583121216540448911025f0e3c2794089811228744874089921e1c842c789070b0624242cb89010b2a15c40b5808911f63c3c6b785f3047a371c55984970ace189430f8a6f03d2079c046809502ee2bac05c8bd1055a12741934089921e1c842c789070b0624242cb89010b2a15c40b5812f081622a42f9823d01122acc16d86c315d6276c0f342db8b1e16544628da305fd022611e85f30e1a1b343a68b910c0a1054332865d0a422f440a8808916ea20f2097c90f0b0624242cb89010ae200bc09783c10d9a00bc1bf82b9121e1c8438687450e9a2e441018415096e0f546ca82da896f21443da88f887831c84386869c825f243c2ca85831212163c483859712020f94390870d0ae205ac42888c516be170c40e84970ace181430f8751082a0f0458f812f0a422f421e0c4b7156504be24b815f163e2f444f184bb0a9e2dc401683c1025d20763668ba91735200e6d984110f2d1fbe4b0802e8fbf04240808a748b1b018c2c684a9145a12b21d3c3a70d6a0fe4524465b8e421cdc372874d0b86196a3e5c627139d1ee6126826c89cf139c373478982ee22a22a5c6170aee2884683879684f71cdc392827a883b174c5e9875b04f50e8e1ee824305ee1182056c66708f211fc1f940338e6a22fc39380331e1e1ce2019c727057202b445580330e72101c01740ad87b61c9c45780ad11061ce4203802f0e1237b445b80fd170a1074460838f0a9502b61d1872707ca2e140568ded017b3ba401740ad81fa0454091882d04e202b46db88b2815b090c1cd83db00fa00d43c480a902b2234445c838f017a02b23c4c9cf08ce0b9422e838f15451cd638388a88dd30f544ee819912211aa61ea842b07760a1c4ee83411ab61a4e38389108d071aa4403467b8cf61922340c60918b519ee2da86468c0717142a2409d813a236a2b4caa7124d157e1ce88888aaf0d3c723455186e6292a278cd91111111466f288c4888f1b34248880314821b9c06585150f0e108c58344298e0e241a068c72d01a1026628d86ec811317cc11e812b03ce022404c402f805e23a422888ed088e1a0a017c5570cf623d4017873511dd0d56303889e83bb26ec1d7402f805e166c476857108521a0a017c1dd08a223b433d88f50dd210a42c788870abe23dc2a884970ee2159c30f835511ea23b437484f111c610a42c788870486237c01783dd13ca180c0ff8a7b01c2194a278c789081200bc453435583ba1144476867b11ea157c47b8551092e159c2d986e90852163c44382430a42194c27888df0ac60f741aa455f88a223b433d88f50dd2077427945518dd210a42c7888704861c8446f83dd12de11821acc1fb0abe25320eec1dd06b223dc3b588f50dd2155a1acc7450d0207762a881dd11c21c4c42682f7071e23d447b87210d2615a424b849b11862d7c3dc86c50f9606cc56d88e3082a0c9c0ee83588f9f04e42d9435986b20ff23e5c49716dd1ee63a6874f0dce080c2da8b4310560e5a2b4c1dd11c21b343dc82930ad11ee636681dd11c221346b584230f6b)) (q (ReplayFast.packedGroup 6 0x26ca1dcc6270dc501c6091807103390e4e6708c0486ab090c35c42c386aa26e212fc72f12a507f61e98b12831f063c05c401f8152063a009c8a90026007c1ed83cf11c105c620687e7101d007e00f8735117e004c3908b85048629e200fc735117e004c39088af108a220c00f88ab026e2d7c0b8870f0cce293c549867518e6265c0fe853b09a60e2c38141718e6a22fc0098057943a1b3451f8a4e803f007c45680131d36365a00fc735117e004c390870f108a199c5ce86750e721cdc64c84810a76172c381894f07ce1b4c3a74013803e230400985870e6a22fc2e98db51151007e46080130b0e1cd445f85d3115222bc42283c507b60f3c1ee88a51156220c0b88dbf00ae22b4362843113f62d540cf83090f761b1c367801f1a4a1d9c52c860509be190c712804b843a277a00fc8ab1b7e220c38788af108a21e4439825e802722a439a88bf071e007c1ed83cf114a22ac0098dbf115a1b14025425f84be37d200fc38f1152007c1dc88aa803f22a400f83931149007e1618883071e22bc422801f00ae22b406b844e85870e3c39a88bf04860b0c77488ad08621182471c745170523864528ba9115510ce1eb87ef13b210cc1bd845e893b1c3c24e8a4091bf0d8c11842c595fe1ae20c5c42b03150a4e04a81ec83fb0f34162829307f1075e0fe81d691b3322445044cd8e12133235bc77d043a1e0a183c3070d6d233623c858b1675230e1c484c7197520de29881030a8d02b624080ac8b1b12040848a8a882311e42c6402f882200ba18ac837005d002e18a800a831b063401740d781ae00ba0c8c191005d22f618a8d6e916f2d6c0174207840e00ba196c32d005d22d65b2802e914f256c017489d928e00ba280c501005d02ce18a80b28deb1bd40174887940a00ba1bcc379005d22064df802e8d3f1a7c017487591b200ba020c041005d113e227802e90cb0c54492403d807a00ba42bca35005d213618a89bc816b02d401747b18f6200ba425cd2f005d20a618a8ba2900738f401747eb9bba00ba3d6cded005d1eae6f7802e8f533744017474d96e200ba3a3cad3005d0b0e161802e8e6325cc017472b92e200ba375ca99005d1b8e499802e8d83257c01746bb96ce00ba35cc91d005d1a2e18a8ae68d072c7c017466f94ce00ba217ca3d005d109e51c802e87d327cc017408d811a00ba045c08b005d0ca6194802e865f0cbc017432b865600ba191c323005d0dee1bd802e81370c5404d4309861200ba183c307005d0ea635c802e870f0c543604093812600ba182c305005d0dfe1bf802e84ff0c5413f4383862a0e1a188c31506210ce619c802e812b0254017436f8d7600ba19ac335005d0cee19d802e84ef09dc017426f84de00ba139c273005d09d613a802e86d30e0c01741b7892e090c1ee81b708ba0d9c46682ca836f090c1ee8415085a1fc42178751190e149430289770cba125c27181b714110c862a386fd1809099602e8ca084bf0a4c6ed83af0716109c68383e90eed015e1e687130526376c6df858f06d2097c167834b197a015c1908df5075e271c213425f8526376c132825f0eee1ff41b78dd507521a2c0a2849086df097c1498ddb04ca1ddc1a78427075e0504524836f12cd109e1a787eb0ffa1bfc1c4868b092222c43a58203084d0da61498063142223ac7358bb504ca37d41b783690efa295c3c1464580c60f3450387388b73040456a41ff87be07fc3fc83850fe1135e512802e88df168432f43a186c60e8218fc38f07aa10dc6ba831e8833273c6114301860200ba208c1151bd90b9617282e700fa0142199c333005d071e3b8849700fa126c0fb8a55136506a628e86eb018e1912014c52f0c121cac386874d0da2311c4bd88031836180c20886430f061ebc01481c701d21df41f681a887471ca466c4227975a05a40548a7a81130224444405b87120a4c1e48a61082a007c0b883a30b7219bc02d80c10e8e329448740c1994a22fa02dc01f02e216e43418713052611bc1c483c914c210541cd8a5f1b7e19ec3a389070182240402d84d70b3a2422060c29307120ebc53084150e8e08dc538839b14be10640b580c108de04e45d78a2f00a60b44487872706ea089a341c3c90ae2161c2bd84d70cf722dc38488a889af0a4c1c48a61082a1d1c48482930712135a2dcc3a302e205ac389829308de007c1c483c914c2106420a839b14be0ebc5d78a711b7e1a0c2c385d50cf61b143638b870baa190c31f8c61038e2f2c3d687310b7119ee2c3867a8d271c144834683803e1a0c42683a28d072b441e3c9e9121d0e8e14983c9175e0e8c1e3467b94da306c2a38e210f561ea43cd88290c3a10421d1c389079229840b88293003e10545d78ad1109505c6389829308de007c1c483c914c2106420a839b14be0ebc5d78a711b7e0e8c45185950d2626840b886e306a3051440d86490cf620a441385d70ba60d44341417185260f2410b817105a20d9c5c184628d270a4c1e48baf07461a4a371c2930d6a11bc371851710ad0e8e00f83890792298420a8dbf0d8a219443a83a3114121d6393879f170a226226bc66709ad089e3cd882b0d8e1b8c1e0881b19fe191a060c2270182031c168486587920e2453084151b7e1b145c3801f0b2a0f24389829308de0e2453084150736297c1d78a7107ca36fc43a886488df11ac237868a90eb) (ReplayFast.packedGroup 6 0xa4a27ac8db0b2a2124465870911a6174c5c2875b16362f4c77e866d021226e41318a68825f04bc32b44b1832e12c40c944d181fa047c53685d50025116e362886688ab2a1c22a4237846e004a1dcc077107634a218fc37f08cd0c462ab82030a650bb62e185db0a9e0486090801285af175c39f41918322244216acd2113a50a3e4e98180846b08946908184845f168c36741d98be6004a0dbc9690cc106663988d9283231c1c0cc88dd134206444b68709131a267c0c8896d131a162c23c895d10fe2d3c436867d0026170c12e8df90621064644b8191036e004c5b9819911ba099c20585e114d506de0cc88dd036e1c244c6870705a906de0c88929036e066446e887f094906de0cc88dd03221c1c4d08c050dee1bfc133867d152a179449483c9152e257443f8481170a06dc45182650b1e0a3c39b847b14920fea0dbc19911ba0f7408f81b70ee50646383819913420bb40ec8709131a0c441ee819104e637e41cc801301fa178454889950b462aa449f830510ae221c12d8403056a16fc11a41919342076438483110dea0f744c68e2f104208bc009819105ae08dc2e981e70b5639da117c9a103b21c2418886f5104203944c6819911ba257443f822e862326340cc88dd12ba21fc451858f083a0c440c880130bc20c5641b822e862326340cc88dd127e00144eb823d847a004a176c19911ba0b5444b41d98b86268424f895d05ae004c5918d4b112e004c2e1819911ba257443f822f01ca20dc0ec858f060a228c37a882085af0644554893e85ab26841e782d50a720b5c00985e11e3a36d449f85870b1e0d5445142d79342229c0c88b83127e08f439387370b86001448b811f0e550b564ae82670bca0e4c31d867d1dd2174c2ee85cb002611e449f823d100e10ac6cb845d10260a1c1b386ed054f0b34690851e84f7099c7778cbd0bca2a5449d829c845f178413d422791920f6c47d41e387c20f74462418b8812286a009c0130cf504de1008182825f02ac0f140cb8cee19d41358263199d030645a82d70f6102f628b8591095900ce3868c36802702f44418033115a032c1e288a90026030445583c9114a04dc0c5812f04e213d436988b2831704dc01988ad115202f444180cb00260f1406088ab079222940ff8115005e0e6412e8a8f1166126c03e82ed08b6002a09bc033115a22a405e88830196004c1e280c111560f2445281ff0e6a0a9c15189d9025e04541cc825d05aa11742188b83151e052c459412f8196004c45483c5006622b405e8883018222ac1e48e591cbd03062158d971452195c72982af055a055c1fe823f16ae0c4435c40bd806622b40658013079a0f2c4528341115500ce06080cb11521cd445f8033118204bc45583cb017a220a097c0331182032c0978883079a0c7c452412f8066230445480cb078a089c18a4033819604bc45583c900662292097c0cb078a22a40098033114a0f34441812f11720a84531811502463a5a097c7350e1a032c1e288bf002622bc42282430cae3ba434280d786d21172065c8a90e6a22fc00988af108a062c06b870d019622b4060812f11560f3c36988b3026e090c32b85ab06d22e3c22e8685117104de39a88bf1152035c3908737025e22ac1e780bf0b96170c06588ad00662294060870d186e326429c88af108a220c002858f1872085c41a8b8a825f1cd445f80d70e421cdc2e580cb115a030464c870d115e04dc1c4841b09a1032e0c5873501ae22fc45783e50e42326450e8b850e6e10342e587e3101a1e0465b86c9182e11e437280cb0a3d035e460818b11520ee445680c1062a220c2c78735117e0ee445687270e6e170c454818b01820c54441838f0a7222bc4228033114a001410b80d7045e0f3c45988ab025e1c4c1c488d711710c561c782430629030639a80c08773062c4548735117e2d5418083b90ba6161c6da88a907b60f7445288830b0e1cd445f88af108a10721dcc431071e27243b183b91651062e39a88bf1dd222b43dd818b105a23020c5c735117e3ba4456818b0ef21eec00988af108a1c843868b5f1932172c43288ab0682365c4528287176e2e6c35a86450a3e1b243ba881090cb04dc39a88bf16be172c3908c99143a1c343dd88af108a219418b8373157e2df456184d090cb04dc45c8735117e062c2c78b5f0e1a1de43dd88a9002622bc42286e70dda1b24368851110ca229436980bf116635142cf849709362c12432c5cb0e42326440486ef10ca25f23bcc7bb0e6a22fc77488a90316163c45688af108a0f6c1e788a511560dc438986ef0dce1de441688c10e422d7c09b83650d9232642e589b910cb0e3409e83fb09a120b6218838f10c91eee39a88bf1152062c2c788af108a174c5c2875b16362f4c39180fd02121eec1ed83cf114a22ac1b88bb70dde14544dc47bb977222a20c5c8a91106062c46083dd044f1cd445f8ee9115a22a421888651b720e3a0c5c735117e3ba445688a9108a1c8450e8c99170a1cdc1ee82430b961b4c45985ab044e19f433b848114ea03940c5814b033a22940dbc05317a9062e4578abf104e16ac39a870d117e1c8445480130a72048c416818b115604dc1cb88b90d8a07dc0db88a4844f22a41ee8243002609741338a3f0732229436281150682126c01a8695044d02fe07e80be8da72a3c5cf8db68d9f126c03e81f70ee2))) (q (q (ReplayFast.packedGroup 6 0x1fbc115823b0dc61c72477c23b01710dee22f846106f6272227cc24517e512fe1c288d6888b11141dd4441874e1dac1fe882907750c062d088ee853f110c0fb421588820c020fbc1b107fd05a621b87588137264c2ba82430012225c2d5807d006a04e40b48af5042a123432e865f097e14441c78a41093500de2d0824307be01f401a81f702b2273c172829f017214943b7809b006e13e42b1865c912f1c4c00489268f37047c1cc477f8d160642303c709121d148e3cd8c8300ba04f43bf828b04c20b3a27bc5c50eb90e0644b8332861f10543b042cd80c602f2045c08b09ee13ac187833a824701bc29180e280d709ec44a401d8012236c1eb8657047e10dc1b880bb02d625647718ea316d20a1c15689930272054c448801d024601ac0ce82670ae2249416685e5180a19f45db86fd09c2145c2ad80670c0e0e0248ecda707311b7e36f83d710a61fbc48e85a712622244499c093023a07b2498c6df07ae044c0c981ed019e195a48ec1971a9e2472494c009133e236a492c70d0e2210dc751899286030c041fe491d822622423cac79513b1245e04680930fe21d3444881b514f524460ec8599047a243674c81ec89131224451490589c2180a47bc3170cf9122624481ec91eb0a8c51548ef8b8a006a474c5ab0b3e23a445048ed961212e2436c96b1316162c43648eb8b8a1d7a474cd1713252396642858b1125238646d899f12d5237611e846691af10ec21c80b8918306740c985a102d122fe395881c917310dc3ae48b587920f2c44244c1918a0f2447c44b9897235342604631956618c44a248b383720a12457c3e1046e119a140c01306760a040e148ad8bfa1d0a455c47713bd22a639683f718861d42453c5990b8a15aa452c08d03d1205613383cd0e1a163c1328dc3151e0dc47778bb714d22a54311851f18de20546228cb50ef9212e3868c3d06e230dc0148acc89b7181409c86ac841f02340f641bf8612136c42583fd041e06fa451c12103b2153a44bc6b30675220e18288870372100a419c58115b11dae1d381908ed31b14302875e8adb15b4318c2150c611d9e36287568ecb06d4425407380e604740ce476389ba1d7c19385c509311d86302875c8e8b025419d46018a5a140c2ae448f86ca1da21d0c75f07421d7205bc48f1b8202da116c65f127208b405c45938b2620ca123ce6d167107160e2824683cb07143004131838a04c204dc1c50135025e0e28096837f07140df41c1838a0702099c1c50265004e0f2801283d307a400941eb83d6004a116c22d002517e62fc80128bef17dc00945ed8bda004a115c22b0025023604680128127024c009411d823a004a095c12b002504a60948012847708ec00941138226004a08dc11b0025046608c8012823f047c009408f811e004a04ac095002517ee2fd80128bfb17f400941b98372004a0efc1df002506c60d88012835f06bc00941b5836a004a224c745089118c63a286308dc31d1437041918ece06423afc75f03211d763b181908eb31d840c847578eca0642313c62703210e3e1c7819089bb13740c8462b8c56064236dc6db0321110622081908887110c0c8443b8876064221cc4390321111622281908c5318a40c8462d8c5a0642294c529032110c62188190886f10dc0c8471f8eb2064238dc75d032110fe3ab8190874f10fc0c842318ed606420c7c231031d0b6e62a82da873f0e7c1d345778e3e15da05bc71b016d07c66cc81f087e71bf41f946658e321992286cc090a1921fe38f88d6872f1c641cb48798cce265a00cc0190ca5002e005837e8b131624544426f9c2639ea060c26f018119b62ee866c84ab002412a48638b2a2622344c70f0d11180e2348b7688ab0f4c22a452f8a5e180a319c3d70c65186e1e7861a8af715ec4314873804626c2433c7210e9d21962cb8a80908b162454d407187be01c2052c71f014920d62d58b8e859316ac164409187ae02421a3c3471cdd08a606a8228905b0d245e446218c420642410c1610c4a15aa2d6c3cf1dc616b41de4555850626ec2aa437981520de40458277067507e60fc89f4902308540cd462389c219f22e2c6230321071e2d481c687d7090434f40b581761fc405a80130baa1352014c5c5005100661f58018901b0f2c43844d79b5a004a120c241110e0dfc50984d6856b134c33e8c1d165909061828857056a096a03cc5ab00f107b60f6801280f301e4120819c83cf079c009468f8152149403c84c1033620ec24b81688afb18342be868e825f16a409745f18be2004a255c4ab002517be2f780128f771c1c48047af990a05ac3d747b18602272402047af8e1202223bcc90f136e23ea0b2c3dd08c1005600a81650d2111be30f846e8e6b1a14483872b9b6e2402367c58f17251aae4c28145123d1a16083890688d71a14024846b0b1e041c6a28909118a1144240852d152a07c2342c58f198a242233dc41b1db50aae1dd83bd055e0aaa322c28715dd186623f8481129d068e08381a28be717ac5e8455787c20df422e44ab838a12aa27ac71911f10a4e1bc8277066504b6096801283570e2430c88270f5e201c0d586ab19d900f646d803d03221c84149403d91b6221427a803d11921c9c149c709170a234a01ec885007a004c4818595020e2de201ecb5506020c1418489fb086207146d68b7512fe3934613881f007a) (ReplayFast.packedGroup 6 0x2354259881d1312233c2cf8956832b0e3c30286270b8a1b8c46a819506a705c478e884d119106562c18415086e231c1e58194839f0e3c23182151391049e1c78127086e16b40b281711e3a23ec21788a882cb0e3c4604127813e0e3c09381650dde20740e7884d12262f1471541cf8e121c420b2c38f118205c2093c09f02d60e3c218843b11ae1b8c1228127039e244c5e28e2b02d605920e7c43b0dc6235c2188415079a05ac1c781651e3a0d4c3778025076e0e042cc82b7126e24bc0a28063146200440c181cf0e7d0e0612284670036197c27580d50bd20e541c08bbe876f15c44ab87ae86f7041c58d43538c0a171449b8583032b05144d441659cda235c1228431071e12cc40e80050b8621b2093c3e308cd027e04f8165032a2364493838f086e0f5c12184650166243c7718ea316d20d4c4c981390172038406c837b00361814093437b8b4a16ac4c5892912d5049e0ce81270ac2262a0cac09f06f6222c1c7819486f7027c1c7824306f61604463437b82ca18ec1bd81650486027c1c784e3076e1182271c65311f10dee0b2809f086210dc2b24165813e0e3c0b2888b032b16b44444171847a118a0b2c947071e05941bd83d711f1059621b88f8813f027c303838f0a42027c46d83c902e2272c116837111b20654121895910f6262c47081030b5605944c984e3164a171438a4521813e235c48789e702e2027c46d837111b206541e4895910f60e3c4708103059217144c94195871e0e6c329890e82cb090c1c785ab11e6197c29086211741027e0b8839b071e027c4428243118a194c0b2840b136e232204fc09f02e20f240ca853905fd0656133838f103a17846e5409f82e225bc0ca879f111e08f413383c9071e22644cf846306ce1e441338dcb0b962afc16985e50762027a0cac39b071e194c0ca838f103a267c48082671b96170c50c88f292df10c44b78ee9111925be218839b071e194c4b6cee911f505c60b888d9128e243a116c4dd0eb105c60b8822d109a251c78e888c928f0e3c12183dd12e108b611681710e230e6c1c78f1d11f610c41bd83e30486169464f84630dda1b8c2888710845b05c44a3839b071e08b41bd83e3048626624a3c38f086208b246ec52511e508b640e89d711f505c61cd838f047a12cc11681710a3225bc46e4171909a0e3c012823d128e05c41bd4947909a0e3c012823d08761b8c46e817187ba223c44687270e7200142e18170845b0e6c25988c5047a0e3c116895c91830d9c37187678dce189c3b3422d87361304736823d071e1054218843b11ae10e437180bb08ce0f8c483886d1182170c2e285a1045923063898e6d076223ec4848389136a2cc22c0c3d7086e1182008c1451066160400848a99392118a426c38f086208544e4895c82cb10c40b24653847a047c1ee839911ba22a4230884d1a92251c46044b3847a1c241c7819507c601044b68466832b076411e838f0b4a048424488a30ca6079c25981948387070c509833a905f10c4417499b87ae1c724ccc38f08622572234c73b08d22c8a4cbc6c503210f7e13a83df0f3519b62c7866d17a6216c6e58efd0e6e120413187251371265611b8488888b17844ff43638b8a23ac1b1875c854b0a94222498f8b1611e4714498d8bc2163c6da47df8b1e35143ef86749313163c4c3c47910b6323c2ee826c9303047c1ee839891bf08dc08f83dd02951c46313801a864b15d46da410384ce15d45478de505a6179433e8a950046027c55f87770b9a040c760409f8f1620c4033809f018a0c92377c5e1020e163c58d43fb98e21714475865f11be1d72132c2670dce293c6e5858f14d22df413d8dc30e26099437782cb197a179423d8ab507f507c63888a4f152a07c24bfc6c50a521b9c38782bb174d21b60b8873e8f7b14e42e1886c8eeb27340f6426d88f236dc33e8675196e009c33587750f7a09b24bec883088706d441e429f842a0a7c05c41958cbe06542e28bac82e333e439b8efd08fe1c94393817086c70d8c22180b892ef0f5421589671b2a27224bac43707aa2c444e443bb874e0eea4b9c1570dc51aee6ca893b047634da2ffc3a70d0512de11d822b042a02e2045c08d03da004c0dc81b50bfe1aec0458305096d25c6233896f88c225b621d86e292cf0dfc1ea845c92c307642d28121114612240ce819703ce12cc07c848b0cb912260ec85a5024212224afc1f70dc525763ae84630c4e1b8a3e5c41517f60b6201cc08d047617f4194803903d91d1620a891b01761f2c28244018d621a52194c36f0e890c4e0dc88a503d21fc41948400852710c426b400d801a0c4c149406f88621d6201fc06f007d11be2f5824308dd0c8e42b887708562724191846292b718ac2df86e3114a255646b846292a7016c4a985ab0cbe18140d9862092a71a8c24c80d1016218843628ecf0cc1253e218875c929b17e43a141dd8c4222e20ddc7ef141e0dea0b7c16f03b9035e1ee889d10ae238c4ec81bb0862035a067c243123610ac067801303da17b42d38b62928f036469d48a9848616ac4aa8772905f085414f86e3017208ec23145fb8a521d6204ac5fb012a07b20eec05d165e0772286c50d188a05fa1cbc7210f0e38444178396905b20b4454493f85b2217a49dca7b036202e22acc44909361562498c8d708b924961e58713173116b621b85ac8e3b)) (q (ReplayFast.packedGroup 6 0x4d628b875b0b2a192467c8efd044a087445541338126387a081c9830d5903861d384d6810f0984003c0070eee1df43f2878b0f2617542c384d5050620dc3898b4f10b611fc04380e10f060db42aa40e18baa086c4618513081e075a033c5870baa0a0c41b867d08fe30746c784d5149e2a54003877713721f243c5806705a60b3c1b6829d1376182c28940d580c630342b940c1837207aa053c75b0c923bf44828cf8813f16543ad8dcb0cfa19dc2eb866900632dac186401b8172321c07140198d8a225200ac3d304ba369c0fe86451a7d00462f08587062900360068011071e13e446b80188023003400880190e0e005200cc38f03421d6200ac43709820e3c008843111ae0914006846701c2034c00a88fb086e105438280310032171400d859f0e6900c6070824500220e3c644830106d20d9c1c78909103a231447e8851020500562fc81ed036e07a2006c38f0022003427b801507b61c141f08c8907aa241c47c89090ec222c2006c01507b600441c7800d07c232241ea8415086211340188743013e171447586610d62081a04fc01911f500c646b80bb0862105400a83db00220e3c38283e119120f5415c83c50b8617e42f585f5044e1a1400c85c511d6325c1db8aa711fa21445e8881d0d4a13740d18c9b1c32199c4d589de803323e476d8908801b004400a83e119120f6c1c787050032171427b84310876235c21c844d00621d0c49c86610752167c06a800d013e1a1445f409f914a04d40f64031871e006427b88d7087610c420a85c50e0a0f841ea83db05720f142fc85eb0bea089c09981c10e820de464b8aa707120eb409c8bd10ade03ec060847280330e3c1f083d507b6006402089c900621d0c1b783a90eba18845e84031871e00c43ab86db046500661c7870507c232241ea83db057210c421d88d7089a059c04f82270266029c00c83e1071e1c141ed843111ae113404f813307aa10ec0b385eb038208cc1d4837901f6030426c40a791ae10ec2188415071e188438d81c1014e1d0c1b783a9116e3b6c5ca40a78e8203ec1bc8233060e136204fc5f9039e006649c86810cc1005604f83d7079e07442288011071e3224382843703ba05a427b88b90c4e074400a80a70e861ac41c384ed0c0a14a44e480190b62127c786846b120d029e1c78011086e029c1168232814f0e3c45c864d0c9610dc27b80a7015e23b439a40158bf208f44a684630d6219fc1c3801509f61a2c0f681e907fa2aaa0e8c38f002210dc0b481dd1172074401889c90e861b6c1b78bd0813f004404f818880630e3c313864f0061027e1ee88f9013e0e3c3ac83dd013e004412181d1071e1c142318357070607c4116823311ba20743dd899f118908ce2fa85f283a30e3c4ae409f8022027c0c4c70707c5027e008838f089a0f740c4809f03a211bc2d088eb0fea23e40f884dd17a107461ee88f911ae0e3c04f82c909321a8c0c483dd086210541e281f101621b140e888fa840f38241c3409f87ba00441c78705086210541e286050b8a1c6c04f88f883e30f144e581e283130f74008838f0896113446b8431082a0f1447d818905921a8c47c81f10b4223ac1fd801b01aa1d042b3832d009e16143b141f18ebe1b140e8cc9709320e241d58287118a36fc0e84189882a18142e2871b11f21c1404fc81d11f60e2464b89090aea0eac6628287091a231453083268023027c008838f03120c0c48741898312027c1c784f911ad0626008809f07b6243a05bc37f02e1004604f801107aa25d405b401183e2027c1c782f3002208cc0c480b783e2027c1c7826508c90046179838f0ff2325c199820708160d1c2328243139209142788889067a0d8c39f84690e720ac447e88f91212173c37d86f90e46201c05b8a69002224943e28506868f0e3c132420786fe081a199c38f0ff20bcc1e283e11cda0ccc205888913fe1ce439d88051296214404488f90df61be401582630efa03fc09e8d1d01e50cce1c787b107f90bce1c7817104cb0d9c3b389ce83e307c446b8431013e0e3c1324233857208ca132c4f905720f6c11384090ef107c646b809f08620e3c0f884f907b625b20f8c38f013e10ec46b81f109f209144e782650a221b94362875e84cb023433080e30bee0b7c19d83330d661af20f8c8d7071e027c27c809f08620ae40f882339e3a089a0f8c09f07b6235c122843112da073c0ec870a839f0234452896903d90686119846082cb0fbc1f882f3068e0684339412787c20ee204fc38f013e049c0b288b911b60e3c0e7892682cb059404f812711b6256430285c513260f342c1826706e20e9459086770dfa07c20b2c127071e05942d6890e82cb027c09388db071e249c0b281cf839e1d7210fc9930b3e16644b584111315073e38983cd12b20e3c20a843111ae24f405d83b70712132c4c9847b075a09a42c68139114e262a0b2c9270e26236c1e68959071e181431385c50dc6264c2c181451352029420a817108c6073c10f8217127a2c0c45d4127813e0e3c093816504ca231c2d688c484cb0e3c1328ee9129e2322132c6050b8a2354458890311890596093809f071e22543628759079a3ba41b88431086e24ac42c891304ca1292093c09f024e05920cac59f11a905960ca838f02ca0d4a0cac19511960e3c20a8431086e235c46488c707121c9c39c84cb0812) (q (ReplayFast.packedGroup 6 0x1c7c4b5893d0ef6329c34d8389044d02b6383804b8096037405682b9098202f431d890e817b08c400c8168815b012c00688c505e603741e2804b009a003405684f1086e2172056c23110a200241ac80bd11f223ec1c480ad0aa2145c0d186e5068a086c36287870eb21d7c41c84150c0a1b5431f872f0392351a06ec04b009a003406e80ff02ea243a07fc26711fa214411888950d8a05a447c84fd0a7217542c380670d0a0c8206ec04b001a0bcc462804b11fa2144026800d0462037404488890442269c2a881a31202126c0ab8907019604e40b288f9086e0f5452e40cb82fe060c08280ff00d2032c3c5866b0eed059609c8145156624220abc2210baa041c4228c0b10b606142888ea709fd037611888c510a2078c004835911f2325c47d8389080a154405e80ad0a2e068c372834504361b143c387591072105436a83ab0e5e0592056c0bd04620d6447d8009192e23e448080dd120e16a405640dd920201f4202838911fa21442ea883710b611d4240847f0db224242968a6d04be05f413182c2817b15c42c38591120e02b4480404b809a003405e890f00960ae406e88fb02ea0f141e684c1111221dc51480e10776336c0ab81c682eb099c6e585d309dd037648788bd156d012e00680bd121e0134462804b078a037427881ef12d9037611b80dc8097231447e885102ea02244448ee90eb6154447d843103de23e464b80cd0a2e2bc437283450d8a04d43c781910bae0c5c3028c1d00963342066c2330aa21d6c774828f05d2098c13582d7062e1bb428a80cd01460d346ed8c7a819b1bb428a8a4905ca338c43980cc85af1cec67a82d70c050ba611985510eb629a460e809f04f60f04403821d068a1e5a147c75b0dca145413d826b147e1cec67a860284f7372c31e809e82eb231411b81e301bb3ba447d84310aae11741c2893a817b013400682310e0a20742c380bd17ee05d41e680dd111105d6480826711fa214444a8bb70aa23bbc2f286770d8a09ec65e8515050e1bf419386d71d4d02f61188705103a161c47e8851118a0734374888911f2325c27881f504c609ac1478479034636dc0ba80bc851f154446288fd10a2240424d8203068a05e428a86c5069a1b2c34a8ddb05862422101c587051d07d62a8858716fa2a3c33e86770b1a19ac0fa8179069a0d3c6ea41f58b0e29241648265075a07d42a182030c8503760e68237078a130421b80dc838f18bc414876a838334ac4e78794824f235c11580dc815b08c403e81c7024e235c2fd875d13b2204405c404d9bca0ba40e080ad001a0134500813f90f622844ac813f00a336344f4404d801a02b40e082e905ea293c774825d04c609ac2a8804d007a0f6c5678db9066204b40f78934809b003438783030b2a39b43338e9307960134028890286071464180cdb907390bd6333887b1142256446d859507b6293c12e826304d62b3c2a880fd025a39444c586d312d625442b483cb1356218c16442ef87b60ac41c289cf11ae08ac23042b188be0ac423342e98e0e0702158c23b11ad0706056800d0382214447e80891112243c5278a011dd20974133826304d623ec462855103de23e4278805083df10c41ea86ba80a3199c33a800d0e1e26ac576804d05ca07bc10e8ce3139e0ac4029849f094601441748be885cb2bcc13787968563029c0c185d710e50136333804d056107066f280ad03820032111c77701890706118866710a223f444488c50dd223e42788a4f0aa221e41318705103a2a4c15840ad85ca070400680ad149e097454982f5130102b600682e5038202b44b58a0104450b9638381c1815a00341728901121e2bc47748de514020d9c47d81e3046e0702172c0ad001a08c402889010a2e379452788c503c60974376836705ce0bbc14380771b0e235c1728908838310c422e40ad9bca0034056830111b6280411181c086031c1c0e0c0ad08a103761188460815b127c006800901ba02b438381c105eb28044f342278272089a0e0c70f0cce17542c38a4f1402098c135887b12b2249c42d89ab106e11fc26a87770ffa1e5c28981c10c16124435340ad801a037405682f39402243a172c3e10cce1d643ae86c50c5a1a244e7828705c902b6004800d11f20374118835911f60e240568692824f002411f8126815b23f4428870f0cce17542c38a4f04c609ac42d82f5015a20dc23f8d59137103761f08237039a018406e82239cca260206ec90f01ba241a030c12100c1037647e88510ba62e145278ee90e7e1c9447d831708621e6406e845c839b08dc1f0823108c212fc457417d81fa17540e08677039a269453a413f8e1e199c2ca8221149e098c1358675134e154411180cb090621cc07f87f3030a05f43fd87c3079604fa111c0ad154103163c5882700d218740628640839b085c11181cd03260c7418d8139067e1802147ca49051d0b264e98822856316544d58aed051f0994683878b0f2e01a467142658b2a218c14740cd89ce033403442338ba619b2113c2870765081e44181f10eca13620f8c09304ee19ba0f5c6290d5907762c384790a5e216c2e8826c83af26ac43187d90f3107462c384790a2e02f4253805f068a2eca09fc46d027e12420e0c4c70c1e1d520dbc47f10b5068e28b8cd10ed21b920d0c75b0b2a33e46e58efd0056180c0538515044a08740b3c6970dd9) (ReplayFast.packedGroup 6 0x10dc5b48e531d1a134448e4007801a002c007870700ea031445087091316175414186f507ba1c4c06580071122035c08a893d073229c412e8d8f0159001e384898b0baa161c41b895910f6092400340cb8736003c383800d001601d445086f500b6293c49e825d01ae090444840c591421c244c583dd023e1e6c11b891d01ae24f406283c9124e10dc72940c584ba0054493871300b629c454780ad8b0e3074072895910f625ac3b889930a5a383436b834b00aa0a2c16140758016003c383800d11b60f6c1bf87ad04ea03f4384898b015a22840628d8d12d6032c1e58927086e254406e861b12ce0a941de89f11122082423a80750f56071443e80df0199032e6c6896b0baa08842c3895902fe302c6ff81390402264c3028aa11c76306c3798102818b003c38388db015a228400587ad07b6003472880af124e0f2c00d40af886e29da00dc8db07b61eb4384898b049203f413a837f12b2218c00d82a307d20b9c029849b09e607444b5401b8cce26ac5498879003502b6006800b001e1c1c3d687091316161c07e827506fe256443d83df0dea00bc2ea889104922a344b5806b13e2120423f83f30a8d021e28e881a80df2df433b86f114be29d2007cd9b001d01ae24d868c80cf23ec21886eb009708544ec401d886e0f544b3822b04760a9405c401b8b2a006c1128a4904c9006e0bf82351491003e4878907001e00740068e3304621754025800d0baa006c71984f118d220dc1418851111223e4342805198a614f44dd83d08037241c0068e330462175400d804b991222e43028dfe803700342ea8e3309e2006c44486850442345c6c68dff02fe242426d8900803713c464b85d51c6608c43338e9318d220dc44488f90d0a088468b81851b1a2a8429e89f11836008c38080c500361ddc3ac8295171100760058231001e00340b584330096007442888fd120e23e42c385d5050620dc043890711fa21440b58066803b002c46283e10039012e1188433078a130400ec231063e1d1c11f88d6801f003c487401b882a0a5c46b401986fe22ba007c00b0462003c15c801b0032012c1f18437117208b42fd8051046217c400e4051993a22b45e8404b84620ac41b481270dc50066006801b1c66003c48386670462003442888fd1112370c00c88f902d222e436286050d120a44146804b1a6a21f44bf8a4e80972f4c0d486b70c85006e0078051120e08c400582370572006c2f885fd17a20ea411684dd00960c1c08e811309b1006e11b823100161d0c035836f075203f45e8872b12b61d7c3ae85c10d8a14a421d81df0dca1b8c288801a80d708c43a181ed011a0cbc4aa40518462002c219800f003223e2025c00b086210ec46b86e3011a0a0200ccdbf00b61b1403788fa801f002c006804b001e231448386e911f208c43748c9709e200642fe85f111122f44103822d09ba23ec20a843b0ebe0e2464d8edb075609e4026c1d1050e1a6200cc8f904621d0c73683a906de22245e881dd0526240447d801912123b6c18788b0801f0034025800b118a241c37488f90dd238cc118837f0562003c2e18741009a181431f86430a22085c02088d7011a038c16f833a809b199c118875f0eba09f446b808d0f51003e11886670e860dbc1d48a930cea0e8423a8605001e22c45e886291211003e1bf82b1001e224c4ad8629047602bc2d7852b167d012e0e688c4803b256c31588ee803318a474f81ea80170034025801914021c24005800d009a00640ba83cd078a012c00e8db911310076026800d001600640ba83c50792012c1988437077a16b415c8237023e3a8c32b845d0196034c21f81ed00261104028401980321c24025401980320034005804b009a02b44c585870baa00744508107064100764ac887b04ce05ac00e80670792249a00cc04b0e12012c006800b00321c1c5fb896a80330034005804d02ae02b44508019079a0e6c03540199c66127c1b8826710f625644c588a1124e0f345be82cb10fe0a1c00c87531325055e006800b06e2099c025804d07ba08dc08f8707003a0cc41e482cb050e0b4c00c869b1a0103367818190819711740c880b30e7a09e40f340518b7a29ba005c04b001a02b4005803d001a012c00580ad11b6240c1ee8db8801702b4005804d009600340668a0101ba228449380cb00a225aa065c5510b2a08844d383cb12b221ec24f81571316032c09c81451566264a0abc713079608842ca85d5020e345c41b81f51836218c0c2826304d6088a066c00b009a012c056800d14020332082c07d093607040ce40cd93d2225c4ac887b0baa161c5a7885b106e25ac23a848108fe1b644c984d114da033421883fd07fe2b3c39e82710efd03364b5807d10f60f6c4fc8df102f9002e026804b01ba0f6c056800d00160cc438980bd1b720c0c2ca83cb1cda1d6c07f80cd0a2e2bc41a286e5026a1e3c2eb8317183a14fa07fc70910d502f645089e707b602f4369896a81bb10dc42f40bd8936127c4ac887b0e260f2c0fa855104ba098c1358acf0406394422d81788017012c1ed80ad001a260412e80bd1b72002c33e8c1d0cee372c3ad87090cd613344358bff01ca2cb2005c00d00960f6c6dc825d046e01845ff800b08ba20142188678817b012c1ed800906621c4c4c0825d023e08dc17780ad009a398c00589e908ba2a3c20a843111ae))))) (q (q (q (ReplayFast.packedGroup 6 0xf42ca83cd011639b407e812d023204a4604891f108e10dc1e783bd110604e449a8a3102fe0874033403d8e1201d40458733010200f449a408b8ba6021a040c71307360f343ad8e6d10d205ac1f28727071229c464d8b8507821cdc52f802513be170c60e891515c101d63898595079a39b407e812d023204a44318c0916f2211c441893500b6019c03188330b25012e2f785bf03cd00f6045829e804f0044005800f000e003402587090e6605ac01e898d0b2a21ac013404b801a001c399800f002205ac01e800b1b7239b43ad870910d6012c0408cf91dfa145c5788ab108ee201c1a280c70fb60dda025c59510d6234c03a87ad01fa04640948847015e0cc41e58185046a014c1f482a30cce075a01ec3db00790046005800f000e0034052804b012a223c4208011073902562ed873307ba1bd46dc818b0e1224d4218874d01ae211a025c007001a0294005800f0a320c042ed8db903161c2404a804b1269029600680070016003c05280a70ba60e72053c88f10da0e72052c3dd023e1e6c11b825d14d21dd4046832b1261021e736886c803b00744428899025a1eb200ec3df1205003e003800d001e05ac044801d0bb6088404383cd013f2c0c37788e7014d021e003800d003a003c0b5808910a2002c013c2210bb6239c1bd81a0803b0034003800f02d60224005801d05721d6c0138437013e127c166851715e2299423b86a30dca029428b83cd043a021c06a40a58d8a123447e885116821b1c058409f804e05ac044885111fa10744838901013e23ec07085ff050a0a7c5e8897d06d2023411d8122813f0f343ad8a95083a1c9c1e087370b86019c10e809f04d202943348cb708ea333c1c8813b02fe03f4076854f0e06166c78640a584d2028c54a88071372180c418813b1d5e139a043c21d0dda191c163813680cf0f343938737078221a43ad8a95083a019c134808700a20db462586e713720d241a7839107ee03a40774087844a18f41a2805193be1e5c5ae8cb6804f05ac044885111fa0f343ad8a95192e23e4028872700b60e245388c9b004e0f0457882cd0a2e29941ba8b4108fa1b945d9825f18f6154c0524051857205ac1f1805111f5009e48088f9192e05ac044885111fa0f3420e89070eb61c9c02d838914e2326c1e0816500ce320c1d782691a26277c4dd80ed04bd0076006800b000e003c462801d078a364421b8086803b231400e8026810f259c115823b162202e2013c8fd10a2009c47d80870102145c1a28134810f220c21885c30ba6241c25b80871e0204ac41e408783da079c049897c80eb087403a408190da0682013c8f9192e05ac04488fd10a21c9c1c48c9b0e6e01d40138af10a2e0d1437283510f821f62013c85102d6022447c8c9719361c9c39b8075170a241c1e083890eb623f44808067010205941d6817f0306105c01382d48103199c4d588790cea14cc363860280eb089431e816680cf1d6c04f827b183a08941a289de801f001c005800d001e01d4444806715a223ec218874d0bb6372c13488fd10a21ccc3ad8efd019a33e2033c2b9010e08dc2e185d300ce241c04680930242235c0f3845d0dc608340cb81930b520202043cdcb04ba09a4130808680a3014405640759112003c00680070e66002c03a85db15a23bf447d84310e9a214447e8dcb19f21d6c13480cd8022241c06580cd12022bc4473847704362d02066c475093e16a4301854f09be14540f286e50b76265a065c117024a20f203ac007001e00341e283d7192e002c11b885111fa23e454a875b00ea097413480870b86174c2eb8067120e0234049812111ae079c0cf897d11f61c9c1c48a71019611d417685a90b3a240439e8517168e0642065ca950cea32dc37e8a75100e202440788310f461f5c273811105f22d0462e80f2810f1d6c47e88511dfa1cdc436873f19f21c9c483847511f6103409088830fc21f8c3be878101ca11dc41e8133120101d63ad88fd1b9619f460e8a4f100a174c2eb8475100e203c48388310fce0bb420685a914e2240436a8a3680cf170c2e981ed0242241a007c00f1112002c4628067000e2b44006400f801600340078075010e2222056c431096e117204ac8d3126a10c43754087846e231448386eb0242018446b80950a4e02343b7407583c62222028c369053d003e003800b001a174c47e886c800f002c006800f0e0e01d40038595079a02b40288927086e0ef409c8087044205fc08389e8810f27a41e68051124e10dc77182870b2a02b41de81391906256443d80870732247412e8b7b0cfa3074165899308fe0db467f8560810f14e41e682870b2a0fe40b582b912b221ec07e8e511c7628c40bf824911060ab41f9821719ee3092028c05113ce256443d8539010e24f4441829f1ca2022e1b4823b011502b61e78927015a01464f483cd04421654581895910f617540838bd300a102b61e78927015a115c22c89e912b221ec29c8087127a220c14f8e51011502b6493882f127a21ec4ac89e9010f0f343898c9b14e20e242ca8dc3015a0f44291887f051620ac062810102de076c4dd816d010d03165ef8e3b18362af45248d13183902b66e18a7108f2162403182610b72361452488ba800f002c007870700ea003445083dd0e12262c00383c90159001e005800f0e0e2284006870913160f7400380ad924e) (ReplayFast.packedGroup 6 0x2b42058407047a022c49f833100f62d7c2e585dd1cda02fc04a8d45090203141e5850d181200460a28141027a0e5c037837304c60042062c00d000e1c34056840b080e0f6c11e808b00f62d7c05f80950e42210444680c51136031c05e845c818f10543f883a30ea202ec51040c5800e1c340068721019901ee24d823d07b615c42c78b6d111a125c05e845d00f61fc205ec38506fa24ea045c007001a1c8453c405780d2015c46285391202022c04080bc80af015c46240bd800e0034390870d056e02b420584071112022411e81d911f60d0427888f902ca025428680fd0a9e079c23a8485090e06e40da867d17a220f412e88f48117003400380ad080e214447e888911f605cc5af82e9051e171c18b86d10d9a2b341a0850f11f1015e003800d0e421ce4003870d001a1c8403480570816101c42888fd1112022448388fb16be172c2ee87df0902150c01b8095068213c447c80d30a1a098c18b81410023305c008406980d21c2403483dd001a001c03980bd119e02b420584070116232205ec007001a01a4039824307ba002405e80ad0816101c4c0890b023e24bc13881ff103206d40f380fb14f6169c0aa83b8817b003446f80af881602b60038a1d001901ce3908733170a238c0124069920201a403988c480d301a44624073800e0034390865900c30f840304069920e001c386800d0e42015c12183e100d22d7c2f08901006e16ac03e803500e6126c01d813909d22bdc4844069800e0034390805704860f842b8890100d219640394069800e0034480872100ae090c2ba83e1006a01a424d807d0ae23a9c274406987c2001c00687211212056420c86a080af2e144834037800e015c006c00d006e01a41338a8f13d101a601b800d00d2236c1ed86d313d102ae5478b4f04ba260204ac0ad000d02162728006806f001c042803704ce0dc404a88d9079a0bfc1658e6d0137011c40a4095800e00dc6f28085001a1c341ee870710f625644b580a5124e115432b8993015602a404a812f131502562ba818e806f003401b870711b500de01b8085001a01a44b58927127e020433380070d9a293c1318d5b0cea1b9c3728179053211fc1b98816806f0034034803713cd01c612182dc806f01a44b588db12b221ec042800d000e1c3401b88d90796163c063849b00e2264c0a288b1015e02c2038c00d0736167c04a825d15d62b3a01bc53907b6090c46f85ab00fa01c40a5883b01fa39e47318037132615d46a28a6d08ea170c04d40b18b1e0f2c685848d101902be30b874b15ea108437383730a050256003870d14d20332042c00d000e0254383887b12b2238c04285d881470dc41e480a30086011c1684095801a025403488db12d6249c49f8009027e0bd204ac00d000e1c34001806910f6256446d896b11c6264c04a88a10b2a0f2c223850f0aa202f40138221127a17244d387f919e6130c20a817907462f8204ac00d000e000c4c988e3007607fc04a893c815b1b440bc40698e0e0036034890f001a23141338a8f0d250036034890f001a214447e869305ee127c003870d0b1611e442d85c31a8a2d3c33a80fd047a1bdc0f681e70452198430282110ea2273c595400d91fa214434980070a2e1b943648bb70aa216445478029001a11e46db826304d620244dc84ad0f1a04040324069815a243c034869310a223f405288f905ee240400388150c662222052c37104ce001c25283c9102a2edc169867d0c4602c2034c069015d020600386cd0cce293c37380a50dc901a6462890f015a01a41ae88f880d314e446280071202243c47e8851015a1c341cd80c511b2022427880c70936034c131826b010224240a2857715ea13cc2498d211b5201a2040c0070b3e125c34a80810d8a248c37285110971034e42888fd018e001c46289010e1a29a45be86770cd6033448484cb124a0514210880115e903362cf869c818f001c38686cd0cce293c43c89ab0dce1b9433a826306e6138428f8aed0592204c211826e818b0e6c46282f71202078c03e85ab04860d640cd88fb012a126c34788d0816334840118e44815b02b442888fd121e1a4c042c37104ce001c2c38029001a212c54a85e50cfa132444a8551176e12043ea86d119e62f8417e85130109028e13380a3094902b648080ad000e1c3442888fd118a243c47c86a9001223ec44480890e5a30f461b85510f061f1c058826304d60a646ad86c30a0624244f087168163001c0048889149e19dc24d86c30dfa15f448440ad920202b4057cd9b120d02b600380030736161c0068e6d0aa221444628909088e00a4051826304d600ec27888890a1e08e4101403b87c21b642d1822f00760412051c0070b0e39b40148551001a29a460e8abf186a028c58c40a78e322b0c56d4095800e106c04a40a58cea09ac1b988f0813f1c843a786c50d2902565fd8006811716ac11e811f00e601e41cc827f04ae2712040c695080206f41b086e080c308dc0304075818a087454f40678e061d241d5404b8e5a1a1a01ec11f025a2262013c1b309b62912008c78113721ecc0d68bd6801f04e46bd8e8c801b17440db400b8c62012c4a24007801a001c00880270b2a0f3400585db0442027a005c011001a009c003800b001e022c01e80670d7e0f343ad8437079e3b8c5ed8399050e175c12e83f90cfa30742b9860280cf)) (q (ReplayFast.packedGroup 6 0x1c84386850d106604e41cf890915b61664574407180d2015c038808101070f343cf4081800e28745af840903a607543cf87af02fe219409c8901125e01ee1e78a2880e3015c0388073879a0f244454071800e015c50e8b5f03a6075454a8e6d0f3e1ebc4328b0312320d9454f405780ae374a02fc88300e5015e02b805f04860f840a5807d00e2003400380cb00223a6c213405f80d201ec38483d500bd01ee03d806900ae02040038709111223ec42888f9148a01640b2407b801a25dc03d80818e1213c203dc00d12ee01a40038057056e28745af87090b862224044885111f201640b2869f0a9208f43c4807383da153c0f38093036a11c202bc057132a16943848d9b048600340038a1d08121bac01b88fb0fe21a7c065877a80df0bdc18f405780ae01a63848d9a80af1c2402b83c509e2017e0038721001a25dc5af873911f6170c204823d12ce105448d8b91011a073c154805f03da16643c4865d01b6109a02cc0070e1a1c8400686670d9a35ac1888c1e80af001c5af85c30e421ce4006888912020224428803700ae166402f88fb12ee1a7c47c8059047a1e240f681e70126110a02fc9091112003400384090cf608f447c83d512ce2aec48d8789041d015e01b88511202001c5af85c3001a015c47d89770d3e23e402c823d0f12243202cc0071cda2d7c3908739001a074c0ea85e30b9e05fc0c2853d027a017c02c82b500de33cc61a8a75049a1aba02bc8511202001c3868b5f0b861c8439c800d081208f402b865d0c0a06cc56d88f9082a259a02bc0070e421c3439c840900662d7c2e1800d0a2208a437681ed01fa30e43ec805f19c900de48080070e422abc0bb890880472c2c2b6856680230a8c213400d801a00441338ab7081619f423a80370a72008c03d855f0b4a228a011c0370a72004404a800d0726099c71a867d0bca2a547368de506e2028c5fb875b0c06201c01187c5158d00de0088267001a001c01b807300ae01ec44c8a8f00d101ee00380111cda0dc413383cd05fe026c165406980ae001c006803700e6004404a8bb70726099c71a8a951cda37941b888991082172c0528abf0f8a204c14e82a680af001c00680370e1a004404a839304ce38d42f28a951cda2adc203840b0b860dc408f823703da020c18c82f105fa1f5426485cb0b6a24d458e8ada806f00440068007176e0e4c1338e351cda37943908851120e2e1454788150b9602944448abf11f2204c5a886568023001c0068011006e015c5af89031092232c23c80ab0b9617743ef888480af00dc384803707b60044003800d0e421c3403980571dd22d7c39c85c3010a102c36980ff047a39b404a89350682247c0348899079602f407e8119025214345ff884702820924185893b01761edc6a98a4880d3047c4c080ad03cd015e003800d006e01cc00885710b2e162c2bf8899130a090c057889907b600f44c0819702aa2ffa01bc8c50022127c003800d0e421c3401b853900ae3ba45af8739010a102c42888fd11f602541a088f900d22224278807b047a023c48485991222020407e850d027215ac302862508322b6a047c007001a00443868b5f00f60254390873908160514286808f013e1bf429a83370cee043c13187a0813f001c386800d0e421ce42ae855b0e961b9c37284a111ed023e003800d0e421c341d18751099616d437f838b01170e3432a4081801a001c390870d00ae1ce4205801116be214447e80851dd223ec1a088f9006e01a444484f100f608f404a85c3093e020448481450a1a03f44864081801a001c390870d00ae1ce4205801116be214447e80851dd223ec1a088f9006e01a444484f100f608f404a849f122203f408d8163025614342398139054615ac302861f0c4a23fc56d89cf0d8a1054175817102a20b8c170865117a20c2c05c808f01c501ee2e385d70aa2145c2878e4880d3004424f800d0e66001c11b848911c62bc41b381fa80af02240088591006e127c00680af132900de0088007001a1c843868ee916be1ce4042885111fa241c47d8a8f1b6e326404a84790b960d04131826b062e19d465b88f913721bb437f880701ce146c3e28ac305360eca008c0570e12015c0348007001a1c84386807300f6232c42488d3110a163c2228b5f0e7208f42e585dd080e1f7c4648037012a150c008808111aa031c22e836701661bb460b88070ffa204c249851f15ea02ec09c8145017210f4463408180ae001c006807300d201ec4698885002221245af85dd0b961f7c23a80370e421ce420388c9088a08f4467859f092e02046cb842b14520584157845d01720364504408180d2015c03d88cf000e0034039859f11a62214390870d0b1e2d7c42485dd0b961f7c2a18095006e111446388b50f9e1432008c007001a1c342c78b5f109217742e587df0a86120404a87210e72101c22288cb078a0f3c2868011118d01ee003800d00e61c8438683db00f6258c44c8081127e247c39c83cb0816101c5af823d126a170c04a809f01161aac28680fd017b079c1cc80ad836a2ffa045c23d0936022a04fc23d09361c34367808b813e02f4611408180f6001c0068073010101ee1ed8007001a01cc390870d00f621844a0889311ca11145af8739047a172c2ee840701161f7c49780bf012a12041a0891907960044286407b87b6001c00687210e1a) (ReplayFast.packedGroup 6 0x34019800711d2264c4938bef0376057c2d98497123a04c42b3802d0ca2158a02bc5df0b9a001c052849f00962364083858f00ae01a2052c04b11b2041c2c78069079a31546048041169e0262034c07300d1025e5af800680d3010402588d900d20f141e5809701321c1c04fc00d000e027c46d409780821c1c43d8959169d01a60208707009623640038097020e163c006804111b60f6c13a8d45090201a404fc92712ee24f43e5850880d3003446d837f1812127c003853d013e01a422e849b095e0b9c3f88287175e24f204bc0410132012c46c81070b1e302462a8b4e808301cc02588d9000e01041e681070b1e025c2a6847908fe3b045608bd314da31546e1800d121e240448482f70b3e028c47c81bb1042371c37185b302720ed4593817e8147001c1e68c090e1a2a540414097812e127c2ef85cd00962364083858f000e010402bc3cd18aa314c6048dc3152a015c67986e50dce147c1b687b48083010402588d9020e163c0038ac1012e29b438688c51212167c6e3869c8083012c02088d91b22368c04dc35d121d010604b804b11b2243c02088f906ba2312020c1070b1e001c6a2848105ee302424f804b001a0e6c29e8069013e010420a809b0162126c462409f842e27240c2833d05a9026e083858f000e31542ef85cd0e1a10541d18807104e315c0d98e23176223ea04bc04b11b2041c395404b80e6012a040c007123225940ad82a117de214c741404b812e001c025800d07ba090c38686d30132027c38380810792249c22a89930aea007c536891b01fa394c48e4081801a012c04b86f507ba1b4c04c809f0e0e256443d82430136264c141852d0aea29b4730883701fa0e643b9825d002a014c49382cf0516020204fc00d00960f74003870d012e1b4c04c82430e0e028c1e4892708aa264c2ba801f013d028e006804b04860f7438386f512b221ec2ef85cd000e1c3404b86d30132026c4c98575003e02240338927013f246c5b4897308b9019e003870d1752019c4048a950cd21ca4639808280cf15d4003870d0ffe3c1c033409b8b56001c0068835124e2ea424b8771004e159c448893d0c3e221a04cc70712d5025e003804b098a01ae006870707ba090c003809711b61eb41bf82750dd639e41af809912d600d403582130482112204cc70712b221ec055404b80e6026415c800d0096130448782f70865012e04c80070e1a003404d8283121e23f442882f7086623e45d48365169e240404f852d0aea398441b80670fa20204335826107160a2c60e825300960bea040c00717521c34040808280cf15d429680070e1a1ffc3be84930cd60e2c14580671989027e17b800d086623e4003890908de1dc40138c9d11f6248c0df8bd0813702640038243001a170c48788fd10a20bdc219874311f232745d48b4f152a11bc48089090b5615d432f80890c0a227a04cc073001a025204bc24300120f5c46d82f70fdd025612188c5121e0f840374089821630c2041c00713721ddc1d18c1706ea2b0a040c613113d01ce262800680d3003400386670d9a26ac2994057820e163c3868219191632d41d189b88067015c003800d00e600cc12181d90b4a048402f8961078a01a41eb870909ea3a2c39081e7033e228c23a89950c6a19f442888f911f62a5465b825d04d20d945d78671178e0a1c17880e504b620f2039c0070e1201a4041800d01021c1403480330b4a015c1aa80071b56127c15c8539000e18d438488fd10a2130447c8b5f0bc6173c02a825d04d201cc065883d0a9e039423a825880e70034038c07300e1015600383650e1a19f460e8677100e180c37f80550f2e2b0c78a80a680e7133c4434071801a0c14038833900e60cd2040c08100d2001c384808391f6102450e408180d2001c6d5800d00660d54034800700ae1c3412185a505721c2447e88511202130447c8a1d16be072c2f185cf03aa0d9454a808f0102020c2a784750cfa19d465b82690dfe1bf44ef89b9028e03ca041c00d006601a42d287090e66090c0658305110e1d342018a130b7e1b04114865c8103197c32d86050d92201c053407386d2025a038c00d1426221a01bc991107d00ce00380690e42015c38682b9001a00dc15b807103b208f438488891b46022403988f9010223ec0198085010604e428680fd03ce355c07c848b1289020e11e81d9056e020c3c481e703da153c049808d012a11c2042c0070d9a293c1df8d5a81070ab43488c1904a2246a040c05f11061e22039c0570572368c0ec82b7000e1c340068ba906ca0594522850d11f603f402f4071810601c41cd849f000e1c8429c8a1d16be10242f185cf0e1222247368a9503aa074c003870d10a202245cd85491606314c36886c9137204ec02840718f3e001c0398e6d152a28745af81d503a61c24044848f11f100de03480070e42015c15c800d0d4601c40ec823d0e1222240448901006e020404280fd1222079c0f684991aae024c04686dd107a025648d83c3035e12ea042c08f00c60ae46d188510e1a0604432813903e602143db8c3711f5023e1ba8098810b0e6c1f2842b17360f0c36882870285020602b800700d201c438488890572368c01b8089047a076400686a307c623e404080fd1222079c24c890910e219ec20a88fb08ba06c43714081800e015c15c8da306ca2a54480806311fa))) (q (q (ReplayFast.packedGroup 6 0x2ebc0d9876d08de0a1c30286c50cbe1a6c0f04015800e0ae4006890f127a0f7408f879b002a249c5d48a45175e06cc3b680d102720a1c30286c50d460dac2588326805f009411e802d00660034017803f051200d42fc8958807f08f42158683095601ac1e7870708ba245c37181b103d100d6017839b000e00b446c858f1b86009411e870d00660a242e185f909562f4c43d893d0d4a1cb461b8085152a216c41287770f0a11fc35a880f0f2e107c6228615182a069c102402f804a08f401682b9001a00bc47e890f07c600d417b844e805f00bc3838958805f2364012823d006a1c1c493858f001a009448b802f0b8612ac2f687bd10b60c24443876508ea271472884d91b4e00fa017c00d004a245c11e81ed008203f40174041801a009448b8007005a0d945d4823d008207b407e858f0e1a2cdc2864041827205040a2821f0b66264a01ac007005a23642c78dc3004a1c34019800d0512170c2fc8bd310f6249c49e8a45175e106c1c48c9b0eda0a2c416402d805a009411e8055006a23140038721001a259c20a88fd172201bc16c8900806b01041e28055004a08f4006802d09e2130437588fd00de00d4480406f801a162c4c34035801a01f401a814b0b5620ec109811d107a01a43f540418082001c02a802d16be172c2ee88c51cda001c012823d001a00b44b3897711f61f2c1368900808300b4462804100aa001c7368b5f0bba172c3908739004a08f4016800d111223e4029826d07c210344808bcd0069010602a800716be17742e5802d000e39b43908739004a003447c80530082103202ac025047a00340168055078a01bc0dd82f7121d01be1e284c100de243a02ac02d118a00b404d800d005a025401688d900aa0034012890f0bf201ae11e890f14160c4c64e40558b1e001c01680250e1a003474588fb0e5a30dc48782f7016e10545c883a30ea201ac42d847f090223e43968baf1c2629f4127805480d7163c0168025001a16d42f3847f1c6a351433a8109020219ac42884d280ab06cc02085b70ce101063868054805b00b4012823d001a01041e2806b07be047c4c088cb1092395c05588cf0b56065c0a98155175a23540f385c3064901ae02083c5000e00b4390800d004a1c1c11e806b00e622143d6827512ee04640948071109e25442e1898f112501ce012823d001a1c1c003802d0e42010403583c50e1a163c5af87390b86172c2ee86d300a602fc2068d4507ca30dc29d83ed00e2233c039845d06ce1b9c366845d0dc61cc41de8199108605740f38129103d01ce42480071cda1c345af85c3004a08f4006841512362b6c1d180bb0a4a073c2a581950cb901c6006837f0f5a09d44b38119123610d404681c3114901ae1e2800d000e0cc41e588b506fe1eb413a845d023204a420a884f014a0d7c22480a900d20fa4173807f1722126a034c007050e356c1514041805a0034012823d000e2d7c2e1804107ba0f7c08f89810da6233c0f38e570b562c3a020c007005a1c8439c800d004a2d7c2e585dd00a6103402083cf0da602fc03488851082224c02c893e80d3001c3868c371cda1c84012800d0b1e302461c850d0a6604e470883d907790106003802d0e421c3439c800d004a2d7c2e585dd00a61034736804107b6146446380558cf6326c52281b30eda04f40d54041800e1c8439c800d0b961774029840d07ca010419840539cda003400387e10fc61efc3c08669183a32dc36486af00561ee2020c007001a1b4c020888510822234449837f04ea01645d7849b1629010600680bf0da6163c6048d4500b2120429d8041119224bc1bf87ad04ea126c08c812905ce0a8c4964041800e39b4390870d186e0fb453e402d801a1c1c03588d911b61eb41ed80fd005a0f2c04f802f9b6e0262016c06b11b2001c2c78025047a0034386887b12b2236c1bf87ad07b609d422e80fd1ca2105459b824917220e8c3a787510d3e0a8c00886c50da23144620893d05ce0c9c02987010a6230e424d848d030a29340648098804b00cc0168907005e00cc016800d004a0bdc4c58041079a0f2444c891f06aa0d6a025c0070d9a293c15e8ba68083001c0168033004a0bdc4c58721001a00bc4a4886b0e1a1ce45af84090bc6173c49a8085152a010412186f507ba0b1448f83650096015412e8399022a01c4423404b800e023c0258415084611746798ce68097001c56d83a30a0a08041d686ff011501060168033004a0bdc4c580070e421ce42048935005e2a540428b5f03a6173c2f185c303aa00344a4886b113201a43678073123e0f3c020804a80e7001c386886500aa09a4041813d1bb60afc0bd406983a607544a485490272123c03d891e805f00b40198907005a00cc034898b11a600340398899048600bc48586eb108e105405140a5801a09d41f540a3800e1c8400687391722102434f893480e700cc0168069131601cc469800d0796247c4bb835a80e700b40198907000e00b4019806913161c8400688d306fe2524435870d07b61ce402c8b5f0812178c2e7893512ee215c48f89c91406117405d841510ce2b6c1d186d119e6201c1008e7080d300cc016805785ee2072016c0730059012e3988245055501062158453000900b6052804b11b2041c2c7806918aa370c0208057158229b441b854d1d8238640518475005a0f3c4bc402d8e0e) (ReplayFast.packedGroup 6 0x38ec55e40338f8a1e5c02e83751899003e003870d000a161c61e80091b860f345d78a45027a003a009c1b514f602340094011800e1c3400285870012370c1e688fd002223e200ac0070e1a00142c380091b860f3400f887b12b2249c008c50f06ca0f44145800f02020e3403a400f800a21a44dd4009803e23640078015006e00241fa400f803e236400a8011000e1c340028587001a003c43a8c9100660124021886f10a212a422a88608067001c38680050b0e30f461b80890baa1354634883700521e5c010cecb157d003e00a83d7000e001400f800d11c6003c33187ee802b007c46c8015006e00b400a8037000a161c00885d518d2007c2b480210e0e00ca010c0050b0e00442ea8c69004100de0f18005000e007c00688e311b6243c1bf87ad04ea22042338e79047e082c034825a802b007c46c801f002a005e016887a802b005438380050b0e001c38680110baa31a401480890572135441b88f90982000c01e866506ca2d6200ac007000a161c00880890baa31a441b801f001a238c493890f113a0f2449e86650565004600f88d90022001400680071336238c383885111fa001c38680050b0e003400883d71336238c11b86b9192200a461b8c3d0e8a11741b486e301220a1c6ad865680230044003803f002a1c3400b872d18ee3224383885100660086002800d03b9005e00a8c89002a1c1c428800d0022005438388c506fe08dc47d86eb0fe201dc04680e30a22001c38680050b0e10541d180b5007e005c62a8e3b1836201c3c5803308f212b4545802100c900ce00380050006111c46289090076240200bc011046e001c002803f0006003400a80fd005e00cc072804103ce170c2fe85f1002e00dc12e89810eca23ea01bc0050b0e2c5c7058036808306d4648403383c608dc00680050e0e231447d890906fe1bac019842d0fe2024c13b806d031a274419484b50a4d00de00380050b0e3074014810d0cfa1e9423f8780802300fc01b8010807f009c4454037800a001c3868c370e5a007c006800307920e245d7876d0366106c522828b0d9218240fc867107e20be420987cd0fb9004600a80070e1a00142c3800d191200446188c551c76306c01b8027000600f40168082807b00f41308abf0f4d00f61e4828b0716053201bc23701ca14c42a385c312663244019c8830e0e20f2008c015002200b6383885080230054644802f00220984134800d1c1e00b407288f90dea00da017c70711f900b6003870d000a161c1e4836504c209a40148e0f01d6039c29b83ad0576108c56640118022010c023885507920b3a008c011004f23e41ee8330802308dc0028587162e03f400680270a8a170c0f6808d00223242013c007000a161c1e483651d1200a460e847f0a86203c332878717962d047488648804b307458b86190cf9005600f8007000a003447188a1124e006411b88db079200fc00a40138476004a00fc0050a16001a008c85712750016019800d004a007c11e8011000a0f141e683c91132241c40e891f007a1bd43cd8273108e394c06781fc800b0094019801f047a00340038005126a00b411e85f914160dbc1d48313128500160028011004a00cc00f823d1292003400380271316241c1ee879b04ba2d7c0428c1d0b8638d4020880b123e16d40d94027800a004415c80250066007c11e800d05ee17e4505899b06de0ea448f894308de254a002c01105720094019801f047a001c0068005004e00b64c58b5f0b86241c4418ef7005d009e11e82f70bf2282c22783230311001600880250066007c11e8007000a3c7c4c54005847a17e400240118066007c4698025001a00441ef89068023007c01988d3004e00440168906805f07b40f38093036a211a016c00d0066007c4bb80250f5a046409480a5108d0046019801f120e00cc00f88d3004e262c006837f004a08f443580070f5a0f6c13a81190252117402c8b5f108e0a8c2e1801106be0b9c0388558804f00cc02b801f805a0094006823d004e0f141e48331003e0154215895f08b9007e0168027001a00941e283c906620f3401780870b8600b4013806710a2003401283c507920cc41e6802f000e1c8411e82b90e1a0ec40258c99003d019e0168027001a00941e283c906620f3401780070f360974547811f0dea1c8411e80670082195c2e18079064a0202033c0071ab60b046b64055806600b4013800d004a0f141e48331079a00bc0038721047a2a72017c1bb05ee2364487811f0f3624740a982550dbd009e01780070e4200b464c8025047a00cc39c8b5f1cda2a542e185cb006a15e40168007005e2d7c2e1808507621c8464c8025047a003415c870d004e0f5c0208851003f007c35189010e56069446680fd01ca07b4049883c803f0f5c11e8835121215d400f86568083047c0f6808d0cad009e0038025005a00bc3908c990e1a1ce47368a9516be172c01a80850762010442888f9010629140a480e71212009c3954041800e0094016802f0e42326438687391cda2a545af85cb006a0ec41ee879b017e0cc4369825d083629140d9867d183a384c60a854100ce0b6a01ac00d097a003400387d317821e02017c025047a00b4006802f006a00fc2fc870700d500fe487891707ba047c00981b5123900d60038025047a003415c801505ee17e4505899b010a1c1c47c88fb193a)) (q (ReplayFast.packedGroup 5 0x48411b800d000a001c48488fb0b3a008c02f40178012001c44c891f1752005a005c0090016006638386928017002c00c801b0f3d007e1ea88e30e39006e006800f800a003c0034019801600340048005000e2264007c8e31335002e005870500160024214400b801a0024007801d1112001c006800f000a002c00ac015118d002e0068009000a001c00580150139002e00380050006005c006800b002a2352005c237024200140058006802f0024002800d000e234c00ac8e30031003e004800f10d61c24428400f801e2284009888a801f00241e38237001e002400280070026247c4908121001716740058b5f0b862432009c005000e0f24390870d0e720d941e08a950eb621a401a8c3d08361412008c8e31039003e0028007000600fa004c01f0022004c0078009000e1c340028587002a011402480a1109221bc6bd8aad0d860744430401580260e6c00480070e1a00142c38029002a1754110810709aa2b044d3897b003633cc3a787ed06861b9a00ac0150e0e001c0028587001a004c00a802d001205cc00b8e3b046a006e003870d000a161c61e8c370052003c00687d9182e277a00bc00f118a001c3868005001a004c00a802d187a1cb400481090202005c269824b07da356c29681d112121b0c480401780120404003872d000a161c014870d004900560068013001e007c002800711c6236c1ea871c8027007c00a80170012001c38680050b0e006c00985d50442041c26a8ac1134e25ec5538005000e1c342c3802919e61d3c007800d186a10843ec8c168027006c0098707000e1c340028c3d001e002447c88c502e6000c3b68baf12121b14366804c8027006c383800d0036003c00480070e1a00142c388f9118a05cc47d80030a1e2424441801301fa38ec010825d04ee2b9441e8447120203dc07a8f0114f61ab420a80bb0c0a388a010c0070e1a00142c3800d001e231400980fd1c760dfc004817300520ca44018bd10be206e42e082350c0a130a009c37f0026024c13b81f106522f442f880c08027220c009883c803700142c380070052003c004870d003e0034471892711b60f2c287890f11021eb400d841501fa394411a83a31c7617545608c34801f007c00a8017001d005600f8011805e2562007c0110736001c00285870012370c1e6800d0052003c00a802d0baa20dc1108107181637fc010817f0c22053a016c70711f610ac217868307fe07dc3a688b3127606d4371883d00722f4200ac01f000a003400388e3121e140449e4011802a00b400a87070021003e003870d000a161c004849d0052370c1e68c37187a003c01980210a6204041c8886904be) (q (ReplayFast.packedGroup 4 0x1c24003800b000a16541cd8851093a025c42880070e1a00141e687210012171c2eb801b0cd233d454a867704d2003c56d8db3001a30f41f3825f0026018c00b88250eee1e74168857b0f2d005e07880ed1461004e0028a95079a1654004801700a203c4641400d800a0f342ca800d081a1f7400987e900c6295c212400f90a2001c00283cd0b2a181430686390032003c3fe806310ca2c343bb401b800a175c2e38851000e1c341e68721001a1e0440488070fc61ffc00c8db30e7200cc61e840c8033001c00286050c1a18dc24a8187001f24244a28900800700040068709000e001400f88c48003003c303800100060cc446383db11f1000e00580010005004e00487e10fc61fdc3c08669196e19dc01584828007001c00283cb0a1e000c39085950e1a00240068739012e1d6c1e08053081a106c61b81b31ad60e8c70982470c72030c018400180021c2447c40018016001c00287210e72004c3ad83c1152a21a40008a830069005e0048a75199e19d2007c009000a0044003400b802a00242af800d001e002c00ac0090031002e00a800b0f3e005a00ac00b002e001c0068009000a006c00e80150006048411b8005000e231448480610b3a013c011890c802b00340028015000d006e00580170016001400380270006016c5f5848d0e12) (ReplayFast.packedGroup 1 0xa8009078e001400085db012d0006004800112921c2447e40018002002421487050003000400483c68003001c002800100120042000c0010006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2288878 : (runProg 6 (evenMask 217) (s2288878,get4 s2288878 0) p2288878).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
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
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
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
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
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
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h32 h50 h54 h56 h58 h60 h64 h94 h96 h122 h188
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u114 := (R u50 Z2541 50)
  have u52 := (R u60 (R u56 (R u50 Z2658 50) 56) 60)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2288878 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3649,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u7 Z723 7),(R (R Z1497 u94 94) u125 125),Z2379⟩,⟨⟨Z190,Z3938,Z190,Z190⟩,(R Z914 u114 114),(R u50 Z1732 50),Z2606⟩,⟨⟨Z444,(R Z4022 u26 26),Z444,Z444⟩,Z1051,(R u37 (R u7 Z1962 7) 37),(R u57 Z2928 57)⟩,⟨⟨(R Z570 u140 140),Z4130,(R Z570 u140 140),(R Z570 u140 140)⟩,Z1220,Z2232,Z3324⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3706,(R u1 Z38 1),(R u1 Z38 1)⟩,Z771,Z1571,Z2411⟩,⟨⟨(R u7 Z311 7),Z3958,(R u7 Z311 7),(R u7 Z311 7)⟩,Z945,Z1819,(R (R (R Z2695 u114 114) u120 120) u124 124)⟩,⟨⟨Z479,Z4042,Z479,Z479⟩,Z1105,Z2048,(R u57 Z3106 57)⟩,⟨⟨Z602,Z4167,Z602,Z602⟩,Z1352,Z2256,Z3412⟩⟩,⟨⟨⟨Z88,Z3895,Z88,Z88⟩,Z802,Z1594,(R Z2457 u176 176)⟩,⟨⟨(R u7 Z339 7),Z3979,(R u7 Z339 7),(R u7 Z339 7)⟩,Z975,Z1869,(R (R Z2802 u114 114) u120 120)⟩,⟨⟨Z499,Z4079,Z499,Z499⟩,(R u7 Z1135 7),Z2128,(R u122 Z3201 122)⟩,⟨(R Z649 u69 69),(R Z1392 u123 123),(R (R Z2325 u105 105) u125 125),Z3495⟩⟩,⟨⟨⟨Z160,Z3915,Z160,Z160⟩,(R u50 Z868 50),(R u96 (R Z1655 u94 94) 96),Z2485⟩,⟨⟨(R u71 Z370 71),Z4000,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1011,(R u37 Z1906 37),(R Z2856 u120 120)⟩,⟨⟨Z538,Z4104,Z538,Z538⟩,(R u71 Z1174 71),Z2201,(R (R Z3259 u123 123) u125 125)⟩,⟨Z689,(R u96 Z1437 96),Z2348,Z3601⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3665,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u71 Z736 71),Z1510,Z2385⟩,⟨⟨Z284,(R Z3942 u26 26),Z284,Z284⟩,Z918,(R Z1761 u114 114),(R (R Z2616 u52 52) u179 179)⟩,⟨⟨Z455,(R Z4026 u26 26),Z455,Z455⟩,Z1058,(R u101 (R u71 Z1988 71) 101),(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨Z574,Z4135,Z574,Z574⟩,(R u57 Z1248 57),Z2236,Z3351⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3753,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z782 u32 32),(R Z1578 u32 32),Z2420⟩,⟨⟨(R u71 Z320 71),(R Z3962 u26 26),(R u71 Z320 71),(R u71 Z320 71)⟩,Z952,(R (R Z1842 u52 52) u164 164),(R u37 Z2714 37)⟩,⟨⟨Z483,Z4049,Z483,Z483⟩,Z1112,(R Z2060 u120 120),(R u57 Z3116 57)⟩,⟨(R Z620 u5 5),(R Z1362 u155 155),Z2264,Z3425⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3899,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z811,Z1605,(R (R Z2461 u64 64) u176 176)⟩,⟨⟨(R u7 Z343 7),Z3983,(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z991 u148 148),(R u37 (R Z1888 u5 5) 37),(R u56 Z2808 56)⟩,⟨⟨Z509,Z4085,Z509,Z509⟩,(R u7 Z1145 7),(R (R Z2141 u58 58) u170 170),Z3227⟩,⟨Z656,(R u60 Z1403 60),Z2333,Z3505⟩⟩,⟨⟨⟨Z164,Z3920,Z164,Z164⟩,(R u50 Z880 50),(R u37 (R u1 Z1666 1) 37),(R u57 (R u50 Z2493 50) 57)⟩,⟨⟨(R u1 Z392 1),Z4005,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1019,(R u101 Z1932 101),(R (R u56 (R (R Z2882 u52 52) u54 54) 56) u184 184)⟩,⟨⟨Z545,Z4109,Z545,Z545⟩,Z1183,(R Z2218 u105 105),Z3293⟩,⟨(R Z702 u94 94),Z1449,Z2356,Z3606⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3689,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u71 Z746 71),(R (R Z1523 u26 26) u32 32),Z2392⟩,⟨⟨Z289,Z3947,Z289,Z289⟩,Z924,Z1787,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R Z466 u26 26),(R Z4033 u26 26),(R Z466 u26 26),(R Z466 u26 26)⟩,(R Z1072 u69 69),Z2011,(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨Z583,Z4142,Z583,Z583⟩,(R u57 Z1254 57),(R u60 Z2240 60),Z3372⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3820,(R u65 Z65 65),(R u65 Z65 65)⟩,Z791,(R u96 Z1583 96),Z2432⟩,⟨⟨(R u71 Z328 71),Z3967,(R u71 Z328 71),(R u71 Z328 71)⟩,Z964,Z1853,(R u101 Z2729 101)⟩,⟨⟨Z488,Z4054,Z488,Z488⟩,Z1121,(R u57 Z2074 57),(R u57 Z3124 57)⟩,⟨Z628,(R Z1366 u155 155),(R Z2273 u124 124),Z3445⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3903 u26 26),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u1 Z827 1),(R u96 Z1641 96),Z2469⟩,⟨⟨(R u71 Z362 71),Z3989,(R u71 Z362 71),(R u71 Z362 71)⟩,(R (R Z995 u52 52) u148 148),(R u101 Z1892 101),(R u56 Z2815 56)⟩,⟨⟨Z520,Z4089,Z520,Z520⟩,(R u71 Z1158 71),Z2170,(R (R Z3234 u64 64) u191 191)⟩,⟨Z665,Z1422,Z2340,Z3521⟩⟩,⟨⟨⟨Z181,Z3924,Z181,Z181⟩,Z892,(R u101 (R u65 Z1692 65) 101),(R u57 Z2506 57)⟩,⟨⟨(R u1 Z402 1),Z4010,(R u1 Z402 1),(R u1 Z402 1)⟩,Z1023,(R u101 Z1936 101),(R u57 Z2920 57)⟩,⟨⟨Z551,Z4115,Z551,Z551⟩,(R u56 Z1195 56),Z2223,(R (R Z3311 u120 120) u124 124)⟩,⟨(R u7 Z707 7),(R Z1470 u157 157),Z2365,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3694,(R u65 Z33 65),(R u65 Z33 65)⟩,Z759,Z1565,Z2404⟩,⟨⟨(R Z296 u69 69),Z3951,(R Z296 u69 69),(R Z296 u69 69)⟩,Z938,Z1813,(R Z2645 u123 123)⟩,⟨⟨Z472,Z4038,Z472,Z472⟩,(R (R Z1099 u54 54) u150 150),Z2029,(R u57 Z3012 57)⟩,⟨⟨Z596,Z4151,Z596,Z596⟩,(R (R Z1335 u89 89) u94 94),Z2250,Z3385⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3825,(R u65 Z69 65),(R u65 Z69 65)⟩,Z797,(R u96 Z1588 96),Z2439⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3972,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z970,Z1865,Z2788⟩,⟨⟨Z493,Z4058,Z493,Z493⟩,(R Z1127 u94 94),Z2117,(R (R (R (R Z3180 u54 54) u58 58) u64 64) u190 190)⟩,⟨Z635,(R Z1388 u89 89),(R Z2299 u173 173),Z3470⟩⟩,⟨⟨⟨Z156,Z3907,Z156,Z156⟩,(R u65 Z849 65),(R u96 Z1651 96),Z2481⟩,⟨⟨(R u71 Z366 71),Z3994,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1002,(R u101 Z1899 101),Z2845⟩,⟨⟨Z526,Z4099,Z526,Z526⟩,(R u71 Z1167 71),(R Z2191 u171 171),Z3246⟩,⟨Z679,Z1428,Z2344,Z3545⟩⟩,⟨⟨⟨Z185,Z3930,Z185,Z185⟩,Z904,(R u50 Z1726 50),(R (R (R (R u50 Z2565 50) u52 52) u58 58) u178 178)⟩,⟨⟨(R u65 Z424 65),(R Z4017 u26 26),(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1046 u5 5),(R u101 Z1940 101),(R u57 Z2924 57)⟩,⟨⟨Z563,Z4122,Z563,Z563⟩,Z1209,Z2228,Z3320⟩,⟨(R u7 Z716 7),Z1487,Z2371,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3651,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u7 Z725 7),(R (R (R Z1498 u89 89) u94 94) u125 125),Z2380⟩,⟨⟨Z247,Z3939,Z247,Z247⟩,(R Z915 u114 114),Z1734,Z2610⟩,⟨⟨Z447,(R Z4023 u26 26),Z447,Z447⟩,Z1053,(R u37 (R u7 Z1971 7) 37),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨⟨(R Z571 u140 140),Z4131,(R Z571 u140 140),(R Z571 u140 140)⟩,(R u96 Z1222 96),(R u60 Z2233 60),Z3325⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3746,(R u1 Z39 1),(R u1 Z39 1)⟩,Z773,Z1572,Z2414⟩,⟨⟨(R u7 Z314 7),Z3959,(R u7 Z314 7),(R u7 Z314 7)⟩,Z947,Z1822,(R (R (R Z2699 u114 114) u120 120) u124 124)⟩,⟨⟨Z480,Z4043,Z480,Z480⟩,Z1106,Z2050,(R u57 Z3110 57)⟩,⟨Z609,Z1353,Z2258,Z3415⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3896,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u96 Z803 96),Z1595,(R (R Z2458 u64 64) u176 176)⟩,⟨⟨(R u7 Z340 7),Z3980,(R u7 Z340 7),(R u7 Z340 7)⟩,Z976,Z1870,(R (R Z2805 u114 114) u120 120)⟩,⟨⟨Z500,Z4080,Z500,Z500⟩,(R u7 Z1137 7),Z2135,(R (R Z3208 u94 94) u125 125)⟩,⟨(R Z651 u69 69),(R (R Z1393 u89 89) u123 123),Z2329,Z3498⟩⟩,⟨⟨⟨Z161,Z3916,Z161,Z161⟩,(R u50 Z871 50),(R u96 (R Z1656 u94 94) 96),Z2486⟩,⟨⟨Z386,Z4001,Z386,Z386⟩,Z1016,(R u37 Z1907 37),(R u56 Z2869 56)⟩,⟨⟨Z540,Z4105,Z540,Z540⟩,(R u71 Z1175 71),Z2203,(R (R Z3260 u123 123) u125 125)⟩,⟨Z696,(R Z1444 u124 124),Z2349,Z3602⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3666,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u71 Z739 71),Z1520,Z2386⟩,⟨⟨Z285,Z3943,Z285,Z285⟩,Z919,(R Z1763 u114 114),(R (R Z2618 u52 52) u179 179)⟩,⟨⟨Z458,(R Z4027 u26 26),Z458,Z458⟩,Z1060,(R u101 (R u71 Z1997 71) 101),(R (R u122 (R Z2998 u114 114) 122) u124 124)⟩,⟨⟨Z575,Z4138,Z575,Z575⟩,(R u57 Z1250 57),(R u60 Z2237 60),Z3352⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3754,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u96 Z787 96),(R u96 Z1580 96),Z2424⟩,⟨⟨(R u71 Z321 71),Z3963,(R u71 Z321 71),(R u71 Z321 71)⟩,Z954,(R (R Z1843 u52 52) u164 164),(R u37 Z2716 37)⟩,⟨⟨Z484,Z4051,Z484,Z484⟩,Z1114,(R Z2061 u120 120),(R u57 Z3117 57)⟩,⟨(R Z621 u5 5),(R Z1363 u155 155),Z2267,Z3427⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3900,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u1 Z814 1),(R u96 Z1637 96),Z2462⟩,⟨⟨(R u7 Z344 7),Z3985,(R u7 Z344 7),(R u7 Z344 7)⟩,(R (R Z992 u52 52) u148 148),(R u101 Z1889 101),(R u56 Z2810 56)⟩,⟨⟨Z512,Z4086,Z512,Z512⟩,(R u7 Z1146 7),(R (R Z2142 u58 58) u170 170),Z3231⟩,⟨Z662,(R u60 Z1404 60),Z2335,Z3506⟩⟩,⟨⟨⟨Z178,Z3921,Z178,Z178⟩,(R u50 Z883 50),(R u37 (R u1 Z1672 1) 37),(R u57 (R u50 Z2497 50) 57)⟩,⟨⟨(R u1 Z395 1),Z4007,(R u1 Z395 1),(R u1 Z395 1)⟩,Z1020,(R u101 Z1933 101),(R (R (R u56 (R Z2884 u52 52) 56) u64 64) u184 184)⟩,⟨⟨Z546,Z4112,Z546,Z546⟩,(R u56 Z1186 56),(R (R Z2219 u105 105) u123 123),(R u96 Z3294 96)⟩,⟨(R Z703 u94 94),Z1452,Z2358,Z3608⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3690,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u71 Z748 71),(R (R Z1526 u26 26) u32 32),Z2394⟩,⟨⟨Z290,Z3948,Z290,Z290⟩,Z926,Z1788,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z467,Z4034,Z467,Z467⟩,(R Z1075 u69 69),Z2022,(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨Z593,Z4145,Z593,Z593⟩,Z1328,Z2241,Z3375⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3821,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u96 Z794 96),(R u96 Z1584 96),Z2434⟩,⟨⟨(R u71 Z330 71),Z3968,(R u71 Z330 71),(R u71 Z330 71)⟩,Z966,Z1857,(R u101 Z2736 101)⟩,⟨⟨Z489,Z4055,Z489,Z489⟩,(R Z1123 u94 94),(R u57 Z2076 57),Z3158⟩,⟨Z629,(R Z1367 u155 155),(R Z2275 u124 124),Z3446⟩⟩,⟨⟨⟨Z141,(R Z3904 u26 26),Z141,Z141⟩,(R Z833 u145 145),(R u96 Z1642 96),Z2473⟩,⟨⟨(R u71 Z363 71),Z3990,(R u71 Z363 71),(R u71 Z363 71)⟩,(R (R Z996 u52 52) u148 148),(R u101 Z1895 101),Z2817⟩,⟨⟨Z522,Z4090,Z522,Z522⟩,(R u71 Z1161 71),Z2181,(R (R Z3235 u64 64) u191 191)⟩,⟨Z668,Z1423,Z2341,Z3522⟩⟩,⟨⟨⟨Z182,Z3925,Z182,Z182⟩,Z895,(R u101 (R u65 Z1698 65) 101),(R u50 Z2551 50)⟩,⟨⟨(R Z410 u137 137),Z4012,(R Z410 u137 137),(R Z410 u137 137)⟩,Z1025,(R u101 Z1937 101),(R u57 Z2921 57)⟩,⟨⟨Z552,Z4117,Z552,Z552⟩,(R u56 Z1198 56),Z2224,Z3317⟩,⟨(R u7 Z710 7),(R Z1471 u157 157),Z2368,Z3632⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3696,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z762,Z1566,Z2406⟩,⟨⟨(R Z298 u69 69),Z3952,(R Z298 u69 69),(R Z298 u69 69)⟩,Z940,Z1814,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z473,Z4039,Z473,Z473⟩,(R (R Z1101 u54 54) u150 150),(R u56 Z2030 56),(R u57 Z3013 57)⟩,⟨⟨Z597,Z4152,Z597,Z597⟩,Z1341,Z2251,Z3386⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3854,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u96 Z798 96),(R u96 Z1589 96),Z2444⟩,⟨⟨Z334,Z3973,Z334,Z334⟩,Z971,Z1866,Z2799⟩,⟨⟨Z494,Z4060,Z494,Z494⟩,(R Z1128 u94 94),Z2122,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z637,(R (R Z1389 u89 89) u123 123),(R u101 Z2304 101),Z3475⟩⟩,⟨⟨⟨Z157,Z3908,Z157,Z157⟩,(R (R Z859 u89 89) u113 113),(R u96 Z1652 96),Z2482⟩,⟨⟨(R u71 Z367 71),Z3997,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1003,(R u101 Z1901 101),Z2847⟩,⟨⟨Z529,Z4100,Z529,Z529⟩,(R u71 Z1169 71),(R Z2193 u171 171),Z3247⟩,⟨Z680,(R u96 Z1431 96),Z2345,Z3546⟩⟩,⟨⟨⟨Z186,Z3935,Z186,Z186⟩,Z907,Z1727,(R (R (R (R u50 Z2566 50) u54 54) u58 58) u178 178)⟩,⟨⟨(R (R Z436 u89 89) u105 105),(R Z4018 u26 26),(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,(R Z1047 u5 5),(R u101 Z1941 101),(R u57 Z2925 57)⟩,⟨⟨(R Z567 u140 140),Z4123,(R Z567 u140 140),(R Z567 u140 140)⟩,(R u96 Z1210 96),(R u60 Z2229 60),Z3321⟩,⟨(R u7 Z719 7),(R (R Z1494 u89 89) u94 94),Z2373,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3661,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z728 u143 143),Z1508,Z2382⟩,⟨⟨(R Z269 u5 5),Z3940,(R Z269 u5 5),(R Z269 u5 5)⟩,(R Z916 u114 114),Z1749,Z2613⟩,⟨⟨Z451,(R Z4024 u26 26),Z451,Z451⟩,Z1054,(R u37 (R u7 Z1973 7) 37),(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨(R Z572 u140 140),Z4132,(R Z572 u140 140),(R Z572 u140 140)⟩,(R u96 Z1225 96),Z2234,Z3327⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3749,(R u1 Z40 1),(R u1 Z40 1)⟩,Z776,(R Z1574 u32 32),Z2415⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3960,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z948,Z1831,Z2700⟩,⟨⟨Z481,Z4045,Z481,Z481⟩,Z1108,Z2055,(R u57 Z3111 57)⟩,⟨Z611,Z1355,Z2260,Z3417⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3897,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u96 Z804 96),Z1597,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨(R u7 Z341 7),(R Z3981 u26 26),(R u7 Z341 7),(R u7 Z341 7)⟩,Z981,(R u37 Z1876 37),Z2806⟩,⟨⟨Z503,Z4082,Z503,Z503⟩,(R u7 Z1139 7),(R (R Z2138 u58 58) u170 170),Z3211⟩,⟨Z652,Z1394,Z2330,Z3500⟩⟩,⟨⟨⟨Z162,Z3918,Z162,Z162⟩,Z876,(R u96 Z1657 96),Z2487⟩,⟨⟨Z387,Z4003,Z387,Z387⟩,Z1017,(R u37 Z1910 37),(R (R (R u56 (R (R Z2880 u52 52) u54 54) 56) u64 64) u184 184)⟩,⟨⟨Z541,Z4106,Z541,Z541⟩,Z1177,Z2214,(R Z3262 u123 123)⟩,⟨(R Z699 u94 94),Z1447,Z2351,Z3603⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3668,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u71 Z742 71),(R (R Z1521 u26 26) u32 32),Z2388⟩,⟨⟨Z287,Z3944,Z287,Z287⟩,Z921,Z1765,(R (R Z2619 u52 52) u179 179)⟩,⟨⟨(R Z461 u26 26),(R Z4029 u26 26),(R Z461 u26 26),(R Z461 u26 26)⟩,Z1064,(R u101 (R u71 Z1999 71) 101),(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨Z577,Z4139,Z577,Z577⟩,(R u57 Z1251 57),Z2238,Z3353⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3756,(R u65 Z63 65),(R u65 Z63 65)⟩,Z788,(R u96 Z1581 96),Z2427⟩,⟨⟨(R u71 Z322 71),Z3964,(R u71 Z322 71),(R u71 Z322 71)⟩,Z958,(R (R Z1844 u52 52) u164 164),(R u37 Z2719 37)⟩,⟨⟨Z485,Z4052,Z485,Z485⟩,Z1115,(R u57 Z2067 57),(R u57 Z3118 57)⟩,⟨(R Z623 u5 5),(R Z1364 u155 155),(R Z2270 u124 124),Z3430⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3901,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u1 Z817 1),(R u96 Z1638 96),Z2463⟩,⟨⟨(R Z360 u136 136),Z3986,(R Z360 u136 136),(R Z360 u136 136)⟩,(R (R Z993 u52 52) u148 148),(R u101 Z1890 101),(R u56 Z2811 56)⟩,⟨⟨Z515,Z4087,Z515,Z515⟩,(R u7 Z1148 7),(R (R Z2143 u58 58) u170 170),(R (R Z3232 u64 64) u191 191)⟩,⟨Z663,(R u60 Z1414 60),Z2336,Z3517⟩⟩,⟨⟨⟨Z179,Z3922,Z179,Z179⟩,(R Z885 u26 26),(R u37 (R u1 Z1677 1) 37),(R u57 Z2499 57)⟩,⟨⟨(R u1 Z396 1),Z4008,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1021,(R u101 Z1934 101),(R (R (R u56 (R (R Z2885 u52 52) u54 54) 56) u64 64) u184 184)⟩,⟨⟨Z547,Z4113,Z547,Z547⟩,(R u56 Z1189 56),(R (R Z2220 u105 105) u123 123),(R u96 Z3300 96)⟩,⟨(R Z704 u94 94),(R Z1468 u157 157),Z2359,Z3610⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3691,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u71 Z749 71),Z1553,Z2398⟩,⟨⟨Z293,Z3949,Z293,Z293⟩,Z932,Z1791,(R Z2643 u113 113)⟩,⟨⟨Z469,Z4036,Z469,Z469⟩,Z1076,(R u56 Z2025 56),(R u57 Z3010 57)⟩,⟨⟨Z594,Z4146,Z594,Z594⟩,(R u122 Z1329 122),(R u60 Z2242 60),Z3382⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3823,(R u65 Z67 65),(R u65 Z67 65)⟩,Z795,(R u96 Z1585 96),Z2435⟩,⟨⟨(R u71 Z331 71),Z3970,(R u71 Z331 71),(R u71 Z331 71)⟩,Z968,Z1861,(R u101 Z2742 101)⟩,⟨⟨Z490,Z4056,Z490,Z490⟩,(R Z1124 u94 94),(R u57 Z2080 57),Z3168⟩,⟨Z631,Z1373,(R u37 Z2278 37),Z3449⟩⟩,⟨⟨⟨Z153,Z3905,Z153,Z153⟩,(R u65 Z840 65),(R u96 Z1649 96),Z2477⟩,⟨⟨(R u71 Z364 71),Z3991,(R u71 Z364 71),(R u71 Z364 71)⟩,Z997,(R u101 Z1896 101),Z2832⟩,⟨⟨Z523,Z4093,Z523,Z523⟩,(R u71 Z1163 71),Z2183,(R (R Z3236 u64 64) u191 191)⟩,⟨Z671,(R u96 Z1425 96),Z2342,Z3524⟩⟩,⟨⟨⟨Z183,Z3926,Z183,Z183⟩,Z901,Z1712,(R (R (R (R (R u50 Z2562 50) u52 52) u54 54) u58 58) u178 178)⟩,⟨⟨(R u65 Z415 65),Z4015,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1032,(R u101 Z1938 101),(R u57 Z2922 57)⟩,⟨⟨Z557,Z4118,Z557,Z557⟩,(R u56 Z1201 56),(R u60 Z2226 60),Z3318⟩,⟨(R u7 Z713 7),(R Z1472 u157 157),Z2369,Z3633⟩⟩⟩,⟨⟨⟨⟨Z35,Z3701,Z35,Z35⟩,Z765,Z1568,Z2408⟩,⟨⟨(R u7 Z304 7),Z3953,(R u7 Z304 7),(R u7 Z304 7)⟩,Z943,Z1817,Z2683⟩,⟨⟨Z477,Z4040,Z477,Z477⟩,(R (R Z1102 u54 54) u150 150),(R u56 Z2031 56),(R u57 Z3014 57)⟩,⟨⟨Z598,Z4160,Z598,Z598⟩,Z1342,Z2253,Z3388⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3866,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u96 Z800 96),Z1590,Z2450⟩,⟨⟨(R u7 Z336 7),Z3975,(R u7 Z336 7),(R u7 Z336 7)⟩,Z972,Z1867,(R (R Z2800 u114 114) u120 120)⟩,⟨⟨Z496,Z4063,Z496,Z496⟩,Z1129,Z2124,(R (R (R Z3183 u54 54) u58 58) u190 190)⟩,⟨Z644,(R (R Z1390 u89 89) u123 123),(R u101 Z2311 101),Z3488⟩⟩,⟨⟨⟨Z158,Z3913,Z158,Z158⟩,Z864,(R u96 (R Z1653 u94 94) 96),Z2483⟩,⟨⟨(R u71 Z368 71),Z3998,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1008,(R u101 (R Z1904 u69 69) 101),Z2850⟩,⟨⟨Z531,Z4101,Z531,Z531⟩,(R u71 Z1171 71),(R Z2194 u171 171),Z3257⟩,⟨Z682,(R u96 Z1432 96),Z2346,Z3598⟩⟩,⟨⟨⟨Z187,Z3936,Z187,Z187⟩,(R Z912 u114 114),(R u50 Z1728 50),(R (R (R (R (R u50 Z2567 50) u52 52) u54 54) u58 58) u178 178)⟩,⟨⟨Z440,(R Z4020 u26 26),Z440,Z440⟩,(R Z1049 u5 5),Z1957,(R u57 Z2926 57)⟩,⟨⟨(R Z568 u140 140),Z4128,(R Z568 u140 140),(R Z568 u140 140)⟩,(R u96 Z1213 96),Z2230,Z3322⟩,⟨(R u7 Z720 7),(R (R (R Z1495 u89 89) u94 94) u125 125),Z2375,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3663,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u71 Z733 71),Z1509,Z2383⟩,⟨⟨(R Z270 u5 5),Z3941,(R Z270 u5 5),(R Z270 u5 5)⟩,Z917,Z1753,(R (R Z2615 u52 52) u179 179)⟩,⟨⟨Z453,(R Z4025 u26 26),Z453,Z453⟩,Z1056,(R u37 (R u7 Z1974 7) 37),(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨Z573,Z4133,Z573,Z573⟩,(R Z1231 u120 120),(R u60 Z2235 60),Z3328⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3752,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z779 u32 32),(R Z1577 u32 32),Z2418⟩,⟨⟨(R u71 Z319 71),Z3961,(R u71 Z319 71),(R u71 Z319 71)⟩,Z950,(R (R Z1839 u52 52) u164 164),(R u37 Z2712 37)⟩,⟨⟨Z482,Z4048,Z482,Z482⟩,Z1109,(R Z2058 u120 120),(R u57 Z3112 57)⟩,⟨Z615,Z1358,Z2262,Z3424⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3898,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z806,Z1598,(R (R Z2460 u64 64) u176 176)⟩,⟨⟨(R u7 Z342 7),Z3982,(R u7 Z342 7),(R u7 Z342 7)⟩,Z982,(R u37 Z1885 37),(R u56 Z2807 56)⟩,⟨⟨Z505,Z4084,Z505,Z505⟩,(R u7 Z1141 7),(R (R Z2140 u58 58) u170 170),Z3226⟩,⟨Z653,Z1402,Z2332,Z3501⟩⟩,⟨⟨⟨Z163,Z3919,Z163,Z163⟩,(R u50 Z877 50),(R u96 (R Z1658 u94 94) 96),(R u57 (R u50 Z2490 50) 57)⟩,⟨⟨(R u1 Z389 1),Z4004,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1018,(R u37 Z1914 37),(R (R (R u56 (R (R Z2881 u52 52) u54 54) 56) u64 64) u184 184)⟩,⟨⟨Z544,Z4107,Z544,Z544⟩,Z1182,(R (R Z2217 u105 105) u123 123),(R (R Z3263 u123 123) u125 125)⟩,⟨(R Z701 u94 94),Z1448,Z2353,Z3604⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3670,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u71 Z745 71),(R (R Z1522 u26 26) u32 32),Z2389⟩,⟨⟨Z288,Z3946,Z288,Z288⟩,Z922,Z1773,Z2639⟩,⟨⟨(R Z465 u26 26),(R Z4032 u26 26),(R Z465 u26 26),(R Z465 u26 26)⟩,Z1067,(R u101 (R u71 Z2000 71) 101),(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨Z579,Z4140,Z579,Z579⟩,(R u57 Z1253 57),(R u60 Z2239 60),Z3359⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3757,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u96 Z790 96),(R u96 Z1582 96),Z2430⟩,⟨⟨(R u71 Z327 71),Z3966,(R u71 Z327 71),(R u71 Z327 71)⟩,Z961,Z1852,(R (R Z2722 u54 54) u181 181)⟩,⟨⟨Z487,Z4053,Z487,Z487⟩,Z1118,(R u57 Z2070 57),(R u57 Z3123 57)⟩,⟨Z626,(R Z1365 u155 155),(R Z2272 u124 124),Z3443⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3902,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u1 Z823 1),(R u96 Z1639 96),Z2465⟩,⟨⟨(R u71 Z361 71),Z3987,(R u71 Z361 71),(R u71 Z361 71)⟩,(R (R Z994 u52 52) u148 148),(R u101 Z1891 101),(R u56 Z2813 56)⟩,⟨⟨Z519,Z4088,Z519,Z519⟩,(R u7 Z1149 7),(R Z2165 u105 105),(R (R Z3233 u64 64) u191 191)⟩,⟨Z664,(R u96 Z1421 96),Z2339,Z3519⟩⟩,⟨⟨⟨Z180,Z3923,Z180,Z180⟩,Z891,(R u37 (R u1 Z1678 1) 37),(R u57 Z2503 57)⟩,⟨⟨(R u1 Z398 1),Z4009,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1022,(R u101 Z1935 101),(R u57 Z2919 57)⟩,⟨⟨Z548,Z4114,Z548,Z548⟩,Z1194,(R (R Z2222 u105 105) u123 123),(R u96 Z3306 96)⟩,⟨Z705,(R Z1469 u157 157),Z2362,Z3611⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3692,(R u65 Z32 65),(R u65 Z32 65)⟩,Z758,Z1564,Z2401⟩,⟨⟨(R Z295 u69 69),Z3950,(R Z295 u69 69),(R Z295 u69 69)⟩,Z935,Z1799,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z470,Z4037,Z470,Z470⟩,Z1087,(R u56 Z2028 56),(R u57 Z3011 57)⟩,⟨⟨Z595,Z4148,Z595,Z595⟩,(R u122 Z1334 122),(R u60 Z2243 60),Z3384⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3824,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u96 Z796 96),(R u96 Z1586 96),Z2437⟩,⟨⟨(R u71 Z332 71),Z3971,(R u71 Z332 71),(R u71 Z332 71)⟩,Z969,Z1864,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z492,Z4057,Z492,Z492⟩,(R Z1126 u94 94),Z2086,(R (R (R (R Z3179 u54 54) u58 58) u64 64) u190 190)⟩,⟨Z632,Z1384,(R u37 Z2291 37),Z3469⟩⟩,⟨⟨⟨Z155,Z3906,Z155,Z155⟩,(R u65 Z843 65),(R u96 Z1650 96),Z2478⟩,⟨⟨(R u71 Z365 71),Z3992,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1001,(R u101 Z1898 101),Z2843⟩,⟨⟨Z525,Z4094,Z525,Z525⟩,(R u71 Z1165 71),Z2185,Z3245⟩,⟨(R Z676 u142 142),(R u96 Z1426 96),Z2343,Z3525⟩⟩,⟨⟨⟨Z184,Z3929,Z184,Z184⟩,Z902,(R u50 Z1724 50),(R (R (R (R (R u50 Z2563 50) u52 52) u54 54) u58 58) u178 178)⟩,⟨⟨(R u65 Z418 65),Z4016,(R u65 Z418 65),(R u65 Z418 65)⟩,(R Z1044 u5 5),(R u101 Z1939 101),(R u57 Z2923 57)⟩,⟨⟨Z560,Z4119,Z560,Z560⟩,(R Z1203 u32 32),Z2227,Z3319⟩,⟨(R u7 Z714 7),(R Z1473 u157 157),Z2370,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3703,(R u1 Z37 1),(R u1 Z37 1)⟩,Z769,Z1569,Z2409⟩,⟨⟨(R u7 Z305 7),Z3955,(R u7 Z305 7),(R u7 Z305 7)⟩,Z944,Z1818,(R (R (R Z2694 u114 114) u120 120) u124 124)⟩,⟨⟨Z478,Z4041,Z478,Z478⟩,Z1103,Z2033,(R u57 Z3015 57)⟩,⟨⟨Z599,Z4161,Z599,Z599⟩,Z1347,Z2254,Z3390⟩⟩,⟨⟨⟨Z87,Z3868,Z87,Z87⟩,(R u96 Z801 96),Z1592,(R (R Z2456 u64 64) u176 176)⟩,⟨⟨(R u7 Z338 7),Z3978,(R u7 Z338 7),(R u7 Z338 7)⟩,Z973,Z1868,(R (R Z2801 u114 114) u120 120)⟩,⟨⟨Z497,Z4064,Z497,Z497⟩,(R u7 Z1132 7),Z2126,(R (R (R (R Z3184 u54 54) u58 58) u64 64) u190 190)⟩,⟨(R Z647 u69 69),(R (R Z1391 u89 89) u123 123),(R u101 Z2317 101),Z3491⟩⟩,⟨⟨⟨Z159,Z3914,Z159,Z159⟩,Z865,(R u96 (R Z1654 u94 94) 96),Z2484⟩,⟨⟨(R u71 Z369 71),(R Z3999 u26 26),(R u71 Z369 71),(R u71 Z369 71)⟩,Z1010,Z1905,(R Z2855 u120 120)⟩,⟨⟨Z535,Z4102,Z535,Z535⟩,(R u71 Z1172 71),(R Z2195 u171 171),(R (R Z3258 u123 123) u125 125)⟩,⟨Z683,Z1434,Z2347,Z3599⟩⟩,⟨⟨⟨Z189,Z3937,Z189,Z189⟩,(R Z913 u114 114),(R u50 Z1729 50),Z2594⟩,⟨⟨Z441,(R Z4021 u26 26),Z441,Z441⟩,Z1050,Z1958,(R u57 Z2927 57)⟩,⟨⟨(R Z569 u140 140),Z4129,(R Z569 u140 140),(R Z569 u140 140)⟩,(R u96 Z1219 96),(R u60 Z2231 60),Z3323⟩,⟨(R u7 Z722 7),(R (R (R Z1496 u89 89) u94 94) u125 125),Z2376,Z3645⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2288878 ok2288878)
