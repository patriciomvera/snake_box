import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s2477524 : Store4 := (node (node (node (node (node (lf 155653) (lf 102816082665643) (lf 123709622509721) (lf 9445881518900173848766)) (node (lf 1187975) (lf 855786745484361882) (lf 9371954918371161129118) (lf 3211591)) (node (lf 18143619768329) (lf 1630279) (lf 9076870067985174806694) (lf 117657945423896)) (node (lf 10625473221738958618640) (lf 909391) (lf 7449976913) (lf 17047224446))) (node (node (lf 73733) (lf 1433647) (lf 14967087323) (lf 3326211)) (node (lf 3288604689) (lf 106115691405487) (lf 141302345474265) (lf 3162463)) (node (lf 10404369013426501156891) (lf 468414498119122952) (lf 860201) (lf 125354795368476)) (node (lf 319523) (lf 1008921229322190992) (lf 2023603) (lf 126457259802696))) (node (node (lf 22541666230281) (lf 16040452263) (lf 12839366271999406604316) (lf 3277079)) (node (lf 10403111059) (lf 869299194036617376) (lf 15772459235) (lf 3285391)) (node (lf 10537361549) (lf 1695949) (lf 15906726115) (lf 12483657786)) (node (lf 56627600613411) (lf 50583239802948) (lf 8255266875) (lf 125358553464916))) (node (node (lf 7379454313395251101828) (lf 12550824099) (lf 53332690034775) (lf 3195179)) (node (lf 1237015) (lf 46734412128261) (lf 129757741859012) (lf 14228185172)) (node (lf 14966595743) (lf 7315497029) (lf 7449960551) (lf 13893058618)) (node (lf 3288670217) (lf 51682885648454) (lf 17181917420) (lf 3288670217)))) (node (node (node (lf 1106053) (lf 129205167038635) (lf 119311307448473) (lf 141304358772929)) (node (lf 1302663) (lf 1126002723126591642) (lf 53332690051105) (lf 3162443)) (node (lf 2147688456) (lf 1468229559387799623) (lf 57731273498697) (lf 139648178307096)) (node (lf 123705863954585) (lf 1958095) (lf 60480388137008) (lf 14228676692))) (node (node (lf 13221568645) (lf 7449485359) (lf 14967070931) (lf 3227913)) (node (lf 14026940557) (lf 140200686117023) (lf 9445746397716005191840) (lf 3293535)) (node (lf 102814874558611) (lf 128107668906181) (lf 128108608659625) (lf 102265856147496)) (node (lf 15235113123) (lf 5704933395) (lf 1859795) (lf 14362001487))) (node (node (lf 9740061028098951421956) (lf 3288719401) (lf 121510733455517) (lf 3244315)) (node (lf 14295441555) (lf 1153027619828400288) (lf 15772442787) (lf 3219847)) (node (lf 1302559) (lf 1794255) (lf 1941613) (lf 1409103)) (node (lf 3154436131) (lf 6174711876) (lf 2056427) (lf 125358687682646))) (node (node (lf 95118293082253) (lf 507942) (lf 69825498701855) (lf 3326257)) (node (lf 2080579607) (lf 11953940565911115702276) (lf 61029808365639) (lf 15436144742)) (node (lf 12819095703) (lf 15906513101) (lf 7449927727) (lf 125356808634426)) (node (lf 128105521160359) (lf 122610110881991) (lf 2089087) (lf 128105521160359)))) (node (node (node (lf 1204359) (lf 1053944579064422562) (lf 1008925627905540248) (lf 3187075)) (node (lf 1695919) (lf 4228341807) (lf 53332622934048) (lf 3293515)) (node (lf 119307817394327) (lf 8486466157489704943750) (lf 7047274537) (lf 12886179868)) (node (lf 123705863938193) (lf 6510223437) (lf 59380607877168) (lf 15436636262))) (node (node (lf 1122439) (lf 7449600047) (lf 1810525) (lf 3162383)) (node (lf 14027202705) (lf 1144019321196232862) (lf 1859683) (lf 3260771)) (node (lf 981886983952621714) (lf 8560226109437932765320) (lf 128108541313192) (lf 11274936360)) (node (lf 827427) (lf 14430150867) (lf 17114783975) (lf 15301640271))) (node (node (lf 92919001325701) (lf 106114751783085) (lf 15101305037) (lf 3244321)) (node (lf 14295441541) (lf 1859779) (lf 7047258181) (lf 11275395112)) (node (lf 6375612447) (lf 1925339) (lf 15906726117) (lf 15033794656)) (node (lf 127004935774371) (lf 14832836821) (lf 17114816731) (lf 126458870415456))) (node (node (lf 918820095555379332) (lf 12416516248) (lf 123710025195735) (lf 3277117)) (node (lf 5838725143) (lf 125908377215173) (lf 468430992672604198) (lf 11543969816)) (node (lf 1318945) (lf 13758931085) (lf 69826438291503) (lf 13423345736)) (node (lf 1044936280432255142) (lf 9076798002144061571222) (lf 69827176415294) (lf 1044936280432255142)))) (node (node (node (lf 1597603) (lf 129754184655018) (lf 6241869907) (lf 3252619)) (node (lf 5435957261) (lf 69823216705567) (lf 141302345490653) (lf 3277139)) (node (lf 7969822190145161576584) (lf 44535120453641) (lf 860261) (lf 13892812828)) (node (lf 123708011454617) (lf 6510223377) (lf 8188084306) (lf 116561655005256))) (node (node (lf 1122313) (lf 11745452199) (lf 53332555767885) (lf 3293455)) (node (lf 45081721749523) (lf 141300197744817) (lf 7181492323) (lf 3309933)) (node (lf 6241394717) (lf 647245) (lf 7449960547) (lf 123156577386536)) (node (lf 827397) (lf 14430134419) (lf 2056315) (lf 17046683727))) (node (node (lf 110511187435657) (lf 106114751766673) (lf 14832803997) (lf 3211559)) (node (lf 116558702772370) (lf 55531042054213) (lf 130307766132933) (lf 1597575)) (node (lf 6375858207) (lf 6241787981) (lf 15906676909) (lf 12886425658)) (node (lf 1035923583015338118) (lf 1761367) (lf 17249034477) (lf 139653412798566))) (node (node (lf 647185) (lf 8254906427) (lf 140202699612375) (lf 3350935)) (node (lf 118208171548823) (lf 125908377182341) (lf 9076870068535266394278) (lf 109961363914776)) (node (lf 18143888220177) (lf 1695823) (lf 140203773452463) (lf 14362869846)) (node (lf 1044936280432255112) (lf 123709622509781) (lf 9445881521099734106334) (lf 1044936280432255112))))) (node (node (node (node (lf 286725) (lf 129204361732267) (lf 119311441666201) (lf 9408965512754617893054)) (node (lf 1302673) (lf 1126004372998078634) (lf 9371950412022486253726) (lf 3227975)) (node (lf 2147688470) (lf 56630687899719) (lf 1908841) (lf 123155503644696)) (node (lf 10625756950164884652048) (lf 1712335) (lf 7449747505) (lf 13423370312))) (node (node (lf 4630585349) (lf 3288719403) (lf 14832853203) (lf 3350935)) (node (lf 5436088337) (lf 106115691405471) (lf 123709890961569) (lf 3211615)) (node (lf 10404369013426501148690) (lf 468418346611163144) (lf 7047028777) (lf 126454307012636)) (node (lf 2886000675) (lf 1728595) (lf 2056419) (lf 139651399532616))) (node (node (lf 40133852274697) (lf 16040583343) (lf 12839352759550854397980) (lf 3326231)) (node (lf 12013723795) (lf 1153027620231119024) (lf 15369789603) (lf 3309935)) (node (lf 121506572230797) (lf 1679555) (lf 15906726059) (lf 1573036)) (node (lf 3154452519) (lf 6174711890) (lf 8255135803) (lf 126458065109076))) (node (node (lf 1155085) (lf 12550824083) (lf 69825498701915) (lf 3244331)) (node (lf 17044108140563) (lf 55531042021381) (lf 129757943210180) (lf 14362402902)) (node (lf 10671579287) (lf 7315628109) (lf 8523735147) (lf 116560715481146)) (node (lf 468400752277372936) (lf 51682885648406) (lf 17181917404) (lf 468400752277372936)))) (node (node (node (lf 1204357) (lf 102816082649251) (lf 123709622395033) (lf 17248821441)) (node (lf 1433735) (lf 483357) (lf 53332689952801) (lf 3195211)) (node (lf 12416393367) (lf 127008023060679) (lf 57731273498665) (lf 92369446043676)) (node (lf 123708011454623) (lf 1712209) (lf 495455339618631728) (lf 14362894422))) (node (node (lf 1155205) (lf 3154468903) (lf 16846151899) (lf 3326217)) (node (lf 11879456905) (lf 140200551866543) (lf 9445746397716005126304) (lf 3318163)) (node (lf 120409073885339) (lf 128107668906121) (lf 128108608430249) (lf 12886278184)) (node (lf 1017911383730471075) (lf 6107619411) (lf 1859763) (lf 14362992726))) (node (node (lf 9740205143287027277828) (lf 3288670225) (lf 14832853149) (lf 3277083)) (node (lf 14295474323) (lf 1614019) (lf 1876069) (lf 3309947)) (node (lf 2214846491) (lf 1925327) (lf 7315742821) (lf 1695916)) (node (lf 6912532515) (lf 121510599237843) (lf 2056411) (lf 126458199326806))) (node (node (lf 95118293049477) (lf 507926) (lf 69825364451415) (lf 3178813)) (node (lf 5838675991) (lf 117111747322053) (lf 61029808136231) (lf 17046757502)) (node (lf 14966579351) (lf 14027432077) (lf 8523735087) (lf 126456320278586)) (node (lf 128105521225897) (lf 135804653084887) (lf 69826438225983) (lf 128105521225897)))) (node (node (node (lf 1335431) (lf 97318390292621) (lf 1008925627771322520) (lf 3195139)) (node (lf 927837191354318982) (lf 4228341791) (lf 436900847076114464) (lf 3342667)) (node (lf 14563877001) (lf 1646665) (lf 7047274569) (lf 13087506460)) (node (lf 123708011454621) (lf 6510223433) (lf 1007715) (lf 17047249022))) (node (node (lf 1237127) (lf 11879702699) (lf 53332555817045) (lf 3211535)) (node (lf 7674638256168252833928) (lf 106115691389105) (lf 6913040483) (lf 3342691)) (node (lf 1286173) (lf 8560262138234951729288) (lf 128108407095464) (lf 13892911144)) (node (lf 335877) (lf 14698586323) (lf 17114783959) (lf 15302516836))) (node (node (lf 110511187370117) (lf 106114751783081) (lf 15101304989) (lf 3277089)) (node (lf 14295474309) (lf 1613893) (lf 7315693637) (lf 1409159)) (node (lf 2080595991) (lf 1053962173398220994) (lf 130307900350637) (lf 15302230116)) (node (lf 127005338443943) (lf 14564368581) (lf 17114816699) (lf 139653010145376))) (node (node (lf 918828891648401540) (lf 1531963) (lf 140202833862871) (lf 3309885)) (node (lf 10256777031044749778962) (lf 117111478853765) (lf 495453140528185382) (lf 102264782405656)) (node (lf 18144022470681) (lf 15906611405) (lf 110621361574202983892762670) (lf 1572943)) (node (lf 1044931881915957384) (lf 9076770979996205891734) (lf 69826371108926) (lf 1044931881915957384)))) (node (node (node (lf 873787397950718084) (lf 1062946280693907596) (lf 8255168603) (lf 3260675)) (node (lf 2214731785) (lf 8523341871) (lf 123710025212065) (lf 3342675)) (node (lf 1269787) (lf 44535120437257) (lf 7047258185) (lf 116558702215196)) (node (lf 123708011454609) (lf 101553310987325458780586000) (lf 2056439) (lf 117661166649416))) (node (node (lf 22541666164741) (lf 12819226795) (lf 53332555767837) (lf 3326223)) (node (lf 1237139) (lf 141300197744801) (lf 6913024035) (lf 3342701)) (node (lf 414348759850500108) (lf 745551) (lf 8255299691) (lf 125355600674856)) (node (lf 1315106069458206724) (lf 14698569875) (lf 8523833451) (lf 17047347326))) (node (node (lf 110512261177481) (lf 106114751733905) (lf 14832738461) (lf 3227943)) (node (lf 116558434287748) (lf 46734143692805) (lf 1062977070778040516) (lf 13422878792)) (node (lf 3468267126628559306774) (lf 7315529805) (lf 15906480301) (lf 13087752250)) (node (lf 1384489) (lf 52232641470535) (lf 17249034461) (lf 1384489))) (node (node (lf 385055) (lf 8254873627) (lf 122610245099679) (lf 3178821)) (node (lf 711652314142883974) (lf 7822338331541218279556) (lf 8781695141208057757862) (lf 10201194520)) (node (lf 53328528777241) (lf 663631) (lf 1076488969238724782) (lf 15033958496)) (node (lf 1400875) (lf 119311441764553) (lf 9445881521099734106302) (lf 1400875))))) (node (node (node (node (lf 286739) (lf 102815948431523) (lf 123709622493385) (lf 17249067233)) (node (lf 1433745) (lf 1126004372998078618) (lf 1843297) (lf 3260743)) (node (lf 1677901832) (lf 1468220762757857351) (lf 7047274597) (lf 125354526933016)) (node (lf 106113677910173) (lf 1695943) (lf 7315529777) (lf 1597519))) (node (node (lf 565253) (lf 3288719399) (lf 16846135515) (lf 3178761)) (node (lf 5436219409) (lf 140200686117051) (lf 141302345474257) (lf 3244383)) (node (lf 87421711769747) (lf 468418346611146760) (lf 7047028777) (lf 139648446742556)) (node (lf 11476983971) (lf 5839167571) (lf 2056403) (lf 14227767375))) (node (node (lf 40134926016521) (lf 8781505959783715651750) (lf 15101305051) (lf 3162395)) (node (lf 12013756563) (lf 1153027620231119008) (lf 15772475619) (lf 3252619)) (node (lf 14832345229) (lf 1794253) (lf 16040943787) (lf 1597612)) (node (lf 56628003282983) (lf 5704925252) (lf 13946306040904549089338) (lf 139652204838996))) (node (node (lf 1207006482650996740) (lf 102266595197074) (lf 69825498701911) (lf 3309867)) (node (lf 1677910035) (lf 11953868503918762827780) (lf 1892455) (lf 15033491552)) (node (lf 12819095707) (lf 14027432133) (lf 7449960495) (lf 117660227125306)) (node (lf 101716705222823) (lf 47834259308566) (lf 16779149532) (lf 101716705222823)))) (node (node (node (lf 1335429) (lf 129205167022243) (lf 1008925627905638600) (lf 141304291655872)) (node (lf 1433759) (lf 21206876188) (lf 53332555735073) (lf 3244363)) (node (lf 14563877015) (lf 7896134315035445444742) (lf 860263) (lf 11544002588)) (node (lf 106113677893785) (lf 53331750395977) (lf 60480387940400) (lf 15033983072))) (node (node (lf 13221601413) (lf 4228243495) (lf 14967070875) (lf 3178765)) (node (lf 14026940553) (lf 140200551866527) (lf 9445746397715736690848) (lf 3342687)) (node (lf 120409073868947) (lf 8560262142083443769540) (lf 128108474212521) (lf 13087604776)) (node (lf 335907) (lf 5839151123) (lf 1728691) (lf 15033172047))) (node (node (lf 9740205152083120300036) (lf 1369121227842846736) (lf 15101305045) (lf 3326235)) (node (lf 10537345157) (lf 1630403) (lf 7315693667) (lf 10201653272)) (node (lf 2214846487) (lf 1794243) (lf 7315693645) (lf 14228488276)) (node (lf 6912598055) (lf 121510330785989) (lf 2056379) (lf 139652339056726))) (node (node (lf 112711552835717) (lf 311318) (lf 105784551419033653416149022) (lf 3195197)) (node (lf 2080563219) (lf 125907840344261) (lf 495453140528414790) (lf 85772107743256)) (node (lf 14966841503) (lf 14832738501) (lf 69826438324327) (lf 139650460008506)) (node (lf 128104984289417) (lf 9076798002144061571270) (lf 69827176546398) (lf 128104984289417)))) (node (node (node (lf 1335443) (lf 130303739125901) (lf 1794139) (lf 3219847)) (node (lf 1187857) (lf 8523341883) (lf 53332622835744) (lf 3178833)) (node (lf 14564139161) (lf 44535120453701) (lf 7047274537) (lf 109961632350236)) (node (lf 106113677861009) (lf 53331750363153) (lf 1007699) (lf 13422420040))) (node (node (lf 1368199) (lf 11879702695) (lf 53332555816989) (lf 3244303)) (node (lf 1812127763) (lf 106115691389089) (lf 7181475939) (lf 3178861)) (node (lf 51129505521691) (lf 8560262142083443769480) (lf 1925227) (lf 116559507521576)) (node (lf 827433) (lf 14295916691) (lf 16577781975) (lf 15435874383))) (node (node (lf 110512261111941) (lf 106114751766697) (lf 14832804045) (lf 3326241)) (node (lf 85772108710020) (lf 46734412161093) (lf 486445941139456068) (lf 12483354682)) (node (lf 4228112407) (lf 1679437) (lf 15906726061) (lf 15436447846)) (node (lf 783718705347707014) (lf 14832804037) (lf 16846250171) (lf 126459138850916))) (node (node (lf 253969) (lf 4228341803) (lf 123710025162911) (lf 3326269)) (node (lf 87421443301523) (lf 125907571875973) (lf 128108608413863) (lf 12886147096)) (node (lf 53328528793629) (lf 14832738445) (lf 140203773485287) (lf 1695936)) (node (lf 1044936279962468488) (lf 9076798002144061472918) (lf 141304358887647) (lf 1044936279962468488)))) (node (node (node (lf 1089541) (lf 129753983303820) (lf 6376087579) (lf 3285391)) (node (lf 3288473609) (lf 8523341855) (lf 141302345490649) (lf 3178845)) (node (lf 50031738724379) (lf 468418346611163204) (lf 7047258185) (lf 117658213859356)) (node (lf 8264866511433774596240) (lf 123709085524113) (lf 2023651) (lf 123158724870216))) (node (node (lf 40133852209157) (lf 16040452267) (lf 53332555702301) (lf 3211543)) (node (lf 1269907) (lf 141300197695665) (lf 13060772241828668530722) (lf 3211631)) (node (lf 10805813403) (lf 876635) (lf 4501501009324950700074) (lf 126455112319016)) (node (lf 1368103) (lf 1744981) (lf 8523833435) (lf 117661971955796))) (node (node (lf 110512261243017) (lf 797232803100295312) (lf 8265136760400524181660) (lf 3309863)) (node (lf 116558702723204) (lf 55530236715013) (lf 129757943210210) (lf 1105999)) (node (lf 10805829787) (lf 5436448781) (lf 1067481769849749676) (lf 109963645616186)) (node (lf 3288670247) (lf 52232641470487) (lf 17248919773) (lf 3288670247))) (node (node (lf 647199) (lf 549473243359428634) (lf 140202699579551) (lf 3227973)) (node (lf 963857191810515078) (lf 8412634141899923931268) (lf 9076843046387410583718) (lf 13892780056)) (node (lf 53328528777233) (lf 647239) (lf 1144045712696787118) (lf 15302393956)) (node (lf 1342104577880973346) (lf 119311441764505) (lf 9445881521099733975230) (lf 1342104577880973346))))) (node (node (node (node (lf 141839281831940) (lf 129204227498147) (lf 123709622493337) (lf 17249067201)) (node (lf 1695889) (lf 1126004372998013082) (lf 53332690051153) (lf 3342663)) (node (lf 17593863946248) (lf 1468229558850879559) (lf 7047274597) (lf 126454038577176)) (node (lf 106113677910169) (lf 1827023) (lf 60480388137040) (lf 1695939))) (node (node (lf 1122437) (lf 4228259887) (lf 14832853147) (lf 3211529)) (node (lf 9731940489) (lf 140200686117039) (lf 141302345441489) (lf 3277151)) (node (lf 102815008792731) (lf 128107132035269) (lf 128108608659657) (lf 11544100904)) (node (lf 12013854883) (lf 6107603027) (lf 2056371) (lf 14228774996))) (node (node (lf 40134926082057) (lf 1450033) (lf 14832853205) (lf 3195163)) (node (lf 10537345171) (lf 1153027620231053472) (lf 15504007331) (lf 3187075)) (node (lf 990879889489084556) (lf 1925325) (lf 9224444023324234498218) (lf 13423181896)) (node (lf 6912548903) (lf 50583239802948) (lf 2089211) (lf 123159664394326))) (node (node (lf 95117487743109) (lf 4228177943) (lf 53332690001951) (lf 3178801)) (node (lf 47830433718291) (lf 11953940561512800755716) (lf 61029942616103) (lf 15301927012)) (node (lf 14966579355) (lf 14832771277) (lf 8523735143) (lf 123157785346106)) (node (lf 128104984289447) (lf 51682885550102) (lf 17181802716) (lf 128104984289447)))) (node (node (node (lf 1597573) (lf 1053937981860438178) (lf 1008925627905638552) (lf 3162371)) (node (lf 1695903) (lf 1564735) (lf 53332622934096) (lf 3260747)) (node (lf 88520954929289) (lf 8486430125394151096454) (lf 7047274569) (lf 102265050841116)) (node (lf 106113677893777) (lf 5436448841) (lf 60480119504944) (lf 15302418532))) (node (node (lf 1613957) (lf 7449468967) (lf 9224371956933029675162) (lf 3244301)) (node (lf 11879587985) (lf 1144019871287591070) (lf 9445746396616225063072) (lf 3228003)) (node (lf 981871590655615122) (lf 7969930299079227113608) (lf 128108541542600) (lf 109962437656616)) (node (lf 6778331171) (lf 12470404365078758055954) (lf 1126035161941164210) (lf 15034081376))) (node (node (lf 92918464454789) (lf 97318524526761) (lf 123709890928797) (lf 3178785)) (node (lf 14295474329) (lf 1728707) (lf 6778806341) (lf 10470088732)) (node (lf 4228128799) (lf 1925315) (lf 1639370194860933196) (lf 14362706006)) (node (lf 10847144907794660253730) (lf 121510599237829) (lf 17114816747) (lf 125359358771296))) (node (node (lf 112711552966797) (lf 106115288604825) (lf 105785658223678075989245982) (lf 3244349)) (node (lf 5838659603) (lf 112713432342661) (lf 495453140528414758) (lf 92369177608216)) (node (lf 8191210140627843104918) (lf 15906480325) (lf 69826438324271) (lf 1597632)) (node (lf 828759099802173576) (lf 8191327264458147414166) (lf 69827176546366) (lf 828759099802173576)))) (node (node (node (lf 1597587) (lf 96768634470540) (lf 6376104027) (lf 3227907)) (node (lf 1140957193) (lf 69823216705583) (lf 53332488618016) (lf 3342673)) (node (lf 119307817394313) (lf 40136939708425) (lf 57731273269289) (lf 10469629980)) (node (lf 123705863905425) (lf 5436416017) (lf 811091) (lf 13893173320))) (node (node (lf 1630343) (lf 16040468655) (lf 51133398294557) (lf 3260687)) (node (lf 5570224147) (lf 141300197744825) (lf 6778806307) (lf 3195245)) (node (lf 6241361947) (lf 8560262142083443753096) (lf 7449976939) (lf 117659019165736)) (node (lf 6778331141) (lf 14698602707) (lf 139654554501334) (lf 15436734566))) (node (node (lf 92919001391241) (lf 97318390276241) (lf 121510330736797) (lf 3178789)) (node (lf 954848893111255172) (lf 55530505183301) (lf 130307497681093) (lf 1572999)) (node (lf 6375596055) (lf 5436448837) (lf 15906676941) (lf 17047060606)) (node (lf 1035920284480454790) (lf 990910679573217476) (lf 16846119099) (lf 139653278580836))) (node (node (lf 385041) (lf 4228341787) (lf 140202833862815) (lf 3277119)) (node (lf 118207768879251) (lf 125908377247941) (lf 9076870068535266394310) (lf 13087473688)) (node (lf 53328528793625) (lf 15906480269) (lf 140203773485231) (lf 14228652116)) (node (lf 8560118009301034123400) (lf 9076798001593970114710) (lf 141304358756543) (lf 8560118009301034123400)))) (node (node (node (lf 872488965) (lf 129754184654988) (lf 4501428942933745877018) (lf 3293443)) (node (lf 5435957257) (lf 11732696719070832476190) (lf 141302345490641) (lf 3277149)) (node (lf 10404368998033204142098) (lf 360328107062231048) (lf 860233) (lf 123155772080156)) (node (lf 1335331) (lf 1008921229322191048) (lf 2023635) (lf 125357748158536))) (node (node (lf 40134925950981) (lf 12819226791) (lf 51132995575837) (lf 3227927)) (node (lf 1466515) (lf 141300197630113) (lf 15504023779) (lf 3244399)) (node (lf 121506840682651) (lf 1486246157188972620) (lf 16040960235) (lf 139649252048936)) (node (lf 2751782947) (lf 51132995625029) (lf 8523833403) (lf 123159530176596))) (node (node (lf 7379382255801213173892) (lf 864788446912512144) (lf 1826911) (lf 3326247)) (node (lf 116558702772356) (lf 55531042086981) (lf 127558718603460) (lf 1695879)) (node (lf 12819112095) (lf 6241755205) (lf 1957999) (lf 12482895930)) (node (lf 2751782921) (lf 52232641372183) (lf 140754267504860) (lf 2751782921))) (node (node (lf 1216014783430770704) (lf 102816351084699) (lf 8265145767599913156766) (lf 3342661)) (node (lf 1253401) (lf 8412670172895966150788) (lf 9076870068535266164902) (lf 116558433779736)) (node (lf 53328528744465) (lf 778319) (lf 1144045712428351662) (lf 15436611686)) (node (lf 1342130966160039970) (lf 123709622509769) (lf 9445881521099197104318) (lf 1342130966160039970))))))
set_option maxRecDepth 524288 in
private def p2477524 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b8c22f83ee927f12fc2da8500927b01fc0c0864f8c621b1c327493b870e0e0c25643f5838e159c27943ef87de167c1fa49398b6a0c2c1fa4937837a071c4498754926b149c26d4825904a0cba33bc24904960a7e14f867700fd18de360863692670e64125858e850f09c41604281850e169c1404931836a1d4a497c425084e0a12496c7670eda11943b242ff85960bfa495c2a5058d24a613782c8924f06d43be492581ee0fc2491c4bf09bd2486211842107d9247e1c483870e661edc2ff828f112120ee12d883a923b0e74256491b8606245a300c057016517fe300859b0bfd24660f382c0922f0e941f2491587261642489c05503e9244607083f0921f1b54049490d81c2117c1f8490b8a8a083a484c205042d241e10281aa88c30eac23083e0920b1b1c30780068cfb1b1433e4903844a1622480c05d03ed23fe1c9858e91fb039408246298d8a18a2446c5a5059e178c2f08423111923ee1f983f5076e120247cc255058523de1ba80708d271a4c19f48f5886223ce2a485e491e3111c21748ef872a0c8a476c5a90a0123ae01c81ee91d3038408148e780ba0cca472c50f05b6238c27884ed039615843f348e3897212ec3f348e181d203943f748bf85b222fa46fc04711bb0e4c19248db81d609aa46cc25904a2024a333c24d0cce01fa46bc17b092d22ae0bd80eb0205216e2e387bb0f261a3c3eb85cd0eda22cc2ec885b05161c9445587808d1f22cc2ec85c70f761e4c08687c510b6168c34746338c6601fa46ac30311a712cc27648d187fa0f5a467c06f0439233603f86950d8e18c2465c55b1151232621d83c2918f0e941e148c586e21382461c393092d1a36346833e91830e941e048bf8966135245ec489020522ee21d88b185b20f22456c17b0fc5209616983c88fc7011c084410d8b8e1e4c3dd885b0b4622ec08687810fc622ac41287d6915706d43ab873f00de228e12a821e8fc717342e3876d0f261eec42d85c90fc504362e387930b921eec2e6876d10b604343f1c5d9116104362e387a3117622b43e687930f7617243f187810a3e0ef42d185e70c161f4c1c9810d06020c7416982d9115504362e387a30f261eec2e487e30bce182c3e98393021a22f422f88a3092922f62d2859b07da0fdc07c8412821b172c2e385a50b3612041f683f7021a104a45dc5c70b9a1db445cc28b0e4922b645985d90b8e0e942dc85a30b32208416988ac916f0a3c45ac247058122ce2e385c90b9a1db43c987bb10b622c63dd879305161c943ab87e3115f156c2f348ad899e22ae27087d691471e4c0b886eb11561c2406780cd018e1f1400d87570f2617243dd87e30bce228c30587d310b6168c2cd806f043a087c0d2824704aa1cfc0da87d709ba138416982ed07921e8c298848d113922ae3c985c90f761f8c2e6885b0b4603fc3ab806f043a051c10f80bd04aa094439f8211036a00343eb80db0d1f0bdc270461d867e187434748a38b46140c28c88a2915301bc10f48a783860a4413448a58472069410848a389ba1f5a450c0470209227e17a84de913b163c18e855f0602140244dc2090439226625f852909b900a644381f509ba137c1b7802905f5225e291889587260c8a449c4bf0b6a0c2c29384fc9123071c134488f8a5207c2446c3730a860d4a445c427025d19de31b86c10ced222625f82f10a4e137a443c2f909bd22161d983d69107130426d405380a60bcc1994881815e08dc04946898b2a0f0a308c6110d120cfa43fc599077e135243ec56708ca17ca43dc53f0afa090c11e828290f30c2c42585a909f921de29b853909a921d60b3842d090121ce1d283e290e30c8404f831c90df0a5413548478332211a436c3a307e121ae17884da90d3159c2c348678b461792432c607101d218e18583f68d171a2c19f42ab85560ab404948618c0a11cc2d985fc90bf0a543c0485d840a0a22311c6230d2520f6150883c90ab11942f8415d82ba057e142828902be215242dc5c90b960d4a42cc607058a215e15382a90125215611d809290a712fc26d48518ab21372427c5490862177a426c5c70bbd1a16360868490970c2c2da83f29093166c14248478c160b22422c2f109bd210e00d884185960b34199483f842e08641bb8070907b0a8c049483b84a6024a41cc2a5050920de19a833306ca0bfa411c4c3104520d631e86478d92191a419c1ff0cc21962418c5590bc120be12a852d03e520b63a286d3104520ae21d83c88cc31b24330482984de209e12a81ee904b0bb427047898f12006a411c0c9003520861d283c48eb71d6c36a801a903f18143bd481d8816066408c481b8c1612ba40cc167025d205e14a85f0902b15a42b0881380fe0cfc31986c90d15204622c85e2901f171c2f0480d87620fca405c5cd0b5d202625f852909f1201e0b180c101f520162328490900711642f248018a9217823ffc1c709dd1ff61d883ec8ff701fc02686310d8e18923fcc069043d1fde343863b80fe188c31d47f5834a07623f9c18b0336024a3f8c2d307891fbe003807f0c261b243194619800e185e30c86168fdb0edc1fb47eb81c209aa3f4c2df0fcf001c19f86170d8a1a32333c6310d8e199a1a7c34f0035185631986150c2606fc00347e581d60f923f1c44b08b60d4a3f0c1cd0ad213ba3efc391087a125a3eec2f107ad1f6e28c850d0fa9) (ReplayFast.packedGroup 6 0xc8c1d480e705aa0c244ed8598830716fc4dd818300822674082829501ca17c432881ad0366236c30989d78d4611b20c1c183137716fc4ee86390205060e2df89d9051606b40d981b5030627444eb87e30ae119461d384170785060e2df89d903061f8c081863913a215c231cc5bf02ae26ea2b8c6310c6619ec30983a907860f141af82e6830716fc4ec89dd0306193c3288653052e18642f783a90ae215bc31c859893bb053c0a885f08c9f193c0c149db89721a2a4ecc38106fe17b24ebc9bf0c66184c1d489d5878610e4244868b0ac617b24e9c5bf08d226ea4d4c5910b120e444d449d18b7e0a5c4e7c56b0bdd27360d781b70c2625861d489610b310ca619484dc90cf219c27049c78e66271a4e5c55f09f127262a6868c938f003c00c80170d6127162d683f69387159c2f649c1817a036a4dfc3a708660f0a4dec5630a9616224ddc2990be124d6176893493730234041825e936f17242a885e48def003c37b49958eea26524dac3a5119125ee007897a936714fc2bd49b18b7e21524d7c5bf12b9090627b84fd048215f24d6c30b097e224c27b82410afa14fc26e49ab886610e4349438d872a0e344cf49a98ac61a2a4d3c4bf0b22163c2a4855f09b613dc16989a586020c724d1c61f0d060c1a4d0c99d036625e24bec00f12f9267e231846910252676020817f021123b647683f693370424081804111c126261d480e5017125de4c4897693331d2c0da85e70bc61d4c2e485cb0aae261e0078986932f0ea41e149958032005c00786c88d9b178c2e585e70ab615543ba898900321b324c9c1c304d125fe3b0898912fd260e4c4898293230384437498f8722204a4c6c3ef07e200dc1db83b900320b3a4c5c45f06020fba332c0070cca07fa4c4c5e30bce17242e5855b001d261e00b80190d5d20d605a811f106a03ca4c2c5490b2125e614a897910dd260e2f185e70b92172c2ad89818032005c365497f8bc6179c2e485cb0ab625f600c80170eb525ee00c80170d8125e64a68268912f011c44b49778bc6179c2e485cb0ab61bde00c86f6929b070c4a6497588be12424a6c1bf11c123c616d83c891cb0df43fb83089093137c26e836f05f50976041825c9073058c06080fc8fdf19e43f747f584aa09bc1604793840a254c00c479184c6253400b478f8bae10ba3c6c3ef07e216d4187478b84c609841a647898bae1c4c1424787809e02ca3a2c5d31071094612882590e891e1625a85988f071684424476f88c61194349861d0c6a188425b85988e8b20f4049812705011cb6130828889f713ec2ce84fe8e2704b41a646f7802e1b3a370c02d00e11b3600b86c882bb02240ae401b8dca006a365c6cd0d951b2636b86c88d9f1b843c446c78dc61b1a362c6e90d891b0636786c08d6f1b9c35b46b38dd61aca358c6d10d611abe36986ae8d571b6c35546df8b9623c21a9c6df06a519e636e8678859b00dc16646d9806a1fd2188c38506210c361c2830c861f0e1418746a98dbe1aa2184c37d06110c1e1be8306860b0df418243538db20d4a00cc01906a5003e0078352802f005c1a9401b8f1a006a365c6f700351b263b7801a8d8f1e2c00d46c58f22006a360c71300351ade3c7801a8d671e4c00d46b18e5a006a357c74500351aae3c1801a8d531e1c00d46798f0a006a1a6c34d00350b36166801a859f0b3c00d43438686006a165c2cb00350b46168801a8c4319e431046758cf219d2334c6790cd1197e33c865e8cab19e432a464d8cf21932321c6790c8518ae33c862a867f1aac19f407f8d5601fa003c6ab000d1a8635586a88c731b0431c461b8d82186a25ec6c50979196e362865a8c7f1b1431f46838d8a1a0a345c6c90d15184e36486128d371b2435b466d8d9219b2318c6c70c61191636386448d331b1c35045c58d96171225ec6af09791a4635984bc8c731ac425e43af8d360eba31ac699075d0cfe348833e80ff18e403f46318c6201fa30fc63500fd001e30f80068c37186c00346218c42001a43dc2d511c900a6007802890830e2443d415d811e0572411c2d1104520de420883690f316d443c48f1876623c2029c40900a5226e2aa889a8ae70e042b9446f86fe11ba236c37f08d90e6e1bd839a91030e2444042fb85960bea030c03100c1017e018805e87430e0c1d0439f87060e7a07ec03301f903ee01980fa8feb08e43fa457b871215ea0eac03503a9076601a81d889030e1c24042fd85960bf22bec3890af915fe1c4857e89070e1c241447f870e11fa188c2cd06210c36166830c83af00d40eb430f859a0c3a485c23d121521d61c38874900f00cc4034973873a024a4b8c56712df12cc277496d8b6a0c2c27b496b874a03ac1f148e78616239a4b4c26900ae06f40f746378c6e01fa4b3c3a90b312596075826c924714a449149638b3a138243fc87f0b2e258626783c492bf0f2436480250c27184c003495d8ace17ba4adc5870b22158c12588128caf117c3014623837a09a2307c1cf067e188c32f41bb800e06ec30786c70cad25663be81b50e55255e0de826c92ab081414149538baa0a0a30bc11f000e185c3244951918e1de24a7c425084217f2487c761121d25362ea82090505252e37781b50e0925262ea853f0a8617ec2d08282928f0e9c1e146158c2a01fa4a2c4e3127e14c24a1c4c309c1193e327807e9283)) (q (ReplayFast.packedGroup 6 0x188c27e4a9781a60bf254ac43107852a1e2888a86952715ac2b18812952314d43f34a8f804e07d2546c3930a1e21a2545c2170a860842544c431146d2a1e2b4858e950b143c181832291a714142b388d292e314144b848d58ace2352541c5e50b46137251dc51f05b206c41e28597074e28ea540c393092929fe1f983ed02d629f605d80fa94f725742c984ec94f300840844a77860613ca538c5bb14e129d61d283e09393152c4e44a7387620f5a538c5bd102529be16b831c94db03841f74a6b8b2e13b2534c4c50b5d299e2de85ec931f0e644c74a6586020f9a531c30309d929861c985230b1d297e2e584470bc5037e2ca8a2c81b3036400580de94bb063c12d82c894b717242f04a59835a06cc52bc007051929560e3896494a7156c2aa897c94a329444bf8555149129462f085e70b9229263b084471491293e1b684e2949b12fc27e4a4b81c2117c3c64a4988aa25f2523c26d04d2186c0aa864101e529161d283a909e2290e3098a418d020c1251ec239147925561308954947f098c0948284947b06941074a3b9306135251cc3050d061a323fbc4ef09da07143fb4a378206243424847f78fee0c1251ac3d7146700bc17e40fd818603f24b9c4a9095e11dc4b94a3180760422517c3ab075a1f9a516c4650bd928ae1e489bf05aa204a514c4d50b2e0f0229cc5390b3120562c8858907320e4440a4a27852a26c2512c2951121288e14982910c3d28863ce830b0f8d1fe612c87f8943f0b14164825910ad28760a681570921286e25a84d49433165c27844b78d1a12dc30c49cf8d1622844e78812942f03a40814a15852a2572509c29504f915be2b785ee942305dc0748106941f158c2f74a0d808e0c8a505c0a30b2127ee1bd837f091d27d614a826893cb0dec1c08586935b12fc29384dc90c7060c3948863135a146439d85e30bce26dc2e58557138d26b6281872b0c0e182c39c851f0a321434397873b0e7a1cfc2df89ad0e6e0a5442a49ad8b6a26b2431c8630bc6179c2e485cb138e156c39348638e6a1bbc39586070c161cfc39c886313ca27c60bf8043021127961c989d313a2279414a886f01d626bc08088e5064527964e88731072616fc46184950872267c2b189d5852a17ba431c9bf13a62744398872f13aa0e640bf84950212040c22f8465013a038439b8a070b1e15242b385e50e7a16942cd886293ab1cbc4e989d10b7e1cc431989e5052a21bc07589d5135e17c4070873707461cf422f89ed8b6a218a4f2c9d10c3e196c08487fb00060a5413489af039d27862b084ec939b09a44a6826a937705ec08149a981d22666149826a81c7038c08149838a9a152c26986930c4223361d483c48def23341cd418383061bfc37b89778f4e25dc3a648df9166178a37bc52111be1ddc30587bf0bca168c2e485cb050e06d43e086f709c1237e3a68559036a1f0237bc2d305da237c3cc42878f4e1bda0c1c183050e1bf44c186f09303172c2e486fd001e2602143c183050e1ab64bf87408ca317242e589948c8f01040bc8108850f0a1c29085bf13b227444f289bb0c6618ec35686470ca20a3c2f38549133227d4330c247058d191e29089d1137616fc4ec89e50c6626fc323828f0bce15244d48247058e2662323c9bb0b7e27444ec89e50c6627844df817b0c8e27344f6811f0cc217bc13e8563035a07fa328c9d90be217bc328846d0ac60e944f849f58c761a5c31985bf0b2216244fd839b0ac61f8c345811d0c9d1b3636687429333249c2ac8998850f04342f1418383060a1a450c29d053618ca143c6f30eb2181c3b6860b0ece26741438a0d04921d0450585e50ab206d43b442878de61d6414788a1048e0a1a450c5210ebe1d84450856b13ea16243ae8549036a17943b485a30b92172c27082ed12f922862908a03137e267450385490bca16e40d681b3036a2282505c75f0ec2282a506c9bf133a14843af8a0f0ac615ac506846902ee17c44f787e3020604242ca86930d1a038c01d83c50c4219f40d782e6941f17bc2c485b911e528363af8761140e15242f28a0b8b7217242e585ef0be225f42b18355133d280e0bb894b82aa040a0c1c1831295260637e85c90b9626024a5ca030dea182c381852113a6274437d89bf0de2252c0d681b30ab2219c16983c507920ea421c86130c421a4c3198563126528260be8496940f16444d483990c65281632883c3088327ac2204a038e12181c37a4a018042078a2b2c6130c3218cc2b2868c92f316fc4ec8978903f207c4ffc6070c161f4a40fc81f0f0127f61bd83810b1d27ee1ac8357079119ce16782d10b5d001e003867293f30dec1bf849493ef0d841e449f58492011c1c981e3045e163a4f9c7b90c0e1dca4f8c9eb0d1527be1c88439091d27b60028001114127ae1e1835f0789110630e869f088127a632886310c6e1a74353846d074a20841e1835f08812796020810901460284082899d137614842c881e30b1e14dc4f249e78c2619624f2c1a10b7e03944f2869b139a184c01283c906c6153a4f2c6a313c927564df89d913a9107e09c83c2823b0e9c08e84370ca2107a4f2c5bf052a236c2f889e38ca211b24f0c109007625e24efc5b50a4e26b20c1c183021a06d44ef86070e86276c3be49df8eae1f5c4edc5590bc9228629089bf0c66187c2b886130d06011c4508393064a) (q (ReplayFast.packedGroup 6 0xe141c38389112209a413587b7037a038447641698b6605a249dc19912750abe2f482ae961b03941364aa38b622a8a476c5b511d92c2e22d844b0031160e2c485830b0d2c26305819308a612aa583c2a5160b181c2ff4b038ab21d2a580c43108b20f0c3d342ab8b9a0aac2f18a950f4d05060a0874a921b181c55141418eea1734130820504aa0a240a08908920f090c2bf485d836a1f523f2c3a50fc91e4e48685f0846f08dc2be46b9867e1ae42a741ab8026003442e820503562bfc10e41ab8026003442e806f03561e4a396c1d1120d0aae2e6881083570814009800d10ba09840378069003220f415584c90e5a05940d582ae95ff156c2aa801888af0bac22b83d695fb17841b985e291df01144774afb8ab2172c2f2485d8256175c3c5885c95f327444e98a070cce05fc04e81088d2b06e434a4af78496092448945818b0215ac24b848f02fe244a57ac5bd08c617b42c0848e85430a841404af3874a11941f04af187460f0a577c51d15db0b6436a4aeb8256051a574c06b043d2b9e2f882310bd91cb62ea872c95cb080410b4ae38bae04ac14249538a86254a492c3b912492b860d981ad0c31241e13084c7120d272e0de89ca954b04ac3c74a9380822a92543c04311dd04b6008812c948b174c2e785d112f928e601a803709f527f61c2838909f51dbe1bf876e939f27644e7495b93ca256a2c1c37b0b0527a61bf89e8902b27f440a4a0586fe28124cfc597148915961c08564871b0dfc1c6498f87022a4a4b9c37b131d24d649d8972823b170c08e491386fe267a46ac37f1471060e0ed81828f2709843c94029922600a245fc249150d141628288d4825b175c09645098a1222fa0aec4bf1269020e041815c930f1d2c4c3497d8ec225f2370c3710dc10c4601b8310861f00dc18745858f76003c2c24adf874e0ea431089e18d0e1a4c18289e095bb082414447898aaa1782287c3930a1e0c722c2c7bb0032005c35945838b0a160a11dc5550bcd04b60968263002a002c1a8878904760a22535c50f060629ac1f24ac78a5a0bd45638ac509c52a4612d8a9095b7156410f4ad985b20f1251cc46508c628e2489c52d12252b5e2dc85e491070bc4296888295ab0be427088670982111c22a800e949b14a45264ad38aa21782568c5490b0d1fc625885970fe2137a34ac1b10d290c3601b830c959f11945404acd88b6179a547c5ad07d9013e12d804f03f108d60068027151e00bc0fc84df046a12fc0ec4acb898e074427c4395872a1252564c2d705ba1f9a561c3471585286650c83e4958f015417a8330958b0da41d04ac386a21172560c4310bc52afe185833295770a544d7423b8476083a55bc8a10c6611a42f84aa387120e1c2fc4a9d896614142774a9180b607e22c1c98f0b0614f252bc03d02110186030811894a7009c08c40ab83e202ac0fa497b8fae1e8c45d87c489ff1c644bd423f8b6a14ac18584fe835708ec11f81aa918b1564432437786ee23123f6c34d0d8e0b3401985b30fd9291e00c8a4687770eec05e842e948f005c007835304ca19ca4bfcaa304d924b61d48a568dab0f142cb84d48d2b134c4c183a7078901b64bf87671576076c3ac875f0e8201b4379817b02061a5407280eb0372181c0d8861b0c321db409a87df0c6a1a3425a85d88c6b10d423184908bb31a3431a85bb0b3101b655d875904de1d0412a897f0ece1b542ec8763156e01b430384311522291c3ae88c3072605c424782c108be24b414783b1153a09aa523c5d90ec61d6455b806d0bba2aec137874104aa017410c81ef03f214ac36c45d995761d6413780ff0e8209544bf8767087620ac46382d905c606c43ae83c300ba0ea40f781bd148d01b63a0897f0eb22adc30385d91522294c03683d694a71d842d283b314a61792548c76707fa1024496875d11a30e4c247406d85a61d6455b8519157609bc3a0825509960344064806d0eb617942a4855b09aa2a4417e45d98eb22adc28c8607157609bc3a0825512fe1d9c2658761087a04e40dc81b111a201b42f2855b0aaa25f41d985d907ae034406482d305fa1d6c26a8a9180ba12cc0f781d10ed517663b383fd081224b4540875c80db1d842d285cb0b9217644be8219043e01b41b883d70192044c3ad81a503dd23463b0875f0a9213342a585e5043e16942dc85cb0b9216644be8a2f06e223443b244b7896a12da528c56709dd15e62d88578908f09bc12a884692ff1d6430581b103721d04528876312fe1d843af843108a211141e183c912fa0ea41d382df15212af62a484310bcd2aee0da8728957310d4231848e956f29443a04ab5920a19ec17245798af20a9c2fd4ab183621862410c2d9104106160c78184947728ec286876a947714643b484bf0a0613742ac8740830b0614049469594a21d8c3af8135836206e428c8a3b026a241430d86250d2a192c55883c307920e9c16f84d3156a05ec0bc8173073615942c34ab58212040c02680e9012e2ace091813a956304e421b810913062abe0268aad813a027c2c84135875203944c483c3026a040a555c18d12510ba601182e89553027c04d84948b1b158c2c64aa786060f9a552c17f020d18560e186149547077c0824aa182d603ea54fc0e106020fca0b4c47307da0fbc2d283b901f605a42fe491b81d6246a54ec0e10f192a6e1ab88129533) (ReplayFast.packedGroup 6 0x9a407081bd11da0fbc3db850d0ace25742ca80fb0b9a1ccc02f826f056e178c15583d101b1017e399808703de07c4013832b0226017a07dc247057220042c440c3811e03042f480910562030c3058b228187030414787330f5e2154232887d0b72164c2ca85bb0b7a17cc3db83e30ad603c40778973091e10c413481bd13fa140c294852b0f661e5c479837909aa06c456440c18e66030c2cf80fb0f76030437e80fd0c1604443d585b701d609b40de89fd0a5214ac535411181821bf406180fb0f7616d43db850d07b203f430587af0b3607541bc81110bca1524434839107261e5c09f87a7137e1d2c57c89db0f6612cc09a89e1028319d4146413f870a023c1c383fb14f9044606086fd018603f430587af070a0e1c218811108b21c640bd88c302061e5c07083fb07dd044606180c101fa10c407d87bb0b6a1edc2b3850d0c160d241a087a708ba0f241e18133004a16542cb895d09de247c0e5892c81fb1bf407d87bb0b3616842f085e30a9203f42da87b70a1a159c2c48247058e03ec3dd808f010e04440ce8b01027e1654142895d123e1d82088c1710dfa0e141c384a311d20fba07ec59b0f5603f43d780fb0f761eac232859b0e660e141c485e3086212440b882c5058e07ac0f284fb0b6d03f61c3838316121c6407d87bb1642178a060c0fb01821eea07dc38707122c12060c0c30e6603043b0891f165216fc43789af037a17c407087b711da27f429587ab0a521e5c23287b30f5e182c49d840710421e9a060c7330b3616841a48091011e0d2c141828502821ccc1a4808f0fea211c0b8818d0f5e1c6409780c101f61eac232849108762c9207dc385070e0fbc1fe84030f4e1e5c21d88c281870e14048834b070e0e240ec8b130ec225f42e687bb018603ec07e8285050216ac2d682610a020fdc10787b702221eaa07ec5cd0692023c07e828304c2098c58f812e81fb1ccc048834b01fa1eac35489fd0a5606943cb820f0fea211c0b88acf0f5d1aa639983490122023c1a587b7022205061078015028204ba088c5670e661fd44238171031a1ebc38c887d08ca28b431a829d053612542dd897281fb1ccc1c283490122023c1a5838707ee0ee40978141031a1fd410740fb8e6609bc2e683490122023c1a58383070e03ec41c80c1025e2c240c687af0fea0b0412380fd0506050410740fd870a0e1c1c485ab0b5a14041f687b7080614342b388ff0f2d03ee2e68733070a0244047834b070e0a1414085ad04c203f41f6820f02221fd2061cb130ec2173404786a9100e03ec06182848d532c4c4be87bb0ec217340ec8733070a0e2435487b7161e23b44fe85010a561eac2d48a6b0c162b1a535c7970f561bf41a087af08220e4c232848f092a25ac218817b0f4e0f5c54b87188d530764589876112fa1eec59586fd0ace09b40e681cb0d521eac5358b1312fa1eec0ea837904d60a740828103013600843fd4b238b9a2b1e2f18431089a231c3d346a98dfa1ccc1c28349011e021c1c383d9164e0fbc1fb811b16460ee41d8831307fe04bc3d3814113121aa400e8ac70c421ecc343830511a52cae37e8733070a0d240478087070e03ac07287ab164e0fbc1fb88ed16460ee43db831307fe04bc2b381410d52007456387b311a62a7418281cb162b18843434b1383b20e141c38389123e2c4c37e88db04d61eac07083f711da16943db8603135e1eea589c73305161c643a58919831a1fd20ecc1bd03b22ca43b041d9962a1ccc1a581d9147a1fd40c68719108e1ebc36c8b0f0f6606f41c2838704d209b40708b2b16260fbc3d3840311761e5a0ecc5cd0e6609bc1c283490122023c1c48281050616ac130826303b204bc27b818d12312cae3d58389070e2c1c3dd829b053a1ccc0ea837906961b6451e8b0f0fea211c3d98171031a1ebc28c871908ca18d424a839912e6199c4de4b15837a1bf45948761162a25943d54b158e660e141c38389162a2c9c4038b2307ee14ac2d4896c9653247c1344b27870a023c1c385cd050a16b413180fb07ed2c8e1c28349011e0e0c1c3880707de0fdc1dc83b1025e2c242094b15837a0e14048808f070e0e240ec86d9002a069c07d83f70b4a180c1418b150f752c3e3998385071212fc29484f694fb29f41f74b03851e1e0a399c1d50e65291618183e092fb0d2c1a4834112fa0e1c1c48a45054a180a476c385070e0e24476491f870e0e241478295160a1eea0eac34b06920d0448f897d0b9a2c8c3a589db08621dd4581860b0f5e14841c48387160e1eec0ed838503aa1edc0e388910ace09b4147829d053613bc07085930b2e12e44e18a2d08c61eac4b983ef10d2125c2c78171048e2bdc160836104e20f041fe87a683ab0d2c1a48341123e25f42e68b230e96276c21885590eea2c0c30587af07120e1c58387bb03b60e1404889ad0f2e0e4c24784650f562c3c49f828f12aa0752592c0c90f4d2c0e1a583490682247c4be85cd16462c0c2f04b23836a1eca551c431118d247e3ba834906960e0c1c38341123e1eec14a85bf161e17c43d584650f5e2c2414584fe923f1dd40ed86070b8e2a8c48f4b218862231c3d3844d0f5e11940d4c17b092106961c28389035206942804b1f819a1aa258ec59513852c6e2e685e4963306940ea4b178056087a58ac9f50ec12c4e1c283870b6a2c461fe87fc961f)))) (q (q (ReplayFast.packedGroup 6 0x158c3bf8973092e05fc5158b5d0ee2041407089ec96cb17342f14b558b7e26bc2f885ef16aa1dfc244855f047e0424021877096ab17bc5aa85f096c70e442b241079552041a5b0c03903e51b962e681ab0dca1f74536889b00d60d3a5afc555041208625aec02107860f242ca83a70bde15ac4c78b4705aa1fea575c44b15d52d6e2f5858696b30b7c1e44b5788720e4424b4b5588d2263a5a9c9bf0fcd2d4622d844b123d2d3e26084dc896b29c4409898f096a14f25a6c45b1697156c2f24a6b8b9a06ac4ed8a6b08b6112c53686ca968f00840da8041008e06b42b84b3f8b7a118c2f8407b80f61e02593c0d110451856022861480f701ec3bd4a7b8ace29ea55bc1d103e521a6260886890ef147443b407b80f6033c59f4a338aaa082444d821904ae01c24a8ca3314e501ee3bb877301fe2adc14a829d05361d6403d8465136a2c9a03dcab7052a1d6414d828f0ee625440ed80ff0e862d1c21d8997105626fc1e180250b2a165c59e877d03620b7c269807b0c421864309826d0d26198c32c81fd039e2d262b6853c968f17344aa8711147e1b24066871095e70e8c1f64ab78ee625440ed80ff04d209ac55b8465136a2bcc42a80f10be613ac2dd822f157e26ac32f8b458342073a55bc26b04d21dcc07f81a1156e10ec4cb882b004a01ea55bc7430ee61c4409a877d037201ec1d48997119a133c2cc85bf0b760a3433a89aa80f7188430d86130c8203cc03d8075143a2adc2dd89aa967b156409a8b3d11b12d0e1c0837f0be52b961278ae492a325443bd4b0581922c125a0c46511a11e4e3c9826a967713245994a4b949617c24a8c95116762cfe06480d10d9223643a185cd04c229f41028447025d2cf63068a689677033c4a8412f850604bc1444b39930e26dc3a94b3786de157259ac4c7166709844054b3185ea138a585c56716152c964c78a710bdd2a6e2f985f10b7a263a547c3a5075203ca097c165025d29b6131812915ba005a535c5cd13b6112c22d806b1136003a4a8c9510ee61cac3bb8b2514d60a5414e829b151e118c04c4123838e1454279826d060229b204cc43b16560f0c324861f075205f40918497013204ea547ca6b05360a743bb843b0ee612440be8b2b0c3d29ae3bb81330ee62a6c22f84650ef222443bf8a8f14d52a6e21d85f10922123c2ca85bb0b7a09a40be81750782070c54d4b2f838e25ba592c72b164a1c42594c22504d124462d085ad122209aa025ca0100952a3e3f5893894131684547495192a21dea42cc44710b125464a883fd08122ca43b987110ef21dc459782950eb21de42e68a7d08ca2822597c465072a09ac42a85f311a203c4134822f087a29c24a8c9510ef52cb621883c892a32ca44a84b2b87860ea457049518eee1c4421d8a6b08062542535c7710eee1c4445d88d90efa1734535874296532c943954b27957e2a962188aa4957f124455f848e964b06d43be8743026b156453585cb0b92265422d8134962b2c5418346ab802e003c3554b238ab229a256ac0a115a92c861c6831c963f196c0e74b1d84d209ac077861496271d4c16c8746961f13ac2f94b0b89de164c4e14b09963a0f8a582c0d10d912c061d183e08eeb111c3ba4aff82aa0f8a57ccaa903c52b560528494958f159c2f94abf814624f2552c5cd14f92a8622d8584952f15644a14a9580da1da21cac17d0729282621888d093470df44d143cb888e11541e58a090b5e0d4c0078019002e0b4253ec60d0bc5291e0678a4694d718344184a698b9a1782523c0c7019a1b3a50fc3b3154928262e48a6893fb06c430949e18c5201224bec97d0bf9263622a891e916b22d40f1491f801e006448f498b91ca0c724bec47d012524ee17c84e0925b06540c38092923f005c365490d801e005c00c86b68f231c2c3c8872691ff156427048fb88f217f20b4c3ff02d123b628f831c841f156c10748e98022002400986c891b31d641458710911b08843fd487d81c2262a434c55109c1216622a87dc90af10c4461483d8a3e14643cf445787620fec22b483b88aa20e6223858482d30c2c0b447f3801e005c00c86c68fbb005c007801900350bde17c82f70f770d4c00b801905951ede00b8019001e1b123d9c60710211ebe00c86aa8f5700cc01b83f28f4f1efc229871a8f2f1f4c22987248f23112c2aa89c68eeb11544ca476192621c9a3a5c26300351cce55083ec8e33125c20b846e83ab0ec40ea405f80be2c2a37ec05f10751aa602f8afe8357017c0d5450f80be2b52251c05f148d061602f81848713017c50f400f80be003a00bc05f002d0e1e02f8790870b017c46c438380be2632128c05f04a1006602f801886f3017c42b435980be23ea1a5c05f11190d2602f87f282bf017c0af434180be2162195c05f1079024e02f809285df01541778abe856301bc10b42ab805e0f5a0fbc54b102507ae25f89b7048102b605680b103ed079611e857c83b310ac2d741d587f61f720d2c4310bc904fe1db8aa4826b18342f341118f9215643a740fd89220d6424a40fb88b2111c22a84fe80bf017c3ba40c38606143a060c5630a79023e04f858e80bf017c3dd85c70c0e24342d987ab011e1e9c048c3a5152a178a047c389070e2c1c3b085c70c0e20441458718810f0e64504405f8182024404785e90562030406187ab051e0e141c385cd04d6) (q (ReplayFast.packedGroup 6 0x2a6e1d7876b0b7e17c414787f49517263c2f68b930d1212342c74691816e1f0c4f78a03137e1ed424a83990d22263c2a48ad70bd9280e05b87c3137e1d543da89d308d21dac4f787450e460ebc38381771406038c2f886150b761f54558868c8e8b10ec545469193de197e4c78b930b11053e540814d829e053209ec13d05410ebe06380cd1669030642e873c816f02dc3b580c10e0e033c065c28b0e45030605b876b077a0a2c3bf87230eaa034c06587b30d8a1f64060873d10ba26dc57d82f7152d03064e885bf033e076c14a89f510de205c51385ef039e039423185630cb2197c1d786130b3206e434840b78eaa02dc3a286c5040a09cc37485cd0c2a0a5c4aa877f051e0adc15c832b10ba09a410b873d037a029c41340b7977a1c8c13983bd003a034401587070c2a0a5c58d889b0a92156c3db84150efe1f540bd87b50c0e1f6428c81030fbe21740d8873d04aa085c0fd80e5096e1f9c2dd859909aa02dc55a80c115911d163bf8bbd0e460324383817b017a098c374874517461f642e68b1b050a156c147832b0f6e025408186df01d2117c07e8a9a979309bc529497d8b660de44be4bc780a207e258ac06900d601bc19586c5162a28fa5e2c3570bc12f0e1698868942f05dc50b48178b7e205a5e0c085011a06723e8c0e9129609aa34cc0e902e6040a2b7c7d10c1622bc1ab85e30bc211142aa87b686af172c2e487b6804710ec0848103105626fc344849111ae0c6c04f80e900460d5c173867b0d3218c4308846f053615ba5dfc5b30bf52a2e0ba849091af10ec46b47f9870a024c0348a8b0ff12ef60d580d301961b125ddc60b0bcd2d4e1508146962b175c2ea87b681cf0f8c1f080e7162907d602e852b03e92cc628c81b903622e1c16f899716a5045608a810b07e50bfe2968b30805b00b41b882fe8d63031c06681b50d6103de1dc80f707e5294e16482c3032a0caa030ca5300c12ee6136826902aa03ca49ac3491269272e4e5874291bf121440f844d11bd2ede2b481c509e52ed60228bb38496078a525c295149527562df89d494570b643b849cb8aaa28aa1f4c3e90619145e28b89ca9763026c3274b6f8baa2dba5d7c24b0492204a5d6c5d3050608f42fd4bab83561bc25d4c46507cd2e9e2f1898d888e26325b6c56116d92e96104825104350a860c2820105412e8e05e80bf15b92e862a48b1a973f0d141a8855c973b0fe45394b9b874a21cc1f080ef16292e661f183e101e2268a5cbc567038e14445ca8b0b10fa13ca5cac1c704d92e4e2f685f3044e29c2098c5cd0b9604c235cc58f0b2214dc35c4b9185262e3e0ab826a971b0c0c28984f097170e3c1cb8b18969f154c5a74ab183722ac25c4c02100992e1e34a86d4970b0b8c3f34b5987460fda576c43916b1213e28e82d915da213c1e44b83812a01325c0caa30bc92dfe28684ee96f32de42f146578abe195a5bec5fb0bc6253c5bdcafd0bc214fc339423d8a8a08f42bd467386a619ca5bcc8610b662bf44a7845c8ce7005c339494b829e252a5bbc37d14ea1ea240cc42d103128f62a28a3c93d30c7c4f485f095bb175456e4b758bde17c411789e88c470dc43114b3583561b12002c005039d1b2e00880090d951eee134826b039a072c47042eb85560f5c17587ba816b02d4081480b966a202c13182cc96e7201c2174b71882a0bda5b7c5d705ed2db625c84ec96d7032c069801a949716fc525886e964f14b4422cb27108918562e689da807f00fc30a4b438196034c3654673801e0064339414d829a09aa170c2e107912cbe0a9826a8c1f158c3074a2985be15345144b258a522daa56fc3a515bd1bde1bd86f691cf14ac47347b38b8e1eca58ccb43164916062b1858093270a6c4c94a33868e28ca285c50b165d1e461b9879091cf100c47342ef8a560bba48ec19712392bee2258afa90b3113442c423984722c625b5c4bf10a12da659c84410ea52d9e3908b5d93b61c325aac52103c50e6e2c4858f06b60e6a59ec2d316590c7e2dd85bd0b2a0c7a28dc51b0da9160e2c181ce954b155c4c347af802e003c3d74a7d8b92172c27f48af88a222ba1e3c4cf078d29b60d181ce9397011c0f146f78082011c37b49b194da175400b491d88162472354c59d0a8d1a864fa89cb0bdd017e0a2844b00be1aa4103821c8c4700b417d45838d421972220c45b15490c7e220868885330c7c192851306110a5e2f185cd0d5904fe225813e84eb263c2c3425f845a13ba09ac77b0c4601ec3bb87730c1a26fc12f89b10eb223642df8297053209d43a181350efa06c40dc851913061b5450384cf0cce2b542f58582936318344d8843116c928ae2ad8994936301ec37a877b137e1dcc1e183c9132e231c1d180250ef228ac4d8871102f6040c0848497118612443a180e102aa0e643b8845f0bd62cf44f687fb0efa1dfc1168a9c936317344d88a7c84bf06d43be87430ab229a446c883104be17244d84aa58aae179234bc62b0d2d2a0e2ac8a8284bf076c0da877d0e86276c2ac89b715f617344ca8183119e22a411980af04bd28ae01282d30ee614d4434877d0fd306c43f449b188b6112c4ca46238ef61ddc03d86f5145610e421889bf0c1a179c5ae872b154a1d644d887790c462d525aec1b50efa15643a14a2b937e1dcc1e188c7074616543bc85f10bde257422f84690ad6) (ReplayFast.packedGroup 6 0x9b4116802103421fba1abc089006e00cc2cf85a503060d6208ac96b01d622f206ec50305a60bf426a852b0966017a03dc01300120044018803300f60d5c08c80dd022a10c411d826f0d9108ee04580130012004435886e70d5e26dc30a8afb0ab208444678352822b002403d8011006200cc1ab80dd0266046400986cf01fe006c01b86dd0476231c1e186890dc60e8c1f7811508be16cc24786eb01462774573893c86af004c008800900f61b3c00d81710476004c008800900f61b3c00d843b084508ee01b8033118e2504248407b84761b8c00980090022006c1ab86eb00f6119421280cf0d81109604480810116205c101c90f026600d40188013001200443578203088e185437381b510521b42101c4251636155410144258102002422a88f711360d4a1abc0130012004406786c106ae1b5c2e386af08aa111c30384248847108c36044258f120d4a211c18d0d910d5e14586d70c0e0a5a11dc3bd00260024008808b0112020401b8033101a0fbc2d0859b0b66117c43a8a470d820a2c4878285051e050a107c50d00bd081e22c88110bce08ec2e582038ab60d4a0fbcab10dcd0526045801310060a0c5718953041e0d4a0a1c5b50b66017c56386ea824b09bc52982c504b60caa065c5d30bf617f4065890b05060a041318818819700541308819050903062f7822713aa14f433181fc816f0efc2cc85bb063e1f9c09b898880c70f244a3899703721fa202fc77f0eaa15bc05b87b50dd21dfc02f845b08aa0dd41b987230f860a2c3aa88650fb226fc10f8255070a1cf40a489930131017e3bf80630e0e02dc06084310dd2017c099828b0eaa1dac06587b7084e108c22387c3136a0f2434487cb05a60494137825514a6177410c82010db224b40f787f500ae0caa092c73d10ba23142ac84e312c613843ec85310b56100c142828f0f25032e05b84851586155410481f7084a032c07ac351025e16ac2a389070afe0a04046888a81970d441c382b916bd017e3bf80630e0e02dc060872308961edc06587550aaa03d402f812504aa2ba406386c4824b1c8c05b84590f86017c14785550ed610c44cb80630e0e1cf40a182030a8e07ec10381250fb1081e2df89d30be209f4231811f15c21922101c4c110b9050e0318707120e049646286b10fa9017e0318707016e005402f40f5816e030403187070efe1c8c22587b701961dac3aa814312321cf40c684310f6a229c10180f500bf033402f86c481eb049407a42038aaa1ba40ebc385043d050e03187070e46246439e818d016e10c43da86e9028601ac03482070d8a075c45380f5070a024c1638203048a181c2af89d50fb103d60a480f502de117c55f42078aaa132410385470abe15544ea88650fb107de30382a512922192065c77f0e46032c3aa413b854a2522065c6e90aaa19f45d240c18b9a0d5c3b5845b0195018e05b84310f6a07dc3e183c905a6018c391844b08b61edc29a886916621f52031c0b7086203043bf81f70f860f2401285dd02f6235c3ef8755073212d408d813b00c6019410f862f04aa2cac39e44b5818202dc3bf843103ee1f0c34486070fb2235c1cc89bf02f61f7c0818a1d131e17bc147828b0ed6176c2ee8b810f6a0a040fd802305361a5425a41f7818202dc3bf86070fb2176c2ee843108b2115422387230f6e0a2c0bd86350a6a1d543b588c30206125c248880504121e840708a1d08be1f2c4b983b107f608841f8857f0d5103060fb80b70efe2f1422d83750e460a2c3aa876b043e2c8c12a80c0884b11545e241f78efe02dc1b98a030f6e108421284310f6a112c22387230f860a2c0bd88d702121d543b588c302060e64010883103ee287442e888c940715543aa47db8732092c2c841f796461f6c3ea85cd016e178457e855513661edc58384470fb207dc3e1467d83561ba458a460f9352267445388e5112d0ebe558861e83ef10ec41582e3145226fc34489970f6a0ebc0ba817d1516263c245858f0bde161c11381f6875f1ed424b8491073211a44c789fd0bdd0e561c98ab91682119421e8495072a05d44c78b930b1d0b9e2e38182826b017413781f8816f02dc3aa87db0a062a0a05bc1350fb202dc3e1810d0efe060e30385e2826b02dc3e189bf0eaa12143da85e9026a280c0c18b5705ce125c21d87230cfa1f5442e81b10e7a1ae438383af12321dac14785bf13a227d430785ee8d73042434a85910b0e027604e898e8d230274333467d8f6a132c4ed85590d720d5c12388a885cf02dc3aa87c31406060c5ab8691137e1ed41c98399090e263c34483c9132e17bc503876b13a2187c33e8ab1004a0b9a503c7c30f6a18543ea82e313fb27f44504183816e1f0c3488489153605ec4cb8755030609cc30a828d0faa1606558866e83072a6c0bf80ff016e1f0c34884890792122c0b88a03137e1ed43b5818313a2199c503858f06c2160254dc0b70f861a4424483c905a6265c2458a03137e1d543da870715361c8c1d780cd018e1dac36289d1033e24f40508a97140e163c3ea853706c22e1254dc0b70f861a4424483c90d1205c450184850bd204d44df875502fa2a6c145876b0c2a217254dc7b50e7a1fd414785ef0ad6263c3338361140d1a4650180b7090a17a409a87c3137e1d543da89ef0d2205c4545817f07322b5438386b9036a1cf454d817d0e45))) (q (ReplayFast.packedGroup 6 0x139407a423d89ca08f20fac4e51759017e0fa805e8af713944d945799016017a2bac6a100bd15be565805e8a632c9402f452f956e017a1e5c3cb00bd14ae404805e82d305a402f45299246017a293c8e700bd0bbe177805e8a0324e402f41eb83d6017a27ec9ed00bd13ee396805e847f08fc02f44f98af2017a27bca9900bd13d64b6805e8483090402f44c990a6017a263ca2100bd05760ae805e898b26b402f44bf934e017a25ac9df00bd122e49f805e8913226402f442b9112017a212c88f00bd103e44e805e881b21e402f43eb9096017a0e9c1d300bd0d4e27a805e83a3074402f430b8616017a1a2c57500bd0ca6263805e862316c402f430f8b6a017a13bc52900bd08ee295805e841f149c02f420789ca1b62101c4e50af507de280805e837f13ec02f418389f2017a0a4c4fd00bd040627b805e81b7131402f40d7897e017a045c4e506210206272852e80e71394187403589ca14c2018c4e50b6d004e15285d3177d00462e385e2801300d401880810026002400886d700e61abc30585cd115e01c444d8353088a178a03dc2c7058a095413840738062114c0398b65006901ce36b860b006100d6009800900221d6c01a828b0d8100de2e585e2806b00d40098009002200c406d86d70d5e182c22985e7108e156436881b50dcd00d6009800900221d6c018828b0d821b5c357860b040d00ce09980d6806323a40a482d30026004400481010d9e006c019843b00e603fc03d808b006e00d44da8997137e1b8c01284030d5e00c436d86d111760b540c186e70a6a23142ac857d1289060e36e861d0fce19040df8bb88293004c008800902021b3c00d882b0065050e0e38b7e8067002400880130d92002400880130d82050c01986e281130adc141403380e600cc01886d2806701cc03d84030026004400481010d9e022401b80330d6208ec37384310896116c3578559118a0f0c24082fb12c62d620a1c6d3020201ec1ec840d0012004400986c100e6006c0a186e7006206d43684031806a00c44144143802600240088afb118a052437585cd02850526220835310d213042a88328820323a403980130012004404580890102033c360828b040501ce13b86e300261b2c03d80090022006c03981010d9e104c084810301ca00840a4820f0306117c01b80310dba00cc24b83c307920e2c04f83a30b2e0b4c4f6833100be140c3dd85eb04ce13ba0c1c10301ca083c07489bf0dae00d401886dd002600240088431087210ec24386af030626840fb86b90da220bc373420f8922205c218843b0da6060e04480810116243c2e689db051a160437341498dae004c00480110d66060c22f8491086205220c1c6e3006e004c004803300221acc08685b30c0e1fb41fb85f90b5a2dea0a4c10d0305040613b86e300f60fec36d83b100e6004c00480110036040413b86e300f60fec36d83b100260024008801b006e00cc4618a810862117c2f2859b07ed04062a4803700662a0422f83f70b6a16cc02f8a8d0dd501ce00986cb081e0404004801100361b5c0bb817f02e201ec01a803100e61b3c209814904d20d1436884890dba14ac296805f0dce06e43dd414980261b2c07282770dc6099c0a481f7806a14643738893041d052614782770dc600d436e842507d61bac0a4829b0dd2187c44981f6884b1b4413888b487d7181c21582c682930c4c36e86eb053618ec30f868715c22ac418286d10dce13c429687f080e7004c365840f02020024008801b02f61b0413b86e300f6022c0448081006e00cc1d883fb0db601cc1fb85b50b66017c375851307d60a3c14a8149121d0fae0bf86dd04d21eec01283250642122c587407384ee1b8c03d83fb0db6004c365840f020203940048011003605ec36086d702ee05fc0b8803500620fac0398269068a1b44212848983e610ae12a86d2884b09a40d086dd0a06109437381b90f7618843438309112910962818037006a1b74526805f0f760f4601288dc868b1b740d9894c80e701ec00986cb01ca1b5c004801100e60a6c3d986b280e70a3c045808901021b74004861f084a2ac4375887509021b9c14a83d107a60d14215890f028e0a1414080730b560854270440f80120044009801b0d9605ec360817702fe01ec36e826b04da08b431b8671081e104c21286eb10de0a320a4c5a10b360522207c0130012004400d86cb02fe05dc11682770dc601ec18983fb0d9e1b743188625020a2d1c5c4427780261b2c03d80090022006c1ec8411081e09dc35988ab0d8210963d986d686af14642c7410782fe041a13bc31301d6119446d8ba907c60a6c14e859504da28b4275855f0dd2268c51c8a930a561b420a1ca270eb501ee0a1801300f61b2c00480110dba036c1ab85e9084a1b8c07587d111b609b40828103045a068404d8021053e1fbc13b83ad017110962d9848886af050c009807b0d960024008801b0dd60d5c21286e2891300dc00980090066004440683f315e21b3a211c97302fe125a1abc8db01d609b41168465053a123c1f18595075628b42b189728287004c03d86cb0012004400d814308461b8a0a1c03700660fbc22f84310116022404086d706ae050c3d54425806e00cc1f7845f01160224040880d028716cc3758875102e243c58181428847004c004801101d61f440828103013612241f1826b075a) (q (ReplayFast.packedGroup 6 0x3741eb8b170192044c2048343104e07e40e884e10101037612a8371043d006e3bd810f10b217942ad87dd13b61f3c2f2855b0a92030439c826f04aa006c06880dd026a0bf200dc3b307ae032408980d1081207e40f7801b010207420c3c029021e21643bd80c10e0607a42f1881f030e069c38f41e98b8e17343e98767030e0a2c38f41a78e0621643d681e90a1a159c55d87670c2a2c6c3e785490372079c2c48587014a069a0f4c70310b21ce43d685310f9e14640dc81b105161d9c58d854903ce077c34c8aad11c2187c58f826c83cf0a6c2b5890304d1077e084810502f223820c3c0290ef6043c060873904aa232c3ee8afb0f9e06e40d88b6b03561d9c4e88abb022f27d443781cf01ca279a087c77b01821ce412a8b5f0aaa172440181df0e3d030608781170b92200c38f80c1030e077e1458766830f08242e485e5100608745af850f04b223da08bc8590bca172c0da87cf05ee219a087c559018306d43e74063861e0c2c53f40298ef600a40878738805f0cac142402983b600a401787bf00c6045c14782a906f20a9c1528767012a1ac43d6828b0dfa1d4438f87cf0a322e1c0dc82d90f761e7436b823b00b614ba031c7d3030e018c2dc85cd0ece26a414a823480c71eb456080630f9e20c43a840638786165c34489970a321a540d880631562158c06089bc830f1eb407588c70fa2236c0818105053604e45d841178b8e045c04887c6822f171c0ed80ff0b662efc2fe847d08f21ac408b82c70aee2f043ee88cb0ea1045e2e387ad058e05c43a888c50f9e1a540dc810902062bbc0d880eb01ca1f1c30986db0c4e2e0a014c02f0e06043c39c81170d62061c004876704b609bc1a08028822f09bc55581170e3d00a63e98abb0051045e14586cb0ecd043e01787bf036a1f3c3a888c516461f4c08b8766805f1efc40f802f021e045e3a889d10a421eb451289f5052a205c5c881b503be0a2c3e780d70ab2138426282d30f3a0c941cb89e8821f00bc3df8767021e06d40d681b30f9e1d4430a85590862231c4cb83c90c260b4c31e84e11772071c06b410f8ece173440f802f0f5a264c0da87cf035a06cc4bf875111c21b94323871e805f1ce401787030f7e207c08b8039020a042407480eb01ca07a411a82950536099c18a850d03ce07b4087431583d21eb41a985ed13c61a9c31b817906290d4e3d685630ea20c54298813900c61f3a18ac751051a14c43378ab10f9d08d64ae85ef0be209a42b589e303d706842c141e98f5a165420f831e83cf159c4b884ef0fe21f3a08bc739005e1c0c40f8117037a09a413689f5051e038407587670f8e17340f3850d0ace081c58584f30506117c18085a11389079e01787030f7e06f413680eb0f8e03940708269051e1dec303881f0f5a079c0f581e90d2a1c4a0f5c7c7061e181c3d6879d098e07ac3e7851903722e1c4fe82d30ea202541988ac507420dac45141eb898a17740f541e995de1c4a0f3c30f03d2079c11d83530582104c1f7816106b1045e3df87390ef6207c3d6811703e6043c13b823b0f9e1e7434a8aee821f1efc38187390f5a2aec3b385cd0ea2043c2a48695043e1f3c29686150dca1e74039841308620dd448d83c3079211743e383a305a610844b183ec821f1d442b385030e721eb42c48587014a043c3e784b303721f840d3c7bb053a199a087c7ad0a5a18543ce8431132e251c1e4831510f500be3bd8607103e00a42b389d50ece173401781170ef609bc087805700a20cac39182c105061ae41008750805f159c4ea8767037a081c4b882690f9e0a3c0178282822f09543a8410f8dc61dea017c5ad0b42159c28689d50ece0984131801b005e06f4585826d09e6117c1ef80e106020fdc3e3402f80a216ac13781ef048e16242a4802f09c100a63bd826f0f7e043c2d585a1022e09dc0d380290a56157c4ea8732834f09dc13781bd034e27d43b38263046a006a08bc77b022e1cb402e87070ea11cb63e785190ef609bc3ce875105b21c1c028872d0e671d9c391c2610e951c1e414877a8dc709bc0f7410f8ef6043c08bc1bd03a61ae4134828f0fea1d42087c7230e0e1f3c3bd826f0f7e017c3ce82d90e5a1d9c2e6875104aa07bc08b8057021e1b8a08bc2d904de07bc01c805706420cac18082c1050a045c43a83ef10421f1a396c9d1102e21bc3a88b9104aa07bc01c8321064a0f7c1cb88e48e471464389c7cf0e0f14c43a846e5969a2bec37246fd85161d4438f855910622b3457d85c90fb91bae075886e8c03096c30046e9802a08140d5812e8dcf0ec418785ae8dc70cac3fa41258656024c04182c080130024092413d801204f236ec00917911b6e004897c8db3002442246d780121fe2369c00916a50a8600482a08da3002449a46cf8012292a365c00914a51b160048b268d73002449646b180121bf20c2c00903090e2600483888d53002438946a180121e2a1c2c00907090b2e00482ca85a30024168434d80120d3233ec00910850d3e004834e859f00241674251801209421a1c009068518be004878c86f300241bc45fb801222021a4c0090691057e004815e868300241a0432b80120caa2edc0091045024e00480928b6f00242398861123a0de22dac44d173916c60e881be83af00241b9806b024e075a2c0c46913ba12422bfc3fb07d9139639983f281eb) (ReplayFast.packedGroup 6 0xdac143464f812a18121b3c44d06ce006a0cec36b0bbd02be057819c8c770c3c18589208c6f159c091419b8316066c04946338886129c34e46318b660dd42fe41f380b607ca30fc41f06d62652216c0f908a50d76216845286731a1435340a7814e07ba032c30f07620ce200fc01f06ba019230ec61906d9077e04d84c6805b00b40ef4395805a0e52011c02d004502de01680b6875f00b41d74611805a2722306c02d175d182e0168b308c1300b43f34605805a1eea01fc02d007d0c7e016831e8c0300b453844b7805a12da2ecc02d163916de016893c813300b404c45b5805a2b7a2c5c02d0d29160e01686668aff00b42ec4575805a26aa2b8c02d145d0a7e016829e8ad700b43fb452b805a260a291c02d1445131e016864e895f00b44e644ad805a15c2255c02d114112a60168812867f00b419f44a7805a1842252c02d0c391286016868a893f00b4349449d805a18ea24cc02d0c6d103e016863280ff00b403f43e9805a18c21bbc02d0d190db6016861e857b00b44cd425d805a19da11bc02d11c508ce01688e0843b00b43fd41fb84ee09420b7c51f0e5d04e61208138826327444e98393063a0c9402288e480c300b409884990d1e171c2e485cd0b4608cc2ab837709c2137416982ed06da140c2f3824100c21d0414587470726274c4e8831d064a05bc01a856703b61a442c7416f805a09dc3938047008a239449e8ace80c3140c2dc859b0b46087c10e824704aa0e1412c82bf057a0ae411b81fb114a00d443181f7061a03e403083e902de046c509875d0726103a119c5cb0b92168c00b8019001e0b2c2708559130d0236046825c8263172c2e485a3093a26542ab837709c20db43a185c90b9a236410f821d137208cc10880150261127634785cb0b9217342dc89950aae1d6450a8488893704cc06a44998b92172c17b85a311fe2a9427044858b9a0a2c379448185161ca2214c5491519076621481d888ff00b435286a30d061a2c1828b6c86ff0e740cd801a8677083c06b886a86730c2c2bf413986d6179a016c02d0ee501f60608079862a178a016c33b067201f403c837f005a1cc424089f3048227ec2908431027223cc23f4481805a1cc409c8749106206d43d8447f93ca197a011c17b004511de2888bb6855b148c5da4083855a020a07bc40301ed11d60ca86008183069406044498892287a239c3150f4d104e2428412833b12140ce445d890a1172208c485082111c6242860c874312141d0439f890a0e7a229c48509011146242847e803712b400d444f8956006a226c4a900351116257801a832f065c00d419b8336006a0c4c1890035062e0c5801a885711c400d441f888a006a0ccc19900350fe61fc801a8803100400d43ff87fe006a205c40b0035101e252801a880b129c00d439d873a006a1cbc49b00350e0623a801a86fb127c00d437b88ee006a1bac47300350dc624c801a86d7114400d4359889e006a0c8c19100350d4e229801a8693127400d43438942006a19bc40700350c56226801a85fb181400d42eb8c12006a0c9c19300350906305801a834b101400d416986e6293a09cc37f070216e42e385ed0f7100b609c879505d600b40b4842b0f4905a63b982eb02721e54016815d034a26dc0b485cb01ae08ec1bf837d14ea1ea4187830b0bc6181c12041a585d604e43ca802d02ba06940b4855109890696218844513f6006a0aec55702b905a600c8017001e19e2016c1690ebe00b400d85cd0f620dfc1c0837b0a32123c47a858682d300b400d87b106fe0e041bd851913aa123c2c389f3157900b63b981390f2a0dfc1be802d07fe10143d48a750f4900b609c87950f6205a40d2831505fa1c5c30582eb04760a2c3a4875f04aa01ec195805b073a02cc19b881b089a00b218ac60b0316066c1a481930e2e0a2c3a4875f04021734195828305022d94131888a85fb182c1c0837b08a6179c2a485190b0d069630581390f2a01741378199103a0024070886f0ebd018e1d88062818316942e485cb01810526187830b029105a63b981390f2a237c3d287b90c0a171c175837f09f206940b48b76834b237c3d287b90c0a171c20585b70da22a8c3d4413985d606943d2837b06fa147c18e82d90f620b4c09c85290e6106960d28549068506963b981a5003611345dd41a585fa0dfc1bd83430a92276424785b903490bf61be837b05fa0b4c47642fd82721cc417582fd062a1ec21a1c51f13c90bf63dc837f07020dec28e82fd091d0c5613b80d707020dec26d85490a3e161a09cc52506f60df418a86fb06460c7416981390f4a0b643d882eb03c2035c1c0837b09c215242c5413985a60dfc1bd83430036123c4fc8139019e1c5a1a1c37f06fa101c2da844d0f522c041eb43158a4a283217ec587086215244f9884c85d71dcc17e87b905d612cc3a488c50f610bf6175859313b10bae286837d070213b212bcafd0bc6155441c4251852a15d2098c131012602bc0a3424f84c21b22041c5d3010508d612882168427095c12780928107058404185a10bf907e61048553043907b62af81f683d314b444f41a7832a0de20c3c26f1201044e12883850426049c369410f921607da07bc30b01ed03761fd83ea8037006c3a840c190b20baa014c5511105006e3bd802901821ce412a810f10b2061c137801b0b4616942e587dd0ab6))))) (q (q (q (ReplayFast.packedGroup 6 0xbdc01e859b0b4207343ab84290de20c4c08d87410bca152426c8841037e0ecc1898031151a0fe421586df100e18ba0dfc30f0e9e0c340758957037d046e21486f1052a16fc46d874f12ba0c3a01ec1cd0eae0ecc17c82d308521bc401e80610b5e135c2f2403d8b4e1a843a0829511b61d3c2df826b13ea17bc2f880e103be08bc22f842f07ee046c1808a1310e20c840d1803d046507361d982f905a610a437885d107a6073418185af017e03541d6c7b30e850c0e1d984290de20c4c06b84c300e61abc53f83bb0e9e117c0758aa6839b0c442d985130e9e03ac1818965039607343e883e5020a21c41d6803d0c3910a6221875308521d3c342858d0006175c3ab4443888619763ab86578b8e178c2ebc6070e8516c626a8a1b096615ca221c4cb08521d3c001858d066e01e42f385a50b922cdc1eb44298886034406480cf0d5e1c3426183b105161d043a1868500c22ccc30382410bca0c3c214875688870c4c1fe80cf14e62544386836f0516110c2f2458d84821d0a273c58909ce161a2abc521036606b44bf82bd0466028450545538c7a092c0ee840f177203c4136453787e60edc22944f18a321d4a277c36106b60c92273c0a50b051246120807888e7181c5be445187f229ca221c5cd0e8110f611d81d086ef265c29a89bf07920b4c434875315da2ac41bb43f587922f0c3b043e78a220fd21f1c16b08a50f861068986876b01842f085e308960e962a88aa486cb064c1ac8a7312a20d9422243958726298432b848e846f286423084f101de08da1b4c44711090d7e56a8582814f029c56d434d8a6a182218bc0db0a8d0c1e2ab8551002d0b6e06480d10d8d0b3e2b3895d0b2613ba158c05d08160462150c42108a1065e1b0835b063906260cb8189012507e61da82ce83a30ca40e8814883bf06f4281855f09ce0c3c34e41078006041c37680eb04d60a7414d81de8283050424f41e981d60e941e28917020a040c012897f062e026c10e4107820e1c2c00181e90e3611cc19b871103320904226800908be205c38741e9820e1c2c00183a50e22066412080090e1e205c4ea85631409041e08381b50e41041e001810682bb03bc570836c820f0184388824101fb03f41b5841f15a613fa07ec06116b9037e05185b7092101d637986ed17562d0a02fc68306ed00fe12986b88007017c03a803f00060a6c14e8295051e11942f480df03f2028c1cc8431092a16440be854902ba03f40838b1b0de503f6001829508ca017c14e829b007e01d406f80a308620e640fc85910a9203f458d872882bb11c42f341078a922c6c38789190e81017e00182951476000c03a80fd007e0a3c150815d0562000c01f828f00ea03f4150815d0a06147c28c805f0f3e04d412a875280bf147c001828f007e03f403a83d9054205742f482db0b9a140c06b853109be041c2ab82d30a921544183805f0db2221c17b830d025a1a841a688410b61017e06b8799050e017c0f4812d03a20d32183c003053611941d28a7513de0f245cc8307086607e41cc86810b1a12820aec5030a3e1464397873b01ae057426f81070db20bd42a88735138e26d43508ae30e150b6e13782b18a321df4298874285431bbc28c87050a621bc2051c0a3092103f629080fc846b06f41338a65037d041e06b84dc81fb01d401f800305360a7423280df046a092c1cc82670b1e123c2c8887307c614dc1b183ab094a1a7c08340df88ca0a844d18b9908c2037c2b1898f12e603f4247843d0b6d0a8623283950541041e247849502fa110a03ac03f00060a6c14e846501d60f8c1f3810704da16541d58301134606f4516855f037e140c03a8047056101d623280eb000609b401f829b053a041c03f865d168900fe0018465161214341338b0a8007236c232826b10aa17cc07880ef0b2a16f42dd855f04d20f840de822f060213ac0df89730a06123c03a83e900fe2e6430086250cba0d7c192803f0092000c0e7407588ca21542de85f30b7609ac0788269045e16541f084eb12e6123c24a81bd0abe0c040df850301de01d4554817d064a0d7c25283770d3e110c16d81a10c31028e051848e80eb01d4232885503f216542de85bb07c225cc183848f0d0212841b1859085630e4c468898f06be0c92150c5b7150108d62328af903f3119456a41df8206077c08241d7819e1f120a2c09b053d04f60da87d6824b08242a984c103f2086427082590dc1044e27084890b56081c0538124804f06ac013834706a226c4359820900d608d2013c145022604f401385850bae04ac369806900d61a840174027835601bc0a38129024e1acc1588027043e08041b480b3012505160eb82a1028a1a420ebc12b0b0a06ac09481d70d65095e45982570bc11a7606b81828d2b14ac2c88b630b1101060208bb28d27112c550431b82f60a2c3b685cd0636179421888c30f460fec45587cc863705ec34987d70a32040c3ef81090a922ab40dc81b10eae15542ad8585082a22ac34c80e50f9a18242b283fb1436161c18d87a28d271a4c2ac87568d2701842f2883b079e21a2348c7810da62bac550468f9076276a332c8ab0045192620f85848bbf0c542ef441d866a0d94199411f8b7e199430c8a130c921074145811e8d1b144c531468b808e08cc082468580c2178a33cc06115a519de19582828ccf01842f0465f883e) (ReplayFast.packedGroup 6 0x3e446483c306fe10dc05b875681f30c4c2da402f81f21c9c1ec804f00fa1d34044870d011a1bc406284cb0e860c3c185823b05161d042e6810b07d61394403800b04c600bc02d8836821717342d683b707720d2c09740f987b201f43a680890e1a023437881b5018b1d4c011835c811b0224386810f011a013c3a1803f0b9a013c39387610d0a17841d288910c75023607c808900fa013c046810a807f1b7401f8008811b04b414787430bc22bf45bc898708ba1d5c2a18199052a0b14163874104de254c140808d018a222a096c5cd11660a543a0410b809e178c14b8295116503e6027810b0d0a03e2085c5cb051e022403e804f0c7614342f08b790a921d5c14e829b0ace2e5c27340f9973e179a044c0f90de202243f5810a8113013c3a183b50ea606d4393828f01120d4c0c9844d058e0e04358408980fa1d3402783b50ea604cc0448757052a0a74146866f0cd619144df812113122ac2044c28f009e1d0c1da8753036a1c9c04485b30a3217f45df847d0abe1ac41638171030a040c27c826712dd042e03e874d01f21bc402780890e860ed43a98133021605c40c9818504d6027411087570b660a9c2fe81b90362117c1198aa90211042e07c86f1009e0224181804f0e860ed43a9807d0e9a06d43938089026602743ab81b904d206f40858605012a0de436d8253058d042e11d840c813b09ac0dc8aed137e03940d88ab10c1219bc2dd828d0be202742f740f98e86063407c810b025a09bc17b82b0825b059c3a1410b8e86063402783b50ea60a3c162826f05f103e602780f902161d0c0c682c9058a1ac41478166811316942cd85b90b9a22cc3a082950f2501f6027807d102217242e58457130d01f61d8804f0e1a02242d585a105161d045b2807d1666098c21886af01a21bc40bd8a3681131c34044810f85161d02044c5cd009e1d0c5b285e115fa111c4c3853f0a82254c00986e7051e07943ab404f8e86013c3038756809f013c39385e9172e12d4498404f809e1d0455d804f0e8216fc087830f04a221bc2d48528809f043c2f4858d0b9a058c027830b061e0ee409683eb07c60fb2027c58d009e0744185830f0e861abc27282ef00aa16a42d68335029213d41d08a3d01122a42027c1d106160c3c3a180f700ba09bc357841d066a013c1d0416382c6079628681e482c714342b3858d0b9a09cc0ed810f07b20c4c3a1828f053a0a6c1f3875307de13b42738301060a15240b186810d0e179422f866d093a10c4146839902fa124a1f7c50d0ace165c25884e70a92179421884db10d60b4c1e0874c82c728241f78283050a201c0b1820709b10f9e286856707ce234a087c58d07b20c4c281810f03b614b411d87530ace12cc3f081e511a60a741f3c30509ce1a0c2a5854d0c2223542de89c283cb159c53d826b10fa17ca087c72703ca2244087881710de0a8e22f80e10a01043e2f4830b061e16343a18741021e0a8c13580e10a6e14020f2c7270bd2163414782950e82173408781e5050a03c431b41e58b4216b45ca8a9f07cd043e2c685cd061e0c2c0f285ab0b5a098450483eb01e203841368281037a043a0f2c283050a03c4275854503c914a607083ea89d70c3c1f68a090b5216940fb823905051366358818686ff0ffc1ba863106fe0de2190c177053a0c8226bc17f155a042225bc4cb162620aa228caef0e8d0d763a1824106ba199a224c17b1185110e2e4811e857b28c415e418b831617ec16143e5848201f21e9c17d02ea160a1d6c3b1061e1e4a1c6c50d10290d9629d853886bb0e9420f86848683265c4af404b80962d52190c0e9165e11a40ad430386a6178a17ec2fd0de2181c3ab8993126201842f285490aad0bf629280cf0e9a090430381b50eae1d4c1c9800300c21d3c5b485e5082a0edc2a48a8d0b22161c06b830f0496158c2d782fd0e8221bc09885bf0c720b544e742fd819a1a8217cc1b50e4d0166147816704de033c3a68aab0482181c3ab826b04d201640de874703de147c1c9803900ae0c9419582d316261d0455d852882cf033406386af019e1c9c0da875300c20ed422082410c0e22443ab852100061d3c13484b503ba1d1c17d8393130a250a078c16706b9016607082f70e4e063402c875700061d3c2018119007206d43a984b5126e224428a88b703c5016607082f70e4e06343038341058a025402c828f0232100c3a780f10366176217bc18d04de017408c84030e9e000c3ab860714ba0d020efc5870452160a0e6c4b70afd047e01e8753023e1d042e682970bca15741b781df05fa11443ab81cd0e9d077e21486f10a9214741c985870b2208a40da8a1713e2160a0e6c0030b19047e21486f1007a1d4c1de83131352047c3a783b10cae1d5c2df89f510de275440b86cf01ca0fe40df82dd05ae158c3b741bf845e147443b838d064a0c7402184eb11c9047e075886f0cb9046e1fc8364813b27d4117886f01ca06e44d481b50342047c2b68116807b10a4378803d013a1d0408d8757052a236c3a7845113aa159c294860f0e4d046e04e874105160eb4386409d813a1d5c2eb8684813b00f404e870d099610a4189806110062d945b48549076604b422483d701a60d2435086af151a104426186e6813b1d0c21486f100c217943428549074a090428f8415072605ec50b85870b2204243ef809c807b)) (q (ReplayFast.packedGroup 6 0x5e00c800f002e0b320d3c32905a10616030883083070dac1a984fe82fb119c57f417589760704528416d838e1ffc13684bb0465059e341836c82c7230c3cd414589660b6416f85b482771c840ed813b0e4a04fc37686070b8e06e4004825502961c6c0a2808d02e21c54163828f06f209a404a81bd0c0a08ec0f941458a3206c42c581b90c0e171c0a28109020603943098627155d052e2f1878901f50516046871b00f22b04461413f8c0e09bc004825511f2069c164413b8276041c38e8295135e27542af8269037a08fc38a80f9011a1c6a07cc3b101f104ee14a81070b7e076c09d8abb10de09a440b89d313a227542318563106a09f40d1883314d904ee083871d052a16fc4ae832110de09a440b89d501ca06f42af8563047e1c540df82d905ba0b5c3b7412d85162a5208fc3ab0b32106c5224115822a125a08dc46314cd045620b8494821f10cc1e0410b8462097a07cc3f90d9d032e030835313b503165568048816f08bc11940b58e12000c380409d80061ef202cc1d303dd00be2e680610ed100263a1802f0e8e002402c8353013a1d342218490813b002402c83530e8609042f3854906ba1d4c017845080b300bc3a3809d00121d0c02c874d08b21ecc08f8757068e0d442e483211672200c40880b50a3a0e4c2a482fd0536161c2c885eb06bd01660178747001202dc02c808d0ea601845b4408d8b162bba02cc09d018a04543a780590e86172c1db808d0eae181c2d988fa811b00bc04e80c5022a1d3c07f83bd08260024367808c818b02dc0178747013a0e4c07f83bd0826002445888c70786123c3a9874f0746117c030862f16e62da205bc0090862112c22d8377130d027602c8009026600bc3a387430de2063405b860704821d5c04e8247058209bc393899305fa092c21888c3029a16da04ec7430de202dc12086070eae000c3a7802f0e8e0024067874d0726147c2c8858f0a92159c187809d00c2110425f85e504ee10c422583f5130d02763a180b70c0e1d5c01787470a3e0024067874d04820e4c2c785630b221d4c58981b90a9a23340d889bf0c1101660048743013a1bc405b82b900b102de0178009019e1d343a383b50ea62c4c28d85490bce10c4458409d851e0274017874706ba1d4c3a1824100120d4c2f3854911b61d3c577811b0e990276017874701fe0a3c0048743016a1d34209809d0ea60ed430382b705721d5c001874f03ca09a4046860f037a1094393409d805e1d1c05a874d001204cc3a1809d11622bbc3ab84310a92181c2f340b5801200bc3a3874308b21ecc08f8757068e0d442e489b700062ce42f2874f0a3a0e4c2a4853f0a820c842c38591151a09a4117830f037a060c0fb85330602076c01eca870b0500260178747007a1d34386874305161d0405b86f1001210ec05a86070eae147c1c988c3105605d40be89bf0d120b544c785ef0b1e0a6c04c8582816b00bc3a3803d0e9a1c341458741016e1bc400484b70ea610ec2e685e10d0a2bf405a8549074a1d5c20a851f0726230c415817502fa0b5413a40098e8609041ae819900121d8205bc02f0e8e0a2c3a085cd016e10ec22440b7805e1d1c3a1824106ba213c3a9403d805e1d1c386828b0e82173401e86f10852032405b844708aa09841f0812e807b00bc3a3874305161d042e6849102f6112401e89bb0fbe295c21884350ea6039408f81b1069902de068882c81231a940bd87df08922a0421a81cd08dd00f6017874706ba112421889b70079013e136822d142e040c0a28104805f00bc3a7804f0e9a2a8c017874f009e1d3405b809100060d743a182410bd2179c2a48b9f03ce031437888db053a07a2062c40b033211342228483071605b43308590816f00bc3a7809100060d7427840918e861d5c303804f0e9a043401780910e9d02d63a1870d08ba0a2c21384210e820a943c185fc809f00bc3a7874307ca000c3ab86070b8e21943d985e315fa1c34223828b130e04ec3a0402f805e0fec3a684030de20ffc1ec8743009e1c34145874101121d5c2d98607054a032a044c17b0876008c19081b9036220ac4df8997092e14ac30c84d10732079c1b6404f805e0fec3a684030de20ffc3a18133009e181c3ab80890ea6023414a8abb061e0c2c06b820f09ed023609980890ea6018422089bf0e820a3433a808d093e15d44f7837708be04fc4c3408d8a6a16ec2b189870bda117c09f4089937e0c840da809d016a14642c58aed05360a3427386710ac61292027c133005e0fec3a684030de20ffc1da8753009e14643a181b9036226fc04489970d122ac4337828d1352185c05a87570b6622cc04640b5852a0272046c5fd051e0de4134826b04fa02541158232811310c42f385490daa133c044407d8c12127c4c4864d04f602d40a58120809f0ed43a9845f009e0d5422d8acd0a92146450b86d5099e01f4044c3bf0b3216e42f1407d8a321b5426789bf036206e430589970d12028c2b28695075e088c29e404f876a1d4c099804f0862112c4c385350c15013e2f380370a92261c29a85190c1610e42198575037206c433a86d50c120a34267898904f6259a017c07d0e9a013c01780890bc2179c218868901190226017804f0a9202242dc808d916604b44ae408980fa1d341ec804f01121c3404686f1018a00bc259850709aa0b8c16f87430362) (q (ReplayFast.packedGroup 6 0x5b6100800882cf0ec453980c905560b2a0b0c5cd04c2082c33b415d842e09a414789190fea0654015883e82b307bc0f8805d010105561178123846209a2075c159171d037e10b800880a70c3c07b830b00ba08ec21e80530cf902ee2b3803a813f129c35a854e808316ec5074011914e224414782930022010405d828b013e03fc01d855f0b8e181c2ff845f1582037a04fc0bb051600442e387110a2a071c45388910526010407f8123051e09b401d855f01d6117c30185b30ef20f7404f80cf16ae1dda075c8a711220a4c008804101fe0a2c05d85c701be10c400489db124d02ee0e389f5017622e2051c8c7137e0f0c54786410c7e1264352846f014502ee0e389f51122010407f851500220a4c13688a7007604cc09185610012075c0868b57017609e42cc84b309761f5c4ed8431092e0d040df409f8ac2071c448829304da229c04f846104be08da04fc56109d20f7c2cc84950b8625ca020c1c713ea027c0208708813f0044448828f0076157c075809f0de9048e2db809b0142078a075c1c700832c3428a8891038e01045708522813f171c3038bbf0bfe076c2f1827105420584162401191220a3c0e3826d13ea09cc01d855f03b60044075828b013d03ae14786f510be03ac40f85c70c621de204fc09f103e17fc1ba811103260d4c3d98862813f1c9412088b30f2e064c40888628023071c44889f50516004404f82410f2e1a1409e409f8076157c0e389f511220a2c0088199051e207c04f401190be1c4440f83530021044637680eb0e3902ee1d38a8f0c86127a04fc5ff06f600241c282c680972bf4324403b8076027c02584010012142c5cb812306ea1e041208401033222cc0c287d70c6216cc1c4837506f20a9c15985f9003602a411e857b0435023e05d81188097027c2858515038e012c0f181550221012e04f803b01fe071c28a815d09e6023c2c7831900961a5c1cd415d8072142c045809f00760024088815d02ce1df43b8855900c2102c2f085e503e610c420388250eed059e01d809f0332091c448828f04820b1a088c7c90ef2044403082410bc105760e3851514ed023e125808e82ab0924448826d02aa092c0ae414381a2176a08dc7c1019e1c8207ac7190929027e0a184b90a2a22440e3826d02aa13cc285803b01fe027c07780f5044e092c0f0849d0d0e1aec18283930b0e13bc2a740f594c2163c18283990d0e18ac025409f8366050c25c84bb0a2a22440e3850b007603fc309809f044e154a057c5590011020e285877d010617a428585151122071c0a184b904da055401d80ff0c0e027c147824704ba0b1c0c6828b0e41027e53081e30b12163c04f835b0096153c34d86268107142c44881430972164c0e3826d02aa00ec07f87d70006046c51285ed05361f2422f812307fa100c3e0879f013229841568af70b6e2d5a01dc08314aa145404181c7008200ec0ed80af028609b418980470a2e12c425c80e9006a09241b6800902da1a0c00e802505320e3c42484df169e2dc425440af8a2a071c0208b0d028613cc13684bb015e0c14074824902cd00ee04181c70a2a03d4586826d028613cc02080eb01d212ec057824906da05b4341803b07a20c1207ac50b0efa050c0e3851509e612ec0e38515161a09b407580af038e09b4134828f097609041238249049608cc1638171146102be28b8a011485020e285870505ee1bcc0308891038e09b40aa828f0456076c13885150dea020c384829b023602bc1a38351136e15440048a6b04120e1c07a40af80c208ac00489db0562263404c86fe810708ac3038679058a0b0c1118083015d0bde448829500121c2446286f484bf183450042518b360942126c4b30ace234c3f0811b060a1a1c34186690c22161c2c483990499056e1c9825f016b0e4c477824b02b61642002c22b0bd202d400185bf052a0bdc1de83b10a320be437c839312ba205c4e885ef167e117c2b182fd04d609a407083f706020c7416b82dd09421dbc32c800485fb274c4e8839302620b5c489895b02b623ba17cc22b0bd202d41d882950b7e0fec3c942f7852a16fc11585e9016a1bfc28c895d102e27444e985ef167e117c2b1897305ee0be44c884fc85f31bfc37c841305b226941f642f7852a16fc2f7855f12ba17a405a85a907460bdc2df82ef09ea08ec37742f795b21be2128c0091302156c12886ef04aa121445486ec84a30bdc12886f885ef08ac2e380b50b8e1c242e686f30b72168c177c295144a0c2c0f6c9f50bde06f40f6425180c2171c38485cd0de616e42d182ef144a0942177c31303b614ca174c789174d0ac611586f5118a1c2408d806113b610c43768a6b16a21bcc29a89d113a625cc2c7849704ef092c2db42758726126448984a90ca62a0455c818084bf239424e8a6f093d08ae11582410de908ae11585e70456178c4c082538ab60022115c36b04562604116c789001108ae20f836b123d0836106812e8453276c004422396a22d920f9c3150bc907a62c882290b0d0716296813482fb14442b3839307320e4408d81e9161617cc2f681c50b2616542dd860109da12840be8a4083d314442b3839307320e4423284690ad612e448988d508ed074619182e90639056e18488e50d02011427784a0829b11a414e8a1d165e05340ad41cd88d223bc24e41c187f6018a0dfc399081d) (ReplayFast.packedGroup 6 0x1c440f883fb0e2a03c427f839f085e11ec22f80931502019c0b8878681e3169c16140518e2203f409d870f0b9a0a12015c0ff00a21c4407e813b0e1e098c13f81f10056037a028c71101fa04ec38781db000e1c6c028859b00260a0c10280f101f6052c58d86070a921c940aac0fd0e4214640838a8d049903c6388800709221c6a028c0ff100e03c438880fd02761c3c003871b00a21c94083871d07620fe41f880bd1031014638882eb03ea0142078c71101fa04ec38780f10e4a174c23940b782aa1624112822704d101fe2c183e900fe139c2c8867b0d860e4405b40f181fe201c38880fd02761c3c0ed87210a32001c38d85e9020e0c84078871d07620fdc1f8830107f6234c38a8393150e060c2a48b1b0b9a0f2a0c1c1e702d3160c2c841318482177a07ec0610e22001c38d8229088e115405780fb098224ec00c81690572060c38780fd0e161484110872508620904434829905a60bc438a8035168204c20c1c22f043e1b020b4c711000e1c6c0578061045203ec07e870b04421c9400c8431048221a409281e105320bc438786e1006a1c544e989d1012a2d0405588c281fb001c38d80610e2208a407d84c104421c9400c8241015e076c0f880fd055a122401481e10e1e159c28687150dc2274c4e88393012a160c2c7405185d6174c27c8050825f250c100826116de19dc0eb81e281fb001c38d80af04f2143c12280fa816f0b942d840b58762037204dc1f10389014615285d305d6066c2fe892b06f60862009c311061e1c94083871c800f01440da8721013601440038725020e1c7425a87150026173438880b5048203f205ac0b5086208a205ac9930a4a26fc0a688c30156092c05a856314c102ae47288970b6d026e39082210e21014638587110156014404d405985a6149a028c0070e16004c13781f10436065435c816d00b20144105409b80261bb43858273016e1c840dc808d051a19bc3148ab101ca23f4081809b009902de003825c8157004c14782a5065609a4392809504b606f4055826f0dda01f613580e904d20684020812f167e01f44e785ef08720b8405b40ab800e109405587210476023438a415b8b821e12009c70f0e22004c0ad8a7d0273094c09c415b802609040abc5e302ae178207ec06101f9004e00987250b7e001c14a81070e3a0c3c0b48521132609a413588170c722cfc4ea8041037a038422f855f03061c840ad871509fa16a417741838a421c743928007096a122c38a8301039a04c416a849e82d3041c38e830f0b7e1c2c09d80d703f5004e00383bd0622171c30388650bc62bf40ab845d0842253c2fc828f0abe004c38582210275004e2a4801282af107c10181828027148413481dd0b11001e38880070e1e004c3038abb0e49001e003801902ae1c2c30380bb0e49055e003850d0026055c303828f05720adc1958725059e06f40534157800e018426583bd0026181c120872502ae1c545b385dd0a5a05a417f845d0d4224ba0abc0070ace14340ed806107262a342c78549048e1794218814d118605c405082c104de1bb41e188f10c0a160c2cb810a80270064003c0070482181c392856701061c8400386070e4a141c1208971037a1c2c001824d06260b641c98081064a07c45b040078e42055c385813b0e161c3c01f86ed00262a740e5850709661f842e680070e4a0b9c2c5826b053a139a173c0e91002139a003c1f10e1e00fc376892b02e206e4081828d01ca001a009c55f0ace1c940098b070e3a044422f887282af1c8428381c701761c940db81af101e0b9c2a484310a12267c1e140d582ae11ba015c02b01a90c6617981a5062a0f5a181ca1d13310bf6171814485f3080c3ba42f78b9208b2174c7eb070505761b7837307ad00260ae800885a30ba400440a7814e0022165cadb0011032e06580088297052c0044027804e0022161cb4b001104960928008857f1a3c004425784ae002215dc6e90011084e1098008856713ec004407b80f60022158c8cb00110ab647f800885432464004429f95ca002214ccb4f00110a4e56e800884f31854004425f9646002212ec531001109665a6800884ab2d7c00442459466002211eca97001108de41880088463214400441ab83560022117c9550011088e47c800884432314004421f870e002210dc7f5001108661c28008842f2424004421591360022106c8270011082e41f800880d301a4004406780ce0022104c21500110816104800884071554004406b80d60022100c205001107c612a800880df01bc00441e3843200220f0c21f0011075e12c8008837f0a3c327832a8113000c0444193880211320c2c243040501f62ca85bb078a27ac012807c825f0c7c5ba4019830a002200ac459088e115418a85cd007e1774097801504c2083400c412f87fa034406483d5059a0b440978b11085a2032097c26f0b420c3c09782070012138412a815882c31ae40ca8161007e0aec15f818d02e2090409f82210b9a09cc0c987250f461f7c28f83931502230c08a80eb086217940b385490f9a161c0df836507b60f74191826b155a0a7a0dfc587094212a435e8aad150a15ca0c9c00303261c7438a885702cd064e00182210c6a064c2188455088e230c24b814d12e614d435541938b9a17942a481670f360e4c0c9416787fa059a0c9c51f151a161c0e9855f048a)))) (q (q (ReplayFast.packedGroup 6 0x1b7c373845f01ce1de211cc45f01c213f211bc43106860dc4551877907860c3c1858af2845b030c3bc405b86660cb402d83a08453080404b812b051108761d8815d12a1078621884490449064636682f90bc105d61f9816b82d608720a3c221028d04a60948292824f05d40c940b3824e04a40958213012e1b2402a806b053e024c0c8839d016501be03781e0830b082c0c28204828f04144ca413386020c2c3f28778818f033406386c880e304cc03840d982660362003c147000d06460c88006844f0d4c003406980d2001a035c06b000d0336066800681a7034c003418f831e001a0c6c18d000d089622c8006818f031c003406f80de001a110c45b000d04ae0958006824f049c00341298252001a10fc5e908e100c62f48030843b17a4229420d8bd215f2008c6030021082e2fc8010840b17f400841fb8bfe00420fac37b002107be1a2801083db15dc00841e7855200420eec2a70021075e23c801083a70a9400841cd8bee00420e4c5f50021071e3038010838b0c4400841bf8b9e00420d5c5b30021066e2e98010815702ac26341938b2e16d20c3c29b1651029e0f880a682d3147c46e410f874e043a09ec5d50279025e13082ba806f107c01b401f812e007a07bc30f01ed02462f180790bc2080c048416187b20c320aac4550585054e3038abb002100de1208036829f12ec5bf414582a620d209ec205062d04ee1ba801080a7102402940098476017413781f1001207ba092c7690e0a0e4c189883d024a1cec09d848f092e054409e828f054a00440018041132602ec13a88e505aa2c8209ec393092e123c0a8873b027a04fe595836c827b0e4c4c98249117e004418885d3072904ee3828769024a1cec21c843b000e06ac017813b147e033435b413b851e0a940088041004e264c13a412587260c4c41e81db024a10cc21c843b000e0a8409f828f00220104013809f030504960f8826f03b6123c24b815102e20b0414782a5002226fc020818313ee027a04ac09506560a84003843b010d044e1db84150e0a0e4c18985bf052a21bc4e889d3102e1b3c4ae804101c2117c1fe830f07ee1f041808b2106460b5413a809f155904461c981e903b60c84086c4d702d1041e11c8546820b112c00340fb8b3e16a42df81ec81e30bd427040df8856064a06ec1991251033e18a865e812310c432f88c7083e0dac3f9408d84822d9203fc21301bd018e001873680971b341b5841f0ca2272c2f0402781d6053a011c253121900560f882c880230054008881f021a08b402585e2802b00443e2881f04ad004600885190fae1434290825d0e7d00460088709002a1cfc0138007051622ac3b687810b9a07c412a802b0fae008c15f87c4805705ec0848021137603944558a170362014455886130c361a94048862701ea0e64026402780221c2400a873f0f0207c41588027005601443eb80dd167a08a2028ca17037202342c581b1016e135c119821d020900ae0088709002a1cfc3c081f10562009c50b87c50056200c3eb8549037202dc26b807f0b062452013c5c90b96161200ac0110e1206b40138015086206d43eb803980c208a2013c0e512fd005600887090366188434380150f8a009c0bd88ad063622ac15e87a3060a1f3423b8062804f1f1400381b500561f5a00ac1b3118e06d44ce897f004612bc119829114b1004607f80150e7e00e43e2810d01f6033c3eb80af045210c44cb8011118e20ac1698025035a138430980d70c7a071c5dc401180721f1407d8051002a1cfc078810d08e2033c3eb82290862265c0038693004e14d43b68011114e0c0c57080fd8d7e0db42b9893281f7207c078c0390f8a043411b87d7019f00540da873e80a30054290873e8073005439f813d00c200ac114800710761e0414581250ed9005600a8781103e033a00ac0150f8a00e43eb878104ba02bc015806104de07c411481e103c6143c10380a711ed005601c87d700c20ef402882d31056001c00a825903e203340e282fa80a3014400380390fae0376030822910d21a4a028c0390fae01843c0828b04de1db40f880af03c2078c0b6811280731e0406e80070a3201443e280fb0f460b6446e803901e103ee06e800700ba03c613782a1051e09a40de820c81bb01443e281b90a32132c21d89b5105625ec1e187cd05a606c40a28526819f00fc3b680cb83e22aac145800680a30144047c0cf000d01463c081f104de0a2c3b6805102c2019e160828f12d20caa028c28b0eda1e040f8826f09961024028815900a207c4004c1bd040e0022028c05d03e209bc11d82b3178e061c35981d30d72023a027c359000d00ae03084590451005600c84710195004e065800781fa1c8400381b50e15001e38880130dda03f409d870f03b6001c38d85cd027e124439281070e3a00542f281670a920554159401381fa1c840dc871101fa04ec38780070e3600ac14782a500a21c9408381bf0e3a004c1d883f90f2616e4248402b8056013a028c71101fa04ec38781db0e421464003871b051e0a941958725012a041c1908041167e06fc134826b0e3a038407283b101ba1c541c981830a9a12a40e48608809f1c44003871b00a2169c248871101fa04ec38782810402014413186c1040a05b4003871b01f603fc38880fd0276019c38e8111020e013c46d40678b5a001c38d82ab0b4e) (q (ReplayFast.packedGroup 6 0x1643bb800712b2146401e805d83b600ae28c802a807b0ec40e2885b03b608942f285491396075c36f806502561dc43ac839301fe201c1fb8301135216440f4803c804301644ac800d000e1bd401080a9018a1ddc051851907b2022c42d827302aa030c3b8840900ba02c42a48b1b088e025c58240b189661354169832f06d20e8405882551329030e259811f01861a345c681b905ae15840e5833f0ae217142cc40c58dea1ddc05182b3160902a637a80210ef2028c02c877701a2216c0aa83fd076206ac5828097045e2cec0eb828f05d1028e14587588043008402cc007001a256405180588023216c0e280110abe07bc273814711e5028e0ed80518a32014202cc00d000e256428c8059014610ec1e180790791028e28c81db0dea016425987e10372028c06389bf15da067c01181930eb2056c2cc83c5094a1824250827b09a61a9c05c80ed071a03bc06a8ad5081d01660ed86f50372028c3b880a9087626d41e480590ef102a60ed86f50372028c3b8823b038a0174063819f087a15bc29787790abe091c5cd88c7090e0d5a051c51905b22334087816903622ac448286110c4a031203ec20300f902560ef859080df094c037409182aa178452f806e80ff17843c885e280fb07bc09e407983620bf2017ca1d01450036006802f0196216c4ff82c500fe07ec1cb85e2801b00bc03e826f10b627fc0038079012204ec04a81d303ce024c0ee82b5019a179c22782030152003404c89c1048903364ff885b012202540e981ab083e0332048c85b13fe0242066c36b019901f6138807d005e066442d802f13fe0b1c10c81f5040a06ac048407d80fa09c2065c02f10b627fc0e980070bc60264113407d805e216c4ff82b503a6032c03e80df035610041b380cd85ee128a065c85b0276024205ac519000d0266145806c812b06ac0df408382ba28d203fc18b058901f642d809080df080c4e3405782060f0c070886c80a7207c03c402f903e012a011c19b007d00860478776801306d4003c77d000e008c12081c7001205ec4dd810901c2014c0ed8003011203943e487c1004206ec0d0802f016a159c0a7402f8046071c1208009000e0a2c3b4805301121f04017815503e209544868447163615243cf883d0221014e0118241000e00240bd81c70c6a1f7c39d80890f8206b40414009800e0a7c01181c704821c1402b873b00061f2400487c107fa01bc1598053061e059c3cf843111a2034422f89250d6d01be0f8850d0ace0794147829d0536086c27386b90a9205b40f1400984e607c43828095024a1e7c004813480af001c14f8023038e1484003824104e6173400180bb13261f2402b87c102aa0ec41fe816b0f3e28d41c980270862111c2ee8087121a1274472813d0cfe0c740e8855f06c2161a02bc9bf013100fe1308228800f008c0e3824100061f2401f832100ae1f041d880070ed216fc14a815310de205c4e88b3f00820c3c1d680e112e6117c1fd83f70f3e20f41808897150e2c8458c83610305001e11285cd16360554101890d0256001c0c7815f01a61a8202bc0230482071c01f80570ed20a544fa886f00fa0684072899d02fe29e40dd4057804609040e3803f137e0c8400187c904e61734146866f0cd618a4322812113122b8439d81f104aa015c48683b7020a04ac2178b1b08be1524003807f02e20c4c0848aa91711015e129806e807f008c382811b007e032c3b4802f00ae04142f240cb8482071c00185bf052a27d40a9886f13a6274459f8041028a09f40d181ff0cc618fc25e896701e5015e0118241038e000c382811b031a1f2413985cd012e0a34337868301961cec137821b012a0a3c195812504d6015c3cf80e108060462065c273004609040e380030e0a046c3e4852101760c24065879f01ee033435b40cb91de049201fc0230482071c0018705031a1f242ee820304a624341db80070ed221bc40b80e108be054c27e879f107a044a003c12b048a001c19582090501008e1258023007e1c140658139011203a2011c7c114be080c01140e98496080c129890d0b9607da065c03f0e0a04e412582750406094c4868a5f04b501fe3cf883d072602dc086403f81d200fc0658768801b0034108807e81d31cec290824b0406094c4868a5f0f820a4c1528549036606b44bf80e90272267405b8282854b092c1018253121a172c2a4870501be02dc1528769051607da152c24b0406094c4868a5f0f82172c20a827303ee026604c82a181d61d1206fc41f0332037a149c24b0406094c4868a5f0f821f242e58139136a07da125ca5b052624341258a69053f0a2c3b442938b96178209cc03705ee04e448642838d1612b213ac85b03ed020e0bd8a310fc6267408188ab142e1e7c07080e50f92159404180b484b719943e0421d84b6024a0fbc5e10bc62bf41018105121906fe09d8204820f07140f781bf020e07da0ecc3f90439069e0aa827482d703440b5806501ee0c3c35081a703b109fe2e6815514d2297c13ac2031329082e09d81ab0415099601d89c68127079c0ee809284b30034132416b816a05ac03242578b9a04b2127c26f031a0b22125c2210bcd07365b285e5039a1b7c4e5424580d2001a073c2f305e21df416980bf05120c4c10080e7160a1bd205fc0bf049d039e2f285490a3213544e581b9036212c42cb84b30d42) (ReplayFast.packedGroup 6 0x192c3168087092e2874026801f00022aca015c01d001a001c002817b020618d40dc80e50a321f7c02740218ac60082002c055000a1ddc00e800d044a087c3664021955a015a002c009001a001c002801d0a3200ac01080b7064201ac0dc8059036205fc03f4021800a001c02a800d003a06e42a4854d0a9600843b185bf102e21bc072876e804301542e6803f1636008402e402b805601040038005003a146402c81b1037205fc0bb80b700d601fa020c00d000e001400e82250a9215342a58af50bca12942dc86710b020a344e88423095100ae0038005003a1464020802b00b30014008c007037206c400e8519016e0042020c225000e01542a483630a96179431985b9083213342cc4005800a015400680410dfe2aec03a4041800a001c283801d001a01540c6808f000606d439a897104de086c55d824d037a1d8c189832b010201a40568474800b007400680070082023c0018701061e001403a4041816a007400680550dfe063400187bd00121cd40f8826f04360a3c0208b3f04d206f403c879911d6015e00e8393000e0c8c0b4830905ae017a02ac00700aa019400e4055800e06e400e8519137e2bb4027808b12c100b60c6804a803b00b400e80550eee0904113897680ab015c00385190b1600b40068007063e21fa016c007036a00b400e80550e6a07c4120828b0ec6095412b80cf0bc5015602a8057800e14644cb83c9128e28a4171804e80ab10c4016828b04820a5a025c26f03e2019a00ac1f1002900b600e8777000e14640dc802d1452012c4cb804e8097003400385bd074e0f1c2cc402d803a001c3bb802d00121464145875903721cac2188437087e04dc025804f075202e407080ed01de1de4200830f17422bbc05b877109ce08ec1f5830b0abe16a4080404f800e06c40068ab10c2618243088563008226f42c380a50955012e0038519001a00743bb84b30ace25c43f0804b0752259c05c85bb01da099c07784a113ae17ca025c007096606c40068ab10c12198c30885bb03fa2d22016c01d0eee1bd40038519009600b43958699009e0d0c202834900ae1d642e68b1b0a92272c1dd8aef0daa01ac019877105a608ec09980550661015e00e8777001a1a642df89d1023a1bac14a89f5102e25740f5846c809f00743bb800d000e1a640258519009e10c430f8371118e251c34483c9145214d43bc89cf05b212840bc868100ae0c14469830e809f00743bb800d000e1a64027877115de208456c85490ef20e8c58d8058809f003400e872b0eee001c0258519009e1d642e68b1b0a92272c36a82d300d608ec159813306660cb402a837d07761b22035c00d000e12cc2b387e109cd013e2df86eb052a21bc40b877912ba0a8a016c00d003a1ddc003804b0a3206dc016843107860f245148a2b0626049c11b402d801a1bd400e8777000e191c28c81b7009e2c6c2a489cb035e1b5420a82df00d6263c2c389930dee00b2035c1731296038c0208608809f003437a80070c8e06dc4bc8758803b002400e872b003a090418a8a5f00de179a00ec01d00d6013c18a80c901820344364808f0146003458d80bf040208bc129828902ca084c1578217010a01c2035c01d00d600340608315000e146437a81a501061d644e881b90bca15244e5836905a606c426a84b3022d020e0608315034a2c6c4e583b306d20c6407380b3017a126a035c3e5003b0074035883d066e0c540418b1b0eb2003400389d10b7e1dc414a80f910de205c3bc863907ba11ac1ef85991716133c18e408393960ecc041406b803a013e0f8824101b90076027800d045601ec18a8771001a001c28c827f0b9a2c6c2a481a703b20ecc3bc80830a0a0d24159878f02561aa400e81b1016e01aa027c04f062a0232035c699005a010c03f404f801a08ac096804f04821ab44e8806b000e06e400681b1022d01ee03d875881272484048c17507d9022e00685bb0b7e050202ec22100b901fe207836d0c26196c0e78b0c80f71bac07c877880f308ec0a4823f01b6090c106406b801a0a544d7800c80b31b3c3ac405186160a5440b886f01f608e2015c17702fe123404a4015847604d2006c00d00a1004608180e50466186426b8399022a1842006c011001a001c0e3885b0296005416881b50055005600881c710b6001c00a81b501210146028806b000e06d4006800700b200ac37f4059801a10ec008885b038e001c02c81c500f2074c04c407980f608140b8897480b310ec2838059105501ae0288007036a004400a800d000e1cd4032c43b016a20ac2698997010e02dc15083ae802b09bc00a405980f20f0a00ac1c7002a088c0ca809280a30024008800d000e016442d81c700ca071c42d805080cb0bdc57e85e300bb0414143405185ee2bf42f1810500a2247a02cc85b0022071c03f818d04de071c162821d049d008e0118021804200f61a7826302510086035821480230044003800d004201744ac4011800e00340108011096601643bb851910b625640ed82250bca15244e5841509ae1f8450b8583071900460068021007a004445587788023001c0068021007a1de407f80590eee216c4ac822502aa17944e583b3011608ec42d81910a32076c03287591352236c4b2828f0522004422f81c90469022e2088a3480cb216c11285e5139604ac0e6828501a602fa01ec00d0042))) (q (ReplayFast.packedGroup 6 0x125c23480a1030e04fc2c140078006001c55d80bb0eba1cbc0f8804b03c605b435c4013800600e421880090ace143400f83931186163c05080130005007e00386f901120062009c0bb004e061c2c1400f803e0102004c0090026011c00180090026001c01a800e8027000c2b381db000e004c3cc851307262aec2c787630072061c218802d07a6230a009c26f00060184047809b02aa07c403c804d03c601c4103807e8013000c0048007006a011c007c0030ace00e402c803080130024003800f0f321bfc0bd88570071003e0018abb000614342b381db00c2001c01c815503e210c4223800f0726230c2c7818707a5003e3d782550eb900260ed80030ace0184003850d01361e6420986ff013a0e4c546802703ca163c2a4829b0bca10c4461817f0b05001e00280070012027c00185670a1a03fc18980950072011c218800f010e20ac34483c3004a25742c08597021601240e58b7e801f000c2b3850d0862023c0308221020a003c0be88bf092e123c2c7815104ed003e00189c7157600743948099007e00f2004c09f0006001c2b3809300da0044047803900aa026401880c9069d001e03080090026090400383e5006e178417b8081001e00ca004c009013d005e1d8804f03560fec5444009802e036400480470033023c01c8431020a08841e482d30056010c00c4047800602ec39a4009801a014401c80090b3a041400c4045886200e200bc017008a000c05d8062808b005c02780030ace004402b8031800611542238264802f005c0018031001a018401c815500a2111c00c401780520034008804f07f6111c22a801700b5008605d80028013003412980088033168c2d5801d0ce500561698056800f0184129819c8007000c0034013848201840ab4007802601ac0478001000a0a2c01c875900ca00ac30f86230429001612080188007004c0038777000601ac002808f008a20aa002c08d002a1dc41c9872b00d6023c01c8431028e230c247810701d60584002401580261ddc02f808f00722cf403440078006027a002c525000e0174002833d06120ce42374009802a0082003c393008e225c50880070011017600283090d0e1a0c32a80fd00ee0602002c8ef0156070c124812314c1000e047800300c201ac2f280451659000e04780130006018403287990a3e0e4c01380670e6a264c2f284311186123c2318005072601ac04388e5063a0116169802a800b004c02e80ab0a6a01143ed84ef0009002e00582588027004c03d80a3013501ee03d801300fa1dd4041407b811e01840f9801300eb087c00c4053811e0184042821f03e5004e01c843100d6027c047807b00c204c403a808d00a6004c045848105161d74524800313260e4c46880270a6a1d940438ab908be12a41fe86e711ca065c5ad8910811700e4223808f00c204c404f806b0116014c04b81f90122032400186c68123014c03583fd061e15e4048407b80c208942f2405380f6018402980a5013e1bd2052c08f00ea027c3b881e10071027e0e380188137089401c407b811e01d4030809b062a08ac0988b1b00f5026e035808f00560104281808d011e01d41698003007210c4112809b029a1bbc37c83931326021c4c5409b88620f3c1e6822502f6058c1878a36802714840b740018026000204cc0f10001025e0978000805300a4000409581360002049c1430001023e0578000811b0974000401980320002045c93b0001021612f8000800b001404f408384f2000201cc03900010206183800080ff029c00040798596000203ac33b00010186030800080df00140dd406d8d8a0002035c0d7000101a6264800080cf12240004065898a000202fc20f0001016614c800080af21a40004055847a0002028c2310001013e0ea8000809b143c0004049800a12b2021c9630001010626e800080571384000402189c6000200fc4c3000100762608000802b0bb4000401185e20002006c52d0001002618488e50d0605fc35280f4800f070c1248b54800b132c000c05500121ddc000800d000e00140da873512e207c413781bd02b1001600381b5003a01540048001001a000c39a80150f320e4c00380b5000a009c55c80110c221a0c18484d30639005602a80150eed0026004801d001a001c0028003003e12cc283802b00da159c3f0824d07262a341ab854907a6215c58d401f801a0074001800101fe001c00280b5005601b42e6802102aa1cdc1d883fd061e007c4a880930e5e10c41808393004e021c18e83231572060c16e89e10c2100ae145800480430004006801d0042000c15982da804300740068005000e0ec41fe830f003e1b3c03680d101920acc166809302cd007e00e800d000a001c0b5805100d9000602a800100561bfa000c005000e007c37a828b036a1d642e68000803f001c0da801d001a001c0158251016a000c002801f0966159c12687e107262a341ab854907a6215c2f2401f803a0034003802b04a202d40018701000a070437c8393004e2ae400885490a9618442f280570d0618a42188309010e0c7416e8048802300741c9800d0006161c01081828003001400e812d016a05ec0848001003a00140bd800d0fbe18d41c98a811186010c2348431131e2b4458d4001803a00140bd810902060a2c008801d001a00143ef8635000e15242a586110bca129425386290862) (q (ReplayFast.packedGroup 4 0x2c40f813b0356082c0c281ed0312015c02c801b064e00d2005c005003d00260038005007210c4008872b0006003c009803b172a15a40174007800e023c002800f00c200542f240078006003c00981db0a1a0044003843b10560f0c4cb80250b2e01bc3f081cb005e09b2003c00f000e0014008808f00c2179421881470442007402b805900460b4c00683c111820bec1d1877900160022008c00500e9003e00380050eed001e00383150071001e0008003000a001c0ed808f002200d40078b0480230014000801100aa2c12003c00100060014395806d00e6018400b8393007206442188775043e123c02b845f05a60f3c003822c802f0014000872b00da1dc2009c0ff0001001e0d587fc80030014000800700260a2c3ac881f010900060008007800a000c28686f50026001c3bb801702f626d43ef843b118626fc081847f01aa06a200bc005000e00643bb4007800a004c37a809b000a0084395817b115a1dc400b80070ef10086002817b05161d6404184310eea230c0148770803f00843954013800a004c1458759003e1ddc0428083043e0056218861f002a0f2200fc00500260a2c02987588027001403a8000800f00140018a550e5500160028007013d00260d585ae800f0024009808f007210c400380030a1a159c1c988d10b1e) (ReplayFast.packedGroup 0 0xa00043bc800f008a231a000c009000e0004001840100c2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2477524 : (runProg 6 (evenMask 217) (s2477524,get4 s2477524 0) p2477524).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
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
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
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
  intro h3 h22 h26 h27 h28 h32 h33 h44 h56 h58 h60 h64 h74 h94 h122 h126 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u90 := (R u26 Z1288 26)
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u60 (R u57 (R u27 Z3003 27) 57) 60)
  have u124 := (R u60 Z3052 60)
  have u62 := (R u126 Z3158 126)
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
  have u25 := (R u57 (R u27 (R u26 Z1239 26) 27) 57)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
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
  have u30 := (R (R (R (R u26 (R (R Z1311 u10 10) u25 25) 26) u28 28) u58 58) u154 154)
  have u18 := (R (R (R (R u26 (R (R Z1312 u10 10) u25 25) 26) u28 28) u58 58) u154 154)
  have u82 := (R u18 Z864 18)
  have good : Claims4 f s2477524 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z1051,Z2256,Z3262⟩,⟨(R u71 Z319 71),(R Z1494 u94 94),Z2432,Z3644⟩,⟨Z551,Z1765,Z2646,Z3952⟩,⟨(R Z779 u32 32),(R u37 (R u7 Z1974 7) 37),(R u56 Z2862 56),(R Z4078 u32 32)⟩⟩,⟨⟨(R u18 (R u1 Z38 1) 18),Z1129,(R u101 Z2304 101),Z3327⟩,⟨(R u7 Z342 7),Z1581,Z2473,Z3750⟩,⟨(R Z623 u5 5),(R (R Z1842 u44 44) u164 164),(R u60 (R u56 Z2665 56) 60),Z3974⟩,⟨(R u18 (R u1 Z814 1) 18),(R Z2061 u120 120),(R u121 Z2938 121),Z4109⟩⟩,⟨⟨Z158,(R u71 Z1174 71),(R Z2353 u62 62),Z3427⟩,⟨(R u65 Z424 65),(R Z1653 u94 94),(R u121 Z2519 121),Z3823⟩,⟨(R u74 Z683 74),(R u101 Z1889 101),(R u101 Z2732 101),(R Z4001 u22 22)⟩,⟨Z921,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u57 Z3123 57),Z4134⟩⟩,⟨⟨Z190,(R u121 Z1279 121),Z2383,Z3519⟩,⟨Z493,Z1730,(R (R Z2592 u82 82) u122 122),Z3922⟩,⟨(R u71 Z740 71),(R u37 Z1911 37),(R u56 Z2807 56),Z4055⟩,⟨(R u18 Z982 18),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u126 (R (R Z3206 u94 94) u122 122) 126),(R u18 Z982 18)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1058,Z2264,Z3300⟩,⟨(R u71 Z327 71),(R Z1498 u94 94),Z2439,Z3661⟩,⟨(R (R (R (R Z572 u10 10) u28 28) u44 44) u140 140),(R (R Z1791 u3 3) u33 33),Z2650,Z3959⟩,⟨Z791,(R u101 (R u71 Z2000 71) 101),(R (R (R u56 Z2881 56) u64 64) u184 184),Z4086⟩⟩,⟨⟨(R u65 Z65 65),(R u7 Z1139 7),(R u101 Z2313 101),Z3353⟩,⟨(R u71 Z364 71),Z1589,Z2484,Z3755⟩,⟨Z631,Z1858,Z2677,Z3983⟩,⟨(R u65 Z856 65),(R u57 Z2074 57),(R u121 Z2942 121),Z4116⟩⟩,⟨⟨(R Z162 u3 3),(R u56 Z1189 56),Z2362,Z3445⟩,⟨(R u74 Z470 74),(R Z1658 u94 94),(R u121 Z2532 121),Z3868⟩,⟨Z705,(R u101 Z1895 101),Z2753,(R Z4006 u22 22)⟩,⟨(R u27 Z928 27),(R (R (R (R Z2143 u10 10) u44 44) u58 58) u170 170),(R u126 (R u121 Z3136 121) 126),Z4141⟩⟩,⟨⟨Z287,(R (R (R (R u27 (R Z1363 u25 25) 27) u28 28) u59 59) u155 155),Z2392,Z3551⟩,⟨(R u27 Z499 27),(R Z1737 u33 33),Z2606,Z3930⟩,⟨(R u71 Z748 71),(R u101 Z1934 101),(R u56 Z2813 56),Z4059⟩,⟨Z1005,Z2201,Z3211,Z1005⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z1075 u69 69),(R Z2274 u124 124),Z3318⟩,⟨(R u71 Z332 71),(R u27 Z1564 27),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3668⟩,⟨Z579,Z1817,(R u56 Z2654 56),(R Z3965 u32 32)⟩,⟨Z799,(R u56 Z2025 56),(R (R (R u56 Z2885 56) u64 64) u184 184),Z4094⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u7 Z1149 7),Z2329,Z3382⟩,⟨(R u71 Z370 71),(R Z1605 u91 91),Z2488,Z3771⟩,⟨(R Z651 u69 69),Z1867,(R (R Z2698 u120 120) u124 124),Z3988⟩,⟨(R u26 (R u18 Z873 18) 26),(R u121 Z2093 121),(R u121 Z3036 121),Z4120⟩⟩,⟨⟨Z181,Z1210,(R u126 Z2369 126),Z3471⟩,⟨(R u74 Z481 74),(R u101 (R u65 Z1704 65) 101),(R u18 Z2557 18),Z3900⟩,⟨(R u7 Z714 7),(R u101 Z1901 101),(R u126 Z2784 126),(R Z4010 u22 22)⟩,⟨Z947,(R u74 Z2156 74),(R u121 Z3143 121),Z4148⟩⟩,⟨⟨(R Z295 u69 69),(R (R (R Z1444 u90 90) u91 91) u124 124),Z2409,Z3602⟩,⟨(R u27 Z512 27),Z1752,(R (R Z2618 u59 59) u179 179),(R Z3941 u22 22)⟩,⟨Z758,(R u101 Z1938 101),Z2824,(R Z4067 u32 32)⟩,⟨(R Z1018 u82 82),Z2219,(R (R (R Z3234 u59 59) u64 64) u191 191),(R Z1018 u82 82)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z1124 u82 82) u94 94),(R u37 Z2281 37),Z3322⟩,⟨(R u7 Z338 7),Z1569,Z2464,Z3703⟩,⟨Z597,Z1825,(R u60 (R u56 Z2658 56) 60),Z3970⟩,⟨Z803,(R u56 Z2031 56),(R (R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59) u185 185),Z4105⟩⟩,⟨⟨Z141,(R u71 Z1167 71),Z2340,Z3388⟩,⟨(R (R (R Z410 u10 10) u25 25) u137 137),Z1641,(R u57 Z2499 57),Z3816⟩,⟨(R u30 Z668 30),(R u37 Z1873 37),(R u37 Z2712 37),Z3992⟩,⟨(R u26 (R u18 Z884 18) 26),(R u121 Z2106 121),Z3105,Z4130⟩⟩,⟨⟨Z185,Z1222,(R u126 Z2374 126),Z3500⟩,⟨(R (R u74 Z489 74) u90 90),Z1726,Z2579,Z3914⟩,⟨(R u7 Z725 7),(R u37 Z1907 37),(R u126 Z2797 126),(R Z4050 u32 32)⟩,⟨(R Z969 u91 91),Z2170,(R u126 Z3186 126),Z4161⟩⟩,⟨⟨(R u7 Z306 7),(R u30 Z1451 30),Z2420,Z3613⟩,⟨Z526,Z1758,Z2642,Z3948⟩,⟨Z769,Z1958,Z2850,(R Z4071 u32 32)⟩,⟨(R Z1022 u82 82),Z2250,Z3258,(R Z1022 u82 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),Z1053,Z2258,Z3263⟩,⟨(R u71 Z320 71),(R Z1495 u94 94),Z2434,Z3645⟩,⟨(R (R (R (R Z569 u10 10) u28 28) u44 44) u140 140),Z1773,Z2647,Z3953⟩,⟨(R Z782 u32 32),(R u101 (R u71 Z1988 71) 101),(R u56 Z2869 56),Z4080⟩⟩,⟨⟨(R u1 Z39 1),(R u7 Z1132 7),(R u101 Z2307 101),Z3328⟩,⟨(R u7 Z343 7),Z1582,Z2474,Z3752⟩,⟨(R Z625 u5 5),(R (R Z1843 u44 44) u164 164),(R u56 Z2666 56),Z3975⟩,⟨(R u1 Z823 1),Z2064,(R u121 Z2939 121),Z4113⟩⟩,⟨⟨Z159,(R u71 Z1175 71),(R Z2354 u62 62),Z3430⟩,⟨(R u65 Z427 65),(R Z1654 u94 94),(R u121 Z2523 121),Z3824⟩,⟨Z687,(R u101 Z1890 101),(R u101 Z2736 101),(R (R Z4002 u22 22) u32 32)⟩,⟨(R u27 Z922 27),(R (R (R (R Z2140 u10 10) u44 44) u58 58) u170 170),(R u57 Z3124 57),Z4135⟩⟩,⟨⟨Z247,(R u121 Z1280 121),Z2385,Z3521⟩,⟨Z494,Z1732,(R (R Z2593 u82 82) u122 122),Z3924⟩,⟨(R u71 Z742 71),(R u37 Z1913 37),(R u56 Z2808 56),Z4056⟩,⟨(R (R Z995 u28 28) u148 148),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u126 (R (R Z3207 u94 94) u122 122) 126),(R (R Z995 u28 28) u148 148)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1060,Z2267,(R u126 Z3306 126)⟩,⟨(R u71 Z328 71),(R u30 (R u26 Z1506 26) 30),Z2444,Z3663⟩,⟨(R u74 Z575 74),Z1799,Z2651,Z3960⟩,⟨Z794,Z2011,(R (R u56 Z2882 56) u184 184),Z4088⟩⟩,⟨⟨(R u74 (R u65 Z66 65) 74),(R u7 Z1141 7),(R u101 Z2316 101),Z3359⟩,⟨(R u71 Z366 71),Z1594,Z2485,Z3756⟩,⟨Z635,Z1864,Z2683,(R Z3984 u32 32)⟩,⟨(R Z859 u82 82),(R u57 Z2076 57),(R u121 Z2943 121),Z4117⟩⟩,⟨⟨(R Z163 u3 3),(R u56 Z1201 56),(R u126 Z2365 126),Z3446⟩,⟨(R u74 Z473 74),(R u101 (R u65 Z1692 65) 101),Z2541,Z3871⟩,⟨(R u7 Z707 7),(R u101 Z1896 101),(R u56 Z2754 56),(R Z4007 u22 22)⟩,⟨(R u27 Z932 27),Z2144,(R u126 (R u121 Z3137 121) 126),Z4142⟩⟩,⟨⟨Z290,(R (R (R (R u27 (R Z1364 u25 25) 27) u28 28) u59 59) u155 155),Z2394,Z3598⟩,⟨(R u27 Z503 27),Z1749,Z2613,Z3938⟩,⟨(R u71 Z749 71),(R u101 Z1935 101),(R u56 Z2815 56),Z4060⟩,⟨Z1014,Z2202,Z3231,Z1014⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1105,(R Z2275 u124 124),Z3319⟩,⟨(R u71 (R Z333 u69 69) 71),(R u27 Z1565 27),(R (R Z2459 u64 64) u176 176),Z3670⟩,⟨(R u74 Z587 74),Z1818,(R u60 Z2655 60),Z3967⟩,⟨Z800,(R u56 Z2028 56),(R u57 Z2923 57),Z4102⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u71 Z1158 71),Z2330,Z3384⟩,⟨Z386,Z1637,(R u57 Z2490 57),Z3774⟩,⟨Z652,Z1868,(R (R Z2699 u120 120) u124 124),Z3989⟩,⟨(R u26 (R u18 Z878 18) 26),(R u121 Z2096 121),(R u121 Z3037 121),Z4121⟩⟩,⟨⟨Z182,Z1213,(R u126 Z2371 126),Z3472⟩,⟨(R u74 Z484 74),Z1712,(R u18 Z2560 18),(R Z3902 u22 22)⟩,⟨(R u7 Z716 7),(R u101 (R Z1904 u69 69) 101),Z2786,(R Z4011 u22 22)⟩,⟨Z950,(R u74 Z2158 74),(R u121 Z3144 121),Z4152⟩⟩,⟨⟨(R Z296 u69 69),Z1447,Z2414,Z3603⟩,⟨(R Z515 u3 3),Z1753,(R (R Z2619 u59 59) u179 179),Z3944⟩,⟨Z759,(R u101 Z1939 101),Z2832,(R Z4068 u32 32)⟩,⟨(R Z1019 u82 82),Z2220,(R (R (R Z3236 u59 59) u64 64) u191 191),(R Z1019 u82 82)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z1126 u94 94),(R u37 Z2290 37),Z3323⟩,⟨(R u7 Z339 7),(R u27 Z1571 27),Z2465,Z3706⟩,⟨Z599,Z1831,(R u56 Z2659 56),Z3971⟩,⟨Z804,Z2033,(R u121 Z2935 121),Z4106⟩⟩,⟨⟨Z155,(R u71 Z1169 71),Z2342,Z3390⟩,⟨(R u74 (R u65 Z415 65) 74),Z1642,(R u57 Z2503 57),Z3817⟩,⟨(R (R Z674 u10 10) u142 142),(R u37 Z1879 37),(R u37 Z2714 37),Z3993⟩,⟨(R (R u18 Z887 18) u22 22),(R u121 Z2109 121),(R u57 Z3116 57),Z4131⟩⟩,⟨⟨Z186,Z1225,(R u126 Z2375 126),Z3501⟩,⟨(R (R u74 Z490 74) u90 90),Z1727,(R Z2588 u122 122),Z3916⟩,⟨(R Z728 u143 143),(R u37 Z1908 37),(R u126 Z2799 126),Z4052⟩,⟨Z970,Z2181,(R u126 Z3187 126),Z970⟩⟩,⟨⟨(R u7 Z314 7),(R u30 Z1457 30),Z2421,Z3632⟩,⟨(R Z540 u91 91),Z1760,Z2643,Z3949⟩,⟨Z771,(R u37 (R u7 Z1962 7) 37),(R Z2855 u120 120),(R Z4072 u32 32)⟩,⟨Z1023,Z2251,Z3259,Z1023⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z1054,Z2260,(R u126 Z3293 126)⟩,⟨(R u71 Z321 71),(R Z1496 u94 94),Z2435,Z3647⟩,⟨(R (R (R (R Z570 u10 10) u28 28) u44 44) u140 140),(R (R Z1787 u3 3) u33 33),(R u56 Z2648 56),Z3954⟩,⟨Z787,(R u101 (R u71 Z1997 71) 101),(R u56 Z2875 56),Z4083⟩⟩,⟨⟨(R u18 (R u1 Z45 1) 18),(R u7 Z1135 7),(R u101 Z2310 101),Z3351⟩,⟨(R u7 Z344 7),Z1583,Z2475,Z3753⟩,⟨Z626,(R (R Z1844 u44 44) u164 164),(R u60 Z2667 60),Z3979⟩,⟨(R u65 Z849 65),(R u57 Z2067 57),(R u121 Z2940 121),Z4114⟩⟩,⟨⟨Z160,Z1177,(R u126 Z2358 126),Z3441⟩,⟨(R u65 Z430 65),(R Z1655 u94 94),(R u121 Z2525 121),Z3854⟩,⟨(R u74 Z696 74),(R u101 Z1891 101),(R u101 Z2742 101),(R Z4004 u22 22)⟩,⟨Z924,(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170),(R Z3129 u62 62),Z4139⟩⟩,⟨⟨(R (R Z270 u5 5) u22 22),(R (R Z1282 u90 90) u91 91),Z2388,Z3524⟩,⟨(R u27 Z496 27),(R Z1734 u33 33),Z2594,Z3926⟩,⟨(R u71 Z745 71),(R u101 Z1932 101),(R u56 Z2810 56),Z4057⟩,⟨Z1001,(R (R (R Z2194 u44 44) u59 59) u171 171),(R u126 (R (R Z3209 u94 94) u122 122) 126),Z1001⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1067,(R Z2270 u124 124),(R (R Z3315 u120 120) u124 124)⟩,⟨(R u71 Z330 71),(R (R (R u30 (R Z1524 u22 22) 30) u32 32) u62 62),Z2450,Z3665⟩,⟨(R u74 Z576 74),Z1813,(R u60 (R u56 Z2652 56) 60),(R Z3961 u22 22)⟩,⟨Z796,Z2022,(R (R (R u56 Z2883 56) u64 64) u184 184),Z4090⟩⟩,⟨⟨(R u65 Z68 65),(R u7 Z1146 7),(R u101 Z2317 101),Z3372⟩,⟨(R u71 Z367 71),Z1595,Z2486,Z3757⟩,⟨Z644,Z1865,Z2689,Z3986⟩,⟨(R u26 (R u18 Z866 18) 26),(R u57 Z2080 57),(R u121 Z2944 121),Z4118⟩⟩,⟨⟨(R Z164 u3 3),(R (R Z1203 u22 22) u32 32),(R u126 Z2367 126),Z3449⟩,⟨(R u74 Z477 74),(R u101 (R u65 Z1698 65) 101),(R u18 Z2548 18),Z3896⟩,⟨(R u7 Z710 7),(R u101 Z1898 101),(R u56 Z2765 56),(R Z4008 u22 22)⟩,⟨(R u27 Z935 27),Z2148,(R u126 (R u121 Z3138 121) 126),Z4146⟩⟩,⟨⟨Z292,(R (R (R (R u27 (R Z1365 u25 25) 27) u28 28) u59 59) u155 155),Z2404,Z3599⟩,⟨(R u27 Z505 27),Z1750,(R (R Z2615 u59 59) u179 179),Z3939⟩,⟨(R u71 Z751 71),(R u101 Z1936 101),Z2817,Z4064⟩,⟨Z1015,Z2217,(R (R (R Z3232 u59 59) u64 64) u191 191),Z1015⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1112,Z2276,Z3320⟩,⟨Z334,(R u27 Z1566 27),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3689⟩,⟨(R u74 Z588 74),Z1819,(R u60 Z2656 60),Z3968⟩,⟨Z801,Z2029,(R u57 Z2924 57),Z4103⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u71 Z1161 71),Z2333,Z3385⟩,⟨(R u1 Z398 1),Z1638,(R u57 Z2493 57),Z3810⟩,⟨Z656,Z1869,Z2700,Z3990⟩,⟨(R u26 (R u18 Z879 18) 26),(R u121 Z2100 121),(R u121 Z3039 121),Z4122⟩⟩,⟨⟨Z183,Z1219,(R u126 Z2372 126),Z3475⟩,⟨(R (R u74 Z487 74) u90 90),Z1723,(R (R Z2562 u58 58) u178 178),Z3908⟩,⟨(R u7 Z722 7),Z1905,(R u126 Z2788 126),(R Z4012 u22 22)⟩,⟨(R Z964 u91 91),(R u74 Z2161 74),(R u121 Z3149 121),Z4153⟩⟩,⟨⟨(R u7 Z304 7),(R u30 Z1449 30),Z2415,Z3604⟩,⟨Z520,Z1754,Z2630,(R Z3945 u32 32)⟩,⟨Z762,(R u101 Z1940 101),Z2843,(R Z4069 u32 32)⟩,⟨(R Z1020 u82 82),Z2221,Z3245,(R Z1020 u82 82)⟩⟩⟩,⟨⟨⟨Z35,(R (R Z1127 u82 82) u94 94),(R u37 Z2291 37),Z3324⟩,⟨(R u7 Z340 7),(R u27 Z1572 27),Z2467,Z3742⟩,⟨Z609,(R (R Z1839 u44 44) u164 164),(R u60 Z2661 60),Z3972⟩,⟨Z806,Z2055,(R u121 Z2936 121),Z4107⟩⟩,⟨⟨Z156,(R u71 Z1171 71),Z2344,Z3424⟩,⟨(R u74 (R u65 Z418 65) 74),Z1650,(R Z2511 u33 33),Z3820⟩,⟨(R u74 Z679 74),(R u37 Z1885 37),(R Z2722 u181 181),Z3994⟩,⟨Z917,Z2117,(R u57 Z3117 57),Z4132⟩⟩,⟨⟨Z187,(R Z1231 u120 120),Z2377,Z3505⟩,⟨(R (R u74 Z491 74) u90 90),Z1728,(R (R Z2589 u82 82) u122 122),Z3919⟩,⟨(R u71 Z733 71),(R u37 Z1909 37),(R Z2802 u120 120),Z4053⟩,⟨(R u18 Z971 18),Z2183,(R u126 Z3198 126),(R u18 Z971 18)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z1473 u25 25) u157 157),Z2427,Z3635⟩,⟨(R Z545 u91 91),Z1761,Z2644,Z3950⟩,⟨Z773,(R u37 (R u7 Z1971 7) 37),(R Z2856 u120 120),(R Z4073 u32 32)⟩,⟨(R (R Z1044 u5 5) u22 22),Z2253,Z3260,(R (R Z1044 u5 5) u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z1056,Z2262,(R u126 Z3294 126)⟩,⟨(R u71 Z322 71),(R Z1497 u94 94),Z2437,Z3651⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R (R Z1788 u3 3) u33 33),(R u60 Z2649 60),Z3955⟩,⟨Z790,(R u101 (R u71 Z1999 71) 101),(R (R (R u56 Z2880 56) u64 64) u184 184),Z4084⟩⟩,⟨⟨(R u74 (R u65 Z63 65) 74),(R u7 Z1137 7),(R u101 Z2311 101),Z3352⟩,⟨(R u71 Z361 71),Z1588,Z2478,Z3754⟩,⟨Z628,Z1856,Z2676,(R Z3980 u22 22)⟩,⟨(R u65 Z851 65),(R u57 Z2070 57),(R u121 Z2941 121),Z4115⟩⟩,⟨⟨Z161,Z1182,(R u126 Z2361 126),Z3443⟩,⟨(R u74 Z467 74),(R Z1656 u94 94),(R u121 Z2529 121),Z3866⟩,⟨(R Z702 u94 94),(R u101 Z1892 101),Z2748,(R Z4005 u22 22)⟩,⟨(R u27 Z926 27),(R (R (R Z2142 u10 10) u58 58) u170 170),(R u126 (R u121 Z3132 121) 126),Z4140⟩⟩,⟨⟨Z285,(R u27 Z1358 27),Z2389,Z3545⟩,⟨Z497,(R Z1735 u33 33),Z2601,Z3928⟩,⟨(R u71 Z746 71),(R u101 Z1933 101),(R u56 Z2811 56),Z4058⟩,⟨Z1003,(R (R (R Z2195 u44 44) u59 59) u171 171),(R u126 (R (R Z3210 u94 94) u122 122) 126),Z1003⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z1072 u69 69),(R Z2272 u124 124),Z3317⟩,⟨(R u71 Z331 71),Z1553,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3666⟩,⟨Z577,Z1814,(R u56 Z2653 56),Z3964⟩,⟨Z798,(R u56 Z2023 56),(R (R (R u56 Z2884 56) u64 64) u184 184),Z4092⟩⟩,⟨⟨(R u74 (R u65 Z70 65) 74),(R u7 Z1148 7),Z2325,Z3375⟩,⟨(R u71 Z368 71),(R Z1604 u91 91),Z2487,Z3769⟩,⟨(R Z647 u69 69),Z1866,(R (R Z2694 u120 120) u124 124),Z3987⟩,⟨(R u18 Z868 18),(R Z2086 u33 33),(R (R u121 Z2945 121) u122 122),Z4119⟩⟩,⟨⟨Z179,Z1209,Z2368,Z3469⟩,⟨(R u74 Z479 74),(R u101 (R u65 Z1703 65) 101),(R u18 Z2551 18),Z3898⟩,⟨(R u7 Z713 7),(R u101 Z1899 101),(R (R Z2778 u22 22) u62 62),(R Z4009 u22 22)⟩,⟨(R Z940 u3 3),Z2154,(R u121 Z3142 121),Z4147⟩⟩,⟨⟨Z293,Z1437,Z2408,Z3601⟩,⟨(R u27 Z509 27),Z1751,(R (R Z2616 u59 59) u179 179),Z3940⟩,⟨Z754,(R u101 Z1937 101),Z2821,(R Z4066 u32 32)⟩,⟨(R Z1017 u82 82),Z2218,(R (R (R Z3233 u59 59) u64 64) u191 191),(R Z1017 u82 82)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1123 u82 82) u94 94),(R u37 Z2278 37),Z3321⟩,⟨(R u7 Z335 7),Z1568,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3696⟩,⟨Z590,Z1822,Z2657,Z3969⟩,⟨Z802,(R u56 Z2030 56),(R u57 Z2926 57),Z4104⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u71 Z1165 71),Z2336,Z3386⟩,⟨(R u1 Z402 1),Z1639,(R u57 Z2497 57),Z3811⟩,⟨(R u30 Z662 30),Z1870,(R u37 Z2703 37),Z3991⟩,⟨(R u18 Z880 18),(R u121 Z2102 121),(R (R Z3050 u91 91) u124 124),Z4123⟩⟩,⟨⟨Z184,Z1220,Z2373,Z3488⟩,⟨(R u74 Z488 74),Z1724,Z2573,(R Z3910 u32 32)⟩,⟨(R u7 Z723 7),(R u37 Z1906 37),(R u126 Z2796 126),(R Z4016 u22 22)⟩,⟨(R Z967 u91 91),(R Z2164 u122 122),(R u121 Z3150 121),Z4157⟩⟩,⟨⟨(R u7 Z305 7),(R u30 Z1450 30),Z2418,Z3610⟩,⟨Z523,Z1755,Z2641,Z3947⟩,⟨Z765,(R u101 Z1941 101),Z2847,(R Z4070 u32 32)⟩,⟨Z1021,Z2222,Z3247,Z1021⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z1128 u82 82) u94 94),(R Z2299 u173 173),Z3325⟩,⟨(R u7 Z341 7),(R Z1577 u32 32),Z2469,Z3746⟩,⟨(R Z621 u5 5),(R (R Z1840 u44 44) u164 164),(R u60 (R u56 Z2664 56) 60),Z3973⟩,⟨Z811,(R Z2058 u120 120),(R u121 Z2937 121),Z4108⟩⟩,⟨⟨Z157,(R u71 Z1172 71),Z2347,Z3425⟩,⟨(R u74 (R u65 Z421 65) 74),Z1652,(R u121 Z2516 121),Z3821⟩,⟨Z682,(R u37 (R (R Z1888 u5 5) u33 33) 37),(R u101 Z2729 101),Z3998⟩,⟨(R u27 Z919 27),Z2122,(R u57 Z3118 57),Z4133⟩⟩,⟨⟨Z189,(R Z1233 u120 120),Z2382,Z3506⟩,⟨(R (R u74 Z492 74) u90 90),Z1729,(R (R Z2591 u82 82) u122 122),Z3920⟩,⟨(R u71 Z739 71),(R u37 Z1910 37),Z2806,Z4054⟩,⟨(R u18 Z973 18),Z2188,(R u126 (R Z3205 u122 122) 126),(R u18 Z973 18)⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z1490,Z2430,Z3641⟩,⟨Z546,Z1763,Z2645,Z3951⟩,⟨Z776,(R u37 (R u7 Z1973 7) 37),(R Z2857 u120 120),(R Z4074 u32 32)⟩,⟨(R (R Z1046 u5 5) u22 22),Z2254,Z3261,(R (R Z1046 u5 5) u22 22)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2477524 ok2477524)
