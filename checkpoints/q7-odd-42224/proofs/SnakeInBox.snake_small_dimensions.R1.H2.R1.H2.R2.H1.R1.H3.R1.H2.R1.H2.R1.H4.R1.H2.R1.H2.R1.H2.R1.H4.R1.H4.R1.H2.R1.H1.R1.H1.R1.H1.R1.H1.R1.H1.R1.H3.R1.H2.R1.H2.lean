import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s1724139 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 13087604776) (lf 286725) (lf 286725)) (lf 1026915284316102818) (lf 1695823) (lf 25502392412)) (node (node (lf 9961593105864873607174) (lf 13422362688) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 130303739125925) (lf 53332287332377) (lf 3424553)) (node (lf 3691241495) (lf 7010591510958326464662) (lf 15772442787) (lf 3490135)) (node (lf 6375596055) (lf 46734412161093) (lf 16040960235) (lf 12214919222))) (node (node (node (lf 2483200005) (lf 13892943916) (lf 2483200005) (lf 2483200005)) (lf 127005875314855) (lf 14027432081) (lf 3326211)) (node (node (lf 5436219409) (lf 1597536) (lf 5436219409) (lf 5436219409)) (lf 12819243183) (lf 9224371956933029675162) (lf 3506485)) (node (lf 119307280507017) (lf 138001528610971) (lf 61029942616103) (lf 3539301)) (node (lf 53328528777241) (lf 125908377182341) (lf 15906676909) (lf 15301927012))) (node (node (node (lf 581639) (lf 786484) (lf 581639) (lf 581639)) (lf 101716168335525) (lf 12544200349672429731908) (lf 3293455)) (node (node (lf 5570224147) (lf 14227767375) (lf 5570224147) (lf 5570224147)) (lf 11879702697) (lf 105180088500219139439820828) (lf 3440961)) (node (lf 102815008792731) (lf 35738356211759) (lf 57731273498697) (lf 3391859)) (node (lf 1335331) (lf 99135754527523827993837576) (lf 1941681) (lf 109961363914776))) (node (node (node (lf 92919001325701) (lf 12214829110) (lf 92919001325701) (lf 92919001325701)) (lf 129205167038635) (lf 6376022039) (lf 3195163)) (node (node (lf 46732801122309) (lf 14228111444) (lf 46732801122309) (lf 46732801122309)) (lf 12550824083) (lf 53332555735073) (lf 3195211)) (node (lf 121508719730829) (lf 35738356162593) (lf 15638241481) (lf 3359103)) (node (lf 55528357437477) (lf 1794243) (lf 1728691) (lf 13087506460)))) (node (node (node (node (lf 1335429) (lf 116559507521576) (lf 1335429) (lf 1335429)) (lf 1368103) (lf 909391) (lf 69826438225983)) (node (node (lf 1302663) (lf 786496) (lf 1302663) (lf 1302663)) (lf 8707655931444491223180) (lf 119311307448473) (lf 3309867)) (node (lf 100615985488019) (lf 855785096552431766) (lf 13134568226422340206628) (lf 3375457)) (node (lf 12819112095) (lf 55531042021381) (lf 9224444023324234498218) (lf 1105984))) (node (node (node (lf 10000343173) (lf 126455380754476) (lf 10000343173) (lf 10000343173)) (lf 8486285992611741450374) (lf 696403) (lf 3482023)) (node (node (lf 10805715081) (lf 1015875) (lf 10805715081) (lf 10805715081)) (lf 16040452263) (lf 53332555816989) (lf 3424567)) (node (lf 119309428072601) (lf 9224227824150620029082) (lf 108203214782563847118798918) (lf 3457383)) (node (lf 35736342700049) (lf 6912811079) (lf 1957999) (lf 1106044))) (node (node (node (lf 1630343) (lf 1032244) (lf 1630343) (lf 1630343)) (lf 8560118009301034123428) (lf 12544200349672429617172) (lf 3178773)) (node (node (lf 10403094675) (lf 15301640271) (lf 10403094675) (lf 10403094675)) (lf 11879653521) (lf 6510338139) (lf 3547567)) (node (lf 120409073885339) (lf 69823350956063) (lf 1621353597059760200) (lf 3539315)) (node (lf 87650737709102135901454371) (lf 8560262142083443769540) (lf 974947) (lf 10201333784))) (node (node (node (lf 110512261243017) (lf 13087752250) (lf 110512261243017) (lf 110512261243017)) (lf 1053944579064422562) (lf 12617996333166321254422) (lf 3440925)) (node (node (lf 117108525670547) (lf 1032288) (lf 117108525670547) (lf 117108525670547)) (lf 1387137825643986964) (lf 12986944727638820388896) (lf 3342667)) (node (lf 8117414157133615939724) (lf 1441187619047604256) (lf 128108474212521) (lf 3473791)) (node (lf 29140078338053) (lf 6241787981) (lf 8523800631) (lf 116558702215196)))) (node (node (node (node (lf 1335443) (lf 11275305000) (lf 1335443) (lf 1335443)) (lf 56628003282983) (lf 1958095) (lf 1720444884026638398)) (node (node (lf 927837191354318982) (lf 1032256) (lf 927837191354318982) (lf 927837191354318982)) (lf 1433647) (lf 1794139) (lf 3211569)) (node (lf 18143619768341) (lf 12416639129) (lf 130307497681061) (lf 3490145)) (node (lf 14966579351) (lf 117111747322053) (lf 68726792429645) (lf 13422878792))) (node (node (node (lf 11074117765) (lf 12482723892) (lf 11074117765) (lf 11074117765)) (lf 26940786663433) (lf 679955) (lf 3178761)) (node (node (lf 14027071633) (lf 13422420040) (lf 14027071633) (lf 14027071633)) (lf 35737416622121) (lf 68725987057749) (lf 3359035)) (node (lf 7969822186296669536392) (lf 103916399599773) (lf 108203214782563297027211302) (lf 3178861)) (node (lf 87045020344130017658339344) (lf 1646665) (lf 13503584176538449985582) (lf 92369177608216))) (node (node (node (lf 40134925950981) (lf 13087719478) (lf 40134925950981) (lf 40134925950981)) (lf 58827831861283) (lf 121510599237829) (lf 3277079)) (node (node (lf 29138736029715) (lf 1015887) (lf 29138736029715) (lf 29138736029715)) (lf 3959857203) (lf 69825498701855) (lf 3342663)) (node (lf 10478164982626875818004) (lf 69823216672815) (lf 128108608659625) (lf 3219847)) (node (lf 11476983971) (lf 8560262142083443753096) (lf 811059) (lf 10201579544))) (node (node (node (lf 7379454317793767399558) (lf 116560715481146) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 26941055082509) (lf 1777753) (lf 3359011)) (node (node (lf 702645114753925252) (lf 15436054630) (lf 702645114753925252) (lf 702645114753925252)) (lf 11437512784544503578662) (lf 6778806307) (lf 3391829)) (node (lf 2214846491) (lf 581699) (lf 15638012073) (lf 10201653272)) (node (lf 95119098552483) (lf 7315628109) (lf 1908953) (lf 10469998620)))) (node (node (node (node (lf 1089541) (lf 102266124582956) (lf 1089541) (lf 1089541)) (lf 88859811120685952352403462) (lf 53331750363153) (lf 3227907)) (node (node (lf 3288473609) (lf 1695939) (lf 3288473609) (lf 3288473609)) (lf 7449485359) (lf 6376087579) (lf 3375413)) (node (lf 10330573015638421454856) (lf 1414164371814629418) (lf 1044961022799544484) (lf 3391845)) (node (lf 35736342749209) (lf 125907571875973) (lf 15906726117) (lf 14228185172))) (node (node (node (lf 7231862348606289805445) (lf 13422362676) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 10920940892388331929636) (lf 14698569875) (lf 3162383)) (node (node (lf 1543675923) (lf 125357748158536) (lf 1543675923) (lf 1543675923)) (lf 35737416572945) (lf 68725987057693) (lf 3326271)) (node (lf 50029859659795) (lf 35738356244535) (lf 1044962122311188646) (lf 3309935)) (node (lf 88521290514584) (lf 44535120437257) (lf 1958125) (lf 102264782405656))) (node (node (node (lf 40134926082057) (lf 116560447045686) (lf 40134926082057) (lf 40134926082057)) (lf 102816082665643) (lf 972894631594852500) (lf 3424537)) (node (node (lf 29138736029701) (lf 14227865684) (lf 29138736029701) (lf 29138736029701)) (lf 12550856883) (lf 14966964382) (lf 3457353)) (node (lf 121508719730843) (lf 105015911309487) (lf 15638257865) (lf 3441021)) (node (lf 55528088969251) (lf 1695949) (lf 2056403) (lf 100066027552796))) (node (node (node (lf 95118293082253) (lf 12483264570) (lf 95118293082253) (lf 95118293082253)) (lf 97318390292645) (lf 6510288969) (lf 3211559)) (node (lf 1677910035) (lf 101717107957927) (lf 15772459235) (lf 3359063)) (node (lf 2080595991) (lf 1630403) (lf 7315742763) (lf 11275395112)) (node (lf 125905692598437) (lf 13758931085) (lf 16846250171) (lf 100066832859176))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 109962437656616) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1026913085091496068) (lf 663631) (lf 208915598770268)) (node (node (lf 1302673) (lf 647232) (lf 1302673) (lf 1302673)) (lf 130303739076749) (lf 48933972287513) (lf 3457321)) (node (lf 84022336846697872777953286) (lf 855785096552530086) (lf 1876069) (lf 3539287)) (node (lf 6375858207) (lf 55530505183301) (lf 15906726059) (lf 12482723847))) (node (node (node (lf 4630683653) (lf 116559775957036) (lf 4630683653) (lf 4630683653)) (lf 127005875298467) (lf 14027399313) (lf 3350935)) (node (node (lf 82209907429036952849055752) (lf 15301640259) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 11745452199) (lf 1810525) (lf 3522869)) (node (lf 88520954912905) (lf 138001260044443) (lf 61029808365639) (lf 3359079)) (node (lf 35736342732817) (lf 7822338331541218279556) (lf 15906480301) (lf 15435874311))) (node (node (node (lf 1122439) (lf 15301640244) (lf 1122439) (lf 1122439)) (lf 92919941079177) (lf 12544200349672429731860) (lf 3326223)) (node (node (lf 5570256915) (lf 14228774996) (lf 5570256915) (lf 5570256915)) (lf 97318390276241) (lf 121510733455517) (lf 3473729)) (node (lf 120407194837147) (lf 35738356211743) (lf 57731273498665) (lf 3424627)) (node (lf 2617548835) (lf 99135754527527676485877768) (lf 1908945) (lf 10201194520))) (node (node (node (lf 110511187370117) (lf 12214845494) (lf 110511187370117) (lf 110511187370117)) (lf 129205167022243) (lf 5570617367) (lf 3244315)) (node (node (lf 83418980732527781374738436) (lf 15301640288) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 169328347856932) (lf 12986944728738600517712) (lf 3244363)) (node (lf 6936696433977169445004) (lf 1441187619047604256) (lf 15638241449) (lf 3383707)) (node (lf 29139809902597) (lf 1053962173398220994) (lf 137454121795762) (lf 109961632350236)))) (node (node (node (node (lf 1597573) (lf 11275075624) (lf 1597573) (lf 1597573)) (lf 30239321546787) (lf 1712335) (lf 1720444884563640414)) (node (node (lf 1433735) (lf 15301640256) (lf 1433735) (lf 1433735)) (lf 8707709976289488486540) (lf 14564368537) (lf 3457325)) (node (lf 711652314142883974) (lf 855784546461073558) (lf 13134550210374361710628) (lf 3408225)) (node (lf 10671579287) (lf 97926090784102505085681668) (lf 1941613) (lf 1105987))) (node (node (node (lf 11074084997) (lf 11543740460) (lf 11074084997) (lf 11074084997)) (lf 1384489) (lf 6107603027) (lf 3514795)) (node (node (lf 11879456905) (lf 1597564) (lf 11879456905) (lf 11879456905)) (lf 16040583343) (lf 68725718605909) (lf 3473719)) (node (lf 6789122479188201341064) (lf 9224227824150619963546) (lf 108203214782563847118798886) (lf 3506535)) (node (lf 53328528744465) (lf 98531217785703672605851654) (lf 69826438324327) (lf 1032199))) (node (node (node (lf 1122313) (lf 102266795671606) (lf 1122313) (lf 1122313)) (lf 8560118005452542083208) (lf 119311307530437) (lf 3227925)) (node (node (lf 10403111059) (lf 15302516836) (lf 10403111059) (lf 10403111059)) (lf 797232803100295312) (lf 69825498701915) (lf 3178821)) (node (lf 981871590655615122) (lf 69823216705591) (lf 15638257893) (lf 3252619)) (node (lf 11208532131) (lf 8560226109437932765320) (lf 974931) (lf 125354526933016))) (node (node (node (lf 6198790635083801870468) (lf 109963645616186) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1417261) (lf 12618104422856315781142) (lf 3490077)) (node (node (lf 86321931657349) (lf 126459138850916) (lf 86321931657349) (lf 86321931657349)) (lf 169328347742228) (lf 1859683) (lf 3178833)) (node (lf 8117414155484147122316) (lf 1441187619047604256) (lf 1908937) (lf 3506559)) (node (lf 55528894341157) (lf 5436448781) (lf 974951) (lf 10469769244)))) (node (node (node (node (lf 1597587) (lf 11275321384) (lf 1597587) (lf 1597587)) (lf 56628540153895) (lf 1712209) (lf 3162371)) (node (node (lf 1187857) (lf 13422362691) (lf 1187857) (lf 1187857)) (lf 3288719403) (lf 6376104027) (lf 3244337)) (node (lf 13745439023113) (lf 12416524441) (lf 130307497435301) (lf 3514795)) (node (lf 1318945) (lf 125907840344261) (lf 68726792429613) (lf 1695751))) (node (node (node (lf 11074183301) (lf 524340) (lf 11074183301) (lf 11074183301)) (lf 26940786647049) (lf 6107586579) (lf 3178765)) (node (node (lf 14027202705) (lf 13893173320) (lf 14027202705) (lf 14027202705)) (lf 35737416605737) (lf 53332555767837) (lf 3391803)) (node (lf 7969822190145161576584) (lf 12685099180) (lf 131407143526599) (lf 3309933)) (node (lf 87046200935750735069642768) (lf 44535120453701) (lf 16040943847) (lf 94568200896536))) (node (node (node (lf 22541666230281) (lf 109963377180726) (lf 22541666230281) (lf 22541666230281)) (lf 10994736874783114616866) (lf 119311307415701) (lf 3326231)) (node (node (lf 29139004465171) (lf 1695868) (lf 29139004465171) (lf 29139004465171)) (lf 3557187619) (lf 8523604059) (lf 3375433)) (node (lf 10478164982626875817996) (lf 69823216672799) (lf 1908967) (lf 3375485)) (node (lf 8338730055520019054755) (lf 876611) (lf 679987) (lf 92369446043676))) (node (node (node (lf 9887797121270329483268) (lf 12483035194) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 59926672416805) (lf 6510288981) (lf 3424547)) (node (node (lf 954846693886673028) (lf 15436071014) (lf 954846693886673028) (lf 954846693886673028)) (lf 11437512784544503578646) (lf 7181492323) (lf 3424597)) (node (lf 2214846487) (lf 680003) (lf 1925227) (lf 10469212167)) (node (lf 125905424130211) (lf 14832771277) (lf 1908921) (lf 10470015004)))) (node (node (node (node (lf 1409359877) (lf 11543248940) (lf 1409359877) (lf 1409359877)) (lf 100616656707747) (lf 12396576851988690042896) (lf 3252619)) (node (node (lf 5435957257) (lf 14227767363) (lf 5435957257) (lf 5435957257)) (lf 7449468971) (lf 14832853203) (lf 3391797)) (node (lf 10330573015638421438472) (lf 1414164371814629402) (lf 1062975421309026468) (lf 3424613)) (node (lf 53328528793625) (lf 125908377247941) (lf 15906726061) (lf 786439))) (node (node (node (lf 73735) (lf 647220) (lf 73735) (lf 73735)) (lf 10920940888539839889416) (lf 1744981) (lf 3211535)) (node (node (lf 1812111379) (lf 126457259802696) (lf 1812111379) (lf 1812111379)) (lf 11215841098488869093392) (lf 68725718556749) (lf 3350935)) (node (lf 10404368998033204142098) (lf 35738356244527) (lf 1071984270166769830) (lf 3342703)) (node (lf 88521290514576) (lf 57729796874249) (lf 1958065) (lf 10201071640))) (node (node (node (lf 79791760605864921497911300) (lf 12214599734) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 129204361732267) (lf 990909030104334484) (lf 3473689)) (node (node (lf 46732801155093) (lf 125358553464916) (lf 46732801155093) (lf 46732801155093)) (lf 12282388643) (lf 53332690051153) (lf 3490121)) (node (lf 103914654638229) (lf 105015911309471) (lf 15638257833) (lf 3473789)) (node (lf 29140078338083) (lf 1679555) (lf 2056371) (lf 102265050841116))) (node (node (node (lf 95118293049477) (lf 12483280954) (lf 95118293049477) (lf 95118293049477)) (lf 103915728511147) (lf 6510288921) (lf 3309863)) (node (lf 2080579607) (lf 105015777091735) (lf 15369789603) (lf 3408215)) (node (lf 4228112411) (lf 1728707) (lf 7449960547) (lf 425991)) (node (lf 125905424130181) (lf 15906611405) (lf 16846119099) (lf 102265856147496))))) (node (node (node (node (node (lf 1106053) (lf 11274936360) (lf 1106053) (lf 1106053)) (lf 1026915284114751620) (lf 647239) (lf 208915598770268)) (node (node (lf 1433745) (lf 1695808) (lf 1433745) (lf 1433745)) (lf 6936768500368374268044) (lf 53332287234073) (lf 3522857)) (node (lf 100615582834835) (lf 855785096552530070) (lf 59930430971941) (lf 3277149)) (node (lf 10805829787) (lf 55531042054213) (lf 15772442795) (lf 12483354682))) (node (node (node (lf 4630814725) (lf 11543511084) (lf 4630814725) (lf 4630814725)) (lf 127005875364007) (lf 941365585509941392) (lf 3416479)) (node (node (lf 9731940489) (lf 15435874371) (lf 9731940489) (lf 9731940489)) (lf 12819226795) (lf 53332555817045) (lf 3359031)) (node (lf 101715631349897) (lf 7010609527555859234970) (lf 61029808365607) (lf 3408231)) (node (lf 53328528777233) (lf 8412634141899923931268) (lf 130307497500845) (lf 15436144742))) (node (node (node (lf 1237127) (lf 15435874356) (lf 1237127) (lf 1237127)) (lf 101716168335497) (lf 12544182333624451366932) (lf 3457297)) (node (node (lf 82814444134824463330082835) (lf 786511) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 11879686313) (lf 121510330736797) (lf 3506497)) (node (lf 102814874558611) (lf 69823350956087) (lf 57731273269289) (lf 3473779)) (node (lf 2885984291) (lf 119310502125765) (lf 1908913) (lf 13892780056))) (node (node (node (lf 110512261111941) (lf 12482773050) (lf 110512261111941) (lf 110512261111941)) (lf 1053937981860438178) (lf 7986733079) (lf 3277083)) (node (node (lf 86321931657363) (lf 15435874400) (lf 86321931657363) (lf 86321931657363)) (lf 169328347856916) (lf 12986944728738600517664) (lf 3260747)) (node (lf 8117288054694580748428) (lf 175926223028272) (lf 15638241481) (lf 3408255)) (node (lf 55528894308389) (lf 1679437) (lf 8523800679) (lf 10469629980)))) (node (node (node (node (lf 1204359) (lf 125355600674856) (lf 1204359) (lf 1204359)) (lf 56627600613411) (lf 1695943) (lf 1720444884563640382)) (node (node (lf 1433759) (lf 15435874368) (lf 1433759) (lf 1433759)) (lf 8707709974640019669132) (lf 14564270233) (lf 3522861)) (node (lf 819742003734659206) (lf 101717107875993) (lf 13134568224772871192612) (lf 3440993)) (node (lf 12819095707) (lf 97926681079912863791333380) (lf 68726792478821) (lf 1597575))) (node (node (node (lf 13221568645) (lf 11543756844) (lf 13221568645) (lf 13221568645)) (lf 26940786663461) (lf 5704933395) (lf 3547567)) (node (node (lf 14026940553) (lf 1032259) (lf 14026940553) (lf 14026940553)) (lf 1450033) (lf 68725718605853) (lf 3506487)) (node (lf 7969714099905612644488) (lf 9224218816401005428890) (lf 108203214755541699262988326) (lf 3539303)) (node (lf 53330676293657) (lf 927851487757353094) (lf 69826438291503) (lf 1106046))) (node (node (node (lf 22541666164741) (lf 12214337590) (lf 22541666164741) (lf 22541666164741)) (lf 8560118009301034123400) (lf 121510330785989) (lf 3211543)) (node (node (lf 7748434236364146507923) (lf 15435874383) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1466419) (lf 8523620447) (lf 3227973)) (node (lf 981886983952621714) (lf 69823216705583) (lf 15638257893) (lf 3449251)) (node (lf 11476967587) (lf 8560262138234951729288) (lf 974899) (lf 126454038577176))) (node (node (node (lf 7379382255801213173892) (lf 12482895930) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 59926672416811) (lf 12618104419557378146326) (lf 3522845)) (node (node (lf 117108525703317) (lf 15301836900) (lf 117108525703317) (lf 117108525703317)) (lf 1499191) (lf 6913040483) (lf 3244369)) (node (lf 8117414157133615890572) (lf 175926222913568) (lf 1908905) (lf 3539327)) (node (lf 55528894275589) (lf 6241755205) (lf 7986798647) (lf 125354795368476)))) (node (node (node (node (lf 1597603) (lf 11543150636) (lf 1597603) (lf 1597603)) (lf 56628540137507) (lf 53331750395977) (lf 3187075)) (node (node (lf 3288473613) (lf 13423370312) (lf 3288473613) (lf 3288473613)) (lf 3288719399) (lf 6241869907) (lf 3309873)) (node (lf 10330320810210796666888) (lf 101717040758936) (lf 1062977070778040516) (lf 3539297)) (node (lf 35736342749213) (lf 125908377215173) (lf 68726792233005) (lf 1695879))) (node (node (node (lf 13221666949) (lf 548916) (lf 13221666949) (lf 13221666949)) (lf 57727649128457) (lf 14698586323) (lf 3195149)) (node (node (lf 7674638256168252833928) (lf 116561655005256) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 26941055115281) (lf 68725987057741) (lf 3522875)) (node (lf 7969822190145161560200) (lf 12684984476) (lf 1071984270166999238) (lf 3211631)) (node (lf 88521357631641) (lf 57729259987013) (lf 16040911023) (lf 10200973336))) (node (node (node (lf 40133852274697) (lf 12214460470) (lf 40133852274697) (lf 40133852274697)) (lf 10994736881380318609451) (lf 990910679573217476) (lf 3375385)) (node (node (lf 46732801122323) (lf 1032271) (lf 46732801122323) (lf 46732801122323)) (lf 3557187603) (lf 6376087583) (lf 3408201)) (node (lf 10478164982626875768844) (lf 96111964126363120197550110) (lf 15638257865) (lf 3391869)) (node (lf 1351717) (lf 876635) (lf 1666396739890462770) (lf 94568469331996))) (node (node (node (lf 9887797121271134789636) (lf 125356808634426) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 11068262641749675245580) (lf 5973385289) (lf 3457315)) (node (node (lf 1237015) (lf 1032316) (lf 1237015) (lf 1237015)) (lf 11437512780695877238806) (lf 6913024035) (lf 3490133)) (node (lf 4228128799) (lf 811075) (lf 7449976939) (lf 10470088732)) (node (lf 125905692565667) (lf 14832738501) (lf 1777849) (lf 94569274638376)))) (node (node (node (node (lf 2483101701) (lf 11543273516) (lf 2483101701) (lf 2483101701)) (lf 127004935774371) (lf 12396644407632502292496) (lf 3285391)) (node (node (lf 3288604689) (lf 14228676692) (lf 3288604689) (lf 3288604689)) (lf 7449468967) (lf 16846135515) (lf 3424565)) (node (lf 119307280507029) (lf 1414162721943142426) (lf 1062977070777794724) (lf 3457381)) (node (lf 53330676293663) (lf 117111747289221) (lf 130307900350637) (lf 1106016))) (node (node (node (lf 188423) (lf 1695796) (lf 188423) (lf 188423)) (lf 10920940892388331929608) (lf 51132995625029) (lf 3244303)) (node (node (lf 3422724115) (lf 13422788680) (lf 3422724115) (lf 3422724115)) (lf 97318524526761) (lf 68725718556701) (lf 3375425)) (node (lf 10404369013426501148690) (lf 35738356244511) (lf 1071983720075411622) (lf 3482023)) (node (lf 88521290481808) (lf 99135754527527676485877828) (lf 1941737) (lf 10201096216))) (node (node (node (lf 84122371432581) (lf 125356540198966) (lf 84122371432581) (lf 84122371432581)) (lf 102815948431523) (lf 990910679573102740) (lf 3490073)) (node (node (lf 29139004465157) (lf 126458065109076) (lf 29139004465157) (lf 29139004465157)) (lf 12282388627) (lf 53332690051105) (lf 3539273)) (node (lf 121508719763613) (lf 105015844126878) (lf 128108608430249) (lf 3506557)) (node (lf 55528894275619) (lf 1794255) (lf 1859795) (lf 10469507100))) (node (node (node (lf 112711552966797) (lf 548928) (lf 112711552966797) (lf 112711552966797)) (lf 103915460059301) (lf 5973286937) (lf 3375401)) (node (lf 3691192343) (lf 105015642841255) (lf 15772475619) (lf 3424599)) (node (lf 6375596059) (lf 1859779) (lf 7449960491) (lf 1105972)) (node (lf 125905692565637) (lf 14832738445) (lf 208915598770268) (lf 11274813480))))) (node (node (node (node (node (lf 1204357) (lf 13892911144) (lf 1204357) (lf 1204357)) (lf 1026915284316102788) (lf 778319) (lf 69826975096895)) (node (node (lf 1695889) (lf 14227767360) (lf 1695889) (lf 1695889)) (lf 8707709976289488486564) (lf 14564368585) (lf 3195179)) (node (lf 100615985504407) (lf 828762948696850582) (lf 13134568226422340206660) (lf 3318163)) (node (lf 10805829783) (lf 55530236715013) (lf 16846250155) (lf 524295))) (node (node (node (lf 9463472261) (lf 125355869110316) (lf 9463472261) (lf 9463472261)) (lf 6715398561535624495238) (lf 1728595) (lf 3449251)) (node (node (lf 10805715085) (lf 15436636262) (lf 10805715085) (lf 10805715085)) (lf 12819226791) (lf 68725987057755) (lf 3408183)) (node (lf 119307817394313) (lf 9224227824150620029098) (lf 61029808136231) (lf 3424615)) (node (lf 53330676293661) (lf 1630279) (lf 1067481769849749676) (lf 1015815))) (node (node (node (lf 1368199) (lf 1015860) (lf 1368199) (lf 1368199)) (lf 128104447402121) (lf 12544200348022960848916) (lf 3490067)) (node (node (lf 10134659219) (lf 1695840) (lf 10134659219) (lf 10134659219)) (lf 11879686289) (lf 121510666338508) (lf 3522881)) (node (lf 120407060603027) (lf 69823350956079) (lf 57731139051561) (lf 3506547)) (node (lf 6644129827) (lf 128107668906121) (lf 1071986469257216176) (lf 116558433779736))) (node (node (node (lf 92919001391241) (lf 12482797626) (lf 92919001391241) (lf 92919001391241)) (lf 1053944578930204834) (lf 12618104422856315781190) (lf 3326235)) (node (node (lf 117108257235091) (lf 1015904) (lf 117108257235091) (lf 117108257235091)) (lf 1387137825643986964) (lf 12986944728738332016672) (lf 3293515)) (node (lf 8117414157133615939732) (lf 175926223028256) (lf 15638241449) (lf 3441023)) (node (lf 55528088969221) (lf 5436448837) (lf 1040503) (lf 13892812828)))) (node (node (node (node (lf 1335431) (lf 126455112319016) (lf 1335431) (lf 1335431)) (lf 30239724216359) (lf 1827023) (lf 1720444884563509310)) (node (node (lf 1695919) (lf 1015872) (lf 1695919) (lf 1695919)) (lf 8707709976289488437388) (lf 119311240331416) (lf 3178801)) (node (lf 1253401) (lf 12416639145) (lf 13134568226422339960868) (lf 3473761)) (node (lf 12819095703) (lf 97926681115943859833552900) (lf 68726792478765) (lf 13422362631))) (node (node (node (lf 10000375941) (lf 12214255668) (lf 10000375941) (lf 10000375941)) (lf 22542605918217) (lf 745555) (lf 3383707)) (node (node (lf 11879587985) (lf 1597566) (lf 11879587985) (lf 11879587985)) (lf 35737416622125) (lf 53332555767885) (lf 3522871)) (node (lf 7969822190145161576596) (lf 9224227823600260169882) (lf 108203214782563847118569510) (lf 3228009)) (node (lf 53330676293649) (lf 1035941177349128326) (lf 13503516619794991923246) (lf 85772107743256))) (node (node (node (lf 40133852209157) (lf 12214362166) (lf 40133852209157) (lf 40133852209157)) (lf 8560118009301034107016) (lf 117112149942421) (lf 3227927)) (node (node (lf 1220629) (lf 15436734566) (lf 1220629) (lf 1220629)) (lf 3691421747) (lf 6510338079) (lf 3227975)) (node (lf 1286173) (lf 69823216705567) (lf 128108608659657) (lf 3187075)) (node (lf 15235063971) (lf 8560262142083443769480) (lf 811091) (lf 10201563160))) (node (node (node (lf 7379454313395251101828) (lf 13893058618) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 59926403964965) (lf 12618104422856315682838) (lf 3178785)) (node (node (lf 117108525670533) (lf 15301853284) (lf 117108525670533) (lf 117108525670533)) (lf 11437260579116744491030) (lf 7181475939) (lf 3342673)) (node (lf 1302559) (lf 565315) (lf 15638012073) (lf 10200743943)) (node (lf 88255274378863047984037892) (lf 7315497029) (lf 974903) (lf 126454307012636)))) (node (node (node (node (lf 873787397950718084) (lf 100067101294636) (lf 873787397950718084) (lf 873787397950718084)) (lf 88859811084653856798556166) (lf 44535388905489) (lf 3195139)) (node (node (lf 2214731785) (lf 1695811) (lf 2214731785) (lf 2214731785)) (lf 4228259887) (lf 6241869851) (lf 3326257)) (node (lf 10330573015638421454868) (lf 1531963) (lf 1062977070778040484) (lf 3375461)) (node (lf 53328528793629) (lf 117111478853765) (lf 13429720636300764741676) (lf 14227767303))) (node (node (node (lf 13221798021) (lf 1597492) (lf 13221798021) (lf 13221798021)) (lf 10920688686960707141640) (lf 14295916691) (lf 3244301)) (node (node (lf 1204243) (lf 13422559304) (lf 1204243) (lf 1204243)) (lf 35737416605713) (lf 53332555702301) (lf 3277119)) (node (lf 32437673631771) (lf 1564735) (lf 1071984270166999206) (lf 3285391)) (node (lf 88521223381137) (lf 57729796874309) (lf 1076488969238724782) (lf 100065759117336))) (node (node (node (lf 40134926016521) (lf 13893025846) (lf 40134926016521) (lf 40134926016521)) (lf 10994736881380318601250) (lf 990910679573217428) (lf 3408153)) (node (node (lf 29139004497941) (lf 1695870) (lf 29139004497941) (lf 29139004497941)) (lf 3959873587) (lf 8523603999) (lf 3424585)) (node (lf 121506840682651) (lf 96114251522628260181950494) (lf 15638257833) (lf 3416479)) (node (lf 29139809902627) (lf 12175328519692063703106) (lf 2056419) (lf 10469408796))) (node (node (node (lf 95117487743109) (lf 126456320278586) (lf 95117487743109) (lf 95117487743109)) (lf 11068532859376786243596) (lf 5973385241) (lf 3178789)) (node (lf 17044108140563) (lf 11437512784544503480342) (lf 15504023779) (lf 3539285)) (node (lf 6375612447) (lf 1614019) (lf 7315742819) (lf 11274616839)) (node (lf 95119098552453) (lf 15906480325) (lf 15571026104) (lf 11274715176)))) (node (node (node (node (lf 1409392645) (lf 109962706092076) (lf 1409392645) (lf 1409392645)) (lf 100617059377319) (lf 14027432137) (lf 3293443)) (node (node (lf 5436088337) (lf 786499) (lf 5436088337) (lf 5436088337)) (lf 7449600047) (lf 14832853147) (lf 3473717)) (node (lf 119307817394327) (lf 105015911211163) (lf 1892455) (lf 3506533)) (node (lf 35736342732825) (lf 125907840311429) (lf 15906676941) (lf 15301640199))) (node (node (node (lf 319495) (lf 14227767348) (lf 319495) (lf 319495)) (lf 10920940892388331913224) (lf 46734814781461) (lf 3260687)) (node (node (lf 1812127763) (lf 13422805064) (lf 1812127763) (lf 1812127763)) (lf 11879702701) (lf 68725718491165) (lf 3408193)) (node (lf 87421711769747) (lf 69823350956091) (lf 1908841) (lf 3359091)) (node (lf 88521156264080) (lf 99135164195684672269221896) (lf 1941713) (lf 13087473688))) (node (node (node (lf 92918464454789) (lf 126456051843126) (lf 92918464454789) (lf 92918464454789)) (lf 129204227498147) (lf 6376022087) (lf 3522841)) (node (node (lf 46732801187861) (lf 14228095060) (lf 46732801187861) (lf 46732801187861)) (lf 12550824099) (lf 53332690018337) (lf 3162443)) (node (lf 121508719730837) (lf 105015575691422) (lf 1908965) (lf 3539325)) (node (lf 29140078370853) (lf 1925327) (lf 1859763) (lf 10469531676))) (node (node (node (lf 253969) (lf 1597504) (lf 253969) (lf 253969)) (lf 95119232770189) (lf 53332287332425) (lf 3408169)) (node (lf 3691175955) (lf 105015642742935) (lf 15504007331) (lf 3473751)) (node (lf 4228112407) (lf 1613893) (lf 7181459499) (lf 12214255623)) (node (lf 774711505958748292) (lf 8707854109071898083468) (lf 25502392428) (lf 11274838056))))))
set_option maxRecDepth 524288 in
private def p1724139 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6240c387ad115e1894031812514651896409884911ea0d8c054819300961eb43e8806b005200ac01680270c4a11c424388e111d2036c2588429023627f422146258fa223d44748083032615ac37888ef03ca28ec340862511c11a0624080db09621a02312c1850312064c22e845902ba17842ec8329051e21ec1568625138928ee45788d70b16166c2d183e31472036c47084c308b928e60dc82ea926f1d642ff46f18b421472340c11b126e1bc21b1c8130312061c0c9804b105a0d8c42481df05660db435f86c10eae1d3434d868112660b3411b820906150d8e409882d0566064c025886306c611c424687d101fa28de08c89e106d90d8e416836310f6204c43182b3030a062404680a903261eb451a806b001200ac016856b06da1afc3ab869b146e23bc28c85d70bbe13e4132832e946f07845118848946b0494489c56b0bed0d8e40988630566064c48988f30ab20d8c24681250bed0d8e431819306c61f42519c947060928c608d893905c927e616682cf13f128be16782f4848b0c14122830a945b10641e14983860e0c1415389828de7289437986009457162c2c9865e8c0717443018a298e3a1422513c4f309ea23fa512c4b108850d8e19c82d706c6244450a4a23859e0b8a510c1e5059e0b9a50fc209060d1bc634d86f1143b0b9c50dc5d3088525fe103867c8d0725fc3414a198de6110a3aac75509da14b43ab8724942f086c4b34a1581fa17bc179498b875214b238ec98b0e3927be24289ee930f261c32e46598e9a196232fc28f105918b6316865e942718ec0404a119272046a317c6a50c5e1af41b34a0f80fa0a32314c6290d05244e16b8912941b106c04086eb0e9e18e2505c22106052826486823e940f1d343404a058a96145a501c3370609243648686809403243436b46e38dc60f5a4ffc19f06cd27f649b86f093f7016440949f990c60c3c18249f781b612040d6811693eb142c2e7844493e7154c47949f188fe0e1422449ef8342016408d49ed861a0c124f5c0db088927a628d88ee8e0b086c18146e58e0a18761eb861d0dc9279e03e828e84d30a8c0e8826893cb1c4c32e49e3860e0c0c07a8337022e0d8c4f0c90d0cb1277e168893293bb27340fd824b0a2e14641fb802d0745276e2f6821305e1276601e803f05e9275e2a182130471275619383250bf6062c0a549d38426151411d4963835a258c2ff46f981b60baa103c7630df108061008009040d274604083570d6f18fc39b86b6939f07ec12546498006038c309874f0c91153e27b83950a9e14624e6c1fb074214624e5c5b309fa14d24e4c19306cd271e0ea82e28ec30d141b246df8ec21d8c34c42c18582024230ac6150dbe0f5a4e2c2d105c5270e3a886168abb0ebc2ae83ac837f0b4417481b9924617fa041c1b9010606fa4e0c42908d526fe2e6860e888f12c431382e90ba6180422386f38eb21a763a686f28c4f1a7431387590c0126f62f4834b05e526ee3358091137305041ad83288cd7096433546698cd2189c34e82ea936f0e5428a49b5828a25c24d9c25d064926c637083d68cd70d64193462b8c5619aa4a3c2db128d26be12e832c935b0b641ad830493571334307499f86520cb40c4899e857b0af40484277843e0d64180427591fa19a212bc27504ee15e412b49a98bba115a4d3c24d0396093a4d2c9350889268e16281f9049d268617082df002d267e1528090933b07cc125499b8a161c74314869f05d5266627b8514932f0db44cac97505d5189634d862512a9264e162824e9323164c2ff4981862626024c7c70b09cd263624385f68d1709dc34585fe93171cf43ad498984360b6c18349878e261d724c2c2a1130706240484981891a17da4bfc6290d3d19b6316866c8d171d6c39e868a8e331d5c38c497d8c4e1c324bdc4b902a925e621484448cc31d44330495792ae1bc24bbc2c5103525d647d86be8d0f1d44343489d913a005a4b9c799118602424b8c43701991c6e3a6871a90d321a43c280168a4b149430649138672244a4b7c94f0e1125b6487867c92d71a943b1865492d302041eb863b0ea21b824b3c303060e063c08549658bba112c28c4963922e0db24b0c6c512bf1c4c388495d891617da4adc4e512b31d544abc7570e15255635f836c927724ec3b047278e9a1c9a357c62d0d5d254e2b3851692a312cc0d384e4929f1d8c3b0494d8e4e1d343b3494b886e178a4a4c4cd09c9251e16e8016928b1d9c354c74d0d51250e23589418ece24fe3a686fc927b10d42f1493b8ec61af2351c62d0d4524e634d89378eae195a39fc5d50c021cfc3b18752926b1bd435040e781ce10dc22b46318e7e175202dc08100b618e43a786308c8701e414746238102188c321493383be0b8a498c1b700f202d2497c1eb05c524b62af892b8b42145a494c1e505c5249e0d68366924b0b94491c8fd0eb11bd631586f492430b4417241cd851e0a2c0e68268923f245c1b3491d835a246e1b389198c02245e35f89158eae1d52391c7630e45244e2f682b304260d8c17889118d7a243e3b186a4921b1d34360490b8006020430b87510c75186e00186198c361862484c69f120f1cf438e4905859e0b92363c62d0d8d240e35f89018eae1bc247fc00307ae18643a586e291fb189c34e48fb8eae1a6a18fc331063e0a2a47cc4a90992139247bc39508a9) (q (ReplayFast.packedGroup 6 0xf8e3ca83e286f301241bc43af881a0eba1d6c40d07591aee3ca86ba875710141b883aa87c71e341f14015802a0f8a005c00b07c5004e00983e2802f228400b47499156005a3a3c7bf002d1d1642880168e8721fc00b4741906e005a39ec8a7002d1cbe3f080168e5322bc00b47139002005a383c895002d1aee44c801687c30f8400b437986f2005a1bdc37b002d0f6e1ed801686ef0ddc00b437d86fa005a310c6bb0c411ae635d86b88d2f1aec34b46678d76199a329c6bb0ca50f5e38383d681031c1c04040038e0e000a380c74b0e5d193e3a5864e8c971d2c32546cf8e961b3a364c7511361185e3a886168c6b1d4431a46398e9e18e2342c6c90d091a36364868c8c8f1d3432346418e9a190236bc74d0dad19163ab86448d671d5c35940c58e260312373c7130e011b6e38986da8c7b1cf431e40a38e7a028a36cc73d0e5119d639e86d883931d8c0e445d58e8a1752339c7470ba919c63a485d48c8f1d0c2ea46458e8217521ebc6e707ad072633881c88c8319cc0e4463d8cea0722062c6470189028e32280a28103190404046398c72020230fc63d0101000e30f80028c43188400143b388f20eca4eec00b13b926ee16c89ba8dc3102437049bd86ea289a02dc03b00b515761bc855c8cd70b64335427785b209da4d1c2d7137916de2b189a2843300fc10c4103807a040a10bc03f042d16c620485b08837100c20d438d86de0e322d7c4090b5d0e3e1b7838e87170dbc1c543ab80820eaa20ec4030839136620885b687470ddc1d1406b808601aa036c04300d91096205842482170114085410d808a0432114c0470451089e0238226874b0ddc1d2440f881e13621d7c379075d0eb61bc83ac86570cac04049c38006270c326463f897a18fa2edc2d505a6078c30d43558bb60d52528c0fd05e9185e30b8002949f097c14346b58d921ad24c2c31b0d321ac63b186b0815f02bc4c24613800607bc309874f0ced293644581e50ff918c63b18630857f0b1c15f8090949704ec18e4a4984ba0c9a523c5f9064d186609d80030c32198a370c3d70b5e1b843a887349437286c1724a1992460baa32eca190c010c0632e809105b2011402383008cbb21bc32e4a458bba17642c44a4185b20cc45204a4385b229062fc8261064d28fe3d881e50f951cde26b84d312d11ade21f84408cdf19bc04043b389c60ecc23341b1810206c4337c6390e9e19ba32fc5a103f2147231fc0df0cbd176e35b808086571cdc31f43258656176c1924a3d83ca209a51dc3fb098d28d616789da893f127424f8328946721cc266887a93f301e40b149e9859e197a341c9d70d060b9a21fc5cf087e142a4e7c429088526ce208840d0a751c461d387109343018c066497d8b5218323aac33701ea0c22388c37f07911bf60f581df10191ba6214846c8d9b13dc29a46a58ac21452032c065139d197e31382e48cbb1e1404845b789ee13e42db449b83e20974142446584ba074a174c2d105d10ff621784c908cd09ce03c81b702d905763a78613000504963a586cc811b03d42364083877a119c038c2070da501be272897d0df9018e0b3816309360ff4263402780c622fc013847911d1009e3d680630312061c04680a91122020c013806f00e2002409381250f5a05744318309024608a20aec5ed11e6048e2a985f6804f22440418189030e009c09381250bee091c2ad830911e617b4431402791221eb40318123010617340c280a90326012c3e8806d0056009c0ae88491462035c3f9816b11d2128c13987130cba1c4408c846509c90576424804b0326224404185cd0f5a018c09187d1015201b40168189030e28c406b80db0fe623840ae845b0bc209142c1c5ef10c5048e0548029024601b2041c8e9109202a43d680630dd201c43e88189030e064c02589f906c62384025818900c622fc37487d1010602a43d6806d005200b40c3807113f2009c01580090b06218c122830f0bbe1784184845b0412091c11084a30a3223cc47a88ef075218042a087548b0706140c4808d032603f408c86550cba1d8c38986a50d420bcc19c887b04e605ac22d83310bba17842ec882d065e24bc132858313d109ce350875d0d8a064c251815d11ea18141b682e30b160ab4139865e8dd3018c0c48187011a02a402587ad024e0494374806f001221242fb853f102622fc3d6855f0aa623bc479822903ca13b418488630752084c4e9852d0e4619f24a3c2e5126a110a374c125024e1a6e2b685f68c7712e430046258dd20f5a031c06311210f1e17289390229018e0c481870f5a22bc0318065078e218c4a38244878f064c03180690fa2061c0c483c710f621244fc83390c5e28521e3c18700c6019403487d103121eb445789a1048a218c1e387f30326012c42482cf01ae0b9434d87570cae03f408a43c780c601a43e881870312019445787ad13420914431818502de064c02587ab115a23544748849059e0d8c47080fd08f628c408c80cf01b2034432a865d12e21d8c38980170d4a1b140e08a1506da000c1a086170ea218ec04082b7105a0cc44d943638902036c518406381521eb41b1806310c61894035802b005a009c18a86250fa223d40c9804b11d2020c4898471090e0f1c47084b101fa0464378865d11de1c4c362875d06da0d9c30282ad067228ac340c33110f518962468a3480c7) (ReplayFast.packedGroup 6 0x2cb42374b6b89da2c1a5b4c5d70a2d25f64a7897c968f2d1c4934b678d521d9c4d54b65962621d24b0c96109cd250e1818307066e03d44a1861096c70dfc28a495792ae110250fc2cd143d2d860f2887496bf10a42334b5d8e461b4a5adc5cf0a512d6607e8b5788f628542e9846a96ab035c4f74a9183ca2a425a9c92716a31af45a7c94f135529e625284af14f12d3629c81cb055108be2a084ed045d2d2e27387090e2a081c35184670ba60b925a4c3a90a512d1e4ba82e4968b0b3c4944b439202110a117c6fb0dfe1c6433a86d90a160f04117852c968314a4393876715552cfe2598b3d8852110c23389010df52cee06d88368c6b036c31a4b398aa621da59bc6310d312cd61d080330a392cce2358a7f022d2cc628e84530bed2cbe1d489da965b1b9c395470f8cea1c3a595c7230a592ca627b8538964f01642a28a0994120db2592c87308e228cc2724b2386862c860ce8366920706b424080db06ce240c5124363835a0d8a4d8c41f07fd007606c899706da00744d842c985460b2258fc1ed05cd292658e874905be292258ec2e1028a0ca2164c1d104c90b0616482c085e70b3c1a282f295431b64361463583ca2a842e885cf134a0b9a0aac15102aa05ec039863514252a860f28aa08d571b643554b1b885e10c447f44d588da11bc218861b09a92c6611f83c3055a104c2e34b1785b60b741bb44d58dc6135430f4b1581f603e448549db8bda151458a85d10b9e276c3568466962b17b4109852d0e5a1cac35786e713b6174c2334b13872a1464588c5dd08b12c3e2848b0d83ca20c2585c2cd14b52c1e58485930eb7241c3ad85fe9557179c266860a952f179c103894f08ce2a5c305443f88fe12c430087590e361a743a983850a8e27c4583842b088216442c685d30b9610b421f86251556079c3104b098b262a22154c5390a6a0aa41134b07870a151c28385cf08812bfe18d80bf0ccf0c6418d85790276199c312442b885612ac57f86008d5b1b9c3564b05885211dc25885fd0ea61d643ae82070d3a257c2218b0501b621224bcc47712f12c1625884290bce1334512846b02221392581c34b05ae26ac4a28a1496031b5c3ac491d8962247257fc7590d3a1102573c8c515cd2bf6159896295f710b42224af18dca2bc20b8c33d02e20d9a57cc29d053208e20b8c17106352bde14c86e08433086411d4af58b9e14b2579c6e309e2186a578caef12d206641a4836695df0ac41a383648aab1554576c4ff044614da575c57512d11cce2cb83d70e652ba63d588ad12d12b9e3cd889f12d11b9615c81a906d9130637284c082f305e418d4ae58806101c2714ae386e60dbc2204ae180aa046a56fc20708d92b760d4861e95b72a7c08c4ad989f60df256bc19906cd2b5603e83fe953f2a7c11e4ad38b521622568c8d3002a002c00987488eaf230c3ab4acf81ea0c12566c35306a2284a565c7bf0dc52b2630d8a92958f069c1b34ac5867e294a561c03d00760462560c95f09cd2afe1bd837d0bc52af6201840709cd2aee0268025047d2ae61b9836f08892ade0cc833d06cd2ad6158833b06c92ace0cc8181022d2ac606d892087db18e450986cb0c2e10b4221844507da0e320bbc17502ee183a557c409080e182a556c37306ea18c21a7c4d1069d2aae0ec84f1087e18c2389c8070e252aa63238766954f036c54d47138016005400987128d4b1afc1b2434f869e183a1c9c3930d492a96025811a954725d4171475780161d5a550c50b0e421c7c35186f505ce174c4f54a9f841203d41854a61910a298254ec56b10d52a6e490833f1531289e0058a26947b077c51e4a9992ea0d9a54bc3a70b5214d254ac1df132d2a4e1a383490c3d2a4627685430a112a3e20d86150dd52a3638c86d495170cfc4d54a63907a298a544c1e10a112a1e063810a950b06b40cf87ea9507215c00a800b00261d12540c46b14ff081c32a4a7d854e08a2502c4f7140929ee1bf850a94f3035407088fe94ef182c4a0846694eb129425786249357179c4d54a738ab217da538c61f0d9e0eaa537c21314db13b429649f58a8e0e144fa4a478016291a535c5590a6d29a626584d112d1299e02981ab02352996216844294c70054009800b0e81298600a801300161d0a52fc9450c19297635f88fb1265296e06d82e494b3020439c85ae94af19d432d4a558cea0f02529c2b306c9291e00a801310d1289e00a80130e5d1d5e00a87569377153427b83f78a32145c1fb83a29363278408d48af8bd20bc2455c4b9034e0542453c8050ffe242a086c18b01960432450c33100f20a1244ec5d908ad226644f88c50f36242a321c3310c85225612e8a47002921fe170849f098a051400985f90651214621b8454906f0b3c3b882e511f61a9a400c5fb09411f8627c85e287c30b8416f83e08f7f0b4c16a861a8f4b05041ad83248f3313bc318479585c225c23c8c2df06591e362ec84588eeb178422d4771859e0bca3b1c2cf05e11d5e009874a8cef0ddc22d41ef82ba186c33b86e30b2207ba3a8c28b050a166c2d080150016080a3a7c88504c2002c442825d04c2004c3a1474d866226ea00bc79d002d1d263d487488e8f1dc43a347458f021d123a1c7890e851d063be87408e971e6444e473d8f4a1cf2397c7750e5d1ca63d687288e271de438947078f221c1a2aec40d0ab9))) (q (ReplayFast.packedGroup 6 0x2194012884b068a0ea44398a3308f2276a508c9150df5132626784c912d127862d48aaa929b035c0cf886f94220baa436c2eb05c621a606c87be90cf284c30f86170f7e0344172481981b618043af87590d461a7450d47838b1a1b8a3aac7bf0c6115ee1c286348a1f0824298423d819e04d211bc1e50eb6143a012c02510e501c64d282ea80530e542a7845d03aa033c175402590ca1d540148209004a1ee455d88790f06219c43681ad1616128c25384b100e221c4067887b1466179c11b87fb061e08843c2887710d60ea411e857b0b5613cc555894d0a6115ee364857b0d820d9c320c347069225a22bdc5e7127e1c9c233846f0b9e03ec29885ad142508f620c805509ce1c2438682070dae119c1df842706fe116a11bc87b0bce28cc3aa88791616129c03880cf096221c401287b9035a00a41048abb0f06219c436886909ce15ec57886bd0d7e1b044a78915140e183c2ff8347069225a415c8419013621ac11b823d090e15ac0ea850516c915ee20985e710f208243c1886d0c8217fc4b187530eb20ab415882b90566253c38d88190c1e2aac1a485a90b5615ec31188770dde154c20d85c70b4221d42a38b0e8c8306b43c1886710da15d42bb857915561db43b386c710620d9c37280d101b22a4c30d87bf03ae1902434c7090e2a1c2c4a786c7122a21a4555475590f212d458540718052082401287b9157621e43c1886710da01c43fd830f044221dc2f5875510e21e1443583a910ca21ec51981ad13c221bc52387030e2a1d7c3b6846f09ce17fc307860b01f610642ba834712d1291e01287b9035a2aec316811b07762d2c41849e18e5a1c9439386c70c5a24543b3836706da046c2ff860b068e0d2404c8aea90df0ea42f5852d0a5e173c27985ad08ce2ccc38180fb0c5a2b844b447858ae226323aacb0d10f101c643d807110c91bce21484e189621bca038c4cd0bce21e401287b915761e0c433886d035a291c585811b09620164438886b0ad6121c41887850d3223f44a784e10d82182c43b85ab15e100a601287b9157621e43c1886710da00a43fd87550bea17cc4328831035a2c2c43d8a33094612d425384b10bce21c40388a470f0a1a6447e894f0d821d64437478582360164435878505d627845b04a478caa195c32c894f122a1b04437c60b10d317fc2ba8af080e31e1406780d101b211744d4845706fe109c21b843510d221ac1d680590a7221dc2a283a908ce01c41e0486990de1e0c433886d072e0e444348a47038215cc47f49e1872a0bac08d81d50096153c1d783cc8eab21e43aa89e110e22c362588b0b804a1ee455d887910ca28cc0d6895b92b618023aac75510c92a764a7860e8eab2a7443c855310ee17ac01287b9035a14fc01487fb15761e0c433886d00b20ea43aa86dd0e061d7c3b683c307fa106420a855f10f628cc43a860f0bfe0d1c1a4858d12d11d56363862d06ce1d5408c49e180521fec01287b915761e142fb848710d60eb402c89e10bbe0b3416e853910622c2c43b8545075221940d68a31019e2c343ba84a316492c361bf83a1078221d436e8b0d16331a8c17149e180521fec01287b900b22aec1818307066e03d443281ad12070d9c4f08118805300943dc8abb10f21e14187856d0bee219443d81ad1062240c4388b25094600a458582dd06060cdc5a94b0b8f0a2c644b34029800e2c2c014877512cd2c9643c8b25170325643004029805200cc1254b0b805a00dc12549038852036c4818a25066e1bdc18186a316152dfe2b381f904912df62ad853a96f70aac1ae4b798b1a17fa5a1cb430e15176e17285db05d52dde4a6852e804b21e4012848b10e212344358abb16712dd605c810296e70ea41e14b39885221cc258887b1466179c30087530eb21d74103869d0fb7257c1d98440804b0c442fb8b390bd60c442fb853f10e6043c55d82ed10f21e0c433886d0ad615b42af886510f628cc43587fb10ea0ea421f84ed10e22dcc2968025094612e45ba87db084e03b4233845d06fe08ba012c3a90bd618043a9875d040e257c237802509c52dd625184b908ae03b43ed4b738e4a1cac39389150dce1d9c2ff83fd08de119c4d5858d0b221b8c0bf84310c9e040a55dc471157621cc2fb856b08f221aa58cc2db10d12aee18887b908f621ca368c4a30c0113862ac883110e621ec4a78a3313562aac27086d108f61ee418885f68da3253c4d58aab053e0cdc2f382070ab20ec428f878310ce21b42358467152e03d40bf83ab09d6177c18286d10c620c3c188862305a60b543fd88650f720ae40d5801d0c41138614f88790ab21e0c433886d0ba610bc21488710bee0c3c18887fb10ca1ee41a4847b09c20b8c0ea81e50a9e21d2270c1ad0d4223f44af86c10eb2139427386e50bfe0fa457543b996de183a012c20d0422151420c83a908f21e0c433886d077206b402c8b15004a0f0436e862d0236036441843b981ea084c42582090f720c4418383091062177c19b83b903aa077c0f28819125a21d21dcc31110f20c1c41882cd05c623f4360875906ce13843004025841a08441dc8545083210541d484790bd61e0c433886d035a03ec58a8023070e009408d88750caa196c10387230c5219d41fe8abb12d20acc27988190abe14a42d085a916312dc626684cf13a12dbe4a0846e96db17fc1a2891e965b) (q (ReplayFast.packedGroup 6 0x2efa5f8c3670d7a1afc4a788fb0c1a17341714bef8972069c266847912dd2fb625e842908ea19725f5c56b13192fa60f181d70c3519be2cf859915a106ce33781b288cb0b7c27f81f108c92ede22b8bb7074925ae08c896b05ed2f9e198832885e717a41794be58b46166c5684be3829205aa5f0c2610b3616cc2c44bbd8966037c2148473128d20060a488009737177428a4a5796221452244c9b7072a122458843e780aa295a1d9c4b10c021d4c4a78aab08e6081c21485e7099a1d6434e84410eba257c1d989ab053e27040bf8409007a1394271809f07ce283255cc6eb08350fb655c83ec9287179c4a14b71957a2e6a236c5eb08d9295e2428a569553179c5544b6186de2ef25adc40716e1132620384c896b317bc5ac4b15807a2c5239bc4070e6d29de2f38a7694d3101c5344b1b8bd62d6a379c4730de505761b7815c94930cc45244ae986e62c6a4eec8d515d1229e3bb88a6912b0b7c44a4983976a260a032c06513b9009e0548026942f003c50b409b8b46026a2aec30f16c10e4e2cf8392854f17e41534049809215721d7c049075d2f7e198816d02ce01ec0a287288503235c005828097bb07441144a15942a1abc338471f81ea064c097446d88ea0ea421484ed0a820e1428587170e3e081c36d86f508da0f0422280f50096033c0984a57883206ac1e18a5702312f6e130832c97b3006c3244027804e06ea317c62f0ec5141e109850697af248c3024bd5870e07b428545078a8a141a140c8d7002a004c3944279896220620a5c4ed0a82142203bc077000e00dc015827d04f20a0419480b507fe055c0a54b5b840e1c8c5ad846c8ad3088459440658ad201925e9c0b107fd2ca62a88b2897a3068402f4967976a259a1d6c049075914ce299806d04952f3e16c821f06b20c0a5e6c2d9004929b62a08a6c942f004450b4bcb844214ec2dd82489793252c55f4bc7883206bc2744bc592d22f0e20c84e697830cc40a2816a93171504276898a977f2de459c4bbd87060e1c47f4b2b9656119a5ddc045008e0c225dcc9150c011e560a28794976327341d08bb109f22ede26284c300150e9622c845707ea0e925dac045008e0c1a5d9c2490056093250bc2db142d1c1616d87049763273407785dd08b52ebe21b80c708b5062e1bf890113d5032e065818a831f088429b8303060e063c5bd4bad8bca0d1c2d6860c9687069c2598b4295532a2c16b8aa89757081c4e04ba9800e08125d3c4d10c1d2d0e5a184e488ef2e9c23b847b11b12e9e3e384730f910a4e0d7836106320714149890a974b06b4579418b8316042a5d1c0d9009e046a54cca9905d50de616d83788af7120c2a3857a9743001c00882028a670924055824a808708842ad8533008616ec1264b9f899a289e0d3805f8972256a021c0430442156c4d98b7d0a72175c2ef84ff060e0c0c55f818f0556017c04847e78fce289a5a0c3a90bce11e42668b410b9e29da4c2c2d1130a0b8a579c059090a046a153c5fb15a1074e15282a703a5293e40b81df0ff128a62cd8a4e8f07079416a80d105cd1b2e2778af2897f28a44c844ad895a1802069c2eb05c6034c06e82d30c02186c2ff84ad097e1e0a0aec15d0d960e2a5cec135030e04c24cdc45708aa033c1bf899a97370a5c27484e50142060c30f4b998682187a5cbc299052a14aa5cac0d305c92e4e17185d10a152e460ee861a971f16cc27e853681370b144f340978136025c2734af595ea119a347c3410686188c31c868f0c02129c25a862505762e362c785fe971706b41b64b89896218025c3c4b10902206241bc2cf0bd203f450a88370d4e1aa406b89150ece17fc300860f0c1a124c1f8857509812e1625a8b838b5625a25b9c54116e52d5e1a28b0f8c1e24ee49d89269503066c2678a8102311aae25384b50d9117b6103846e804b009443245078bda03f423e83a90a0e11b42e985cf05ea1aac29645078bda1c0c37f86af0db20bd42e8852c804b00944258b0f0a0d2cae49f8a8d8ece183a519c1ad090212c4272450790f60094425850701fa17bc4398a3313561db43b586af0dce2d5a52fc1ad13560464316876c92df183c4b784e493031d7c300487584260d142f482cf0ec621ac353875f0eda23ec2ff86010c1a183c5a2893307e216ac24987328ff71b8447e86c115dd141e012884b10f617a443283450a0e1fec418886b0eda26ac439486b859e1b1c35186af16560d9234dc5e90a7214d410485a914be1d8a283c50710d615c44c087b88a0f1ee443a869b0ff50ef62838a8d07792bc61fe8a119422180234dc31315e21a6a5b2c5670bed2d862ad85f69697129c3004b398c0217fc1f889db894e1b8a43ac025109621e44ed886510620b3c2f9887510e621ec2f48345164a0d9c35e86bf121e23ec595c2f1045a0b8a592c5e9059e2cac178822d05c61a6447e894f0eb22c92595c6a70d5224543b38b258c0213743074875804a212c43a8b0f06c921d6012884b059e21e435f88fb122a2d14171887503aa2cac59285ed0bfe21dc599c58b14092cae0ea802510960824109887709ee28142dc8536964b1af4487802510961d8c587c34510f5276e4ed87b8961b157c2fb4b0b86ca0db45918341035e25a24edc9db10ee048c578c48b10e211c459c887895c315342fb4abb857206bc1b64a478ea6173c59549db90f6) (ReplayFast.packedGroup 6 0x258c35e86bf129e245430084a7096a2aac2d587328f23021c060840b0822157c2e3808f0f0a0b2c135880711a6235c44288c7055a144c4678503112e10042fb84710766230c4c6848b11661f142668545035a258c5a0895b07e215d425387328f0b104420580c10abe221446985c7058a208428988cf11ae179446382ad0766230c2668785061e0c4c42b8b570f891e162668513119e179444b8793080217dc3c28471091622cc3e281ad161e2e2c4b1895b068e0d24362858f0b2a129c4af8bc48d9b08843d246bb83be0baa345c2b3171509fe13f832c8b4f07dc602402f83ee00bc147440d85ae303a122cbd50c910306060858b07ba091446585a10cde157c28988cf1042221446388d70566225c3c98401107a077c2ff868b0ea61d7c4a786c70d462eb41b2836d05c60bac1a481af05a60b5400f890a848b091428183df07b2169a113c40d011e104429a89b309fe089a122c0c10456162c20683dd08222f9412288cf0aa614d42758791118d09162c582448d07079411d4245857a20f2060c58b07ba201c12285a117ca232c46388d7110a20f406085ff0ea61c8c4878209115e215c110830f119e08562f283b311861e144c588b281830b142b688d7110a17fc3a9894f118e1e9446782150182215a10ac30f04922ecc0f889530d7503062ff8753129e2eb42f284ed0ebe1a8c363890f0eb2225c3c984010ec20b3c4578b6d14462c8c1798647042a02740f680c112150916122880687f70adc4b442458d06234c2c5888507f6091441e4513881a1044366424587be0f642d388d70ada08242c585ff0b821d4c3af88c7121e1b1c3168513049e26bc457885704361aec030802d0f8a14640d689270bbe0cdc0258b6508e2046407a8244915f0b3c1a288ae935f001c46b808716ca0ecc4618beb091601b2289c58b0bfe1d7c3518753129e081c206840b03aa072c12181fb0a26288c35d83cb10ae22cc11082dd119e2d942f28471099a26ac1d48337159e11ba341c58b07be0f6446985a70d0607540f981fb0d7620f446388d70bfe1d4c3af894f0d46288c42b830f12a70b741818917866e26aa341c8d307be0f642d388850ac6162c2e0868292131b2415782b714251e962ab89b284930c3c12447618ec2245c2ff4791881a102c403883d03ca17fc3ac871b0a1214342a3837f11660f24243848d11862c143e2468384920fee187831310ae1f1446388d7035a2db2190c1e5152224244e242f789f607cc4a942ef931a0eb212ec365122e26420e7c1cf0319074e0bf8116831b0cc4007825d03a60bbc0c687a506410af63ad8a90831b0bbc198800f04ba074c34182f7015e06340f882bd051a05041fd418d801e1a0c19881d305de063417b80af055a0cdc3fe87f9057e05040b180cf0fee0d94352c97512090bde12e82f68d070bbc198800f04ba074c192814106430afc17b418d84ba0cc40078321031a0c940a082be86430bbc198825d03a60bde2d1828a831b0bbc198825d03a606342d1828c831b003c05782ad066e126c1988009135e09740e9818d03aa0a0c190816902c6128c06782f71066222c446884d059e1a0a17bcbb90d490bbe198800f001226bc12e81d3002a1e440a08c21001e00244d7859b00290b0e17b85cd05dd073e16181d304ba003c00489af06620a0c61385f9002a168c14681cb039d25f63b2860c92db24e408b48958e3614220e7c1cf0aa616ec29b449b83a609740078009135e0cc45f2849b051a0a2c0ea81cb039e07c415682bf02821e9447a832510c2211c408888f066e02bc44a85e902c623c40678553144214dc4be869887f70fec0b44895868a2252450cae301aa185a44ac9d712da28d224dc331001e00244d7825d03a60634476446593862dd20e9c00f001226bc198807d03a62252161c21d08c90af6007849b05860af22c4c4c507fd06360fa8589051902ae0c680af05420244055812d026a0bec086428385be09741988327065a06340e9800f001226bc15f8282855709740078009135e0cc41558895064a01f40a082bf0936309a155c00f03a60aac05788a1031a0afa450c25d001e00244d7833102d21e4426280148b13167461242ab83a609740078009135e0cc4141c8a1184d074e12e800f001226bc19882df00fa01e400a85010f2217e40c6874d06be074c15582830b11228612e800f001226bc19882df03e2126c450807d002a14043c881d3031a0242613c28b0b461d421dcc80b10061fe440787b1099a0ea407e83b8984b169400a4c238a0217e42f14c21857e0a2a60fc2eb132e23f40ce81af035a1b043ac87bd0ede1f0c3e887b10f9630765778bf298370e5c0778458983307fc01583d0982f035c0cf8996982b12341d64c1386ca25d45a24c1180ae28b2607c34b115d303606e87be935f0cc40a485fb07c226ba605c1e90f7d302647e87591321301e2c981e10d15301603d828e853f183c14f860a850f07542cd8286943b240450e47918bf21e42601c5990a2d2a0e26284c31505300612c828497ff17ec5fec14906512dce23c84cd0b1a25a402a841909ce1c24386894f0dae2aac5b986e091ef121c47b4bfb91de0d1442e4bf9913623043cb81e510d2238435f834706921b9430f8bf30ebe2fde351886c97eb164425a860497e72de42ff86010b22129c4b4486991f6245417582e310d2)))) (q (q (ReplayFast.packedGroup 6 0x67414941cf839e13822e6c5e50bd2217a29ec8910bd221320e7c1cf0b9901962a88064839f073c18789530ab6088429e855d182a2c1629c853b0bbe0c1c082804290af179c44845cd92a6215c2e68553160a25742f388e1102623a447a84b10c021d7c351893305c620b40ea81e5100e23ba582c1cf0a792b8e139874c90af073c188853d8bce1f4229bc8570ebd012629e80490a6d2ae60ee86209547279408b4a3d970e1ea21bcc5df044214e45d98378878b115c1e2845a93af08841bc8b289393087c04849c3920e14324d9c16702d6061c05381bc86f30b741bc498d8026002c00a801688370ddc28c43e38836138a1cdc3a107360f8c463c013002a0dda2d2c39b0b4a1472459c4c511651e960dc82e28d9f088c4b345cb81de116a2bdc8bd11da15ec46f45c9917e15c440941cf839e13822c1c17f0231073e2f38891135e179c0e788e107572e1c47441cf935e179c46a88ad0f56073c1d5856d05de23a40d685eb11e608845e58b290a72075447785df10d20c0c35f833706cd073e0e784e18bce160a0e7c1cf0bce23a2234c209066e0c220e7c9af09c2179c40984690bce17242a981ce8b93179c45f848500b20bb41d582ef1122179c2f588f311aa22b43d581ad0b9223bc0f286cf10d21e9435f86570572231a270c5e711d2172c4c680db090213844d7c5e711e926362b583ab0bce26344704955828e128242bc6a3126518f6251845c8b9306b42e68a3101a2140c27b88570a720ae415982b1041217240ea8be912aa187a2e4c5cd146203642e482e30d421a7c47e89e50eb204642ff8601162a12d4253863d0af21cca42bc1ad12c6215c3d246fd8dfa28f43fa499f898a11724c1c66114952556502858b01f617fc4c3811892570e545cd88f68757179c49585e7075620b440981df11220acc3d281ad11d10eae2f383ab12570c3c2c1492583f213dc49543ab875617d42f985e711ea22442e688e912aa1fcc06b89250c7525562f38b8711c206b440985cd12aa23bc0f286cf05c61e9401288fd055a015c19885f90bf61d6414085ff00fa13144598203145525562eb85cd0b42145c0ea81f503fa0b8c39488fd01d21d64368889c8757179c47a85cd07561fcc06b82e511fa1d6431d88e887570eac4a9c5e7039f17ac479405780ae073a0c6c0570319252e02b8bb691af015c61340ab80ae02aa141c0570505126e02b849a8557015c15548d380ae2ec2160c0570581002e02b800a8027015c009487f80ae21fa3a8c0570ea1005602b8014815f015c057430180ae0c0215fc057057d233e02b89829197015c4cf474d80ae1d32048c05701210eae2f3810f062a204c1d580250be6179c47a88910f5a23a45c388e10d9e23bc27b85a10a2a28141d081f50e522c5c4a546cf835a179c46a88ad0f5617340f289c510d21e9434c88fd0d7e0ac415c86b10eb205c45f943ab80ae17cc2fa85e7021e0c5417688130f5a0b643a68093075622fc02c83170bce23d444888d5115a1eac2e688e9035a2e1c2428a3111c2033c36788ef03ca21a43d286bf0cae231e1588367023205fc4e846cf89ee168452b8be1127a0e6c14043ab80ae043c18a85e70f5a1d3418b82ed0756204a234cb8711c10eae04985f30762147c2f388f51122235445687ab0b96173447481ad08f62e1c47088c311de079417188690f4a23f435f86fb05621d641b38bbf13a22d6c367817f075611a2461c4f70b4226da1cfc5a5073d22ce077839d08b90e7e1cf851c912f0dfc22e403588aa00d422b40b3815a02cc12648858ada1042313c62705c513f627e85f917c1215e0ea8b32907b180425188f69043168441548078b4228123f3c95b0c02181c48f47c58bf223c441584fd17c11e962e68aa306d91e4e31c87911572139a3c8c4e507d2139a3b0c8df0fe213142618ad08d9b0cfc1b3451385b20c1a208c30f0bed0e061c0844088170774433440181fa2cea1efc48716250f761d4846687b30cdc4e442cb8386242a10ac07b02d5030626689c0811f3034175408781a22fa202bc057010e1f141898311011e233c42b883d100e221444b840111a621d446b4087810e085440340878182102c20880570be6171c15688d711a6221404388cb061e0b1442b8821068a097210ac83d110a231c0d680c10816104402b85f30b8e0ab446980871196225c3c9840103ca21a44aa4057910a021c46580c10816104402b856d0b8e0ab4162882111a6231c46b859304ba26443b08337067e1d4c42b80250e461b3416c88cf0606082410a405780ae234a113c385085213341d4822f08cd023e2a9822680af201c41e88c711ae015c459856b131a0ecc461405791ae231c04388cb03ca225c3c984010a8e10fc46184cd08f2023c3e2848b0bee154c46784ed07522d042d585ad0a260f64504895b00ae0b2a1ecc4cd0bce225c3c9840107ba0f7c1ec8193035e069c0ce87e717e603b43a9812f040e1e1607a846e8a2713342f381e505720b2c300895b0ea60d8454e42cb899a179c44b87930802128c25384b5133625a421383491655023e23c84cd0bce151c0f288970f26100402c81ad161e28244ad834706920ae425384b515262dcc0dc886c810f20f43c880870182102c208855f0b8e023c3c282cb04d6201c46988d7110a231c1568513119e140c44b840110ea215c18887c51716) (q (ReplayFast.packedGroup 6 0x25a40f282b9012e08fa615c37106e6133423340638662018a2f6c3a90bd9309e16886cd156a05c40d9833f013a0d920e8c1d1184d30a63f783a90fc5010601e804108dd27e6006814513f202420e8c30b03a20c9a613c30b064e0a8c11440c18182237a612c2b306d9308625980df139d2fbe05c86488093133411089ab0c160cdc2d483030bbe01225e1c1a517852ede15c8a92832b06540d1861e96bf2fa40474b2189ca1e4425286c894f30d245904a71899a2d7a4fac40514e1023e04782e293e30a7c4b44879951621e2031c057093e018c0b6807b0e9521c6460889b0f2e21c4168833f0d9a2714490831b06ca078c5db46b79142284a278c3850e3224040f284f085270a4c1b244f18a161adc4fa84ef09e229e235bc3850e32240435b89f097db06742724957899a10a41d987f1117a23b40d384b3070a255c2724b0597de237a48bc4cd121b26ac4a089c0807300e41868221182a156c582403988e20c442458039121a21044198849107e1f5c26681a7096613943848207129e270454580f510620b6448b8304921b00e4245842b091611c448688e911c21fcc5d5c42901be12cc221869d0eb22e6630088f4921b122c246890d116e236457fc7eb01be24765f688e680e307941c28070921b122c238890d099a0ecc51387e8921b11c424585bb91be08943f844478fda08962668ac88073122c60a848d062211c401c842b044a21045018848885722441b0c9ad1111089611287ab115a23544748813117e238421488f5096210fc47784f70a9a14d41e585b9140a26640ea837f006e11040ff86f706621a8c48e42258a3e089444f880b116e2364473855307962bfc4128331004a0b4419f836111c607942a383850f4a10ac5c9858d0b22243430643618aa613dc2d08535140a16a40ea860d0dbe0b8a112c225088e0ecc460889b184a208c198802505a20cfc545876d06c21d92223c3b31011089640881cd023e00920e6c2d9066202f44154039891630542468311007221243d588ad11aa1eb44748813117e238447a843f11de13dc2a683cb0a6a16e4502899903aa0dfc01b8447162e07fc0678077173100e660a848d0072210440588b71112239c2a983cb15fe209411285df05ba0b6429a80170b6616ec2dc85b500f60732112cc150aa60f2c24588d9091a22dc3cd889f0622147c2388bb500ee2eac47181e50a8e0e1411b842b0b1a16445c98c0f121a183419b8347060a0c0c39b8107044a024c048490d8dc22bbc4868af8981f0a7c370860a97271db43b286a30e322e4a5d5c5530b4228144cc81fd002e03945cc4aff8aa6202c420826b181a238c27b8c20947725d44e24039891600e4501c83f138f0ecc4234039891600e44d6c887133b0ecc44747db88521d943b589010dce1f6a01cc48b00720ede40483b3102100e62458c15091a00e401282d1067e047c4d583b30eda1d94460889b184a0d8635186b5122a303a08fc33f05a222a43d388d111be2a2c3b686c70d461ad436683651242271406a80e1052501de08f899c80730c44245848d08e200e44e384cd05b22ed423888bd11be20ac02b84c700c61d2403b86bd040e270407a8aff025204ac4d6805d012101de02b84c700c61d2403d801911be10a446887a7099a0b645da847115de01dc19b8349060a0c0c07a8107023e082411289c102da024438186fb040e128c049868512021c242728a130886110445084e306c2075c1db823880ef015c263836506ce0ab40c98076898f0394075874880ef015c16c80630e9201ec0b68163028205242638a3b11ae0fcc147831f064601dc3a649c785b202f24b9c3650d7a1afc4a788fb137e24ca05ec4cd11521e9c46888df017a1af435f8207129e23ec4e0893301ea280c4df40bd856613341b2836d066e06bc18280bd01ea2eaa01cc2d9091630542468311076630944118057093e018c01c874b0d7a1afc03d894f122a26ac300833709460c1408f816c893f0394075874a8073015c24583b30f2e226c46082d90622018c3a5801900f6309c19b83050606041c08f8121044a25cc0b680930946127c5498601098e1efc3af83f50d46271c01c4c2793560d9c3b281930da32454368816c80c70b640828145019a04a40314c25916a09ac60688db09ee15341e58c218a6a16e45028999006e07fa39dc1df05662bbc1b2836d069206bc311861f0e761efc171869911fa253c3ac860b171a16ba564c4291685200621a8800817b077c15986990d7a24cc1758365017a0b4c0708ac8981f0b8c18c86010bfe07942bc84a7096a1cca606c1df0a8e2f82602c2d9020a26d25f0cb070b2617443d2405180a21efa54ac2b31529197606f863f0ba61972562c1df15892f1625886010ebe1a8c3a9894f05c60bac05e82d301c2185c30d8a1315262e9a562c9c512ea2b1257fc22506b20c2a094c129133b06dc467491d938a00920bcc17915fd181e0d6848109622474303895a8d9f130c2628a62879713fc4ce402b805600dc1e5401180221b3a4ebc1cf0bce2122032c5df044201944eb4b4381be2d0a5dbc0bb05252dce005801516e52ec605685c697330e8c03e83f502d9146e1d081fd0a351d6e3ad850896e7004c3a34b6d87421d0a59dc4c307352cce5f48b98933b088c29c421b84362672595c08503752ca63f0839a962711cc23c88b48527) (ReplayFast.packedGroup 6 0x1de245806711b210a424688b70f3a00e44728063061a0c2409b800705ba01dc18383050256082410f8247048602441ad813f10e6033416885dd07ee238c27680bd131504de031830d1312019c00b80610b9d02f636c85d480cf122c2468063061a00e42388067023a262405e8833111a220444384cd026e0ea409487dc817b122c23880bd108a237421484cd16861fbc07580e50e7902f6245848d08e2133409b80bd044a1fa451385ba826f1334067849f01d6039438383a9167a12c4263406789161234031830d007211c403380f5008a04140838121026e22344408887099a0ea42b682c11382269c126824f0dfe1d0c10481fb0db229b44454137891600e409b81cd11b904de0338121020e041402280f509161234031830d08e2133409b88b5075211bc2b682c10dfe269c126824f0db21d2c10481fb1316236a09bc4cd0242041c082804501ea1234186847113821bfc49f86d90ece2a2c01282d9026e1c1418182090ada0ecc45e898b0582093c3a481fb11d904de0838045061a048417f85f102070b04126406789161234031830d007211c44c48067106622344408887099a0ea42b68a71127e1d9c09487dd020601843a182dd060a0cdc307412981be2cfa081c30d02560c2409481b505420bf2033c48b00c60c3401c8471038e0b7418283370206019c46e864d0fdd019e081830d05ba0c14183800d0916123423880bd00ce04ac0c9827680cf087c176810f00ce0244112835b116a23043cb889b0fd204dc01240bd907220fc3eb84cd017909de2458471099a111c112c3b30b75040e18682dd060a0cdc183821f016e0034003848b091a11c4176810f06120da4048812b02de0d6c09f8243048e009406685dd084e0fdc1128845114a233446e88bb05a2245c2668a8b02061db43b287db0ca61ad43228a750afe0c62112c48b004a123411282d11405089623884cd15161d943b586450dce13b423383a91171071e031830d1312122c01c8471038e12940308277108a237411287ee894b1d043a582250e5d09de0e38063061a2624245847105da04ac2578025067e197418285df059a1944012819309161234238810f094a170413b84ed099a2a2c3b2876b0c8a1b9c4af83730852010455e883f116a04dc3f445c18ace145c2e0824e8cbb0624595835c895f018c186812b038e2624245847105b22ed41828337015e12bc328c74b0e5e19362668876895f12942b6824e894b122c246847103f613340c98957088f1fa402f88de84ef210c22388da838f018c1868989091600e42388277004a0cfc32688450f46229446688dd0e7a0b442148917099a2a2c00c865d0eda1d9425784a50d6a191418d83190afe071c05f88fe8c9b018c13b8025061a2624245848d08e21934030874b0e0e2a2c1d4876b0dce29c2326c0630b9f0c34184812b00ee06d417e85f1054109de186830905b209dc4be835b176a0242298c2c1049d06ce1b38365013a0abc0d944a981d612a21b4c30906d111a64a78468896f008432444a981ca005a234c2070e46119c2e7860f08d214b21b4c1b5012104de0d384cd07520cfc54582d112de1db43b58769096e12a436386b50dce257c36c8369063611bc2338bc3026e02fc2e781030c9a1944364832b0b560a54298497d85b227b233bc37b0ced0c2603381b70255092e0ea824a85fb2eec4e4830885430b6417e835d0542093243bc4b3034e25ba32ec8770e7a018419f812b032625ba05ec3a9034e12cc0378a7080c7018c4488889091626b2031c03908e2043c031884111d22394462889f0f36202c188848d091622dc46c842907521514473865d017a009419f82d1158a06342ff860107e212ac3688a7d0e651b4627985ab0c8a25f20c6c7530ebe1ac43638c26817b11c4405865d0fd602f40c688248cbb12f432e418d85b211c40c6833100ee21c407a8105023a1ba400b86fb00f61b4253ec1e509da1bce59b89c480c7018c424848b14050e061c2822e80c700e423880630f56235440988f511e60c44246848b117e238421483a90a8a12c45788b630fe629f401282d10c021bcc39f875901c2035434e8381137929f64098471017a29f44164b6381be1bca53ec471031a21c407a8a110dd125fe15f828e90e30b642898a7d0609047e5088466817b0b6415981df17ba294c19b8305060603d4104811f0dd1018e05e848d08e20bb408783110916202446e88df11821e5c44d88b5099a0ea42a28a2716821fa42d585ad00a2208c11484a300c60094545876d0d8e1a8c35a887080c70b6403b806284531334300895b15e21d740ce81af12be25a420a84e280a3133415981df121a0d24028846708de174c218810305c6193c47e8759167101460ef87030df61a8c3428915126608fc0288b38823f25fc11c40bd88760edc24681cd023e02f41d988bc823f10ec01283b3023d07361d988f0817b0b642388429062210ec1d4854514e22d0438186fb0dfe10242d585ad0d8e240433a8c11076602f453c88a90f4e16ec415862309e2073453a88ed04521104410855f0bae2d8a5eec6bd0d82081c50386e9047203d410485129437122c3f4497391f6240450d490d856625ca335c2d9064e0c0c151c2a317b908a626682d908e20634335822906060c1c19b80f5121930be14f84e509c605dc04fc09f036130b630585ab0e66))) (q (ReplayFast.packedGroup 6 0x69c4b986bf0e160db41b3895105720ac40c189d105a22ef2072c311102623cc47480e5075e03ac25888f481d711cc2148317019e03ac22187290dee1a8c490887b00ae1aec416431788e604c407a8317117e10a4190870b120211041bf856b07990c8609a819309d2104c2b583ce862f0ea43748381061b2c34477428387521504087842908ea0e1423683c103ba07b436986d5040e24043748467088a060405c8464834b15b44c94197861a0412028c039110a0142082c56d12b9040e2b6810281631f5c5138846811702c44674047808a011c044808b1776144c1ae40e5820a0394098418d83f2158c2db809b0de201841d14051862200e409183110072244c02840b58fd612f410d898081070b44379405180a2239445b805110161514473884111121e6c44f88c5062200e42fb855f11c607945f084ed08da209404187eb04361c84396875f02962f544c584ad01a62de42c8820d0dc61a64574875481072364276884103ca1e743cd889f118a043c0a7805d10e60b440c689c5064218045bc86990b221304217863080a30c4401c8051110621f43c387fd1066223c05a895d0a7e154c2af8beb111a222c44081e509da133423c8b41075216ac2d68107032e219404187dd0c761d4c071c2070f0a11a2041c2d10876043c0a780ed01061db43b286a30e32245432282e917aa2efc218864b01c5020e23c84cd069e069425184a7096a117422b896906fe109c20c8082834b18044ac8c2e832f0c444ae8553111a14fc4478beb11022d042d68479099a1e243c3888305da0c5c02e87dd0c76017c3a981a5032e253c1aa860e80bb0c445f5895d0abe03b4602848900b9041e4478b0710350176188874d050606dc02e8134816b26b4028c3110072041c4ae853f0aa6157c5f585c50b86014440287ff0eee1fdc408880f101a200c26684ed08f22d041d48a270b5616b411487d30946129c25a80ed08ae1b8c21384670df61c643228bd50f7d0146188895d0a7e0144422877b106a20ec4238843107213b4266847916820ea458385ab0b5a205451387d701da02d422382290ed6128c3738457084e119a05ac77d01da301415584890e821d3402e807b016901460288025067e0b444d5876d0eca1b1c35186b5122a0c6449488ed11921e7c45185ff0af20742028c31112ba14fc16c84cd00a209140f283b704d612940d382a104e60cdc1818305041203d424f88bd0f1e22c44498276894b079426687f10fde1dcc3f287df0fc630a42768479168216ac2d682290946129c25a899b084e119c38186fb040e24fc36386850e321c243b38a79185a2a421dbc1e505b20cd41db81a704e60cdc18183050cd604142fc82c913a90ede3f887e3181a1f52122c8ed11921e7c45182770fd9014618882d9176a257429f843b029e03b4602805109120914155874d00ba24c2122c1e5099a0c4408783b7066e0c0c182820901ea129415982390cfe23ec38c891512660bac4c885d105a60b5445487a7048a22f2252c829103e127e4c5847907522cb21dbc4cd121a09cc38f83b6891317642fc894a80bb0b643a6805d157d0ede2668829103e26ac23c83a916dd02d60db80b480a303b4176810f11da23ac464879f114622e423c8b41075216ac2d680510452209c2518331113a2b8a139c3670d7a1afc4a788fb137e0b8a083c0390622048c1db80390622041c2fb421f867e087c4d541078ad6041a113c3b311d9041e01c83110abe041c01282270ef620d441d883f108620e421f8846844f0cfc24488db099a079454e86991389041e589855f020e211441f8843044e20e2083c55f162614fc18884890f2e226c46e88c111b622d446f8b41075216ac2d68c0d0452208c251810705fa1fa2083c31105b22ed402b833110e2127c082810704e61d2c15f809100f609642de828a891307341d988ed117a079423642778c761d7c10dc6c70d4609da000c1df056630940d78a130d0e00043af8b8d13220742000c0010d461a3410d82ea87ef077c4ca8a52854323c415083f6888f2a2c41842fd91be0bf41fbc75f0c750bf635186c711821e5c44d827685431a8c36387a3114a233413bc19504af2d7c16a8b94832b2bbc0ca8367176e0db2125c4b91771091e3c888f912d1090e1ca85610791089644e874c843f1b7c4e2421b803e095a0e8ca7915de18042ff84b5094e1ccc4b481af1849071e2b08488836b06bc1b681378142139a095c7910dc500ee15981df126608fc17582d305aa00ec5ec41218faa18ec415411d8572187a05ec2d903a1019e26f836680c728ec36640398072018c03388e911e62124186848b11c211c45d587f3017a047407580e513121ca205ec48d117e0ea424588e1061a11c405e80f502421ba437d86ff0e321b642b6812b11de13b42a083851316142c104824a8257041c08287ad061a086c39481fb0a6102f61868989091a22fc1d4848b11c21eb423883090b9e012c030872905ba0c1c104821f0486091c048813f019a17741fb88ef0a820e144c58b5d078101de36487350b61019e031830d00ce00e447280bd1312122c46c848d116e210403b80cf095224743f540778916019c46c80630072239405e848d116e01dc57f40bd891a22dc1d4848b11b21e74186847101ea041408381210dd21bfc36c856d0582269c126824f002e08240fd898b11c5) (q (ReplayFast.packedGroup 6 0xec5c686010bfe264425a84a70b16217437081c70a8a214a086c78101da0cc4155828308ae1164541887f04c20ddc192802d021a055c096428385560cc42f085d9086a10dc1bd832711660984005400190aa213c3bf88170002309447e81af0eb22fcc5c681d0845b027c076814f08760024013810f05060b3c11686bd0d7e243c47d81b705e622bc1058aad076f0b3c171890503c62fba116c2cf029e294c20687a711a20edc266802510f20d7c55a86cd06ca29e43b6820b045a06bc35186af0d6a0bac195808105e60c6418d80b90cca1a24216c13b07aa094a206c365164a0d9a1dbc3b705560cc452980ed029e10ec3d484cd081a115c22c84c509861d84153835506ee306c45e8479165e1f12206c7a905560cc407685e10bb210d421b837b116601ec0058261064e0cb4055875085071dfc427885510c226ac266876d0eca2434363891506ca29e457786010bfe0ae425184b5094e2fcc22b845d0e66217421a85730735000642a884f0efe205c527893300020a0c17543cf8b360a321dbca5306ca0d9c592882a853b15944db4129834e12e448d409f825220cc0948887111e12c4013884d053a0d441a987871106043c167863f099a11cc214809f0e12081c4a7863114e2182c2758523111a154c54b43a5911e206c1d1c5370c010a7609488870012223c25884cd08e610a44d581630eca1dac44089010dce257c2b583a2844f2d9c3b84129804e04a440488110fee12c43fc83450c021d4c3af8759121e253c36386a30d3a22bc307860d06ce29e4511829d035e137c0e18227114e03844e7422781aa2992094c227068a04a41d2860f0c1a20fc26588df1182226c1a2887510d61d7c2ff86010aea12d426e86c90c5e1cd410785ae874b0d143b6886b107d04a626681288747138c2208a7108261c42094c22707020d14094884686bf0d7c2064381868a21ac3b6860e86bf1aa4546435d880a102453889410c210d56170814517b6004a190c1490015089e0138859099a11cc0138227105e2184258834706922154427877f0c02256c3ac81af0d3a2a4c5098bc503ae078c5f487bf11420c462168946844f2184094c4b10c1e2ee43b240e581021a5415d407181be1a941b340098916039423880270252216c44488d90fd60d142468c150852210445b880b10b6236406f890500e21a64471890f001228d4472412981ca11c401382270fba123460a84cd1066220444387fd109a308406f81290dee0ea4351888d14420024445422781ca11c4013848d03760b0c1a2822685872e7c43042278c9a2c1445a41bb88e21f6450d87f10fc60d140b141b7807a00fc16140e5891603920d8c14102cd065e1cd845a81cb009c072885b1016222446c8c150852239c420889f118a21d44728553037503962468471004e03943fe87f910120d1440181631021039660a848d029e11c4013810f01ca220c43e8787109a221c4408429099a223c25881630fb630bc0d8870b111a24040048441070a222a072cc15091a11c418880e5032e20fa072c34501ca20e40b1884681cb13341a282cf07660c5c45488d1117a06dc4788009044e154c07240098a9a002218bcb6713b10c4642c830d8766218204fc4e5013e138a13fca5d14a506260c4835e83770b3c1a2869b10d613ac33841b186a20d4c26682130752151453886ff040e19d436c8709182214bc0d88acd0b562c820dbc3a9146a1ab45384197868a21ac3b689aa82c7133425887db135503962a384f10d4e1d943b180e50c21002627b82a90a7200240e589ba826f027409b4155828a03340b185d904fd03962d482090a7501de2ec80cc80bb0d1419f884a804f03940cb802680a30e9401b845880731aac509402781ca0c444ae855300a221240728311102601745f5805111221fcc47481a711e60394188895d0a7e00e446a88ad0f5622fc23c83a90abe23bc47a84ed03ca12e40aa80cf036e012c0138a09025e0ae415880f500ee1a640dc82070b221634264846e82ab07944cb8a9505d62ee415c82b10d421a7c0dc86bf0c56241c2c8836717aa05520dbc1e5026204d45ce80f50376024c03b86990d3e06e41038b1b0c5216442c6846f15f2132203bc0d305c61d4c2e98ade80bb0c4401c891300a2204c42488f300720c4407281b70096257429f88e91122235445688bf08f20ea447a855f00ba23bc34c869f11fa13b40f282070e4618a43ac823f03720ff42948b790562164403b41b781ca014418881b717d622fa0dbc0e50072014447483a911ea0c444ae855f11de11e40768135036e1eb45ce8091052204c407a853f115a1eac02e86990d4206e410386db0b2216342378c1109910176424831112ba157c47781e50f5a271443d805d181a20b2141c2d305aa1922075c17f08dd0396028884900a200e447080e50aba23cc1888b6511de22b43d582ed01d6012c0348283117d03ae01c805101ca0c4411580eb0b9217da075c05111c200e4072855d11e60c445b288ef08da07540f581a51059039601c80e5062203aa072c0e500a22384424805100720c440258913062223cc45687ab05da22fc141830c81cb00e418880e501d729cc0288813007223841888ae111de23a446a88ad0f5622fc21f88f481cb014447088491026224418888e911aa1eac01c82ed01ca1fcc075847f122622fa075c4b301be) (ReplayFast.packedGroup 6 0x235445687ab11de03744168bb90d7e1a9c5918105021a1d7c3518a23120a01dc06f83390d021fca086c03b11d22244013886311ea238447780dd105a0b3c25881b711aa22b43d581050ebe1a8c511890501be1fcc070881306262d94246818c81c32c8c55d80e0820b23a447a8b8911c10386599886a81bb0b3c25888d5115a1eac06e881306262d9424688bf0852251c48c84b10c022c8c07087530ebe1d643ae890f0d461a744af8a23178e01dc0ed83410d6d03fe4848b0a81bb0b3c25883a2817324bc2c98bd6813f17642fd85f9032d01de0108771017201da04ec2b113b9023e2ad84ff013d01de1b283670ec6027414a82ca80e31b1c351836d04ae047201dc07100762104000803b004e216c444831311ce23643cd889f118a08ac087808f085201dc09188e4811f0b3c1a2879b113e2314115810f08e2123460a88b7085201dc472855b0d3613ac27b873f0ce219cc32388e3095612ec35186f50eb22de41c281210c4a288c08f8ab880ef0b3c31f83450da2023c34c86bd0ea6288c48280770bfe180401080d5095612ec0f789bd038619c435788ae811f0b3c1a2890f129e18c429288ae80ef0d141b381b302e605dc4a282f280e73024497403b807601c6000806986260412030c4e916e20284047832b0c721994319813d02a2054c06e83eb04e201ca01dc061107e0184443802710b20d1446f889b0f2e043c167812913561db435186af120a0b8c178803b05e501864ce89c707660184038800100d21234189802710c20d1423982270b7603d4098815b026501c64e3806102aa2c4c07f83b30b760094198821280c32674239806080cf1d4c3af894f0d8e019c30740618002018442384b1004e049c0aa8345062613342148163135625bc3b28193120220e45128069047901860aa834500e20ecc0304071834e01c2030c8d10f4e22a40138001024e05541a283130fe203fc012822701ea0184415810d121e081c4a788af14e2183410483a70b52149c5be81cc80c31ea424d84c7026204bc03083690e920964170814500ee0cb20aac0270619049e2388127034e0b0c1a28071138d049e24681bb061a0ecc1a284710626211c07f82270426009407a849b098e0c240aa81a5098e049c030874905c205144d0415589361ea40fb874905c205140aa80cd0bb2232a109c82b11a21e9c4548345042604320fdc6c70d461ad40fd40ff868a0b3c18b84cd0852089c545835d155203fc3b683750d8e1a8c35a892101c207ea109c345169d043634c86bd120a2c8c06a810c824303841c489a50241082e2688bec83f71b3414989c4838f03841c48121126a11220dbc0d5062104b60d7836b014213a2090c0e1163d047e06a8afa821b1a6435e890514460d9407081db056e0abc48540d386262d92004c1fb001102ae26684731591027e10e8538801307cc3a2400180022104004843b00022224405802710b60d143cd889f118a239c43a838110d61d7c3b685ff0c0218342ba83f109261b8c26087fb04ad002600080271082236447388891016216c1a2889f118a21ac43a82cf0ebe1db413f85ff0c0218342ba83f109561854398859715ee304a000c009004e027c000884d0ffa223c0558833059e034c086845709460e9408f888b03ca189a08fc4590a9a13dc1ca85a1140a0eb45a6410d804e213441980d3111e0b3c28f887d084e1334086888b03ca047c4a7863109de048425a84a7181d0486313888e823f1a645a2410d886e10d43c4854d038e11341cd83a10cee16645c781cb140902ae00080ab1065041e3b587690dce1b6408640ab80021ff4013884d111a084c04f8009059e02ac069845906fe048408340d3911e03b406984b90fb9041e44584cd111e115c22c84a3072a220423c854507521804523811e81a7033c4f440ab911e009c42682cf111a04b41a588650156222c105855f01da113c3ee8b9b097206da055c34b10ca0cdc213888f059e1e243c3887d110607942a184ed0156041c34c87530506034c3ee420b886e10d42ec85dd111a1e242af81c7089a0e841ca839b0cee22042cc82630a8a2b4c5a041c788ba2e6c25181b78b420e92096c9ab128a28d2090c1e50a8613b42858717121e1c8c05582f508c629ba086c4790a8a0ea457a40ab89da18c2000c02700021fe41a28811015604a43e940ab804e00043fc8345013e10ec087814f13561db435186af0eee1ffc3fb82cf05c60bcc45789050077070c07f84b68003000401d8027105e0d1442381290fad00ee0008027105e0d145a880090002009c04f882f068a211c0a78a530076009455a836514f20ae416b83450ef620ec22384cd14261db41af86610d0e1abc35a820b13460c6418d80ff085900ee40a89ab0eca245415583310efa03b401d845708b2128c26284c30d9e17f42fc82610b160d541bb807b006e0a3201dc2ab066203b42f085d9086a10dc141837b116601ec0058261065a02ac18f82850b1600dc31e85fc8003009c000803b068a009c000803b059e027c21d810f021a1af435f890f11f624540db82f3115e2d141058a3512660b8c1228121155a07541db880705410436563840d0fe100ee3bf884f10aa218413b87d88003027c21d8009004e043c0a780ed045a0cdc1a2833f06920d1c02e884f10c21334086881700021af435f86c1129e23ec48a8a070c16))))) (q (q (q (ReplayFast.packedGroup 6 0xc1407a81a50096028c3f480d70c76261c08a40a385b22904198809b17fe1d5a04bc1d5068a216419f8025066e237c11582fd17f2077c3f488db1046157c19885a1140a145c2eb80ab008b011405e402f8f8e236446f80b5068a216419f802505b20d1c1a483371182226c3cb80a310120c3c5e7830501ea025c47e86c10eb22e2c31d85ff0c020ab43f4858b094612d425380e71046036c198802f018e03ca073cb8d07f5036e46087971046039419880931366050418040978f8e23640d688c111361e5c43682e31526174c23b84cd08d61c0c103862d0e12025c08c40a391be230444d879705fa2fe403a869911fa253c36087590bfe07442ba8aaa80eb06b443682eb0c6e2a4c06c86e50572014c35e86bf0d86258c4a789150c022ce425a8b8d0aea01d430584db0145030647e875917e502d6460889b0f2e249c58786bd0d7e132c4a788fb122a18342ff86010aea0fc431286e310da03040ed81e9016a1882060c0710dc61ccc0ee81ed03de02d63df80d1168d01c60f281df0e6500ee08680db0076231444f879b11ce01c419b8345067e0d241a3885b004a0b6407381d5016a202c187830501ea048441281eb03b607a44718b6508e2206425d81050cae045c0d480c110cd041648a8b8d0209048616c830f060a03d406d81a50096047c3f58a85097a04545dc8656823f0b641988a4101362ffc4c640b583aa1e743cd889f118a07940ef88e3104a157c2d085170bae02ac05a40e7868a216c19f802505b20cdc06d86f90d4223f44f286c1018206a43728997101602641878acf0229030647e87590c0212f43f584ab0bfe0fc42c586a10dea1a6419f8025068e0d2419b879b113e231406d8a9315ce2e345bc8577104a238c02b83310abe10a44bc863106fe1efc28a80190bae2c7400b40718f3a1e6c44f88c501b60304038880b0ada047c55886f914b6241401281d50ba2216c0738825058a0354472812106ce0d940d4819901ca2eb43b28769122a1b642ff8b970b1614140558b6911c5048635e86bf129e24545dc860d0bfe12ac25d85ab0e6607b408240e781b6047c482885b061e296c16986f90f36227c46281eb01ce07a44718b6508e2206425584bb0dc62e343a9875f129e1b1c316860f0c1a0d9c1b28ab3053206a4433411f8d3223f44a786c10eb218341b383650bfe180414c81a903320fc42ba84ab15cd01c6060879d0f36227c46280db07ee01c44128ab10df2241401281d503ca216c471811d8abe168428b85d7015503063f58a85097a246a055c74d058e190a038c69911fa253c36087590c1a0d9c57786e50bfe18040cc8a1307e215d425586c8807704345c38481035a28f4553802516a60cdc1a2886105b200ec408830f060a03d44fb8655040e030201dcb87007602ac3f8403b970e036c0d68a9510560d1c1a48337154e009446887a711521204198807105722a4c3118125023a0d8c172804d00b208d434c86a10dea257c08f8635007610f43cc8a74823f120426689790f220e32038c337035a2a9c0128b87068a218452182d900e207540f288ed1042157c28b85d714920ca41cf832080e32e1c1a28861035a2a9c012848101b6047c0498a6700a61d3432b865b0bae0a9c47d890100e218a42d1807d05ce128c11f85d30a7e27ac1bf8515136215ea08fcb87068a21841a38349066e06b4553802511a21e9c2408a930e02047c08ec7a71152036c2e9811d0f7e23b44108019009a157c524811b0bae195c0c58514823f0b640d68aa70902036c17386990d421a7c10389e50dea18a44fb8ba5023603d4026830b041208e408f854313ea29c208fc2d901ea0c2c104894f14261a1c1f6854909ea072426682550afa182a08ec0db0ba61efc0268389023627f44f5410d805a1f241d987ce820b23ec5dc82e509562b2a03bc90500ee288a07fc0fd044d039e52d8c0b0df103862b8841081ab156c110824881a70b440fd40af89f2145a038c8fb143901a64fc816d00f61d1a01dc481035a2522016c03b1092009e013803b10c6224406a80691026122c47488d5115a1eac16780af0ebe1b1c351886b16462414069833706820ce4067882d10f600b43f981a700e100b624587ad05060aac198845908ae0fd4261887f05021ca413083a1005a0c944778157168a04d41898812815f00ec06a88f5004e218c44888e901c2180425c80af0fe50386167848b11aa22b43d58b8d0c0212d425380df0d7e23ec069c92f126623bc069881281bf2c8c07f40af807620b447a802710c6224416780d5091623a446a88ad029e03b45cc84a3096a129c073845701be1af435f890f0d6223ec51181d5015e21ec19c877102f217fa057c7ad05560cc41418bdf0e520624057807b1801037e076848b08ae109c1678b2301be21ec19c83650bfe01a4409809d10d615dc33840df8f5a0aac14183d917bd035601d8849007623d447088e90962246406a40dd8aca147428b839915b1035601d88e111d2037423f8471004e218c44888f511aa22b43d580df0ebe1a8c511890501aa038440985c9062617da06fcb8911d1037601d88f511c223a42588891004e218c06e8919059e12c40e381b711aa22b43d58b2317121d4c3af875d121e1a8c4af8a23120a077403b861b0682187c0d78b7106d9027615c809c81bb009c01d8863112223d447088e90962) (q (ReplayFast.packedGroup 6 0x189c2c68495098107362a383830b2208da0e4c01f107e211c41c884100b6120c25881ad0fcd06d61a280fd036506be2c98afc833b164c25f418f89f2300a082c2b9020904fe27b854b140a14541e5812d806e0dda080c6090a51034e5bb860c80ef0cdc19f830305b220c200fc01f00d3275c0164067868a073c5a2818f0d321d7c3b6890f16f204fc0a9404983f620fa00fc049003e01a403387c880d322143d840498f9e1ed40e7805b0f8e1f2426684870f820eb4238801f0f621f0c3de876f144e1ebc033830f0092011c50b87cb03fe159c2b488d30f9a1d1c1d480b7086e0b7408481a700d21ee45e78145012225c404980f508de1c0c37d893f0d8e24543b38a790c020a7c5c2860a80d313340e7833f1516087c54e876d0d32034c010892080cf1ed40e787c30f7a1dbc3db8345044e26ac080876d0d8e1a8c35780768093073c02d87c70f92133424383ad08e20c3c03387cd0ab60124110876d16fa14e40bc86a30b52177c0ea89430ba60b8a033c30f00b61f1c3e484cd090e1f0423887c30f7a1dbc1d4854101c62d0435e87090ea616b453c81b517e5007e3e781af04561ed40e7805b0f8e1f0c3de876f03920c543e482770f5e019c09687c10ab2007c27b89b7072616e42cc8b7315da14d421a84c303fe0f1200fc7c9099a147c3b787bd0f8609dc3d7822b0f9628fc10f87b905b2007c3d9823d00ae13f4116827303fe2dcc11c819309860d64034401f84560acc4c88c07183e1d7c00f86c7039904b63b787bd0f861f2413b87af039e016c3e383b1025a153427b819d098a130c5b985b3075a14d20cec54d039e016c3e383ad09ee0f2c29a81ff0b66115c22e8435073504b60e7805b033a1f1a033c76f0f7a1f0c3e482770f5e073c02d87c700ce04b43e08565041613142618b7309f216644db420b82ae0ebc2df8242825b073c02d87c700ce140c3e687c9025a15140e787c30f7a1dbc2668b41153a16ac35e875303a104b63e487c30f7a1dbc051c479038d019e3e6876f0f7a1f0c3e482770f5e08ac0e787cb147e150c276820f0f66067411e82470946131426186270c022dcc30187530ebe1d7403385730b22253c363895f025a082c5d680a2848f266c21380830f7226ac02b8b9303fe225a11ec337067e1ee416c822d0471011619885d9008a0a0a0e4c7b5035e1f0c3de81c90f6e21d409187cc83931ed40d781cf00b61f1c2fb89130f82157c0ce41af8bea06ba0e3c3470a8a0ea45a081c90b5612d40e3419d8f921dbc3de87c304ee1ebc266822b039e1f2c51f8c0d043e1ecc3dc82d9045a067411cc2d9066229045ff8b72845b015c0ff83310b46131403e80c702d605b43a38141073a2f4c0de41ff81d203bc3a341c987522d040d385ab0c8230445008aba835f1f3c3da81cf0f92133423887c30f7a1dbc0e481af0c1e1db43b586c70d461b9c55d8a7915de187c32785db16ea11ac2e9843117d20b8a0d7c7b5035e073c02d87c70f9213340e487b70abe1dbc3de87c304ee1ebc24387c1075a11c41158337067e1ee416c822d06061ecc10482b303be08e43e684f7002214d42dc8a050a2a0e840ff42398a8a0ea411c80e30cf906be3e7822b147e073c02d87c70f921f2c10f87b9099a121c3e087c30f7a1dbc13b81c90f5e1edc60687b3045a067619b860f04e61db43b281af033a1b1c48a8c1c845b0cc416c8bff060a29040658b73098a01f44d98169030e2a1a086c0c7098a130c08642298566097210ec3f10ccd084e2a184ed0a161c74300420f8a862daa0fdc9d700b5071e23c81c6839b073c39d40e7855e039a034c05700d1010e1878042839317a41c0419788f6065a030c29700c1071e2f3822881472b9405141bb957a091a0bbc177106d06de2e683b8836711ec52f41b18bde2852034c33100d1069e2538af08077154401d4083839e020a0d1c1cf0c5d065e07d8a80831f073c43541078bd6041a0c6c3750d95062e2f5849e83130cc44fc418180ae2f7a0bcc5571795004616d801082ef17bc200410985ba04220b9c2d91371058e2f5898a821b0cc4086415b8a9624920abc565125505562a588c282a7073c3b8415185aa0b92082c1a306d901a60d88068811b0ea4103808d0209036e0cc80da827f2d1434c890f115e083c1a28c130c1e183415c818114b104f61b38365033206a407241358ea61d7c4a786c70c1e1b9457784d70c3d04a620381288267189c30085d10eb21c6c2854131880a10242038a76825f066456e412987022152093c2a717fa2b42090c1a90dca014c3608659140e2a7c08a410d86aa17e40094109821204fc06641058e4613b45368a1f0c6103ce27685431511016e21d802f00b6210206ec6b3122a0c6413685fe81b706a450940c7828a26cc5e080cd00fa176421c8354816b257c55e405b887600bc01687b50063211c2588b81108e1334519401b8036016a015c031005605ac0b68423030a06f2017c02d005e1eec4448887090209e444740a38c4629a437783e2812f1334273403b89ee01940c7402f805a00ec3e388d90f2e226c46088df035a02d419b8345067e0d241a38859004a0b6401781d5012e20241878bcf008e0c1407a80a3104607ac0ed81e911b62d9423880c71526219c30d86a101a22a8a063c02505b20c1404982b70602258c084858b01ba123a051c2d9061e) (ReplayFast.packedGroup 6 0x4f2021c01f039e11f405a8337067e009416c81d9008502d655788c50ed606b405a404385b20d1c1a48337039e010c09481ad099a01044ad84b5094e02360468b790b1a1d7c3ae89630d46257c09b88668087073c27683a90a82010c0d684cd034e2d044ad85ab096a0104046c6e30c821efc30d805501a228c2021c3371016209418781a5023e012c54287eb01ae030201ec01f007a010c01f889e8087097423e81310876043c01f880b0fd60c3c2b68a1705260234472822102f22df429c85a90b6a010c2ee85df17e2001c0848303032608140c48b7a811b00fc3cd825d09da0ea42a0808d033a08b44128237058a1a6435e86d3022621b41b383c30dda06a420e403d803e11f409881cf066e0cfc01282d9007a07663ff889f18560c3c37f830314161b641048163114904c60e78aaf02621db42e98b18807b0b6419b847d039e00f409481ad099a010402780808253202c472830f1415013e0d48869099a10644c7403d809e1e6c266803c809f1504276819d066e0b6423e843b021e04044058825009e0c3c382894d011a0c143f584a301960cc414989b2820315041d481cf035a21a42668b41034e1c2c3c884e70b56106432040c1839e046c51886550ba6081c391810108cd02061a38349039e2a4c040886d0e721a6447e894f0eb217fc5bc85910b5e1cdc305404f8a8213b40ce83470692013c02a80e51526305c436820b043206e2001c077039e072400f80c10252000c451806790ba2fec01f81768007073c094843b00ce01640ec800304f300fc0bb885a807f073c11e400380b2079423e894d03b207340e78129068a00fc3bf885b0a3e01d400184a704e1019e0e7812911261e3c0338852818301dc00f81cf01821e7c45188c9117211f447181ad04ee028c2668b0f12b60d241a384b5094e09c403a81e303ae219c55d841912c109c626681cf0d3223f44a7875904732aac60785750bfd07fe1d4854503ae078c23e8059039e0d9c48186bd0d7e1b0407d894f11f6245436b860d0c1e2eb443385ff078616ac269841700e106561b3827317e2282435f84d70b5a0ae447d886d0c3d031e32c87bf0d820652060c3ad00ee007c0e781c903ca031c45888930f1e22dc43484cd04ee1afc58786e515de29e406040c7803e09e45a98279003e01640f2847d129a0734176843b021e1e6c44f88c504e207fc0fd80030aa60f2c06380250106271427584ef0d3213042498a96818f1fac149879b05da227c00184a3181a20943ce8547039a0b6411c8331018e0d6c1ac8017012201ec049816d03260a32149c0e901de005a146c1e506ce282413986bf05621cdc48a8b7884f3007c02c81e508fa25342a381cd039e10ec19b833f06920d1c012803f0a3e08e40d68a09057213344ad84a704f2010412a808106e20dcc1e987390b5e29da020cac314fe010213cc403080a079a12ac1e5039e09e4320423985b2151c60681e505da08ac3cd889f0f3a20943f5800314820cc402b84a317fe263403e85a302d305a4101803704720ffc2ec84210e9905a62d1807d066202ac1478a0f06460ab40b48193141108e610180370b9500fe02c81e508fa25342a381cf04e206b4266895b094e00fc12a8239119900fe1b8836f007e229212ac54703ca01640d68a0905720d1c1a481cd039e09543d1896904f301d42c681b884ab133401e82548183030403a427188fa1e6c44f88c503fe2392136cc1704360ae43af84ad0c8109760cf80d7153101de03b884684b30acc504407780ee210a12bcb6712822d6212ac05908f613340d685e70a860ea45a085ab0b5a079c20a841900de19044b480fb036501be1fe84a700dd079e273870f078500d622a803501d20dda03bc07703cd091e270880b0ff213345ab41e7803e06d6417884102430d145a940779072048400f81b5108a275c42087f7099a0c3c1108077161d06d600f85e50a8211f411c877b106a21043fb83a9099a2d040d6830f034e256c0718b0f0b5612d435e87090c8204dc5c541219072007c0908059105e06d442041d9909e06d444f41c7973e227a090c1c70392091c41a801f08fa179c1d6854700b220ec3be87d7108a09540ea81e103ce076440a855313961b3c42081ad099a2c3c19b833f068e009416c833117fe298c2d1807d141e279c0558323055a05ac51b80cf02422c5212ac83b0ef611f42f3854700b221040d684cd14122c3c4ad82b105720d2425a84a717e619043ac858d09de2252123c01f029e11f4117c841099a02c20e3c839003e150c2f2847d047221041d484cd161e00f40e3836f007f08bc615403d807a00fc0c540a38bca028c11ec4cd161d08e62048b41118908de2f282070e46089c29485ab098108b61c1859107d20ef2113c493085e119a0e4c1c9005f073c01742198b2207ea046c1cf0c4e18042e9808d0ea5044e1d4854109da073c025804f00aa093410481630e5a1c9439587270d461c6448a86e70ece0bac171850916f22eb408982d30b221352033c87500cd083e2d18ad48007151c0f286270266180416982d5070e1d7c00186c70d0a19ec57782188417073c43687bf166d07fe0f281cd00b225340fd82bd0b1a073c1d481ff0982124c2338703127e1b1c35187670dca21b4549860e83ff151c0f28133039e189c30082d305aa1d4c5b0820709a6119a0fdc5d30f4a))) (q (ReplayFast.packedGroup 6 0x10642d485ab0abe0b6458781ad066e190424883fd0cde1c0c2e3862d0d0a0ab456d40238006007c0468023007a009401d833f020e138405a80b3008f00fc073403b867e00f42b3810f061e104401d8a1708e2254c05a8047124e1af4043817c808f043c19f856704561e6c420808701fe2adc36683650fd606a415688d3002e02dc023882501ca168408085b7052213645d8806c808f021c36681a9067e0d9455b80ff05a21e6c06e82af0eca036c307866109a604ec4c281e903b6226201ec047020e138405a80c701ce00fc0d683ad0ace08ac21d8503068a0d241a38853109e1dfc2668b9f12b61f6425188d3007a217c27b808f0a6a1d142d9843705c203a40a280cd02622eba01ec1ad099a256c25384b50752044c2d5803d1555039e090882e81a7133412b89aa818f041c27080b50167227c42d884101470d140bb40478ace0c3c20882ef08e215a44a980a3047a043c50b8bcf008e0b6419b830501ea02cc2eb84f909b2034a059c9cd1792254c2fc85fb073614542c5859f0bfe004c3a984cd0e7a17b438340a3821e159c2088471061e285c5e7804705b2210405185d70bba13e426c80d3066e0d6c1608091018e1fac4698293002e051406682ff0a6602cc28885c6818f067c06b825d06ce075406340d385b20c1418180cb06520cbc164827b03f216842db85a50b8e02b421240a3939a005c21b85e30bf217ec1cd898d00df167c28a4023811a000c00f8023004a008c037408781fe0b440e786bd155a039a037c107010d008e01183ad00de153427b8535169a16e4502406f820e043c03781b701a6041c087806f027a06da037c10709c202d41a28349068e1fe4429884f0efe216c42f8059035a01ba011c43b075a041c0c980230fee028c08f419385b2153427b85350b7216cc4cc8189873605a62fd893c8047041c21d80230146034a083c47d08f622da011c953108206b423d80b502d213344d58835107221143b6876b00b20ea42a281070c5a1b6c0d983c1182208441068af300462c520b4c347069221040d68953016a133402088351072211402c806e810f0cfc043811f0fed021e19f83ad02d2153427b85350b5206240e780b50c1a1db436386a3124e2bbc1b38921138a1e6c44f8087025d062619f8841124e1af40bec94f088d05a619f8953047a0cfc06988408267153427b8535169a0aa428b851912ca0b7c099413d827a13344d5876d0ed61abc3738b59105d04f645b885b0a0e2392099c5810263178c094c5fb073501be26683a90a8a01bc0f38b41082a10645c1412780ce04ba08fc03f1015034e01f81cf016a1e6c44f88b711ca0ea42a2811f024e16b410880d2824f06a40cc8059025e18e437580670d4223f436d875907820f0c2ff83ef0839047e2a2805903fe0652051c3470692073c05a850301461ddc3ff88031016203c0d684cd0752256c0d384b5022616ac305803d8eda1d943b586c7122a257c5c58b8d0079044e3718969024a015420c84e70e2a1c3431686d717460e3c1df40a3839e044c05a8503023e06b4266804112b612d425380a3112622ec03b875f0eda17fc55585ab00e207444ba8074814706b4266895b094e12d40e7804100b2028c1b8836f1856229437f854514a9028e26681cf00ee028c3af876d0471047e0e780b50f36227c45b88e500ee01642a283a90dba1c0c396875f078217fc30083ef044e13042ba84f30a51044e0e780b5038e2e7c3cd88b710160164021410183f224b207fc19f01ae2a6a073c2d1067e073c35e86bf0d62253c47d89150636183c49085ff0c0205f424c80d104390236017808c818f1b0412786591549023600f883f00b6181c42040778d8e1a8c3728a9300cf21b45f480d10bb5010e0cf80d7129a28c408d81e3018d000e00f8077039e000c47688a90f4e019c40888e7035a010c012833f05a22a6c366806301ae034406c86bd03ba186c358894f0cc60c6c307834f099604ea021c8e711da023402188608183073c07f408d917a239c0e782d9061e13340468337161d02365058305060623c407a82090315019e03b800311da22f400f81c903ca239c0d6806300ce009201ac03508ad019e47381cf00ce21841a280fe80cf239c26688ed03ca06b4139805911da0794242894d035a151c19b82d90fe208ac3d4843b14120acc4158057066229045ff8761024e2f9403e8168809f264415b875f17ee187a00dc36f06ea04cc251899a800701dc00f80030036228c46480671172007c23e880d1192228c3cf81cf061e238c0d684cd007e256c19b833f06920d1c25a84a7004a0b64505830511d603d41d4846f0e061bec10386c7122a1c245c580e7007b04dc072401b80ee007c00d803d10a622dc021c345007d00f60e7847d016a010c01e82788087073c23e80b5068a0d241a3884f0efe216c0d684cd12b612d4253804303da07740464043809e0404040403d86e60dd442782cf0361006e00183ad00ee007c0e781c9007a200c45888930f1e22dc18781ad08f6133401f895b066e0cfc1a48347096a009416c8a0b060a22ec07a84ed003624544348bbf16f207b40ee87bf15d2191200dc1ad0d7e195c3858b8b0232045c09b801a807b007c0e7847d007a07540f581ed03ba02d4021803f0f36202c412830f0ada0b140bc824911ca08241d4854102c6034c39685ad0d8e) (q (ReplayFast.packedGroup 6 0x48443082d9099a06b413983370f4e22a44688003021e23c42a184ed00821fc403b8c1b133621fc3b08c230e9101061a38349099a11ec0d6894d182e086c02982310e2a1cb429585ab0375005e00f810f0006012400b8023890e15941ca8063075e0bbc2a78999062a16e42d085bf0aaa306200bc0030092121c00f810f002e0c5448940178092007c0148003002e008c40287770ffe202c3fb880d035a00fc06d847b099a0cdc01e802500be256c3fa82d909fa1f4c2518bff0e260e4420f820e8047012400180170a3e121c4eb805b003e010401188a31192238c3d081ad048a00fc06d847b099a0cdc097802512b61bf4015c0570055008e00f8045007e079412e879b113e231403a85ff16f218042c884c10926183c139876d0d8e1a8c011404583ca007c19b833f004a01140d681af08f6133404380b512b604bc251878b0fbe207400dc057003501160f2879b113e23143ce8075010200f43008093057206a441284a3132e305c06782250fd501060248003090e275c00f877d1082210c0d681af01b611ec2668815004a08bc587895b00ae0cdc015c4a300370a0c01a401780060124243801f0052043c00b88050eee1ffc3bc880b0fee20340d680db08f6133401f802500be256c19b803d0fa6128c3fa807700ae00d200bc0030092121c4eb805b003e00a4087856b00d6005c47187a1035a091406d847b099a00fc012895b066e01dc2518457006a033c02b8a95104d005e00f81e5003608a412e803f03ca0ebc001801f021e227c462879d11ca01d441287eb057a150c27686010b1616440fd84a30106266c01285d9086e015c05582930056005a00dc1e5003e043c19b833f004a01140d6847b099a021c05a804112b6128c25a84a701ce01dc22b80cf183e21bc15c82350036095203bc5d9086e02f40b9810a808b0cdc0f2879b113e23144728075007a0af42a184ed16f218044128591094609b44cd80450fd501ae4eb801f0efa210442181ad035e036c23d84cd102a009458780b112b6015c19b84a3008a00d2018c0e1090e0122014c003003e00a42b8806b11ce00c42438411016501ae00180290ae201242438411003e0ec4270806b036a03fc02187530ebe1d740d6894f0d8e257c557836706da29e41a283470efe11ec26684e70f2204dc506406b800600a42b88049090e1044270801f036a010c0d6812708f61334090803f016a010402f884f007a1f6440b833100b9010e44f88c50146216a014c0430052239c0188003072a121c2b2801f021e036c090802510c20b6403183af09ee26641c9866f054e24f2018c01f0062237a014c0490086000c00f810f00d6073c07f87530ebe253c36386a3155e01d40d689270d9a0cdc1a280250052091c3bf884f00ed00a61ca84870aca0b6403183af02aa13dc4cc8029066a16642dc815f02b229ac3c682c9065d01d60e78753129e2abc3af86a310161e6c44f8077022501ae00180490086007c0878395090e159403183af02aa13dc4cc8335072616643678a63086a23da031c39504860f3421185bf00d62cd452b403180b6073c01840438006012424380dd00ea239c408856b11da007c0d681e500c600943d388a911a2000c1d8847b099a09cc1a48347011a047c41583310fe2010c098c21b00a61c543c9411f899a2a5461280cf0d7a1afc36288fb12be0b8c27285d3094626a454b408d91da079403180250f4e22a44688003003e0ebc47884ed0a86047c41583310fe2010c10d804b0e42023208fc1e5184a00ec35f804b0e32023653d83cc80eb01d406e40878c76035c50c4075803e021c03a88050eee1ffc406811f01b611ec01e8025173e1fd419887d280eb007c04381ad039e02343cf88a31192091413b80db007e009419886fd104e01d44ba8c24811b007c0d681cf03ca018c012847b099a02d45cf804112b612d4253808d007d04be23d81ad099a256c25384b5039e01045cf827100e902360f281af01ce0cc440e808c81cf07943ef808d90d2095435f8aba810f007c405879b113e231447181e501ce023412e88250fd60cc401282d1018e021c313869911fa1b945778ab70d621d6418d85ff16f2125c2c88ae681cf0794462889f0f36007c19f803d00ee0094412875f066217fc5bc80e70fd50376423801f10861fdc42081af003e036c23d8025173e0372093cbfb047901260178048806320fc0188840822f033c482411380ce04d207fc5ff0c02162c251815681cf164413640dd8fae0cc440a40db867e24ec54540c783ca2712060c0d710dd010e4a681e50f3e228c4648042811b294c13f890d07ee1afc16982d509a6036448a86210bfe16542c78624809f17e43f0403d868e0d244c881eb0ebe013c36386a306da21b4097403b83c20962011caef024d000e00f80030046239c01d803d11ce0234059c861068a0304423408d935e239c26683ad117a1e9c45488d1061e15a416c88f1108e2c3c1d484cd090a06b419b8303060a082407a846f0e061bfc103862d0db21c2408c81171746139c02a80d107762a4c29684f50c3500ee0118811003e008c4738003007600f60128879067e24ea01dc9af00b6237c47383ad117a016424281ad007623c42a684f70a7208240c98861068a03f44b5403b899a26bc45e8059090a06b43d388a911a20ea42a2850703ce2d044308413082a) (ReplayFast.packedGroup 6 0x223c4448833005e002442682cf00e6005c445402d924624ba00bc55f002e121c07f839502ce1d7c22c86a3022d005e07e82cf039e1e1c441887d11020eb400b888d09ee14d429c85a904122aac4a282f4802f073c069835106a603f423d84cd059e0ea42378703127e1a8c357876700920bd4555852107cd00264488833005e0444444888f039e1eec016881b0f0e220c43e82d9025203cc19a8009099a005c44083ad017a222c087888d0752069c09385dd09f613e43a180e9028a02bc06685f501ea11bc38186fb040e24fc351862d122a1c243b3860102be2e3404b89ab053e12d402e896901b200aa094c11108f61eea079c891005e044444487bb005a206c4478129002f121c07087fd03be15ac26681351116164c4c880170ea61d7c3ac837f0d461c6c17182eb01e6174c067888d16222a5a09ac48701c20b64011839502a60eba094c1110f7600b416c8891111200bc40d888f11020eb426680bd1116043c44683a9024e175c27d8bd10fba00243a1814502b20cb2093c55f05b2049c0a68514824f0b641d081290bc624f42138437073629dc3a1859904c616a4522410f8abe0b640a984f71396062205ec593132207ac3a9875f0eb2253c351871b13560b8c0a583370ba2223409e80db0ff900b6016833310ca206c448888f11121e1c441887d017a1ff42158833039e077c4ef82d10c4e1a6434f88fd096a129c358894f0c521d641a78175024e2e344b482b501fe014c11f88810a8a041e2668c0e812f06ac5f58881090a106404b40bd86c20c3c0878beb020e20cc1878beb110215b450b885705de04bc3ee81350e860b740748177066e0c1405e80f5019622344d983a9094628440b4417785a226ac3b687650d461ad448a82e3063209bc2ff402d90ca2244444802d0f7605ce581884c825317e4094402d8a7a00b20b4c4cd08dd03c630284b50dc5005e2c989910ebe1d64351871b002e0b8a076c057026203bc3a1403d8006238401e87d0806720cc07680f0800320cc0b4888b039e00cc0ea81730402080c5d0889101da000407840ed911e070413587fd019e1e1c441887d029e03b402b87bb10ca0ba434c88fd0d62253c3ac88890c022de40df83f1017f073c1688175069e129c30e83d70c4a199434482530c460c7402981ab027602fc1e34175869a0c6414d860c82e720cc0e7802d111205a444587bb106607540b980e90fba021c4474173906600cc06781d50e8607c440d888f0b2628e20b4c8330066033c0ea816903e61d0c07487dd05d623f43ac888f0c7622220b4c88f1066073c06781d505d623f43ac8169110200b43fe87bb1112033c41981d505d61a844f281cf00661e1c441887d090a2bcc4f78a6703361f74074874303ea206c44888fd0eb21a644a785ff0c022e341f884a709ba27c20b4c88f0abe20f40b3c3950bba10d45cd83930b3229820acc5d709f2099c13282a50651044642b802c801303bc44780090ebe26442ff86011116162c251855f07422e6c22d4009826a1ff40ef80ef0032073c3c3888310fa1a8c499805d05d6174c0af87530eba0564103895f1102121c1cb845d09460024266847b022211aa0afcb8d1671056602c848503be1a8c49982d30ba20b34342862d0032073c3c3888310fa1d4c3ac894f0e3604f444583a102a622342a2823b047e084415a8867023e2e9a0a9c55f09ee26640a6c5990b3e05a4530413d8a8e2c2209ac1cf0ada234c4458593132207ac3a9875f0eb2081c351871b125e288c2e885d3109a0674286830f08222fac2388881099a0ed4233413181d202ca097c1cf1122222425c863b005a1d743dd895f03420022093c88b111e264440d4121830a0532085c18702150226044810906ed047e0ba8582822716142f1410d86862b5a073c05d03d221b206ec44b1735036e187855b017b088450585df0a7102d607e80a2813707dc03d85a7013602c42cd800a81670cc4170810c8163130c5f140af88b22cec22b40ab8b3a02ba053c1f911a60df420d40a38672011a046c96d1209020616883670d7a1afc35888fb122a0c6418d8921138a18042ff81c50af202ec24b80d903dd01de2b781f9072a1bc203ac3a100d901be06b890480d70e6c03740638c02248c490405d8f7e017202fc1eb1445017617280d1003d016e2c981eb0295012651181db144607a4433402980522412023c3671222054a022c1ed1721010e0b580a702cd010648f85fe807b000c01e88f4807f0a3c142859b04d100f600183ab109100c61288a4a805705d40e9402981fa25b200fc61b0f7e076c17140178ba21432004c47b1291000e00f8029000600f40184003807e000c0248017090e00a400f8861006200ac0d6847b099a0e542a7895b0012128c428403f8006012424383af0052007c00b8571006206b401e8861005611ec266839501fe0f243ae8413158100f61a280468063239c02188408057216c4308781105e21543bf884f10ba06b423d84cd007e00f45cf895b066e017440b802b0fb100a60018031002d008e243856500c5006e0f282ea802f005c4738811108e007c08780030092008c47681e5043e0094266847b035a1e9c45488d10f52121c4eb805b005204841398861066e0d241a380410ab2047c4158a43008a1fc43b0801a808b007c0d68003076204c44a640419022079410f8025003e)))) (q (q (ReplayFast.packedGroup 6 0xcc402b81310302025c0de807b028205aa045c08b0e6503060f280c0809f158c2cc84f9009e063c28a843703e604b20aac3f507e60f420a9c889000623a200cc055145900160028018825b001409640a7800a029a01ac005006904d60028134823b001408e4151800a0a0a081c005020505360028b16829700141f04145800a0df20a1c00506f504fe00283da8123001404840cd873a1622039c0cd01c602f2011c02300e5036e06d8072826704cc039413d939601ca09ac13f00e504be5058072825315a403940d581aa01ca047c08f00e501960328072824f0de4039412382b601ca090c55d00e5045e0aa8072822713f4039411182f201ca087c99900e5042e5c7807282130aa40394107940a01ca07fc22300e503ce2da807281db13fc03940e3844201ca069c54d00e503362ab8072817f156403940bd8a7201ca057c53500e502ae27b80728137147c1d7400f8aa601ca006c0d9163d001604d800f000a00343a1409b801e0014006809780061ca201cc33d067600e4300408b808a1b8a039c073111901e6168831c80ef039c0af4073800623ca02ec48500b20302018c2d1035a28c406880d90d321a8447e86b113ca1b043ac8119157605c455a860114262c5425a84a70cc200c4364405181ca019c30f403f8aca0f7a019c04510d900be06881508047155c1bc8a0a80330e5c1c888c6802f1e942e8875a802301540d5811880131bec36a846709b60f0a003c55f0de1000644883611066000408887bb11222224003817310c9001e00380010222004418a8bea800f223c444889100120004003888b109a0b3c08887bb0a7a21f4440817310ca00443fe81e500b22d1431387a50d321a7c25a84a70b1a253c31489d3020d0046004826b0222223c4bb812f0fba015c198813101da026c3a1400782221eec42687890abe16840038011025e0bdc3ee80a702622c0c4324011910204443dd884d0ffa0c541778b030a0e219444681330245001e2af807700460c541774001911e00043ee812f1065000644788891122002413581110f761e1c441887d1066073c017801710ca001c01f800108e217d42f884871102133400880ef0032075402e87fd12ee234c06a8bb31116223410485410752062c07180f900a1006626682d1039e0b8c00c86990bba109c103894f0c62119c54b8aab0a462232000c88f111222440048007007e20cc017801710ca0b4408881cf04d6220c43e88850ffa017431382e3096a129c34c88fd0d62253c3ac8175000217fc21386310aee2aac39984ed0dc1000641982d10ffa017431384a30f761e2400c800101de00d40198049111501760ea81e51116157c378804916d900fe419802f002e219408887bb0f1210dc16e80e902120afc00c81d5007e115c2618161098a29842cd82890b0e044a01fc1110f7620cc017801710ca10dc074801903aa042416e80b70f0e220c43e84710bea17c424382ef081e220401f875300a2180444584a30de2063c02e892c807f073c103894f155626ac2d48337060a03d40b483a9111a036c29a87fd09ee0794445401985a2073c3c3888310fa189c17184a3096a129c34c86a111fa115c358894f12be1d642fa8072800f00244198891005e005c43282d10222222444781cf0f761e1c441887d000e006423885f50be2121c44084cd002210dc0748109081e00fc0ea862705c612d425386990d4223f4358894f12be1d64039c34f02ea2aac04b8aeb0bfd00fe3c480e9086e042415f82dd016e121c44082ef106600fc44586f1031e24b4228805d8736175c4aa403f90ca1eec3c3888310fa0144391894f13560cdc18283030196082401f89b302c601f4261888d13962982028c2d10d321d4c49082e3177e03645c84011839e1eec3a182db0022285c4b3888d0ffa08240e585450752016402480e3111619f4341401990662194168814f04d61e1c441887d0032033c00080e900c60b943a184b50d3223f40e086b1129e1d64024888b16f202fc44287fc809313ec496401990662194168801900fa01e4024874300a2298421a84c308ad014612f859b00a2189c17184a30d32115c4a789e11489014628081d5145224b41628a4c80931e2421b84570212128c26182bf0122189c530825b050d006643282d10f12006421b84570212128c26184c5057e189c53081d50b360a3a00cc86505a21d0c02884a3098613143138a6103aa097c1e74007801220cc448802f002e21941688111111e001c077807b003222cc024830f0be61ff402884a30986189c53081d503ca02ac445405188ae05b40b58435024101265f581230bee15b42af85bd0b8a0a3c1458051054617844b34019803200244198891005e005c43282d10222222444781cf0f761e1c441887d08e217d42f8848705de2204024858b0b4217fc44587530ebe1d74358894f0d46257c1a7817505c6025c205404980f603bc3dd8789009201743fe805900e6002c21a84c308b605ac01b814312fd01ce26682d1039e220c43e8573139622341d481a70a8a038c34c86d30ea60b8c1e186010bfe0fa4038405d84d625dc2d3404981de001c1ce84c507fe1dd40b684210216233a00bc11105b2015c198813101da1d0c03d80b1002e0e7426288b30b4605b40b585f507fe032c04540178f1229843a785f90b360a2c163874c8013206c08887bb1122) (q (ReplayFast.packedGroup 6 0x24b2030c00310c604cc05a8024803302ac0018129011e218c04b80b500320182026c0291462218c02c8129102500d647b88bf01a617dc22b85b9019e041c518824113f50036000800311de073c013803d086a00dc00387d102a600d403d804d0ea61d7c48786c70d462e2c49382ad052e0032026cb7917ea0132020c8ad0f56235449780c70102204c19b804080f70b3416880618bc617ec012400d805e22b43d581cf05c600340ea81dd03ca185c409867901aa085c5288862809b11ec2488003035a22b43d588d50dc6021c35088fd12be1b043ac8b8b124e0a5c19b809b09721fcc2ff84a300061eac45688d509221b8c04388fd0d821a6435884350b2620b4007804d00c200940a58331029203bc10a4061859a0ab405a817110c60274409830f024d013624880030bc617ec01282d1016a05c4431809d10260106187812e806b000400188ef092200dc00388ad0f56073c01387d111aa00f40a985d70bbe03b402080610b22163437180870d321a8447e86b112be1b044938b8b000611ec21a8491035a22b43d58337052e026c25184b90fe600d40268487004a0eb416880b502e2218c04e807a813713a427280a10991021e017803280c3000c23d8491035a22b43d588d5126e23f4017803300c21d7c3ae86c712be249c0438b711715021e00188d5115a12443d5893711fa00bc01980610ebe1b1c4938337086a06b425184b90fe600d424383ad009a009405a80c710c601ee06d881280c32de4078404d82922f9a020c153039e009c00080030fa223bc01b8007035a22b43d588d5105a07ac2c9801715fa258c00482b7117e0134431805f02b20102026c0ed0bbe23bc1d88547075a204c18780e302222ea44b340378002006e00188f48033000c17082dd004a02d443140078002000c0e78027007a054c3e881ad000e22fc243856b11ea00644778395003616fc04d83c880370e542438157053a295c28e84a30bae177c27d80cf166a246c04b8063066e03a4064802506520cbc13e8334803300040018007117e073c013803d11ea2fac21d88ad0f561f4446a815309da00642c8858d0056218c187881303ca150c01b802f05c6019c00d82d30dc603640ae84a7042500de0f281ad0d421a7c47e89e5120e1b043ac850b15762e2c4938b3900720ac409289d1071605fc06c804d022900ae2c685910b2600040018153039e009c3e881ad0f56235401e82ed062a08ac01586bf1716249c086829706720394012809502821fcc06b897b04ea2412015c8fb122a022a00cc0010006001c45f88f5057a00260008003039e009c01e84871026038443181b90002000c02f882d0002073c01380030fa2241406780d70fe603f40008003039e009c01e848702a61f440d680a30082009419b80b300ae054460d8728800f000400188f50002000c0e780270fa2054c075882d02be0184004800711de150427680870031001e0a98001039e009c00187d1035a00f400381f90262204c02e87f2803300240af82ad0002000c0e78027007a1f44075882d02a612140d688ad0f5623542a084ed002e162c00c822b00b20174018886f0fe6009406780b300ae0cc404b807b016228ac46b803704c2002c26283ff084204b200cc1cf004e000400187d1002e054c24281ad115a1eac46a803d102600ac3f98141004a020c040833d10d2039436a870b026e117c00c400980c2057c0008003039e009c01e87d101d620b40a981d5000e23bc2a084ed03ca07740f6808700121c5438586a3122a180425a808a801312140d688ad0f56235409580090576039434986910f7e186c364802f01ee034409c8433018a1a82043c297172e2a844934009835a121409588ad0f5623540e78055178e129c47f802f08620ea447d8008805712140d684b901ae2ee448d86570e160a5c0158bc701c9001e0a98485035a22b43d588d50abe001c0c7839b02b612443f984b901ae2ee448d86570e160a5c015812b178e25a2030c15f0002000c0e78027007a1f44075882d02a612140d688ad0f5623542b983d5010e07540b088ef0092001c1d0815b0e521fcc05b84b901ae289c30080631772246c0c1875f0e161a8c336806082c312140d6854116f207942c6875f0eb2010435186d7052e00bc019869305760ea400c40878ae6000400181cf004e1f44075882d02a6021c3f9816111de15042c6801682c3000400181cf004e00f4098815b800e2cec0ad4131839e009c00080030fa2054c24288ad0f56235401e81f903fa07d4409872900b204c4018802482bf000400181cf004e00f43e880eb105a054c24281ad17161afc36288fb122a257c095808b0ae62de44778601094612e43f9815b03aa07e4593881282b724b402480070bae17742ef83a1073600d43948453028e12844b88191081d022e0e780270002000c3e8802f105a00f445687ab11aa054c59c886d00ce00cc0ea881311de15b432f818f0736124404585fe8257105425a84e881d71f440a988ad0f5623540758b8b00ef1afc47d891500ed03ae45687ab0fa223540a982b7055e12140d681cf0752069c07580e70c3e03ec267846f0df6081c48a8709171a04aa075c2b3056e0abc0e7869911fa081c3608759124e2e34347803916b603ac4e8415992461a3a0a0c58b0b2620b402b833102620b142d380968063253401889c4825b) (ReplayFast.packedGroup 6 0x234c05380a1016e0024598806d0bae177c2288b29015202940a38164802b004c001855f001e01cc03487d1011223d42fb8471007a054c5f588bf115a1eac5c582ad002a204c05080b700120e840368085015a13642e34015924e2e2c14b81ad00b21b9403386990d4223f435889e512be1d645aa8ba315e6046408f812b16961efc06880fd007600d4014801104a2260a009c0030abe01a43e885f708e2054c01e8beb117e1eac34980131716249c00e8027052e0ae402c86a10032279408f40138006157c00788f500d200f44eb87d102a606b42fb847105de140c5f588bf115a1af435f86c50e462454125895f16961fcc09580430c0217fc01885770026204c04880b301620ea428740138d82196435e87230d62000c03487d100e6012404481ad0abe00f4456822b00b22bcc0098119019e0054055810f021204d407a802500ee05344da40278d26000c2af800f00e623d4034803d13ae1f442fb847102a62fac45f88ad0f562e2c4938297003a016402886e510c6001455b811f032e009432b85d304960b8c3f981d50169007600180690fa2003c0a9892717160a5c01e8beb10260aec0508009012601d2007c06900061f440a981ad0abe23d42fb8471007a2fac45f88ad0f5601cc4eb801d1026007c5c58927066e003c073806b02de04342678ab710c6009416c8a27060a013c18187f301962a1c0578061013e0cba007c337052e0adc40981ad115a1eac34c86a111fa081c4af875902562e3402084c910c6003c032401f8d7e1b0436288fb122a19644af802f16962e345d1812b003e009a00ec1ad0d160acc54a86bf003a034447d8915003e01f65c68042809301f402440218cb223f45618004802b035c16886bf0d8223ec32c89c515860082009c5451691002e00a80130016025a03bc51b00ed01260248076814f029c03b4009801201da05bc10100ed02d608e80768167048c03b40b196fe01da057c26b0591028e5208076814316dc03b409d83fa01da048c2c500ed023e1988076811712d401040898b4201da040c8ef0006222a03ec1f500ed01ee0e78aad00710196032812e80e701cc419400f8752003c237842f01f600d203cc0e901de04fa03bc82d0006206a039c003109101c621b814280d70adc157801880a7070c029405f8b26017a030c4c509860a0202fc1eb002d014e0e78a2e80a32c8c55d801905620d041b240218042075c029857900f20c640bd80bb0c3100c61f885750061001600280508073001401c405d800a2a3a02bc00501c9014e0028070809b00140c6404b800a2efa021c00516710106002868e8077001458a4035800a25a2018c0050e6500ae0028624805300145094027800a1b8a00cc0050c3d00464e88005800a20ea007c5eb07b9003624280108013158c32f4007957a2dc425a89da800b073c0a980270002000c01e88d50fa21eac45681ad000e00dc002857313e604f408582ef041217d4004881302420904431818f059e068c4778339004a044c416805f017223f425384b50d82037a004c03d00061f444f9813d05de06b445687ab11aa08ac18a8009105a01dc6124009800627cc09e82ef02160be42b98113004a0b440d688ad0f5623541d6847b022e23bc0f28041006221a447e80530d7e1d6401c8926800b054c0008037000e073c013803d00061f440d688ad0f5623540068281003223bc00485dd08f600a424380bf000a2c4422a80cf02aa012c007402982a6073c013800100061f4423d80090bbe001c0d688bf0076012c02c88130ada00ac0148863061e038c12682ad13c500ae0008003039e009c3e888bf0076016440983ad000e002407685df0bba13ac0a9803d006e003400c88ef050206b406780d700561fcc262845b06fe0e741fc803510c602d451180250d3e05044e1403b875a054c0e780270002000c3e8847b000e002407685df0bba00f401b800d003223bc14081ad115a1eac46a800f019e035c3f984c508b60e741fc8145005600ec4318035102606bc018882d0166009201dc0fd144624e408c403581120c3c07183070206032c03680a902c900ae004800701da073c0138001007a000c00682810bba033c3e880d70fe6131422d839d028a054c01b801911de06b445687ab11aa07ac0f2882d102602cc01280b50102218c19b80da801f28c408d886f05aa195c0228915177d00260008003000e003c0a981cf004e00f43e88037001a00644778281035a22b43d588d508f6002440981e5005622fc02e80590a8e1fcc4378031002e00ec50484c5019e00942c5882d055a04b402b833100fa279c21080cd040500ae0f28281090e001420f83d10096030443787f3019e267a004c1cf004e00040018007001e00f401b800d003223bc115803505de0eb418788630056002201ac1cf004e000400187d1000e003c01e8037001a0064477828107ca02f4039820910c60b3c07e82f50d4e23ec48a892f16f2022a00cc28101a602ac035400d82a6000401b80070006073c01387d1035a00f400680ab08f6006425184c3093a1fcc49e80d70052018c5e688628033054c0e780270002000c3e8847b007a10d4003800d015601ec0698037035a22b43d588d511ee22fc1d680af017a03cc01a804d019e035c22d87f307420064409805900c203fc0448097081e02440a3880100860094199803103aa))) (q (ReplayFast.packedGroup 5 0x1f440d6803d115a1eac0038073000a1af435f890f11f600bc0058813061e218c511890503aa033c06c803f117e121400f80fd00a6184a005c0050d7e245447d8001000623d4039815300d21f4445687ab00ce01f400381530002000c3d588ad029e23d403980050d7a1ac435f88fb122a0034012806904560c540048081007a012405a800b03aa027417d82eb012e033c3ca400d96960b444e289210c02022c2ff40058002000c47a8073039e054c0a780690fa206b445687ab000e249c1b68337052e0034115868b0dca0c54005802505a22adc00280290d3223f433086b10eb22d2c03d85ff0af215dc18e8631018604ea005c009010201240348001007a000c16c80a3016a023c5ff800b00c202741cd807900e2116a006c00702a6000400180690fa223d44938337035a0db400480810abe22b43d5803d10260c3c4698863021a0ce4012800d016e012404785d7163a0512006c2b700d6010449180e68013054c0348009000d002e051808f17fe002a004c001000623d43e881ad115a1eac23d800d10c60c3c409807303ca003c15982b100121afc32b870b0572249c009811f004200443ac8b790071004e0f2847b00b208d400b85910b1a026c25384c900ba139a004c8fb0f060022007c1ad1716265c35f80d10011003600080030fa211ec07e807305da23d43e881ad115a1eac023808d062a034411580090d7e195c1b6811901320d0c1a082cf00ae00b4020400991f62454019804a800f00040348003007a1f445f588bf001202040a98485001e001c02c801b000622b43d5804b0ebe1b1c3168b8b124e1b9408f82b10031001e0078153001202040018069007a2fac45f87d1115a00dc03980070d7e2454025400790261a4c24281ad115a1eac5c58927055a0cdc14b80130576015420c801501fa003432b8659122a1c345bc8006802b0cdc4568863004615041d4804b16020f0a009c2ad0f56017c0358541021a009a007c00300d200f45f588bf0fa2054c24281ad0012020445687ab00260054409800f006e01cc350869f11fa27944af89070eb22e2c493812b16962de41568337052e00ac34b86b9003a0aec020805b004f008c431401d852e06b4242812b174601fc006813701fa03e42308357008a013404140158026000c034803d17d622fc3e88153090a002404088ad0f5601642a3801b00e6079403381cd002e1a8447e8b8b124e1b942c689e50eb20ac408f8b4b0069004e35f88fb001f0024040800300d21f4445687ab010e01ca004c00300d200f45f587d1115a1eac2af85f702a623d40078089009201cc06e8013002a1afc47d824b00ce21b43f9881303aa) (q (ReplayFast.packedGroup 2 0x22b43e881ad000a1fcc0048813061e01cc43180d700de1a8447e862b0d821d6447a836d06ce25ec04a8040801301a41158007062a0bb40008003000a1fcc3e8807301ae054c0d687ab11ea092c25c86bf0cae018c08289ff06da0a5c008817f02f6045445582330cd10016004808102a6000400188f500d2) (ReplayFast.packedGroup 0 0x69000e054c00080030f56))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1724139 : (runProg 6 (evenMask 217) (s1724139,get4 s1724139 0) p1724139).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2189 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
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
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h43 h56 h58 h61 h64 h90 h120 h122 h123 h124 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u107 := (R u43 Z2170 43)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u127 := (R u128 (R u124 (R u120 Z3295 120) 124) 128)
  have u126 := (R u128 (R u124 (R u120 Z3301 120) 124) 128)
  have u112 := (R u128 (R u124 (R u120 Z3307 120) 124) 128)
  have u96 := (R u128 (R u124 (R u120 Z3308 120) 124) 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1724139 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3986,(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z912 u90 90),Z1958,(R (R (R (R Z3181 u30 30) u58 58) u61 61) u64 64)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R Z4067 u96 96),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1109,Z2236,Z3510⟩,⟨(R u43 Z512 43),Z1388,(R u121 Z2532 121),Z3722⟩,⟨(R u7 Z723 7),Z1723,(R u101 Z2729 101),Z3906⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4007,(R u1 Z43 1),(R u1 Z43 1)⟩,Z952,(R u120 Z2053 120),Z3327⟩,⟨⟨(R u7 Z344 7),(R Z4090 u112 112),(R u7 Z344 7),(R u7 Z344 7)⟩,(R u71 Z1163 71),Z2325,Z3569⟩,⟨Z581,Z1489,Z2601,Z3783⟩,⟨Z771,Z1758,(R u120 Z2792 120),Z3928⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4027 u90 90) u112 112),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z998,(R Z2138 u58 58),Z3388⟩,⟨⟨(R u1 Z402 1),Z4114,(R u1 Z402 1),(R u1 Z402 1)⟩,(R u120 Z1215 120),Z2351,Z3616⟩,⟨Z628,Z1558,Z2650,Z3835⟩,⟨Z811,Z1842,(R u128 (R u120 Z2900 120) 128),Z3948⟩⟩,⟨⟨⟨Z181,(R Z4048 u126 126),Z181,Z181⟩,Z1058,(R u43 Z2183 43),Z3443⟩,⟨⟨Z460,(R Z4139 u127 127),Z460,Z460⟩,(R u121 Z1280 121),Z2450,Z3663⟩,⟨Z698,Z1614,(R u120 Z2685 120),Z3880⟩,⟨Z877,(R u101 Z1898 101),(R u121 Z2944 121),Z3967⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3990,(R u65 Z22 65),(R u65 Z22 65)⟩,Z917,(R u37 (R u7 Z1974 7) 37),Z3231⟩,⟨⟨(R u71 Z327 71),(R (R Z4072 u96 96) u112 112),(R u71 Z327 71),(R u71 Z327 71)⟩,Z1125,Z2264,Z3524⟩,⟨Z531,(R Z1392 u123 123),(R Z2563 u58 58),Z3758⟩,⟨(R u71 Z739 71),Z1732,Z2748,(R Z3910 u96 96)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4012,(R u65 Z63 65),(R u65 Z63 65)⟩,Z966,(R u57 (R u43 Z2067 43) 57),Z3335⟩,⟨⟨(R u71 Z365 71),(R Z4099 u126 126),(R u71 Z365 71),(R u71 Z365 71)⟩,(R u71 Z1174 71),Z2333,Z3575⟩,⟨Z591,Z1496,Z2615,Z3789⟩,⟨Z775,(R u43 Z1773 43),Z2806,(R Z3936 u126 126)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4033 u90 90) u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1018,(R Z2143 u58 58),Z3412⟩,⟨⟨(R u65 Z418 65),Z4120,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u120 Z1227 120),(R u43 Z2383 43),Z3620⟩,⟨Z635,Z1563,(R (R Z2668 u56 56) u60 60),Z3841⟩,⟨Z833,Z1865,(R u57 Z2920 57),(R Z3953 u112 112)⟩⟩,⟨⟨⟨Z187,Z4052,Z187,Z187⟩,(R Z1075 u69 69),(R u43 Z2192 43),Z3454⟩,⟨⟨Z473,(R (R Z4152 u112 112) u127 127),Z473,Z473⟩,(R (R Z1313 u30 30) u58 58),(R Z2461 u64 64),Z3670⟩,⟨Z702,(R (R Z1630 u30 30) u64 64),Z2689,Z3884⟩,⟨Z881,(R u37 Z1907 37),(R u57 Z3012 57),Z3971⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3997 u126 126),(R u65 Z31 65),(R u65 Z31 65)⟩,Z924,(R u101 (R u71 Z2000 71) 101),(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R (R Z4078 u96 96) u127 127),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1129,Z2276,Z3546⟩,⟨Z547,(R u124 Z1430 124),Z2574,Z3762⟩,⟨(R u71 Z749 71),Z1749,Z2770,Z3916⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4018 u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,Z976,(R u57 (R u43 Z2080 43) 57),Z3351⟩,⟨⟨(R u71 Z369 71),Z4103,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1187,Z2341,Z3589⟩,⟨Z596,Z1534,Z2620,Z3810⟩,⟨Z779,Z1818,(R Z2830 u56 56),Z3940⟩⟩,⟨⟨⟨Z157,Z4037,Z157,Z157⟩,Z1041,Z2154,Z3427⟩,⟨⟨Z443,(R Z4128 u126 126),Z443,Z443⟩,(R u57 Z1242 57),Z2392,Z3651⟩,⟨(R Z675 u30 30),Z1571,Z2677,Z3868⟩,⟨(R u65 Z849 65),Z1870,(R u57 Z2927 57),(R Z3959 u127 127)⟩⟩,⟨⟨⟨Z192,Z4056,Z192,Z192⟩,Z1088,Z2223,Z3477⟩,⟨⟨(R Z487 u90 90),(R Z4160 u126 126),(R Z487 u90 90),(R Z487 u90 90)⟩,(R Z1363 u28 28),(R u57 Z2497 57),Z3708⟩,⟨(R u7 Z707 7),(R u37 (R u1 Z1672 1) 37),(R u124 Z2693 124),Z3896⟩,⟨Z891,(R u37 Z1913 37),(R u128 (R u124 Z3095 124) 128),(R Z3978 u126 126)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4001,Z35,Z35⟩,Z943,Z2029,Z3321⟩,⟨⟨(R u7 Z340 7),Z4084,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u7 Z1139 7),(R u37 Z2291 37),Z3563⟩,⟨(R Z571 u28 28),(R (R Z1469 u30 30) u61 61),(R Z2591 u122 122),Z3776⟩,⟨Z764,Z1754,(R u120 Z2780 120),Z3922⟩⟩,⟨⟨⟨Z87,(R Z4022 u90 90),Z87,Z87⟩,(R Z992 u28 28),(R u121 Z2109 121),Z3382⟩,⟨⟨(R u1 Z389 1),Z4108,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1199,Z2345,Z3612⟩,⟨Z612,Z1554,(R Z2644 u123 123),Z3824⟩,⟨(R (R Z807 u96 96) u112 112),Z1831,(R u128 (R u120 Z2887 120) 128),Z3944⟩⟩,⟨⟨⟨Z161,Z4041,Z161,Z161⟩,Z1051,(R Z2167 u122 122),Z3434⟩,⟨⟨Z454,(R Z4133 u112 112),Z454,Z454⟩,(R u121 Z1274 121),(R (R (R Z2433 u107 107) u112 112) u127 127),Z3656⟩,⟨Z688,Z1590,(R u124 Z2681 124),Z3876⟩,⟨Z868,(R u101 Z1889 101),(R u121 Z2940 121),Z3963⟩⟩,⟨⟨⟨Z287,(R Z4063 u126 126),Z287,Z287⟩,Z1103,(R u43 Z2228 43),Z3500⟩,⟨(R u43 Z497 43),Z1369,(R u121 Z2519 121),Z3716⟩,⟨(R u7 Z716 7),(R u101 (R u65 Z1698 65) 101),(R u37 Z2710 37),Z3900⟩,⟨Z903,(R u101 Z1938 101),(R u121 Z3149 121),Z3982⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3987,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z914 u90 90),(R u37 (R u7 Z1962 7) 37),(R (R (R Z3183 u30 30) u58 58) u61 61)⟩,⟨⟨(R u71 Z320 71),(R Z4068 u96 96),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1121,Z2238,Z3512⟩,⟨Z514,(R Z1389 u123 123),Z2541,Z3724⟩,⟨(R u7 Z725 7),Z1724,(R u101 Z2736 101),Z3907⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4008,(R u1 Z44 1),(R u1 Z44 1)⟩,Z958,(R u120 Z2056 120),Z3328⟩,⟨⟨Z360,Z4091,Z360,Z360⟩,(R u71 Z1167 71),Z2329,Z3570⟩,⟨Z583,Z1493,Z2606,Z3784⟩,⟨Z772,Z1760,(R u120 Z2795 120),Z3929⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4028 u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z999,(R Z2140 u58 58),Z3390⟩,⟨⟨(R u1 Z405 1),Z4115,(R u1 Z405 1),(R u1 Z405 1)⟩,Z1220,Z2362,Z3617⟩,⟨Z629,Z1559,Z2651,Z3837⟩,⟨(R u1 Z814 1),Z1843,(R u128 (R u120 Z2902 120) 128),Z3949⟩⟩,⟨⟨⟨Z182,(R Z4049 u127 127),Z182,Z182⟩,Z1067,(R u43 Z2185 43),Z3445⟩,⟨⟨Z462,(R Z4147 u112 112),Z462,Z462⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z2456 u64 64),Z3665⟩,⟨Z699,(R (R Z1627 u28 28) u30 30),(R u120 Z2686 120),Z3881⟩,⟨Z878,(R u101 (R Z1904 u69 69) 101),(R (R (R u121 Z2945 121) u122 122) u123 123),Z3968⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3992 u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,Z919,(R u101 (R u71 Z1988 71) 101),(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u71 Z328 71),(R Z4073 u96 96),(R u71 Z328 71),(R u71 Z328 71)⟩,Z1126,(R u124 Z2265 124),Z3531⟩,⟨(R Z541 u107 107),(R Z1393 u123 123),(R Z2565 u58 58),Z3759⟩,⟨(R u71 Z742 71),Z1734,Z2753,Z3913⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4015 u126 126),(R u65 Z64 65),(R u65 Z64 65)⟩,Z970,(R u57 Z2070 57),Z3337⟩,⟨⟨(R u71 Z366 71),(R Z4100 u126 126),(R u71 Z366 71),(R u71 Z366 71)⟩,(R u71 Z1175 71),Z2335,Z3577⟩,⟨Z593,Z1497,Z2616,Z3791⟩,⟨Z776,Z1788,Z2817,(R Z3937 u127 127)⟩⟩,⟨⟨⟨Z141,Z4034,Z141,Z141⟩,Z1020,Z2145,Z3415⟩,⟨⟨(R u65 Z424 65),Z4121,(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1229 u96 96),Z2385,Z3632⟩,⟨(R Z647 u69 69),Z1566,(R u120 Z2674 120),Z3854⟩,⟨(R u65 Z840 65),Z1867,(R u57 Z2921 57),Z3954⟩⟩,⟨⟨⟨Z188,Z4053,Z188,Z188⟩,Z1076,(R u43 Z2193 43),Z3456⟩,⟨⟨Z477,Z4153,Z477,Z477⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2488,Z3689⟩,⟨Z703,(R (R Z1631 u28 28) u64 64),(R u124 (R u120 Z2690 120) 124),Z3885⟩,⟨Z882,(R u37 Z1909 37),(R u57 (R u43 Z3013 43) 57),(R Z3973 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3998 u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,Z926,Z2011,Z3317⟩,⟨⟨Z334,Z4079,Z334,Z334⟩,(R u7 Z1132 7),(R u37 Z2278 37),Z3547⟩,⟨Z548,(R u124 Z1440 124),Z2586,Z3763⟩,⟨Z758,Z1750,Z2771,Z3918⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4019 u90 90) u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,Z982,(R u57 Z2083 57),Z3372⟩,⟨⟨(R u71 Z370 71),Z4104,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1193,Z2342,Z3591⟩,⟨Z597,(R (R (R Z1548 u90 90) u96 96) u126 126),Z2632,Z3816⟩,⟨Z780,Z1819,(R u120 Z2833 120),Z3941⟩⟩,⟨⟨⟨Z158,Z4038,Z158,Z158⟩,(R Z1046 u5 5),Z2158,Z3430⟩,⟨⟨Z446,(R Z4129 u126 126),Z446,Z446⟩,(R u57 Z1244 57),(R u43 Z2394 43),Z3652⟩,⟨(R Z676 u30 30),Z1572,(R u124 (R u120 Z2678 120) 124),Z3873⟩,⟨Z859,(R u37 Z1883 37),(R u57 Z2928 57),Z3960⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z4058 u112 112),(R Z270 u5 5),(R Z270 u5 5)⟩,Z1089,(R u43 Z2224 43),Z3481⟩,⟨⟨(R Z490 u90 90),(R Z4161 u127 127),(R Z490 u90 90),(R Z490 u90 90)⟩,(R Z1364 u28 28),(R u57 Z2499 57),Z3710⟩,⟨(R u7 Z710 7),(R u37 (R u1 Z1677 1) 37),Z2700,Z3897⟩,⟨Z894,(R u101 Z1933 101),(R u128 (R u124 Z3096 124) 128),(R Z3979 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4002 u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,Z945,(R Z2034 u56 56),Z3322⟩,⟨⟨(R u7 Z341 7),Z4085,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u7 Z1145 7),(R u101 Z2307 101),Z3564⟩,⟨(R Z572 u28 28),(R (R Z1470 u30 30) u61 61),(R Z2592 u122 122),Z3778⟩,⟨Z765,Z1755,(R u120 Z2783 120),(R Z3925 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4023 u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z994 u28 28),Z2117,Z3384⟩,⟨⟨(R u1 Z392 1),Z4109,(R u1 Z392 1),(R u1 Z392 1)⟩,(R Z1205 u56 56),Z2346,Z3613⟩,⟨(R Z621 u5 5),Z1555,(R Z2645 u123 123),Z3825⟩,⟨(R (R Z808 u96 96) u112 112),Z1837,(R u128 (R u120 Z2894 120) 128),(R Z3945 u96 96)⟩⟩,⟨⟨⟨Z164,(R Z4043 u112 112),Z164,Z164⟩,Z1053,(R Z2168 u122 122),Z3436⟩,⟨⟨Z456,Z4134,Z456,Z456⟩,(R u121 Z1276 121),Z2437,Z3658⟩,⟨Z690,Z1591,(R u124 Z2682 124),Z3877⟩,⟨Z869,(R u101 Z1890 101),(R u121 Z2941 121),Z3964⟩⟩,⟨⟨⟨Z290,(R Z4064 u127 127),Z290,Z290⟩,Z1104,(R u43 Z2230 43),Z3505⟩,⟨(R u43 Z500 43),Z1373,(R u121 Z2523 121),Z3718⟩,⟨(R u7 Z719 7),(R u101 (R u65 Z1703 65) 101),(R u37 Z2712 37),(R Z3903 u90 90)⟩,⟨Z906,(R u101 Z1939 101),(R u121 Z3150 121),Z3983⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3988,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z915 u90 90),(R u37 (R u7 Z1971 7) 37),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨(R u71 Z321 71),(R Z4069 u96 96),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1123,Z2241,Z3515⟩,⟨Z522,(R Z1390 u123 123),Z2554,Z3746⟩,⟨(R u71 Z733 71),Z1726,(R u101 Z2745 101),Z3908⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4010 u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,Z961,(R Z2059 u112 112),Z3331⟩,⟨⟨(R u71 Z361 71),Z4093,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u71 Z1169 71),Z2330,Z3572⟩,⟨Z589,Z1494,Z2607,Z3786⟩,⟨Z773,Z1761,Z2798,Z3930⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4029 u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1004,(R Z2141 u58 58),Z3395⟩,⟨⟨Z410,(R Z4118 u112 112),Z410,Z410⟩,(R u120 Z1221 120),Z2373,Z3618⟩,⟨Z631,Z1560,Z2657,Z3839⟩,⟨(R u1 Z817 1),Z1846,(R u128 (R u120 Z2903 120) 128),Z3950⟩⟩,⟨⟨⟨Z183,(R Z4050 u96 96),Z183,Z183⟩,(R Z1072 u69 69),(R u43 Z2189 43),Z3446⟩,⟨⟨Z467,(R Z4148 u112 112),Z467,Z467⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z2458 u64 64),Z3666⟩,⟨Z700,(R (R (R Z1628 u28 28) u30 30) u64 64),(R u124 Z2687 124),Z3882⟩,⟨Z879,Z1905,(R u57 Z3010 57),Z3969⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3993,(R u65 Z25 65),(R u65 Z25 65)⟩,Z921,(R u101 (R u71 Z1997 71) 101),(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u71 Z330 71),(R Z4074 u96 96),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1127,(R u124 Z2269 124),Z3534⟩,⟨(R Z545 u107 107),Z1428,(R Z2566 u58 58),Z3760⟩,⟨(R u71 Z745 71),Z1735,Z2758,Z3914⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4016 u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,Z971,(R u57 Z2074 57),Z3339⟩,⟨⟨(R u71 Z367 71),(R Z4101 u127 127),(R u71 Z367 71),(R u71 Z367 71)⟩,Z1182,Z2339,Z3578⟩,⟨Z594,Z1498,Z2618,Z3792⟩,⟨Z777,(R Z1813 u107 107),Z2824,(R Z3938 u127 127)⟩⟩,⟨⟨⟨Z155,(R Z4035 u96 96),Z155,Z155⟩,Z1021,Z2148,Z3424⟩,⟨⟨Z436,Z4122,Z436,Z436⟩,Z1235,(R u43 Z2388 43),Z3635⟩,⟨(R Z651 u69 69),Z1568,(R u124 Z2675 124),Z3861⟩,⟨(R u65 Z843 65),Z1868,(R u57 Z2922 57),Z3955⟩⟩,⟨⟨⟨Z189,Z4054,Z189,Z189⟩,Z1080,(R u43 Z2194 43),Z3458⟩,⟨⟨Z479,(R Z4156 u126 126),Z479,Z479⟩,Z1341,(R u57 Z2490 57),Z3691⟩,⟨Z704,(R (R (R Z1632 u28 28) u30 30) u64 64),(R u124 (R u120 Z2691 120) 124),Z3886⟩,⟨Z884,(R u37 Z1910 37),(R u57 Z3014 57),Z3974⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z3999 u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,Z932,Z2022,Z3318⟩,⟨⟨(R u7 Z337 7),Z4080,(R u7 Z337 7),(R u7 Z337 7)⟩,(R u7 Z1135 7),(R u37 Z2281 37),Z3550⟩,⟨(R Z567 u28 28),(R (R Z1441 u90 90) u96 96),(R Z2588 u122 122),Z3764⟩,⟨Z761,Z1752,Z2773,Z3920⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4020 u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,Z989,(R u121 Z2096 121),Z3373⟩,⟨⟨Z386,Z4105,Z386,Z386⟩,Z1194,Z2343,Z3596⟩,⟨Z598,(R (R (R Z1552 u90 90) u96 96) u126 126),(R Z2641 u123 123),Z3820⟩,⟨Z785,Z1821,(R u120 Z2839 120),(R Z3942 u90 90)⟩⟩,⟨⟨⟨Z159,Z4039,Z159,Z159⟩,(R Z1047 u5 5),(R Z2164 u122 122),Z3432⟩,⟨⟨Z450,(R Z4130 u127 127),Z450,Z450⟩,(R u57 Z1245 57),(R u43 Z2395 43),Z3653⟩,⟨(R Z678 u30 30),Z1574,(R u120 Z2679 120),Z3874⟩,⟨Z864,(R u37 Z1885 37),(R (R (R u57 Z2929 57) u58 58) u61 61),Z3961⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4059,(R Z272 u5 5),(R Z272 u5 5)⟩,(R Z1097 u30 30),(R u43 Z2225 43),Z3483⟩,⟨⟨Z493,(R (R Z4167 u126 126) u127 127),Z493,Z493⟩,(R Z1365 u28 28),(R u57 Z2503 57),Z3713⟩,⟨(R u7 Z713 7),(R u37 (R u1 Z1678 1) 37),(R u37 Z2703 37),Z3898⟩,⟨Z897,(R u101 Z1936 101),(R u128 (R u124 Z3097 124) 128),Z3980⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4003,(R u1 Z38 1),(R u1 Z38 1)⟩,Z947,(R Z2035 u56 56),Z3324⟩,⟨⟨(R u7 Z342 7),Z4086,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u7 Z1148 7),(R u101 Z2310 101),Z3566⟩,⟨Z576,(R (R Z1472 u30 30) u61 61),(R Z2593 u122 122),Z3780⟩,⟨Z768,Z1756,Z2786,(R Z3926 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4024 u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z995 u28 28),Z2122,Z3385⟩,⟨⟨(R u1 Z395 1),(R Z4112 u126 126),(R u1 Z395 1),(R u1 Z395 1)⟩,Z1209,Z2348,Z3614⟩,⟨(R Z625 u5 5),Z1556,(R Z2646 u123 123),Z3830⟩,⟨(R (R Z809 u96 96) u112 112),Z1839,(R u128 (R u120 Z2896 120) 128),Z3946⟩⟩,⟨⟨⟨Z178,Z4044,Z178,Z178⟩,Z1054,(R Z2169 u122 122),Z3437⟩,⟨⟨Z457,Z4135,Z457,Z457⟩,(R u121 Z1277 121),Z2439,Z3660⟩,⟨Z694,(R (R Z1603 u96 96) u127 127),Z2683,Z3878⟩,⟨Z873,(R u101 Z1895 101),(R u121 Z2942 121),(R Z3965 u96 96)⟩⟩,⟨⟨⟨Z293,(R Z4065 u96 96),Z293,Z293⟩,Z1107,(R u43 Z2232 43),Z3508⟩,⟨(R u43 Z503 43),Z1378,(R u121 Z2525 121),Z3719⟩,⟨(R u7 Z720 7),(R u101 (R u65 Z1704 65) 101),(R u37 Z2716 37),(R Z3904 u90 90)⟩,⟨Z909,(R u101 Z1940 101),(R (R (R Z3179 u58 58) u61 61) u64 64),(R Z3984 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3989,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z916 u90 90),(R u37 (R u7 Z1973 7) 37),Z3230⟩,⟨⟨(R u71 Z322 71),(R Z4070 u96 96),(R u71 Z322 71),(R u71 Z322 71)⟩,Z1124,(R u124 Z2263 124),Z3519⟩,⟨Z525,(R Z1391 u123 123),(R Z2562 u58 58),Z3756⟩,⟨(R u71 Z736 71),Z1728,(R u101 Z2746 101),(R Z3909 u96 96)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4011,(R u65 Z62 65),(R u65 Z62 65)⟩,Z964,Z2064,Z3333⟩,⟨⟨(R u71 Z362 71),Z4094,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u71 Z1172 71),Z2332,Z3574⟩,⟨Z590,Z1495,Z2613,Z3787⟩,⟨Z774,Z1765,(R Z2804 u126 126),(R Z3935 u126 126)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4032 u90 90) u126 126),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1006,(R Z2142 u58 58),Z3408⟩,⟨⟨(R u65 Z415 65),(R Z4119 u112 112),(R u65 Z415 65),(R u65 Z415 65)⟩,(R u120 Z1224 120),(R (R Z2376 u112 112) u126 126),Z3619⟩,⟨Z632,Z1562,Z2663,Z3840⟩,⟨(R u1 Z830 1),Z1864,(R u120 Z2908 120),Z3951⟩⟩,⟨⟨⟨Z184,Z4051,Z184,Z184⟩,(R Z1074 u69 69),(R u43 Z2191 43),Z3449⟩,⟨⟨Z470,(R (R Z4151 u112 112) u126 126),Z470,Z470⟩,(R (R Z1312 u28 28) u58 58),(R Z2460 u64 64),Z3668⟩,⟨Z701,(R (R (R Z1629 u28 28) u30 30) u64 64),(R u124 Z2688 124),Z3883⟩,⟨Z880,(R u37 Z1906 37),(R u57 (R u43 Z3011 43) 57),Z3970⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3994,(R u65 Z26 65),(R u65 Z26 65)⟩,Z922,(R u101 (R u71 Z1999 71) 101),(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u71 Z332 71),(R (R Z4077 u96 96) u126 126),(R u71 Z332 71),(R u71 Z332 71)⟩,Z1128,(R (R Z2271 u107 107) u112 112),Z3545⟩,⟨Z546,(R u124 Z1429 124),(R Z2567 u58 58),Z3761⟩,⟨(R u71 Z748 71),Z1737,Z2762,Z3915⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4017 u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,Z973,(R u57 (R u43 Z2076 43) 57),Z3341⟩,⟨⟨(R u71 Z368 71),(R Z4102 u127 127),(R u71 Z368 71),(R u71 Z368 71)⟩,Z1184,Z2340,Z3579⟩,⟨Z595,Z1499,Z2619,Z3795⟩,⟨Z778,(R Z1817 u107 107),(R Z2829 u56 56),Z3939⟩⟩,⟨⟨⟨Z156,Z4036,Z156,Z156⟩,Z1022,Z2152,Z3425⟩,⟨⟨Z440,Z4123,Z440,Z440⟩,(R u57 Z1239 57),(R u43 Z2389 43),Z3645⟩,⟨Z652,Z1569,Z2676,Z3866⟩,⟨(R u65 Z847 65),Z1869,(R u57 Z2926 57),(R Z3958 u126 126)⟩⟩,⟨⟨⟨Z190,Z4055,Z190,Z190⟩,Z1083,(R u43 Z2195 43),Z3469⟩,⟨⟨Z484,(R Z4157 u127 127),Z484,Z484⟩,(R Z1362 u28 28),(R u57 Z2493 57),Z3696⟩,⟨Z705,(R u37 (R u1 Z1666 1) 37),(R u120 Z2692 120),Z3895⟩,⟨Z887,(R u37 Z1911 37),(R u57 (R u43 Z3015 43) 57),Z3975⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4000,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z940,Z2024,Z3319⟩,⟨⟨(R u7 Z339 7),Z4082,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u7 Z1137 7),(R u37 Z2285 37),Z3551⟩,⟨(R Z569 u28 28),Z1447,(R Z2589 u122 122),Z3775⟩,⟨Z762,Z1753,(R Z2776 u56 56),Z3921⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4021 u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z991 u28 28),(R u121 Z2100 121),Z3375⟩,⟨⟨Z387,(R Z4107 u112 112),Z387,Z387⟩,Z1196,Z2344,Z3610⟩,⟨Z602,Z1553,(R Z2642 u123 123),Z3823⟩,⟨Z795,Z1830,(R Z2858 u127 127),Z3943⟩⟩,⟨⟨⟨Z160,Z4040,Z160,Z160⟩,(R Z1049 u5 5),(R Z2166 u122 122),Z3433⟩,⟨⟨Z452,(R Z4131 u127 127),Z452,Z452⟩,(R u57 Z1248 57),(R u43 Z2401 43),Z3654⟩,⟨Z682,Z1579,(R u120 Z2680 120),Z3875⟩,⟨Z866,(R u37 (R Z1888 u5 5) 37),(R u121 Z2939 121),(R Z3962 u90 90)⟩⟩,⟨⟨⟨Z285,Z4060,Z285,Z285⟩,(R Z1102 u30 30),(R u43 Z2227 43),Z3488⟩,⟨Z494,(R Z1366 u28 28),(R u121 Z2516 121),Z3715⟩,⟨(R u7 Z714 7),(R u101 (R u65 Z1692 65) 101),(R u37 Z2706 37),Z3899⟩,⟨Z902,(R u101 Z1937 101),(R u124 (R (R Z3102 u122 122) u123 123) 124),(R Z3981 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4005,(R u1 Z40 1),(R u1 Z40 1)⟩,Z948,(R u120 Z2049 120),Z3325⟩,⟨⟨(R u7 Z343 7),(R Z4089 u112 112),(R u7 Z343 7),(R u7 Z343 7)⟩,(R u7 Z1149 7),(R u101 Z2311 101),Z3568⟩,⟨Z579,Z1487,Z2594,Z3782⟩,⟨Z770,Z1757,(R u120 Z2791 120),Z3927⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4025 u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z996 u28 28),Z2126,Z3386⟩,⟨⟨(R u1 Z398 1),(R Z4113 u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u120 Z1212 120),Z2349,Z3615⟩,⟨Z626,Z1557,Z2647,Z3833⟩,⟨(R (R Z810 u96 96) u112 112),Z1840,(R u128 (R u120 Z2899 120) 128),Z3947⟩⟩,⟨⟨⟨Z179,Z4045,Z179,Z179⟩,Z1056,(R u43 Z2181 43),Z3439⟩,⟨⟨Z459,(R Z4138 u126 126),Z459,Z459⟩,(R u121 Z1279 121),Z2442,Z3661⟩,⟨Z697,(R (R Z1604 u96 96) u127 127),(R u124 (R u120 Z2684 120) 124),Z3879⟩,⟨Z875,(R u101 Z1896 101),(R u121 Z2943 121),Z3966⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z4066 u96 96),(R u7 Z304 7),(R u7 Z304 7)⟩,Z1108,Z2234,Z3509⟩,⟨(R u43 Z509 43),Z1384,(R u121 Z2529 121),Z3721⟩,⟨(R u7 Z722 7),Z1712,(R u37 Z2719 37),Z3905⟩,⟨(R Z911 u90 90),Z1957,(R (R (R (R Z3180 u30 30) u58 58) u61 61) u64 64),Z3985⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1724139 ok1724139)
