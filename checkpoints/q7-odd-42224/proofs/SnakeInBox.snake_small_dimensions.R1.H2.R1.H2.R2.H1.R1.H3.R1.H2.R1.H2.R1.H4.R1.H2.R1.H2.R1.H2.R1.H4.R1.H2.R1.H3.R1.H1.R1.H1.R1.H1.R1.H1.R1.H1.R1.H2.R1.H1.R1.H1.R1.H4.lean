import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2478461 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 100065759117336) (lf 155653) (lf 155653)) (lf 2751774728) (lf 14832738445) (lf 68726792478821)) (node (node (lf 385055) (lf 136350985551916) (lf 385055) (lf 385055)) (lf 106114751766673) (lf 122609976631495) (lf 17114833147)) (node (node (lf 84023517546408279781031942) (lf 2080835) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 34638576148511) (lf 139103322218653) (lf 3227913)) (node (lf 10625612834976808763408) (lf 98531217785703672605851654) (lf 59380406698052) (lf 3260753))) (node (node (node (lf 4630585349) (lf 11275567144) (lf 4630585349) (lf 4630585349)) (lf 102816082665643) (lf 6510223433) (lf 139104127590605)) (node (node (lf 2214731785) (lf 138550679928886) (lf 2214731785) (lf 2214731785)) (lf 30239925518358) (lf 123709622493385) (lf 68727664902204)) (node (node (lf 1319065) (lf 15301640271) (lf 1319065) (lf 1319065)) (lf 9371810785588751548590) (lf 12913148743045081579550) (lf 3195163)) (node (lf 2885984291) (lf 119310502125765) (lf 56631493189671) (lf 3211631))) (node (node (node (lf 1368199) (lf 16912711804) (lf 1368199) (lf 1368199)) (lf 486413501586505740) (lf 5839151123) (lf 140203773452463)) (node (node (lf 3422740499) (lf 12885450816) (lf 3422740499) (lf 3422740499)) (lf 16711688361) (lf 14967087323) (lf 140203773386943)) (node (node (lf 14832345243) (lf 17047388244) (lf 14832345243) (lf 14832345243)) (lf 1153027620231053472) (lf 53332555735073) (lf 3195179)) (node (lf 10773096719422698307588) (lf 876623) (lf 128108608659657) (lf 12214255623))) (node (node (node (lf 1155085) (lf 136350717116456) (lf 1155085) (lf 1155085)) (lf 4228243495) (lf 6174711876) (lf 67076786634802)) (node (node (lf 1745049) (lf 1597519) (lf 1745049) (lf 1745049)) (lf 137451504222362) (lf 68725987057741) (lf 1157564759124410560)) (node (node (lf 14966595743) (lf 136354877866086) (lf 14966595743) (lf 14966595743)) (lf 97926090784102505085681668) (lf 6778806307) (lf 3178821)) (node (lf 96218610196643) (lf 6241787981) (lf 8255299691) (lf 14362402902)))) (node (node (node (node (lf 1106053) (lf 13087473688) (lf 1106053) (lf 1106053)) (lf 15637749927) (lf 663631) (lf 7315693645)) (node (node (lf 1187975) (lf 105565330604086) (lf 1187975) (lf 1187975)) (lf 864788446778294416) (lf 999917878962176150) (lf 17114816747)) (node (node (lf 6715326495144419672198) (lf 123158724870216) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 106115691405487) (lf 139103053652125) (lf 3244301)) (node (lf 123705863954589) (lf 8486430125394151096454) (lf 59380406452260) (lf 3195229))) (node (node (node (lf 1122437) (lf 12886179904) (lf 1122437) (lf 1122437)) (lf 102816082649251) (lf 101553310987325458780586000) (lf 1135037413930598604)) (node (node (lf 10805715085) (lf 13087752250) (lf 10805715085) (lf 10805715085)) (lf 104465886920854) (lf 123709622395033) (lf 141304224768221)) (node (node (lf 1270046982769172498) (lf 16643981391) (lf 1270046982769172498) (lf 1270046982769172498)) (lf 35738356260897) (lf 123710025162911) (lf 3211553)) (node (lf 3615787041520735256611) (lf 119311039013061) (lf 56631426072614) (lf 3342703))) (node (node (node (lf 22541666164741) (lf 102265856147496) (lf 22541666164741) (lf 22541666164741)) (lf 130303739125901) (lf 14698586323) (lf 7382859856)) (node (node (lf 1269907) (lf 13893107776) (lf 1269907) (lf 1269907)) (lf 34638710399027) (lf 14967070931) (lf 1153061708313116862)) (node (node (lf 990879889489084556) (lf 136353804124246) (lf 990879889489084556) (lf 990879889489084556)) (lf 680003) (lf 53332488618016) (lf 3178813)) (node (lf 25841275035683) (lf 1695949) (lf 136904835899593) (lf 12885426183))) (node (node (node (lf 95118293082253) (lf 102266124582956) (lf 95118293082253) (lf 95118293082253)) (lf 11879702695) (lf 14832836821) (lf 16779067602)) (node (node (lf 1745029) (lf 14362001475) (lf 1745029) (lf 1745029)) (lf 68723839311917) (lf 12839492372788973043788) (lf 3187075)) (node (node (lf 12819095703) (lf 17047683192) (lf 12819095703) (lf 12819095703)) (lf 125907840344261) (lf 106993846205060452603936802) (lf 3211591)) (node (lf 127005875314855) (lf 7315497029) (lf 16040960235) (lf 15301927012)))) (node (node (node (node (lf 1335431) (lf 116558433779736) (lf 1335431) (lf 1335431)) (lf 32438613270563) (lf 1712335) (lf 7315497005)) (node (node (lf 1302663) (lf 12214460470) (lf 1302663) (lf 1302663)) (lf 3959840803) (lf 123709622509781) (lf 16846119099)) (node (node (lf 18143619768329) (lf 138551887888456) (lf 18143619768329) (lf 18143619768329)) (lf 140200686117039) (lf 9298154428528259072156) (lf 3244303)) (node (lf 123708011454621) (lf 40136939708425) (lf 1062977070778040516) (lf 3244383))) (node (node (node (lf 1613957) (lf 1278031) (lf 1613957) (lf 1613957)) (lf 1053944579064430763) (lf 1008921229322191048) (lf 1135037413527748780)) (node (node (lf 11879456905) (lf 116560715481146) (lf 11879456905) (lf 11879456905)) (lf 2039991) (lf 9150593986187708924056) (lf 140754468946140)) (node (node (lf 102814874558611) (lf 2080847) (lf 102814874558611) (lf 102814874558611)) (lf 4362584096) (lf 140202699579551) (lf 3195173)) (node (lf 124256223805603) (lf 7969930299079227113608) (lf 131407143526599) (lf 10200743943))) (node (node (node (lf 40133852274697) (lf 109962437656616) (lf 40133852274697) (lf 40133852274697)) (lf 1062946280693907596) (lf 14698569875) (lf 901200)) (node (node (lf 10537345171) (lf 125357211287616) (lf 10537345171) (lf 10537345171)) (lf 4501284810151336230938) (lf 16846119067) (lf 141304359002305)) (node (node (lf 4228128799) (lf 126458870415456) (lf 4228128799) (lf 4228128799)) (lf 1728707) (lf 8302034753247350751392) (lf 3309885)) (node (lf 56628003282983) (lf 1794255) (lf 1049465172316979368) (lf 1597575))) (node (node (node (lf 112711552966797) (lf 109962706092076) (lf 112711552966797) (lf 112711552966797)) (lf 12819226795) (lf 52232641372183) (lf 16712016089)) (node (node (lf 30238247673875) (lf 15301640259) (lf 30238247673875) (lf 30238247673875)) (lf 1423205656265465900) (lf 139103053766869) (lf 3252619)) (node (lf 1318945) (lf 125907840311429) (lf 15772475619) (lf 3195211)) (node (lf 127005875364007) (lf 14027432133) (lf 16040943843) (lf 16644104312)))) (node (node (node (node (lf 873787397950718084) (lf 126454038577176) (lf 873787397950718084) (lf 873787397950718084)) (lf 10994736874783114616866) (lf 1712209) (lf 110016824868412175078228012)) (node (node (lf 1695919) (lf 123157516910646) (lf 1695919) (lf 1695919)) (lf 30239992635415) (lf 136904298930391) (lf 68727732019261)) (node (node (lf 17593863946248) (lf 14362001487) (lf 17593863946248) (lf 17593863946248)) (lf 140200551866551) (lf 53332690001951) (lf 3211543)) (node (lf 8265006124671624741008) (lf 40136872591368) (lf 129757943210180) (lf 3228003))) (node (node (node (lf 319495) (lf 15033663584) (lf 319495) (lf 319495)) (lf 59926403964965) (lf 5839167571) (lf 7449927727)) (node (node (lf 14027202705) (lf 126456320278586) (lf 14027202705) (lf 14027202705)) (lf 2040001) (lf 8255152219) (lf 141304358985919)) (node (node (lf 981871590655615122) (lf 125358553464916) (lf 981871590655615122) (lf 981871590655615122)) (lf 17248559295) (lf 1843297) (lf 3211559)) (node (lf 24741763391493) (lf 647245) (lf 1044962122311188646) (lf 11274616839))) (node (node (node (lf 79791760605864921497911300) (lf 117659019165736) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1433647) (lf 50583239802948) (lf 1007667)) (node (node (lf 10537345157) (lf 17047224384) (lf 10537345157) (lf 10537345157)) (lf 105015911211163) (lf 68725987057755) (lf 141304224751841)) (node (node (lf 6375596055) (lf 126459138850916) (lf 6375596055) (lf 6375596055)) (lf 55531042054213) (lf 9445746396616225063072) (lf 3277119)) (node (lf 56628540203047) (lf 1925339) (lf 7449976939) (lf 1695879))) (node (node (node (lf 139271) (lf 117659287601196) (lf 139271) (lf 139271)) (lf 16040583343) (lf 51682885550102) (lf 8389615707)) (node (node (lf 47832447000599) (lf 16643981379) (lf 47832447000599) (lf 47832447000599)) (lf 35738356244511) (lf 139103322218709) (lf 3326211)) (node (lf 35736342700049) (lf 8412670172895966150788) (lf 1876069) (lf 3342667)) (node (lf 1384489) (lf 14832738501) (lf 1941613) (lf 2080903))))) (node (node (node (node (node (lf 286725) (lf 102264782405656) (lf 286725) (lf 286725)) (lf 2751758344) (lf 15906480269) (lf 59930565189677)) (node (node (lf 647199) (lf 138550008840236) (lf 647199) (lf 647199)) (lf 864788446912544936) (lf 122609976631447) (lf 16980599019)) (node (node (lf 118207768879251) (lf 2080963) (lf 118207768879251) (lf 118207768879251)) (lf 11732417495893935505438) (lf 139103053717709) (lf 3326217)) (node (lf 10625756950164884619280) (lf 98531217821735768159698950) (lf 59380406698020) (lf 3342673))) (node (node (node (lf 2483134469) (lf 11544002604) (lf 2483134469) (lf 2483134469)) (lf 102815948431523) (lf 53331750363153) (lf 139104127590573)) (node (node (lf 5435957257) (lf 17047142454) (lf 5435957257) (lf 5435957257)) (lf 34088551759894) (lf 136904298930389) (lf 68727664771132)) (node (node (lf 1253513) (lf 15302516836) (lf 1253513) (lf 1253513)) (lf 9371810785588751548574) (lf 123710025195735) (lf 3277083)) (node (lf 6644080675) (lf 128106595147973) (lf 61029808136231) (lf 3244399))) (node (node (node (lf 1630343) (lf 2080924) (lf 1630343) (lf 1630343)) (lf 486421748125089804) (lf 6107586579) (lf 1076488969238724782)) (node (node (lf 5570256915) (lf 13087801408) (lf 5570256915) (lf 5570256915)) (lf 16711491737) (lf 14832853203) (lf 1153061709118554334)) (node (node (lf 10805813389) (lf 123159664394326) (lf 10805813389) (lf 10805813389)) (lf 1597507) (lf 53332622934096) (lf 3244331)) (node (lf 10773348923201055662114) (lf 876611) (lf 128108608659625) (lf 12214919222))) (node (node (node (lf 1207006482650996740) (lf 138549740404776) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 7449468967) (lf 119311307530437) (lf 2056419)) (node (node (lf 1286277) (lf 1695939) (lf 1286277) (lf 1286277)) (lf 35738222026797) (lf 68725718556749) (lf 1157564758855778496)) (node (node (lf 10671579287) (lf 138553901154406) (lf 10671579287) (lf 10671579287)) (lf 97926681079912863791333380) (lf 7181492323) (lf 3195205)) (node (lf 127004935774371) (lf 7315529805) (lf 7449960491) (lf 15033171975)))) (node (node (node (node (lf 1335429) (lf 109961363914776) (lf 1335429) (lf 1335429)) (lf 15637815465) (lf 647239) (lf 7315693613)) (node (node (lf 1302673) (lf 12214362166) (lf 1302673) (lf 1302673)) (lf 3959873587) (lf 972895731106496662) (lf 17114816731)) (node (node (lf 7895918115861830975622) (lf 125357748158536) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 106115691405471) (lf 9298167940976811344076) (lf 3326221)) (node (lf 123708011454623) (lf 8486466157489704943750) (lf 130307766132963) (lf 3244381))) (node (node (node (lf 13221568645) (lf 1278019) (lf 13221568645) (lf 13221568645)) (lf 129205167055019) (lf 123709085556937) (lf 1135037413930598572)) (node (node (lf 11879456909) (lf 109963645616186) (lf 11879456909) (lf 11879456909)) (lf 1581239) (lf 8265118743802991411352) (lf 141304224653533)) (node (node (lf 1270064574955216914) (lf 16644694136) (lf 1270064574955216914) (lf 1270064574955216914)) (lf 35738289143840) (lf 140202833862815) (lf 3277089)) (node (lf 11476983971) (lf 128107668906181) (lf 60480052314150) (lf 3252619))) (node (node (node (lf 40133852209157) (lf 105564391079976) (lf 40133852209157) (lf 40133852209157)) (lf 130304007577741) (lf 14295916691) (lf 901228)) (node (node (lf 1728659) (lf 116561118134336) (lf 1728659) (lf 1728659)) (lf 67624193466427) (lf 16846151899) (lf 1148555359906676926)) (node (node (lf 1302559) (lf 138552827412566) (lf 1302559) (lf 1302559)) (lf 811075) (lf 141302345490653) (lf 3195197)) (node (lf 30239321546787) (lf 1679555) (lf 128108474212521) (lf 12886007872))) (node (node (node (lf 112710479126669) (lf 105564659515436) (lf 112710479126669) (lf 112710479126669)) (lf 12819243183) (lf 14832804037) (lf 2039929)) (node (node (lf 954848893111255172) (lf 14362894422) (lf 954848893111255172) (lf 954848893111255172)) (lf 1423172670715281452) (lf 123709890978005) (lf 3195139)) (node (node (lf 14966579351) (lf 17047715964) (lf 14966579351) (lf 14966579351)) (lf 125908377215173) (lf 15504023779) (lf 3227975)) (node (lf 100617059360931) (lf 7315628109) (lf 15906726115) (lf 15435874311)))) (node (node (node (node (lf 1335443) (lf 117657945423896) (lf 1335443) (lf 1335443)) (lf 58827831877675) (lf 1695943) (lf 68726792429645)) (node (node (lf 1433735) (lf 13893025846) (lf 1433735) (lf 1433735)) (lf 3959840787) (lf 119311441764553) (lf 9372081034554964132026)) (node (node (lf 17593863946248) (lf 17047289928) (lf 17593863946248) (lf 17593863946248)) (lf 140200686117023) (lf 1826911) (lf 3260687)) (node (lf 123708011454609) (lf 44535120453641) (lf 129757943210210) (lf 3277151))) (node (node (node (lf 1105927) (lf 1695900) (lf 1105927) (lf 1105927)) (lf 1053944578930204834) (lf 941365585509941392) (lf 1957999)) (node (node (lf 14026940553) (lf 117660227125306) (lf 14026940553) (lf 14026940553)) (lf 12953510057) (lf 1794139) (lf 139105000063196)) (node (node (lf 120409073885339) (lf 2080975) (lf 120409073885339) (lf 120409073885339)) (lf 4362567712) (lf 8265145767599913156766) (lf 3227941)) (node (lf 24741763391523) (lf 8560262138234951729288) (lf 131407143526567) (lf 10201653272))) (node (node (node (lf 40134926016521) (lf 11274936360) (lf 40134926016521) (lf 40134926016521)) (lf 1062946280693907596) (lf 8043744303020015894674) (lf 884816)) (node (node (lf 1253523) (lf 126456722931776) (lf 1253523) (lf 1253523)) (lf 4501284810151336165402) (lf 9224371956933029675162) (lf 141304358969569)) (node (node (lf 6375612447) (lf 136354475212896) (lf 6375612447) (lf 6375612447)) (lf 1859779) (lf 9445746397716005191840) (lf 3326269)) (node (lf 56628540153895) (lf 1925327) (lf 1117020816129196200) (lf 13422878792))) (node (node (node (lf 918820095555379332) (lf 11543371820) (lf 918820095555379332) (lf 918820095555379332)) (lf 16040452267) (lf 51682885648454) (lf 140754200363224)) (node (node (lf 47830433718291) (lf 15302418532) (lf 47830433718291) (lf 47830433718291)) (lf 1564735) (lf 121510733455517) (lf 3260675)) (node (lf 35736342749209) (lf 125908377182341) (lf 15504007331) (lf 3244363)) (node (lf 6715398561535624495238) (lf 14832771277) (lf 16040943787) (lf 16912449543)))) (node (node (node (node (lf 1089541) (lf 136349643374616) (lf 1089541) (lf 1089541)) (lf 10994736881380318609451) (lf 53331750395977) (lf 139104127639781)) (node (node (lf 927837191354318982) (lf 125356540198966) (lf 927837191354318982) (lf 927837191354318982)) (lf 34638307581975) (lf 123709622509721) (lf 68727731888189)) (node (node (lf 2147688456) (lf 14362992726) (lf 2147688456) (lf 2147688456)) (lf 140200551866543) (lf 105784551419033653416149022) (lf 3227927)) (node (lf 8265006124671490523280) (lf 43985364631560) (lf 1892455) (lf 3309923))) (node (node (node (lf 581639) (lf 15302099044) (lf 581639) (lf 581639)) (lf 59927477723173) (lf 6107603027) (lf 13503516619794991923246)) (node (node (lf 7674638256168252833928) (lf 136351925076026) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1384601) (lf 6241869851) (lf 141304358887647)) (node (node (lf 981886983952621714) (lf 126458065109076) (lf 981886983952621714) (lf 981886983952621714)) (lf 12953460897) (lf 53332690051153) (lf 3227943)) (node (lf 55528357437477) (lf 745549) (lf 1071984270166769830) (lf 11275395112))) (node (node (node (lf 110512261177481) (lf 123156577386536) (lf 110512261177481) (lf 110512261177481)) (lf 3154468903) (lf 6174711890) (lf 811091)) (node (node (lf 1286297) (lf 13422362691) (lf 1286297) (lf 1286297)) (lf 104466155389082) (lf 68725718605909) (lf 141304224751809)) (node (node (lf 6375858207) (lf 136354743648356) (lf 6375858207) (lf 6375858207)) (lf 46734143692805) (lf 1859683) (lf 3309887)) (node (lf 88858040197222780681601030) (lf 1053962173398220994) (lf 7315742819) (lf 14227767303))) (node (node (node (lf 253969) (lf 123156845821996) (lf 253969) (lf 253969)) (lf 97318524526761) (lf 119311441748167) (lf 8389615675)) (node (node (lf 47832446984211) (lf 16644595832) (lf 47832446984211) (lf 47832446984211)) (lf 35738356211759) (lf 123709890928797) (lf 3350935)) (node (lf 53328528744465) (lf 1630279) (lf 59930162520133) (lf 3178833)) (node (lf 22542605918217) (lf 15906480325) (lf 7315742821) (lf 10470227992))))) (node (node (node (node (node (lf 286739) (lf 105563317338136) (lf 286739) (lf 286739)) (lf 11879653543) (lf 8707854109071898083468) (lf 68726792478765)) (node (node (lf 647215) (lf 17047060524) (lf 647215) (lf 647215)) (lf 797232803100295312) (lf 122609976533143) (lf 16980599003)) (node (node (lf 118209782145171) (lf 116561655005256) (lf 118209782145171) (lf 118209782145171)) (lf 11732417495893667069982) (lf 121510330736797) (lf 3178765)) (node (lf 10625756967207516225552) (lf 127008023060679) (lf 55531914428452) (lf 3342675))) (node (node (node (lf 4630814725) (lf 12215091254) (lf 4630814725) (lf 4630814725)) (lf 129204227498147) (lf 5436416017) (lf 130307497500845)) (node (node (lf 5436088337) (lf 105565599039546) (lf 5436088337) (lf 5436088337)) (lf 12819292327) (lf 136903762026697) (lf 68726725247036)) (node (node (lf 1269787) (lf 15435874383) (lf 1269787) (lf 1269787)) (lf 9371810785588483047582) (lf 140202833862875) (lf 3326235)) (node (lf 2886000675) (lf 128107668906183) (lf 60480052543558) (lf 3285391))) (node (node (node (lf 1122313) (lf 94569274638376) (lf 1122313) (lf 1122313)) (lf 486421748125040652) (lf 102157552558725185994768402) (lf 1144045712696787118)) (node (node (lf 369322658980085779) (lf 109964048269376) (lf 369322658980085779) (lf 369322658980085779)) (lf 1116998272919339160) (lf 16846135515) (lf 1153061709118554302)) (node (node (lf 14832378013) (lf 125358687682646) (lf 14832378013) (lf 14832378013)) (lf 565315) (lf 53332622934048) (lf 3309867)) (node (lf 10773348923200854310916) (lf 876635) (lf 136904835915977) (lf 12482723847))) (node (node (node (lf 1207006484530069517) (lf 17047027752) (lf 1207006484530069517) (lf 1207006484530069517)) (lf 7449600047) (lf 14832804051) (lf 2056403)) (node (node (lf 14295474309) (lf 14227767363) (lf 14295474309) (lf 14295474309)) (lf 68723839311931) (lf 12839366271999406669900) (lf 1157563659344150720)) (node (node (lf 12819095707) (lf 17047535718) (lf 12819095707) (lf 12819095707)) (lf 97926681115943859833552900) (lf 6913024035) (lf 3227973)) (node (lf 100617059377319) (lf 5436448781) (lf 7181459499) (lf 15033491552)))) (node (node (node (node (lf 1597573) (lf 10201194520) (lf 1597573) (lf 1597573)) (lf 15637749897) (lf 778319) (lf 8389501005)) (node (node (lf 1433745) (lf 13087719478) (lf 1433745) (lf 1433745)) (lf 3691405347) (lf 999917878962077846) (lf 17114816699)) (node (node (lf 7896026202252887867526) (lf 126457259802696) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 140200686117051) (lf 8265136760400524181660) (lf 3162383)) (node (lf 106113677893777) (lf 1646665) (lf 130307497681093) (lf 3277149))) (node (node (node (lf 1155205) (lf 1597596) (lf 1155205) (lf 1155205)) (lf 129205167022243) (lf 123709085556881) (lf 1067481769849749676)) (node (node (lf 14026940557) (lf 12482895930) (lf 14026940557) (lf 14026940557)) (lf 1499305) (lf 9150593986187843240088) (lf 1153060609606910172)) (node (node (lf 102815008792731) (lf 16912449615) (lf 102815008792731) (lf 102815008792731)) (lf 4362584124) (lf 140202699612375) (lf 3326241)) (node (lf 15235080355) (lf 128107668971721) (lf 131407277777123) (lf 3187075))) (node (node (node (lf 40134925950981) (lf 11274838056) (lf 40134925950981) (lf 40134925950981)) (lf 96768634470540) (lf 14698602707) (lf 7382859856)) (node (node (lf 10403111059) (lf 117660629778496) (lf 10403111059) (lf 10403111059)) (lf 2287666513556575436826) (lf 14967070875) (lf 141304359002361)) (node (node (lf 2214846491) (lf 17047404630) (lf 2214846491) (lf 2214846491)) (lf 1614019) (lf 141302345490593) (lf 3244349)) (node (lf 56627600613411) (lf 1794253) (lf 136904835670185) (lf 1597447))) (node (node (node (lf 95118293049477) (lf 11543273516) (lf 95118293049477) (lf 95118293049477)) (lf 16040468655) (lf 990910679573217476) (lf 17249018089)) (node (node (lf 1237015) (lf 15033172035) (lf 1237015) (lf 1237015)) (lf 1423205656265465914) (lf 139103322218715) (lf 3219847)) (node (lf 14966841503) (lf 125907571875973) (lf 15772459235) (lf 3342663)) (node (lf 127005338427555) (lf 6241755149) (lf 16846266603) (lf 15436144742)))) (node (node (node (node (lf 1597587) (lf 123155503644696) (lf 1597587) (lf 1597587)) (lf 32438747488291) (lf 1827023) (lf 68726792429613)) (node (node (lf 1433759) (lf 116560447045686) (lf 1433759) (lf 1433759)) (lf 1499191) (lf 136903762043093) (lf 2072701)) (node (node (lf 2147688470) (lf 14227767375) (lf 2147688470) (lf 2147688470)) (lf 105015911309487) (lf 53332690034775) (lf 3293455)) (node (lf 7084274890716363292816) (lf 44535120437257) (lf 127558718603460) (lf 3318163))) (node (node (node (lf 73735) (lf 14228357204) (lf 73735) (lf 73735)) (lf 1053944579064422562) (lf 1008921229322190992) (lf 7449960551)) (node (node (lf 11879587985) (lf 123157785346106) (lf 11879587985) (lf 11879587985)) (lf 1581225) (lf 6376104027) (lf 140754468831452)) (node (node (lf 120409073901723) (lf 117661971955796) (lf 120409073901723) (lf 120409073901723)) (lf 12953575601) (lf 9371954918371161129118) (lf 3309861)) (node (lf 55528088969251) (lf 8560262142083443769480) (lf 1071984270166999238) (lf 1277959))) (node (node (node (lf 40134926082057) (lf 13892911144) (lf 40134926082057) (lf 40134926082057)) (lf 129753983303820) (lf 1744981) (lf 1007715)) (node (node (lf 1286291) (lf 136352327729216) (lf 1286291) (lf 1286291)) (lf 4501275802401721630746) (lf 1810525) (lf 141304358969537)) (node (node (lf 2080595991) (lf 138553498501216) (lf 2080595991) (lf 2080595991)) (lf 1613893) (lf 9445746397716005126304) (lf 3211583)) (node (lf 30239724199971) (lf 1794243) (lf 1117020815994978472) (lf 1695751))) (node (node (node (lf 918828891648401540) (lf 13892943916) (lf 918828891648401540) (lf 918828891648401540)) (lf 12819226791) (lf 51682885648406) (lf 2056315)) (node (node (lf 30238650343447) (lf 15435874371) (lf 30238650343447) (lf 30238650343447)) (lf 35738356244535) (lf 139103053766813) (lf 3285391)) (node (lf 53328528793625) (lf 7822338331541218279556) (lf 15772442787) (lf 3260747)) (node (lf 8486285992611741450374) (lf 15906513101) (lf 15772442795) (lf 16912539772)))) (node (node (node (node (lf 872488965) (lf 138548666662936) (lf 872488965) (lf 872488965)) (lf 10994736881380318601250) (lf 5436448841) (lf 130307900350637)) (node (node (lf 1187857) (lf 126456051843126) (lf 1187857) (lf 1187857)) (lf 34088551858214) (lf 136903762043081) (lf 68726792364093)) (node (node (lf 1253527) (lf 15033172047) (lf 1253527) (lf 1253527)) (lf 140200551866527) (lf 12913153249393756454942) (lf 3277079)) (node (lf 1335331) (lf 43985364615176) (lf 61029808365639) (lf 3178861))) (node (node (node (lf 1122439) (lf 15436316774) (lf 1122439) (lf 1122439)) (lf 270240719472721932) (lf 5704933395) (lf 140203773485287)) (node (node (lf 1204243) (lf 138550948364346) (lf 1204243) (lf 1204243)) (lf 2039977) (lf 6376087635) (lf 141304358887615)) (node (node (lf 10805813403) (lf 136353669906516) (lf 10805813403) (lf 10805813403)) (lf 17248559281) (lf 53332690051105) (lf 3309863)) (node (lf 55528088969221) (lf 876621) (lf 1071983720075411622) (lf 11543085063))) (node (node (node (lf 6198790635083801870468) (lf 125355600674856) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 4228243499) (lf 5704925252) (lf 811059)) (node (node (lf 14295474329) (lf 13423370312) (lf 14295474329) (lf 14295474329)) (lf 137451705688234) (lf 53332555767885) (lf 141304224555201)) (node (node (lf 10805829787) (lf 138553766936676) (lf 10805829787) (lf 10805829787)) (lf 55531042086981) (lf 6913040483) (lf 3326271)) (node (lf 88859811084653856798556166) (lf 1679437) (lf 7315742763) (lf 14228185172))) (node (node (node (lf 385041) (lf 125355869110316) (lf 385041) (lf 385041)) (lf 106114751783085) (lf 122610110881943) (lf 8255266875)) (node (node (lf 47832447049751) (lf 16912449603) (lf 47832447049751) (lf 47832447049751)) (lf 35738356211743) (lf 139103322218701) (lf 3178761)) (node (lf 53330676293657) (lf 56630687899719) (lf 55531981545509) (lf 3211601)) (node (lf 2751774756) (lf 13758931085) (lf 8389501035) (lf 92369177608216))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 10201096216) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11342766217) (lf 1695823) (lf 8389501029)) (node (node (lf 9961593105864873607174) (lf 102266795671606) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 864788446912512144) (lf 999917878962176198) (lf 16980598971)) (node (node (lf 118209782210711) (lf 117661166649416) (lf 118209782210711) (lf 118209782210711)) (lf 11732412989545260630046) (lf 139103053717661) (lf 3195149)) (node (lf 106113677910173) (lf 7896134315035445444742) (lf 486444291670442020) (lf 3178845))) (node (node (node (lf 306264566675865605) (lf 12483526714) (lf 306264566675865605) (lf 306264566675865605)) (lf 129205167038635) (lf 6510223377) (lf 139104127393965)) (node (node (lf 360305563516633096) (lf 12482797626) (lf 360305563516633096) (lf 360305563516633096)) (lf 12282290327) (lf 136904298930377) (lf 141304224768237)) (node (node (lf 50031738707987) (lf 15436734566) (lf 50031738707987) (lf 50031738707987)) (lf 1581121) (lf 140202833862871) (lf 3178785)) (node (lf 3422904355) (lf 128106595147913) (lf 60480052543526) (lf 3309935))) (node (node (node (lf 13745036271621) (lf 100066832859176) (lf 13745036271621) (lf 13745036271621)) (lf 130304007577771) (lf 14430150867) (lf 7449976913)) (node (node (lf 1237139) (lf 12885549120) (lf 1237139) (lf 1237139)) (lf 1531963) (lf 14832853147) (lf 1153061709118423230)) (node (node (lf 14832345229) (lf 126458199326806) (lf 14832345229) (lf 14832345229)) (lf 581699) (lf 53332622835744) (lf 3326251)) (node (lf 1368103) (lf 12175328519692063703106) (lf 128108608430249) (lf 12483354682))) (node (node (node (lf 95117487743109) (lf 100067101294636) (lf 95117487743109) (lf 95117487743109)) (lf 11879702699) (lf 14295916741) (lf 1859795)) (node (node (lf 1745053) (lf 14228676692) (lf 1745053) (lf 1745053)) (lf 68723570860077) (lf 12839492374438441861196) (lf 3162371)) (node (node (lf 14966579355) (lf 138555109113976) (lf 14966579355) (lf 14966579355)) (lf 117111747322053) (lf 7181459491) (lf 3293509)) (node (lf 127005338443943) (lf 6241755205) (lf 4501501009324950700074) (lf 15301640199)))) (node (node (node (node (lf 1204359) (lf 13892780056) (lf 1204359) (lf 1204359)) (lf 1400875) (lf 909391) (lf 8389500973)) (node (node (lf 1695889) (lf 109963377180726) (lf 1695889) (lf 1695889)) (lf 3691405331) (lf 999917328870719638) (lf 16846250171)) (node (node (lf 1253401) (lf 136352864600136) (lf 1253401) (lf 1253401)) (lf 140200686117047) (lf 9298167940976811278492) (lf 3211535)) (node (lf 123705863938193) (lf 44535120453701) (lf 130307766132933) (lf 3211615))) (node (node (node (lf 13221601413) (lf 13423050824) (lf 13221601413) (lf 13221601413)) (lf 1053937981860438178) (lf 123709085524113) (lf 1135037413930401964)) (node (node (lf 10805715081) (lf 13893058618) (lf 10805715081) (lf 10805715081)) (lf 1499289) (lf 9150562459341049888920) (lf 140754468946156)) (node (node (lf 120407194837147) (lf 16913129596) (lf 120407194837147) (lf 120407194837147)) (lf 35738289143840) (lf 140202699612319) (lf 3178789)) (node (lf 15235113123) (lf 8560262142083443769540) (lf 131407277777095) (lf 3219847))) (node (node (node (lf 22541666230281) (lf 13087604776) (lf 22541666230281) (lf 22541666230281)) (lf 129754184655018) (lf 14430134419) (lf 7382859856)) (node (node (lf 14161240211) (lf 123158187999296) (lf 14161240211) (lf 14161240211)) (lf 4501284810151336230954) (lf 14698569883) (lf 141304359002337)) (node (node (lf 2214846487) (lf 125359358771296) (lf 2214846487) (lf 2214846487)) (lf 1630403) (lf 9445746397716005191888) (lf 3277117)) (node (lf 30239724216359) (lf 1925325) (lf 1117020816129425576) (lf 1105987))) (node (node (node (lf 112711552835717) (lf 13087637548) (lf 112711552835717) (lf 112711552835717)) (lf 11745452199) (lf 1761367) (lf 17249018073)) (node (node (lf 17044108140563) (lf 15033983072) (lf 17044108140563) (lf 17044108140563)) (lf 1423205656064114732) (lf 123709890977949) (lf 3227907)) (node (lf 8191210140627843104918) (lf 125908377247941) (lf 15369789603) (lf 3162443)) (node (lf 127005875298467) (lf 7315496973) (lf 15906726059) (lf 16643981319)))) (node (node (node (node (lf 1597603) (lf 125354526933016) (lf 1597603) (lf 1597603)) (lf 58827831861283) (lf 1958095) (lf 68726792233005)) (node (node (lf 1695903) (lf 117659958689846) (lf 1695903) (lf 1695903)) (lf 34638307680279) (lf 123709622509769) (lf 68727732019293)) (node (node (lf 1677901832) (lf 14228774996) (lf 1677901832) (lf 1677901832)) (lf 105015911309471) (lf 53332690034719) (lf 3326223)) (node (lf 8265006124671624773784) (lf 43985364631620) (lf 129757741859012) (lf 3342687))) (node (node (node (lf 188423) (lf 14362574934) (lf 188423) (lf 188423)) (lf 1417261) (lf 1728595) (lf 7449960495)) (node (node (lf 14027071633) (lf 125356808634426) (lf 14027071633) (lf 14027071633)) (lf 1581209) (lf 6241869907) (lf 141304358985967)) (node (node (lf 837756402579759250) (lf 123159530176596) (lf 837756402579759250) (lf 837756402579759250)) (lf 12953575585) (lf 9371950412022486253726) (lf 3326245)) (node (lf 55528357404707) (lf 8560262142083443753096) (lf 1071984270166999206) (lf 1278087))) (node (node (node (lf 79791760533807327459983364) (lf 116559507521576) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 129754184654988) (lf 51132995625029) (lf 1007699)) (node (node (lf 1745043) (lf 138551351017536) (lf 1745043) (lf 1745043)) (lf 4501284809600976371738) (lf 53332555817045) (lf 141304358772929)) (node (node (lf 4228112407) (lf 17047486560) (lf 4228112407) (lf 4228112407)) (lf 46734412161093) (lf 9445746397715736690848) (lf 3244351)) (node (lf 56628540137507) (lf 1925315) (lf 1925227) (lf 1105999))) (node (node (node (lf 918828892453707908) (lf 116559775957036) (lf 918828892453707908) (lf 918828892453707908)) (lf 16040452263) (lf 47834259308566) (lf 8389615723)) (node (node (lf 47830836387863) (lf 15436636262) (lf 47830836387863) (lf 47830836387863)) (lf 35738356244527) (lf 123709890928845) (lf 3293443)) (node (lf 53330676293663) (lf 8412670170696942895236) (lf 8634112179769926238370) (lf 3293515)) (node (lf 8486322024707362447494) (lf 14027432077) (lf 9224444023324234498218) (lf 2080775)))) (node (node (node (node (lf 2483101701) (lf 17046896664) (lf 2483101701) (lf 2483101701)) (lf 96218878664867) (lf 6510223437) (lf 139104127639725)) (node (node (lf 1140957193) (lf 136351656640566) (lf 1140957193) (lf 1140957193)) (lf 34088551858198) (lf 119311441666201) (lf 68727664902236)) (node (node (lf 10805780631) (lf 15034081376) (lf 10805780631) (lf 10805780631)) (lf 7084410014100092207262) (lf 12913153249393488019486) (lf 3326231)) (node (lf 2617548835) (lf 114912455614661) (lf 61029808365607) (lf 3162479))) (node (node (node (lf 1237127) (lf 16644276344) (lf 1237127) (lf 1237127)) (lf 486421748125089828) (lf 6107619411) (lf 140203773485231)) (node (node (lf 1812127763) (lf 17047175226) (lf 1812127763) (lf 1812127763)) (lf 2039961) (lf 4501428942933745877018) (lf 141304358756543)) (node (node (lf 10537361549) (lf 138552693194836) (lf 10537361549) (lf 10537361549)) (lf 17248559265) (lf 53332689952801) (lf 3326247)) (node (lf 55528357404677) (lf 745551) (lf 136904835916005) (lf 11543830572))) (node (node (node (lf 7379454317793297612932) (lf 126455112319016) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 7449468971) (lf 50583239802948) (lf 679987)) (node (node (lf 1253509) (lf 1695811) (lf 1253509) (lf 1253509)) (lf 137451705688218) (lf 68725987057749) (lf 141303956119745)) (node (node (lf 12819112095) (lf 17047519332) (lf 12819112095) (lf 12819112095)) (lf 55531042021381) (lf 7181475939) (lf 3350935)) (node (lf 88859811120685952352403462) (lf 5436448837) (lf 7449960547) (lf 14362001415))) (node (node (node (lf 647185) (lf 126455380754476) (lf 647185) (lf 647185)) (lf 97318390276241) (lf 119311441649815) (lf 8255135803)) (node (node (lf 84023517438318590189256710) (lf 16913031292) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 34638576148527) (lf 123709890863261) (lf 3211529)) (node (lf 53330676293649) (lf 98530627489893313900199942) (lf 59930162274341) (lf 3244369)) (node (lf 22542538801160) (lf 15906611405) (lf 7315742765) (lf 94568200896536))))))
set_option maxRecDepth 524288 in
private def p2478461 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fdc49882ab056e228c40f828b039e072c027804914a60a7c18080870e1e1bb43758771000e10f406281270cc2157c1e34a5b87ea0fcc35a4a598d02115c4898903126627c433186211399115e52d8681120624cc4f8845712be188452c89690cc619b42c94a5994b61a04481893313e2115c4af862114b2236436e895708420ad443286630b2e0d5415b839d00aa207a52cc681120624cc4f8845712be188434388bf0cc6296443285930b2e0ff4156820b1146095c17a8a5e94b31a045448a5895230ff42cb4a598d02207c02a832703f219ac22b895f14b60b143548903126627c43108687117e19d43318201038e165c08e811b055205c41798a5910852a0e02a820294b71a04481893313e2115c4af862115051dce36c89568de310841ce46ef8842152222bc68114b621941ac89010fee115c4518a7908ba27440da81bd087a001c15582af0dd6236440f86ed00aa294438c811b02e6040222bc68114b60d6434388bf05161a044328903126627c41ee89010fee24c433a8a7908ba11840da81bd0cb610ec21e8457000e1bbc37887730bf60f1a547c35914f1296e1ac86810d0e22fc15a82ad05762364451881f05160bd414e86810d0e22fc33a8a7908ba11840cf865b08ae17e44218a5b06612a363b983c69517207c544c0db10852a1e21c8458950b15742c04a838d061ad44bb8842950314f408a4a7f86b2162253ec17d022929560668a5494f71574305858294f3161453bc65b08b929d61ac89d094e70d642304a7192ee1ad2537c35508c129b62538a6b8b9219ca534c0550235299e4e6895e94cb0954092820f05a9298e1b785968dd31a1c45f89030d0624cc4bb86950cea198c3fc89010fee24c407380e301b6035435a8941103e00640ce8a5b11b20aac15a86dd114621944ab828b02ea05ec14e829f038e073c0888a530362021c107870d059e1ba43a482f114c306e41014a5b92061a0c499897713e21a5433a866302e205f40b9817912ae29642cb895f14b611741ac8913085610140388a5f910a2976171832c94b7255c1ee89330ff224043fb8931087210f44a68a5b06b20d7c48980070856125c37584050aa21bb403585290e1e026c12c808694b710ec32d84610b02139c2fd87758f1a1bd61e386f50ee929661aa83fd08ba052432f812505a20b5c171820f04aa221252bc07104ad294e14580f101ea001c37586ed0e1e021c0e782ff05390a9e13781ab0469047606386850d2a27dc52a86a9120624cc4f88663023a03b43fc82ad054e2194529801901c6210a529c81f0362083c421811502e205241fe859714a6257a52ac1630275294e0308071110a06ec305824094a3015408b4a4f86da1652526c651072e18cc1bd85bc9497089c12a4a498ad6170c2c94a4788420e6a522c56b070a17042dc419b8b8a066a521c1d3053929063078982947f00dc01c82a0947b119c1ba4a3b8b0619543504a3983a607f251bc0c9098e04e251ac0a503fa080c13080870e1a1ba4393877b030601542144a33810e0c1c3acc7130f4a1d62518c6070d4128be1b7846c945b03843fd4a2b8ad60dac2e085949453038441a4a27816a09b404d476f8dd21dbc1e344578cc2115c2c04a258aba160a511c7af0dd528862138652943f0e2c2e38386943b0b7c26686ca83370e144ef86670b71065e0cb808b0335286e05083309433059c2668534942f10e423a4a158aba169a509c31501362846096831705bd0c56110831488bf10ec26d845e941f1b444db4a0d81ce1fea505c56f0b2528263b883c6862b0c5416e4a078d9a1ac2502c2e31179280e4aa82e910f517962f282d694030c6c18e809a93ff1b3c4fec5270d8d27ee332848893f3088c17049f78d0e1a344b5430b86120c2a4fac27b013527ce41080db0ff908f611e82450bba08724f8c6830d0a0f6a4c6c8391082210c41186cf131927be1888313013527b626f854893d71b3433949e98446093a4f3c56b0b212796311859293c715ac2ca46ad8bf2135435649e187f60fe435649df870a122a4eec6570d452636340898c93b70dac2ca49d9861e1b124ebc34d069e0eca185c30b0135057e135815f0135275618682de93a70ed41d983f106f1274621c845c8e431ebc39049cf8c461aba3a0c7af0e8127361b4859691cf239c00c49cb8fba245c04d49c991521f1c00c49c78d9e233a4e2c2b70576212a4e1c93712821b4c49e49c18b7e19ca4dfc167027126f631c86351377021c1e3870f0f5e1dc24c6c6af0d62187c4c649b98a0e1ac24dbc6810d5d26d6223848a93671a1c33449b18ad6170c2db49af82c6033408449ad889219a24d5c1d30b4d26a60be8330934f13fc27783da934b111c24349a3886e198237ec08700b21c343d686fc934304b416f499f81f204524cec5a70cba0a824cdc06904ad1c5e3b686fb810e1bec38b499986aa11724cbc17d065d265607c81169327001c04386eb0f5e1c3a4c8c0070de21bba4c7c44d091d2636278850307b5262e24780ed053d262621c86b109aa116a4c3c007078e1bbc3d58772930b10e422d451187b214424c1c67b0d411be600386fb0df12606344868b07b525fe0c7818901350f5e1eb801892fb074c2d3897b8cba0a724bcc0f908ed25de27a850907b525d60ec86390b4d25ce23a865f053d25c61b5846c92df0b8c4b6c2f50659) (ReplayFast.packedGroup 6 0xb6a473c4c70d220b82471c0150f7d238611082230f2a026a039c02f00e523760a88a34918700dc529488d9066263200cc7e5003121be3fa888c90131ecc404484f8fe221ba416c7c3109d1f363e5882c8f7f1f7447347b78fc21f323d7c7ed0f5d1eb63db87ac8f571fa43d547a58ff21e923cfc7bb0f3d1e6e3df879a8f331f4c3cc47d1806228f23c4c413143d0f6e3ec83da8ebf1f5c3c4403380661d7a1a7c043069d0d0e3e783428717104c1c5438788260e1a1c4c41307111e563ec87948707102c1c1438188160e021bfc40b06fd0e0e1a3838287030d1c1c0437f868e0dfa1edc7d107b5005e00b83da801b00341ed4015802a0f6a00cc8ef0031223647f80189013202400c486f91f60062427c88d003120b646180188f9b23ac00c47af91ee00623d6c82d00311eae47980188f4b240c00c479f909e00623cdc86f00311e6646e80188f2b238c00c478991c200623afc7cd00310f561ea8018869f0d3c00c4343868600621a8c35100310f2e1e58018869b0d3400c435386a600623aec75f0eb91d4e3af87528e8f1d7c3a3473f8ebe1cfa39bc75f0e6d1cb63af872c8e4b1d7c392471f8ebe1c7a385c75f0e151c0e3af8702878f1e541e340878f2a021a003c795000d1d9e3ca87668de71e9437947818f4a1e02388c7ab0e211cee3d5873a8e671eac399471b8f561c6a3b5c7ab0ed51e163d78a088dd71ebc37547778f5e1e223b1c7af0ec51d2e3d7874a8e0f1ebc383470d8f5a1c3238ac7ad0f3d15a63cd85688e231e642b444458f0a11121e3c777078d021e38a80868e1b1c3404346f78e22021a003c6f7000d1bce3798006946b102451a4aa1806e2a824c6c82d131929061a58aa6943b1a4450e49d785d229024e9c9d713a51bf601a86fc915322bc4544a3d869a28f20cdc49d0335292e30f8a4a943f0d3c50f41df8072077a0edc03903b5077601c81dc888b0d242224569869615a21b1c34506c518ee207863a8a431034290451b881a146a28ec40d0a390d961a2836486c30d141b04059806a016202bc03500ad0e0e01d8382870300ec1c0437f80760dfa214c4090851147e206851e820300dc08040ff806e03fa513c31915b50dd620b8a2680bb0d341ba403d807a0172219c411086510d6208843488631044218410b807e042a084c03f021107de02081f683eb01040fa4643882e190a0f9c04103e514d620a853488a70d442294377869a0dda322c4170c8915de1a985768a6f105429b4533882a14ca1c5c34f07150e1e1a7838687130d3c1c4410d807e043202fc03d00bd2af61398abc946f050451b4a19882a28624d7c03f135d2b564f786d70a561b2456a855496032a8c3514aff8a4e154a57ec3850b692bee21c80f908e92be638e87138e26021a511c00714461c6257bc02503fd1bae375800695eb0d641cc4af3844a093a578c5130d952bbe26f869e82bf02d40af4a6594ca0522576c56f03612bae09582d495d3088c16e4ae78d1e0b72191c22503610c86191809506412b96217855095c7131426086c695c300fc02082a895bf1a3c56ec22705b92b6656c808695b71a343654181810e060456cc70d0f5a1c9a106c20d07612b5e31e86c495ab106431986508e631ebc3984ad3838e0a72568c38509191d661818759010d1c4e3d28712959f131426382de86f30d341bc49a7861a0d02454c8a9134e209a566c9ef013609f41a049fb8a4e125c4fd86c695970fe41f983ae959310bc2ab4511879e1442563c6a3158b195c22c4ac3887211da560c4210ca52afe2b585b493031a344548980957b17cc1174abb8446093255cc22303612ade21f851508e51b9e3d686e7000d1d963d58764956b03c408b47018f561c02559c5730cd12ac6245848d089a14d23bcc779078d2abe2fc86b2955b108c1cd4aab8cce16f2554c35908b92a9e2b18565130d2a9626f845a86570bd41954aa38cae116a550c0f501e2264a54fc2e513052a161ac8a84953b118434f8355153717e42cb4a998a26123a54bc28104fa026a387c70f010d297e2ae85a493e3032409d49778d0204743b8c9410ddb039c421411d8d02240c49989f10d0e22fc34186ed11b204744b482b111460bd442189770ee21ad43138a5e94cf059c09d47718d02210c34388bf0dda236408e89690562228c17a86a70ee11ba607c829e88af1714339411d823a1a0437488650dda2364481893313e20f7434388bf0fee24c4341884312ee036c35a881f0bf21884313895f110a06ec171833302fa05cc1968a350ca5047634086e910ca1bb433584571226240c49989f10ff2198c353884301aa036c0718019058a04743b882f30552071c0d581fd152a22140dd8a66952b01c412a47718d021bb43b888d894b3021c3bd87ad0e191ba63408a950d02210c3438681117e1bb446c82f5152e240c49989f10ff21a0c331820501aa038c00c833103621ba43138a58952f1a0437688d9120624cc4f88687117e1fe433a8663152e0ab4451828b05ea210c06a80e3003206c410782cf05c622143138a56952f1a0437688d90d0e22fc0e38a93152b0ab44514a9385160bd414e4a5984ce08c23b8c6e906611bb634086ed056a2192376c68114b2257c481893313e20f7434388bf0d0619d437681bb110a1dc44214a71823604540278a528ee3189c52b833d14e11bb610181fd1202)) (q (ReplayFast.packedGroup 6 0x2a343b086370ca2192c21085fb06c515ee2bd81c90e23068c0fe457d800a000414986610af72f4c3b78a8d0ec215f4328864b084215ec1b1457d8c72098c388857d03f91d6e49886d1118d0c165c98b63178e1c3c18286570cfa2f3c3c2430597261c4c38e87930e1e021c3ad870d0e922f1c5de8bd1060a197c148845d0dd62bde012804904050c165e3872116c62f5432d84390a422f5c3c283050092045c08d810102562f6c10985dd0bc60bc432482d10a820a6c57b846097b70b5c5ecc29b04010c163908b9316c62f1c375821702562eec16b81a903960c125ebc41f09ba150a5eacb63178e19845e7878517a7177c2ed864a97a30014000829306ad2f3e22d83e708b92f3637a878d09cd146e5df870d0e261e1c3c9851b0872274422d83e709cd2f2e5b180bf02021c64390812a97931c3c5e38005087a2ee422e866106ba157c3c24bc786920d1422e46458b8219125e2c2f706592ed631186b286af2d8c5d98b930e1e1bdc5dc86eb0ed601545288421073a0e6c21e80f306ae0e0c5da8660978705e41984bc182e6056408a4bbf887612d422d4bbd96c62eba053c17b014d2eee14881b303420bc416a4a23887210f4511810097731c3438787610dd610f422d845d07ce0d8a5dbcad903092ed62b1878497670d241a58660814f013c21380a6974b045408d8b6316c2012438787130ec62ebc38e8ba502012ebe5d7865f05220a4c5d8c45d06be1baa5d7cbad17532e645d48a78975b06d40de86eb087a19842be845c97572e642c48ba986ba1e125d2c43d08b6117426e8362807b00f442b886310c22e945a94b1d90aa2c725d3c0e30f3d2e963668864974318245464b1d801a005c00a879e807b2c7401e896717370ac44504b8582fa0cca01ecb1d170a00f25ccc5fb0abe160a5b1c43b09ae116a01ecb1b007a2d8a2c8c3690b8216425afc1ab055100f640d889f11762e6c01e883e8d4f160c0fe855b038e16da01ecb991742173c19386a717322e8401e46a792561a0c34286a7162e01c40a480d502762d7c5d1c09513a7022c143403d92b6258449e881b0fe224ac35985f90c3e189c58b8b4f01c62a1448789690d9e254c0be803d0cd206b419882f3055203b453e403d889a133c1c584ad0292274c034803c974324ac5d086830d0a2c5c0388149169e035452a813b03de05941544ba192561acc30f8627162e2d3c2b981ef036219a412484cf02912e6640d832711762e645cdcb9b11012e7e341861b0d652e765a7883e97370b8c199817d12d21b3c4a94b999256188c35986630d061a142cb8b1700620ff412a825704ce08d41438013011604ec0a480ea91c700344714b97838e2e5607682a896a323245a84b23801a2c8a5c9c037006a045a5c2cb8516352e460dd8582971f17a43214b8d82fa20e25c5c893002e003400a882c971310843284b85963a0ac45c24b878ad616fc2c94b858d9a228a322c3850ad629142da82770c8a17a42c94b838c162b025c0c26d0c852dfe26b84dd0ef12df62fc8b7b8c66192a5bcc4190aa92dae2b586530ca217e431985910b6a0d545aac37b072d2c7658e8b5516d6259a5bbc6f70ed60e025bac1d30aba16a25b9c0f915f62a0422d4b71893a29aa5b5c2b911ad2c960068b2496ab2c745aa8b6a96df04745b6c6d10d612dae5b18b1a96d31a143584b17801a2c5a5b3c0870e261d143918b65843204ac16b4b6391aa1b444b44b61809e05ec08d4b5f9256295c00b8b4e95572aac2474b5d823604540278aa096ab2c745aa4b5b809207fa5acc43d01e2031259ac00d16692d5e21e845a96ab0ae436d88cb16a704743584b51802e005400687cc8db71b6c36688d8963b2c7414a832705892d3e07180d5109d2cae57d88b2964f22bc5934b1d96562c7445e4b338c1629fa35dc48d09161aec5994b458b8a12743394b1d927e0bd4145881d163a1ba4521894b12c6127424c891112aa2d145a6c0550de12d161aa835912ba16fc4f14b3d81f2294258ecb3d05ea0a2c40e86e91486252c58e896300aa27044ae83590de225542a9852712d52cf617a881d12d61b4c597c9a912a92cae5978b2b115e2ce4593cb3d164d2cce33385b496572d144078b33167a2caa5a2cb4516352d2e027811a969303543cc4b4781aa1efa5a2c6cd0db20bd45a1c9a912ad2d0620f89ba967f0dec2464b3d8d621ad434186850c4e003259dc14901aa04ea59cc6cd117d2cde0be8a68966b005400b879a965f2cbc3ff896f10052cce366881e965f2c6c36c86cd117e0bd45974b318bf2194a597ca5d135221ea596cb1505392cae35886b50d061a143138017002a2022594c38507612c9e35886b50d061a143138b25802e00544e44b23802e00543d64b2186aa2c7e21b845c963b19cc58d89630b8a244258dc9770d612c6602a8a4691c7005c4714b15839e2c52581c2ff16052c5e00b8015109d2c560e58aa0962706ec51c4b1186b61182587c2b910512c362058717070529ee0dd8a7a9617208c1718826961316fc2b58b078b2a164c582c3fb00b92c0e1458aa7839e0a72529c63d0b6928f6429884d132528d61a1875f1325287e2ac86bf0aa128261118ae7002d263634884d2862f04b418b82da92070c6447fc68d05b923ee34689d491d709f414088ea91ef157c33048f38ac21982477c60710b923ae185809b025a) (ReplayFast.packedGroup 6 0x22f446b8c0b180f25ac36b8c0712a9302e46b896b0dae25545b18a5498132ebc3874c0782ea300c08a4c0586020a7a601c0f5012930063d0863a94ab24b447e87f318022e640fe8203009e295430487850e1e073c04a4c01925a23f43f981bd036a2eac3298427125a23f43f9864b0ca6107c5f2843d08b6150453880958556228201ec03d034a207449f88bd125a23f43f9866b064e2cb437286e10a72210404a895d01c6035411c877790de06742b7877704ce0a94344861d0cd22c842cb42678c4a099a3bbc4b30d1619a421b845d06aa2bdc2cb85f90eed2d7e5af8bfd88760722093c67f0776015402784290efe1dec4c8870d0526049c17b825f05ad2eae30485fb0afe1de44e9c6f911e710f422e40958af2069401e881d117a24fc420866b064e1b843728539165a24bc49688fd0fe6025447984b30876072407180d510de099c00b86891755099e0388a57152a052413389d30275072633f83c507762a0c0fe82030092013c5fe865108521dfc3bd870d05ee0724198899102220a4c5ffc12701892ff613180870dee1e9c31d859f039a19845fdc29313212f5e325865304c6296652c84289757038c06a845d10de15fc2ba82250c9618cc2fb48f391e62e6454181fd0406013c5afca550c121e143be870f08522f5a52ac64b1756098c38748f3837a06d411c87878eee18242fd857f0ede11843c384e68eef192c329875b11e62d5c5f242a5925e005c006801510dd025601e866b0dc21b942fc864b0c660a9434486b90d1618a4201814901c6035452a813b10de02540458287049a2d7c16242a5854a18a41e684030292035409d852b02ca1b2a152c3d90bde17ac07180d510de06c416282a50d9619a42938452834b06944088b1b0eee22c25fcc8e3122e01c40a480d501c604ec3df809501160a1c5f647778eee25025f1c2ab1129238e48b88e28eef245448b87db0d021b4436788cb126e2e140be8be305c60cc443b82f305ee1acc2fc86270c3e2884329864b0e1e107c31987770d96144c2a284e90966238a0d2c1a516a52fde341868516a12f2617986c4834b06945e488a50da222fa5fac1b50b052fce06a80e313912fc60ba8bef82ae045211cc04f04712f2645f86cf116a200c0be83330662047445688a70f8a1acc2fc8a210c96099408a811b02ae0124519870f16ba2c543a581fd03660bba0d2c1a517912fb652b8016979b2f3c5e64bc9903e047436886cf102a20143fd8be3101a1ec44038b6317921acc2fc8be91442194c325841f17ca2fac131870f0dee1c843c2873b025619f431a85e303be0a2c17a82d697d707f400f820097d306745f3c0d501c620225f2c6eb13221c3c31b8a8c979320343d88aaf17912f8e17c817706612f26329842114422d8c0008293087a116c2a0833106660bdc16582f917912ece5d9828b11152f8626b854497bf15942d44bdd806e00d408c41a5834a013c5b08bd5138e08e60bc811a834b06945ea8239138d2f5636886dd12ad271e4e388d884732cb411c8bd18812103c3284b2d85f205cc1984239823a08e435985f915f3194c3adc3e107be11822f2cb93022a046c198804905ee2be4596423997262f1c08e875b0472197c32b843b087a2f4423085e505ee1acc2fc864b0c6e097c3bc82d70e4a04aa2f2caf717261c3438985e50e3a2cb45284239978e047422d845d15ee2f441e2867f097608e452e86b30bf2192c5ea825f04c60b5c10082910526015437385e497ab2bdc08e870d010e1cbc2f287a700aa0d64541863b040207340e2423995ee0bd417b83290e1a021c387872f0e7a179402a8359150608040cf86eb03be0714149866105aa167c11c864a97a323cc5e84ba58f4e18ea479c4e70f1a1c4c31b86f48eb72e4c534833105ee1c342f2c6b30ef617e4178c4290ca50b4e1a883530cd10b36328865304c615fc0fe41a596c62e4c3ad808302ea29a408a811b02ae056407781550092151426e8331178e0b4c32c86550cae19f422e87790ede1d4c37c876106c606d42c1860b03fa0bc40d282cc85a72f1c169865f05ae0b442f287790426085c17880070ea117963a986f904220bc2169cbc708ba23cc2f2829113221b9c3a6876106c62e642fd81bb05e20b4c2f1864a8bcb179433048f38ef21dbc37c8761052223cc1b1475b8eb605f45d28bcb85ee0cc25d2c11d17492eee204840d0a8d2cb632f8439087a040417a8b2c974b05f408d804914d22e4c5e3833306620bd416586b30bf2192c329840f083e1c343878ba50ec22ef41b189d08eb72d8c5e3811d0eb60c145ea82150f0a15f620f84dd0ca60fa61f48460842b2f6c5c98b63178e1da42be86590caa195c22e8bcf15ee1de43b7876106c62eec5e5864b0df215fc10a81c903512f6e02a842104022f5e131865097972d8c5e38bcf0ede1d843bc875308ba2bdc22d83631776194432585410afe182c08a81fd05e202fc12d826105992eee5b18bc7179e1dbc3b0845d15ee0d8c3bc875308b6099431c825f04c60a741c081fd0afe06ec32982f10a7615041668473179604522bec78f0e322e4c5b1857b087210f42908bbb17ae01242be4bd58c6e2f46557864a8afb2d8c5e3857d0ef12eee08b8201039e04022bec7530e4a2d8c5e386f9039207f40958bba8af72e4c5b18bc708ba2f3c2be8af70af6198414889910dce))) (q (q (ReplayFast.packedGroup 6 0x1dbc3968761186230ae0278bfb18422bdc6154c31830a30840a78a50985f2f1c5c9867b0d3e300c26d8bf90522194c062878517f61df402a842897f30294329429198062e4c32580c517f2178c1488c2d82a2053416b4c298af219ec26f817502f61a7c30685fd17b7309460d8b9308c22d8c5ed4c25881210342a14bdb93761dbc5ed876118412f2e2bc8bcb0c1a17f434e8c25185130ae373872f038a2a0a614cc1b08b6306421d87610ede309e48e86d71261309634e85fd0c1a15e45dd8c1698370d241a28458982f2f1c5b18c1a979719ec34f84df042f136c2718bc71806046c0278a69042e1e143be82f0842f046c027811514d22f745e582910ace085c2f38637182a1c343bd82f0982b055c0aa82d69797046c0278049022a29a45ee80ee94c32f2c60b8c150c1a17f434e8c1f182623c4490876f0ec205d40bd8a6117b6308e2308c2195ee0d8a60bc67b0c0e1a7c26f84db09c6300c60b4c1d947e1f0260bcbf517262f1c0624bcb9796305c30685fd0d3a307460fc43b08b53076478892118371dbc3b08c1994d2046c230804906c5305e5e58c158cf61a7c26f8c13929e1b5c4af4c118ef610a25e5c67b0c0e1a7c26f84db09c62f2c601c409081e19225e5cbf517ba2f1c5e54bf58ac22fd25fec67b0cd61a5446388c10f921b94414853917fa035407187cd033a15bc606869f1806136c27180c58ca6192c0528bf9029e05345288117085201240624c0d8bf21a74604ca6f0b2d300e08d804f0092045453485390f922304463869f09b6138c0774bfd8cf62344303869f09b6138c46888290f92230446380d501c61f340ce8bcb059a194c32580a517f2053c0a68a51085203163bf8991052610f40624bf9830a2edc39486370f092f2e53481150236012402780ef8ca6192c214877f0efa1dec4c8878501de18dc3864bbd8cd61a5419386e50a720722596c56b0e6717042c941c996be24543ee88e50fb60b94193867b14622cb41998939106a05e45e286a10d461bdc38785f90c1e18342fe87330f0a21dc25984b703922fe406a80e30ada0f5c0ce8225038a06c40e38bea96bf0b9433d8b2d066605e45e286a10d4618342fe84db15f32f4456acb93178e26ea439c8730f7a21b44dd4aa79332165a530c92111e21f9c4dd4127807a049c4244a3d892e154a097c44d0cd1049e093886316a6215a093c85710c6049c42586d110c9049e3fe886310ca0474367885b025e2cb45e5817d023629f45b1884d0f72214c38787130df61e4c2f2812700961084377854709ba14843c2843901e628f414885670cc1049e37b873b0ed61c3c5b186fd024e000c010828b05ea03e422e8461053a0dfc32d84dd03ba1e140d2c6350b4904be5578a20824f1bdc37e871b000200844e88100807b00f40d288bd024e04ba52ac5ff13221e1e0248a608bff06cc0e581fc8afb0a7458a829e860b1cbc0e2412f903a235c0978c0305560454450815104db0a2c14f412f927e20744b5812f12aa235c40e893f060a25744aa88d7103a24b447e87f3127e15f444182ab11420a2c13685ff0f0e2a9a136c7f5125e02740278ad513de045c04d834101f209b44a585270d911e1e17f80948bff1bdc387870d0eca1dec5db8af914d2046c21480490ca60d8c2ff845d08761e122bec7f5125e24b447e87f3042a0274140834105e60c3c450828b0dd2290c14f829d1296258c0e381cf162a2914586804915ee0e6448843058fea24bc49688fd0fe62ef44418215013a0a041a082f3061e2284145829f053a0b3458a421595aa2b32097cb630afa25ac46b892d11fa295418282150bae18dc32585ff025e220a3bbc1790ded15fe5cb8118824f0694093893e8af7149c2aa43ef8ade165a1abc3ef00c5084e2958525013601a459d4127903a08e445e8841165a0c9c49688fd0fe625ac1ab812712ba084c44180e301aa1dda093c3570af6049c166c049037a080a093cb2d024e01545288a8306b208040da845d039e288a093c239165a049c5cc8b5f03f9049e0da8787077610ec22e82cd0afe192c5eb8127040115ee1ab8239165a1bec2f28c090af610ec0de81c88bcb195c33e867f179e1de22bdc239165a1c3c37b8357181215ec5fe435784722cb42be817d170a2f2c5b183310236179416486fb0e1e0b2c02486610ef22ebc2b38356980f038c4374bfb8406067c1004bcb82fa2f2a5d6c1df040115ee0da8bfb175900f60d2881d127e22f401e88830af6235c6038c0c981f0a2c37b88c3039e0a82606c96b15f223f449688d70dae25541828b63042a17fc605c6370c952ef630581bb0c962a0c0fe82030b061624131804f0caa0d743878bbd17ad15ee40e8213925a23f43f98a5d05ea2284171833302f22f14596870d0e0a084c04387a70af61d8437d8a5d05e62e1457c87790876072422e81b906c601545288b97972e080257cc61115f1084e1de85ff042608fc12181b900c515ee30581bb0c9628945cc863a807b069440e893f007a235c45e8c07181625ac46b892d11fa1b5c4aa8b63060a15f409785d7042904be4ae88d7125a23f41828bdb122215f410a867d0c6e04bc2bd864b054a196c2fc83690b2e15ac4b181d10b4d08563c28214825f210434582590fea24bc496867d0c6e15ec3258437087217e44a5852d09a604bc54b899b01350c165b083049817) (ReplayFast.packedGroup 6 0x245c47287db0d3a0a4449b83c5013a08544a043c58522231c14583270cf630e425b84bb0cc20b441e282ff176d0a4646384d916c230e210bc9170fba19ec35082e710ee0aac44a88c7051620d434f8327122a23943ed8217126e291c148865308320f842aa8775096e19841e28bb704b2084c4a043c58236045402480f117962c543884291948e0f141de8c0b09ca0a443c64a47809e2fe408d42918e260a4407a84458092045a10bc67b0556225434f891511ca1f6c2228c34818b01ec09380c5119507260718b46818b0b945c281c880f7049c062807b042d24861498363887a19820aac26303f901e603c8aea80f7183430786070bfa17e4193867b17262f1c03d8a6108b6118432f843b087a0d541b1876f02aa1d8461543639242291c2cb415588c21e141e3876f0e521d143b08c19030a02041e18c2d06c6000c10c407b978e183430786070bfa0c9c33d869d09be136c5e883c70dea05543a287350e4601f403d804f17f6080c10c81c513022bdc22e4155978e2e4c3c2815518261ca422e81850cbe05440a6c14d05a1305e31d865098272f1c3c28729172605546098049030a053c08b4c13978e2e4c3c2876f02aa1ca43b0818507860d8a5afc28b010a2d7a601c55f0b012d7e17f857c918f0a2c07a8c04878729440a78a6885230f0c1e0828b118d085e1938291180619ec34f84e309b6137c5e382170f0a2fe4394877d030a053c52882f09677196c2d44aeb809e2fec182c2030dce0c12463c3010af90a461e1867b0d3e138c26d84df064e085c5fc8290818b049c46380c482ab046c08a8a6902a9291e207840b0ab615ac2d289248ebf0354071875e8ac32a342b08990947b1ed441589ba9303197c21e8aea918f19ec5af860711a2231c3518a471051231e5af860f10d6181c46885f90cf61a7441480d501c61f3460988d8818b0314093426780e22cea062c67b0d420b9434f84e309b6137c41487c91182231c10b80d501c61f340ce80c481df149c51e4005800a200c458812701de099c4c08b0084cf305c34e85fd0c0e18345308266982f2604553caa30d3d260626f8267916a1b5c45f40ef81de001445881270c0e22dc2fc88af0cd61a54370860f10d2209c06a8bf30ade2a9c21b866913021a2c1334bbd904e1ae65de8bf281df00144588127114a200c45688a70f8a192c077869b80c21a843528333065a19dc33c84e302e609944dd40ef81de11fe32b869b08b503be45282e910d2209c34a866b0dca1b8434f8c3109b60b1440188a50c9618cc32984190a7222b445387c5115e1f1c14a80ef116e03540718239139211fc45c86350c721e144dd877d02e629a4214447f8ade07bc2de81b10b6e087c2e08213070e154423f847b05521ae455940ef97ea0b3432586530472305c0778429022a1df43c181730f0a18dc37d4c1786b22944534845d029e288a002c127000a204460b8106984f0d7c0de8a78982f19ec6138c170d4530ee0ce8219059d309e3fd8c27181317e434e8607102e302461bc56f17cd309e33d869f182f137c40a86d7103d041e40282e50cf61a8c3fd84db0d420fac5e2880f101a1ec440387b30bfa183c30387790f0a0ccc19687ff102e1cdc17982f505f22004387809d01422f9c1018bfb040215bc0e281c7004a0aa40d889d1043e204c083809a97ff0a2c5214bbd8ade3032532c5750bed291e06a80e3181a15bc3e645678fee24044dd40a78fc623b44dd406182f20cca002c127177a001446585670cf61a8430788770bfa18342fc86a3122a23943ed8835055622541458a6500c2309c14580a709b230e461b81750235230e0ba80f50231159e465867b182e24e415588950ace18342fe869d0346309a221c597120a0d5402a839883470a2c48a88e50fb62d840d181751872110c0e582a102222fea221c17516c217e448a88e50fb6110c08b80f911862fac3ed81d3039e24ec5868b2d148e2412221c28b009204445e5844317fd30e61458c3713761c7e0e7820083470a2c48a88e50fb6151408d871f186e072c25e81fd034619822b3c8cb0556225448a88e50fb619ec34f8567184e30d633d869f0516138426c8c370e5a046a2b3cc27088b2d8439683c50516245447287db022a046c38f80f101f203d402485670afa198417f86fb0889305e4658c17184f24dc36b89408eeb1dd42724c178c0e232c33d8bf50d3e1cb438fc11b00921c7a396c5410ca51c7e48a88e50fb629c45f140058cf61a54618872d14621a8435185f90c1e17f426f84db0cd6303c60b8c39184e2f1c3b787610ef21c9438f8c35000a00040248af717d6045c22e89d1029e197c080812b05360b42002c737178e2e4c00286f8986b067461a4005800a10f40e2845d15060d8a61ccb9314d2045408d8c2702ab01245e387790ede1c7c3b0836308ba274432f843d186e04040ab815505a130de02780490afa0c0417f89ba986b309436b884318670354614c0e30f49309641c80d501c6006260bc86b0dc220a406a80e30f9a304e2b78aa7086e197c532866900e21a243458b50981f304c4684bfd809e045a10bc67b042e1a7a5edc6070bfa29825e5c28b0afa0c044c88c0e94c330945b08c1702ea2f6a396c67b18622ff45308579179630a43964c3189c630be306869e8e5b2f1c61382e7185e17f434e846108b610ec21e8b930ef2)) (q (ReplayFast.packedGroup 6 0x30b42e488b90b8a22ac02a82b1110e08040e785bf116e0b345fd87c5114e22b45e1833102e6209c3878b390dd6039c47988b08b930ac444381d3185a1724455867180aa0802089c04f022517262e488b70aba2c9c45e86070562221c0e982010b0216a4329804506aa0dec20c86710761317e2ec898698bb1a8c35083eb09b22a3262dc32d06660cbc17d817f137531660bf833298af146428a89ba98ab311c2c04c5384020184199832d04c205cc5194c518bfa19dc3504c4f891e313621b845a989710e45524c4986fa0e6a623c6550d3d311602a817d0231310e174832c988307bc1544b3986b2039c4584b2796722c9a063c48b090e05ac0638108987f1c343828062987b10842a34c3b887211ca5d0c5fb174130d6223846c8e971c3c3a582ee9683109c5a04c198cb616925f4c0f90dd2197c23a4b27964e2f6e15e8848977b182c3254b278562221c5f488b5164e22c45de8c190bf230d445b8bdb186f1a1427886b0986b21a458988b918562b044554c2d857e200a615c4a508ad2c9e4138c37115630ac61a88b7187630f44578b270c4e30b261ecc2b186e22ac45b8c3b0c5a0ffc5a94c3b8562221c2f4861f0bd621a40dd8b13117217142db8c39838e07f261bcc2b0bf22fa456088b49857209c45786b50d5e13d42848c2a986b30d435886b50d0a2f6a61ac8af09ea14245ed8b250d061aba616c4f516492fa636c8c2d17d230dc4584be99872129c45586d9186a20344598a7517d222da61ccc350db219ca61bc4a309f230da61acc35187222c436c8b5298731b6427c8c2d0ce230de35888af0cca1a14341846d07f62c92616c6d9185930d62808826985b22bc35786b50d0a1a0c27e8b2498571a0c5924bbd98322c9c30f8bbc98331abc35a8683177930564ba8aa0977b22bc2788bbc982722c4073882698130fe42cc4be9915e2fa4342868317b62c9427e86b497d31ac435784ed17b722bc30d862116492f2e2b585b8977b140c5924baf910e19ec450432f85fa05dc197427784ea09dc3624b87887210f42d48b798dd61da41bf4b0584de2c125afcb2b15d221ba595c13105bd2c160d5822e8e2f191c1cb46038b4e16940e8871706fd0a463018290887f10fc220898695ff08b40d84aeb81ee03cc4c94a77851a0a3c3754a6d81f20a8a530c69f0cee19e43bc4a4d85722292523c665090d0f1630383c506b219542c0463f8c7e1b124f6c05513a7074c10049bd8c0e2a7a4cdc615172120b62dc85b504ee07ca406c4990ce51c961ac85dd8b02196c22c412b859e0b442ee812b0e4a1de23eec6d309322bfa3c6c56b0b7216d432081f300162e1c582859480f320f407180788f032094071882c8e231b4c536469b884e05ec4f646978bbe19822bdc6d70af5178e329864b084e107c4de445189be0bc21e2c60715dd0f0e53b858085e319ec17286a2842f0c0417f86f6842b0b94350410788a219a2053c91d014d031626f86a280f320f406a87ae800b01e44018005024e041c06288b1042a21a43078216842b22c410b82150cae0bc210ac8b10d46137c45a8827115e1f1c10b85f904ce085445f42678502266a10bc2170d49031609380c50cae01e4458826705e31a5c22d426780f2049c40181071162229445688a70f8a068e34d864a818b01e445881271006041c35184e309b61a844528061115a229c3e280c510d2181430a8333065a1e1c3b7877902e61d844dd8261040207f402a81b31842274a062c079024e22c440181070d46209c27184db0d42229403088ad114e1f1411b85fd0ede1cbc5188333065a05cc4dd8bf304c206745f580c4820f01e44588005024e041c23f88031162068c13388688523157c5c842678c1e1a7c10bc65309be106445a8555117e144c15585271656221a0d1c8b110060c9c6188237115a229c175874f0ea2068c34e85fd183e1bd20d1c781034630c445688a70f8a1a7c26d83c71816291c38983c305e1084e1478660834730c426f8bdb15dd053628985271655041e03c8127114a0ba443488271162041c23f8079116222943298419115a229c002812718621a7c26f84db116a15542ac814d0f0a1d543be8513116a200c45888af0f8e19ac45f8527042622cc257825915f6285c1c680f708520c1c5e1414d915e175c45f852b0a4a099c59241078c0e2ef445b40c5838a07f203cc127000a01e40628811029a2034403867b0d4218342fe860f0ffe0aac400828b16061a8c3fd84df09b620541e38be7020e1d1461d414d829a20420acc14f02b215120a6c7fb181219ec17387ff055620046188b0305161fec40688070d3e2fa457784db102a041c14f829d038e068c3bc87250e8e086416b8c150299068e40787b305562004083828b042e068c04e8215103d085e1458c1501fa178c40f88130c92149c5bc41a38ff620343d888070e261c3c3918baf102e30dc5f381b1041e0b5c0a6c0bf0255041e40787b305e60d0440f828104290316083881080f70be40a6832e80f30014093807b018a085c30782ab112a181c49c860d0bfa17e4472867b0522068c1e2804f022e046c10080f1014a071c0e9807912762bdc2b58b2d149a24121e2c937118e0c9c48a88e50fb60f145db8b5f039e2faa1e2c28b122a239408d81150092015407680f90afa241449a894105e627ea148c60f10ee18342fe89150fba) (ReplayFast.packedGroup 6 0x33fc07389f90446284c67b889b049a06c41348287013a257c11185730362071c12a85f912721f9c478819d0d1a0b741798d0b0cb20a3c151833117d61a7c618864b029e343626d8be49a17088c34682dd05e615cc56981b0876f129c2e283b69a13088c2b981ef0361047e0098c41023e042a683c4a7143d34161ff8148965312745944d018446284c12a4cff93f2088c5098cf71a0233fc4ae4d019a02088c34682dd14260c744fa82f3120623fc4fc8cff0446235c43188a1065a095447e87f3044608dc163819d0bf2340c0de82ef0e9a26441478a43053a258c0e385730361340e0fe8583038e156c0d84c118ede3042680c9f90446284c12a8cf312d533fe679825499fb00441118a1319f723ac1264a1393f201c45098a089573078c55c49f580222aec13f89f499f30edc1d885c5071533de678825494c718945314cf18c3a33c2509c223002227e40388069002e0c2c5008575198a1a3c0b28a1319eb09d41924cf38c4e187c00b4cf18c4a005a676c26b19d933be111801104ea0934676c8eb064933ae303858899d31b343408ce78d5e0ffc3584ce591021b4c4424ce391b21b4c4674ce180a62ab266fc4f10a062e2a66ec62319b71a1435949f982661a444fc4cd98cce11242cb859319af172c02e4cd5867e0012669c4df154d23fe18688fe96a714045a94cd182860932667c389091d333609f8256999702ec014805e840f15bc10381b0999308b46624cc782660522184c4df08c1044e0bd811284570c2411582dc998b1a3c1704cc38d22330609982de95cf17bc5734cbf89ea1ac265ec0a302351c76389871d020132ee3098c8189c21a9256ccad903052f5e554895c970f0bcc17a86c70d1a005255cc573157109de13b82a8931b04cc4c6451b8072146a242c08d09090d261a48b86930310ec4c04a238692288a57fc57515fd18c634686890d162c92315c041008616ea144c62b079e18c2141c283011a0a225dccbc71771146e5e88bd6881b103428d4485808612122f1cbd10bc52e1e32d8b8697cb103c5f249818cae2602630c03518c12d062048b4098af103462b4b2780722c9a575c03715d528d60198a3498eb0d1463a443f869210fa511c0371445159e4988566947b20c451e403d83f200f25acc28f16b12bce30e8af28b2315ac2c84b0d80762c320e4c0e703912f9e06d8be6938f2f544e34a538ae2294a59ac87516692c964578b24962f24ac58b48bb8d1e3202039c3fd00e51e2602187888717010c1c5438980860e2200ac5c911750036499800d0029069621d843d0df2069265cc1ab03e906963b6877906fe0692630c04f0092318265bc22705c132d630f86ae8a6b10841cb451183a61e3200ac933002e00543d244858c860e2421785570a9e063c288447d890a11f41d8416d82da132429a4cb3814a193a60ccc1908ed0e9624783a509112f2e2e18bca9963186c357438780860e1a657c6070d3d32b62b981e30b6d31e61ac83c298bb31e462e442388460e72655c03100b9326641d80e3193132a607487ac994f1a3418c86c4994b09e432185e90d5d328e229866882c7035c0748808819b03340b14ca187ea10d264fc0e70f59327607187cc99372af43654c958042325264cc7ab01aa20ea64bc68705bd325605186fc99270fec1bc4c9188da035c1a64c8f8f9a03544144c8d8c0e205a645c6071449322620b84150d85321e4658c8581ce20a20b1c163021500ae0158378964720cc5914c8389be2a945538657181a0312640c6870d220a9213ac27104ea06c263fc68b025d2a462018a90931f0f543db834f007e263a63ec3db002a005c1a8834f0f6e149c24784870936042263dca4d054131e633b86010d4131de32e85828ac3157c2b04c758dce1d841b04c738c820c443624c6d8e761bda0c3c18d030e026a635c0a30ca50d96010836497b7028c0508546895312a4250800496772cec23945c98b922f6a632c6770c0a1a824eec4df13ba2a92616c37d08f1304e3c7851c964f073c0e58992949b07ec08b416b82d604222e4c5c914991e3607c837d08ee197c15046bb8a4e121c2468665089e04240b486c68b93304c3e288ad0562221c63282fd05f631b437d876d164e22f461685c90f1a22ac45f88f3116a31ac35d80f90542074c637c38115851aee3e288ad0562221c63282fd05f631b437d876d114e30b42e4878d115622fc47988b502fa22cc1bf849d0ce631bc0248a7d16ba03b414d86bb17be22e2638cb630a4131be08d8c2c8d770e1435d4c6d985a17243c688ab117e23cc45a8b270d3622f2635c65f154931a621c897898cb319445f4c6782fa318a632c5c9185a1e3445588f31679318e26f854491e7129c4794c6194ee1c3a622c447092a031a5ecc601036a261a59cc6650d8d1f1e07c837d15851e3661682b1110e1e3445887c70946125445a88b301f231123e3c2b1110e1f1c45f8c2d00aa172433986d3116a05f459c47c78f1a22c461685c9117e1f1c24a86730da62cf64d488b48f8f0ac46168887167a22ca3c6cc2d0b922f644d488b5117e11546168055071a0ac444381f9164e22f43e386d30ce612641c38201038e074c45c878d0b7222dc2ad83590c0e16025eccc2d00aa0ac45ec888691e71b4c33945c9985a0ac444385c911721714455805511e62f66100829b022d2ce65ec811891e7)))) (q (q (q (ReplayFast.packedGroup 6 0xf255dccef06622aec48f4cef85e632264998415082e1a04365458787a60f441e48295064e27d40fc858705893186380805693eb33bc46489f518c224bc43a82e9056223bc4494c6198c232224facc8913ea24bc630c6cd126527d667788c90cd607e404c82b1112631844fa81f711de1f641e88097011e0f4c1e482e51646005406a80e30f2a23845764c6199de232434a808f03f20264143866b0fb20f4404b83d30792248c3148607153e00546308b2291df24cc477832c99ef03545914cef99121b544994c8985720ac46444927835607ca48dc9270dd2246a4fac5bf13e932264998099012e105420b86c919121a3418f48ef882a0f2420b88ee99db025c51b82de957705f455d4cc581c62382649c17f0df5318612b824f00da03544704b2983a60a8a55fc413082e198c2de4aab98c2045a493c413082a105c521829d053e249c0e380ed15552aee40783d107a60f242c34a8f837628923eec4d507a20f4c208841507922bbc3ee891e94c319ec17386a094270f441e984150792105c33d8b251413289c49949f98132025c17082db0d1a0ab419249f58826105c55f499385e60cb2477c2f305ea18c436548eb891a246a3eecb2303221552370c28f01e20a822c3c0db164514de06d880e876f142427a8016862f1b4464442758db21404358426b8b8a2bf2058c9f90446284c0738cff04ea02e42b98ab919fa09ac058824d04aa0ffc68980b510ca215c009868d156610dc22987dd154a216a058c275017209ac68083f5001627e41118a1319ee039c6498ab919fa15cc67f824d0362344c0e380b1057e0c5c46588050ce2231459483b7119a312c467431784d6088c509824d017215cc55c8cfd04ea0c5c6808d13016a02c41fa800b13f233dc0738c931a1233fc29b8d17114514de5098275017209ac68083ff044609342b98ab919fa344c05a8149024a0afc04e81b1038e039c0ce8d1505e60bec17e8ae90d1a207c48087f7126225043878beb16b21baa18bc0b919fa27e41118a1319ee342c468426b8172342467e8ab91a0502e61118a1319fe0b1c05c829512060c5c4fa826b19fa0bcc57486630cea095468981b1055e17e404e81c710ca0804350864b17a200d413288d9103e28cc1948bee84d7284c11180b9062e240c13a8cff0d2a039c4fc8cf719fa095415885f907fe0fd437088d912be250419881710a6e344205cc0110446284c67d82750022088c50988eb1576057c05c89f504aa04b468240b9802223ac50989f9044633dc67f82750b0e2aec0af80e710ae217442f8abb04d60f741118237033a23bc4328287017209541ff80db058a15744268853144a1604542802510a20704683873710b6137c53048eb8b0e088c5098ae905b61a3409689f510c9161e0fc827507ba33fc073801113f2088c5098cf7033a093412a8ba30bf20ffc1fa83790362198c16e82e1027a036c6768a01058a02742ad8587100a232c469888911d6334c46748eb8fba341c46685111189161e47585870b0523ae1798817113625644d4894f0fba341c4a285111215161e2c3893b0b020d644868d0719a625422c3c1bd05e6161c44a88eb087a2a9454288991a0e223a475c88b0f821be44458891150a298444784df1a0e22622c3c33103a615742c0834514860a8c4be8975051e00dc0a7840f13250de613481f684eb088c50982551426088c008824d11d6088c008800b13f2005c2ba81b11412284c126815f04ea331409689f50b0e1a3c67b80e706f233fc4688d13016202e45478cef03ee340c4658013156628dc22987dd1652233c1e288c49a07036c1624a8f920623622c3c327002227e400b85f91426088c662812d13ea282417985750bae33dc0738cff1a06346c6848847049a06c46898cef0172057c0e3809d0b0e215c42e87b9109a04940ce80db0ffa0cc40b98b59154e0f0c27184db0c9600945f2458785e6161c32c829c8b0f217442b82f30b0e1a7c26a84df10b6036c50f87fd151e1ba442c4a8f90ba125c54788508b0f215c3dc884d10a6067432e828f0b0e1a7c618835f09b6261a68dc223036209d40fb890310c9340e4fc80171426088c662812d13ea28242ba8d031a3606c413a82b103ed346e68189f9002e284c1118cc5025a27d45048cff01ce33dc19385f90446331409685750d2a27e412681b11a2609d405a80b903ee240c3708a371a3614dc4af4d1b9282344666989568a6f15542ac8537092e25044b28a851225340e4fc8a0905e633fc6858cfd157215cc1118a1304aa344c6818d109a3304441004d1580223444111868d05ba28046858cff0ae6340e6818d149a1b26a44084ceb837a0d7c6754d03813a181c0ce83310ca6192c0d88d03038e06f414e897b0546080432c828f0b0200dc0a7869f068a0f7c1ca8d0d18e9345600882230d1a0b74500809d01ce33fc68586071a1215cc44a81b1038e222c3e0889101b6200468a84e3154d345e44a82230d1a0b7418e82e100262acc2298a3716521f7444783c511313456198817d02e62a9c10084db0ca60154214877d0ef61e14605870c9a2333f455c85731426088c6888d13849a06c413482869a23002c4fc8223142633dc0738c931a1233f455c808d01160c9450483f5049a15cc05881b1038e228c15180db103e0b1407c894d1652343e33889129a17342467e8ab90ae6) (ReplayFast.packedGroup 6 0x2dda681c03700762b0c3ef4d018dc61ac206ec06d0f7d034606e80d099ff036c41f4cfd8d0e1aba06cc0e71279034606880d90f7d33ce06b80e905a533c60188594972b01cc00b8b9499df1a24345801698db00e46364ced8a621b1a56bc68915ad338e345852d0d9532263468b2a98fb27d441f4bf98c4a187458b4bed86d216525caccf710112b3617d832c8f5701cc67b80170f551d1e039874690ab208442a8844957f21ec30f892a9577175c62b4ab18c0e20ea54bc5330d9513ce3588ce70d5e210c279888494271a0436786c28f1316f43c485b6940318f42b885bc93f313d42848b8a93eb13d42848b1693e3186c2cb49ef86320aa204cc455012e02624bfc68b06e61652499c44f0cd1246e344891a925f01cc67b80170f6d24ae67b8073002e0062491c1f117290dce1b9836f123f0f6c67b801706991ebe67b801700e61eba48dc63d13b1245e36889b891df15bc33448eb808a0ec2470c68d0cd1237e00b8798919300fc021848a890b121404d48af926e140441a489392ae140442148758d62187c27a88e290ab13d430f8b1c8dbf338c36f86d512ad20ce1798af08ee720cc3b9896a90671b343698954901f2504366893e8fbb1a044dc416b82d6121a209c549096a14821dbc447082500b601683b6816300b405840b9805a02e23ecc02d19e51f560168cf08f2b00b467f4747805a31f20c3c02d030d1cd60168bec8d2700b454b4017805a005a0afc02d02bd161e0168acc8ad300b45004537805a27ba282c02d15610c2e016830a813700b404d4503805a25fa279c4f50c3e0032254c68d1565105e018846c882b132c3344413892625c2208c4ef080f11344c643e5805e2a4402e43c986aa0eca18fc6870d650c5e43b8bb5127109464b1819b122108662a283e10a8d026649f88410a0a13cc15240978a0e13c42818b22811f161c2a4402d8132025c1288407043200b418f8316805b023c49783c911761ac401682bb101e023c49783c91176232449986cf123e05f419882f307c9101e2038917011e24bc08e802d04a2104404c8097055a0c7c1f2893288232324047892f079222ec67682f3066220cc280891f02fa14da203c08f125e141c41943e5882a105c36543d3814619421e8c6f90ed90c5e0478c89125d023e04788c904a30ad40164007800e1cd40e0408f811e086444982511246181c46f87d5080e1a8432a86770cf2160419686a507ce0bec17e89bb17f20cca047c25107a60f2434a8629064e0b9417488af10ea20cc01687d9012e023c06a80e311c227e416ac13f04a9094612888af05aa0864449425185ca094216ac327005a1f6404b808f11de0ba443a883301aa038c470879513f215bc09f81b1040a0932016c02d10a9094610c896d1125086601682ad10a9068e1be847281871834352402d818621d404c802d119209444f881a3062e0f4404b83d3079208641728b23164a2aec16d82e10d1a0c9210cc02d1192094444981a307a20f4c1e4832d05e60bd44998b250c620b7a061c02d11920c5c128889311be1f54203860f05d2310c35286530666314435082fb05fa0f840528679137500b60d1802d11f624ca039c0e3164500b618b89f5125607e41e883d3079222bc33d8b23005a248c3038072805b0c5c45783c907a20f4c591867b13ea24ac0fc802d0bf201ce34f84d501ce0adc48b8cd50fb900b618b88af005a0b9c43a83c907a20f4c591809901ce01cc005806d046a0952039c91713e209442098097082a0f243ca856f056e164c2cb810906aa01744e883ab11d500b61288893115e0a2c18b867b13ea24ac4f881f9011e105420b86a10d4617e4303860f09aa248c43a802d0186006c3ca856f056e165c407891b05e624cc364833d19aa095c0738072805b0c5c307887513e217e404c83d3033a1e5411a802d04a9030e18b867b0d4218343518c5111be1f5420383d107a60f2459180e7122e136c5468991062e19ec12888930d42183c303860d18a22c0c14588df080e1de41e3874704320b5406180bf0cc20a840e9856884a3094415588c884a30f4467783170d2a0f4c1f282c70d2633f404781f901320c9c1438663142627c44fa892b0822105420b86a10bf2181c307892310ea0cb419986a30b26165c179817109aa1b2437285510952174c55f81ef0f2a08d4017825087cb33bc1e483e499fb33bc18b83c905ca0f92677c9f103460c5c1e883d307920aac4648cfd05ca0ba45918b2519de21d267ec2ab1192105420b832d05e61b2c4994cef95760b824f8c3d107a60f2467b41a387a60f441e48b2301b60f4404b81a313e1331659382a09413183c35041a3858e203c1e48a0903460f96318893283470f441e983c91646068c16e831703f21f6404c8097011e2cac073891701c604f44708875050a183c1a08aa709be247c36b893283470b741e883d307922c8c59588c9041e0c5c46f87d5080e0f4404b8139157621d430782e918ca090c32986a50d422e140d183e50cf21dd255dc7d9012e023c6624a0983f2026404782f305b228244648287062e0f441e983c9188621d4591813f0499282618689328b0f13545574317925e0c5c3408932862f24bc2c388c9062e24ca2c3c92f19de161c4498415082e282455d4c6d98da077a67dc4d513092aee4978abb07a20f4c1e4833102e22c8c28080db01ce)) (q (ReplayFast.packedGroup 6 0x185c6328cb711161c2a031c33302f20bcc16e820f0e8e2404031474785e60b741078747066605f40bc88e91056018a474c2f305be043c59588e9112e03346838da491d30bcc16e820f11d223b403148e999860b7410782370a4e1b2c2f98abd002e0f745e38cb718ca1c2e3bc870b0c1e008a3a3c33302fa05e40b982f3052a0bec65b8c650c2e029c51e85670fbe330c16f82dd025a1d1a3efc8e90fbe26ea30bc4e30c2d1d1e29386cb0be61d1c1ee8ad49c37144c57d4ce5904621ec6728e1698531a34347869112ae2214421800d016213fc0388149019230a270cc88510862ba45958c2880c7183c65b8c650186018a70bc68d19862cac36282dd08a62af470ac1af0cd1384e33a8a088e0b038c16940638ede1c14011c243047e008c0314e118be62c12707c2650c951e3e17e8afb01f21474561878f068e1e1230bc6170d4938365f78a329c1733445d34e0993ce282c03c4d85856236126fbc6d313f912fe33c84db097d350e62880c315a9334615e8d7a8187138c0614cb78cf2364a5eccd7f1105078610f8cd0826b07840d8406f8d1e37da033c00900ce01bc04d81351645161622f85610b0a2f642c04a058d1e32da1fecd4305d22812017c3fd005d35d66ba881c9c0f036c4084e05801e00244044e039a362042700c29d053e07640eb8aa09bff168c151491f855a21821b3c41708da0d9c48f4dfd80c226ea6fdc6670ae632426fcc0bf022937de2f782e09beb131434188e30a1220d26f9c61f1b65378e6f188569be3186c4714def906e2094288883c8c0b136430b86050ef12e5e5cb81169bdb379c49f4deb81ce208a6f4cddb10ed379e07388409bcb0ba415e8ba69923105c6484ca981ae32a26f1c0e710413786073883c9bbf039c41c4ddd9162376e41a8dd9816207226ebcadf19862e526eac7d90d6504ae1f5812a9ba715bc3d64d7585ca35d26e8c2b110011cfe39f87a89b9f184c2c04ad1892e2b422bbc5f5035e15da6e6c21f0361372e561811900aa013c2054d27837629fa067c0cf1a4d3726039801705a533566788b06897f10ec25f4a5986ba18242ee49e58b8627920d2c439034900d62048a58803b00d400e49178d02245a5bbcbbb16ed296601a8a5895b307e466a409f88122b6200ec09f003915861a58560800b07e4002485587fe215266cc3cd19b1102e01d840a93c7170c4f14cdd89ea3372531c56f14c5249e13789269b8f0aec4234dc590762ed44114039806a00e410087b89b87192c32883e30851370653b829e979b2f045df8ad48caf195c5e64dbf8ad630326dec0b91171345601a8d149a2f345c40e4dbb89c6184c34f4db98b262c1c312861d00e536de25384569b2305cc6c84db59b32205a6d9c62d0bde0b840648d3e9b63188459a4daf8d0e36a46d748df99ee01cc46f4b0b961636c46d98dad8d6236b43574db38d061a145914db189fa189c35a4dad8c3e36b26d7c6af0d62339c30d8dad89da2c8a6d5cd3d093227026d4c5011ab902e641e80b910fd369e06a80b11b4b038c3db4d9b9b3619a23bbc1730eed2eb65fd8bac980f301c4204d7d9afa220a6d1c65d0af9360641d8d8110f936861a2834b0b01330601a875b14b122ee45d8cc105492966027805514b134ee69d868f19ed367e41e80b9817201e267fccff10351aa62ab855109da1aa46514d9d8d0e26cc69f8d9b899e0b826ccc0db1075365e1a3834b0b49365621c81a29b27136c3514d9182f21c3a6c7c14119911e563ca8c249b1b35c445a4d8b828e13d401687d9044a09526c4c8a1055a218a017c02f00b9361e4338d85904a035405887809af30ba41728d788e3b00dc38e4d8381920b7a6c0c0b1193104162278105091135ee6bd88809aff21046bec0b1180f03546034d7b9aee20fa6bcc83f110200546bbc0b1169d35d63fd880305d21ffc0588be69ac314246b04bcd979a2a8a6b9c179081935c641c8d6f8162309224ec82b01aa038c1a1416d893a05b25d3c821108a02c406a8ba69adb038c019410196ae04026b5c11b004211826b4c5f51609359e53b857c803b007461f440789ea101a6b2c6a90079358e3138b509ac3188435947838e061e0a6afc50909ea2d426aec6870d61356e20f8be49ab3012408d4d578d62339c6ab4cc789ea331a6abcacf0a19355626e841f0a91354e28484f5172935462b685929a9f14246a6c6270d65352e37c8796982f1e8460b49f18ada27c26a4c0db1045351e06d87ac83bb067c0ee4d4582fe0cc259dc37d167534fe16e8d3f05c1350e44182e510d1350621c843d01fd34fe0b281389a7b0e1c5844d3b826232dc67b4a4b8d0e2ed427a850900da292c0394a1583a6285269cc08b00e934c60de8d309a6f2fac02b4a1984c60a720b6cad113be28640b64d358b8227962b589e4992705dc6494b098b7e2c221e8c3d1070134ce1ae8a8707d6162256cc0a515b12c262b5882d00162c22698c35f0b0934be43e835910e134b60a082e09a5715b42fb4d29841e06c2693c4cf08a505b60b682de9a4b15744cd4d23812e20d2690c0d301be1efa68fc0db1051347606d88389a37036c41a4d1781b6210265cc26f197134560508ad89a23142400641f59a0e07d2685c37d105d342601b803b08f1341e15481ab05b907d615482dd04de07d2682c0d301be1f325bbc5450432135c3c2440b8816) (ReplayFast.packedGroup 6 0x191c2a443b18202021433a8029076210241dcc2e505ee0be41568455021e1a8c26a83b9000a05c419943b98072214c42683b88813021417983b115c20a5408086890052115408787c5115a209c454840906520ab4424857f000a013c28182591c191026014810108aa043c1998171000a0ab442443b18b62021433280290f8a22b4453888705f60bf41dc8329104e038c06a89c9033a045408d80ed01f222cc2938489092e22ac028804b154108e624c86ba82732fe444041018052005417282f705f2021408082b10272218433a8239042909de293866513f6333a09cc2ad020300a400a80850d120bd43458b8b07ba1f04445889105f20bdc172833302f232dc62889ba810b00a404280c5917e0bdc17c88bf05ca240449887f7077102160428029018a040417b82f90cf60b9422a810f04ee05c40bc8cb70d46314406184d5000a04e213bc2e5066504e6156885315a90406042866b00521a5417983270272031401481e5020201f41328261081214e445388ad196e314406186510f0a1df421482ad0ce221220f2c15117dd040601488ad0f8a03141798ae1052a02140878a33060e02740bc87570e360ec408088b304ee07943658633197a19420f2c4550a2615342a5852b142e001404d80ed1092079415442778d8e144c2958a17013603b413b410188de149c36586330ca2192c051869d020204621d8c8a7115a1f141dc40c58b660ec417a80c4876316cc042866b00521a541798327027322d409c8c66871f10643358455021e12b4459843901f22a1c4bc811906aa0e3c1bd8045076222aa2d9c5b31a06185c172867b05ee0be417a8bb311220ee230bc5b31a0600a445688a7110e22cc17d82fd01f236941dc45b385e6149c3658633081e16c617282f705f20bd4448888b0f820ee2207c0290f8a22b4453888705f60bf41dc8409904e0f0632583bf8c0e1ae445b43b9996e31440618dfc810b00a400a82f505f20bdc1dc82f705f20bd404240c58cf60b940628898810b0ac433d82e51122222c3e082bd108e021435043b9913e005433d82e5123e1a8411cc9290fde23e4042c60d0bfa08e46c989ba80ff0ba44ee402980520bcc03f4083923a05f45dd407f92621a341e083bf07720214041807f081e10242d8887310622ba43af45b18c1e193a031c4cd137d00a603182e900521a341d9c8851086066e0588c328053018c17482f31c320bcc03185b30a720ba41948695064e185c41180291b0a066a033c06704ad00a617980630c2e16cc16f80c905e614e41948695064e00a4335819b98c604e62898a2680530ba441182f305ba088411382df15d21eb4033829519a220fc49380310052066c09c84cd099e28745c386690c6619b43378643171216c41d9882e833720fc0878295135e14e417983270116059c5c386cb0cde18cc14386431712095c4178ca1033633e230bc2f30c2e350c03182f30b6614e419483270e1619ac631851318511ede07187b698531a54513c6e50d8d1c2e179806305be0a5416e86170442089c5748b2b0b660ba466889271c16043c14a89af09be038c6bb870b144e1ede4c287b6944f038c5138b370f31289e0cd86428e171b2c2898c668c2f0bcc03182e90652185c433870b11d3341c07681148e172cac709461785e6018c16f812d165604942d982e906520bec17e86171c2621b43de84df0022067404d809d0e1e2d646b586ea8c2f2cac16e82e90452384a2d9c06305d20bcc2d9868d18521fe44ab88851086140c110813d05b516ce03182e905e63864179806305ba0b7c174832908aa043c30b870b1046209441c8227044223a406680cf13de0ab465c85b301923882474c527144e18cc32182ad104215fc32580550bf2181c4178b2d10751c2e174870b10f62ba4612470b96560ba434a810f11d21c2a3a3c633144d1c2e16f870b08de033470e470b90ce330c16e82df064e1c2c43c87470a4e09cc513461780c6185c17982e9104620e416e8227044235b441b80f91b4b0ca408a4d6d8a4e1b2c31986430c96181c6df883a8c2f0bcc16f813d0c2d1c2e50188790a4e1b2c1398abd0022140a30bc2f300c60ca417d82fd133e0b7c0968b2b1986043c14a89af024a0b74174869516b2185c5748c251b4a149c07186cb069e18cc247843708b61a74325461797ba280c43688790a4e1b2c13985f3157a2cd4008819d09fe026c04e842d0dee15444c884970236012c438406385e60ccc0b8817d00c630a470c82f3066605c40be806318520b7416f817902e60b1c22a810f0c2e1c2c519825904ca35b423780cd019e387c41289ef055a32e441085b3144e144c50b8e2382222e5a2d9c5b311c138865138a1d137d387e6148b2b11d2387659588671a0e384e071879a9adb05c40be8c290e1605e41638327021e35b44158825196e314406182ad0f0a20843be8c5300aa370a6b6cc2905ba0b7c66187471852350e59588e995d21e3e3c08ae10e091d1e096887b10f2219c2938ae10d96026c2f98abd166a002c15684ff085a01ac141805f8aa202ec24b805e8e171ef43da8ae9165635b230bc33305f632dc0bc81731a85018e709833302fa05e40b982c705e6018c2378d03196e319430b878f1466096412e861718ca32dc0bc874710561c2a3a3c2df1656043c23780cd05ba08dc3a38ae11a0e08bc07183d68e8f))) (q (q (ReplayFast.packedGroup 6 0x194c3ce87a90bbe18ec2ae8618815f02a401180af005210e41538955108211bc19482f308aa0c9c0878105052a094445e82cb059219846c4855b0cd2289c264892e854f00a442085390052031421c846f125a1fcc19482f308aa043c082829504a222f416582c905ee19846c4857f00aa013c38686fb0ef61ea46e186330bbe1b2c31d85130b3a30ea128c2dd05be103c06680cf055235a447041058052267c45040af815211bc01482f308aa02bc20388bd10820b7464482df1986103c229812d0cd214cc0d78c9a815f00a436985b1173502a6014802306520bcc22a8327021e252c128866b01521a34345868902020ff415282f705f20bd442088a100e236241568105054e1b9405742a7865200a408082f50d1a0ff44208d890cc61a2434582a508aa0bcc17b82f9114204144aa83dd11fa24b43f98633171219443258911084e17e438789cd12ba17ec5e68b76815f255422a86c90a2614c42a2854709aa10640938199015e02d412b83fb187a244423e82a70499041615680e30d121a2c15283dd0d1a1fd408785390a4e13fc09385030afe015401a89110ca6125c2fc810510de087c54a40a98052210412880291296008c054866b065200a417983270a960ab443186e50a72149c36586330afe194432580550bf20f8c4888abb117a0bdc17c803489070b7468381af090619a22a5c02911fa24b43fa82f311420bd417d88bd05ba0b7c0968c07022a046c0ce8229035e026c334809d086e152c55040a98152008a336c66d0dd502a6179802912961b1431986c70a62144c4fe89550fea0ca422a8327021e1ccc1568b891222151432584d50bf22aec1fe812706ea06640548256957718cc16e840f0be609cc4418643177a2cb44ae473380521fd417988a105ea22f416e82730136027401488fd125a1fcc17988a105ea0bec17e88bd0e1e0b7420782df157a1ccc092819d0cd22d6437584370cdb046c2a5c02108b90946014896704a20404203c2b105ea2282128c02912ce252c179810f080e152c42082b105e6228417a88bd05ba322415e82df10c6249c4d7840f110619b4128895c8cdb330c0718abb10de2b9c00b81af07f619b42ca425196262e0c1284abb81c621bc3368a0a8e6706bc603454b80520bcc15888a10d8a0bd445e82dd04e617cc319864317122d1448840238046152c179873315762e341994abb823a1b3c45dc6c50d622b8c454cce711521aba399c73305e6047423784550422031468180611576285c28986cb13f229f445d88b495770bcc1568b8515752d3e62b8b769577216c711833294df1b143588ce70d5e13d4454c5e90d711cce45486cf0e6601842378d03018a00a417d80f915f629f420649fb933e20924fccc9705ba330c06785f304e626cc0d7822f13eb353c35c48a9823a0bcc36386c50a262bec08e88a8937f17cc139864293031fbc47c84d513ea2aec2a2492f8a2614cc2a281611422135401e491f85ba26cc0d78b4e8d730f6c35c48a9904a1ac435785e913f121ce00981ad0cd21324229454b804600a41798873018a22a450b8b8500c2144c01487f305e622ec080854b0d9522ee01482f70819152e2a588bc91530a5407682a91b12071c68c8332911706b40098ca290e700a445080f905fa0bec3f988730a72285c6b9811490e700a445080f914fa25522d8c02905ea22f4080846f05e611544208e17081f038c5af4023881e008c41b85b104231b3c5a94023881e0844011475798e21512108c2f3023a27fc17a82f905ee0b1c0148455021e1d5c570833302e205f45c688ed0fc624746c882ad10b6049c26a821110a721ec3afc0d51b161c12108cb570e421e1c37582111302116a385c44d0e151d5e08e89ff0e672e1444c470b827a134a35cccf71b91193e53789f08c2f06ec0fe440f80460bd4163802908aa043c450840f0d161a2415282ad066605c40be81270bdf21042d9c4ff12a90a9e15382a8881f008c17a82f905ee0b1c5c282f30052252c4aa85270d9618cc450892d0fe61154087833302e205e4386877b055a218c09384d516ae370c38e8a50880f252c4aa8df712cd0ec62968406804700a408082f3004622f445989ff170a22d2011c023052a0ec4014810105e6103c64b833302e605e40be8b8d123a1f8c5088a3304ca192c2fc8a37063d16c65c2894280470ec4014810105e616c464b82dd066605e40be8b8d123a1f8c44c8c8919860bec6c887070fca083c3828795028208b400b887b155e0f7401145b18762103e0148b8512a90ec6014810105e60ec44fe8527081e1b3c365854b8c6624b43f9829505ba17cc1398643055a218c6bf8bd918a62af45de80550c9615cc4ae89110bf21cca1d8c94b0d9e339c35786b105ba17bc1d8440f85e600a408089fd0d9e149c08782df135e1b2c16e85f304e6190c56886331bee0c9c162802902020bcc16f87f508aa21043258651025a22ec2fc8419013613fc035840501c629241bb43b98fc605f45ee43b189da24ba080c6810d1a22f2062c15702b6285a042c6790cee37f2014c029018a021433a80290202103c1dc840f052a1a5419381010cd60ec437280850d1219d401482f30f8a22b431888b502fa137c37788ab0d3e318c34d85f90c0e144c0ad88b70d9228cc2c882590c85103e2d883b1010a19d401488b5081e05f4204c4df15de) (ReplayFast.packedGroup 6 0x3584057895f0ca631e408d8c950785020e000802912d6008c02386ab0bf2047449887f708aa043c1378295055a0ccc0b8817302f2049c163808284df210c2fc89310fee0bcc45182f505f60bf445f8cc305ba2b9c107800d07ba3584313895f110a018411f8243037e30fa023c26f0562011a183c2f3060d00d6000802912d60bcc45182f5117e00d464b43078282325a137c023064e000413782a78a721b8a137c001005225ac08e808f91261aca023c001005225ac17988a305ea22fc64b831f006b05044214023800200a44b5811d08aa0bcc01a8023117e011c033c2e309e5011e0008035170a255a01ac001005225ac5a988428047325c6ab813319ce1abc573800c803f278431089e6803b22d417a8898800300d4000802300521154193810f003a011c29c819700ce0b1c00f82ad19f6049a033c2f30652011c4158bbb17ba0314237811d08aa0c9c0878827192e0b7406680cf13f60a544f782ad11c2341c0fa826f0bea15ac117883b00ce023a0d6c6cf1615011e08e88390d9e262200ec023006a0004179811d035a0a9c108843908de1154128801d008e0b2c16486610ab619a418384f509921acc5be86ca860f11bc22a80d508a5011e14a811d08de0ca45dd8d03018a011c51982650c9617e4177ccfb0d6500760118329000235545dd846f1a06031401a8439023a007416582c905ee2ecc33080470e1e2f4c5a7401d910e00040118035042211bc08e832905e6007457d81050a760e3a153c46f1a060314108843906520bcc48e82a7116a0b2c16482f705ea198444c82ad10b635642bf804f00aa1c3437d877b0f52370c2ef863b0aba15945dc42a7842211bc08e845504a3325c661812d04a106b601a802304220bcc08e801b00020ca44a981ad002a0b8c17b82f51102227c1568861023a23e44948d55054e1acc5da85f912b6011c6ac8a7d17ea2baa153c4d5130209062138548835b0bcc01a811d003600042378455192e033c48f41058ca2151c054c63315e1023e1948a33060e109c510875d0a9217ec5bf401b8d9a22ea000c2f3004600d4000801b005202a414a8327021e065c1948455055a023c16382f705f2049c418883909aa15242138b570e3a0452047c001104e006c01a8001011e008c1948bbb05e600d408e82ad052a1154193810f0f6a011c082882315be0c54120806785e6325c132864b0bf21acc06480eb146e2e8c0334105855a20843da8bbb052a090413282610c9608ec0fe408f85e602a441c401b8002006c00fc2f51049006e000882700022094011803505e600a40548001192e0ca408e801b17a22f7417d82fd1072011c3a5401b97a20ca45ee8125023a2094415883905f60bf45ac80470dee29545ee86fb0f2e115408780c9011e006c075400185e6008c01a80a90652007c17182f705f20bd408e82f300022b84082894301c6011c6aa891908aa035408a8b6305a603b43ef82a91882175c43981eb0c861b2a082c00115c204741568bdd17a204146aa80470e1e0a9c1778d4f01c603545e3811516c60b4c07687850552175c0d68c7f0d710bbe2bf805517a221b46ac8bdd0e1e355407180d5022a2d8c16980ed0f0a06746208bb910fe157431a8602854f2f445ee86fb0f2e047442688450eae353c26a8b7f0d66175c2fc86b90c9618cc671410597a22f7408e82ad15c2216c43d857f1a9e013c02a870d0ef6370c3198ce30d72187c3af86b280030474193889914de1b3402388910f821bec3cb810f022a1c74162800103f2023a00fc2f3004600d4054811d0652007c14a8105116a22b43e282ad1092011c5f88a3304ca098432581fd0bf208ec35988691b162fca128c9f9152d0416011801f006a0474194810484832fc4519410585e6322414a88e90f1d007e1798023006a02a419481051166221c45a82fb05fa007a047c11b16c61bf42908c3c808f109c0478a20803f221c6aa87c5115a229c08e8bf3022a046c5b1819d01e2011c5508ad50482007c5cc8c7f0ade22da023c4271442011c62f8650848322b44538aa115aa007c2eb8b990d72358445b410585e600d4054811d1912007444c87c111221f0c1798c97025a0b743c0814104522abc04d809d17e2020e7078a32803b00d4179811d192e04b4092802319860b74194802905f60bf41dc808316b20904365801d0a6502be193810f015d007616e8cc3192e322408282dd1986325c096812516b20074120c5f304e6190c35c8d4f157a00440ce8ab3013610dc04e870f178e19b200ec2dd041e330c64486cb0a26151426a86b30bf22b9c35c8d611a9e2c1410c801d17b6046a00ec70d003a1d241774219835e08bc0498704803b1c3c289854509ae08644d984810b7a09046d08b770abe160c0db801c848323c42f18958820b083c09688ed0fca1e54382814110f60674114822d155e026c35c809d07ba358400e894e815f07e4162401d8236045400e8aa1037e0902054c11d0d9e27fc5a98836806b008c194802905e60c9c3f9892d11fa02a42378439015e19d4346868b0d1204041fe82a505c60b2417b82f905ea101c1ee8841114201c46c48661006a255408286e50d9215fc319804f0c961c3c2ed8b4e820b144c299854502ce058426a8148806b00a43458689054a040417a88a107ba0be417b892d0fe60bcc29c857f009e00d438686fb0ca2)) (q (ReplayFast.packedGroup 6 0x1e2402c82e91b0e21fc6c086e919160d7c144c28f000d01666c4895d12c60d7c02c420788aa01ac0a480e301aa033c4e882d30cd20d542b78289080901be257806f0aa202b40a480d5040e04cc6e4421996560b7466184530cd217d410c42c98a4e0b2413985030afe15a44d0809a84e70c6c16e82730d950b26293841105920c6c35e85690a0601bc35c820781c6035402e82d3045a15d457f85f704121654144406f885a01ac0a480e301aa0b64169806f0ade081c0d8820501750dde22a835506ee1174177c56f059710dc33442c98a4e104416e82df0d9609cc708812d0be62af4281809b0d72190c005842d00d612a42a8847b179601be1448377080900a601484ff09de1ae40378141140901be011802900de13544c280ee80df13bc27f86b90a4e1b0c2f98d2c805314e40118001021e00a4037823701620ab40718da701aa361c24e803301f22bec3748117178227445df8247851e0a3401082399a961472037c01b0cd6008c22a810f1c2e02e418d83190a0615a403784af085e155428980ef15f6361c17488a081df252c174887880df15a418d85030aa6287c29286c1085a02b435c814900de038c06a82d914ca0f5a014c52713fa1b0c18d831d063200a411b80b101c603541a781090d76123c24b8667086e1e6422e835906aa36044f18b8f0b2d00a64fe831b0a4e1b0c20884550172140c2b480290aaa03bc21686b90be2038c334805d086e165c22e8d2f05d224441ac895c80df17ac03780cf0cd102e6007800900221fd4174879a8037006c17780b9023a008c1648001002a0b8c23e816c80370bbc05c811d0592006c30186cd0d5e1ac4674871109da36cc30f86b8803702e408e82c900360bbc36686af0d6233a41658455064e043c11c82470a1a12ac26084c313d61b0c4d9858b0b5a1742123c0b9023a0b2400d8319090108e618c831b0d9a1abc3588ce908de08e40cb850d07b213042638c7f05c214840d78569045e09241238431199508e611c85b085df02e4164811d00461b3435884f504ea1abc674800105de005417189a9157d0bbe05c82c90d9a047435884f50d5e33a435c814100dd094618c825085970af4164c83f0172000410889a912a50aa6226852d091102e605c8967056202e44b3800111420aa400a828b057a0bbc00082cb165d0aa60008b2f0592210205cc0231af20ac405c802305ca19b400a416d935220e205cc02305ca00540878d7905520af4174800108aa1b4c6c3816d174e36dc05c85df0cfe20da2efc02305ca00541748d79057a2e9c3698db70172129c00080d501c6177c6d3867f81f22ca232bc4d5154d177e29c802305ca0054174845510f233943cd8afb06360c7400885130a062b2404d42a98cfe177c36982a88bbf195c2ef8603877220e22efc6030c310aa601182bd05ca0ba422a85df106e20bc15484390d59177e6c38ba70bbe115405880e301aa369c3cc84390a2236f469e86ad955236022efc45510f2177c21c8dbd1a7a34bc22e467f88aa043c0b6866d8c320ee46b846579bca008a30cc023000226a450146038162038c6b78b371691177e43c88710a2221122edc8bf0233066c442405981f21fd447e892d0fe6000437482a3165237043e3828b03b21bfc45e8d910ad2016408c45af8ac22a34079876b18dd08e63698527047220342d78a128b631b4c29389ff194a284a2cec437091d0e9624783a5071115fe24b8ae48a97106405d4521801e0024008898f07b512166d18b90890304743678b5308fa115441282bd10420aa441d8307162620bc6db883c88fb1b3c4118ce91b590aa6410810f0e220aa46d5882f047237ba207c35918f21ab423044078a5e1b1a1dcc17d071f000419843078c16349a02cc09d00b10bbe374894a8597218c36988a108aa043c11c837b055225745218963168a244402a8af48593228415e88630da61154087816d12960b2447987110b8a25744b18b131af90b26450843910c61154488851112c636ac5eb42a98da61c446d5838884df1354351416d8d1a37dc369880d0932149c11c831d06361b0c02185af09090316156885a815f05c419840838cfa19fc32b404785161ba201ac68d0d8d00a628185270d8610442f486b907ea0ffc2aa4023865a0006011804708de00a40008843056225ac08e87f905e6115445182f5117e2cac64b80cf05ba26cc0d780e306a5008e000884312d2008c0238083018a0ca421c846f005225ac08e87f905e61154193810f006a0ab443280af117e0bdc16582e305921984442816d0d56188c0028d0112be140c2ae89651246372a0b6c11d05dd02be42182f302da210c18386b2806b020c1948029000225ac08e80af006a1aca0b6ccc305be0b7457380cd001a0aa43138b04808f008c014800112d6011c4a6826f0db2000442182b10bf200a4000896b023a0bcc08788a305ea22fc64b8cc315ce26bc0068d610c4e257c44282bd10ca349c589891302da2592137c0011086020c1948029000225ac01180470d56253408e8455064e043c05782ad10ca09bc45f812705c62214680861f0c4e1534385800c84df00044a68023005225ac2fc811d05e60c9c6618ae7001a358431383f507f6257c44286e30376349c547891312ca125c1c288eb040502be00085f9005225ac08e893105e6228c17a82fb05fa22fc6618ae7001a) (ReplayFast.packedGroup 6 0xc1c28d8616810706744b585390a020ab443289f712021fdc22a810f12be35845cf856f001a12cc5f2843d16ae26cc22e84e7089a13243c586a9095e1d941c68c2080df000c0cd800300022d0c001801b12d627dc00083270a7214041988bc302e205cc04785f9114624043fb80e3186602e44af8d61173e15bc00b8cc3198e34e467a401b8006006c0114027800625a4013811d04ea000c1dc8956804f000c011896b00370ba408c40038046006c0138003035a180a032c25700d2026a013c0270036000c08e8695004611540878211071e05c40be80c5116a1f9401e82e310a5009e00d8003023a008c0008211071e05cc0bc817d116a2264476891d0fc60b8c145887b1a9e0a7c14e80f1004e135427a845b08c224ac21d83550bae27c44a78a5906be26ec0ea8986804f1f8c47686b3176a17e405c894e8037000c08e801b06320b7c22a88bb0d9e0e3c0be8b8d04a205046128aaf09061d1c325401b80060474000801b071e05cc0bc817d171a20943678daf10761ed441586af0bf202e200dc00300360004193838f02e605e40be811d0d2a08443ca889900ca19ac01340658fc61a5403283cd07b20ec427a81331986250c358831f05c21af461280f915f618b40d589b10546020c206406580ca01ba041c1d912a101be3f188ed155e02e44a78d61173e24aa032c7e50a1201bc49540038046000422a810f0006198c33a868d0d161a241fe8065117a0a944208083052a3624198817102fa16cc01e4083908201c400088a10516301c14e81c70362083c16b8125071e05c40be85b30291019601180030d1a0ff434586750036115408782e500be18c403282ad10920e3c0b8817d000a13fc45a406580460b9402f8071114e1f143358001064e043c44382c517e60efc5e18aef154e13541c7817102e6052405c88b70faa3334014c20b1415000e01180290006210402fc2e5104d000e01488410002000c0b6802305d2208c18c82df062a14e4011831905d2208c156882100020cc47118bc310621ed44158b9714a220bc02f80651076181c5538c0b0ca6138c26d8c1080cb0c6456f80c91c4218cc321864b0bf22cb202fc1730046364466087630ca61a74303860d1845000e00d800100be000c0b6405f8cd60c9c013c10f0589000e0118825071e05e40b988310f6a20ac163800100060a8c14f81170cb2197432f828f051a30c422d845d09b61a7401089871b822f946c8825b0bcd000e011817902e607e429c87b51056000422a80ed01e203e408888370a4e020c001819f0c9602e431c883b107a2b4402f4003804605e40b988310f6a20ac17480011b221c4c38687070e421cc43c9877b0252147c25f80030bfa183451e40038006194c05c875b0852070c032835b004d020e078802302f205cc3da882b0002020c09f819f956230342ad856b12ea20f209fc64b0ca62a9c131875b09b60a741468be4810703e441b80f101da05e40b9853910621ed4415800108aa36443898aa10e4229dc3c98129053a380428f84bf033e20f45d48ad11076017e2b585c319a900a60418001165e00a404188bd0046017c14a83fd00021154087813f10c60cc40b8803d09aa13fc27782a50bae2614000833102f205cc11b894b0a4e2d5c3f9892d08b6118455184370cbe196c21d8af7040e29444888497090e0dec1c289630b5207440e68b66840f04445fd8a22827f0ab402f408380460b94014801b00be0ab44248455021e0e3c0b8800509aa0efc553405f804600a41fe800100be2cbc011802907fa14e402f88bd11420a2c47e892d0002231c374829d053e252c0768527071e05e40888083040e22f4145829f01da0354071886f043204fa103c5271222081c568849712c612242cf89a284331fcc47e85f9017225742b78c7f0fa904fe09f886e840f14e43f9892d1222370c568877b12c60764386413f871a0ddc1f7895d06b20e6422e837b0b39017e01182e500022cf401182e5110e04fc00d8001071e05c40b9817901c6017a05cc65318f20f0c3ad80b880bf221c29c866b08aa043c06a89c9077e2a9c32984d509c6106450f8207116612bc07c838d00bd081e24b8377115631e445b856f18fe05363ea8596827f008c172814d0d9618cc1e040ef8cbe0a7205cc51b06be10a414e8a770ef9017e28d82a280b3182c63c40298052186407180b101aa0b4c00c834f10de00fc0be84df08b61edc6318437153100a601480590162038c06a82d3003619ac193810f007e01044f782c480b3008c05c80ef004602e400d866b08aa0c9c08780e301aa0b4c02c805f05ba330c0d78ca280b3008c05c80e301aa0b4c00d866b064e043c02c805f86320b1202cc52704e6140c20882dd05be08b4096813f05061ae404d842d00bd00a60118059017200a4077c4ff09de1ae4037c0e301aa050466482d280b314e4000823701620ab407180d51b0e00cc1a1886f0e0a01646d387b701f22bec37489d109b6045c5e0824680b300fc07180d501620d3c11b85270822123c2468667086e125c22e87d306aa0d646c085970c4a18741ed402988aa008c01480b90592038c06a82d300b20f644458afe80b3008c05c80d501c60b4c0ce801b0052115416480ef178e274410c85690636140c087866b0d7e1af4037842f040e0c6468181f900021ae43178133131a0b843338cd9160a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x258c2eb892511ea094e329860d0f0a305a115c60f0ca501e645c807905b9019641e825300ca11cc11587af09ce2592115c3e104a6019423987ed0456061c252834087c3094c0328473066a330c16e87af00f308b403c406584a602fc44e82b7103209dc4a884ab12c60ad442f892511ea1fb43f588b90cf6231c581853510fe259423d806507c20d0434984310bae102c6768946881703e408986fb0f5218ec5c4865108162adc5a044318f5e2e0429786c887c3019405f889d056e20644b282530fda05c40c383e1128e03e42ce43e188f60f84363852d0f5d019605f889d056e206415a885f04ee254425589631172259458188c70a3622e433d892511ea1fb43f583350a6e0c4c188809d00ca1bec43f82e70861094e4b284ab12c6147c45c82530cf614d443f4253907a146c0388253066a095a129c51b079e20f4038825312ca14843644253937e2e0412945218a4220f44b2851b0fda14c43498a568a6b0b9c5044521817e227415b8819107a25941e7894701f216740b8834117021b242898afb08f9147e18682748a3712ac41e89630bf2146c0738aa71275146e13b851b12a104ae577812a8a37137c09544e782662752255c2b7103202fc44e82b510be23d43f589770d621abc67384d50bf220f44dc84f512761ebc5ab85d70c36187c4ac887f0c2e295432581cf0f4618ea13bc27712c61b7441e81911b52140427386b10d6a146c201814901aa0ff213bc0bf113a0adc40c853501da03e44a384ab05e6259436b852704ee1b1a255c83d017e227415b88190a6a03e44a380e712760ad442f85390322147c2558c310afe35645a5892511ea14842be457f817e227415b881901e20ad442f8327124a1fac088857f0e3e2eda2bfc93b0572258415a885f056e206449288f50fd602945fd86530c1e17f443f8d9f000a13542308c1f15ee261a29ac51f017e227415a885f056e206449288f50afe16742c585350dd1167615b81151031162e28f80bf113a0ad442f8539056e2064193892511ea1fac2ce82a10b1601f40c28beb14ee1ca22cec2610b1515fe28f80bf113a0ad442f8539056e206419389250fd6251c2bf85210542098408a858b97fa2eda290c28b0a4222e22bfc92511ea0a7c29ac2a3039e2aaa28fc0bf113a0adc40c88c71172147c4a385218a3a259228fc0bf113a0adc40c815381ea04540f2815312e51476186868d0a3912ae33a84ab12ca147636b89fc890b1e1c242451b8d0a1a0c3d744838906258a281c65b08b5139e36e86b10aaa1a143418a5b0f5d12ee30383c2895719ec45c84a5861a259224ec0db0009120e368896485a31a546b240bf855602fa0a6c44908ce0532095cde1127502fe4698483107901ee33d82e505ea0a2c14f82d100f61a8435180bf097604aa241c0e701b624ec00088188903120406d88188903234c000847d81ce24ea23dc68b0d121eba239c6910d1e1eba011c60f18a21a8435286530cf2150401144638faa0fba0a6c667089605341a844318d46181435041ad837606b21e8c47508e603cc1e842898aba28942c08025051238020b9c17311ae039c66988ca82e7039c46588d70c0e05cc468441b98c21e8a0b9c0d5190615bc64e404d83a60df459d8173156e16ac28c865d0aca158c4bd82a104ca03ec0264411988e160a206c1b30372261a202c55f0aba16ba1fec4cd14cd040e22781030915013667089bb0e1e106c375804d07350fb63408a06841b08341d743e18d1218fa1e0c38f10d50d9e333857506cd07ee1ed801700e633dc1a6835108d907760fd81dc877f189430e8b508773074c150438f8c3e358a1bbc56b1382118c334434581f210e423b8afb05421ba40e981cf02b62ff420543158516231c66242cf8cee180434f42c98eca1dfa13ac68d05ba26fc36242738a2224d212dc4470cd10946145829d059e071c69442478c96194c31c809e848b347c4024243845a0b72119c9410002207a10cc4a514d5084635a86b10d0a1f62107c6630ada08cc117827105bd081e24a838683ab0f341ec862c83a310e450b847301f60f420e6c47508e603f420541c391a2235c43588a50c2a260a0d6c615147506ae468886b0376212a0d0c6810d65067e17a8bfe83370ff446b886b05ce22920bcc68b09a505ce1be85a882db0a2c17a86e8804f0ab4000893f10ee0ba447287db122a22544eb833302e60cb417d8d910e82009a0a0c2e9170904fe41a8d4f10ea1aba094c0f91295036630e8d50818b19ec00a40b981f220da042c6071271006e00d80851041023e45486c2810b0af400d883e8107198c4bf406f868e0d1429a88da80cf1a0418c8d61173e330c5958dc880470f843ba401b8002006c15e8022804f319430786a50d4202141f68243048a068410e402381ce215a00dc00101b1000e0588cdd149634ec3d24001804e19ac0018023003622fc172896b023a019c19386e30006008c00d88bf05ca25ac421800108aa043c280806f055a02bc093406f8002000c451801b117e008c172896b023a14e41718885108614045da895f118e2f0c04785f912021fdc05c4027800625a40018023003622fc172896b023a019c1dc87728037000c42180030232000c0008b430006006c4b5806f055a2194013853913ee023c2fc86530832192c3c38001066205e40b981710cd60354619875b0106) (ReplayFast.packedGroup 6 0xc2e18582de8c7b1094586463180a22ab209ac229026905360098223016234fa004c0090299019e00480668c070024301462b801232422c3c00919e5061e00481868ad30024349434d80120d321a9c00906a50f5600483d487af00241eb435180120d421e5c0090795057e004815e8a6f00242c34505801215a2252c0090a6d0dd6004837486170024185409b8012026a245c4df0d490f6e1c4857b0b290b4e1bf8bde82d7078c282403f80120b4a007c495001d00463d688090002039c3df400f82d6122a004c4a50022003c004803f07b5166e2cd8b808aef166c2bb46198b3626fa032ca4900c90dde1bb806484eb166c13a43a58b360e9200fc01f00c918162cd8dee8c0737ec0324601995a019222bc45700c917d64f2806483eb166c0fa45f39a6a01922f8cb0900c9179e4d880648bbf2b5c03245d3923601922e8ca0100c9173e4f1806486f3166c1bc426b84d6019208fc11f00c912a625480648b8f2ae403245c5979601922e1cc7300c9170657e80648b7f30ac03245bd905a01922c8c59100c916ee59680648b731a9c03245b7968a01922daca5300c916ce5b580648b63191403245af956601922d6ca2b00c9167e52280648b3b277c0324599938201920f6c1ed00c907c60f8806483cf079c03241e383c601920f7c1ef00c90e161c280648b171904032457f8c7a01922b9c57300c907a60f480648af716fc03245718b8601922b5c5c700c914d62e280648a43170403241f78b3607da28fc59b0c8514762de80648a0b16ec03244e78b6e019226cc5b900c912ae2da8064871715c403243898ad60192088c59b0715024e2cd85ce8123166c1c4408f8b36174a01fc011001e00243df80010f9600fc15c87f0811300042904043861a1a34362404189b6307a01fc089012602442558041008600fc08887e1011e00043d9849b091a149c3fc408f8f96002400780110f5a01040c881110fc202440448043007e1e94293851d091a023c4c7849708b604ec26a814907ee15ea088c011001e002408887cd00022f9c3d643f787ee10ca1edc7ad00222f9a088c43908de115402084e70cd60044004800f0f5a064406d8e0501f22bec23b851319f60f6c3fa87a50dae154c2aa84af075a0e3408843db8dba2d4a088c4e715f6144c3e980f90022002400787a50dae154c2aa84190752044432486330c561b2403282f31bfd04462fc86070b321fa2047c043007e10dc21c848f0fc10106004800f00221eb406d80910112024c02080110012003c00c8e050cbe1364000845b154a1f2c26a81110fe901060088009001e006425287bf0082147c3f08043007e023c3fa84df18c6144c627408f8022002400780191c0a12943df80010f96010428f808f09aa0442047c0010f96151428980110012003c3d2811d0da2263c0474111802200240078b6f0f49010600885050012003c33587ad0082039c2584041802238141ed811109ce03c4004800f003205f43e5817502f6147c3f0850500821f3c3eb84930f7e0ad43dd85350fda29143f48c27164e080229ac9d309cd14be09585e287b7139c282866b053e0a841ed84a509610f6e0088009001e006470282f30f5a05f43e581710a3e1f8428284930f7e14bc3fa8011001e00243df87a5023a1b441a086d10126022415a83db050914be0bd87d702ea05f43e584e70f9e137c5ab82b50f761114593451f80221414004800f0cd611bc64f84ac8a37289401285808a0b141428d851f0fc2139c14a80430022002401f800f136a031c62687be8a3f0044004800f130a1482282c0110a363814004800f0032141428f87e08a0b13540088009001e006429787bf0002137c3e587f50a0a2322297c043007e26d228fc4e700220024007851f0a4307243d645058122010c01f866516da141228fcafb01f22a0228dc011001e00246a343db9a9e1ac465a84f507b5139e3e18093012202240088009001e0abc70282ab0f9a000426ccc9f139512ae4e584a581ce0044004800f0f59120e06483fc89031cfc31d447d8d1a1b14363847b157a0b7223dc01300c60b7a239c67b0a6910c6340830f0da21b1a205c0a1073509de4638b6116062c3458c425389be181c55340bf8256314435284e10f0a300203cc0230665019641e848100ca120c15b881904ee254415a885f017e227449288f50fd601e443f860f107a094c577847c84a708ac21387870c1e192c32c86770afa0994205412b8cf2136434f407980ca09dc4a88079067a04ac259867909b21ebc34f85f914ae20f2095c12b017e227415a885f1606367c45c412b825609dc15b881912a202fc44e892511ea1fac12983e182ea03d408a42539682094a095c27712a219dc2fe812a80f3019419c82b7103209dc4a880bf113a0ad442f892511ea1fac1e785d712ca1b4423d896307c2109c03c840b10fe11cc5a088c7086111ce13b895100ca2594368896307c21084486867909b21a7c2fc860712b215b42cb835506d6117c49d440b8c1e17fc32587870c762a843d087a91b82079437d4079817e22740328965056a217c1e7847b06722c0c03c43e1817e227403289650da2258c15a885f079e11ec19c822b10fe102c1f08b0308632b7445c440b80ca2594368896304ee2544115887f079e11ec19e83390cf213642a1869f0a2617e436585f3049d0f8603289650da2)) (q (ReplayFast.packedGroup 6 0x35407187cd0162229412888d70cf6001c468856f055a222414588d9004a31fc46689d100520d542e740258faa0094505820b15e500a621c80f90cc211dc2d082a0804b1f540148734800f235c05888a50cf607e40ce88c10f92009446b80b1114a06742b981e317a219ec0fc88c10f9201041e18c791b760d7c462856b040e23342028921000e160a012c55d144a0f0c4908025000d094606d811f100a19b406a80e30f9a362c10882ad1112236405888a5051607e40ce88c10f921a0431f8bb511a231e446282510ad615cc0f185af040e10dc5b988cc84a32f441e1835d06be179208fcbd101b619b406a80e308aa000440387b11012207c0ce80b1100609442fc8693103a1a046c586b1176a1f6431f8817078631e41af835d023e07e4156880105ea0a2c14e81c70d5a17962ae8a25034a19840e087370bc91ab6405819d0f62201c2b585730b5e139c10384370c66204c22d86490a76074208fc81f103a0fb4259868110061ec440382c5024e05c432583310c660bcc17c8ce30d96178c0b0811e8d2709442fc80db0002038c06a880901622a7c401425181b6000407180d5101202c4401881f04a21aec40e86930416282c6468a9e8d27000406d80e301aa202440f86bb103a1a4c35646bb9b160682356c00101b6115440d87fd01c6035440480b110060b9433d86a9866605c4137c26f00091a9e10f809a8d27038c06a80db0002202440f82b10d26207434086cd1b161ac2349c0010162200c400867f85ca25b2128c0db0002038c06a88090162200c22a881f049e095c52b81af0286051c67786b3103a0b9412887fd000a206c158896d1001094633d82e500020ab440082f504a119b63ff800110d5065626f860f154d05762178193003104de345844909d6154c315866d09a6004c07080e702ba04dc0ca809b045223fa336c553016e153a327c5270d85191627c86b08387385c23e419b8336070a081c49f020514e627c88ae896314e425844ad8a7212b20ccc5390331143e29c850e8a1b14e4286450b8a72142a2abc5390dc910d629c8434832f14e40cb45338a7214ca00cc557003115462a880188aab155400c45538aa600622a7c54f003115662ac80188327064c00c4189831200620c5c18b0031148e291801889df13bc00c44ed89da0062275c4eb0031124624880188937126c00c4497892e0062216c42d003110be21780188a5314a400c454d8a9a0062295c52b0031149629280188a4f149c00c44f789ee006227fc4ff003113f627e8018885710ac00c44fb89f600620c7c18f00311406280801889f313e400c463f8d9e00622d3c6d70031126624c80188947128c00c4191832200622c8c6d90031129e36980188943128400c440787fe3022176c6210b21081e1c284d8814f01541cd4027894e006200ec5bf040e19ca00ccddf004e363400c867b126e18fc42d8407186220e400e88cf0556036c1768899102a1a7c0e98b03118e17f410080190c7e216c0278041014d007600c82c7126e00041728815065a0abc00e42ed803224dc26d84d505da254c31f885b107219ec61882c7123a1f8c15580db1132205400281d305162c0c4638171054235640788a410b4e18d45a580a6880f20e406d801905da254c49b863f10b6101c44c866d119e247447687e3102a19144a78389004e00641768953126e20e433d82c70c7e216c61281e1000a135454e41e186760782322c67b058e181c6758bf50d3e1354002817114e1101e33682ab119d09ee13f827b01350b26345840683c307840c342b394aa080402786f681030f7c1b082c90851009e0138c2480f318cc28e40279a3a2054013890900f2216c41c80e70c9d01e60ce8839003221ec68e881504561094307864b00aa08041318a830372247447680e7126e000446782ab11322a845284027871a009c42d8d1d102a20e4476891d003221ec03c88cf01ce24dc307864b04561e1c0ce87e3055622643ad804105662d7408a807d010203c45f242b38f0e0294214877f0efa29546b38a7701e231ec46e407985d2000403c40278cfe009c2e5894e804f20e433f856b0aba067400c887b0c1e347440a8695123a23b43f18a25004e06fc1738a030ca6192c07388b5119e16041ef8635126e255c47d80410566049432289868cff20e468e88150cfe009c4a7856f13b6193e49b80010c9d19fe00c86951406193e15a88ce804f00640ce887b0c1e347440a8695123a23b43f186a112ae195433d86770cf222d42c085830d4a039c01283e7126e009c4c388cf11f60acc092864596b222620f7c1ef0361190e11683d68b3715bc1a94357871219a2176c2ed0c890c5636486890b350bb66ef893700020ae4467423f96720e9211ec573135a053210ec1f90035006641c8643119e00641558898803319fc4aa850909ea24ac2eb863f10b6006468e88151bbe24dc26a86430fc623b448e85ff0f0e2d5c4c887090e861d3410e81bb0c9e253a10ec7870bfe07f410181cf009e2c5418a82ed043a08f41ab823e803320e406a887b1a3a19fc6ef89550d2600646c580ea8d27038c41c467f9bbe24dc32188cf12aa2dbc4ab4103870a040a336c9370002191668e88148c8720e406d86428c7f0aec31f4643902a000407389368c830bec198459d8926167231fc2b5119e20540008ddf126d101e25284070135) (ReplayFast.packedGroup 6 0xad442b406d9bb622c4192893f0cf620d434f84d5027e110c3148835030e095c41a806d049e087c5a34629856e0012221c27d030e1272192c13f03c31abc6fa86b4827f078449f86270c3e04fc47141e1864a24f46ed88b10cf6110c42b86a105ca232c41a869f01b60782221c67b0d420b941d8c2b51195078626a800503c20722192cddb11620ae454f88ca86430ae449e4271870a1752128c51f0d8508be1e683d90c5108b6158893c84230e242dd8b0d088504fe342813e8317062c0c9809a815f181c208408d92ee273a045c2f3132d00b6099802d198501d6045808d064e0c9406d868d05e620446ec887705d224fc4d486e2805b00b4108887705d224fc03a82510bda052203ac2f3015d00b6108887705c622c4174893f0d0e0b84016822d039100b6108887705c622c4174893f0d0e0b84138822f005a002c18f80db080601d4471808b06420c644a0432190221a1c1938895064a1b8c1d8817d0dc9094666381490a12238a108cdd905e622c4172893f01b607246c58211055a02bc128421184222044193889506421a0437186bf1baa05f4269844d0dcb045407c89348dc718fc29c46438c86238a139c027093209ca36ec191068109ce13989048db3149c36346d7804e12641c345398a721ac2369cddd10ed1b3e347869111c513ae22484eb12e11b06073894086731a1c19c82de8d770d84356c76502c11a9e3408b6c8d27089430f824e85970d5416584588c07180c12d402385d2008c199466f8ec60d8232bc8e30bdb363c0e445e5804e29aa2e7c37d0842312423b84790096110428c899102bd16be31984aa8b4302841d542b397a20aca05fcbd1017d0a265e8828880f72f4403d448597a21212011cbd1004501365e8804c8b0b2f44636457d97a22e82206cbd1081915de5e885848ac32f444c3454d97a23642294cbd10eed13465e88d14899f2f442b044cb97a2324a0c0cbd1030106965e881a489932f4462e443f97a22dfa20acbd1164d10165e88c5a879f2f4421f43c797a21d621dfcbd118290ee65e88baa842f2f4410b43ab97a22eda1d1cbd10af90de65e88bb886eb2f444dd42d597a21dd214ccbd117510a1e5e883c684d72f443b7426997a21bd212ccbd10f09092e5e8877884172f4437d41ed97a21c4a0f4cbd10e1d021e5e8808683332f44386416f97a22c520b0cbd11519057e5e886f6828b2f44550414397a21bf2079c1e90bcd02d632e82990b5100a606d866d023e001c06a80e30f9a036c22a802901e6096446b8cd301aa038c3e680db100a02c4425802901e6115412c88d7016a043446a82b1114a19ec0a1815f041605141128269049d051605880170e6a01c40a2415f8162057c0b0801708060fd40a483fd0aaa19bc2a84161877e234405888a5079e08942ba85ed0bd206c4334888b086e1264126806902c207b4135809b086614a42a8416191120a2c2ae866082bf092c0a2cba3027605220a1c84b08aa051c27f8b51044a15d412a824d036217b42f481c706f219c4462826b1115043622a8657000903ce05a802901aa038c3e680f301622294012838f050d03ce0a180d501c61f340c4818f0136087c126815f06ea043433188d90d96153436240b58052035407187cd01b603cc466844d02de051409e80b50a46134c331810c816b04f40a18145089a0b5434284d302c2066405a8e1504990b560588287114905be079802901aa038c3e680b1114a036c22a816f04b20a1e46b867b15dd09660588d8b04a105be06a80e30f9a02c406d84ef04a2233429184ef089a0f641e680d501c61f340b786630ade15cc2bb84d30c520b52128c695024d05be4668c7f11b103ce42580d501c61f3405888a501b6201422a843901e615bc66e828711ae2a94277810d01ee052412481b1038e001446a82b111120a2c097c0f9054104360a18189031e026c10f8d1281e72f4406d88050872212c06a80e30f9a02c40ce88c108aa2344079810d11aa05cc22e84ef06be00140b88189031e045408d809b009e0964575410d81aa038c3e680b1114a2344079846f07b20f3442580db100a0ac4444810d051603e431483b904a215cc01280f7029201a409783a302de026c0f68dcc8747132420a412f914a222414582f30dd103de26784d10cd100960a18257004a0952079c4b30052212c06a80e30f9a02c40ce88c101b620143e484550d2a362c093817117a210e44c2811508ba0f9c07980f706be2ec44c3811b1816013c387402981aa038c3e684550bf204bc46684390052094414388d10c0e336c46b42878f9a26641f74251828e13142618e1504a900a62fc80d501c61f3422a820b0052235c30388d107de0b44128826907f2005a105c56f0ae615dc2ba8a95002d04be2fc80d501c61f3401488d70c0e23442b783ef025e051c1fc825704d2005c0b984ee825f15bc105812f04a315bc05882d1174609a409d828684170fbc505825104160b465798734841715bc0588ba3041609a4143c01715222a54012814884d30c8c112826904aa01a414342518cca0f34265805d07460eac243420b89a204ea014c84b01aa038c3e680b101b6362c10886b30d061a141688bf70e6a2a54012cba3016a1a9a003c11f01b619b406a80e30f9a115400385f9004a234430388d70d762362012c02514160fbc1e68cd6800f036c08f88050cda))) (q (q (ReplayFast.packedGroup 6 0xa3414786e687d307b43298c6b014a046a1b1c1c3154e137c271804110da0a1c3a882c700021b9443382eb0d42221433a830d0b4e00d436c851315f621e214dc28f06c5070e36985fd00821c14442886d07d20a1c3a8829b10d21a34087866d061a000422a82eb13ba169c0e1429b8dca219c43682690e460a1c3a280010f7a0a2c33d88c716060dd434d804f079e0b4c5fd80f105362d92382c10f0cda1bf615a88448dcb0aac37243e989c60fa237dc97706ad16962488c3483b716942d4826303b5081e2b582068def15bc19d46f592ee1abc35884f50c3636c2376c88105721b96369810f0cda1b5e6f58876815310845c480a90a851b4e6a487fe8d7f009c22b46038922180a342c63f0d61195e310861b19ed193629284ed0aa918a612c8c1287970f5c1ea83cb0a1e07ea309c4c10a65085624884470429112e22583508be30c6466145a1885e0062103c57303c6081a29cc44101f611d20b9c173105114de4e28805056a1ff2298c3890b250a5e32f829708e9133e70180e114190b4e08a85a1022d097631d864c843703e407a815f028a1dac16941a994ee370414e80f103961baa0d3c2cf0a2e184c14381610ac21d140d481a70396086c12e829c8353264426781b5051a072c0d44517859e2fd434f86550b0234c41ae8560893b0e544214487839e07f2242c1bd16b5110e15f82338dda08ca1f9cc2703fa06d437083cf16c60ee43298d5b0c950f3e02782008763309c0b783b1149a2e621d8c1cf03960ec420a86f902ea10fc2a28d550a2e15821d8c43d179e2d8c1f08af8872b13d4688433b8b96276a192c0010ee10c8630a86a485a31dc4544881f00020ad446c42c986fa15741ac85a50e2e2a12075c2e905ca1b4a06ec499090d01d61be85a4802701b4465801310ee239403a8023127d01d606e807480db01d4036893f01bb25dc67382c90d5d01b60c3801310ee183c193806d0fb62394155889514c2074c1008beb0bfe192c15b8c6b0c7220440a282a303ca0f1a036c0eb002601b441a80dd06420b44192819101b60ad442b80050d1a2502192c01300da03741688675127e21dc30788cb05d21a82190c93f10ee13fc277865708e622c2168c2d112810c560c7809a85a301b406e893f002621dc47282d10046232a168c06d01ba24fc009887708e622c418681c38db2070a036c835002621dc036893f05a2232c1748b851c0d0b4603a801310ee01b449f81c5120a1484307838914c222c432586331282170418681c2838b183c560406d80da25dc67381c480db01d4036893f045b25dc658406d8bae01b442b801310ee01d4168822d002621dc17489411326177a168c60f07121f6c47288110282232c3c3812b0ca6192c210841f0c66241412c85210ed217041c08935055622542ff83cf12f101b603a801300d90b2630d81c5838a238a036c065071215c42ca83fb10ee0aec40882b5119605040368b85127e22c441a802d1be108b615b88ca81d701d449e822d112a0c844658941057a0afc40880eb071215ec2cc8273059216dc16885bd09b216ec1ed83fb19de21cc5c389a885a324f40758075059216641d083da859301d449e822d057a03ac2cc82730af6241413ac4210b6509ce36b80270be103ae49e82bf102208b444a8075057a215c0e980eb04e629ac338890481d724f415f88110642232c1168895057a215c4a0819f116203ac13a426789aa155211fc9770d5d08462ad851c838b071435841e18aa60fcc00c41c589ea20d2075c17d05e60cc2042c2bb102101d649c8085116203ac4a08895038a215c00988770c160ec4346864b03c20bcc282832d00ea20d20f0c6330d890716009887701032c4c0dd860b0102194c325820302aa0a442c48421083e008431d83610ece1e9a075c085116224e400988770c16192c3198ca71281020630581bb040616243298c6b00420e540404085810a004c43b8473127e03764bb8538810b346c49c801310ee204403688cb08e624fc06e894112ee1a9c5078ce709aa18b42a285490bd2144c21389d90d92021444a40dd802621dc408806d119611cc49f817b1272004c4a089770556283c67388950c5a17a43628085802621dc30588e505e612140c3406d85c62e12009c06d0bf2004c0f0893e8027004c15588cb1bb60c9449e808510ae22c4172867b0d4613541998171093a20d2042c2ad002722540098325127a376c458828b0d2a01b42fc80850c0e17f430680eb10ae074c33f89411196290c58182a105e60c0407681c5096620d413380db01aa204407c8935042208fc19d825705a2037211fc0050a6e142c298823f080d08460c886d90a4e0c541a041c5846e1f6c472824b06ea07f41008beb0e6e013c0e28811033a3482075c8950cfe0ec2009cddb1162239403d88cb04220bcc4a085df056a215c192893d00da17e46ed862904fa0a04164808511c60e241f2859704aa0dc41fc82350886004c15b80ea8c5301b42fc8257010a0f961c485bb07ca165a108cddb116201b414585f9106a021403283890b76036c42b8597120a204458183550dd2231c02a839d084a0842192c06d0bf225044db893f1bb622c415c88cb05ca0ac44b68894842b149c243406d928201b449e82150572232a10ac13f136e24fc6ed8a9f116101b66ed88b1064a24fc33d806d042a232a036c06d030f) (ReplayFast.packedGroup 6 0x140434086b08803271c2d388d682af067c23184011512347c2d381568803118c14a867b17660a2c0e982a1006e11c440f8941108603e44a681d309f610044af83b71a1d11c60e9828b0542290c179819f0c6611cc00384cb08e22012265c473000e03b407c84711196233422384910a4e1222231c67b0516290c18082f303a60a84581819f006e18cc2318c3108e6001c265847109a300a441444cb806e18d40e9881f079e01042b344718b4e1b24293852b0ad21b7405cc0b90ff5118e15b83d3833e347a1c9c2f511b10e3e1798bff117900ee4db86b109da0e3a01bc1d3040200dc01d810f03a616ac1e9865107261c143c18dc287231344100415781c2004a07dc463000d00de0e9899d1b2e26ac2d5897d006e055c2b2839105f6132c07d847117d608044c88bdb02bd132e0e985ab0076043c26544138826151a265cb890ca20dfc213876d0e061c121c8c3910076132c2b188d712ee140c35984d51a0a0fbc1aa80e108c2232a2b1c2b70075140e2fc864a89971a5415b8172872328546cc803a83bb357467386af159e2b9c3d5403b83ba00ec0e980f9133900ee01d81dc859718fc009403b83a61b846cb89ab0b56159401d867117d62de20eec1f9052a19ac16281d3023e207450a8817135616ac1bd81dd059620441c8880b06fa204c10a881e8723156c1b58a9b0c950b2e0e985630aca196c1c882cb10150e460e9845d07220802165c65d05421ec4403838d0a06136c27182590ed20dfc07d8beb0ac1077608f881d1356196c5068aa51021047e0ee811f0996188416544cb83ba047c5ca861b0597283c40f41dd83ba13d43fd41dd8d4e207a08fc11f0572206a08fc8170596047c6738b95196a001c35785e900ce200427e866b103e077415a87fd03762c4c0fe81c704e10b2e368881e82cf0b7c16e8619143a059c365417789aa0c7a03cc1c700f1047e340881e80cf019c15588048217182c3294067855a1ff440f868109fa1fec0bb82f3023e200c4818a1119120b2c00384cb1aa62c14557806713de192c5608817021618cc4058a7b172215b61c282108997090c5f342cb9a9e375a08fc7fb01ce2044193811f09fa1fec40f80e7102205dc17b82c7055a1ff434086950f620b8c19981710996049c3d484d51aa6175c2c788170ada0b2c4f8458f94f618ec5de44fd92ee163c40f4307860e001c40f8591136e0fb430f84fc860f16444bb83070c8a2042183c591060e202c01386bf14d619cc40b85cd0ffa2c4c6e843078b221c4c1834273856209ca183c817057a0c1c3fe4713963608b427ec4ed09fa2e522c7c58f0ff51c462908a4e82ef1fec3888177100512a61ae8ac51b7505de19380e71022047c0bb807f103905de073881116c62f9c40f868d0f62201c19881770e262abc2f184a9086e1cb422d47139b1e354a388c7fb064e28344088a5d023d0e6e5da800686cb0e6c1b2839684e30e2c2f4851d04e2139a2ccc4ef0bdd09ce13985988e1f000467f434f802e01cc67b834e85e30bc400346fd889618aa2e4c001102d143e2b9835288d3204c00089348803074c24283cf0c0e2fd40a286390c950f2e07480d708d20f2c11188e70a1e0ffc200825485e31bd437e85c901ce210426a82f08037006c3fe46fd8d1a161c11188e702991bd615c8c848dcb22844de889a8bdf1b9427e85ee8dcb0a942808b228817183c32540a5814a102a2a7c1e505a513e62708c2e873f13e461a85270c7e26941cf854e8c631a3428286ca821b0d64613810d08b1173e2d585a90c662f244bd41d986fa18c43c680f903ae07642e7463d80aa2bd431e839c8daf070c32546d38bf233f228bc69f0cf2145a347c4df16ae04ac28b466d8d6232d404b45af89222692252c549096a151a0bfc17702fe07a218ac4d708b106260c4831480db039c465806d11961b444a042438d1e090a0eec6c30d8a0c4c29941a9892e149c36c815d0949001e00385af10d606a43688884835337ac36988230cda21dc37a887d03ba135427a8509166a06a4539887083531b9443385af10d61bd443e86830d5e17ac2f485f910da1ef41c686d70e1e0ad44228c2703520bcc2ef88848daf16bc43586f510fa1b5c37e470f8dca219c07c887901ea21b43de83850b8214742b581c707e62112336c66d03bb16bc43586a7110906a60d4829f05461ce463b81cf03ba045a36bc6e510ce21b43de8c27142a1b5c31980f915f62ca428982f30d92221214bca6d052e0a8236bc1d316ea1b841bf87690dd606d40fe44cd899a059e0b38532800f220c00386d689d7128427546978bc21a5a29fc2fb14310f0e0bb82fd06610a761e1843914420d741af81cd0c820bec325865304c614fc14e828d03a1073662b81cc8e1b02740bf84270a0a0412385c5130b191c264ba81d905f625ea383c2fd053d09060bf82408e0b34dc10046ed86c2008408d46e78a021ac22d7c5af10451a160008d4502b2057c38d8d4108b519b628088228b5f039c193887701b619b22c7c5010d0916362bf86ca87d305f4510814502290d8e2fc858f0b1a16bc32441c38b02300c2ae863a82c319dc33c8160821b196c21e8dcf0aed001e08682b5021a001c411410d8dda1b944338845038621b43de8aa709be208c6a487ff0cda00040c8810d058e0d8c6288c0b05d61d3c3a483e901ea079408b829f0092)) (q (ReplayFast.packedGroup 6 0x1354542834908b5007615f82b110861fec154821d1042007441d82190ff6020c41a85bf105e001c160c1bb1505020e04187fa803b086442187fb0582007441a808380022c3a00ec57b003a16d41ed808306ed0b0642187fb05531b5425386cd105221040a080068433210c3fd821d1042001c15c8829000220d416088411a4a20ec15482190282129a154c21d05522082160c007104a087441086cd162620ec10c82a985520244622421d8cd60b0c16087fb043a20a2172cd5f10510946413882b05160e8a11ec4c91976058207ec0fd0e0d05e640e8001127d059e4058001120902ae00b80aa82b315d411285f6807f0a2c0ac8c048053135442086b30bf21cb4198400f87a6165a003c2b9001e001c00980291052003c00380130052003c003801300020afc3fd4007801e0afc15c81790c5e1b3400782b1057e0ae411b80070cd619cc49f88cb02fa059c1728331002a0bcc34685671b0600fa11bc889112a000440041798c7a20420b3c0e3106904de1af8a78801f0ae40078c8480c7112423285f4801f110c335800f00c604dc0bc82370562059a11bc66501d205342254179801e19a409b866b0562039c346830682cf039c18340ab99ee01cc00840638d1626b2007c66b01560afc3338663047a001c06b80e70b0e15bc15882bd00360cac0318179001e08dc1bd80150dca074c2e740638156198c335858706560ac40d7857501ce035c11e8007060e059c170831b00c60942195c9b707da13c42c742f19142128c40e42a9905e18143fd40ab8cc608f436682f101ae03842c380ab056205e624a8667001e02441b3852d055226bc0bc40ab8cc619ac11e80070d9a161c0d7856f01ce035c158830702ce34fc282822f069602ac12a430790821afc00a423d8562001c183866b0112039c41280e10ff605f411e801505cb0b9419540898112058e0708162811303a406b8088860f379c09bc4550d9a26dc3ee83ed08e2348a003c2b90c5e129c15f813712ee191418380070002004a09bc62f094e19b400980e7026e2102251c94b0a22244209bc62f094e19b400984a3026e19ac34980150d1a05342c341378a4a04da349c6930c5e129c336801301ce0ac435fc67f10491a4e31784a70cda1bd4009423d8d1a08f2336c66d0ce70ae40008829057200a2336c2bf057218f601487fa8b931724468461d8d061872317c2bf04660ae437a88cb057213421a8c3851199032e33380cb19e20d42316c3590c7915de17288288797088c69f403b8aee164a003c03b000d08de1e5800683ab08dc0ea46278cda001a312cdd9000d188e6a680068c3f1a4c003413f827e001a012c025000d08f611e8006829b0534003427b84f6001a004c009000d171e2e380068c3b32d400345f38be6001a23ec23708f9083e11b820e8beb3754003424d849a001a0cdc237033506ae11b81aa81b3036400340038006001a2ebc9f5000d173611b8e108b5736e400345a98bea001a2c8cd8b000d02c605880068b1f1f6400345778faa001a2b4caf3000d159e57480068acb298c0034283846e0a0a2b1c2371609151e2b480068a7b08dc55e450b95be001a034c069000d09261248006843f087c003427d84fa001a03bc23700ed089e1138006844b089400344cb846e18ba238c61f000d118e30e8006888b08dc31642238446001a142c237050908c611b823084ab0954003407180e2001a204c625000d101e3138006849f093c003425784ae001a1e9c623000d09fe13f800685030a0400340b594862ca40768b3f01690e960d485b0835b0ba40d6430397aa1b9a052c055132a29a41c180a485671a1c16e428d809e080a0dcc1d30dc20a841468303088a1baa0d9c1d3006e27b40fe81d30dc206e40d986eb0ed20acc4bd82a30b5203e41bf42b38366074c37081b90dd6099418182a101ea0aca181c2650eaa1da4000865d051616a41bf8afb02b60c0a1c9c3590aed06a62d381a8870303e41a28ac3051a0a3c1c08769132a012437541a98a4e125c1c28a4703510d2e4f48006868f0d7c2b0432384f2147a126c5750645088624885270aa502360468006843708840034181849a001a094c11f056e0f4c08f41278c6a2d0208fc12703a6047c40f828b054203e45218301052a307458183cf03da1e4c23881d3079e0d1c2108128823f074c093828b14860c0414a8c1d1606067c01b821b100a06041a5811f10390d2e33d8a0d081220420c0c18101430284100421b83a6049c1458a4305e60a5460e82a1160600dc319821b0d92144c23181d3068e0e4a10dc12703a60a2c15080f9068e03b4521830105e60a5460e8b03033e0b1c01b86330696144c2658ce30d9619943408489091e0e941bd80910b522dd41c684930cb6101c08d804f0092086a203c1710a7a001422d850b080e24e2265c8cd0da2252c31a83cf0cf607a40f684f904b21e4c095864708e33464209434b824e074c1a3828b052a30741508b0308c60e4a1a3c347069616a2231c1d31a311006420812b09c228f21c9c1d3079e30f4094cbeb0435049e1458a4305e6074c150819f058e00dc31981f902ae118c09382f3100a0e4c46b80f908021a0436c88cc824f11c420086c90a4e02e409381291039049e0c88501122e049a238c96b10862f544bb8893032226e40934463833e0a2c5218157056e0e4c41488d70802) (ReplayFast.packedGroup 6 0x18ec41d83bd0bb20d840e1403f888e1672014c103005221044218123105200043fd8127104e1a3401f883b0c0e334c0a7403f807e0e2406f80d30f5a088c6cd83ca829f210c091882900021fec15d8821024e209c1578825007e00a442086070c9618cc0af828f087a14fc34b863b0f52053c28982270a7220da0a7c68d0f6a18c40d3809d06620a7c0a7820a82bf00a442086070c9618cc3298ceb17ea20ac3da85171322138c3bf83930852057c04e863082bf00fc41587b50a26089c0e88836824f048c41480010ff600a4420882b00f606e2091c0291082007441f8123104e19ec0af869f09aa049c15b87fb007e115415a8821000a05c453482ab105e20940d4828b068a20da0afc029108219ec618803f10561ed42fc86070bfa20ec1c482ab00ca16ec2cb82b7104a208441783550ff6231c581805508be0dd4212839c824f00a4420867b186200fc57785f90c0e17f441d8389055601942dd8597056e2094410882f06aa1fec4638b0300aa117c2118a3c8247040c47f821b015200a442084df007e27741298aa710760e2460640a9861a1a342d3818b0d8e02a44d341038052210423988270206000441481231086049618685a708f9048e01481951081040e0148841007e20ac4218121020620a2090c60f05d232dc0618c5118860ccc2458269050e054439587a7030601f431d8cb2820700a44208473104e183c186847d19a6169a05ac6770bfa2bba054c52b0a8d01de0dd861514fd01364cd8615188d00a60148825009a0aac414404d80520aa4412402980ee00a43438695007e11540268d5d0da6339c09284d50a1a1c9426184c1159e20bc179898508b620dc32f838513150136054801d00ee00a4343803f10561ed402680b5071a087441482a700021fec3868103106e048c0698120824710e40dd8291177a34cc0aa81cc82070e1408181210c1606ec30b8bbd0b06071c31982108243037c6a3850f0446367205ac04d0152007403b857903f200fc41785d506b210841ce839700aa0dec3fd80df171218cc25580d30a1d01de421883b007e00a43438077016a371207fc087174902d61c4800f136617cc1fc87d080ef00fc1c480a903f200a422a89b3016a20a414180010ff603fc31f812100ee0f642868b9e824300a401f83890c420c7c1fc859680ef037c4d98687164601dc07b84c3192e2abc09081230a0a152c32940ff8d0e35741168ce709862c8a05ac6d1061a11f2054c82103ee086441440a18cfa23da014c0291052209c42186810da2283c3588ce7007e1b443408695014213b42f785e90ba6177c327882505e620dc14586e9056e1fea050c5f90da21a0422a850d09822dec361402980021fec08e88270f6a0abc41282f505160a7c15d8821160600a435786b309aa1a14026c63f108500a6000811d0d2a1ed42fc86530662053c04f80290d0900fe01f882900021fec15d803f105200043fd81b9007e20a4410882b0f6a02840e98beb0402290c53b87290e321bfc1478b2900020cc450d814f0306015c02680fe8143007441f80370c6600fc414819f104e02a40508841023a20ac3da82f305f60bf419488430d8a18fc093801d107e0284420803f1052210c08e80a9033e209c01b863305e61b1431f832900021fec26b80fd0a8a1bbc41b8513105e127c05a4127824e178c2a485f902ed03f628a8be0815302a412588208153007441f803f105203f40ba832f159a1ed462c815f0e02082c42180a110820474000882b006e074c19686350e0a0bcc21f80a8849700fc41481f780020aec3fd4175807e20a400087fb05760284420803f1052210c31f80fd023a20840cf8827024b21046ae86af19ce13b42f7822d1be503f61618824814304946698125003a20fc01f882900021fec41587b5049620dc161882503ee1a943508cb709c6196433b80fd04b205d401b81d30a7e07a4050833283ef00fc41480010ff60b0c4128843024a2a7c413868d05d20aec410829b1076037c06987ad0ade088c0fb85668537007441f8037024a15742c0851b17ea0d7423f812510561ed434f829b09b618d42b041f783620c6c0fb42c3807e20a4154c001055e1fea125c03f105200043fd849b024a0abc4128a9f104e089c05a8174844f149c42140b5803a20fc01b8633016a0bcc56d8842834f0bcc3658842824b00fc41480010ff6049417482bb104215dc41587b5044e20ec0d381b8844f037c0698dd31819069e34e86990aba34c414d8041034d0496580803f105200043fd812503730abc4124125807e20a400087fb024a05d615d8820824b137c00081d3065a2b3419982fd0721020e17587530495010e1558824807f007441f8843008600fc42084df10561ed415a82ab056e208441287fb023e00dc0d988270c661a3418688fb11fe0494113869b0c6a18e40418ce30d962c8c28983dd0a8a12fc0ba83748107007441f8825006e1fec41587b50c0a02e40414043807e210400e883f0b4e0ad41558821104a055c01b88270c66010a041c1b9165100fe1548827010625dc41587b5043a2c6c11686af19ce135459185f9096613b426082c3104a00fc2f142c38862210a154c083043a25dc6ae822d19ce2c8c567830d1085020e041821d8da2210a041c08304330ad44104083907615743da82ab104a074c4218d31147206d44db86a70bf2)))) (q (q (q (ReplayFast.packedGroup 6 0xc9c29380b905a500d62d388ff061a00d410d852b0316151c1a04075803a20ec03188410c0e0024415804b104a0adc3fd807503a6073c166808b14420222045c607017e192a044c0090f6a007441d8063108200a402588250102181c5fa8843064e20d44158089104e0bac47f80e90e9a088c4c880bd0f5902264158009003a20ec03188410096209415b87fb00ea05bc0e786070cf60a2c463869f080231ec5cc407580121ed400e883b00c62104014804b104a020415b87fb0c0e2fd4193882b0dc212141e789910e9a08f417582c7042e0942031c843005220d400e883b00121a5403186d10d4e017c305809910422a3c04085d31049018e34086d10c4d017e15a800880930024179830d061e209c136882480870d545aa8362803b00744208029106a010c04b8009043a2c6a021c01d108225dc30d8009043a1aba00ec05f003a20fc0048043104e0aac41282b502522082021c043001201d44214043808600243078a61104e210c2d3868d061a00d423d804880bf210c0218029106a0024031882701120b9c02f868b0d120dcc07d804880bf00240218063005220d4413808905ce022c20484631646112402f408b805220d406b838901d2165c3d6846711dd02260218029106a002403185ad104e19ec1c4882b0d461a840a784d507d6180c15b83870556209405c828b18a22a6c15082d506de071c25985d11645018e2d381250d1a170c0544043808620bc03185f91581018e021882f005220d4004806301ae03a415b87ad0ff60fbc02a83550de1018e10c80088087010c0318029106a0dac1f7804880eb1a3418685670091018e0048029106a17e42048463164601d426a84c1098e13140314075805220d400e883f01a61fec00483270f6a0edc41b80490ade0cec2d682ab104220945b080b9023e00dc0e98153054618e41e340638d3e210c33d8827061a0b6c36586190b59010e014883500120ad407088210ff6183c115812b0c962b0420f882f008618cc014883510561ed403181fd0dc2103431a85ac80c7071c0e983890a42139a02fc8ef0091012e1558008809300a465488348013210c02580091076182c025800910760124547882100be0ab4412405f9052012c004883b0092017c2ae8583036e06fc01488351056038408287fa80bf017c0258009107620a4014806310821a04371406385d20c8202fc05f00c6022c26a804b001220ec024855d105200a441a882b0f6a2a3c2c185810a3606dc1aa83e70112169416a84e5071a20dc3c58d0b00ea1cec4c881db0bc21104109408b8096002441d80490aba20a4014882b1706160c2c081bf01130f9c1b086bb0eca1e2c27482e918c9018e02580090c1620ea02fc06310821a040148835001220ec024804b0966135402f84470cd202245c1882f09260d9c3154089842a12441cf809080c720a406f804a80bf12dc25c8049001220ec2ae8661096a0eec02580290f6a20dc0d184750182182c2c18581037e06dc63a404b80962104004883b0c0e00a441a801d1052012c42080091076012441587b5153e209c06987fb0112067411188430d1a240c2b38825058a0bcc28281f9013a0a22025c04b005220d434a888c80a3187c102824c809700a441a804b108220a4044805100be026434185750cd1017e025884112ee20a4014883501c21fec0be808900962104024882b0f6a17d435984b30bf20cc40f285e280a31994031404b805220d451688290096017c01488350112088c028890310850146414804b00be00a441a80890446067400e817d0236043c004883b009220ac3da8825058a07e402886910ace0b841798165143609ec14485f9049d0146414804b00be00a441a808901ae0f2c34688428097002441d8607105200a441a86a10cea19ec41380e10112159c04587fa8013210c414804b005220d40748089001215bc2b28cef0cd1012e08188251052049c0248029106a20ac070808902461fec0ce882102fa1bdc08d8115105e012c02887090289040e0818123824e00a441a80e10ff620a4044856f032e01240a089a9166e21040f2882f06d6048c2cb41279052049c06f8840829f00a441a86630cea1a2c34486a106e62a6a093c84312ee00a4371412390561ed42fc861b0c42192c3298b230c7218d420c84b310862d0431f864c820b05f432083e880a701f40298bac81a700a45144049805220d441480891052034c02480df805220ac0114049908220a40698049104e1a1c014883501c21fec06f810502fa0cc408a82f301da02e46838824820b1a1c01486e310850126171896f00922094081c2ad1041037e2b98029106a25dc12d40d3905200a441a882b01a6208415d82ad0ff6209406f882700f605b44208837088e035c074850f12ee19a206fc5c70111034e414801d005220d40fc80d301d2038406b8089058a143c11181ee81a720a441380490aee2104081883b01a60bcc06f4103805220d41c48977001e11ac1cd40d3904e20a4024857701a6037e4148827009215dc0148835111a26a451640d3908200a441a87b505ee0be41948843111a038434087fb059a0414210841f084e021c0f487a70ec60d8436b85f90d661354691870b0a89012601488350f6a0ccc4b6832d178a209417c82af0ff62e14030854d0a52021c0cc87630e761e9c3bd8bad00aa01244178dc30b5a) (ReplayFast.packedGroup 6 0x16440e4402580460304014800305c603ac458893f0202002418c89030be232246b080e30c85008e012800311ca004c31f893f0046053a012c003002618fc49f800901d6021c193893d116219ec35184d50d4217e447280230cfe225406d82ad10ae07240128004801f0344014800f00f6021403040b1819e0b7a030c3890cd2148403080cb01ee050a042c00300520344007801300f602141c486690a4217cc17680b1019e325c17086bd0632139c2b189270c36019203dc00f005222c403d893f0be60b8c00180130c7e03065c28e0281630e243888521070a24cc2da87bf11c61134477407b916200a400780eb0cf61a842fc85ba80c314842dd80d90181003e001800f02ca2414007815f10ae02c40758333065a054407988e500aa01841008bfb00120984312858500f622c2058c81101620abc44a40b1801e03cc472807b001202c44584165859624fa0afc905005215c42d98905005215c4007838911ca107407985a900ca16ac49f85f9096603ac62882d50d4903ce00182cb0109003e4828029001e215c2b88274801f24140b2808701a2000c1938421158217e40098557001e18440af81fd034208ec26a832d1066150a007c087064e004c2ab80f300520e24655800e82cb18cc5c440f381e6004a0afc029071215e40e3851d06f610845c48ac106ca098c2ec87610e2a18ea079c0d100520e2404383270aae18842cb83f90d650346043893d00061a3400986b7005225dc49f80eb116219d433f889501e6215c15786a8810f19ac04389c30025021e0038087101e004a043c2e9170a0afc408402981a200a4042c93f11ca008a014c02910ae0214014885701a224e430580030fb6004c31f817d055a194c44a8421084e107c1e186410332021c3b087a70dda1b5a014c0d11272182c040802881a3380c49c80d1029e24fc0af85fb0c1217e400180130c7e05f4458868111ca1f6c35984d50dde09042a285490a26191c19882f305f20bdc004820b18ae13d43b685d706fe297c2c6415f8006004c31f88b10fb628840be89a90ca6192c56082f905ee107c0cc820b0ec21ea437681c281a324e40a789bd116102c605880d0805b00b44c98cc282af0f7c1f18588829f189400441458a4e000a073c3270012039c06d85c881cf039c49c414384460b820a0c9270bed049e2778008824b13d400441238b320022072c0e50011047e27b8a2e823307c4273411780be004a082c36d0b2d040e0bc88d681d3212c000885681bf062400440d782ce231206ac4691199034e280800881831024471407580ea212a05fc863017e2e9c424800901a6217406a80e701c6030442b40d3801219ec3dc884d01ce038c06a88570f3e137c6dd804108c206745ab82cf068d0306641856f0f3d02fe431800901ce065442b40bd857e006a05cc79f014b038c004409981aa002200dc66b0572006c42540978d9a000a044c36b09d603ea03bc3a70a3901d60008de280db32fc00440638c1a3202025cc6b028500f60a18116804313ec004400d83d6087c57640038092002440f80030556236400086c08007000c02582d10cd60b12001c32711460b44432881f0012003448087f701ce30cc4a0819d00060084489805514a229a455a80f5007a2c4426a80970f0e046201ec6f90de61db439580a50309008645182d110ca003401089010fee0e341d2803c8007012c001896b001a0b4443289010fee055c0d985da801b000c4b580210012039c61989410ade320a001ca8900121dc4031881f004225dc02582d110ca24043fb8d610556228c00681b30252000c45f400d91460034489877105a2219440f802112021fdc2d8803d87022532006c77108aa01b41688865103e018c5ea802112ee1a5402a86f100120d546b0833f13e20e54006803d02660ce2036c02112ee1ac4116849c80430b44432895f0042244c036807511b21dc41ac811d00ee0adc40f805509e61bc45ea407792be0084489807511b201b403b8b8317a901de168886512be06ec0368771023a008448983590d5e17e42c4406d951601b419288d880db0b44432896b0042244c4af805f128201dc3038021122625044af87250012135406d8098806b051452840218012257c03a808905a2219401082950069008603a895f0112228c01082d101022192010c2d110ca02241c6802112d618545c886550cba06ec2c48bf5114624043fb835f15de036c40f828d090e0e8c0a2854e80430b4443288a30376236448087f700da0474181860b162607f40e7810b177a080c1488589084e18ec01083b10835022646c8089056e207c0048119117e0aac45186c105a2219448087f7023a0c0c054cc27118e0fcc0e583b102f6013c21382030ca612941dc408992d6022402f804901332504168886512021fdc303868f0766025e02582d110ca0014045c1910011022626a896b0012046445f867b195d01d602f894100022a2a025ca8b021e012c031c23311b1017e073800880970ae44b4404981b6002201ac60b005306ec512864b003b182c0dd861702aa0a445fa848103bd002601488350012007441d884300c62104303805f1042012c03a88250b4e020415b8035104e19ec34f84d50112022c0248337044202e2045c5a716f61b22044c05f1042012c4128009108601d43da801d107600a40408035104e2c0c15b87fb118e)) (q (ReplayFast.packedGroup 6 0x15e37f87a100ae01f4051825c817b02f4430416f80920672064c049019201d43fe40c982de012401a80c9035a06740ffc001042105be0b7804111ad05be02480350192201446087c9042205560dd840b0c2a289463b801d184e0a340fe8155074605bc2a7417980be05e20cec4fd1039032601a804904e2084422a800109fa040c3038a9f100603c40c7819d02ea053410c80c900230294008419d8002115427e81030c0e2a7c40184d5024e082c0558275071a06740ff823684eb1c944054273944a2fd40b6427189a20842134c00502ea090e0a680ea8453020c352404192ee00b4020405b82ee016a10dc01b11a907fe30386530c96368462a82cf0d3e0d7432c86790a7e09643be87a1085218ec63589d283db05d40a640f1836a03c404d408398aa1a7c167835d0cf219ec04141dd84f206a404d41af83320b720cec1910a1506360ed8546826717ac2f485c0822706640f240e7846607aa01fc19903d500d6089803f12ba039c468803517aa04cc3588d5d0d6a1a0c2228a5b03d904ce01f895d006a034a096cbd5016b25dc020c0d30d6100d607388d1006a0aac44d4035816a217447887e70092017c64c8817127206741f08b61008200d43c38112808302d442e8b03008100d601a83788227039c468803f12ba06244bb8112816b039c15a88d0808300fc4ae8977116e039c46881890332077201fcdb501ce2344155889b00820bcc0cc88b7051608cc04e803f056a217447887e7118e2c0c1d183ab1ab100fe02082f303fe256c07388d10556226c15a885d11e21f9c0cc8233116e027433d828b0252231c58186e9053e2c3427c80b5128a03b458c8939007e242a03bc08b068101160ba81ea808301140ff895b01ce234415a885d0556226c08780770082022c1a0854700be02ec0ed88b7000a077c09481270416070c3d5404181ce234403b80450176010445b40bb836a03c42a3809b031a0d0203bc60f0c9618cc53088b7008a01ae0ba81e4808b039c46882b50556226c47887e7067a0cfc10d82690c1e2984115864b038a04ac45b84190c66242c0ba82df05ba04cc4938c99048608a40d787ab025a01ac05d80451186178c03b84e684d3010445b81750ace326205ac0b504d1010607388d1056a2174155889b0cf613e458188c700be2d8449c80b500822be2136c3cf03960c12096c30b025a026a134c69b00820dd210dc0e7181d04c617984791832144c09841ff81ce0ae446841ed8806022c04c855507fa0022078c175035203c20dac1750372086a089c6af0d62339c23881250f5503c609682de809f07b4089804f01e21bcc0e581b503fd09860a281ea84b700745de421b84360b72128c46b1955093e565802a801f0004007424d828a07c2125c1450b5d08f60cc8ae68477218c01b88a08467069c0d2809a844f02941eb422181562d42015c3af00560ed210fc00100be003a10ec44709220514244421980d2002208ec11d0d6604940fb8b510386056407540e581ca112a10bc37d0731084e0308214829b088c0a6813305c1084602f80c0835705d40c880028037006c64341318c66077a058c0b10cd1016e1c581c303e200c628e8145070d009e02d842f00d202ea00dc2b1057a001c01888d10356006c42580070c1629fc4628535004e04c42b980ea826313640e386168063222400d824508aa15ec29883db07f600c402e8131041e0e242bd800709561b6c2f484ca826300c41fd805d071215ec0038457074212ac2f482110995009e12280070c1629fc4628889041e006e013801a81d702946474027804e001c0fc80eb02622334158888903a607f40d582111896235a075c0270db6235c26f80eb130a2332075c6db11ae001c01382b111122c4c4688473114a05d407580a5154a0bbc3e6413184260af4425800716e20ac410b40eb926604c407582e0804f084c01380070dbe0af453582b11096085e4688b131111084e122801b0562084a10ac1f1064607aa109c8c500aa274c44440dd828a0372108c9771636339c116812516a1006e68f801a841f0dec1c28c691199052628981451b2a2332004c1490011063e0c78008841713fc004406980d200220a3c147001104f609e8008831b063400442058a0e0022035c06b001101c6038800883ef1424004413382660022096c12d001104c6098800880071b2c00141f18d86000a0f5c6c700050796362800283bf1b2400141db8a56000a0e8c5a7000507262538002838715fc00141b98636000a0d4c31d0005069e1898002834b0c4400141a38a5a000a0d0c58b000506661868002832f0c3c00141918632000a0c4c6d10005061636a800282fb1a2c00141778d12000a0bac68d000505b668483d082cb196c0d2415f97260b4a0a7c55d0a35050e30d8270827f138c2544101857a09ca079c43b062903ae0d7820e81c70e2438840db8bf204fa068c0071af501ee341807a805313b4014401b857a006a067c0ad07ed030600788ca810f172c5f6408581f20a5a03dc61b1a55018e65b806318a21012030c525000500b631f800280532f545b4402587f6132a011c5050005003e0128895010e24f4011800f005222c4094885705ea0aec6864029810e008c00983270aae000c346802900123584030802d11c501862f68b9e804b021c01183270026155c01280290af2000c34083170012) (ReplayFast.packedGroup 6 0x123a079c359084203cc1cb8c790bf215f4359876b09aa2a1c1c140f583da004205bc04912ee11c40e18159002102ce092822080a3084401a8023012600ac05982ad111223043e489770486229414588c700a22bec07c86e9087204bc289851515860bcc17f80a1168202dc2d18650816f25dc00186330386192c1728aae80a30ab444489770486229446388c10f9202dc0758b6300a20b9435985f90bc502de46688c1016e231410380ea816f0d6421080f3072e0e0c3b5857d0ca502ce01582bb1009024e13881ff1a2e008c01a805f04a6030203ac0f9185900ae0158075005627ca025c6af10aa1ac2015c023006a00ac0dd80ff14f6182c32580f5003900ae08681ff00be012c0868115021e25dc08d802b01260b9435580eb028e089412a409392ee09a435983c10346113409e84d2805700d4025810d022a008c060810f0cd612b446680fd01260b2408888c5005613540fb824f150e10d405983c88057008c4bb82690c4600ac05b843481fb25dc060810f01fa05c467d826881fb1f24460811b184e355407e811d0d6617e45fa84390c96194c210842702da14ec28c8b5717c90476355811c82371ac435781250781045610d81ff021b00d40868245004603fe3058a21037628945de8c77003a28fc1e1853f173203fa086c04b021a0124033410d800e042e02482c48023026400840f58102182c0858a7b16662e440ab855b0cb6231414888c10f92185c0858bbd038e073c2138633039a0d4428e404b809607fc06640e1825610442c4858309c2157c35686ec8097012c50680e1009503c63198bbc819b05cc011404b806a008c4f981730182012c02bc0490205012e26f83c50c0e04fc01c8c1b059e2bbc09582410c96058412c87010e0a098c1ba817f0a8a056c19840278d5e339c2f484448047008c0968026807f120c10c402780460ad4011804b00ae00fc0788035004e0aac43181d1114203340ef8633047603240d081eb03160b040be8911054a10ac091855481e3009c02b803f10c600d447e8513028a252c0dd860b0f0e0b042c1865b04e5009e01182ab00ae012c01f8863006a008c0e888a1010603340ef8633047603240d081eb0316198c0ba817d068222f415285470516052c58182cd03c200d4025803f10c6015c47e87f30cd603c407c812f038e072c013837b09b217541c684a1068a24fa078c94b092e1244488862d127d033647e82f3033208cc45e809d05161ba44a583a3053e06f409b80ed043a24fa041c8a103a2144c0ed81450a8e252c07c897305e601da01fc0570046020c066803f0556211a01fc03500460744078861514c200fc42440f18a26051442c8afb1bc5033602b8083006a008c30a81d1064e29845de8633019a07940ba88a70f8a05541558081110d033630a8a61064e06640cb88a70f8a221c0aa80808107015c0418023006a03c430380cc81e300d401180f10c0e07441798199032e08cc424884705161ba442c805f002631e4428849702b903c60e8851303b605142a3885900ee0bcc0cb8be9108d020e01a86070106008c066c1d100ee151c0ed8b7b03bd020e0258057021e00d43038da1004608cc0c9819903a20c9c02f8013000a1354114405780ae008c02482ab1001015e0b789f3006a020c024805f100e06ec30a88111a4e28e40dd8615015e136c14c8203052233ac02b40838046020c15b819c819305dc0e181e48107012c0118327006a017c29b80bb03a2004c0458327056e201c401867b0c0e28c400284d5010502ee0e88199036a062c1a0818d008900fe0ba803e8097017c011804b055601a615c889e8097012c011803505722184024881b00d200644a480f9064e2c4c05d8015008e0bfc180815e817707440ba8199035e044c29e8573016101a601a81bb1506243a025c05f0046012c00382ab113d012e016802303a2001c009809b002a0a2c02580690033051404581d1092e057400c8553046610ac09381eb013f05dc58b4069800e218401a8967005a008c0e8801301360054145804b028a11bc3f788f90116243c02a8069068207ac0ef854704fa05dc28f82010296073c31640698046074404d8013011600d40d382330a8e01a404f8219013204ec1178256813f1354086404b804600d44a4804b0116074437482f30682151c0ed81eb02fa05dc58b820b0856155204dc1990175012e4a48a75121d00b60038cfe804f11dc23c84bd088208e2011c05f004603040648035004e01241568001033a1ec440082e90c2a0004196833305f60bf404f8652804f008c01a80c900920304000819d0c0e26f463c880302ce03c40c7827f004d008e01182ad0191008e02f8049006a03241388805111203040d688c10f92026c01688d70c2a04fc0cd80cd09aa136c25d835506be008c46680f915f6054c0af86290c6e2ef2011c8c503f2051424b80230aa208340b8820f022a046c2ae897501ea012a011c14502ea106421786490c66008c00140cd827e18545ab85dd08220b3c34f835f036e19e42b0409b816a00d41388049100a222406081ad118a235c30a80cd119a18545308afb114a144c02282f3037206a4374809b0cb2063c21782670d3d03360a2849703ba033453088a483bb063c2d041ad835a235c4bb802d081d06b630a8c78819b05140ba824d03ba07aa051c2df028a033203ec4d10181))) (q (q (ReplayFast.packedGroup 6 0xac0c5802f056e218c488804f1039002e02f814b0bf205ac0aa825700160d3419e833501da032403940bf81e202fc1aa85f90325062e02f8857120a346c408804f80aa2654027402b8056062c0ca8133827a052c05f80f106aa0fec26589d10266252a0c5c13d0296050c07885f906aa064c0c5817d163e19a20c9c4df158a2bba015c05f027a052c49f88570056183c530864b116218cc0ba8199031f1704058402b80be346c00980e3027a052c0a180d901c2238c0be81070f7e00ac0b284c315b1054e0a9813d12ee056c3588125069e005c0c2404f8842015458c88c30e3e013a0a6c1a1029901760ad82e4805f052c088400b80be052c05b83d9079a00bc02e825704aa002c13e8234830325dc0c0418d92ee1acc08780db0d7105360f3814c80b7016c09e804c8317038407e82a4830b052c2de418181b603cc35c417f836203dc124800880871084021408d83120232021c14f0296010a0bdc421169a0d5459880b68087019402180f08097012c136401d8b3600720bcc3570039047e08f801c820b041400e407b80f600720b8c5e50039010e021801c8113022400e400d801a0072065c0cb003905be2f9801c82db16a400e408d811a007209cc1390039021e043801c807700ec00e416b95360072080c1010039038e071801c82cf195c00e416591de00720afc6f70039057637d801c82b708b400e4157867600720aac3e50039054e176801c829f15c400e414d8bce0072032c0650039052e1c4801c828f382400e401f803e00720a1c5bb003904fe2e2801c827b148400e413b8b3e007207dc0fb003904de2bd801c825f0fbc00e40d981b20072095c5ab0039047666a801c8237282c00e4117960e007208ac5690039044e548801c8223320c00e410f973e0072086cc0d003903fe0258c2081fb118c00e40f38c360072078c595003903b61b8801c81c3102400e40db8c42007205fc593003902de2cb801c815f15bc00e409b86d20072042c36b003901c62e5801c80a3144c042404f87062c343b5817b0f22104a025c579003900d615a88468057004c0608223029a1b3c038833d0301008e3318586803b026c01180b7015e00d4025802b003a013c193860700a2017c5f1404f8c0e368402f8099014a0f845c982530f7e07b44588129009e01544ca8276816f00ac00e80070096008c01a805f016e24f204fc17d013d02de193860700a3137c02840af804600ac02580a98d2a028615a80be8137008c02580350c0e334c26740519b4208a2027c6070cf61a7c27c8a2102562fd4347804f037a1cb40288c0b0c96158412f8265052637e416b405186ea07a43378c02809f181c070404b803a00ac01180350096013c02882ab114237b447e87f3015202065ec88bc80a3012c68b404f80960284431404b805600740118035009601440c489770d62135435785f919ce187415582050136049406d8b25002e2e2c0398cf7051600cc1a18c271606231c5ab872517ea013c51a83450f2605ec213841280a3007401589770312339c358861d024a0adc5ca404b803a00ac4bb8189056a012a026c38b0386139a013c4c10429007604080350046014400e805f004600d405780b7009a19ac04081f90baa00d430581bb00a200ac0c48977004e16e205bcb83122102be01a808100a2012405780b7052a096a057c02b031202ba05bc38d0c1606ec49f881d114231dc0fe8345038e03c44a5856d0b05013602f802b004602dc01a808101da0614026893c81db008c05b80350102004c026c4df009902de01580ed016e045a01ec977007902de05b802b010200d430581bb14fe0ae448740b7805602dc076c1850312259a05bc02b015e0ae44b340af8056020401a81bb03f2014401189770d5e339c01381d5088a07940f881a70a6616dc61c81428103008c01a80810142218c30a80b681430ad4015408180a200ac011818912ee1abc35883ff0556009c22281e5017a07c417981a70c26028433582b5108e21240a1828b15a500760dd8615015e137c32580810039038632984110a820382066c175022618cc20540bd82ea044a028c03514f6008c01a802b00a2182c05982b5016f334c6f140b3856a218a028c02b006a06244bb86af0bf22a3c4bb802b0312339c357803500460124222818912ee1abc11e82ab0bf20ad442687b90ffa211c4248a25036e288402840a18056024e15a80bc80b302641134051829e15744ba8977118e07a437586b109aa08145ab8012807b0814358402b8422024c024880500a200ac0118035007a0164156888880b30164462820f0ad62ef4319816b01d500f63058805118207e42ae8583150a06dc0df8a21055a22244ba83bf07c200f2049c049006a024c028802b0046017c30580c10002019c40387b110020f0c329842102ce2ef431980a10ad6180400840a196c6178a049c03500a2008c02480cd02f2182c02f82e909160302028c05100560124156805f046d014602881ff012601440158023006a02cc0248a0d0e121ec4403897703f2030407a880305ea0a2c549829f03ae1a1426a84d709ba1acc2fc8a2518f2053c0e081650e5e028413540b380be024c0288977004600d40608049100e1ec405b80f5100603cc40580ed0d6607dc05940ed85160bd414f80ed018217e4203822101fa11a421c80a1053903f622681a3070a) (ReplayFast.packedGroup 6 0x4a40178b24806313540c6402f82ea066416e853d00d500ae00088030ffa200401b8175033218cc16f84cd0005008e0af802302ad0066000817503e9001e15c80490002001c02f802b127a0aac40d809300d2074c00c894901f200bc00a828b054100be0e881991c360112015c05f005600bc40e893f0556000447e87f303f2228411d81b30c66074404180bb071e077a017c2ab0056017c017860f08e6192c31981d1002600c4019c0bd100500c60008031114e1f140d988868063074405e402f8056017c00e80990116074405d8013005e1354105812700662ebc018826e8067000401b81290c662c9407e8177016e04140ac834c80570aac15a88630056017c01a860f056a1ff442b8a61109207440cc80450a26051457d885880570ad400e802b174e215c424867b005e13543518031821a1a7a017c1d1011600fc03b8555075a0ea4078402b810a1284010808901ca11b2003c049000e00ac4b38195173a0c245528355086e03ec0be81648057000400587f311fa207401582b510c606cc04a402b80020aac15a88a110c604a4040401f806606ca00ec099015e02941a9400b8132029400e8110800f017c49e8001000e22c4155889502520282003c811127e37a45f187db11ca0f84307852f0003017c0058137000e25dc024802b00360304000809700ce0af400f802f00da02aa003c00b00be001c0e48100800f0124005805f000e00ac00d80c100fe040a015c2b90017002c018802b055a017c155897702960124033803b01ae015401c80d3031a1acc027850304020e1c03c4039829605ea015c04900be002c01882ab018205bc09e897702f210dc033800f008200e4015804309aa1aac22c8355028d010e071816f12ee052c0c6810f020e0f5411881ee808325dc02e86b0807304f44bb805f0296064405882b30b82173409d40318092002c14a805f055a0aac06081030076010c01c80d7006200046ba8807008100c600582ad00be00ec06b814b100a09c402a840b08e6080431988a5038e00c40d5403980be002c1558103018200e402580011aea201c350867b1006048407a404b827a017c005814b04e211cc452840b032205d4319818e8087002c155805f020603040a5817309be00046ba848b158e0d540b54041865a0ccc6288cb70186054413582870e4e1cf40298182807703a43fe402b8296068408c400b8016017c49e80430092002c40d802b056a074402f814b0082013401d820b013e2c5c0e1805b0192093444581a503e500ee015804b0116074402f803b028a12bc2ac80cf0906002201dc14b0056010404581d10016155401d809f07ea0fc405b404d829600ac020800b0096005444f81d1027a00644a4804705e6032458b809b01e1010604581d102fa018409381eb0aaa08cc05680f7001100ee01581d1001607c40f58555038608cc2168b16807317e40a1400b80560104005402f83860134493807a801700ac02f800b005e015c68b803910c622843c381d111fa052c045803b1222015455a8201038e012c45e88c7082a02742128233014e0d041bd828503421472025c1d100be052c0ba819904c202c201dc05f026624fa017c05f0016015c00588a1005600e443180bb117a017c49f82b7033a2c0c463808303a200bc47e87f30116048c01d855500ee244420c84af00aa029c2378ab5073a2c341ad804a8073017c15a82bb0205002e024802b00b2002c1624025802203aa005c05f03a2022c012800b0c1e11cc06688ab110e212445387c51006001411585ff00aa1e1c26a841d156a26440b0869e8017017c0e8808b029602ec017800b00ca001401c4065824e082c12880fa8073022c0e8803f0aaa033c00480f701f60fc458e400b813202ec045805f001600e400284d5024e082c34f867b164900e604c80b8804b022c02f81d1002600ec307802514c200e442488b319f6001201dc13d011607440a58065007603dc0be8061024e086407340658286038409e814b01e203640718185069a0d3c0be810680b30aec01582b500ca053c0a580f107f602fc26581c30c02016205fc14d01be01940a7814b01e20fec06c822102fa049c08380bf014a0f5205fc0650296078c0bf402f8296070c0bb80fd005d01de04581d10aa600fe04581d103b600fc2a3823300ed00be0a0805a805700bc015805f127a010c031c97703121ac40ad8c7c809f11340ae402f8056017c49e802f00871c3c46a402f8056259c15a802f00860714487404380be00ac49e82b512ce00bc0128c4b1291009609e814b0b82050c0e1802501e100e602f814b02ea06640d780b1124e04ea017c02b10c2017c49e802d005e243c06880150cf6108402a814b15de05ac1aa839c805f00ac02f893d0296038c0a185f9027205f4083884f15de07b4062402b805600bc085805f03f200e46e382368073017c0a5814f01e20d5403280f301b605b44bb80c1008600e4000896f0576200c58f89b28073052c15d8b51118a2014083805f0182038c10787cd03c604fa017c05f005603040b98039005e01fc4504039805605cc02f80c1005e22846c38451110d00be017802b02e6017c01c8049018200040818d75100e018a017c02b029e0aec02f80c1029602fc081402b805625dc0c482b50d5e1ac40ad8ce70bf2054c0928ac111bd00ae15a805f0056225401788a08057)) (q (ReplayFast.packedGroup 5 0x2e0038003001e03d415688030cfe08da004c0070006017c00786951aea27740604003800e007400d8003003e235c0058473081622943198175058a06440d580a30031000e0038001003a201400f88d70016183c23988a502ea017c15680c1111200940528aa7015e04d426a80df0042035c08b81490f8e082406a8aff0362147c0b28003089a0b6400b8113001100860578071010e046c07884cb06aa2b9c57f845d05e6071c077401f938e02d200ec0070002230402f80c1003a212c402817312ee00945b180af02ca05ec21b845b08ba2f3c26a80ff0d661d84281863504d5007600080070036017c06088050f922304005819511ae0ab4444801d01ae024425881d901aa031c21b844d0062116a00ec071000e017c060800b032a235c4bb8025015e059459080f08017017c03e800785560124005800700d1004e00083d90425001e15c80010016024c0e98007103619c4487400b8092002c00988a112ee0624358815b19ce04945c54013803a04b40008007003e07e4335800b003a067404780370c66074404887f311fa0bc4125824d0026198c0be81b30255007e00e81d1003e25dc0ad8ce700520ad458e401f801602ca00ec0010016001c00e81d30252007c4bb81890d5e1ac40ad8ce70bf2194c21088ab11be0664567401f800e2444338881c803b001c03780a10312007c01e81868017001c005888f1002009c01581d1003a11cc20588870c6602f200ec001000e002c4478801004e07e4335808f00aa008444b801d042d00860058007111e2004013802b028a0082015c001000e07e4335808f005d009e01a800b8002009c01b81d3025218cc00581d1005600cc4f6800080570744003880b115606640ba8045049a00e2005c001004e001c33581f9011e04a4048800b038a00bc401819902ea159c0b180cb0962031c015402f969a00761aa801d01e1009e000866b000e024405481d1004e00ec23982b50ffa023c01780d910b2092c0a282150cc6047201dc0a9064e14dc013803b056a212201dc00103a20ad40cc8175008a0984289807510b100e60288906805f00041be804701f204c2013c007056a2142010c001000e07e4335808f011600746c380210256049c002400b800e017c00589048043022c0038491088e0084013811f0aa20a0421940278002024424884470042047c20b86fd022a07ec29185ae800f0ae415b8006804700041ec8026800f001c031800712ee062435884d50046004c60d801f800206240ad897719ce0aac35886af011a0ad40928b8b163a059c5ca801700e6007a011c001000e06240ad897719ce0aac358808d004630dc66f8b1d002e) (q (ReplayFast.packedGroup 3 0x4003800500be003c40d81c902ea059400984528003000400380050006017c007881b039205c40488499028a037424682b10cca113c084816904c1001e003805f001a0024081400d800e0004001800500be003c40d8977012e019c15e82370ffa067c00a823f1aba008c0c0400b800a00b410f8002800b001c02f80c10006003c002819d0206019c11b87b1100e19ac1e182c50002000c4bb801116c6178c2fc8aaf023604bc0fb807104a1001600280090006017c00786951aea1ec4000860f0666310c0a88246800b001c004800300be003c34a8d750cd603d4401867b00161a8c3fe82c500221354002800d01bd) (ReplayFast.packedGroup 0 0x490006002c003805f001e067400084731005000604c80030022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478461 : (runProg 6 (evenMask 217) (s2478461,get4 s2478461 0) p2478461).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H4 := by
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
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
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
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
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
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
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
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
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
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
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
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
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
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
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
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
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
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
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h24 h28 h44 h52 h56 h58 h59 h63 h64 h74 h90 h92 h94 h122 h123 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u26 := (R u90 Z1288 90)
  have u89 := (R u92 (R u90 (R u74 Z1317 74) 90) 92)
  have u82 := (R u92 (R u90 (R u74 Z1328 74) 90) 92)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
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
  have good : Claims4 f s2478461 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3943,(R u1 Z5 1),(R u1 Z5 1)⟩,(R (R (R (R Z995 u24 24) u28 28) u52 52) u148 148),(R u101 Z1940 101),Z2758⟩,⟨⟨(R u7 Z314 7),Z4014,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1222,Z2207,(R u121 Z3132 121)⟩,⟨⟨Z519,(R Z4101 u63 63),Z519,Z519⟩,Z1565,Z2371,Z3353⟩,⟨(R Z779 u14 14),Z1788,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3692⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3960 u14 14),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1051,(R u56 Z2028 56),Z2796⟩,⟨⟨(R u7 Z339 7),Z4048,(R u7 Z339 7),(R u7 Z339 7)⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2260,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨⟨(R u92 (R u74 Z584 74) 92),Z4120,(R u92 (R u74 Z584 74) 92),(R u92 (R u74 Z584 74) 92)⟩,Z1601,(R Z2408 u63 63),Z3443⟩,⟨(R u1 Z817 1),Z1846,Z2610,Z3820⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3978 u14 14),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R (R Z1099 u24 24) u150 150),(R u57 Z2080 57),Z2850⟩,⟨⟨(R u1 Z401 1),Z4065,(R u1 Z401 1),(R u1 Z401 1)⟩,(R u92 Z1438 92),(R u101 Z2304 101),Z3257⟩,⟨⟨(R u74 Z685 74),(R Z4139 u63 63),(R u74 Z685 74),(R u74 Z685 74)⟩,(R Z1656 u94 94),Z2450,Z3519⟩,⟨(R Z885 u26 26),(R u37 Z1880 37),Z2676,Z3905⟩⟩,⟨⟨⟨Z247,Z3996,Z247,Z247⟩,(R u7 Z1146 7),(R (R (R (R Z2143 u10 10) u44 44) u58 58) u170 170),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R u90 (R u74 Z482 74) 90),Z4083,(R u90 (R u74 Z482 74) 90),(R u90 (R u74 Z482 74) 90)⟩,(R (R Z1498 u89 89) u94 94),Z2343,(R Z3312 u120 120)⟩,⟨⟨(R u71 Z740 71),Z4159,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1734,(R u57 Z2497 57),Z3632⟩,⟨Z944,(R u37 Z1907 37),(R u37 Z2714 37),Z3924⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3947,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u92 Z1005 92),(R u37 (R u7 Z1962 7) 37),(R u56 Z2765 56)⟩,⟨⟨(R u71 Z319 71),Z4035,(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z1234 u120 120),(R Z2219 u123 123),(R u121 Z3142 121)⟩,⟨⟨Z540,Z4107,Z540,Z540⟩,Z1581,Z2375,Z3375⟩,⟨Z788,Z1814,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3743⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R Z3965 u14 14),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,Z1060,Z2033,(R Z2800 u120 120)⟩,⟨⟨(R u71 Z362 71),Z4052,(R u71 Z362 71),(R u71 Z362 71)⟩,(R (R Z1393 u89 89) u123 123),Z2267,Z3187⟩,⟨⟨(R (R Z620 u5 5) u14 14),Z4126,(R (R Z620 u5 5) u14 14),(R (R Z620 u5 5) u14 14)⟩,Z1609,Z2415,Z3470⟩,⟨(R Z833 u145 145),Z1855,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3825⟩⟩,⟨⟨⟨Z155,Z3983,Z155,Z155⟩,Z1112,(R u121 Z2096 121),(R (R (R u56 (R Z2880 u52 52) 56) u64 64) u184 184)⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z4069,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,Z1448,(R u101 Z2313 101),(R Z3262 u123 123)⟩,⟨⟨(R Z702 u94 94),Z4144,(R Z702 u94 94),(R Z702 u94 94)⟩,(R u37 (R u1 Z1677 1) 37),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3598⟩,⟨Z918,(R u101 Z1889 101),Z2687,Z3909⟩⟩,⟨⟨⟨Z287,Z4001,Z287,Z287⟩,(R u71 Z1161 71),(R u74 Z2156 74),(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123)⟩,⟨⟨(R u90 (R u74 Z486 74) 90),Z4087,(R u90 (R u74 Z486 74) 90),(R u90 (R u74 Z486 74) 90)⟩,Z1515,(R Z2354 u14 14),Z3318⟩,⟨⟨(R u71 Z748 71),(R Z4166 u63 63),(R u71 Z748 71),(R u71 Z748 71)⟩,Z1750,Z2511,Z3644⟩,⟨Z952,(R u37 Z1911 37),(R u101 Z2729 101),Z3928⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3951,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1028,(R u101 (R u71 Z1988 71) 101),(R u56 Z2769 56)⟩,⟨⟨(R u71 Z327 71),Z4039,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u57 Z1253 57),Z2250,(R u121 Z3150 121)⟩,⟨⟨Z551,Z4112,Z551,Z551⟩,Z1588,Z2380,Z3385⟩,⟨Z800,Z1822,(R Z2588 u122 122),Z3753⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R Z3969 u14 14),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,(R Z1073 u69 69),(R Z2058 u120 120),(R Z2805 u120 120)⟩,⟨⟨(R u71 Z366 71),Z4056,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u92 (R u90 Z1424 90) 92),Z2275,(R (R Z3207 u94 94) u122 122)⟩,⟨⟨Z631,(R Z4130 u63 63),Z631,Z631⟩,(R (R (R (R Z1631 u24 24) u28 28) u64 64) u160 160),Z2427,Z3489⟩,⟨(R (R Z859 u82 82) u89 89),Z1866,Z2632,Z3895⟩⟩,⟨⟨⟨Z159,Z3987,Z159,Z159⟩,(R Z1125 u82 82),(R u121 Z2109 121),(R (R (R u56 (R (R Z2884 u24 24) u52 52) 56) u64 64) u184 184)⟩,⟨⟨(R u74 Z467 74),Z4073,(R u74 Z467 74),(R u74 Z467 74)⟩,(R Z1470 u157 157),(R u101 Z2322 101),Z3294⟩,⟨⟨(R u7 Z713 7),Z4148,(R u7 Z713 7),(R u7 Z713 7)⟩,(R u101 (R u65 Z1703 65) 101),Z2483,Z3603⟩,⟨Z924,(R u101 Z1895 101),(R Z2696 u120 120),Z3914⟩⟩,⟨⟨⟨Z293,Z4005,Z293,Z293⟩,(R u71 Z1169 71),Z2188,(R u92 Z3098 92)⟩,⟨⟨Z496,Z4091,Z496,Z496⟩,(R (R Z1526 u14 14) u26 26),Z2361,Z3322⟩,⟨Z758,Z1757,(R u121 Z2525 121),Z3663⟩,⟨Z961,(R u101 Z1932 101),(R u101 Z2738 101),Z3934⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3955,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1046 u5 5),Z2011,Z2778⟩,⟨⟨(R u71 Z332 71),Z4043,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1355,Z2255,Z3167⟩,⟨⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z4116,(R (R (R Z571 u28 28) u44 44) u140 140),(R (R (R Z571 u28 28) u44 44) u140 140)⟩,Z1592,Z2389,Z3424⟩,⟨Z809,(R (R (R Z1842 u44 44) u52 52) u164 164),(R (R Z2593 u82 82) u122 122),Z3769⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3973 u14 14),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1083,(R u57 Z2067 57),(R u56 Z2813 56)⟩,⟨⟨(R u71 Z370 71),Z4060,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u92 (R u90 Z1433 90) 92),(R u37 Z2284 37),Z3241⟩,⟨⟨(R Z647 u69 69),Z4134,(R Z647 u69 69),(R Z647 u69 69)⟩,(R u92 Z1639 92),Z2435,Z3500⟩,⟨Z876,(R u37 Z1873 37),(R Z2644 u123 123),Z3899⟩⟩,⟨⟨⟨Z164,Z3991,Z164,Z164⟩,Z1129,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u57 Z2925 57)⟩,⟨⟨(R u74 Z477 74),(R Z4078 u63 63),(R u74 Z477 74),(R u74 Z477 74)⟩,Z1487,Z2332,Z3302⟩,⟨⟨(R u7 Z723 7),Z4153,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1726,Z2487,Z3610⟩,⟨Z935,(R u101 Z1901 101),(R u37 Z2703 37),Z3920⟩⟩,⟨⟨⟨(R u7 Z303 7),Z4009,(R u7 Z303 7),(R u7 Z303 7)⟩,(R u71 Z1175 71),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u57 Z3111 57)⟩,⟨⟨Z503,Z4097,Z503,Z503⟩,Z1556,Z2367,Z3327⟩,⟨Z775,Z1763,Z2541,Z3670⟩,⟨Z970,(R u101 Z1936 101),Z2753,(R Z3938 u63 63)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3944,(R u1 Z6 1),(R u1 Z6 1)⟩,(R (R (R (R Z996 u24 24) u28 28) u52 52) u148 148),(R u101 Z1941 101),Z2760⟩,⟨⟨(R u7 Z315 7),Z4015,(R u7 Z315 7),(R u7 Z315 7)⟩,(R Z1230 u120 120),Z2209,(R u121 Z3136 121)⟩,⟨⟨Z523,(R Z4102 u63 63),Z523,Z523⟩,(R Z1577 u63 63),Z2372,Z3359⟩,⟨(R Z780 u14 14),Z1791,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3696⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3961 u14 14),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1054,Z2029,Z2797⟩,⟨⟨(R u7 Z341 7),(R Z4049 u63 63),(R u7 Z341 7),(R u7 Z341 7)⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2261,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨⟨(R u92 (R u74 Z586 74) 92),Z4121,(R u92 (R u74 Z586 74) 92),(R u92 (R u74 Z586 74) 92)⟩,Z1602,Z2409,Z3446⟩,⟨(R u1 Z821 1),Z1847,Z2613,Z3821⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z3979 u14 14) u63 63),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R (R Z1100 u24 24) u150 150),(R u57 Z2083 57),(R Z2855 u120 120)⟩,⟨⟨(R u1 Z405 1),Z4066,(R u1 Z405 1),(R u1 Z405 1)⟩,(R u92 Z1440 92),(R u101 Z2307 101),(R Z3258 u123 123)⟩,⟨⟨(R u74 Z689 74),Z4140,(R u74 Z689 74),(R u74 Z689 74)⟩,Z1659,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3521⟩,⟨(R Z886 u26 26),(R u37 Z1883 37),Z2677,Z3906⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u14 14),Z3997,(R (R Z269 u5 5) u14 14),(R (R Z269 u5 5) u14 14)⟩,(R u7 Z1148 7),Z2145,(R u121 Z2939 121)⟩,⟨⟨(R u90 (R u74 Z483 74) 90),Z4084,(R u90 (R u74 Z483 74) 90),(R u90 (R u74 Z483 74) 90)⟩,Z1502,Z2346,(R Z3315 u120 120)⟩,⟨⟨(R u71 Z742 71),Z4160,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1735,(R u57 Z2499 57),Z3633⟩,⟨Z947,(R u37 Z1908 37),(R u37 Z2716 37),Z3925⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3948,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u92 Z1014 92),(R u37 (R u7 Z1971 7) 37),(R u56 Z2766 56)⟩,⟨⟨(R u71 Z320 71),Z4036,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u57 Z1248 57),(R Z2220 u123 123),(R u121 Z3143 121)⟩,⟨⟨Z541,Z4108,Z541,Z541⟩,Z1582,Z2376,Z3380⟩,⟨Z794,Z1817,Z2568,Z3745⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3966 u14 14),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1064,Z2048,(R Z2801 u120 120)⟩,⟨⟨(R u71 Z363 71),Z4053,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u92 (R u90 Z1421 90) 92),Z2271,Z3198⟩,⟨⟨(R (R Z621 u5 5) u14 14),Z4127,(R (R Z621 u5 5) u14 14),(R (R Z621 u5 5) u14 14)⟩,(R (R (R Z1627 u24 24) u28 28) u160 160),Z2418,Z3472⟩,⟨(R u65 Z849 65),Z1858,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3854⟩⟩,⟨⟨⟨Z156,Z3984,Z156,Z156⟩,Z1118,(R u121 Z2100 121),(R (R (R u56 (R (R Z2881 u24 24) u52 52) 56) u64 64) u184 184)⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z4070,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,Z1451,(R u101 Z2316 101),(R Z3263 u123 123)⟩,⟨⟨Z705,Z4145,Z705,Z705⟩,(R u37 (R u1 Z1678 1) 37),Z2464,Z3599⟩,⟨Z919,(R u101 Z1890 101),Z2689,Z3910⟩⟩,⟨⟨⟨Z288,Z4002,Z288,Z288⟩,(R u71 Z1163 71),(R u74 Z2161 74),Z3052⟩,⟨⟨(R u74 Z488 74),Z4088,(R u74 Z488 74),(R u74 Z488 74)⟩,(R (R Z1521 u14 14) u26 26),Z2356,Z3319⟩,⟨⟨(R u71 Z749 71),(R Z4167 u63 63),(R u71 Z749 71),(R u71 Z749 71)⟩,Z1752,(R u121 Z2516 121),Z3645⟩,⟨Z954,(R u37 Z1913 37),(R u101 Z2732 101),Z3929⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3952,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1032,(R u101 (R u71 Z1997 71) 101),Z2770⟩,⟨⟨(R u71 Z328 71),Z4040,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u57 Z1254 57),Z2251,Z3155⟩,⟨⟨(R (R (R Z567 u10 10) u28 28) u140 140),(R Z4113 u63 63),(R (R (R Z567 u10 10) u28 28) u140 140),(R (R (R Z567 u10 10) u28 28) u140 140)⟩,Z1589,Z2382,Z3386⟩,⟨Z804,Z1825,(R (R Z2589 u82 82) u122 122),Z3754⟩⟩,⟨⟨⟨Z88,(R Z3970 u14 14),Z88,Z88⟩,(R Z1074 u69 69),(R Z2060 u120 120),Z2806⟩,⟨⟨(R u71 Z367 71),Z4057,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u92 Z1425 92),Z2276,(R (R Z3209 u94 94) u122 122)⟩,⟨⟨Z635,(R Z4131 u63 63),Z635,Z635⟩,(R (R (R (R Z1632 u24 24) u28 28) u64 64) u160 160),Z2430,Z3491⟩,⟨Z865,Z1868,Z2633,Z3896⟩⟩,⟨⟨⟨Z160,Z3988,Z160,Z160⟩,(R Z1126 u94 94),Z2112,(R (R (R u56 (R (R Z2885 u24 24) u52 52) 56) u64 64) u184 184)⟩,⟨⟨(R u90 (R u74 Z469 74) 90),Z4074,(R u90 (R u74 Z469 74) 90),(R u90 (R u74 Z469 74) 90)⟩,(R Z1471 u157 157),Z2325,Z3296⟩,⟨⟨(R u7 Z714 7),Z4150,(R u7 Z714 7),(R u7 Z714 7)⟩,(R u101 (R u65 Z1704 65) 101),Z2484,Z3604⟩,⟨Z926,(R u101 Z1896 101),(R Z2698 u120 120),Z3916⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4006,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u71 Z1171 71),(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z497,Z4092,Z497,Z497⟩,Z1553,Z2362,Z3323⟩,⟨Z764,Z1758,(R u121 Z2529 121),Z3665⟩,⟨Z964,(R u101 Z1933 101),(R u101 Z2742 101),Z3935⟩⟩⟩,⟨⟨⟨⟨Z35,Z3957,Z35,Z35⟩,(R Z1047 u5 5),Z2022,Z2784⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4044,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1358,Z2256,Z3168⟩,⟨⟨(R (R (R (R Z572 u10 10) u28 28) u44 44) u140 140),Z4117,(R (R (R (R Z572 u10 10) u28 28) u44 44) u140 140),(R (R (R (R Z572 u10 10) u28 28) u44 44) u140 140)⟩,Z1594,Z2404,Z3425⟩,⟨Z810,(R (R (R Z1843 u44 44) u52 52) u164 164),Z2594,Z3773⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3974 u14 14),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1094,(R u57 Z2070 57),(R Z2832 u63 63)⟩,⟨⟨Z386,Z4062,Z386,Z386⟩,(R u92 (R u90 Z1434 90) 92),(R u37 Z2285 37),Z3245⟩,⟨⟨(R Z651 u69 69),Z4135,(R Z651 u69 69),(R Z651 u69 69)⟩,(R u92 Z1649 92),Z2437,Z3501⟩,⟨Z877,(R u37 Z1875 37),(R Z2645 u123 123),Z3900⟩⟩,⟨⟨⟨Z186,Z3992,Z186,Z186⟩,(R u7 Z1141 7),(R (R (R (R Z2140 u10 10) u44 44) u58 58) u170 170),(R u57 Z2926 57)⟩,⟨⟨(R u90 (R u74 Z478 74) 90),Z4079,(R u90 (R u74 Z478 74) 90),(R u90 (R u74 Z478 74) 90)⟩,(R (R Z1494 u89 89) u94 94),Z2335,Z3303⟩,⟨⟨(R u7 Z725 7),Z4155,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1727,Z2488,Z3611⟩,⟨Z938,(R u101 (R Z1904 u69 69) 101),(R u37 Z2706 37),Z3921⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4010,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1209,Z2198,(R u57 Z3112 57)⟩,⟨⟨Z509,Z4098,Z509,Z509⟩,Z1558,Z2368,Z3328⟩,⟨Z776,Z1765,Z2547,Z3689⟩,⟨Z973,(R u101 Z1937 101),(R u56 Z2754 56),(R Z3939 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3945,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u92 Z1001 92),Z1957,Z2762⟩,⟨⟨(R u7 Z316 7),(R Z4016 u63 63),(R u7 Z316 7),(R u7 Z316 7)⟩,(R Z1231 u120 120),Z2214,(R u121 Z3137 121)⟩,⟨⟨Z535,Z4105,Z535,Z535⟩,(R Z1578 u63 63),Z2373,Z3372⟩,⟨(R Z782 u14 14),Z1799,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3706⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3963 u14 14),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1056,(R u56 Z2030 56),Z2798⟩,⟨⟨(R u7 Z343 7),Z4050,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u92 Z1372 92),Z2263,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨⟨Z599,Z4122,Z599,Z599⟩,Z1604,Z2411,Z3449⟩,⟨(R u1 Z823 1),Z1852,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3823⟩⟩,⟨⟨⟨Z141,Z3980,Z141,Z141⟩,(R (R Z1102 u24 24) u150 150),Z2086,(R Z2856 u120 120)⟩,⟨⟨(R (R Z410 u10 10) u137 137),Z4067,(R (R Z410 u10 10) u137 137),(R (R Z410 u10 10) u137 137)⟩,(R u92 Z1445 92),(R u101 Z2310 101),(R Z3259 u123 123)⟩,⟨⟨(R u74 Z691 74),Z4141,(R u74 Z691 74),(R u74 Z691 74)⟩,(R u37 (R u1 Z1666 1) 37),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3524⟩,⟨(R Z889 u26 26),(R u37 Z1885 37),Z2681,Z3907⟩⟩,⟨⟨⟨(R (R Z271 u5 5) u14 14),(R Z3998 u63 63),(R (R Z271 u5 5) u14 14),(R (R Z271 u5 5) u14 14)⟩,(R u7 Z1149 7),(R u74 Z2150 74),(R u121 Z2940 121)⟩,⟨⟨(R u74 Z484 74),Z4085,(R u74 Z484 74),(R u74 Z484 74)⟩,Z1504,(R Z2351 u14 14),(R Z3316 u120 120)⟩,⟨⟨(R u71 Z745 71),(R Z4161 u63 63),(R u71 Z745 71),(R u71 Z745 71)⟩,Z1737,(R u57 Z2503 57),Z3635⟩,⟨Z948,(R u37 Z1909 37),(R u37 Z2719 37),Z3926⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3949,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u92 Z1016 92),(R u37 (R u7 Z1973 7) 37),(R u56 Z2767 56)⟩,⟨⟨(R u71 Z321 71),Z4037,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u57 Z1250 57),(R Z2221 u123 123),(R u121 Z3144 121)⟩,⟨⟨Z543,Z4109,Z543,Z543⟩,Z1583,Z2377,Z3382⟩,⟨Z798,Z1818,Z2573,Z3746⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R Z3967 u14 14),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,Z1067,Z2052,(R Z2802 u120 120)⟩,⟨⟨(R u71 Z364 71),Z4054,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u92 (R u90 Z1422 90) 92),Z2272,(R Z3205 u122 122)⟩,⟨⟨Z628,Z4128,Z628,Z628⟩,(R (R (R (R Z1628 u24 24) u28 28) u64 64) u160 160),Z2420,Z3475⟩,⟨(R u65 Z853 65),Z1861,Z2621,Z3866⟩⟩,⟨⟨⟨Z157,Z3985,Z157,Z157⟩,(R (R Z1123 u82 82) u94 94),(R u121 Z2102 121),(R (R u56 (R (R Z2882 u24 24) u52 52) 56) u184 184)⟩,⟨⟨(R u65 Z424 65),Z4071,(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1468 u157 157),(R u101 Z2317 101),Z3291⟩,⟨⟨(R u7 Z707 7),(R Z4146 u63 63),(R u7 Z707 7),(R u7 Z707 7)⟩,(R u101 (R u65 Z1692 65) 101),Z2471,Z3601⟩,⟨Z921,(R u101 Z1891 101),Z2693,Z3912⟩⟩,⟨⟨⟨Z290,Z4003,Z290,Z290⟩,(R u71 Z1165 71),(R Z2164 u122 122),(R u92 Z3096 92)⟩,⟨⟨Z493,Z4089,Z493,Z493⟩,(R (R Z1523 u14 14) u26 26),Z2358,Z3320⟩,⟨(R u71 Z751 71),Z1754,(R u121 Z2519 121),Z3651⟩,⟨Z956,(R u37 Z1914 37),(R u101 Z2734 101),Z3930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3953,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1034,(R u101 (R u71 Z1999 71) 101),Z2771⟩,⟨⟨(R u71 Z330 71),Z4041,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1341,Z2252,Z3158⟩,⟨⟨(R (R (R (R Z569 u10 10) u28 28) u44 44) u140 140),Z4114,(R (R (R (R Z569 u10 10) u28 28) u44 44) u140 140),(R (R (R (R Z569 u10 10) u28 28) u44 44) u140 140)⟩,Z1590,Z2383,Z3388⟩,⟨Z805,Z1831,(R (R Z2591 u82 82) u122 122),Z3756⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3971 u14 14),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1075 u69 69),(R Z2061 u120 120),(R u56 Z2807 56)⟩,⟨⟨(R u71 Z368 71),Z4058,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u92 (R u90 Z1431 90) 92),(R u37 Z2278 37),(R (R Z3210 u94 94) u122 122)⟩,⟨⟨Z641,Z4132,Z641,Z641⟩,(R u92 Z1637 92),Z2432,Z3495⟩,⟨Z868,Z1869,(R Z2641 u123 123),(R Z3897 u14 14)⟩⟩,⟨⟨⟨Z161,Z3989,Z161,Z161⟩,(R (R Z1127 u82 82) u94 94),Z2117,(R u57 Z2923 57)⟩,⟨⟨(R u90 (R u74 Z472 74) 90),Z4076,(R u90 (R u74 Z472 74) 90),(R u90 (R u74 Z472 74) 90)⟩,(R Z1472 u157 157),Z2329,Z3297⟩,⟨⟨(R u7 Z716 7),Z4151,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1712,Z2485,Z3608⟩,⟨Z928,(R u101 Z1898 101),(R Z2699 u120 120),Z3918⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4007,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u71 Z1172 71),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3105⟩,⟨⟨Z499,Z4093,Z499,Z499⟩,Z1554,Z2365,Z3324⟩,⟨Z765,Z1760,(R u121 Z2532 121),Z3666⟩,⟨Z966,(R u101 Z1934 101),(R u101 Z2745 101),Z3936⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3958,(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z1049 u5 5),(R u56 Z2023 56),Z2786⟩,⟨⟨Z334,Z4045,Z334,Z334⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2257,Z3178⟩,⟨⟨(R u92 (R u74 Z575 74) 92),Z4118,(R u92 (R u74 Z575 74) 92),(R u92 (R u74 Z575 74) 92)⟩,Z1595,(R Z2406 u63 63),Z3427⟩,⟨Z811,(R (R (R Z1844 u44 44) u52 52) u164 164),Z2606,Z3810⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3975 u14 14),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R (R Z1097 u24 24) u150 150),(R u57 Z2074 57),Z2843⟩,⟨⟨Z387,Z4063,Z387,Z387⟩,(R u92 (R u90 Z1435 90) 92),(R u37 Z2287 37),Z3246⟩,⟨⟨(R u74 Z679 74),Z4137,(R u74 Z679 74),(R u74 Z679 74)⟩,(R u92 Z1650 92),Z2439,Z3505⟩,⟨Z880,(R u37 Z1876 37),(R Z2646 u123 123),Z3901⟩⟩,⟨⟨⟨Z188,Z3993,Z188,Z188⟩,(R u7 Z1143 7),(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170),(R u57 Z2927 57)⟩,⟨⟨(R u74 Z479 74),Z4080,(R u74 Z479 74),(R u74 Z479 74)⟩,(R (R Z1495 u89 89) u94 94),Z2340,Z3306⟩,⟨⟨(R u71 Z733 71),Z4156,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1729,(R u57 Z2490 57),Z3612⟩,⟨Z940,Z1905,(R u37 Z2710 37),Z3922⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4011,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1210,Z2203,(R u57 Z3123 57)⟩,⟨⟨Z512,Z4099,Z512,Z512⟩,Z1559,Z2369,Z3351⟩,⟨Z777,Z1773,Z2551,Z3690⟩,⟨(R (R (R (R Z992 u24 24) u28 28) u52 52) u148 148),(R u101 Z1938 101),(R u56 Z2755 56),Z3940⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3946,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u92 Z1004 92),Z1958,(R u56 Z2764 56)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4034,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z1233 u120 120),(R Z2217 u123 123),(R u121 Z3138 121)⟩,⟨⟨Z538,Z4106,Z538,Z538⟩,(R Z1579 u63 63),Z2374,Z3373⟩,⟨Z787,Z1813,(R (R Z2566 u58 58) u178 178),Z3742⟩⟩,⟨⟨⟨(R (R Z61 u10 10) u130 130),(R Z3964 u14 14),(R (R Z61 u10 10) u130 130),(R (R Z61 u10 10) u130 130)⟩,Z1058,(R u56 Z2031 56),Z2799⟩,⟨⟨(R (R Z360 u24 24) u136 136),Z4051,(R (R Z360 u24 24) u136 136),(R (R Z360 u24 24) u136 136)⟩,(R u92 Z1375 92),Z2266,Z3186⟩,⟨⟨Z618,Z4123,Z618,Z618⟩,Z1606,Z2414,Z3469⟩,⟨(R u1 Z828 1),Z1854,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3824⟩⟩,⟨⟨⟨Z152,Z3982,Z152,Z152⟩,Z1106,(R u121 Z2093 121),(R u56 Z2862 56)⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z4068,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,Z1447,(R u101 Z2311 101),(R Z3260 u123 123)⟩,⟨⟨(R u74 Z696 74),Z4142,(R u74 Z696 74),(R u74 Z696 74)⟩,(R u37 (R u1 Z1672 1) 37),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3525⟩,⟨Z917,(R u37 (R Z1888 u5 5) 37),Z2683,Z3908⟩⟩,⟨⟨⟨Z285,Z4000,Z285,Z285⟩,(R u71 Z1158 71),(R u74 Z2152 74),(R u121 Z2942 121)⟩,⟨⟨(R u90 (R u74 Z485 74) 90),Z4086,(R u90 (R u74 Z485 74) 90),(R u90 (R u74 Z485 74) 90)⟩,Z1509,(R Z2353 u14 14),Z3317⟩,⟨⟨(R u71 Z746 71),Z4165,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1749,(R u57 Z2506 57),Z3639⟩,⟨Z950,(R u37 Z1910 37),(R Z2722 u181 181),Z3927⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3950,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1023,(R u37 (R u7 Z1974 7) 37),(R u56 Z2768 56)⟩,⟨⟨(R u71 Z322 71),Z4038,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u57 Z1251 57),(R Z2222 u123 123),(R u121 Z3149 121)⟩,⟨⟨Z546,Z4111,Z546,Z546⟩,Z1586,Z2379,Z3384⟩,⟨Z799,Z1819,Z2579,Z3752⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3968 u14 14),(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1072 u69 69),Z2055,(R Z2803 u120 120)⟩,⟨⟨(R u71 Z365 71),Z4055,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u92 (R u90 Z1423 90) 92),Z2273,(R (R Z3206 u94 94) u122 122)⟩,⟨⟨Z629,Z4129,Z629,Z629⟩,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2424,Z3488⟩,⟨(R u65 Z856 65),Z1865,Z2626,Z3868⟩⟩,⟨⟨⟨Z158,Z3986,Z158,Z158⟩,(R (R Z1124 u82 82) u94 94),(R u121 Z2106 121),(R (R (R u56 (R Z2883 u24 24) 56) u64 64) u184 184)⟩,⟨⟨(R u65 Z431 65),Z4072,(R u65 Z431 65),(R u65 Z431 65)⟩,(R Z1469 u157 157),(R u101 Z2320 101),Z3293⟩,⟨⟨(R u7 Z710 7),Z4147,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u101 (R u65 Z1698 65) 101),Z2482,Z3602⟩,⟨Z922,(R u101 Z1892 101),(R Z2695 u120 120),Z3913⟩⟩,⟨⟨⟨Z292,Z4004,Z292,Z292⟩,(R u71 Z1167 71),Z2170,(R u92 Z3097 92)⟩,⟨⟨Z494,Z4090,Z494,Z494⟩,(R (R Z1525 u14 14) u26 26),Z2359,Z3321⟩,⟨Z754,Z1755,(R u121 Z2523 121),Z3661⟩,⟨Z958,(R u37 Z1915 37),(R u101 Z2736 101),Z3933⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3954,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1041,(R u101 (R u71 Z2000 71) 101),Z2773⟩,⟨⟨(R u71 Z331 71),Z4042,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1353,Z2254,Z3166⟩,⟨⟨(R (R (R (R Z570 u10 10) u28 28) u44 44) u140 140),Z4115,(R (R (R (R Z570 u10 10) u28 28) u44 44) u140 140),(R (R (R (R Z570 u10 10) u28 28) u44 44) u140 140)⟩,Z1591,Z2386,Z3390⟩,⟨Z807,(R (R (R Z1839 u44 44) u52 52) u164 164),(R (R Z2592 u82 82) u122 122),Z3757⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3972 u14 14),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1076,Z2064,(R u56 Z2810 56)⟩,⟨⟨(R u71 Z369 71),Z4059,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u92 (R u90 Z1432 90) 92),(R u37 Z2281 37),Z3239⟩,⟨⟨(R Z646 u69 69),Z4133,(R Z646 u69 69),(R Z646 u69 69)⟩,(R u92 Z1638 92),Z2434,Z3496⟩,⟨Z871,Z1870,(R Z2642 u123 123),(R Z3898 u14 14)⟩⟩,⟨⟨⟨Z163,Z3990,Z163,Z163⟩,(R (R Z1128 u82 82) u94 94),Z2122,(R u57 Z2924 57)⟩,⟨⟨(R u90 (R u74 Z476 74) 90),Z4077,(R u90 (R u74 Z476 74) 90),(R u90 (R u74 Z476 74) 90)⟩,(R Z1473 u157 157),Z2330,Z3300⟩,⟨⟨(R u7 Z722 7),(R Z4152 u63 63),(R u7 Z722 7),(R u7 Z722 7)⟩,Z1723,Z2486,Z3609⟩,⟨Z932,(R u101 Z1899 101),Z2700,Z3919⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4008,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u71 Z1174 71),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u57 Z3110 57)⟩,⟨⟨Z500,Z4094,Z500,Z500⟩,Z1555,Z2366,Z3325⟩,⟨Z768,Z1762,Z2537,Z3668⟩,⟨Z968,(R u101 Z1935 101),Z2748,(R Z3937 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z3959 u63 63),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1050,(R u56 Z2025 56),Z2788⟩,⟨⟨(R u7 Z335 7),Z4047,(R u7 Z335 7),(R u7 Z335 7)⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2258,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨⟨(R u92 Z578 92),Z4119,(R u92 Z578 92),(R u92 Z578 92)⟩,Z1600,(R Z2407 u63 63),Z3430⟩,⟨(R u1 Z814 1),Z1845,Z2607,Z3818⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3977 u14 14),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R (R Z1098 u24 24) u150 150),(R u57 Z2076 57),Z2847⟩,⟨⟨(R u1 Z398 1),(R Z4064 u63 63),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u92 (R u90 Z1436 90) 92),(R Z2299 u173 173),Z3247⟩,⟨⟨(R u74 Z683 74),Z4138,(R u74 Z683 74),(R u74 Z683 74)⟩,(R u92 Z1651 92),Z2444,Z3506⟩,⟨Z883,(R u37 Z1879 37),Z2675,Z3902⟩⟩,⟨⟨⟨Z191,Z3994,Z191,Z191⟩,(R u7 Z1145 7),(R (R (R Z2142 u10 10) u58 58) u170 170),(R u57 Z2928 57)⟩,⟨⟨(R u90 (R u74 Z480 74) 90),Z4082,(R u90 (R u74 Z480 74) 90),(R u90 (R u74 Z480 74) 90)⟩,(R (R Z1496 u89 89) u94 94),Z2341,Z3309⟩,⟨⟨(R u71 Z739 71),(R Z4157 u63 63),(R u71 Z739 71),(R u71 Z739 71)⟩,Z1732,(R u57 Z2493 57),Z3613⟩,⟨Z943,(R u37 Z1906 37),(R u37 Z2712 37),Z3923⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4012,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1220,Z2205,(R u57 Z3124 57)⟩,⟨⟨Z515,Z4100,Z515,Z515⟩,Z1564,Z2370,Z3352⟩,⟨Z778,Z1787,Z2560,Z3691⟩,⟨(R (R (R Z994 u28 28) u52 52) u148 148),(R u101 Z1939 101),(R u56 Z2757 56),Z3941⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478461 ok2478461)
