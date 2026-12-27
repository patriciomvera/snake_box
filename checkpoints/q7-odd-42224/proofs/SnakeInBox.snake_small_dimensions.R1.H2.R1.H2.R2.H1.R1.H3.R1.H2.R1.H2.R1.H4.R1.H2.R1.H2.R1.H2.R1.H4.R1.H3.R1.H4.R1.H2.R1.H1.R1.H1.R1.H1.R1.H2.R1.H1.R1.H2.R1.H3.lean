import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s1723948 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3244363) (lf 286725) (lf 286725)) (node (lf 99517145063557) (lf 15302516836) (lf 99517145063557) (lf 99517145063557)) (lf 8412670172895966150788) (lf 15638257833)) (node (node (lf 385041) (lf 3441021) (lf 385041) (lf 385041)) (lf 97318390292645) (lf 1712335) (lf 16040960233)) (node (node (lf 100615985488019) (lf 139648178307096) (lf 100615985488019) (lf 100615985488019)) (lf 12550824099) (lf 16846135515) (lf 139104999932092)) (node (node (lf 35736342732825) (lf 12886392896) (lf 35736342732825) (lf 35736342732825)) (lf 69823350956091) (lf 12987084341976450596896) (lf 3522841))) (node (node (node (lf 4630585349) (lf 3424599) (lf 4630585349) (lf 4630585349)) (node (lf 127005338443943) (lf 126459138850916) (lf 127005338443943) (lf 127005338443943)) (lf 119310502125765) (lf 16040960235)) (node (node (lf 927837191354318982) (lf 11275395112) (lf 927837191354318982) (lf 927837191354318982)) (lf 4228259887) (lf 14027399313) (lf 974931)) (node (node (lf 102815008792731) (lf 138548935098396) (lf 102815008792731) (lf 102815008792731)) (lf 1499289) (lf 53332555702301) (lf 140204511707358)) (node (node (lf 123705863938201) (lf 12482895930) (lf 123705863938201) (lf 123705863938201)) (lf 140200551833775) (lf 6778806307) (lf 3375401))) (node (node (node (lf 1237127) (lf 3391845) (lf 1237127) (lf 1237127)) (lf 10920688686960707141640) (lf 1794253) (lf 15906726117)) (node (node (lf 11879587985) (lf 1695751) (lf 11879587985) (lf 11879587985)) (lf 8781505959783715651750) (lf 1531274456545771588) (lf 8523800679)) (node (node (lf 846764701413228684) (lf 138549740404776) (lf 846764701413228684) (lf 846764701413228684)) (lf 138001528610971) (lf 123709890863261) (lf 3326211)) (node (node (lf 11208532131) (lf 126456722931776) (lf 11208532131) (lf 11208532131)) (lf 12953575613) (lf 13134568224772871192612) (lf 3424565))) (node (node (node (lf 7379454317793767399558) (lf 3309935) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 10994736881380318601250) (lf 14027432133) (lf 9298226494919463764140)) (node (node (lf 5704687635) (lf 92369177608216) (lf 5704687635) (lf 5704687635)) (lf 11879653521) (lf 1540295950055555094) (lf 16980598971)) (node (node (lf 86441664369572614550798358) (lf 139649520484396) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 139100906021021) (lf 8523603999) (lf 3244303)) (node (node (lf 55528357437477) (lf 16913031292) (lf 55528357437477) (lf 55528357437477)) (lf 55531042054213) (lf 131407143526567) (lf 3440961)))) (node (node (node (node (lf 1204357) (lf 3178833) (lf 1204357) (lf 1204357)) (node (lf 125905692565637) (lf 16913129596) (lf 125905692565637) (lf 125905692565637)) (lf 8486430125394151096454) (lf 15638241481)) (node (node (lf 647199) (lf 3359103) (lf 647199) (lf 647199)) (lf 130303739125925) (lf 1712209) (lf 16040927409)) (node (node (lf 2214797335) (lf 12215091228) (lf 2214797335) (lf 2214797335)) (lf 169328347856932) (lf 14698569883) (lf 70927023792191)) (node (node (lf 53330676293661) (lf 1491023) (lf 53330676293661) (lf 53330676293661)) (lf 106115691405495) (lf 123710025212065) (lf 3326235))) (node (node (node (lf 11074084997) (lf 3244381) (lf 11074084997) (lf 11074084997)) (node (lf 127005875364007) (lf 139653412798566) (lf 127005875364007) (lf 127005875364007)) (lf 8560262142083443769540) (lf 16040943787)) (node (node (lf 2214731785) (lf 12080701492) (lf 2214731785) (lf 2214731785)) (lf 4228243495) (lf 696403) (lf 1007667)) (node (node (lf 120409073885339) (lf 12215189544) (lf 120409073885339) (lf 120409073885339)) (lf 1581225) (lf 68725718491165) (lf 1148555359906676926)) (node (node (lf 123705863905425) (lf 125356808634426) (lf 123705863905425) (lf 123705863905425)) (lf 9371806279240076607646) (lf 15772459235) (lf 3506473))) (node (node (node (lf 22541666164741) (lf 3539301) (lf 22541666164741) (lf 22541666164741)) (lf 10920940892388331913224) (lf 1794243) (lf 130307900350637)) (node (node (lf 1204243) (lf 14228185172) (lf 1204243) (lf 1204243)) (lf 35737416605737) (lf 990910679573217476) (lf 1900760)) (node (node (lf 990895282651873420) (lf 102266124582956) (lf 990895282651873420) (lf 990895282651873420)) (lf 9224227824150620029082) (lf 139103053717661) (lf 3482023)) (node (node (lf 12013854883) (lf 13423370312) (lf 12013854883) (lf 12013854883)) (lf 1597507) (lf 1062977070778040516) (lf 3359035))) (node (node (node (lf 9887797112474236461060) (lf 3391859) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 129205167038635) (lf 14832738501) (lf 69826438291503)) (node (node (lf 3556974597) (lf 102264782405656) (lf 3556974597) (lf 3556974597)) (lf 3959857203) (lf 14564368537) (lf 16846250171)) (node (node (lf 14966595743) (lf 12080144436) (lf 14966595743) (lf 14966595743)) (lf 139101174472877) (lf 140202699612319) (lf 3457297)) (node (node (lf 29140078338053) (lf 13893173320) (lf 29140078338053) (lf 29140078338053)) (lf 97926681115943859833552900) (lf 1044962122311188646) (lf 3547567)))) (node (node (node (node (lf 1335431) (lf 3342673) (lf 1335431) (lf 1335431)) (node (lf 8412526037914533249156) (lf 125358553464916) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 57729796874311) (lf 1908905)) (node (node (lf 1302673) (lf 3473791) (lf 1302673) (lf 1302673)) (lf 6936768500368374268044) (lf 12396644407632502292552) (lf 130857723298000)) (node (node (lf 972865490711134344) (lf 13087506460) (lf 972865490711134344) (lf 972865490711134344)) (lf 12282388647) (lf 53332555817045) (lf 115457138711704186634747998)) (node (node (lf 53330676293649) (lf 15302312036) (lf 53330676293649) (lf 53330676293649)) (lf 140200686117047) (lf 1013431976714764496) (lf 3359011))) (node (node (node (lf 13221798021) (lf 3375457) (lf 13221798021) (lf 13221798021)) (lf 1384489) (lf 647245) (lf 68726792478821)) (node (node (lf 5436219409) (lf 12483354682) (lf 5436219409) (lf 5436219409)) (lf 12819243183) (lf 679955) (lf 13651140118577370775602)) (node (node (lf 981886983952621714) (lf 13087604776) (lf 981886983952621714) (lf 981886983952621714)) (lf 1531963) (lf 123709890977949) (lf 70926889394241)) (node (node (lf 8265006124671624741008) (lf 12885450816) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 70922862583841) (lf 15772442787) (lf 3309867))) (node (node (node (lf 40134926016521) (lf 3457383) (lf 40134926016521) (lf 40134926016521)) (lf 11879653513) (lf 1679437) (lf 15906676909)) (node (node (lf 5570224147) (lf 15301927012) (lf 5570224147) (lf 5570224147)) (lf 11215841098488869093392) (lf 120960776315076) (lf 8389615707)) (node (node (lf 2214846487) (lf 109962706092076) (lf 2214846487) (lf 2214846487)) (lf 106115557187757) (lf 1826911) (lf 3293449)) (node (node (lf 1351717) (lf 14228676692) (lf 1351717) (lf 1351717)) (lf 811075) (lf 1062977070777794724) (lf 3211583))) (node (node (node (lf 112710479126669) (lf 3539315) (lf 112710479126669) (lf 112710479126669)) (lf 1053944579064430763) (lf 14832738445) (lf 17114718443)) (node (node (lf 5704687645) (lf 109961363914776) (lf 5704687645) (lf 5704687645)) (lf 3959840787) (lf 1008925627771322520) (lf 14020102025499227553884)) (node (node (lf 14966579351) (lf 13893009460) (lf 14966579351) (lf 14966579351)) (lf 139100905971869) (lf 1843297) (lf 3211543)) (node (node (lf 95119098552483) (lf 126457259802696) (lf 95119098552483) (lf 95119098552483)) (lf 117111478853765) (lf 57731273498665) (lf 3375433)))) (node (node (node (node (lf 873787397950718084) (lf 3473749) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 56628003282983) (lf 125359358771296) (lf 56628003282983) (lf 56628003282983)) (lf 12101532526851584983048) (lf 7315742819)) (node (node (lf 1433735) (lf 10201653272) (lf 1433735) (lf 1433735)) (lf 8707709974640019669132) (lf 15101206733) (lf 130857454665904)) (node (node (lf 32437673615379) (lf 116558702215196) (lf 32437673615379) (lf 32437673615379)) (lf 855784546461073558) (lf 68725718605853) (lf 140204578824415)) (node (node (lf 123705863954585) (lf 105565599039546) (lf 123705863954585) (lf 123705863954585)) (lf 105015911309471) (lf 1013430876934635680) (lf 3178789))) (node (node (node (lf 188423) (lf 3490145) (lf 188423) (lf 188423)) (lf 57727649128487) (lf 876611) (lf 68726792429613)) (node (node (lf 14026940557) (lf 1105987) (lf 14026940557) (lf 14026940557)) (lf 16040452267) (lf 981901281160872082) (lf 1859795)) (node (node (lf 88521223397517) (lf 116559507521576) (lf 88521223397517) (lf 88521223397517)) (lf 11585104749883086422042) (lf 123709890928845) (lf 3227907)) (node (node (lf 2885984291) (lf 13893107776) (lf 2885984291) (lf 2885984291)) (lf 1441222253865320480) (lf 59930162274341) (lf 3522861))) (node (node (node (lf 110511187435657) (lf 3162479) (lf 110511187435657) (lf 110511187435657)) (lf 32438613270563) (lf 7315497029) (lf 139104127590605)) (node (node (lf 945853788618670227) (lf 16912539772) (lf 945853788618670227) (lf 945853788618670227)) (lf 11879686313) (lf 1540295950055653446) (lf 8523833403)) (node (node (lf 6375596059) (lf 123156845821996) (lf 6375596059) (lf 6375596059)) (lf 103916399665309) (lf 6510338079) (lf 3244301)) (node (node (lf 29140078338083) (lf 15302418532) (lf 29140078338083) (lf 29140078338083)) (lf 1859779) (lf 108203214782563847118798918) (lf 3326271))) (node (node (node (lf 112711552966797) (lf 3219847) (lf 112711552966797) (lf 112711552966797)) (lf 59926672416805) (lf 663631) (lf 17114718383)) (node (node (lf 1237015) (lf 123155503644696) (lf 1237015) (lf 1237015)) (lf 12148170899) (lf 6241869851) (lf 1711438235534458972)) (node (node (lf 35736342749213) (lf 126455917625396) (lf 35736342749213) (lf 35736342749213)) (lf 9298023808193998979228) (lf 70925010329633) (lf 3408153)) (node (node (lf 125905692565667) (lf 14228774996) (lf 125905692565667) (lf 125905692565667)) (lf 125907840311429) (lf 15638257893) (lf 3490121))))) (node (node (node (node (node (lf 548899) (lf 3260747) (lf 548899) (lf 548899)) (node (lf 125905424130181) (lf 15435874383) (lf 125905424130181) (lf 125905424130181)) (lf 1630279) (lf 15638257865)) (node (node (lf 647185) (lf 3473789) (lf 647185) (lf 647185)) (lf 103915728511147) (lf 1695943) (lf 16040960209)) (node (node (lf 711652314142883974) (lf 92369446043676) (lf 711652314142883974) (lf 711652314142883974)) (lf 12550824083) (lf 14832853147) (lf 1139548160517701820)) (node (node (lf 53328528777241) (lf 1491011) (lf 53328528777241) (lf 53328528777241)) (lf 69823350956079) (lf 12987084341976316379168) (lf 3195163))) (node (node (node (lf 106501) (lf 3473751) (lf 106501) (lf 106501)) (node (lf 127005875314855) (lf 138553766936676) (lf 127005875314855) (lf 127005875314855)) (lf 119311039013063) (lf 15906726115)) (node (node (lf 1187857) (lf 11543085063) (lf 1187857) (lf 1187857)) (lf 7449485359) (lf 15101206673) (lf 974899)) (node (node (lf 120407194837147) (lf 139648446742556) (lf 120407194837147) (lf 120407194837147)) (lf 1581237) (lf 68725987057693) (lf 140204511707326)) (node (node (lf 106113677893777) (lf 13893058618) (lf 106113677893777) (lf 106113677893777)) (lf 140200551833759) (lf 7181492323) (lf 3408169))) (node (node (node (lf 1368199) (lf 3424613) (lf 1368199) (lf 1368199)) (lf 10920940892388331929636) (lf 1925325) (lf 16980484331)) (node (node (lf 14027071633) (lf 1105999) (lf 14027071633) (lf 14027071633)) (lf 1450033) (lf 121510599237843) (lf 1040503)) (node (node (lf 990879889489084556) (lf 139649252048936) (lf 990879889489084556) (lf 990879889489084556)) (lf 138001260044443) (lf 139103322218653) (lf 3350935)) (node (node (lf 11476967587) (lf 138551351017536) (lf 11476967587) (lf 11476967587)) (lf 12953575601) (lf 13134568226422339960868) (lf 3473717))) (node (node (node (lf 1155085) (lf 3342703) (lf 1155085) (lf 1155085)) (lf 102816082665643) (lf 14832771277) (lf 1957999)) (node (node (lf 1946361861) (lf 94568200896536) (lf 1946361861) (lf 1946361861)) (lf 12953460881) (lf 15101272277) (lf 17114816747)) (node (node (lf 10805829787) (lf 12215287860) (lf 10805829787) (lf 10805829787)) (lf 106115557138605) (lf 105785658228184424664121374) (lf 3260687)) (node (node (lf 29139809902597) (lf 17046683715) (lf 29139809902597) (lf 29139809902597)) (lf 46734143692805) (lf 127008828350631) (lf 3473729)))) (node (node (node (node (lf 1335429) (lf 3211601) (lf 1335429) (lf 1335429)) (node (lf 125906229436549) (lf 17046683727) (lf 125906229436549) (lf 125906229436549)) (lf 1035941177349128326) (lf 15638241481)) (node (node (lf 647215) (lf 3383707) (lf 647215) (lf 647215)) (lf 103915728511141) (lf 53331750395977) (lf 16040730801)) (node (node (lf 1261025489527685128) (lf 102265050841116) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 12685058227) (lf 16846119067) (lf 70927023726687)) (node (node (lf 35736342700049) (lf 1695926) (lf 35736342700049) (lf 35736342700049)) (lf 106115691405487) (lf 123710025179345) (lf 3522845))) (node (node (node (lf 13221568645) (lf 3277149) (lf 13221568645) (lf 13221568645)) (node (lf 6715398561535624495238) (lf 139654889193596) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 8560226109437932765320) (lf 15772442795)) (node (node (lf 5435957257) (lf 1490951) (lf 5435957257) (lf 5435957257)) (lf 7449468967) (lf 6107603027) (lf 811091)) (node (node (lf 102815008776339) (lf 102265856147496) (lf 102815008776339) (lf 102815008776339)) (lf 1581209) (lf 105180088500219139439820828) (lf 70927023841377)) (node (node (lf 123708011454609) (lf 126456320278586) (lf 123708011454609) (lf 123708011454609)) (lf 1581121) (lf 15369789603) (lf 3522857))) (node (node (node (lf 40134925950981) (lf 3359079) (lf 40134925950981) (lf 40134925950981)) (lf 11879653543) (lf 1925315) (lf 139104127639725)) (node (node (lf 188435) (lf 15033171975) (lf 188435) (lf 188435)) (lf 26941055115281) (lf 120960776315090) (lf 2056315)) (node (node (lf 990895282853224588) (lf 105564659515436) (lf 990895282853224588) (lf 990895282853224588)) (lf 9224227824150619963546) (lf 139103053652125) (lf 3514795)) (node (node (lf 15235080355) (lf 1695811) (lf 15235080355) (lf 15235080355)) (lf 565315) (lf 1062977070778040484) (lf 3391803))) (node (node (node (lf 9887797121271134789636) (lf 3424627) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 102816082649251) (lf 15906480325) (lf 13503516619794991923246)) (node (node (lf 5704458245) (lf 105563317338136) (lf 5704458245) (lf 5704458245)) (lf 3557187619) (lf 15101272265) (lf 16846119099)) (node (node (lf 10671579287) (lf 13087703092) (lf 10671579287) (lf 10671579287)) (lf 139101174472861) (lf 1008928926708908190) (lf 3490065)) (node (node (lf 55528894341157) (lf 116561655005256) (lf 55528894341157) (lf 55528894341157)) (lf 117111747322053) (lf 1071984270166769830) (lf 3178821)))) (node (node (node (node (lf 1335443) (lf 3375445) (lf 1335443) (lf 1335443)) (node (lf 8412526040113757855876) (lf 126458065109076) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 44535120453641) (lf 15638012073)) (node (node (lf 1433745) (lf 3506559) (lf 1433745) (lf 1433745)) (lf 8707709976289488486564) (lf 12396576851988690042896) (lf 130857723297968)) (node (node (lf 1269787) (lf 109961632350236) (lf 1269787) (lf 1269787)) (lf 12819292327) (lf 68725987057755) (lf 115457138711704186634747966)) (node (node (lf 87046200935750735069642768) (lf 15436529766) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 140200686117039) (lf 1013431976714764448) (lf 3391779))) (node (node (node (lf 882795696314450053) (lf 3408225) (lf 882795696314450053) (lf 882795696314450053)) (lf 26940786663461) (lf 630851) (lf 59930565189677)) (node (node (lf 82209907429036952849055752) (lf 12885426183) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 16040468655) (lf 14698586323) (lf 2056419)) (node (node (lf 1286173) (lf 109962437656616) (lf 1286173) (lf 1286173)) (lf 11585104751532957909034) (lf 139103053766869) (lf 3162371)) (node (node (lf 8265006124671490523280) (lf 13087801408) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 70922862469153) (lf 8634112179769926238370) (lf 3391789))) (node (node (node (lf 40134926082057) (lf 3506535) (lf 40134926082057) (lf 40134926082057)) (lf 8560081976655523119240) (lf 5436448837) (lf 16980484301)) (node (node (lf 5570256915) (lf 15435874311) (lf 5570256915) (lf 5570256915)) (lf 11879702701) (lf 6376022039) (lf 8389615675)) (node (node (lf 4228128799) (lf 11543371820) (lf 4228128799) (lf 4228128799)) (lf 106115557187741) (lf 6510338139) (lf 3326217)) (node (node (lf 24741763391523) (lf 15033172035) (lf 24741763391523) (lf 24741763391523)) (lf 1614019) (lf 1892455) (lf 3244351))) (node (node (node (lf 112711552868493) (lf 3252619) (lf 112711552868493) (lf 112711552868493)) (lf 1053944578930204834) (lf 15906480269) (lf 16040943791)) (node (node (lf 5704687621) (lf 10201194520) (lf 5704687621) (lf 5704687621)) (lf 12282405043) (lf 1794139) (lf 1711438235534573676)) (node (node (lf 14966841503) (lf 116560312827956) (lf 14966841503) (lf 14966841503)) (lf 139100905906333) (lf 53332690051153) (lf 3227927)) (node (node (lf 99517145063587) (lf 138551887888456) (lf 99517145063587) (lf 99517145063587)) (lf 125907571875973) (lf 57731273269289) (lf 3408201)))) (node (node (node (node (lf 1089541) (lf 3490133) (lf 1089541) (lf 1089541)) (node (lf 10846892702916925472774) (lf 126458870415456) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 12101532530700077023240) (lf 7315742763)) (node (node (lf 1433759) (lf 10469212167) (lf 1433759) (lf 1433759)) (lf 8707709976289488437388) (lf 14027432081) (lf 129757943038128)) (node (node (lf 10404368998033204142098) (lf 123155772080156) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1499317) (lf 53332555767885) (lf 140204578824383)) (node (node (lf 123708011454623) (lf 12482797626) (lf 123708011454623) (lf 123708011454623)) (lf 140200551866551) (lf 1859683) (lf 3211559))) (node (node (node (lf 319495) (lf 3514795) (lf 319495) (lf 319495)) (lf 26940786647049) (lf 12175328519692063703106) (lf 59930162339885)) (node (node (lf 10805715081) (lf 1597575) (lf 10805715081) (lf 10805715081)) (lf 12819226791) (lf 1744981) (lf 1859763)) (node (node (lf 103914654638235) (lf 123156577386536) (lf 103914654638235) (lf 103914654638235)) (lf 138001528627387) (lf 139103322218709) (lf 3252619)) (node (node (lf 2886000675) (lf 116561118134336) (lf 2886000675) (lf 2886000675)) (lf 11806492703664705503264) (lf 13134568226422340206660) (lf 3309873))) (node (node (node (lf 110512261177481) (lf 3211631) (lf 110512261177481) (lf 110512261177481)) (lf 58827831877675) (lf 7315628109) (lf 139104127590573)) (node (node (lf 3556974611) (lf 17046683655) (lf 3556974611) (lf 3556974611)) (lf 12953460909) (lf 1540282755110715414) (lf 17114833147)) (node (node (lf 4228112407) (lf 125355869110316) (lf 4228112407) (lf 4228112407)) (lf 139100906021045) (lf 69825498701855) (lf 3326221)) (node (node (lf 55528894275619) (lf 15435874371) (lf 55528894275619) (lf 55528894275619)) (lf 1613893) (lf 108203214755541699262988326) (lf 3350935))) (node (node (node (lf 918828891648401540) (lf 3375485) (lf 918828891648401540) (lf 918828891648401540)) (lf 11068262641749675245580) (lf 647239) (lf 140203773485287)) (node (node (lf 1677910035) (lf 125354526933016) (lf 1677910035) (lf 1677910035)) (lf 12550856883) (lf 6376087579) (lf 139105067180221)) (node (node (lf 35736342749209) (lf 138550545711156) (lf 35736342749209) (lf 35736342749209)) (lf 1564735) (lf 70925010313297) (lf 3424537)) (node (node (lf 99517413531813) (lf 15033172047) (lf 99517413531813) (lf 99517413531813)) (lf 125908377182341) (lf 128108608659625) (lf 3539273))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3293515) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 99517413499013) (lf 15436734566) (lf 99517413499013) (lf 99517413499013)) (lf 6912811079) (lf 15638257833)) (node (node (lf 253959) (lf 3506557) (lf 253959) (lf 253959)) (lf 130304007577771) (lf 1827023) (lf 16040960177)) (node (node (lf 819742003734659206) (lf 94568469331996) (lf 819742003734659206) (lf 819742003734659206)) (lf 6863008549520194945170) (lf 14967070931) (lf 139104060407996)) (node (node (lf 35736342732817) (lf 1597622) (lf 35736342732817) (lf 35736342732817)) (lf 69823350956063) (lf 123710025212121) (lf 3244315))) (node (node (node (lf 303109) (lf 3490135) (lf 303109) (lf 303109)) (node (lf 127005338427555) (lf 139653278580836) (lf 127005338427555) (lf 127005338427555)) (lf 119311039013061) (lf 15906726059)) (node (node (lf 2214731789) (lf 11543830572) (lf 2214731789) (lf 2214731789)) (lf 4228243499) (lf 8265082710607389065360) (lf 1007715)) (node (node (lf 102814874558611) (lf 94569274638376) (lf 102814874558611) (lf 102814874558611)) (lf 1482921) (lf 68725718556749) (lf 140204511576254)) (node (node (lf 123705863938193) (lf 116560715481146) (lf 123705863938193) (lf 123705863938193)) (lf 7084410014100092207262) (lf 6913024035) (lf 3424553))) (node (node (node (lf 1630343) (lf 3457381) (lf 1630343) (lf 1630343)) (lf 10920940888539839889416) (lf 1794255) (lf 15906726061)) (node (node (lf 14027202705) (lf 1695879) (lf 14027202705) (lf 14027202705)) (lf 35737416622125) (lf 119311307530437) (lf 974951)) (node (node (lf 990895282853224602) (lf 98967589650476) (lf 990895282853224602) (lf 990895282853224602)) (lf 7010609527555859234970) (lf 139103053717709) (lf 3416479)) (node (node (lf 15235063971) (lf 139650862661696) (lf 15235063971) (lf 15235063971)) (lf 12953559217) (lf 130307497681093) (lf 3506485))) (node (node (node (lf 24740957921293) (lf 3482023) (lf 24740957921293) (lf 24740957921293)) (lf 129204361732267) (lf 15906513101) (lf 69826438324327)) (node (node (lf 3557007385) (lf 98966247473176) (lf 3557007385) (lf 3557007385)) (lf 7084346957107568115856) (lf 14564368585) (lf 17114816731)) (node (node (lf 10805829783) (lf 102266661453876) (lf 10805829783) (lf 10805829783)) (lf 139101174472885) (lf 140202833862875) (lf 3293455)) (node (node (lf 55528894308389) (lf 17047249022) (lf 55528894308389) (lf 55528894308389)) (lf 55530236715013) (lf 1071984270166999238) (lf 3506497)))) (node (node (node (node (lf 1597573) (lf 3244369) (lf 1597573) (lf 1597573)) (node (lf 6641602578041397330052) (lf 17047347326) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1646665) (lf 15638241449)) (node (node (lf 9961593105864873607174) (lf 3408255) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 130304812916909) (lf 44535388905489) (lf 15906709713)) (node (node (lf 10805780631) (lf 105563585773596) (lf 10805780631) (lf 10805780631)) (lf 103366241173668) (lf 9224371956933029675162) (lf 70927023595583)) (node (node (lf 53328528744465) (lf 14228570196) (lf 53328528744465) (lf 53328528744465)) (lf 106115691405471) (lf 123710025179297) (lf 3440927))) (node (node (node (lf 11074117765) (lf 3293535) (lf 11074117765) (lf 11074117765)) (lf 8486285992611741450374) (lf 8560262138234951729288) (lf 9224444023324234498218)) (node (node (lf 3288604689) (lf 1491079) (lf 3288604689) (lf 3288604689)) (lf 7449600047) (lf 5704933395) (lf 811059)) (node (node (lf 120407194820755) (lf 105564391079976) (lf 120407194820755) (lf 120407194820755)) (lf 1384601) (lf 123709890978005) (lf 70927023841345)) (node (node (lf 7084274890716363292816) (lf 138550948364346) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 35738356162593) (lf 15772475619) (lf 3195179))) (node (node (node (lf 22541666230281) (lf 3408231) (lf 22541666230281) (lf 22541666230281)) (lf 11342766217) (lf 1925339) (lf 16980484325)) (node (node (lf 221203) (lf 15033491552) (lf 221203) (lf 221203)) (lf 35737416605713) (lf 118761551708356) (lf 8523849851)) (node (node (lf 1302559) (lf 11543273516) (lf 1302559) (lf 1302559)) (lf 9224218816401005428890) (lf 9298167940976811344076) (lf 3547567)) (node (node (lf 15235113123) (lf 1597519) (lf 15235113123) (lf 15235113123)) (lf 581699) (lf 1044961022799544484) (lf 3440955))) (node (node (node (lf 95117487743109) (lf 3473779) (lf 95117487743109) (lf 95117487743109)) (lf 129205167055019) (lf 13758931085) (lf 13503584176538449985582)) (node (node (lf 5704687641) (lf 10201096216) (lf 5704687641) (lf 5704687641)) (lf 3557187603) (lf 15101272217) (lf 2072701)) (node (node (lf 12819095707) (lf 109963242962996) (lf 12819095707) (lf 12819095707)) (lf 103915996946589) (lf 1144037465621381278) (lf 3178773)) (node (node (lf 55528894275589) (lf 123158724870216) (lf 55528894275589) (lf 55528894275589)) (lf 125907840344261) (lf 1908841) (lf 3195205)))) (node (node (node (node (lf 1597587) (lf 3391829) (lf 1597587) (lf 1597587)) (node (lf 1368103) (lf 138552693194836) (lf 1368103) (lf 1368103)) (lf 12101532530700077023300) (lf 1925227)) (node (node (lf 1695889) (lf 3539327) (lf 1695889) (lf 1695889)) (lf 8707655931444491223180) (lf 12396644407632502292496) (lf 1071986469257216176)) (node (node (lf 32437539397651) (lf 10469629980) (lf 32437539397651) (lf 32437539397651)) (lf 12819292311) (lf 53332555816989) (lf 115457138711704186634616894)) (node (node (lf 106113677910173) (lf 16912924796) (lf 106113677910173) (lf 106113677910173)) (lf 140200686117023) (lf 1013431976714698912) (lf 3424547))) (node (node (node (lf 1105927) (lf 3440993) (lf 1105927) (lf 1105927)) (lf 22542605918217) (lf 745551) (lf 68726792478765)) (node (node (lf 10805715085) (lf 12886007872) (lf 10805715085) (lf 10805715085)) (lf 11745452199) (lf 14295916691) (lf 2056403)) (node (node (lf 2214830093) (lf 11274936360) (lf 2214830093) (lf 2214830093)) (lf 11585104751532957909018) (lf 121510733455517) (lf 3187075)) (node (node (lf 1335331) (lf 109964048269376) (lf 1335331) (lf 1335331)) (lf 1441187619047604256) (lf 1876069) (lf 3440941))) (node (node (node (lf 79790579942186610048679940) (lf 3539303) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 1400875) (lf 6241787981) (lf 16980484269)) (node (node (lf 10403111059) (lf 15436144742) (lf 10403111059) (lf 10403111059)) (lf 11879702697) (lf 6375923735) (lf 8523833451)) (node (node (lf 6375612447) (lf 13892943916) (lf 6375612447) (lf 6375612447)) (lf 139101174472891) (lf 69825498701915) (lf 3178765)) (node (node (lf 29139809902627) (lf 15033983072) (lf 29139809902627) (lf 29139809902627)) (lf 1630403) (lf 57731273252903) (lf 3277119))) (node (node (node (lf 95118293049477) (lf 3449251) (lf 95118293049477) (lf 95118293049477)) (lf 1053944579064422562) (lf 8707854109071898083468) (lf 17114718439)) (node (node (lf 10182981046451145162756) (lf 13892780056) (lf 10182981046451145162756) (lf 10182981046451145162756)) (lf 12550840499) (lf 6376104027) (lf 1711438235534573660)) (node (node (lf 8191210140627843104918) (lf 123157382692916) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 7084401006900703232156) (lf 70925010329693) (lf 3277079)) (node (node (lf 125905424130211) (lf 139651399532616) (lf 125905424130211) (lf 125905424130211)) (lf 125908377247941) (lf 57731139051561) (lf 3424585)))) (node (node (node (node (lf 872488965) (lf 3359063) (lf 872488965) (lf 872488965)) (node (lf 10847144907794593103878) (lf 138553498501216) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 12101532530700077006856) (lf 7449960547)) (node (node (lf 1695903) (lf 10470088732) (lf 1695903) (lf 1695903)) (lf 1433647) (lf 15101206729) (lf 1007735)) (node (node (lf 10404369013426501148690) (lf 125354795368476) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 1581239) (lf 68725987057749) (lf 140204578693311)) (node (node (lf 88521223381137) (lf 13087752250) (lf 88521223381137) (lf 88521223381137)) (lf 140200551866543) (lf 6913040483) (lf 3227943))) (node (node (node (lf 581639) (lf 3539297) (lf 581639) (lf 581639)) (lf 57727649128485) (lf 1695949) (lf 68726792233005)) (node (node (lf 11879456905) (lf 13422362631) (lf 11879456905) (lf 11879456905)) (lf 16040452263) (lf 5704933445) (lf 1728691)) (node (node (lf 121506840682651) (lf 125355600674856) (lf 121506840682651) (lf 121506840682651)) (lf 138001394393243) (lf 123709890928797) (lf 3285391)) (node (node (lf 3422871587) (lf 123158187999296) (lf 3422871587) (lf 3422871587)) (lf 11806492703664705503264) (lf 13134568226422340206628) (lf 3375413))) (node (node (node (lf 6198790635083801870468) (lf 3244399) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 58827831861283) (lf 6241755149) (lf 130307497500845)) (node (node (lf 5704458259) (lf 17046757502) (lf 5704458259) (lf 5704458259)) (lf 11879686289) (lf 1540295950055653398) (lf 16980599019)) (node (node (lf 6375596055) (lf 126455380754476) (lf 6375596055) (lf 6375596055)) (lf 103916399599773) (lf 8523604059) (lf 3162383)) (node (node (lf 29140078370853) (lf 15436636262) (lf 29140078370853) (lf 29140078370853)) (lf 46734412161093) (lf 108203214782563847118569510) (lf 3375425))) (node (node (node (lf 139271) (lf 3391869) (lf 139271) (lf 139271)) (lf 11068532859376786292772) (lf 778319) (lf 140203773452463)) (node (node (lf 2080579607) (lf 126454038577176) (lf 2080579607) (lf 2080579607)) (lf 12282388643) (lf 14967087323) (lf 139105000063196)) (node (node (lf 53328528793625) (lf 139650057355316) (lf 53328528793625) (lf 53328528793625)) (lf 35738356244527) (lf 12987084341976450695248) (lf 3473689)) (node (node (lf 95119098552453) (lf 15034081376) (lf 95119098552453) (lf 95119098552453)) (lf 7822338331541218279556) (lf 1908967) (lf 3162443))))) (node (node (node (node (node (lf 1106053) (lf 3342667) (lf 1106053) (lf 1106053)) (node (lf 125906229502117) (lf 16912449615) (lf 125906229502117) (lf 125906229502117)) (lf 927851487757353094) (lf 1908965)) (node (node (lf 385031) (lf 3539325) (lf 385031) (lf 385031)) (lf 103915460059301) (lf 1958095) (lf 16040927441)) (node (node (lf 1253401) (lf 98966515908636) (lf 1253401) (lf 1253401)) (lf 1482805) (lf 14967070875) (lf 2089087)) (node (node (lf 53328528777233) (lf 13423263816) (lf 53328528777233) (lf 53328528777233)) (lf 11732696719070832476190) (lf 123710025212113) (lf 3277083))) (node (node (node (lf 565253) (lf 3539287) (lf 565253) (lf 565253)) (node (lf 127005875298467) (lf 138553901154406) (lf 127005875298467) (lf 127005875298467)) (lf 128107132035269) (lf 16040943843)) (node (node (lf 5435957261) (lf 12080021511) (lf 5435957261) (lf 5435957261)) (lf 7449468971) (lf 1728595) (lf 1007699)) (node (node (lf 120407060603027) (lf 98967321215016) (lf 120407060603027) (lf 120407060603027)) (lf 1482905) (lf 68725718556701) (lf 140203706269886)) (node (node (lf 123708011454621) (lf 123157785346106) (lf 123708011454621) (lf 123708011454621)) (lf 9371810785588483047582) (lf 15504023779) (lf 3457321))) (node (node (node (lf 1122313) (lf 3506533) (lf 1122313) (lf 1122313)) (lf 10920940892388331929608) (lf 1925327) (lf 139104127639781)) (node (node (lf 7674638256168252833928) (lf 14227767303) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 35737416622121) (lf 121510599237829) (lf 1908953)) (node (node (lf 8117414157133615939724) (lf 12215222316) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 9224227824150620029098) (lf 121510330736797) (lf 3449251)) (node (node (lf 11476983971) (lf 13422362691) (lf 11476983971) (lf 11476983971)) (lf 869299194305052832) (lf 125909316706469) (lf 3522869))) (node (node (node (lf 42333143965709) (lf 3359091) (lf 42333143965709) (lf 42333143965709)) (lf 102815948431523) (lf 14027432077) (lf 61030076833839)) (node (node (lf 5704491033) (lf 12215058456) (lf 5704491033) (lf 5704491033)) (lf 1466419) (lf 119311307448473) (lf 17114816699)) (node (node (lf 12819112095) (lf 105565196386356) (lf 12819112095) (lf 12819112095)) (lf 106115557073053) (lf 140202833862815) (lf 3326223)) (node (node (lf 55528088969221) (lf 13422420040) (lf 55528088969221) (lf 55528088969221)) (lf 97926090784102505085681668) (lf 1071984270166999206) (lf 3522881)))) (node (node (node (node (lf 1204359) (lf 3260753) (lf 1204359) (lf 1204359)) (node (lf 8412526040113757855906) (lf 123159530176596) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 44535120453701) (lf 1908937)) (node (node (lf 1187975) (lf 3441023) (lf 1187975) (lf 1187975)) (lf 130303739076749) (lf 53331750363153) (lf 15638077617)) (node (node (lf 10805780617) (lf 10469531676) (lf 10805780617) (lf 10805780617)) (lf 12819292339) (lf 1810525) (lf 69826438225983)) (node (node (lf 53330676293657) (lf 15033876576) (lf 53330676293657) (lf 53330676293657)) (lf 140200686117051) (lf 123709890961617) (lf 3178785))) (node (node (node (lf 13221601413) (lf 3318163) (lf 13221601413) (lf 13221601413)) (lf 8486322024707295297670) (lf 8560262142083443769480) (lf 1941613)) (node (node (lf 5436088337) (lf 12482723847) (lf 5436088337) (lf 5436088337)) (lf 11879702695) (lf 745555) (lf 679987)) (node (node (lf 981871590655615122) (lf 11274838056) (lf 981871590655615122) (lf 981871590655615122)) (lf 864791196094234776) (lf 139103322218715) (lf 70927023611969)) (node (node (lf 8265006124671624773784) (lf 139650460008506) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 70922862583857) (lf 15504007331) (lf 3244331))) (node (node (node (lf 40133852274697) (lf 3424615) (lf 40133852274697) (lf 40133852274697)) (lf 15637749927) (lf 1053962173398220994) (lf 15906676941)) (node (node (lf 417811) (lf 15301640199) (lf 417811) (lf 417811)) (lf 35737416572945) (lf 120960574963908) (lf 8389615723)) (node (node (lf 2214846491) (lf 13087637548) (lf 2214846491) (lf 2214846491)) (lf 9224227823600260169882) (lf 8265136760400524181660) (lf 3178761)) (node (node (lf 8338730055520019054755) (lf 14227767363) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 680003) (lf 1062975421309026468) (lf 3522875))) (node (node (node (lf 95118293082253) (lf 3506547) (lf 95118293082253) (lf 95118293082253)) (lf 1053937981860438178) (lf 15906611405) (lf 16040943847)) (node (node (lf 3557007365) (lf 13087473688) (lf 3557007365) (lf 3557007365)) (lf 3959840803) (lf 14564270233) (lf 68727732019293)) (node (node (lf 14966579355) (lf 12080242740) (lf 14966579355) (lf 14966579355)) (lf 139100905971885) (lf 1144036915530023070) (lf 3227925)) (node (node (lf 88255274378863047984037892) (lf 125357748158536) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 125908377215173) (lf 57731273498697) (lf 3227973)))) (node (node (node (node (lf 1597603) (lf 3424597) (lf 1597603) (lf 1597603)) (node (lf 56627600613411) (lf 139652204838996) (lf 56627600613411) (lf 56627600613411)) (lf 12101424440460528091144) (lf 7449976939)) (node (node (lf 1302663) (lf 10200743943) (lf 1302663) (lf 1302663)) (lf 8707709976289488486540) (lf 14027432137) (lf 130857723101360)) (node (node (lf 50031738724379) (lf 13892812828) (lf 50031738724379) (lf 50031738724379)) (lf 12282290327) (lf 68725718605909) (lf 115457101795695841518534718)) (node (node (lf 123705863954589) (lf 17047142526) (lf 123705863954589) (lf 123705863954589)) (lf 105015911309487) (lf 1013431976446263456) (lf 3457315))) (node (node (node (lf 73735) (lf 3473761) (lf 73735) (lf 73735)) (lf 26940786663433) (lf 876623) (lf 68726792429645)) (node (node (lf 11879456909) (lf 1597447) (lf 11879456909) (lf 11879456909)) (lf 12819226795) (lf 14698569875) (lf 2056371)) (node (node (lf 10478164982626875817996) (lf 13892911144) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 11585104751532957843482) (lf 139103053766813) (lf 3195139)) (node (node (lf 2617548835) (lf 12885549120) (lf 2617548835) (lf 2617548835)) (lf 1441222253865320496) (lf 57731139264581) (lf 3457325))) (node (node (node (lf 79791760605864921497911300) (lf 3309933) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 32438747504683) (lf 7315529805) (lf 15906480301)) (node (node (lf 14161240211) (lf 16912449543) (lf 14161240211) (lf 14161240211)) (lf 12953460911) (lf 7986536471) (lf 8523833435)) (node (node (lf 4228112411) (lf 116559775957036) (lf 4228112411) (lf 4228112411)) (lf 103916399665325) (lf 8523620447) (lf 3195149)) (node (node (lf 55528088969251) (lf 15301640259) (lf 55528088969251) (lf 55528088969251)) (lf 1728707) (lf 65427854647335) (lf 3309887))) (node (node (node (lf 112710479093893) (lf 3187075) (lf 112710479093893) (lf 112710479093893)) (lf 1417261) (lf 1695823) (lf 16040911023)) (node (node (lf 10182981059645553131524) (lf 116558433779736) (lf 10182981059645553131524) (lf 10182981059645553131524)) (lf 12148170915) (lf 6241869907) (lf 1711436586065690716)) (node (node (lf 1318945) (lf 125356405981236) (lf 1318945) (lf 1318945)) (lf 9298023808194401697964) (lf 70925010329681) (lf 3375385)) (node (node (lf 99517413499043) (lf 14227767375) (lf 99517413499043) (lf 99517413499043)) (lf 117111747289221) (lf 15638257893) (lf 3457353)))) (node (node (node (node (lf 73733) (lf 3408215) (lf 73733) (lf 73733)) (node (lf 127004935774371) (lf 139653010145376) (lf 127004935774371) (lf 127004935774371)) (lf 114912455614661) (lf 7449960491)) (node (node (lf 1695919) (lf 11274616839) (lf 1695919) (lf 1695919)) (lf 3288719403) (lf 123709085524113) (lf 974947)) (node (node (lf 87421711769747) (lf 126454307012636) (lf 87421711769747) (lf 87421711769747)) (lf 1499305) (lf 68725987057741) (lf 140203773386943)) (node (node (lf 106113677893785) (lf 109963645616186) (lf 106113677893785) (lf 106113677893785)) (lf 140200551866527) (lf 7181475939) (lf 3309863))) (node (node (node (lf 1122439) (lf 3375461) (lf 1122439) (lf 1122439)) (lf 57727649128457) (lf 1679555) (lf 13429720636300764741676)) (node (node (lf 14026940553) (lf 13422878792) (lf 14026940553) (lf 14026940553)) (lf 16040583343) (lf 6241820741) (lf 137454121795762)) (node (node (lf 121506840682637) (lf 126455112319016) (lf 121506840682637) (lf 121506840682637)) (lf 105015911211163) (lf 139103322218701) (lf 3293443)) (node (node (lf 87650737709102135901454371) (lf 125357211287616) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 1441222253865205792) (lf 13134550210374361710628) (lf 3391797))) (node (node (node (lf 7379454317793297612932) (lf 3285391) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 10994736874783114616866) (lf 7315496973) (lf 139104127393965)) (node (node (lf 3557007379) (lf 85772107743256) (lf 3557007379) (lf 3557007379)) (lf 12953460905) (lf 1540295949250248726) (lf 16980599003)) (node (node (lf 6375858207) (lf 138550008840236) (lf 6375858207) (lf 6375858207)) (lf 139100906021037) (lf 6376087583) (lf 3211535)) (node (node (lf 24741763391493) (lf 16912449603) (lf 24741763391493) (lf 24741763391493)) (lf 55530505183301) (lf 108203214782563297027211302) (lf 3408193))) (node (node (node (lf 253969) (lf 3416479) (lf 253969) (lf 253969)) (lf 11068532859376786243596) (lf 909391) (lf 9372022478413690945710)) (node (node (lf 10256524826167014998022) (lf 138548666662936) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 12282388627) (lf 14832853203) (lf 139105000063164)) (node (node (lf 53330676293663) (lf 12483739706) (lf 53330676293663) (lf 53330676293663)) (lf 35738356244511) (lf 12987084341976450695200) (lf 3490073)) (node (node (lf 125905692598437) (lf 15301640271) (lf 125905692598437) (lf 125905692598437)) (lf 8412634141899923931268) (lf 15638257865) (lf 3195211))))))
set_option maxRecDepth 524288 in
private def p1723948 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x206c56a86f8972b1bd435384c0972712a426f4b918b4e2e0a519c8b101412676373899d14652bee3e08afb0de92e3e1cd8724971b18a41374b8b83e2099c1484b898bfe179a5c3c4af0aa613625c2c6cd0e561c52399c8770e6600123f7c8730fdd2e0e33a85e49593084c3f848218afe2b244104b81909621ea5bfc84b0f412df63698b798a461bd2403c80708752d9e17a835706192d5e32885d0969f183c27586c895fb085418c4add82162cf41df424d849a0c62568c48f08352b1e35e830c950b1aa435686f7148b1e042de4a2f8b46169451e484587c22d5a3d3cad10f4d1efe20285da8f032b74422477b90ea1dea3a6c74d0f011d1636d874516f2250a3afc75f01191d1636d8a0d13ca2bf43298a850db62d3c4808b55142e27945068afd16fa0fac1fa89f5144a014c3a28b5d12f91d1636d89e5141a2d5450b8ac7169e240436e8a4515fa1b844d786cb03ca03943df89230e8a28bc1b987a3138a2d9c4b04b7d8db627945068b55142e1b7452286b5099d2dee51a87f2950b1b6c5aa8a1713ca283457e86b30bda1b2427289f516f2250c2fa8a8514492de636d8b77863e265a5a1c3db08311efe17487bf0f960c2407281d103d62d0a5bac6b50b3211842644b7382de04c2301c6030d912dc603c82988e931d243d34b6f8926023440488770eb92db61f6860b0b912dae52882488f4b21d43d24b69840e0c325b3c2c904912d962fb85ca94a329443d24b6394a21fd2400c80108752d860c083b896bf1e9c432877c96ab1b6c5aa8b5d8636265a5adc8410f452d66192894296af16742dd4b4392c22d0c4914b558db625f40768b4d12012d4e24c8598945f28bc5a8c36b0e092d3e36d8b4d8642265a5a5c4610d352d262758b478c161b225a2c3690e092d0e1b9807902920a64089825506712d06309869a9057197c382480390561cf621d873d10052cfe03c829a8eff20ec3bf4a418d6616a452086fc967b29443bd47478f821f0c3a387491102211437b86a50b792cee1748a74967316f435286f2836706cc37f846915f92cde398818f15361bca40ec53b09c61342109c88b1039083e107800b04251db604683870ec6217c3ea40f5800a03d439988770ed92cd625984ce86cb0d94380420384060fec2e64b338ce2190c3484b318cde16b42f24b2f8aca1c82444c88911161ef216ac2d501412cb63208b2b8b521722594c6b30e452c9e36d8ae8964b0b8c16b80a09647128405047fd81820acc05047358e6a1ff421d4b218d9a1bca57dc875110106ce38287010c86194c57d41af835e02440d9461d8c2e18742dd4b1f89521372055c4190156105258ec6a30d521c5258dc6a50d5216fc58cca4b06112c5e33c82d50d31205e43a8816962b1aa437a4b1396120284588c12107320d22584c26316112c3e1f785c8961b049455f4b0b8ffe10ea584c397068d2c1e1ce839f01410e36133834c87170e2c1c64b058aae1c5257bc349069a059c57b4b0386c21c02130c27b04fe186c1304b018c1e1b2257fc6db0e012bf636e8afb8dbe113a57cca8f10f50e561c9839501412bde15b80a095eb169c2e44af386de2bc60fb830c95df0b6432a869a835b16442cc816903592bb623584690df92bae36d86fc95d319d43914ae78dce0d3a572c6cd0c721bca571ca570bb52b8636986f495bf20cc2c04acf84fe2b3c3794add90ca220a56dc3ef0b990e461c8872295b3292c2df438d871a028256bc84510ca206256ac83b11092b4e158816701412b463a487c28f171d343c54acf91061ede43287b6908321fc4204acd8caa1bfa565c4b309952b263a38834958f1bfc38286dd1489094e0ff82528f0721e43c147b390fe1eca562c65b0dfd2b0e51a87de8f5b21e43d649d193a20062560c8c913f2028255fc4b501b11ed63da884390ea210a55ec99d11620062549ca93076d2aee2fc86c895732a3c4184ab782de04ba55ac08d08761d7c43c87fe956717f43644ab18d7213142e64aaf8b561afa556c6070b952aae29e84ca9553138c553c6070d912a962718a9c95471b84550c5490e012a7e36d86fe953b14ec2654a9b94be0efa54cc57f152f1f9441cc83b10712a562bf887d90fa21fc4194a938e262a065408888909f21d44274a918c1a172a547c88b11112a364278875111d2a2e2ab857e9513223c543c87510412a1632683f50b912a0e25986be9503222c3ee4a7f8ca20b7414d80b90d351f1e3a687c690cf1ac437a8867111621ea53ec5270de929ee190898694f3219c358476780de0a6a3a1c08d0e861d9a53bc5230afd29d60ee830894e707ac1844a718c0e29b2537c73114d129b632885ca94d70ba40f2830894d3063c1dc4a67947222023a5c74b1035299614d8297038609d2531ca5f077129860c783b90dea297e3ef8a5d90fe21f252dc4a30b292966037829494af20fc425c88b1095295618d898694a707142d94a5190ea1f82527c005011a1cdc43c875e8e77001439cc73b0e7129362de8a4b8f8629264328844948f0ba418447e78e9a1f9a522c5330a8a113a521c39107360dd240ac87f10292906297853f089d28fe0488093074928f6002843b0e7221cc4004a3b8a761bf251cc7470f8128de36986f2946b21fc3df433f86ba0cfc14b4a338dc61b942274a31834a065c050444b88960062517c5370a96113a516c3ef0991) (ReplayFast.packedGroup 6 0x17c42ce85bd14f218bc36586fc95d30ba42fe8ae917da0edc32a82c30dfa1a4c36587450cc61b0c3894ae986f60e044808b5515d130460708c0f81e628f2606c2e90c9a1c1437e831d0e8a23ac1c08bed06e6302e07888de95131c4454484d8981317b4307859d11e2301e1f085be979b06440ea81e3179930164738c0386362392582c6c3160930062ce85da97ff1944303869297fb1fd44474abd801a2af25f0c5550ab62ad2165c2cb00ca09fa5dfcbe1177d2fee4aa865317bb00345ee4b458caa2d125fcc01510c92fde444871297eb25c438287010c86194c36f8bf3802e0054006886c97e3005c00a800d10dd2fbe3d587fa97db238c5f5cbd90fbe28d453a47bf8b3a1efa5f4c7970ef92f9e1b98be297cb1e5c20c4be38caa1c123d8c0050f62097a5f0c7010e0a1b7436f865f00192f7e346859897bb005400b88508f970b241db83350f961f7a5edc1d106192f6616483b697af005c00a8872957b005c00a8abc97ab005c00a8868977f1c0438286dd0dbe197c44cc01711312c4e2a8872496171a3437e4b098bf2169c2e685cb08d60ff2573cab311f92afe032848f0ec127960f082488cf719ec2f2410582d6035408249e186ba01bc14849dd8d6a132a4ecc4a30b312756251869a8ecf0d743b349d184ce2f2400b49cd86062efc00a49c986062ebc2a38125002a1ba41a449b38dd614324c2c5a90d7d25ae17d839b15cd112618183010891253e17582ed0e7524c623684ce922311bc23584ce91df04841cc834491930c0c55f48c586020d3245dc6b5099922de35e84ce914b240c0f2891c913b27e41338269001a226600a88768f330f4c26741ef8e661cec3cc88010c6e07ba445c297052219143288017001a084243fc9b904d200344dc826704d20054437487986ba2c4a00cc8cd003121d646c887490e722644394871915a21c2437c8b510dd21b6454886c90ef23244e8486b91aa21aa434c89d10d12196468886490bf237442f485991422162428c8a510a120ee45f883a889f2314227482f918620ba3edc0350fb50f2645c83c887ab120c1ea44078906101a204c4830811113e45d844e802f005c227400d801a113a00ac015089d00664ea801890eb278400c487391de0062438c985003121be4d9801890db25ac00c486b93ba0062434c911003121964ec801890bf279400c485992620062428c94f003120ee4e48018905f273400c47db916e0062224c44900310f261e4801887af0f5c00c443f887e00621e9c3d300310f661ec80188e831f6c3a047d98fb61f623c4c7db0f111d6e3ed875a8ea71f6c3a9443b905e10ea046c82f0119001641780048ea320bc3a8482d905e20b2407c85f101d1e76439879c8ee721cc3b9476f90e61dba412c87916151cde43c87368fdb21e43f6475790f21d5a3aec8770eb91fa643b88588f571fa43d547b98fd21ee23c8c8750f211dae43a876a8feb21d43fa478d90fe1e323b2c87f0ec91f2e43f87ca8ec320ec3b04805907620923fcc83b0ff11da643287688167219405947f790ca21423cbc8650fed06fe44581be8d6321b4358479590de1ac23c9c8710d611e4643586b08f1b21a4358443b900a10ea0dfc791037d1dae3ca81be8ed31e5c0df47658f2606fa0b0c78d02c102ce3b480b28ec31dac059408d8eca02323aec75d01191cfe3b0808c800b1cfc00247418e82001216bcb0905ad2e6656a8b9896270bec58947ff88fe1ffa517c3d1145d06ce1e981b296eb14e45ba4a4187b22902584c2db06a12bce17d8b0894a70bdc579421d8076087210dc03b043503fe01c80fe8cdb11fc336449388f2124a335c47f0cd5158e23e856287d30f2c1f443e787960f9a02bc03700ad015601b8054892b11e424a449188f21242394c39b0e511ff624387fc87fb0f4c1fe405d807e0172030c03f00c1129624084a482070104081410580820412116c043045908ae021822a845f010c11744b987ae12e21ffc3d307fd16ce1ec8a528adf0f642d9456d890a15ba2b5c4850ad5102e242856c87ab0f54205440787aa101a33fc4870cfd10261ea840880bf00fc02f4b8d85722e323b1c76301191ca637387288e6f1cdc00247c18f8218bc43a88810de51f3e3f487ce97a70cd418487bd0f93222c3e44ad381822b4a53cc88b14f12f4616e82d301412f3e08d8338979b03845274bcb84ce0d1a5e4c6e9068d1e1607987398236001439c87848fff10ec33587ff10f2216a280c50109fa1c925e3c04100860c62519c9a314652f1635c86b50c592f0e17d835d177d2f0617d8bbf8dd209a41a34bbd8ce21c8a5ddc8e103ca23ea5d3c46308de1a5a16bc35305ae2e9a5dcc5610aba2ad25dbc4bd09810b5e373838f06a60b5c5928121068a0d241808b8d0e451e3e3c7808c881f15f420784d88f1f1d7443b878e976b198c34943a9812602441d44bb3890a12042cb4b298d9a1bd23b1c85f0ec50d2e33a8b2917050d161a586b706892ec60f2895a975f14042818348975b269c2ab89ae975701bc0a04ba98cae1a5a5d0c6cd0e292e665cc8ba088030f4c200435186a22e9e1c783c6974b17fc33a8698974719c43228696897b1aac25e85be95f71b3457d4ba18d321a6c2378621089d2e7e234846308512e761a98908973707ac0ee893c97330f4c1ea8428972f0e841d180a095ab121c24086989037)) (q (ReplayFast.packedGroup 6 0x242a552cd1b1a3a346c4d18aa5096633da68ec46b1039346e67e89a509c614ec4ee86fc99fb346c67e89649a3703b468cc8e91a2f0c844bf4d158b22344e0b4856c9a2329e43de4d0f9a1e039c4854d0f86e203b44b24d0d863e25fa685c32101da23a2684c4ed0d91341e36f86dd1579341660b84de99cf268c2998ce69a071b6c35f4d018c9a1bfc0d986b30b9133fe402885299fb0c6c4bf4cfb8fc20ed267cc53b0e0133de3218abc99eb17d40298b5f84922d7c08548378f2e20da679c6df1875330e661872099e3181c2e44cef94a2091a676c5a70bd12dae5b583be99c7338c4d34ceb8dba191c37f4ce98e8a30ea673c54515793396029841c99c72eb42bf4ce192fe1b4c4ca4cdf82fe0ee215ec2bb057a1c8a66dc2b519b52f2e1808bca99bb0c0c092834899b7071c13742d585c20b52204c6c90bfa183c2044a698e5e29a266cc6c1080a155c2ec85811072214a31fc1e30c7d335e29c8b52839307241154cd58a5a15942c94cad917611a44ee46338c6632b2669c4af096228f2668c4df09c212c439d855e999f0bf417f83d28abf20042af873e999b03f407d8a4e97530b7424d8ba899970fbc2e68cc98d72133254dca9b0df1331e2c985990aa2122426c8ac99592106a662c5f3080a1b1420c841b07b612242e486910b36330e33185d899830b6c1b383c6997732fc31c8c4d9492220c3794c138b4e304c5c84c338d86155c38846a194ce0c2225ec6c304262a3c26c8c330e2112b628e86f51102210c40b887b07c217d465d84ab098218dc31886af0d4212b425e8807189a079c3a04cbf8c72307a65ec5e90bca0af41154cbb87c217d42dd86ab098132e624e84eb0b311e2619983350c36046c3c48806895712ac28b8cb10de932de1b6830c996b1fd44404a618a3a2982659c6630d2132c64408817098132be1648b369937324464d4cad8b3e307a0a7c37f029e0ee2655c2ef0b421e32654c4890b310a8e15582a30485053e0a78334994f0a8c3ff421d843a0912652c6ab0bb5328e33886e30e41328640085a10e75327e1778338993b16a42e74c9b99322ad40bd8385077132661638383076d325e3d6875e992b16bc11385e690af0b3c55a463f8ebe075439b443b8c7e10ec42b4c9391b6278c55a4c91859e062c1df4c8f80a61062401c8030a553236029841a991711e423e857c99130be44384c87879e0f2c260495392a6228c4a68ab4990b27fc4eb88cf1569320e0c5873e988f311c0854c818b560f62024c04903ce09220dbc249036e091a63fc61f04bd31f610e824698f701e423a4c47988e091a63cca09002e003400a887498ef1b7c44cc9f911312f5e36f86dd11ea00345eb4c758dba1b7c5f84bf98c9a2fe2639c65317e131c624c859497f328043298017001a2fe2637c64d12ed31b6326895a98d71b7436f8bf298d3253c4004afd86f62bf2633c73b18492f5e47a86dd0dbe2f5a632c1890771318e1c08bd898c300e401b810a98bf0f5c1ec86be98bb11e423e858098b705ec1bf83b898b30b1c1be83b698af11fc23e871098ab0f3c1e88a7898a70bbc626c1d70b4212f453c47cb8f9631325b0c93716c13136626892898a322443fb85d8989b3134627c31b124d313649c80ed11c1312e2b884f096c3003400b801510b11f2e3e58995142a23fc0768a93863625ea3e5ca93131a0c6c3e5831d13751f2e4d2897305d223dc3e58a1116c207945dfcac306112d864fc8b6112ae0b245ec83bf06f60e040c78745142e283c37e87250c86194c2b28899801a22625b0c9f9177e19541b986fd12321d141c08b608f970eac4d2897305d227e4303864d0e0a1bf435986cb0dba1b7c3a285cb0b920e040188c4b12ae0dd410687cb002e044c2368142989700c44fc828b03f21a6c43b846100292ba61b8870095272ba40768a9298930c744c84c47842a03e418c4c459296310e18e8946988326d461fc31d130d2fc64dc8bf097ab00345ea4bb183ba2ec261ec4990d3530ee32686fc8f4f1e9c1244c3781f61cea619c4030cc61792612c383070a1cfa549cae9184a25944b18a93063a259a618c5bf108e1fe42028418952712a454985ed0c1e181c2fe896d12ee25e402983e10b3a1b1420284190fe21fec3f9821310961f9c42084df0bb616fc084823384660efa549c97112de25a445486c9152625dc618894505920784619840d09d625d40c783bf0fba1f7c3f28a8f0f66210441c8c2112fa2d5437e862f0c86194c13e8bf304b613cc61b867512f230e62ce85f10b7930de39087230aa22e5c2bf85810146146c61ac4930e6a2022619c4a912d2229c4b684f100a617d41f0857104921e8c3d48749102a21043fc87e3098216fc20e83bf01ba03ac22a85a1015e12543a0881098632fd41b98c2f81ce241a549c64d0dfa1acc36586dd0dbe1d142e48bf30d860e0423086910d36198c1618a92985b1064615c5bf185321043f94c2595d20c6c6124bfb8caa2fea612cc2506e2309e0738908984b1c14611c7010c86194c36f8c1a98431b641c08b0497e725c45f94c1f83c216f260ec18f0302246a60dc98b002e003400a88709833137460bc2130eed305636c8b0496cb169c5b24c1388421722606c3db0b7d2ba647488e7180a303447d8bbb15d22fb618e88ea95d312a41748a470f7a1f0c51a8a8f14921f7c57488fd0d8a) (ReplayFast.packedGroup 6 0x42c68c848f01f603a46a78a2f0ed62e042ed45779a1626943b0899f064223a445889a7063a26640c789ab0be6014c55289ad08ba26bc39688af13362684364860719aa26a416382cf03ca167407484050aee218c66682eb061122c622e89af13561b0468589a50ec2267c2f9832111d2014c55289ad063a266439684e30d92181c4d4859d1a72085c10c840501ca242c29e88bb02ee22c42538cc69177014c30389a901ca242c29e840509c622bc4cd89a119aa0b3c0748ccd1556134425383db046a137a458c1811556242a22ec8b102ee0c7c4958d0b134a0c84474831d133211743b085fd0c0e17b4363899f135622ec4d448b1863e24ac22e86c708ba181c4d485fd135617b468589a5064223a43b0899f063a26644d188b101ca242c45d818f134e267429e89d9172d22ee02981e501ca242c36284050b3a1c1c457899b134203a443183090d5e253c42e88bb10a61ea442385d90b7a185c151866c9177268c3fc8805083213641ed855109a2133445d84ff0a8e1c843388abc90c71b143de87c50f86212c3bf87490bb2176c08582490546085c1678ccc88bb342c4d2832111d21d844cf8053063a266455289ad116222bc4cd89a10d92138c20389a70e62218c0c7845d06f60b1c16783b91a8e335c3ef80fd1ac328d46ae873e90c7342c4d28761133e0c744cc8aa5135a1cc4383805308ba0b1c1678d610bda17f430389ab135207944314d638a1e132a431c59d031e22bc4d08577080a1b1407e876d0e860ee443187dd0fbe212c42085d90efa16f26b0c31d1332342c4d28761133e014c22e82cf058e063c55289ad0e621c1c45888af133626842038cd7069626ac2bb80fd0eda1cfc1dc87df1abf28d46aec3091a2f03a44a74cd7915e266c4d081e503aa078c4d48ccd172215dc4d5476189ca2c0222ec31d13322a944d68731031e0efc3f288390fc21e943bd8d0b134a22c4457899b1342335468b86c909ca03a40858407133e036c0728cd716d606dc0ee8ccd0e76123c3b087590b0611740354d17863a266468589a51162335436484e5080e267c68b8cd78be617d466b4d17877e1f843d28b6b048e079410c8cd793522e444d54cd58bda181c68b8b6a933b268c2718cd719aa26745de8abc9ab71d7c06d87369ab3167465d4d578e4e1b942b54d55863e24aa6a9c1e50b862c6c6264d4f904a353c3f083b91aa30e0c1c28ab49a9f1b0c543884f09b2138435580fd0bbe19a43af476b954a26b4366818f115e266c4d086170c32186c6198895111e0c6c3f389650772324406d80e9184a1cec4a781d50ed5326e3668831107a20cc54787e714ba326c6194d4d8d9a1ddc3bc877b151e29743f0871119372c8430b8c9a952b2a5437a4d4b951e2e126a4c7c70611351e0c78b3d87722cf40854ce3954a26b44d786cd19c621f643e86f49a8b0a6c148862504e9060e0c18a769a8718142f54a8d951a17725c0cb811641350606580fe9a7f1dcc07f477d8c2e19b22bbc0530be6101436288af133626840c7810b0eee1de43be8213109629743cb8b8709be138420d86a70d5615dc2ac85730916123c2ec8ab5154a185c37889ac9a3325fc10b8219091e22bc4cd89a11a3233340748d3d8636259269dc5570ab21db269cc4e3063625940f282450f4621042df80e507b6134429e890a9a670bf411383189a6333fc2704a97952e1602695cd2b0b91348e4d384e911d22eb40c785808daf1d743aa80688dab1b5436b4d1783ca26a2687c4a909b1343620a85d910961fc2683c3e5129d1b5e36b8ab499ef1364673c6ab0bb133662d686be954b343468b88e912fe0c6c4b28aa5133e183c68786c8954b33643a289af12fe0c6c4b2892b1a2e23a4458840d19ee26ac55280ed134a341c340867119ce1bf2552c6c90be6103468b8aa509e21b142028d070cc619c46738c3b1a4626a441f8d2f8b3a347642585d89a0f34744cc8aa5134e345c474818f0e461c841bd81730ad614cc37e8d230caa21244a487e705920ed267bc5fd0cea1c8c18984070bd533664bf831b12ca24ac68b88e9134622c466c89ab0bfa2acc67b89a90c9a169c5b285c90062333c07689a507ea131468386be99ef2acc68b88e919ee267c687c4e51a6133de0f285fd1a3a266455289a70e5e1c1c68b88e9031e014c2fa8b6b05860b244a48bad0caa33dc34d86930d9612243318581157230ca66cc70712fe0c6c4b2892b1a2e23a44d185d31a5e1acc36f86dd157a194c69987051a6e26a40f2859d0be233643638d0f13ba269266cc6530ba634744cc8aa5134e1cbc383892b1a2e23a40c78d350912125c4cf805316d60b0c349866319b134de30385c908c234d634d8691056619fa699c6dd1a2e23a46738d3181da2692697c97f063625944958d1d13322a944d3872f0e0e345c474818f175a33dc1df87df0fca210441c857f0a1e348e61d86fd135218bc61cc1e5187133de68e89991a2e23a416489490caa33dc37f4c11951e2c1228dc60f1a451446288851b182134b62f481c1197934ae01883fc846b17bc2ce82349a5310142ec4d278aa21c82692c4e50c05348e27786c8846b207c41188410f2e1fdc2df8419046a176a690c5d910a6213c402888f09b21a9c6194d1f8dba1bfa68ec31d12fd346e329870499fb138c3644ad795ae1302552caa519fa269267bc37301ca))) (q (q (ReplayFast.packedGroup 6 0x226244eca1703ca1cc41bd89cf13f227dc4638d170fbe34f464882c3058e0b244ab8e09147222046bf86f30dea18bc31b85230a26246455a814d06fe26944c682fb0dce0d745e3834910f233741a381290ece099c44e806d10ed382650b81e506f6041c4fc89f7118e291c184898d1b1e26943b682e712321b9c0a68bc706ba0d2443c8cdd068e04a4133889d10ee195c59f806d893601b2703c6cd1afe2c8437a8e058c6e380e2898ab49c03014c0854d17946a29741848d171b8d37fe1dc87dd0fbe2a3c51a87130d460c226fec1e303aa1cea1c8c5eb0bca1acc2d783910cfa08aa3c7c64f0c8231e20c9c78f032537ee092854100f2051a67dc7a519f536d62658db51b6527962fa89e49bf30d741a44df78cf21a4a6fac84917b616fa6f9c6570c8a31e26f8c129029137be13486450cde18b2664c6c90c220cba4d9c12913652c3e35c85c889cf2c3c1f784e7199137b63a285330df937ae31786550b7a07ac4b04d378c9e34da0c6c04f03192af637386e30dca2af25b7c043008a17aa207c483090e17aa057c51d0e561b3437a887b151e30cc10984a90d86155c44088170982221441c840f160a0ab458f815b08fe00e42bf857d015e114c5b74d7798ba35da6e2c3cb1b89370e3618dc29a7711f469d486388fa218a530c73114c1333601c8ccc8abf11f42af4bb988fa2ee2544c6c315112f8623e8be08bf71b142fd4d79879635e2669c3cf19a5304e2fb8c129927282c64947cb84621f2a55fc187157d274618089d099ab1cc466a4d698cae35a205dc60f01751026022840889571b4425548458bde21125ffc2db17fd37a617c8cb696db193c5b64c218e5e30826b8c64d1ae131b632a8c6c8cf716b433d4bdd92aa2f7255ec9a3157936163748d8487ab01141ea4de786ba052c0a28075024a217a6f2c3b7077e0df40c8873e850f283400682869bc7071c1164de186de2b325f7cbef0835377e42a87ab048535361058d4d0b91377653c883e831b123c0c6841b17d32fa40854ddb81ca248a6ecc2690699375e00f80f49bab1e0437b4ce794ce1be2144c3e503da16fa143ca0d002e005442f42818b3a17bc2de406d80da00240188029050e0a041448349018e11d409e812e8bf7084c4258ce709bd088e11185fa99db030c23a45fb8bf633b26e9c275052937462f48407808a101a6e7c36b0a961c12600c5ef1801373624781910b05372e24785809b930d7409281488f7f17bc3df4dc79afe26726e2c3df07ca28f26e1c5571b2e1a9c26c4bb58c5e2ed26e0c6cd0e561c426dfc6930d32119406184a4949f1a6c52786988aeb20fc42182131102138437b85750de536f652b85d89b771b9c1cd87228f2b20143ca4da38886368a6dcc4b90d7d349e27086631a4d0d9e4848367128d36de0b9856a9b5f136467f85d8972b205452e8b9491930494464420384060fec6d785a91b6b151c29a800c9b671334265846907fd36c631386be9b5f080c35c84ce9b5b12d42674dab8c5e17220b5c0d502d536a636083830cd21c4a6d3c46b0d353696369845c9b4711342a74da18dc20bd41ad83489b3f11ac2004d9d8726366e33c87229b33121c2428720949f188433f43ad83220eb419981b9053e293a6cbc72f160906ce32681b30dfe1acc2e7416b82d6040a6cac5650dca1c92053c0a704fd364e01584009b23002400982109b1f03c407288f69b1b148c54a4d8b8d9a2de25eaca3514ba0c2435486f6922f245c5ea4d89909e223c42988050d86136435387109a43101436185571a421a943558a889b0f0ba43698bd29b0b1b843758c789b070adc15d81ce860b005c1824d81928e07744944305802a0034227830518bd35fe36786310de5145628a85550afd32862cf8ca09afb2914572499f8a32267a6bdc1eb0c720c2435486f29af31ccc3f583e68cfb19f41c987229aef0a842c1857f0162057c39f4d7586121ab42df4d7383b61cea6b8c5f715e935be0f285c29adb152c32987029acf068c6b34d6b8cde16b42f34d6985b22cfa6b3c19501412c8e5d28d651645008601083e8972317dc5c84d658cea358e39081730e45329665284d89aab048c2864d4f8fba29a26a6c3fd088634da6a3c6cf0c6a1bca69ec18f0e620efa69cc4e31831348e37a8ba10e2613d422d8617100534663328ab498331844364417d82fa156460c810a9a17144c28f882499c7358c37a4cd78bfa30a266ac18f198f14742bf4cc38cea17aa05dc4eb093a10a4217802b00ba02ec05e8cb90b2e13f45cc4c9b831e2c14085874d112930a633a834b170617ac2d782bb04552eb606e80eb0e6d2b1e5638aaa970329743d14aa58df20f6c65849a98b7630a420a48af8da22e1c45786f49343144c4cfc6d10de9267637a86f308b6144c400499b8c5e2d9245dc84d102a1302458c2cf03220efa22ec45d12fd22be52e881e90c715642a98ab488bb117469e45778aa2330a22ecd55154a26b418e899908ba26bc39686cd1a16269419088e9115e266c4d085770bfa1b2427189a7031e338c289851f1936348c24488630c5e1a6c34882c30cc60efc5408c3290c71cb43668b3716420b0c43d8699151e1dae3318c328aef342c4d2832111d21d844cf8053154a26b418e899908ba26bc39688af133626844d585f30d8222c44d3818f0aee338c5d685130a3e101464d8d4d1a46) (ReplayFast.packedGroup 6 0xb40d388ad1316359c0ca8b250066044c13b81d112fe263c4c583230652258c10782e90c0e048c6808693132a338433186790612265c3de872b151e30ca089c02d006625fc0d3898f033e239c4c588ad032a2c940d18d67027e0c8c4b182e90226251c19489291b02048c382899519c20c243e287c314721fe45248881036608940e78990844b18e461c86f313261cac33e8996839f181c2e8869b0d92118421284a483671acc0d98639155a26420d9c6b50de61bdc395851d132e263433c86970d26109c36384c8824725fc174898f0c5e308c4ca8ce1061228e444086f30dee1cac28e8997131a19e43b08d9d1b7e1ad436384ca822700cc4bf832312c60ba409f8b4519c204fc5a28995005a069c4c7898b115a065459281a31ace0ca449481131322079418487c31472292444081230c5e30e437b89930a3a17f433b898d0ec236fa091c293167e0ae4711411397fe194415c8292806722b44c5802d1ace01844cb802d115a262c6b381950066068c13681a7027e1c1c0898c1b0dd62bdc35e840b1365044e01681a7131622b40ca8b251ace044c0d1803304da0d1466d826b171a04c44c98329131e04fc091899103661a5c70a89950e561b344d241b388ce052209cc69908ca1a4a098c5fd0bd61a646df84230d91048e303864f0d2500ce01688ad1316359c0ca8b250226069c4c7813f025200cc382899500c2265c366872b0652048c34986070bfa06ca091c9970d9a19cc15c86771836264c4d289911a6e1acc35d834680c31b9c6ce4033805a04e40928129115a262c6b38195164a044c4a381a7131e067c0d1813f0246306c327865308d626544c888e706460ca44b1820f02620184019887104d60d1c35986cb0dce073c4cb82250e5626944c9406191ce0184076898d09ca1342098c8b701da2632091c62f0dd22f24321864105ce0bd44ca89911b3a258c0f589970e561a84590411384c60d14094813902460a5a016c02d1982044c01682db027e22b44c5838b00de051c19f81290247195c3228c1a822704fc0168b4505b622b44c5897f19c20c8c4b182e9029605140378113078e0dec0b6833501421f3415f8a3906120ca45ff892903ca2642016c13f115a262c4a3802d05c605140898123132e0b5c1e3897f06f604c44ca8329064624a44b181dd1b0d06ce4c989a5132104c609f87450e01048e016813f029601c40a282e30e0e048c4ca8ce5078e306c09483a882471c1c016813f028a02440918a5b0a0e15b2091c6cd0e0e00b409f814b00e205141718947131222ac4c1898f0e560ca41e3892906f60ea4191832b0252258c4738c1b0c2a01ec44a888d0f8e29740748a75129e267203dc6cd0e562c1203bc6070d35018e3298c1a805b04fc0a288ad131600b41c58121164a0f1a016c02d027e052c2398dcf132a25fc09f814b005a119c239807708da018c0a2894700f6047c0b68871078e0b0c16f89290646258c59d8d810f861edc13f86391322181c2d585c880f722b44c58b2501420f1c15f8696805b04fc0a281130296251c456898b00f600240168123164a0f1c1bd83950716265c4bf81310db2142c0d9899506460ca44b18d811b0d06ce4c581b306ca26444b181eb17a70ba45e94123827e052c017802d028a018c090812302da306c4bf8947078e0b0c16f892919ca265419189631b020ba453a87c30f6e09fc3178639193a2642672c6430e09322603a829a982b0bdc64442ad8e2a0ab43884adb811a21822a6c053130d04fe09f8e1c884f12242f683db084e33944c3413f827e1532309c6b30e4915364c6824f8656389209fcd1f0a1e14f470f898f049e15343958b29027e221c16182df05b61eac6c089290ec20cac4c388e700a6090412482150bda17cc6b589928a9b22b44c58997072a0b063718bbc849f347c70f853d131e14d404882e3027e1cac4cb86e30ce215ac390413f827e0ca449483c706f6347c70f853d131e1bb428788ad1316093c43d8a8f05820b5c4cb83938d9a2c12160c8870f8e21ec3e4897f19c20ba459d83330612251c12a81d10c8a0a4a127c8ad13162b845948e2112fd04fe68f88ad1316359c0ca8b25034e263c1c9813d027e068c376850f1c4e110c226854d04da25fc1748ae110f6221c54787c7049e0dec1ca8c15132d093e33984430612093c13286250c263602127c1d10ce60b0414889471b0207ac12789911b7e16a456d426d871609b41a24e279c3e26340cf8e2581da239a711c6970d26183c25243938e56265c1c986791b3a14043718ba71835184e34b86930c26129268fcd1f1329231637488c49c430b5c4cb4e0f8c82172a68fc5370a96383c68f8c1a9c3f151c29a8c1a9c1f11bc7074e1d8646258a70dc6eb1c3304a41a44bc98c4a2f2270bc6e10dfe385637086530c86306c709c5370e010d961b28e118dfe35b4707c5371c1b190c60d4e0b8c861bfa6a5c1e503dd26962ce8929128e17c465d489d94d2352c3ee406d8e62273c4fb88c703ca01b468b889d0fbe0e0c1c28c910e7e381c44387c71ab901b60f285b50e6208c408389cf13ee231c35486cb0da61b3c3688309134a28e43f088811a7a324416182c70592255c0368ab51c1318dc28f86f880db0c1c1bd814d131a0bec6c7891906ba2f0c1a38349025222640368657167d01b61338d9110ee098c560826900da)) (q (ReplayFast.packedGroup 6 0x25405049cd812a28c24e5c18f0d86282c4f188db0d3a1a8c0f28a471a2e19f43de8a390fbe0b1c16787c91102053c37986f51afe38124dcca2503ca345c33e87df0ef20b1c1dc810b02b61db24d2c6c51451268e3618acd06e6376a4cdca4d06110fe632e83f893170fdc26843f984120fe42e849718d86265a4aac095175e0054006844f18bd24de04a8bc1139a003462f491787b6134247ac3611545231637f8655128d00b64c0802d1211230657d83088b5b16b43748dee91171a8c2e485cb07b6074420e8b7b06111ed60e8899a8ed726544c68549121119f63518bbf077d121e2bf84550b01120e50a89210a8e14d463c44818a9214cc2a2891688ef1b84380444783aa356a222c381077110f620284d8881f01d40a443bb88aa2ad2142c0db1bf9025604a88f50642262a04ac285140202544e588c108ee120424386910d2e17b430885fd0c1e0b0c49b8a0513d2167402986c5080a262c18d897103ca09243d087a30f52084c42588410ff2176c2ec80db187216fc144841b0432085c39d861708ae334c6e2885d09b215743364341895208d426c428d81f21382142c0950902121c303869084e300ac02e40d5840e2d9a04fc2c91a7902760fe8c88812b19f404e8a010ca2262c3038231013e025418e87b4813b19f4138862f088e10f42da828d12aa19841a085ed0bfa183c4f48285141a262c18d8a0503c208c44b88c3910921f9c3e387ab1676117404e837b071226e416483b704920ed4397805302ee27f447a84ed1765027617d86e1088a027c04e8347069e0d8409780d500260d8e1168318868308c41a0428d8cfa08c4138862f0906111404f84870caa37cc1468363077628142fe85e5081e1acc35d85af04560c744dc831b12e20c4c0f28427068e221c4d186738f8e291a1ddc62f077512162ce840515c621121ddc3bb0ed625c21ddc8c506c710f45068d99157a0d8c502876b0ce50d8e5068d990d66120c24385fd0bc90a362228df30c5e027c04e8481090a10f4243828d077628343938d990d321b9c55e85fd140a18b44b8836306360e921ddc9cb1182120424386cd111627f434c85ed0bfa183c50289e90b3a1b04462897106ae0d8c4d189b907021cb4590887b110e220454787e7108636a45d08713108a16ec33289f907be138c5d98bb902ee0b3c1dd48c58d9a30e442188810de6262c39688c491171cac590887b11022a3c4218ad50bfa281461c897106ae0d8c4d18c21137119f633e89368e530b3455a42858db63662138c445013e111c12a82850caa2fec5fc82710cfa1ca41a0c341013e02543dac481090e2692394c9370dc218bc22385fd140a183c4f487290e021ed461c884512e227e418d81308f6b21243da834113711ed63dc81e1059209f2394c35506b626e44b88c390f6a222a142c447087a0a1433083410e51269617286988e53181c394488b8592077413e4729813e025456a82e50cfb0c7c4c54341863a262a142c28515aa282432883410cfa18bc4c58485090e1ca4506888b118b0c744dc488b8d9a28043968611126e0c6c4b88c4d187119f6502867d088e10f433082850bfa2b5233ec4470ca217dc66d840e8683027c223827504e2071c14286511402268c3178341140a1dac4b88481090e18b433e89368ed70c6c4c5467d8c221a62339c9710c5b0ba4237c1e5163230e21a0c5fd081d07d62d581f48533150c38041f583ea2a42147c4eb080d083e1db8a5f15c907c650880ed11f505065e881f08227099c1ae80110226050410783448227044c1ae8267051e07c632b82968283044c1ae8267051e050432b829882830044569835d051e07dc0f883410281083e0908bd082270d74008800b0226099c1478017118a048410780110016044c3228016884f1cb459043c7944207944bc43a98f8628e45248881167104360098d33021a040a1d3c8430b790e3664380e10e6d0a3e008800b02260d7403c828f13a10e2e2a3847486cb05b456982b1014202f40888315020907c6180826706ba0d1c1a6816d051e0044005811317a207c216fc30104d6099c008800b02260d7416f89d1068a01e40908bd1171609b216fc011051e0b7c569836502da2f421b2c2670022002c089835d028e23142a3801685bf0a3c180826b04ce0044005811306ba07c60f8826c851f099c008800b02260d74180807900de005c1c58b070b622314374816d10f20e9c6c182bf051e18b20f8c2670022002c089835d060207c45c589e100f2005c2d888c51b0605b4050426d852e195c445426b83ee32da112cb05131d083e5e882968367326470341a389de101a0cfc6db032b1bfc2378700827f014456841318a66151460d412381de253a089c35d02521bac224838c80671394516402d931600b40d188ad00660e2c4bf8395132e1b646b382bf05760adc1bd81a7131e0654592813f0262264c089862f1846265439586f3182221ea089c6d9131e1c1434b8693132a181c30786110e56264425289a500f20a5a019c02d034e263c4c588ad032a359c09f8123128e2d144ca80330e5606cc4cb4033827e00b40cf81a7115a262c6b38195164a00cc0898123128e07444bf8b4519c20c8c4b182e9132a0c2451c88810f7a2a3c4c788e7034603b4379898d0c5e06cc4cb876b0d2e1a4c363860f094a118426841b38cf2355c6ce4123827e) (ReplayFast.packedGroup 6 0xc7456986c70472044c35189bb142207941848a390fc22a4456a828f141e063c036873107712a4635187b5047228440f2830914721f8418e89bb15a61b1c0898107142a1b6c56a8b27008a0a3c1bd83a1141e063c27883b5058628b23dac7b5111703b411c8a908f6b08e457180ed063a2b4c3638239022626ec4458b7b063a26ec36384eb141e1cc43da8ad50cea0b0c21186989117169c363823902261a8c57d89eb00a6039444581dd14ea0b243e1874904820854582c6750bcd2bee11c8a15022619346094ae381da24e2569c6c9047217f40768a918d8a284a445ca1512ae246436d85d786e62b1211cc2390bae1da618f83291301175e11c81130d462a4436384e5080e31042eb888b00a62b4c3b485f503ca0c243e18749048a08546614ad3911613942038b90952308e4559888a948715145f8488b91160c74551488b8d8a27023b4cc49137d1a7e4de867d863a263a2ebc92d09af0c7449442398226290c5a286c709ca101c11c831f15221b14398899317060d2c33a86b306f6350c390824b0aa21a642448ae284732d1427284e30d8e290c089869f0d3a1a8c5cb8b0716462c14029818f0e6208e457d8b3903ca0c2433e87c50f8628e41d482cf058e1dfc41c8a490fc2220431b863118c2042c62e85bf07721bd41e5815b1c0508e60898a43168a1b1c27184e5172e2c140c78b07164603945c587310756041c183832f04721da40e881dd15a619445ab85cb07b616a42d584d705861a4c0e7867900de1d9c6e944d78e62063c59180531a7a135c3f087a50fea091c2eb84188ed3014c35183090cfa1f143e18a3905860b243bf87490fc22b4c08582450772194407c821506f61a6c18c84890d76222a11cc5b5031e014c0728b8b0e621a742f989db140608e40e8823d03ba2ac459b8add15a618bc07c8b570b960fd41fd86bb0b5216ac4358015024e036211cc731031e19f416782c9058e08e43b44b978756041c183832f16f7101c56a47698d4603a434f869d06121f143e18a390efe220408586f30dea333428f85130ed2186c21d4b458756041c1838b45063e33225a2caa70d9217b45218b7b15661cc434f86a3160e2bec58281e506121f0c52485bf07b6134429e8b4497171b1448f4b7b95662c1c55386c9148617b434f869d0d462bec0f283090f8628e452488810b7e1bd41ed8b798a1e1342591c6c513e11ed634e818f166e1ed433e44d7877e1f843fa89f100a62b7426b841894870eac0898107060e290c18f8a910ae2332436384e5132a1b1420386db13260d2c33a8d650e42350c2b582210a660e94380836114db03944844a438756044c3618107060e0cbc53686db14861b1c272840716462b5457d8b39160e1a7c35181e506121f0c52485bd0c5e1bf42a48b458d8a039448f4b39964a24cc2f7893e964b17d42f889f096471b1c36d8ce90c9a15142998abd898e17442e481c50d7616a400a844f001a317a521c1130d860eac0838307065e29b436d86c91646181c5598abd0e461c841d08b050a7628ec2b287010d1a190c32a86530b32113c4e68a4296471b0c08983ab020e0c1c1978a6d0ae22a9c36d8abd0e461c841d1856b163314cc5654b078d8a24fa582c6c514352bee3628a2095ef12cc5b04ae3831e2a5c1dc4a6d8ec229b436384070d8a289c56ac34b0cea0c4c2f54a6d8d9217f45364ad38d8a257255ec6c90db61d8433886810dfa37b42a28015001a005c22783d71b652a4654886c90c0a2a8e36289929523138c4c74a6d8d8a289a520c6db06e62a824e5cb9b176224924dcc54709a1044e36186a3022625844e58a1f16ee250c0ee8a7513721f0c51587491492265c18e89c5059229b42f68a410d9129b634f8cbf049228940298b4913e926e636189cb143e044c4b086a314ea1f0c52489b90e8a1a7c51d84e30a7618bc36485ed183e30ec51249cb8d86272c526cb771285272e36189cb1456044c4b086a314ea28e44cb87e1063a027c4e249cb8d862ddc36189b90d461b0c0898961128629d43e18a490e8a1a7c5268a250ec227d42fa8deb13961bf2285c50b138929363618ce9139715246ed41138d862ddc08949a383fe169c53641138d86044c285c31d132d044e3618943020e0c1c19789c50226293436187451456282c4f188db0d3a287c398818f01da285c2858a2503ca272c68b867d0fbe1de416382cf0ec20ee43b689f502b63802285c6c301da285c30386b50d6e1acc36186c909ca101c3628a290bd217943288227062e19bc2e585c904120fd442f82870a160362089c6c3020e0c1c1978943134628ac0898dda94bf1cc45bc41138d8627140898a4d934a1b0c5598a4189c626e60768a1682271b0c4d286c3143e03b450b87311a4a26e422e89cb144a169c2fc8113062237424dcc6c3143e03b450b8d2513ea014c0c7873111ba282c4f188db0d3a0cc417d8879014626e4089c5a70bf22aec35f84c50ca22c3a04ac0950225050604a8140946302546da426d812a09b21b2c09506c90b7e04a82de860b02541824203812a080a516c0951645283604a8d669413025468042d5812a0b52006c0950019005604a8014939302544e44017812a005a502c09515a5280604a8b9693fb02545834395812a0e5216bc09505ad27e604a8bd093d3025459249e1812a29024e8c09515ed21e604a88788143)))) (q (q (q (ReplayFast.packedGroup 6 0x1f7c38086ff17b2339432589469613169c65e85e900160704584465b8cb6304a3bac963132622ac4c18989130e02bc2028187132a388c22e8e3706c228244c840ad815a1dd2725c95b07c22542724c38112fd391e6d980310999342e685875e9c8b04fc4314e4385d60bb407a4e418da638a231fcc590c7d374639789071ba225ea71fc00d07f938ae2938065110e2ca2714c2e91c7d266e35486a5133538065bf85dc9a631efc2028d308f3719543cd4dd786be251258ec3b90fba1f7c5478a35163a0c22521c5331485370e0ad84dc8a13142425c4d8b8e5e362c091c88700cb1f9c3e3812280471ebc51a87b3059207746f18a7507063094175806504c100060ee82c90e5e372c0c8875f0f5a00044438d4715ca1822000c0010f72008a1d6c72f075934fe6108964875b0e041d64bcd8e5e28545e688871b152f363e387e713ee231c4e7812382f2037e06f812282f332640bc83b91c520efa3e7c59d0be232fa3cdc54906e62774381478b880a124a011c02304c118263978e2519321b3459486f30a3e144c21d8ab50322372a273c60909cd1dd605885808dab0b240ee8a7504920bac17680371bad148624089188a2b0bec71543ad85d21f9c3e387cf075a0ee20c3c72f184222543f387c7088a32647128bcd148d04de7008444823b1cdc3cd821a81ff2a3c1098b851c8227ca033c1890aae10143978067112a224c3f3880510720ee471284e109b2061c69f40678312155c202872f0a2a13845c384d91b861a9c2588385070630cc07f86650ee21dd43c188250ec604742908067090e04dc3c5883c8a2b06242ab872f104e084c3f388310772389428a8187090e0e0c55a86d50cca30ca720c4051b851e661eb879895af16741f08ad70b7d38fe6888a469c7b0dcc56686550dba1b7c382854b189938ee1af8acc9c7325cc4bb8e3787c208d22bec6cd0aae1cbc5948a95115e22140bf819110722ad4245857c98271b846094a8188ba308454084449c6b2b344824de385920edc3ee87df151e28d458e8a74856b0ad46f14193876e0ee416781929a7f12c469f8c249c670f341e7855709b102a605481929c5b152c1434e2b9c5a38aa718c91f080a244a02cc039007a138201fc03f00b12eae007812517560282717c65317e538b618c81c7068d38ae18c8347056a08b26c6c1891b19372e16483be992f0dcc550425f8f9229e419a83390b3e0df464b825e830f061c6e54e29859e30920bcc179030a1cfa091cdfd0245389e53a8c0f9a8e0bac1768c0e9c4b0e1466f4e238aae343a710ca8f04260f346e1412382460c22485cc21121538562348e1499b314cc2a284c319b21afc227800d002e00541ec4bb7984226b21d6ca47076e078c1d6451187c221040f285bf176e167c2d08510976f0f844208815176d38760bf857e9c2b35c432683fd00622d92702c7810b8537460c48dd085471ffc64c8a5105450ab615687ff0e21380e44a888d0f8e21046ba4e019586291a6f7c031041937ae6328dd395023082077c1890e5e0b241df87dd0fbe1f940778a8f146a20e453a8581163a253c2478c249ba31b346c64c67896626ca067c2c90f7a1f7453a83b7019e0bac0798c669b9f07742fa8cbb997618e43568bb29b6b07746da4dbf8d9a1cbc28e86f5110e1f1c43d8a8f0612033c17580f30e6e1cec3af8c250ab62e121d6c0e1075936d65238ac318c53666523845c9b0f14d42a38bf299b31b7466c47c18b5e1f026c1c6c313e9360605b86c312f9015620c80ab00a935ae2a28d1f801a005c68f4d678172050a6abc6e30dca005a49bc44f126d291652286f282271b9c66e40b7816e0cac0898d01863a239a5bdc6c3145502de5bd80b71a01347e00a88729a03044c19688e696f702dc5bd8d00992b003400a801710c9304e1af86fe96f72a8c6098b7b192a180c5514c959546068c66b4c13880e335a5bdc11311cd2dbe36d872296db152426840c58d220314349441f972219346b88407083e17fa3e0c2270bd102de18f80b68d472b0c1da40b782261a8c68080b70bfa2d3c5bd40b7816e1f02516c5510e4d1f0608986a38642179e36288fc816f17f408980b7064223aa05bcd01060e179c05b81130d3a1a8c364832115aa23e447f8bbb080e108c39883090f8217fa2f3c675192a169c5c88abb0bce101c2108c1306262db42e686510c821c8c10686e500190eb60bf83ac80b3016405040b7860e1b6c33a8b2715aa35945b7872107360e8420380a10ad628b406080b709fa141c16e870102860dd2680cd0112e12bf61db8afd0481340608983211a01329e6bf8ca69a031b0c4804ce58a6e152c60d4cc98a8a3132661c39b05f60c6265bc4bb0902120a64ec1450292059405a81b099130d841a44c738a8a14cc1434c4d802a003400b8018984700341064c11892615f25ffc3fb07ea113c5fdc015002e0f4a5e8c015002e003443546598a8a1964575465d87ea19742e8498b8a8e262a5d9c3a9061117fe33a85ff0d212ebe07c810a968b1b9c5a24b97802e20ea5a2c2fb0d7d2c8e31781d10b9d2c1e3218c7295f719e40504ae381da2852550c74515412b4e50785431231269636189a48473056c085411381da044c18f8238952324644ab83731599044e0768113047308e44c6488b838208aa089c88b04722b8c07681128f6b1b6c39041138f6a) (ReplayFast.packedGroup 6 0x49464e8dc901b201e435a84b7075902be38383ab097601b40578e6f9caa25d2735c31f124d2ede41c8c5c90fb194430385d1167e0a6c01783fc815f1c1c1d584bb015e21f23ddc45d070229a43ee8a8f176d02be38383ab097602bc28e872f1cd61eec4194af98d9a1a6434d86630c5e2be4389490b8c0e264243ec06d121621f4736c31b132902be48582df015d21f616f88e51cda25ec28e86cd0e5e21f2736c97b1cd7155c66a4af995f21bc23a0c2170e8134fe15c8a649217242c69f8e558636263a485cd3f1caa39ac073837106b611741c0818f0e5e0ee43ee8a8f121539ae72a8d3f1cd3039c733c31b00c739a436f86dd00c6399a734c5111211399e4848ce50e09398e16489e49a7f01b469f89271c2f0c7c4b1467f857219fa69fce5500da25d470b8c2f0e5e0d846ec845d07022f643ee8a8f1a7d385e72a806d185e01b46dfce171b7d395616f806d1809346e18d88e68dab1b545eb854b1a35394e0288248982303b44dd4be18dd604a4224834890231d0c5f08811182101b616f806d179b26ec581c0ed11d5197e32f8bf0950307a448647538ea62042448c31f130107a63708b0280db0b7c4488a8111ee283c50a81e9131a394c72a81d1131a0e0422e837b142a08c45e6806d03ba246450889570c0e0d743288b650b961acc3b380410a29394e47b8a0f142a07a44c68e531cab0c7c49c47299a8e1ca2729ca150d9a1cbc4fb89cf118e2f3403685550f7a28e454787e11102109c304861718651556366818f0e5e35743ac8c2501d23244167804d0fba1f7c3f18b37151e2974594899d0a3e351c30b806b0e2215cc05941e98d9a1cbc4fb89cf118e29a444e87dd0fbe15545478a3514ba1c4c2138b290c2e116c40388011aba394c0ec81e901b61d02729ce430876076c0f680db03dd390e0f281dd087538ee18f893a9c3b181c32885cb0d661d9a70ac5271ca51d9e43c82dd0ecd2a0644880ed05be23e4057c0af11fd224616f889111ee283c0c7872f1502397c708c0e51231378e49c8ce7863e2632652cc3b1c2a35c2448c2df112203b447c4c93863e263a640ce11123522460768890926f1b8428886e105f6156c64481291ada382c5ee455b8dc2156c04a82fb1786322409489369123224416f8c8106e6363c46f4c8191220b7c6c788df159a1954382854b17ad2de62a585371a3d224616f88e31b1e237c448836111d21cbc6da898a93930c7c473489185be238c44888e91cb223ec0f5813c9317239c18f88e091230b7c60586e10dab35b438086ff0a6e1b523ffc5a90b951b563218d1e8ab7152c32f870289cf2eac0a5807510e50fce4e780ed11d90b7e16f8b4c877b182c2e885cb07e632021c6c2cf07190e4e539863919cd0e361638c92822318142d7811086cb29cc5338ae4867f076439b42df865a000210fc55b1c39061e0c883bd0162160a09eca4711123082088c21f0bd100061908001131d04164498891100a1fdc2f9840519490006000802b86422602000c321125200041908e5480470b7c1ae86bd0d6a12cc25a8c1307ae262c03a800d04d20d341b2833f052218bc0188b790de100060118321000222ac4c18989132a362c484400180460e3439784bb030e0c84083813307260dec1c08385070639244c189950d9a155c015894700021f743ef87e1151e28d452e87a51b821b546a386f50de62b9428f85130c5e26443ff84e70be6261a015c8ad06ba0b7c60984cb099a387c4e4826907a60d140158105027a0442609c2df06ba1af435a84b3096a0f5c1a3898b04d20032000c989130622ac39789470002372c51c81911102381c6a3860887270e34011818706421cbc45589831312265436683930aae22544468de30fce29741db8e2519321bd437982cf0a1e147c2898e070996134421d8991096618545ff40019312260c455894714ea00047214023864224a419080231ca91e6e1a38e630699008e1c6818706421e6c7248c131212155c3978e490312399c3ef8a350dc20e044c489831156037c0118e3a9ccf1b846e58e3b9c76251a3cdc5570e5e378c4a38e6108ba37ac3cd89089ccb22945234deb8e5e37aa1c6c321071a2602583c3610dc22c1c380438d86420e344944e57902613021c6c38d0642395a731c16d025d39863708e3a9cbf0d843708701032a1bfc29b8643113139766ec8945159a385e70b8bf49c472acc4bc4dd986e20dcc4a24b09880e2c226dfcd6d0e021bfc29b864317e50eb618181251bb200521c6c321131a24242ab8321075a0e346098e48875b1cbc1d689950a3a2e8444687bb94ba2ca21d6c3ad1ca90e3672a89950a3a1b341c183851312260c455872f0dea2a544408191102e1d7c6df81d503c60e321d6c989130622ac3978de3128e0dcc1d68e2308b90eb639786d90e2a0eb444a42d1811a1eec1684e5b840a0c320c3c4e9030d33262998cc89cb3181c5044187830e0c844848e57931a03c472ac32712c5394e5318b28830f13a40c34e5182420512727c02f07fd393622d84f519412c1e37f8537160d2c262fc8b089c471b845664e178a9631aa0c3c321030e263a708ce3d12b11dd60e885be830f0c8427781a3064e1b1c4c08929131a1dd40c38e49015e2654609c3611c2d14467088700830f2c2439789631156260c4c48987132202bc0c385f5132a117428883610dc2)) (q (ReplayFast.packedGroup 6 0x1ef43e2884b0ff2331214ec0a51cda25ea0dec0a506422652052c1bd01da02920c9c4431a6d0296052812592520c8447040a5824a02920aac1071cf104965a780ae821f102424e84eb0c1e10a4217810f1b262e7c65c40a5837a03b405281bc819f1b3446086f50d5a220442185be814b029453d88f0814b101c366872d015e12ec05284a9019e17f458486c909da0a72067c0af019e04944c8415188f611fc23e8a88824b181c68488e6819f1b3439681e516720f846a98e030c6e18c462b84a91326260c2028e3709be1dc426c40a58d9a1cb405785710642225c47688f31c5612a446f80cf0bfa1f0414e85a70bca17a433186770cde010c18b89cd014a1c4c44a88930fce20141dc8c9902aa064c0a884dc814b0c8439688f3112e23b471588df0ae20dec1c0845d05f60294471835d14e2386c1048d1f1bf621ca054c125028d02961c283830e5a38ac16481dd014a0a9c3ef87a31b9602a457e42a7895628d452e8b950a4a389a14ec8f311da225c5dd88fb0bea0f846a984ab01e6038431b8631194220042df894f1bb9033e39688f3112e23b471588df0d9a02bc2b888fd0be6101414e85b5019e3a045908b290a4a145c153843b0cca168c6288712854f303c5f540cf8c0e23f447988ed112e02bc383837b0702117417d80cf11c60d743288bc11c3634d424c8d1e819f17cc16481dd054e209c10987ab1ca6033a153c37b080a17cc2548e7109be1c3c07c8319042a377c2ee40a583ba0b241c283830d9a1cb41ed83e307ba17243178427159e221c36b87e7014a372a14ec4050be612a447988ed0e5a2eec47d8ad707c238dc2928d531ce2137c3188770837b06f4493820f863624a20dec0af169e3a0c0de820f020e0eac19785fd080e1f04107896d0d9a1cb405784bb0d920a742d385e50bd2198c1538713112a22343f38a5d17b20edc5908945058618bc538869b15ea082470242a78bfa0c5c1888215114e25bc073890712d20e0422e82a7128a0d7473e42a780a61b34396827705920a9c1ed82ef01f60bc44438b210c5e37bc5b242f185921f9c3d58c9115fa30940ef81d30e750bbe39684ab05920e0c0298add1cee03740758c830e76074c12087a314ba2e546a385251aa10a9e2d38af50b9a18bc0e886f31702090214ec4a9080e229c4b7896d01ce241c4b485fd0ba61b3439680af12ee17d41f08a7d0956251414e84d512ca0eec3e48a8f17421c4c2b086630bca166c29382f105de03ac39d87390f5e0cdc1538c7e89ab1cb42fa83e114fa2514073890700a61e4426a87e702120ee226ac7fb112a106426a8ba08f230d7439680af0f221f7c3f08b950ef6143c08581771cf51e461ae872d076e0ee416181771cf6143c2c78af88a4f1b34396878d10ce1e443ef888d0a4a22041db8ca70e250a76454837b0702117417d835d1786386c5f986570932150434d89f90242065c0a2420f8bfa02bc18d8b4f041d08ae4e88946841f12ec5848991041e17d44c3420f89762c240578e850a4e083c2038987128e0db439683e10956014c70a86cd015e262445589830952274422e83bb151e2e8438985610cc617ac2f282150396166c35d822b1bea29e414e87e70f560bc41778c91048a1cfc0f3873a93a322b41b682f517261bac0948531028a06944e845278e5a1b34293420f8e5a0b2410789909d0b1b34396837b1c9226444c3852705ea0d642fa83e101ce386c53e8b92837b3a0c08380af037a39e62758409017506f674181bd1cf2258c3038e851326039c25d8909130e181c39680531b921f9c5ec83b7128e0b0c103836d10f93a163968383070a39244c989891156260c4c385f300a603546e48775128d39e618d896d0c0e02bc18d8979080a014c2f986cd0e5a039c4838dc90fce39e45ec83b7128a0b0c328869b0d261224331841b17fa1c4a73cc607063625bc45389690e0e0dec1c08383070a117417d8775128a19441ae8bc31a6a386c24c8bf28eeb0b243ba4dc98ff621544438cc50c5e2c823bac7e70f5632440db8bad0ebd06f674181bd0eea258a655c20516cd2e4e4848359128e02545b3820510e239e46e4807907591dd64c88b39130e264c39683e114fa014c25486cd080a26244c189471c6e10643ba8b930fe21fec3f9845d151e1f9c0758cab1b523a123bac98707c21674202841916ce1dd43f941bd9d060c6c4b681bd12f10eee029872d0fba1fc443d8c9118b6326420e8b291afe0eea0dec97707c2014c2f8859d12de25a4366872d097612a42028e3908322e4c3f887fb10962a3c53c87e701d61efc6d481bd1d0b32446664e839d06258c741832711cd149e4c8898712120f842934e8386360c844724c8382f6320a63ec1b718f93a0643d8887151e1f9c0aa8ba09cff2d9c4924e7d91520bec1148313139a386c5e18bf30a8239ee04a814b028a01d4092886c9c33014c1234c799b0a386463c4e798a6215041d6c3ad0dd200520aacc99077205540c94e778316013c56e4e158302385273ac00d0a82052a08fcaed08010366080811f01b139ce29f86fc8a4f12a42934e0589320ff23b8c5610aba20943b88d4094fb2b9431c81e11c09149e2938cb114f91dd642087749ce312a421e492b8a2e1bd2100c92b06b2240a0fdc59d0be2307a0f9ce7103f607cc10088509ce3249410281f710b132760c5875e896f) (ReplayFast.packedGroup 6 0x30540338707075601ec0118ab303230c844c9412383ca1b3439680b700ca221c44a8427133e1c4c31b8d7f0545008e60a8067030e0c84494859d0d9a1cb45d581e500ce04d405b870707560b7c1908c1500f6251c09184cb094e2c6c22e80230ec2261a011c4a7115a22ac4c180b713120794366872d0e0e0eac16f8571032215f40118908824722ac4c189890d9a1cb4287853d0dea048c48441919c920dec45688ab130626240f284a7182615f448440239d02008a0c3c32112c504d60338135016e0294190898c826b3054077cb9f12e501ee2768d8105bd019e60a898b11ca03bc03d88ff154e2acc1188bbb030e23e439780b7014a23dc47988ed112e23f409a854911be062409b876100ce23c209ac0b7014a04d447b4187954e02dc05288f70a762b9c09ac8fb04622eec5eb88f311da225c26586b50dfa18bc61c862d109223a43f387c70f7223d41af88df11c6037c16482cb04fe309409a83b480f703bc11888e507560cbc03d81870c0623c20c3cabb036602dc052819111ed01ee0d980b7014a23dc03d8187168e23c20c3c0b7014a23dc0d9807b0b6a23f447c81870be6103439686ed016e23cc47688970aae348407f86650fba21ec304418791f223cc476889709b901ee47e889711da23cc47c8d8b11be1b34396823111f62eec2f88bab11c60644255807b0a1e151c29a88c10dea347c542887b110e221430a8637151e1f9c41c8187043e36a4408407b80f6245c70144ab87560dec1c088e905f61dcc5b141b3954e02dc05288f703661b34396823111e623b444b88fb177639e44788ab31b9e23f4471859d0996129c35a84b5163623a42be88df06ba02545798873000e2734255457d8bea1b3439680b700ca212444387930b7a0a244cf8d7f0c6e31a20d9c6cd0e5a23cc47688970a1e14f437a812311bd03be4728231016e029447b83ab09c6139447c88f10e5e0cbc36381b311fe03bc4e88c2111be22543f38c6311c60dcc36a40ef8aae02dc47988ed112e23a417d86e111ea237c03388fd19b21c041af80ef11c506ce05b80a511ee138c47c85570e5e23cc4768897036602dc05288f709c6139447881910b6a23e444b88ed11e6362c46f86cd0e5e101c1bd838111d2137447e85a70bca198c6198895111a1f9c52e86f30c1218bc31a8af511c60fd45b144dd87061cbc2f984051a421374332851f0af9064647c889711da23cc6c588df0d9a155c3978231016e0eac47d8bbb1b9e04f447188e905f61dcc0c88b6385f60d745e18e1b1a3d1dce04a835d0cae151c03c84b70292052c439812107ee33b40d844dd8e5e101469088af0cca354409f8b63116106ce5c2889511261f9c3e388051162268c64c873f0ee6350426e86af096237f4184419186f62e1458e8895111a06440bf87e714ba06ca60ac3271a352f5e38087050d6a2f5c23584c8981f12dc2a3853507592f062f8859d0b7e1e0437a4bab8be2356201ec03d0076176a5cfc0a50e0e360405287070f970c6c4b845bb8c6e16ea315c62b039a15ba284c1770f95035e06b8508972f003400b8c5e845708ac4c74b9386c20d7c4824729858a1ca25c0c72b1c0d2d263988d1696431cbc64d422b84562422255c09509552c6e05b8e40890b1b14242457d8d8615f2408cc8b102112ae1ae84aa915f144c457426386ba098a588c1eb19752bf605b8e2882fb03f40be493786c224da082c6c502092be63628d3095c71cc46c64ad786ba2eaa242c5ef09092b3e04a8de68ab70d842ad421f8e5e087a53ec73118c9278647a8e5e93a30e046f549a38e5e389206cc2ff01b120ae3628e708f7f0bec58847af8d8a1efa1d6c35d07591e463708c888f1f17dc4d1477186da103a3a5c53b19911c5e32a8df28c7719343c7426b85ee09aa204c28f081118962368e4e8c470bcc60a44e786b6375a149c185077d098e1498b3f04c609a422789cc8957394427342f1863e0a2a14ec3710531083e311856e824b0c7c4ca40a5814a03b409240a5841e0294145c32512c5083e18f80a4824b029419689c8821f05ec64e40af85e20a2a052c0a5015e043c0768926821f029410740af824a029605780a5169202bc05284eb0976043c73c40a5814a03b414e40a5815e029438384bb09560a2c38384bb05e112ae14e84ab0b8729544b64527802a00345cb44ab814a12ac4bb80af0a4e117445389690b86397461745c387021b641f085f500a602bc2b882c903c227943d087a30f521e9442087f90fc2170c20e83b518a62eb431d818b10161252293c1bd185d135618d8990895739a41b883e381ce0eee18d8908866f14fc415431786f6392437082f51b420d1c38086ff032a140c3128c1a853b02bc052870709763a0c183828b053a13b41908ab3130e264c2f9899103ca0f842ce85bf10921f1c52380f108ba06f4484429d89761c1c05780a51d060c1c145829d11e10a2e72c86070c9a278420385cb0b9200c41fe8443093234dc34d8b0905161f04106429d91e623b444b80af014a12ec47d8bbb0bea0f847018b1b053a1ef43e287c30e961d245248d6f0b7e166c355859d11fa2acc2fe828f01c2130407985e90bca393410a8663097a090c1d78716853b291c6c7829d08b90bc6303864d063627845848d4d0b950bbe1b98704853b237c0dec54303d1029614e80a5037a23fc25d8ae2854f))) (q (q (ReplayFast.packedGroup 6 0x1a3e1e683cb122e276a294c72d0bea0794029818f16d60b3c1c183850f7202dc29488d3156a16862aa8631075114a62ab888f0d850f462aa8a671701098e46589d313f6204450d425f82f20794366872d0046014425d87070ae2138c12f88bf13ce271c10e8b2513e22c442ce878112a218dc072891309ee14f458d84cb08ba1ad4259835d0a51097e0288179043a008c39681e501ca1b346e787b909c615c405b84bb113614f4364826308ba0ba409b82a3148e23040bd818b0d560f442cf85a10b3a1ef40a8880311a613e412f42638a7a12ec2b8872d0d9a08c418387071556129c35a84b302a2243c1ae80950f7e2bcc2b685930b222734346868f000e0844131490f8e5a1b346e7894d114620444ae489b9136243c48a8811123d05e60bc89a913292a1e1648b6a93532a4c0bcc17909aa25da4cfc21d14411b0e0298557031e1b0c366872d0be2101469086650cd220dc245848f1042354455a80fd164120865c38513104120de2c08837083514a63df8af310f208ce2b689cd14b505e611981790a51262e10e89788ee71c1c4b885c38b5a263a294c28b1251137618f8932846705e411943a7863e24fa119c31b1cd505e62e18179004601441198707080e25c429485b913060e9c0e881e112c6263c4a3855716ce392444e43a780a617d43838971132617f426e82310d9a1cb44c488ab131e24240c787930aae2dac4a3889d152a0b1c167826b070a147c2898b81197a2ad4440859b0c620e9a2dcc21d132514a64c9821d131e08d63668772846705e40288233046a008c3618407063622a4483897909ba07440f089450bfa2cc410e8d8712ea155c44e837b0702117417d835d1c362fcc32b807916e21d9c1a1814889bb25bc45386c30bea014c366872d043a25d40c7855716d6227454a82c7059e0e1428f85131702354444086310b3e0e9a11ac31b12d108ce099831b12f208744ba85571ba108762718ab282f3014410e898700461cb43668bab1312260c0bc8963115622b44a389090c2a0db4135898f09c62aac56384b5040a0f5a0bcc1790d821b3439688ab046905e64c48983115605e210eca870046014410e872d0be21b04119845510ae10142ab889d111e262c26e423380a61b0439685f10b3a1b3425d857109c60c6c453896912de101411a89070a7a08cc37986f50b7218dc20c85290fe108ce20285f1110208cc3fa81771952106a11ac40503ae079c0c082330de635fc4cf85b90c6e200466982350e7603ec26f423390f6221c42587e704661eba10ec21d13522a1e18d896c9353014c39686cd0be21b0422a840510ae063c2ab8d21115e2dac44e8a950cca147c44782cf1aa2262e1e58917846a38ca447c03900762be242bc31b12e9185636084dd0b5b155c44e445588fe34844fd421d89c60c6c4b6805312de25a445385710be2167439684bb0e0e10140bc89070a7a087422a85290fe221ec20d8d7f0912200c2cc859109e6065c2b645298d82084c42585190bb21994401445587be18dc22a89a88a3313d425784d8843b10142f8859d0d821b343968bc116520f6c1ef887b110e13241098a8f0fce129c6d48c9109b2157410e4179880a014c2f8859d0e5a06045b582c7059e05e428c8529043a1ddc3d080e30216091410fc21719990876360872d10962a3c2ec8665177235445d041798302014c366872d17822ca41f2887b110e212c3f3874d0f5e05e40858217186d01462be80b7014a285402880b7014a24e405b8123814a339a028c0b7014a28440f289eb0bea008c02989cf13ee231c4478a130bfa033c10e80510245087639687b903ca1b346e78957139e27dc05b8707075601b42b88023043a18542d6880308ba13e41c08bd2843b02dc38383ab00da15c44fb89cf0e5a07942fa87b909ee1b346e78957043a354c701862f0c62200c27984f51132087c388421d9232143c4e789f7118e15c41ed83e5043a215c279889890af200c295859f10ae20a210ec4990cae31ea067c5f503ca1cb446080cf16520bac17683e5110e00143f387ab0f3e326410e488f816e029446389f7139e27ac5088707075601b42b8881090af02dc6ae894f1a21204639681e50bea1ee407284f70f0218c405b84051022200c27a84d9104e2a1c3f387c7111e32446ae8c25174120462fa81e5019e02dc4608b2905d60bb443d8dc50426157426c4781884e1e0461c44f78d5e2ecc460863109ee200a3dcc5f507be18dc6a947938c7232ba3b9c55715c51b5631c8d7c8afb1c1c2be87cb1b0115f605284ab92e60b2e18d898c852716a4707411d859e0a4a06fc5ef02390196366872d016e01944438895084e1bd44cf871308b6185c40080df14721f845ec843a830b00c41e940518bea0e0c1c2872d00ca146429488871afe215c4cf8ab500a206145b5421f893232ca033c6d915f9008e60a806700461c1c1d5807b154d04d654687128047019c0d98067065a3054033802306420eac383807b1566264a011c023182a019c09a81870642087c49442a395fa129c265421f875602dc38382df00f607942ce8995043e14ec22e84cb0db2129c57e427f8ca6383210fc9950dc214ec51d84cb0ca6190c2598c1a8047019c1968022823b0ba42ce80b710f622043e4884b151e29e442183330f5e36a4258828903760472011c067004606ce19089908047) (ReplayFast.packedGroup 6 0x1c1c4d280df0b5a215a06fc707134a13dc3968857031e0c6c453896912da249c4bc80530be6155c2028d21104220dc332848b01bd08ce18d890682f307fc5384147806202a6554803880631c1c1d580310afa019605b806c806300e4011803108ba15f405b80a513d6378c05b80a5139e27dc46383810d9a1cb46da89570ca2102430380651426169c5b285e503a2198c5fb8a4680cb014c3968dc9054e1f9c5238c991922316c0748446806315f405b80a519ce02dc052857112720194018898c80cb02dc05289cf13ee231c366872d0b6a019448c80a9110e22546918426815302dc05289cf13ee231c39687e70f8e2f6464c83b9076e255c64182c306ba35740e8887c806302dc05289eb1272014c4e789f7118e0c1c366872d0812181c0728919011a221c6e484270dea284c317850f0b4e1f045b28af50bd200c41fe80430452083421f8079139a0d74054408d8e5a1f9c3e38c91184a019e1428d5c80a325c4052898c807300e40288125128101460bc8039144627cc011805103ca019c50e818f0e5e04dc22e8995143a155c51181e50e5e063c58e805314460794072872f031e17d4183837b05f6248411888d909762dac164895f012a0d745e18e1b090631e438b8079028d019e271802300a608c4183810707560394490853d011a08cc033832e8467138c0f2845d0db2087451381518b3a0a8a033c53d11b2019c1ae8399072e2734050806f029502362fa81e512be0b244f287a3146a210418486ad181a134201cc039011a264418f893c819f34f439480ad815a0b42046c03902f2014401180cf02a2261c1e880b709ee1b3439683850706260c455898f031e155c54a851f0a2602340f681db0979023625b82330119115632b869a874f31543de415189c6306449440cf807205e406784dd004605440f681db074e008c05b84f708aa13d227bc6cd0e5a315c4fd8893031e2eda27ac383070a1b3439680b71c76063c2ab8059152a147c28984bd897a35fc3188885166e20e40568d5a897b200406d873a82a3008c0a883a7879e38ea0a8c0230e5a1b340a88455074d054605b8c5702a222543578d48874f02dc1d38e3b031e155c02c808d096f062c366872d1692155c2478ade874f0e9c4658557111d0e9e71d82338bde1014366872d016e063c5a485571a4222bc41984870b02199406fc48f1aa1033e01c817900a2137439680b7046612dc12f859d080a17bc1d3802303da076c12f84050b3a115406781eb0ae21b3439680b70976039425e845d05d2037c21386f51afe18dc66988030f1a207c28c44bd89c60c7c4508925114a019c29e8399072e27344ec80a0896f07ac01184e306f60e0422e831f1142249403380e5114908ce27186cd0e5a008c383825f0b3a17bc36a80e50466117417482a30a1e2302119c4e3063e228449289030a7a019c5558399072e12cc11980a088ab0c7c49743a788fe11f46c485d884bf08741d3408d87060e14366872d016e30940468d5d10c21ef451c8a8f1102109c6bf86370cd62ee438840cf863e227a01cc17900a2008c01c89910976261c12f80cf07a3263c1e7c0b70b59033e02981e501ca260c39687b9016e262422a88ab131e174c2aa80cf0a260f3a12fc9830ae2262425d88ab102216e201cc1790d9a1cb401180b700a200e446789d713fe27bc12f8a19031e362c30a8557113a2a541c283830a3e144c1e7855503c607546ad88b1091e2a5a1e7c5570d9a1cb405b87bd14722a3c44082ad98660ab430b842684bf27bc01189ff13ae233c271825f00ca247429e83d1133e014c39680b70be610141e7848d8d9a1cb420285f303aa078c02980b707722cf43ee87df0fc203f45478a5d0fea1c4c38a8da91ab6109c20d86650aba123472143d193ae233c4ff8065123a14f427189ef133e014c4ff89d7119e1cb405b85f3080a0a6c1e7c1770b2616642a8848917422ff420d429b8d9a1cb41dc8b1d1bfe2dac3ef85610cd20b3c6b0425f89c6008c468823106f60e041c1845d04be272c033826381ca247212fc4e300a623444ff89d7119e1cb4072891d00ce256c164825f0bda1b2212fcb6b0492320c6af87a280cf304c5554039880e05e4366872d004602dc02881e504be00e44f389c7117a27b45a485571b161f7c44e8c911932268c1e8403983ca1b343968023016e014c1e78067031e29a444e8b3d0fba1f7c23e80391c422d22033c3cf0046014c0f280e50bea1cb43dc86cd0976041c46589d313f6098c40884f7019e17f43e0829b08ba019c523859b0b3e1ef440184f509790a6e48d88cb13a6033c287872d0d9a373c4ac88cd0bea1ee41d582fb05360d7425b8399072e006405080750146052c0bb81e50e5a0ee45b58b1d0fbe0b1c5dc8a5d1afd0f3e011805303ca03942fa872d0f721b3405b84bb06f60e041c2838308ba11542e9829b031e2dac1678557152a144c2d080590a5202341e683cf087221843358a8880b3318460b80588b4311e423d88368a53079439680b70b42354214dc2fb0bea1cb43668dcf03ca08c418388cb13a623344ac891b019e2f0c1ae80950a1e386c62680790cae051e0a38211006214a423a86b5093621e20a3c65700f20d743b3829b16e20d0c161814702ee2daa294c2110062133a22ac0e50bea1b3439680b704c6063c2ab8a950a261a3c29484551405)) (q (ReplayFast.packedGroup 6 0xc601180270702117408383ab024a0cbc01881250e0e360409a86e105f6181c553864d1876196c2a28533098e130c2e885c901ee07146114135814a1c1c1d58973015e01b2031cd39192500c61bd8031026a041c0d6813306c208d403141ad80620c9470b831f14d904d638383250247360409140318dc2041c38383ab037a1cbc38480a5006227ac4f688f509c614ec51d86c909961a3425981ad0b2202442b64031837a1cbc3848125051a02941d8870d0dc204d447a829901ca242417d8030853324ec271853b1476132c329864315ed00c602c80e5123a245448d8031043a247a09ac707075604d2146c0a512c6249c4bb896f114e25cc4ba82fb0062262a0dec37b024a06f414689370dc203945c98e34846b156c11a428d8dc225142738acc837b049437081bd132224a44c389630bea014c06580e5031e24244c78361053106f613b8707024a3604052837b020e06f44b689eb046a0a160728912837b041c1bd8277024a1c1c6c08147046a06f40c7823317360a14145c0e512050a1602982c901ca2dac2fa891c8467249c4bb85f500a6032a0dec10706f609dc09287071b02051c11a8233037a286449d85f500a63074065423585f61b842a483610f221c0c1a3816b1792336c18c41bd824a1c1c6c081470dc2138c29d81bd14761b242f680e5123a240c02980cb02ee2f7a119c92712ee25d42fa8053019606f40c08906828f029438383ab12e604d6072806d037a2462092c31b06b60c5a056c2f50159044628980ff8c7a18d440340f78dd22612065c1e1150d02b61ac830c81530f7c31b8419196a1bca018c383070a0dec20280530bea00c43bb87a10fe2106420d83df00720b3c0c58c4680731d74404849480630dec202859d0426212c3d785d9042a1c3c1468318804f009c09280271282008c0138031143a00e43dd870716f6029450a8a1d0152289c4ca85a70bf22aec17d80ad15ea033c31d40ad87ea13146c286be8153155c3838b7b13e6014c397818f11ae277c50384050be620dc69089950912122c24786630cca181c17d80a901fe353a054c18f06f635442798b870c76209c34a874d0f560b0c6234031804e00c40548a1480631c1c5bd80a4804f00e40118031028e009c056845d063e0a12056c31f0e0e25c427b898f05160f3c0c784070c1a08c425d86cd0e5a16d41c28383130e260c4558557046a2a54484850f040602b44c985a702221794438866f096a0c0c14d8dac815b1cb4366818f0aae2a54289851f080a0ab433280ad1865023632785c8804f051c0188039004602340138abb0ee61c1c4b884f70e5a0e141c18929130e260c455898f1326014c0c780ca804f12ec55d80270636249c07b8134820b2ffc067c6eb1505009e25d802701ee033a013c707134a1b3442b84f704660c6c2ab8d9712d225b44bc889300a610142f981050ff22c8420c813f0432085c0138ccc84670e0c1c28857031e1c1c4d2872d09ee155c02c831b12d225b44bc8053019502360a380310072008c046845d04660a1638389710702170a119c381046604d462742338702101c366872d046617e42d385e50cc60f4405b84f70e2622543f387c714d232641dc8a471196274c1428c8287a30e0442b83979ba629a2119c3810e0e26942d68381019e215a046c4070e0e02344b884f7072e0f4449480cf131e08cc4c343978bf2169c2f28d2d197a172c2e68ab106020e5a1e8c08d0ee61c1c4b884f7080e1cb41c283831252258c4c389831156263c17a8053031e032c4c985f90b4e17946968b65156217341cbc62105371afc3758bfe8197155c20285f3104220dc690848b091e3462046c4070d9a1cb406580b709ee023409a80cf0bf2169c2f286630e2622543f387c714d232641dc88cb13a6019c6414135879e24ea067c3cf016e13dc366872d1196274c4f68a1b080a17cc067829b0cd2086409a429b831605ec0298c830eba202403387c514721fe444084190836109c22c8494819f17cc029848d0535023607280b709ee101c25d86cd0e5a0e141c180f70bf2169c2f28663011a227c497893b031e155c6198a95112a2234449851f0a261f9c52e8839019d023620385f90b4e17943378663016e13dc366872d072e063c2ab805918662254449808d100a38ca1cbc0b709ee1b3439688cb13a6246c0468887112a109c59487110c5e143c2a88af5098a26cc5ff40f787060e1405b84f70d9a1cb42da80f7113e24bc499893b127e063c2ab8405152a22bc28f82ad0cca1c44056c895111a224c3f38a5d107234f46a380ac855b200455a87ef009e123c2c088350fea03a41f4841681ef02dc07284f70d9a1cb42da80f7031e155c02c8a950a3e144c11989c713e202344438895084e30cc3328e430c122b0c2aa42338e5a1b340c78557152a144c28f80b700b2014c11983cd079638cc4ed88230be62f92119c557016e1b34396808d0c2a221c44a82ac81ef02dc27b872d1196274c4f68a1b011a014c2f984050ff6209c42a88870832109c59484590a32200c06fc6170b461762065c4070e0e037c2fc85a70f82179433180cb10ae0c6c6c085ac81970bec25d86cd0e5a0e5c42b818f04660c6c453896f12da249c029855718662254449874d1072042c2c080cb01f2123c612876f01ee006c586886c872f1cb442b86cd0aae30cc55c818281bf) (ReplayFast.packedGroup 6 0x21c50f812313ea0c944a1805300fa039c491407d864a250c17a835919ba0d241a38255035a217c72d807d12c106b60e680d70d7d01f603e830d144a074431c89e504fa1ecc3d14087810e0f8a0a3c6bf0a0a12e2059c507156d021e17a837b06b233740438bcb0636396c438408785ea0d6425d807e80fb082c186406b80d6063c0c0807d00d60604011808706b20eea043c37b04ee0bd425d8b5d0636242403fc6e71c363374391834709722e340e686be80d7039c043806b016606b41df87df14ba351c0a387e10ef61ecc01183bb06b201fc0ddc6e716b906b6292863d153501fe17a833106f60d1c12a81bb100e06b43ec808100fe0e1a0ddc31b130506b6630880710021d6c075806904f6074c06e873a810f01ac13b837b0046041c04340b380d609dc1bd8023020e0b24043c0b305ea021c1a4834702d62d7405781c719860556192892881670cc41928200815f2e3439140878dce2d62035c0e700d6021c15482a1054a0efc3ee87df0fca20e452e8815015e0bd403e851d0b0603ac37a80dd0df2321c22b86a50d9e2f6c0594085828e35fc55a85250c6e1be2035c0af05ea0dec01180dd01d60c940aa806b010a056c0af807d198e20f43f383bf198e20cc52e851d0df2205441e874d10622a5436586a50d9e2e541a3810b190e095411d823708b202ce0a38b15037e28f203ec31b045501ae011833100d61db418d88aa80d7008c1bd832502aa32443f087a50fbe29743ee82130fc60b3c02680eb01ba02bc17a8331070e1f4c3e887d50fae1e743ab880f105a06b428e852500fa01ac36280b318fa12442fa81bb037b0c6c4a341bb96d213520d6ca5d028e205437a86f9172a321c36784590e7901f6407814700fa1474292806b0ac6343c05983cd0e7606dc208849082ab02bc4818943022607cc73f41478da224aa09ecc3d026f34ac2e5406d8e76253c0ec8308804f003c00388728047009c01140519c161d2c38040238e0e014418f802280bb1394305805c8047008c013c761004d008e0118707035a01b2077c95d012a0eb4435405d87de10b421480bf00ba00a4665406d8e0e0eac6c0806d01dd04d62728b46824b2c6c22e4023804605540134123864a39e207bc0af120e0d744a240af86b20d5c48240a580a60712018cccd19a1009e05780f7014a00c40138023024604d422e831f026e1b644c7812514d104d625d8134826f1cbc4c7412381ee34e405240f7815e02943838122815f0c94052c031004e008c09b80f708ba101c38383ab027a360405280af037605441cb814682a3181c5598d711662131c6798bfe828f19343038aa7028e1bf43a584c71655051e35986dd0dbe064c626413d815e396418d8371131e1cbc60e86d9077204963ee8a8f044902be3838aa9015d03de09e80f7024a12ec3708c3b13c2143c14d8c1d07721f9441c814701ca2a2c48d4147951625d209ec35b1cb104de018802700461c1c0a3845d0db206f46c080a5026e24cc4b689ef13d6079409e89ed09c614ec10e815113e104de38381bd1b02029409b8939053a15c4271853b05321b7436f823516c104de0de8053026e08cc397897514320cdc07282c9190108ce119818f183a25d471e8db512b108ce11984450fba1f7c5478a3514d6308450c423392ea2744119828483771c1c0368972826f014c38381bd1b02029436c8147026e06ec271853b053e05dc0c083b30b3212241778317066f07942fa87a714d50bbe4bb8e23050a17d42028bef13c90a7e36c87071b0202940dd84e3043a014c14f82ef062f14ec271881d13ba2c645768a3b0c863252177c53b00a607940e282a30b3a27744ae865514750a7e29d83ab12ee2fd40e28dd906ea195451d86df18d608d624c8d1516e906ee0298973142227dc4e782e903ca17d453587bd0f8a1f0c3e4877f0e920ccc1248245053e0b3c1d981bb01d2333408541378ae21c1c0de8d81014a1b640a3813709c614ec11a81770302164c2a88715112a1f9c3e38c63050a3994535895b18da0bba142ce5d120d08d636c8285077104de376810712e6284407281e515a6142409b41bd94aa06f411a429d872e24ea11ac23502660dc47334235863624244e8898e837b06f42b8831b09c614ec11a829d062e277414c431780a624240c082ad932207144a3429d86de2f8a142c53b09c61f7454787150aa2164440e8b1913ba12641ff8a3b0c86003211ac4e3053a1ad455541bd820e08d40de84f10e0e2acc4d280a5059508d63838d83014a27aa0dec5710e0e1f2c05289391422014c11a8957038a060448c8ad3053a0dc40de423586de0cdc56686dd18ed07161648cfb13c906f636e86df0e0a194c44c4147828e12ec0de89e1038a0a144b641c5828e06f40e284bb13c208d414dc72f12ea0a36072891a846b051c0de81c50976278460e8235051612ec4f086e1051a1bfc380864301ca1202146c05307721f8407287a5123a398c5c942358dc208d40ca86ff0e02190c2998bf2846b08cc27341c58dc2138c29d8a3b153a12d425986530c86113c00680170f3106f60a386e106b633e418d89911252261c4c785f500a6063c39780cb1189051e38381bd1b02051a0dec707035b0c6c0284031804e008c1c0845d00620c943838d81014a04d670b831f13c229b2092c6e10a7630ea07bc6e1026a02dc3608ca512f1))))) (q (q (q (q (ReplayFast.packedGroup 6 0x273405184a3003600a41da813d0fba1f8410c82130fea137c07e81ac805317cc029857102f600a410c82470f42084c09140298d8a101425481ad0fe2084c084401b81461b144b684050952249c4b4896f0976041c16182c7059225140378ba3018e017c014800b003609d414a862f0ca225dc71c8485043e137a0dfc5fd15a906b620c841b07ba00e20c5c0dd038905b6373829e81bb0c6c06e8994827b33bc1da40dd86360372091c4a90d8a1014084c10909bd0376484818b024601ac4c188ab131222b44c7818f0e62147453083b90d3a1b2c35286cf0da233843ee87df0fca212c52e8b951072037437c80eb08b233542c18a3d0e6a154440487210e4a198c33a89fd1326028c10b878b0bbd048e0c5823100d612ec1d581070812048c66b8aa3115a261c4c98053080a17cc0d681bf027a1b943718c1b0386097438d81770552195c32782ac827b261c45687210e4a198c3388679147e2734050825d02da306c298850d0b2a1ae424486870d161a0c20d813d0fe234bc4c841bf8dce0bd414f41ad8462102466b8993080a2a8c2a885651a1e208c0df8e370f2e1fdc60d89910c8206b214fc7210e4a19e44fe89cd053d0bbe5f48418857b298c379429f853e14c452d42a984ba12645028696853f1c84338808304bb1504638406b80d6022e0118b5d011501ae076806a828f33940f440d78e4a2dbc17d80d7053605ac0b8835f12d6040c0098b8c81af1c945b782fb19860a6c18f814706be09745c685e101ad09560ee8e3a80d701ac12a8c2f00d609544b1831f124e0dec0118b550e4a154414f8b6f16aa39745938671053a25e45f986c50a6e2c7c37e881f0c5e31bc42081fa853f01ac12a84bb12c60c7c0118b5501f2249c1bd872516de25a44b788a91cba2c9c33c86711b7e0b244bc825d06c20b9c17e82ff12ca21b41be801b053a2fcc29b85690dfa028463780a30b3a17c40f08ccd042e096412187650f450a76329854b15d50976392825d06310a6e39187010a02065437f86210107113c041429986de2b1212ac31b04a9097615e822d028f004c0e5814684ab008c6138b5506f60dc46b68aff0e4614dc3388c1a84770dc428842358396004c6dc406b80d625ec18d806b1329020e00a8b9680d7008c0358083011703b44be4085863e250a041c0ed00d6020c37386e30dca1b2c042896f114e25a44ba896517e6063c398851d06fa0dfc2288a950dea21ec44388850f921f9c41c80dd0b060efc05885530ec61d7c43180e7175a1e1c04541c784ba2f3a041c0ed010503de0b785070ad5020e042806b06f625d40c787310a3a03dc369808281ef071c0358965010a25d41bd87250e46154433a8cd501ce25e4418883d0d8a084c3f38b1f01f20c7c4938515013e03da119c5f907f108ae24d82dd08a90216076808481af25ac06b8b44837705ac0a14085838e01ac1bd807d915212ec6ca807d0d661b8c5a78409063e2fcc4b68225124e25e402981bb105615440428c2e8377101436288231c721e5c3fb81ba80fb365439287230aa219d4338897917e630bc4548089026615040d2807c844b17f45c1407d997225b4415881f104621043cb807d0c5e193c422897680fb1c8c33a8979080a22a40448d950ce22fcc48380710a82128c03e8475124e0f6c2f98c8e84172c244c9420185aa07ce308869a838f01ac0e2c0ed12c501f6392856701120b5430889d480d7008c5ae807d06f601ac3988e550dc61b940c5831b038708c40838c1b115a048c204898719ae014c4c98aa3037e20ac2a88c27010b12642a08084837f10144118e370f2e1fdc4c881bb8c9e06b63038cc483170c6c0aa408b8236097464f406b863601aa042c7270b2a19e44e64077939a150452d406b80d611741bf837d00fa1b8c37286cb183626244c188ab08a202144c7818f0a3a1bd444388850fce20e41df858305861224058875d10120c94494809f0926251c256865700ee2642042c07d0dc61b9460d837f06fa1b2c19280e7121215040428177031624a42b884511156262408380390246102424c898719ae165402989930aa217cc2028ac910550216494857108a222ac4c481070246102424c898719ae014c4c985f3080a022c37a86f30c5e02141df87e10fea12fc20c40859156260c4c482c3059e1a6c042890a8117014c44388810fce1fd464880390835022639287230ace2bea03ec02316ba01ac22e837f06fa0dec03e873106361c942a88723020e26244c788ad115636542b38325024619d433c86711252261c4c980a11836014c2f984051056028c228882300721e5c20d407d80d6117418d837b00d60df41bf807d0da6263c0c7851d01072c4c54a407d8e4a1c8c6ca85510ace0c6c073890900fa251c1b688ad0cf219c44fc80a1183601bc32b8a6480fb0c9449488ab1306262408381230cea261c4c980530be620ac3ba882680d70dec011806b14161b9c03e81bb035a27ec0118a0b0dce230c21b84350862022c044808305ea0d6466e8347037e254c5e58e5b18bd06fe0c78c5d1066297428e88c30df218e418689ff0386082c62f41ad8046282c25d81ad0377039c48a41ad8dce1c8c17a835900fe230c17a83591c3633741a4834702420ae431480a1139a2f2c0378e75105d01ae011806b037601f2043c4990ada165203ec3af0e620dec01184bb020e) (ReplayFast.packedGroup 6 0x1b8c04441cb863602fa089c08b02da02fc089893d0636249c05b839b0dce1d8439287231266154433186750cf224fc59c84050b3a1764429880509c2136407c84a719862d140e5822c8227022c05f8057020e03544938113051507f6413885519ed044e1cd82fb0dce02541ae87bf1786044c70d885902062d84119851482f30bec04a835d1786132c2a38954817f24a4045c31f011502760c7873f05a21cec1df81db16921f7a045c0bf05e2027406e845d02da015c13b861105b21d840458407130622ac4c48995131e26446708987031e1cc40dc80e501d20dec484834b132610142f780eb0d6a1b943718c1b1c3e195c5a584ce81d71674398818f016e1c9439185510cc62a542ec851f109a29745a4878d1afe076c66940bf9a7205b204ec09d01d5022e16c861103fe05e4328878f0b561a6c0e780bf012608bc045409d82da015c1ae82d904be07f403a809d1ad20964322800c84bf015c0b68c1909c6041c1d5809510e209761ae8303181d096629a8df084af19243ff41b985d21b4c1dc87dd0fbe1f2451a8a5d06660cd45238ae10de606e430d80cd09f203a40f7420397fe173a068c7ef07d1015e101805712060344072892681a30c6c0684203863e03420b6c01b1bc502365ff808c81d7242419280ea82b71b2432c86db0e0e19340fa8ded1579055671884e081a303440aa80eb81ca258a068c90900af006c06880570db603ac101845d063e24e4493854905d21bf431781f5127a272c18487c314921d844998281127e101c0df405781a2015c18f892480af03443838279128224d4497889f02b624f431c831b124e272c02b831b124e056c49e8639003624e467e85ed133614f427180b711421d8412f89330b3a0a0426582a3107e101435e84a708ba084c26c855102d9056e00d8939113e24bc49a870704ae18d431e87610c0e24cc18d8cfd124e24ec20380b70e6206fc49f8405115e20040ad8d3d01d21f7c51a825c82b7063c12c815a84af227c4978935003624e43838607063633f449380579276095c02b4279863e034212cc63d0c6a0ba43698731059a0b1413c8863148e2a543de8a390a261f243f0814f1569076640086d11339056e31e86350e62063c05b82cd058a09e443181d90f7a1f1451c82130efe20e43f085810afe0ee4289876d104a056c40584e10216104c24941d98e62063c1848d5d0d5220042898a9480af1cc40c7805704b234f207fca3514ba03fa02bc731031e02dc16682c503b2015c3de8a3904261f8444083b90de634ec3b686a71b850766398818f016e1aa435786f310f6221c10987e7077234ec6e1876c80af02dc18480e901b607646668d5b0e6615643a7805705361bca02bc87b110e2214109874d1072138408585810826015a12bc2e90da61cc43798b3710f6221c16682c50f921f9c3e3814f148e1d7c07480db067d03464a3801b01a21b6c10186ed02660eac4c689290ed6258c47a86fd08ba18bc0fa899103d6291c3e18a490ec2261c203828113262c9c33a8d65074a0aec6a1420395d21524192893883eb1b6c61d40d18036095c0c7898d132a24a44a3873102aa258c06883b90fbe28d452e8d7b1322183410181f485371b4407f41f59af626446a380b7131222ac4c18761130e101c0748b911326101445780ff0c5e18f40fa880110e2032403640ff9a8e1be428f80fe81a32654398801b131a251c1bd80d1132218e40f586110ec2261c203834b132617bc14083a9108622046bd40d180362634306820301a109663ef8a9b166e03a451a851f0a261b3c07fc25d100103461bd8995016e1cc400d898d128e26244558983031e15c43b08987080e2e444c98405115e03fc69e80e90fba1f7c3f28213146a297441c8d4701a2154465187250d661b2c3728b3717fe36aa068c0b709b2138424380d100da200207fc995128e26244558983115a006c4c682cd058a096422e8ce106fe1d0c39f80ff0de6221c3e3828581d2097606d806c84b30dec38383310dce1db43918725029a15ac094844915060d3c2d58b8c84af24a400d898d1a72263a129c1ed1ae5091e532806f014108ee2b48d54843f052405a814483f71a1c2c8408b8c1a094a00dc01b01150716282856c8387276404441b79b4e364a0d6c1b7048e08646664195814227f46cd418b95320ee200dc0e700350226500808882f7194c739413d8b8a367c005820e81d70d841cd82fb0535035e1cd80d6803703b400d40dd85d225fa035c72306262e2200dc17b01ba04f44ba818f120e008c00d8b55053a0a146df836112ca01ac29b8bf30ce2328c39183a30ad501ae18f892700d60b241da80eb0fbe21043d987dd042625a44b788a900462d54575862f18de07840fd827d12f2096412b8b270cea06fc5008721080612a40518551199a136a0bdc0dd12c5059e3388ca31b6e1c8a09ec0dd0036241c2a18aeb11520a743218bf30aca1ed433c81238d0627342ca40dd8776006c06e82f306e2008c5aa8ae90dfe065429b81098c86020a06ec01b00462d5411d402982ce0e9200dc0dd003603b44bd401b81ba062c00d80ed005101f62b48724805301ac4ba818f0e6229841dc86cb0da61f9422e883907362c4c66a401b831603745a7831f081206fc076857100d6241c454896f114e25b4493897900fa014c25485f3080a1b141d0839b1402)) (q (ReplayFast.packedGroup 6 0x224449686c70056270433b8981013622d400080d91296271422089b5028202840438313080e15b42f480770b4e26f44df872b0399021e448892d0d8e00ac4e08677116a26040008141014201c406c809b0526110c17d8321021a021c35f85e102d60c62043c98108860004448892d0d8e00ac4e0809b052622d406c8141014201c408689b51296271422082fb0d72101c3e0826f068e04ec04389bd00ca1cac04681cd137d043617d834f028604341374141916a036422182fb073204841a7826f080e1f0206cc22b10f1026e33a8dba800302dc18388910dce2714149809b065e000403d81a116a5026e19088eb013632b4608409b864222d4373829302821ad42208891125a1b1c01589c1028a0cec19e809b051e021c178814281370a4c04d809105ca03640a1847308ce1a6a06cc0d90526065c0b280651a66133c1fb886e828b0c8445a86e70526050435b844306860e6409088ef028a336c0b2831886870a4c35a8441051e021c0a582f192620192147c891125a1b1c01589c10d6a22d414780c10936069434d891100c90a3e35980a1036219dc14785e482830d7403c8149068604840a042938a82151c032428b8e560d92117c5f30f5e2dfc122415b8c0e056a0c6c64b0cbd05d64c0831b01da259a015c02b067d04b62f98e18820313942758da2805708bc0f289bf072e1aec0e881dd12960d3414982730ca2174c11886c9116a0a2c01589b509ca13bc1de842507da01941af869b17e20b744fc8a01031a04042b4812d02e900ae364822f03a207944df81dd12960d341ed828b072e166c32880b7081a17cc202802b137613a432e88eb00a610643f8884b0bb2198c349869105ba1292015c40d0d920a2c25d802b09e108be364822f051713b42718bcc845f00ac4de83ad136a1b242f98405016e22cc4db89b111d613c417889bf0062036c184828b0d520bac07489c3045e147c2898a3d0c6230e41c288470aea199c3fc813f199900c62ce8053080a17cc05b87bd0f8a1f0c109884b0ff2292460085d9027e106c1408289042e086430b848b00610a2e18482e901ca0a2c5408998845f23ac4de89b50be622cc4db89b106c60c241748a8501ca266431c890d12960d7411743638b3a10142f980b70f7a1f143e187470426212c3fc8a490c6218dc600813f0512085c10c803085e308c42e983ad136a1b244c084bb00a6101405b88b3136216d414e89c3075e26641b183bb0f7a28e415383b10426220431784c30dee0bc436689c48777014c20285f306121ab435782eb05da03a44a7873310ba1fac1d9841b0832122c1f443b3816e1fc43f9821310962f5426c85db0bb2155c10c877c86c7014c1d789990b6a12ec20285f3016e22cc4d8850f0a3e0ec418486af05d60bb407487330fd60fa420c87f1042613642a8855706c627121d8c4050be61f1415387f90c82193c20c8bf107b62cd21d7c4050be60ba436983090f8a28e415387f9110218bc20d86f70af61bca117c09509e209744c0886f00ea096411785470456052c0a4812103610eb636484e509de2f321cbc1d103ba29c44a5428386920a0c1a7438793fa0654392816f06910e1605b859d0be236f461c4383817a024c2508a4e87031ef41098d0e86c71b9c392839b13010d7e183832e86b30c6c5e68966867f0cfc4b3406580ca27121a6c60716ad0cfe18d8980862f0bdc57842738b5629c2117c8b517e221fc3748645052e0b7443c410584e60d32067c60705f6033c2d38b310209073657281eb110e22043e3884306121ab411781cc860b0aac43142ff8d9e18c437840df8de61bd422d80df08750bc6373839b168a1c9439185ab0aa219e4270822d01f2330a15dc5331ad50ad637c851f10010ab63728b2e85530ba453942a383120efa0e6c31f125902be17d896b07362d141a481cd06ba02ba14fc96b056a330a14ec135051630ec0fa84070d6631d40a881928537008c50b801b12010a2e07680e51376152448642798c022c12139c6b30b5209cc13782b70691097e220844d0cc108e66a3899c819f181c2d38af50c82193c0678bf0845f17d465f415d831e044c085815d031507fe118809c839705b46ab86bf047616c404141b99afe351c4ad418d81360e8c0b2836282db025c06c83d282a70794124411382a608e2075c47f15b619b205fc013039a02cc1a740af8dce02bc4b5409d8036015c045809d12721b6c383865515d628ec6f6854516c219c46518db716dd02760458057017e0c7c04e8e61060e1b6c38386550c220b645758ded0d2615143388304817f015c045809d0e0e0c94308865505b22bbc5758ded0d26118c3388bf2813b006c673408b8116072c493828b02da022c4a0811308ba072c49381ff1276015c13b89350e62227c497818f01d2036c0dc837b06fa0dfc07584e5080e24cc17480b7017e1b4c0df893f080a08bc49e809d16721674247804f031a20dc20d84d314f21fc2117c6070ca208cc11784c70a6a151c2e485a916c108be45084cf07ea08bc37286e316c108be26783fb199e1c8c4c286bf0cf216ac13a822e84671314587422f8ca2133c1fd8bff199e08ec54189f90142171c52c40eb85d21b4c44f892f126a2a9c5598761127a24fc59c8933080a03ac35a86e3146107fe04580bf02da14f427188a1155627742598089034a22845a989d916c2) (ReplayFast.packedGroup 6 0x372c1bd88510e46195433886fd1bda151422740ef811e026404b8011004e006c0ad8ac0808b023c04c809700362b040088007001e217c36d804519f90106008800f000e010443b88ad00220c84013801b063a22d2020c035115a0044003800f00822334271831d0d9221bc011885f0e8a011629d8aeb09c605ec0a28643089d010600888ad0642009c01a8175008a001c007804110de1cbc42f831f02b606fc18d88a111a201bc454803110a203945208868806b00d445a8041863a22b201ac08f0132025c0088191004e006c56088d902ea22b402288c3006a010439888cd09c60c7c05d821d154e0c6c45088bf00de234445480530c5a07942ce86310c6e08bc58d80e90087085c66940418022001c007802310be023c04c80970322009c00d8ac111b205d436988ad008622e401a804106360c7c04588a905d2070c46684e301de221c37986f508b6071c3ee87df0f9228d40338ce301ca20a435e852b063213e41bd8334838f05d43698011004e03bc44386f30dea116c3fd81c3119a023c04c809700362b0467e85ed18b6324462c88cd0022009c02288c3006a00e405d821d117e01bc2028c8c81df22e446180350fce1f1c62d8c9118b203ba0e1c175115a22e4461803503860dec1be837f178e1aec0e388870fce1f1c64880ee838f070c1bf837d011e026404b801b158222e4461803516fa071c3ef8d3d1922027c0be816700a61d8445f41c78da622e446180350022001c0078a35039a291c535885103a229c446841c385d21b4c45c88c3006a29bc3ee87df0f9228d452e833300ce1bcc30d899c83230c844564175915a026404b808f008600440038041001e28cc17d8cc311ba0c641c4802310dd05a637387230e4a05a45c68347068a0c0c059416980260c040598348828b14b40ba406f832201ba044c2d31bed01be47e806f127e05140fd406f91fa05a44bc80ed142601bc50d80e5123e14f427189dd046223540e389c1065e008c5148089034a070a11cc51d15c108a61bf837d1a162b820fdc3291381073e1748338839b0a1411c41cb8a9219345a8406f80de27040e3c31d132501be037891f02d225e407281cc828322c431f406f83f606440118a29028224fc0e3895d059205a44bc876113e201bc4d581331406276c46988fd00a600ac510815b144e059c59d41c782d225e42b880231452050449f876113e201bc4d582e902660eac50189db11aa234c64b8a27032223f40298167061207441e382730c0e2a9c3288a71069a095c119832f0cba1aec1fd84c703962ffc1ec89f9024e073c34d80c31acd059e174818f01b603a439886d30f7a1f1451c87c90efe1f84440810b1162053c62c8ae10ebe333428f85130f06071c412406f832215c40118a2903f6050449f816912f223d451387310756280c4ed88d311fa01bc4ae809f0fbe28d452e8a7500ce1aa411c406f8dce235413b809506ba0974037886b04b208a40b38bd084530d7437385470cae0fdc0a588b708ea030c1c3414184620cb40a041fb9426006c0e6c19111f906862b8856a82fb0b44077c0670e7d01be4ae835d11aa01d4037807901de27f45f04175855a15940fd41698636264a0b0c07502950516011809d1451050e398851d0725050604e88fc82231bd408886f28277094c6ae41238a0e2dca08cc02f08da1002086c10d0f9d043e2fe86750721043631c8dd481b312c42578cd31b8a16ea067c7af14ae0a02043c6e31b621c8a03bc6631a39019606e8308809b0fc41f58bfa8093113c00b800d002a0f4c1eb84c880630b24015801b05521f0c52487490f7a212c51c81eb05d202dc2ce85f108de16fc01e81530c66012412184590796013410c82171af20f9c3f587ed0fde1fa433685d908f61d740878ccd0abe0dfc08c81608057014c19b40059766266c3568a4480030cfc448892d060e0014000899905d200c44df86070d9200ac4e085a700ca26ec3b084e909c623ac19789bd080e0a740df85e51386271433186d30e560c244448c3280cb26041908b028063260419088eb006205d44dd4031912224b4002800113320ba418487c314921d243de8a8f13020c8447580b70ec226d402985f5048a085403289bd00621b1c0158407138206fc59885eb0bd22714331859b0d72155c2df8dc107b6270c52184ce8063260419088eb0ec226d405b8891125a0014000899905d20c243de87c3149217d403289bd116626dc4d88ab300622702032c4e3043a27042ce85bf07b6207426689c3094e1b4c53c4001800224344c0832101ca23aa002c1e5137e181c1cb802b0b4e2702000c001160e270a000c891125a22d44c0832105f623ac00080050d8e00ac4e0809b010e101c5988bf10dd601dc2d380cf0d7e1794032813709fe141433b812280ef04a407689bb09c612cc29a84cf136618942058169028500164c0832111d6224449686c90bda181c2fe860f137e27044da80ed1376014c2ce81e5016e22cc4db89b1080a08bc10c8217185a0f6c1f284cd09a2129c287853d137a05f406d8d5b000a04fc43083b28003260419088eb112224b400086c90bda181c2fe860f137e27044da81e501da167402989bb0a8e13441ed8c30800300044c08321112224b445a86c70056270404d80d9010e101c03b85e50bd604e435c822905ca03144888358810f2d3c272806480ef))) (q (q (ReplayFast.packedGroup 6 0x34f401184f30e62063c4f188db06f60a8405885230dde248c0a9814f88ba0ba4042c14f132e0e3404240b18b0615fc058886284b3036c09d41bf804613cc398818f13c6236c50581bf1472036c09d8259110e22143f3883914de09746bb8d3c84bb008c50589e30e6213cc46d81bf1472036c09d8259110e1f9c537837b0a46248c0a9845d14d6293212ccd7f056906fe39880230fc222045378a370df20dec22e85231246054e0948df881ff010c05b82df0002008c4808a2502a2278c46d8a0b12c218e40df8731013e1f7c07480fe82a301d40008023016e0b7c14d890114560ab43a289f5080e05440138a25068e31cc37e862f0caa194c4b0828704b2166c4cb831f1286014c2fa82c9183e2d6c0a9425982ea2a0c1888996837f00040118a4c82cf07942f880048243122c28f858280eb000401180b705be0a6c02189010ec227d403a8a25024228ac3038a4d0e62063c4f188db141617cc02981350ca225840afc1dd150d04d602985f3080a1cc40c782a700ce04d44588d3d14de0b0c150869b0e7e12240af8836826b1f743f0884b0fea3312090c023014f2a9c67486070a8a14cc2638b2d050d01d60008023149a00040118043016e0b7c14d89010ec227d42f7818f13c6236c1838a0b0462079402980e51246029c515873116d6032c161896101ee117404a825d06ba006403a825904da09a41af800d17522e9c03b40f781ca059c52340a78046325c47a89610062117203bc35d012a09745678019036201d4090814880af0c0c16940438792010c1568407131e1a7c0df83e68087010c1e481350086181c36283c9014e1944649893b13da17cc20280f709d223e4029898f054e0c744de8023143e015c0e8834d14e20f6c2cd86b308320f5c03b87f080af39544ba8a4700ad03de5538043931e39544ba82af13da2864649893b064223e402983870086015e4d380f70519010e649893b1caa25d40f280b70b3a17c402b89fb11961b4c1748a4708de1ef43e186370c6229e43a48a49048a0a240214387877a287a157c761079103de1cd86e705f6029c6fc80f70e4901f6372807c814f029c737428580c20fbc0b44255855e222a053c38712b2263c47c89d3119609541f886c707f20c7c49d869f0046006c1648a1f141e04d44f6840700a6095c2f9840504921e843d187a910961ecc51a87f9198a0a1420c841b0c5e203422980a709290fe64c788f907f21d84507801b0d3d0fe647c8e3b13da286402b8053063a101c4de80230592287c4f281bf07eb1e8c42087ce87e3263c02b8aa70d92286430880270c1e24ec3e789ed1092014c3d589e505920c744de43ef87660b5a112c59b0b3a08921f5c035008a0d2a1f4c0ef0e450f9e0118a1e80af015c737437186e22a821f1c0ef0e4101f61c8807d01410f6607781c307af1c8c3908693018a05cc1c982b1072a0e921eac64715d50f4e1c8872480af015c1e4ca0f07921a7a1e8c4ef06890f3e11681a3051d0f2600d838711f1015e02b83bd80461a7a02bca1d143e0e1c47c805714820a3202bca1f143a0e1c47c83bd08ba256433e89bd00ae0b243b089ed0056056c50c4355871e0d540b443bd870e23e447a828c870f0c844c74179877a05e2027c04f15a1099e0098267012a1e6a003c007070d0136003804c830b001c0c24195800e0652123c007048d08060038200878f001c70e43bd800e304a1ddc0070f310ece0038a0c8763001c66742d5800e0b521d7c00708910eb600383d28733001c1eb4397800e28121cac00714010e4e00389fc8723001c1ca42d7800e0b5a1c5c00713f10e2600387fc8707001c4f44363800e21e2050c0070141057602280350b99022e1fb838a8033006c43b801901160d8c436408b800e008c42f83d907ae006443a86231a0500664388019063621b200cc007003621dc00c850f0f310066003801b10ee0e2427180190e62139441d86ed0046217c04583d9105e1f6c1e483d302ba28d452e8383162a1be44328b23061105760728053031e1cc43ef87791066324469e8a6f013e05742bf82c702fa059c69d4389800e006c43b83d707a613321c1cd7f01b635ec58a86f50df20c2407486d103b6352a1b2c35b08ed0d8e003844b01ca32dc3cc435f8ba619fa1acc5d30c55026e2e9838280df026c037429f8ba60a7a13cc27900dd043e087806e86972c14037413d8ba604f2035c06b00dd06fe0df806e82ab174c0aa4225844a01ba0a8c15100dd0d1e598806e843b087403743458c0601ba107c5d3041d088e111806e8687174c28a433f8ba62ce219ec5d30bcd0cee2e98b8a866f17fc0374313883e01ba181cad500dd0bc65c4806e85a730a403742d1869601ba156cd2500dd0a76593806e85273594037428f99ae01ba0c9c5d30325095e5c8806e84a719ec037422d956601ba113cba500dd0886110806e83f7089c03741cd8cee01ba0e3c5af00dd070e302806e8323174c116417b8bd601ba0bac5e900dd05162f2806e81df19d403740998bc601ba04bc5d30b65023e2e9856e808b169c03740418ba60f5201ac5f700dd009e2fe806e80230e3c3738722801f198c3934007915a0c740088007001e21bc01180350022001c007885f0db621bc0208175115a026404b808f063622a4190831f004e228400d8ac1008a00640c780ef11a229ac51c87e10772) (ReplayFast.packedGroup 6 0xe62162c2c508750b3613b8374843b087405042c5859a0b141ff419d8dce0d7466e8393073a0e7c0ce8ad688ff0254515874501ee11fc58586c8890b00143188a35108229741848d751a0e00ca240c1e50bea001431880b7080a08bc4578217087d0f3e31c83ce88ff025407b84cb055e0ad42598d12850f151c29a8286879f07ac002407b80f61d1437e86ff0a920dac4e28b4d053501ee321807a83d3025414d407b949a11fc0f489af0e8a2ba44be8be712c233a451283cf0e021bf4480836b0c5e01ec316822c83d307a423fc5371c5911f61088b9888f703dc37e44798e46087c1ca44778ce2328c0df81aa828b051405044738a6e2ba2236ca510259119e1f182930341096e1ca872281d7096c0754243848611565bf87ae81b3167406c8863068d114e1bf8cde85b30b645a0429986de2a7a14bcd3f052d06ae1c586968337066c0d580a084e31d1414c409b842210a4217809b04e1113e51a8b3a88971f1c0fe44498dca0682146c4050709073e18e898c82af01dc14682de819b00940ea843d0c36073c1998157019a1ce2223c6e706c50b560df871f05aa1a621f8c08b080d0f3e08383cf0976029c3b08a2513ea142c164802b135e27846ed43cf8536142a1b4c17504d2306a105c21910c5076639d83fe83270f4410540358e8a008c3b487450046000419187450046000401a83691cb100d61e786dd0dbe0f241f8864d0db61acc0c980350b9211a42308705078a1a6a019c03303b104d60198134822300cc088417d806605f2114c03304510506019814081b300cc06c40df8066037a222c033186906b601981ac887f00cc51e4039806600e221ec0331c8510ee0198de4886f00cc5a444358066371a218c0331b8910b6019899c884f00cc36b44258066334a20fc0330f11105e0198ccc882700cc55a441180661cd2207c033100d102e0198742881300cc3af4401806620021ffc0330e7d07be01981ee87fb00cc51743f980661db20e0c1c103210836004801304190f3e36f86dd0b6a2fe41e783f90dbe1b7435985cf0b961c1430584691c7d0fe635986fb15590fc63a2802300010fbe48480f113190f9e0118bf0879f1b7436f85b517f22ffc3598cf08793005c61143bd86360ece00d88e6875f009c1a5438f91c6006c4a5438d843a06ac0214033806625bc18d8988870f02545534377896609a4265435f834a05d415a433b85ae030c15a42d3864a009c18d840705a501fe03f816882ab0cec0aa408d888202320fec6c503f9029e0ad80a6850b0e3c14243478d8a10f20d8c57103610c462b8854e835f15c40d740438b2e010a16fc59500850b5e2c98042856b164402142af8b32010a0d4c1a9008506ae0d58042832f065c02141998332010a0cdc19b00850a36298804284db14bc02142698a5a010a12ec58d008509662c580428447163c021421f8946010a10ec49f0085084624e804283f7162402141cd8b0e010a0dfc5670085069e2b28042834b126402141758a72010a0b6c5410085054e29f804282a314f40214145834a010a093c543008503fe2c2804281ef14ec02140cb89da010a04ac4e3008501de0d3804280c30b5c03083b2806700cc013803300ee23cc04a89b7003627dc0118a0b01ee0c1c1978045060502ee10e8042811713ac0214077865626dc0118a0b064203dc1e78033824e01dc479808b008602544db80330e62006c0c7809d13ee054c23e847b08f217cc02988368117025447980b7136e008c505809d03fe010405d808b13cd01de03b89f70196006c0a2407780ee03fc0a881538ec2279a0a8c0b70116051647981278642262207fca0b126a0cb4479809d065226da03bca0700ee1c1c04a815081ef0c7c4c4408b88fa11ec23c80530be6106c3f882131096022a03bc0b709c611f423d8cfd155217b44ff8a9d0b3a129c03b8cff09b1032e4db8095863a2622045c0770d561362042c9570ec2254203bc47b08fe176203acaa712b5013651189ad14d62502019c0b705be000414d80750066009c1a38045855a101a019c001004601d402180b705be0a6c480830702a200cc0228a25050e1cc40c789e311b6282c042894303ca01344fa80e500a617d449180f7000a032c5b5854708ba18bc4b082c300ee02541ae8079167e126c0458210809b0a1c272804d01ca26e449140858002008c5bb4045850e00d4022808c8067000401180b705be240414d80330a6a376a019c043016e0b7c000802312020a6c2598075010a011401a81510dda278c46d8307141600cc4fa8407028a05d40e680e5099e248c1fd80ff1286014c0a781fb02da006420580a1024e319c10f845d06ee03dc0e88a70829f008c4cb40ff8046088c4cb40858002008c51280b705be0a6c25981511202010c07f8153010a221c3e3814e810b1cc46bf8e090109054e17382e90d7e1bac22e414f86120794526408589e61cc4011818f13c6236c505880104b21f1451c88390fc2220469e8a6f054202c42918923010a28dc379845d0d962a0c17d8996810b143c01188db13c6282c279880104b228e43f087bd0f9212cc31c86ef12c2053c042845d075e0d74094840e810b0b9c042414f89e6008c35f86eb029d03fe0008023144a13cc0a889e311b602dc16f89011416010c35986bb01fe06fc31b8631100209643de87c514721f2441c87e114de)) (q (ReplayFast.packedGroup 6 0x2a9c263834c8317027447041878ec236ca0c1c54d125105e628e86f4826b00944be80230925039e19683210325028e36284050426212c2bb882a80e71c9c2248722804b061c4728495004a2a9c0c380e712ee01cc1e988e5124e014c116848112ce0cbc0ad8075035a04d428f80a2826b259c00d89730e62063c38388a7048a11741cd81790e4a241c2a88183031620f43f3874d026a34f2122c731031e1b4c54a86f50aa2221c39287e706f629ba051c02507a62a9c4bb85f5030e239402980e700e608b42408967031e1cc40d680a302b601d400d89730a26148c483817912ca1cc44b488a7048a108412a4179873605e2051c4050145095612a841288430b1c10c846d18b10956398818f00a618c46bf888711021d34421810b07ea0a02122c18f00a6316c3f0877b01fa042a0d6c01b12e61b8c3728cad17e5039e0c380e711c90096012818711c9041e1a68074804b12044b386c7020e125400d809d065e25cc073809509ca0114398818f12da17cc2028053084206b4331804f004a042c2fd8776809f1cc402787fb0fce3242012c9670e62063c04e8495003625cc02285f3080a014c21081ad0ce2198c4b482550d8a229c06880250aa2091434d848908361fc43fa884b106a17642ee81210417168c105424592ce0b0c1c583a30e4a184c3728bf316d602340f38976804b014c20285f3031e07f441b87ab09121a6c01282c3049106b634880c509120e54516883681a3014c36284050be6063c398801b08aa169410b85d910aa214c3d587f9107209140d684190242075c06844558d8a105c18882191c0110864b4825500a610142f9818f0e62229c32b86510c8a2fcc4bb86e50b3a028c1f583f5045e30b410b821907ca105a1fac0530be6075c0f384170622086422a43eb8d8a042c3bb82131a4e17ea188c0fb0e7606b2051c0a3091e0e545898836835b03f41ff82c70359095602984050be6063c3988075013e0b243f08add16d61e943fa81df009e06b20aec25701de0fac21084230d3209540ae407391ca01cc04a846280e723940398927013a0ca44b3407391ca0c4403942db85b601d2039c3d300a617d44b986c9045a167420286c512c60c744b3815b00ea01cc37186e517e606941af8657037e1c640d5407387ea11e419d8bf302ea06941af8477037e1c8c33186790bb2028442980730ff22d0c23a433b834e09a419d83950e4911e6338847908390fd63408721034e195c3228bf282b70fd473140e792f61b6c0ad80e7062225cc04a847b1632190c71740e781ce25b41e984e508c725cc188c01b0925056e36d897718de181c553815b141207d44b9801b12ce0f041e2836b0e4a140434d80ff08c60c42075c4a907c217d42ce84050d8a1262073c97b092a249c07589730036259c073890706d636fa24ac32903fe259a075c0eb0927259c240c31d12c503ae11880450b3a014c2fa897b0db61c1c453818f0902124c6f6862f0caa01d436284050592398c0f087a10f461ea43d28b5f045e212c3d987f90fc203f410c85d904fa013c1da80eb07f1124e1a18bf28903008c4be85450ca62baa23bc2b5083a06fc38f81a717e6195c0d5441d8c8a11da115c22b00e9100633c869905621c8a1e9cb0112d90e361c683d280ab12543a98054837b1e5c3fb81bc87cf10141a384e1095e03f420943af88f61b7436f83e70e8906f60de80550ea21e7a182c59d007a300418285d8868719c41a18ca2832f0a4c077869307060f5a0a2c19702890876499846f13dd066e0cd82d7055e06fc10e43018b560c0435f438f8e420d0e39182fd82e60682156c551068d0aae36786d10801086e22c84570839085617e8aae837b17642ed82ab043504d61508053059e044c1fc412987360d0a06fc1d116d501d64a3849300ea041c18e838e80eb255c03a81bd128901d64a3831d0926037c4a380fd01f20ebc492876112a208544af8075129a228c4a580230e62258402282ad12b6181c09a862f0c9e19045ee8129166e1bcc16382cf14ce05f2094c493042a257c369845d01ca0a7c094890481bf0ebc49284930ec22544029821512be02dc03a894d0902310c4a58023031e1cc44b0810b008a1ddc3bc84050be6084c4258a5d115e137c35380de890325441188481008a25840118c448903251c18e82ad80ea124c02981e50bea08544af859d080a30b41ef83e5129a228c4a5873101b6120210ac1bd128a124c621894b00462584083838f12ae029c07289051542152410a8aea808b009c022805680eb01d44a34085812a1b2203ac31d0926041c4a5838f055a255c49280950d9217b403a85b5010a009c029859d080a251c18d894513960394616890509370f6c0a884d080eb124c083838f12ae025403a44999c6e20ac2a887210cc634342ec85731175124e4718321128d085610a892511c60ab4194894a875f0ca4196894b11c60ab601181ff12c1085624984991762256c3178b93120a25241b5894b004629ac4b087c30e92292410a83d112a217d46b783db1c96255c2748b6c842b256c31788e3071e255c15689510bea014c2de82450b3608541d7449992b618bc2498b930c5a2522249c94701ca0c84471434581160d12248c731196208e2246c2ab0cd9122e2ce85ef180d10ee27e81a084a7101c129439f88b2115c20a4199835206640504399896a) (ReplayFast.packedGroup 6 0x30b43f887f301f6075c0f383f51096210439b80810bb2216c30e866c82170c8c01cc001064e00e206ac4a90b3a0f840518e5680730ef4165400f8646053c3838327001e1d140288153031a006c165400f9cda053c15882cb012a0ddc007845d05ea0dcc37380d504ce0e640c3400f85620b2c04a822d04d60c9c18d814f064a0ac4165809502c2239c484898311561b4c0c586c90bda181c3b08991130e060c2ce840500720dec08a8117094e042c007411789960c341b486b71779045610281f70732391a007c6c50f1a07cc4268551001e1762085c2e7061900e620281810d8a00e43d78115042e086417386af0216045c16783b50fc21e945ed8248822f10142ce841707ea0f94616410b9a0a042a01cc85510a61f9c3a687f9076a042c20c841b059e0b1c07e83df00710456202859d0d8a1ebc2ec821704320c441998335022a045c15c431183021f343e4877b0f4a1f74071810b076a0b3c18842b98c3e10c43d881e718590ade102839885630c8c1bc8c1484af0ac439182b30572095a158c2b70562095a1bcc01b0001007e00f89be829f0c6c0a7826b864600020b0c095051e05840a8826b0d7a12d42688185061905860a88095099501d60b08074831b063403a4193832601d20d5c1ab00e90a6614c8074833b067403a4375883a01d2138c27100e90b6616c8074852f0a5c03a4285888e01d213bc27705090dce655807484cf099c03a4283850601d21b7c2770791083613b820c8113022403a416984ee05a212fc27704bd09ce1398074837309dc0dc4317862e01d2123c24700e90db6730807481ab035403a436597ce01d203fc27700fd0d8e1e3807486bb29c403a4357959a01d21aac5d700e90d463b8807486972da403a426b84d601d21a2cd4500e90d066608074867b0d4403a4313871601d2182cbc300e90c0e529807486032bbc03a42ff86c601d2132c26500e90b96325807485bb0dcc03a42d584ee0b92137c27704dd0a5614a807480f301e403a42bb8c8a01d2154c65700e90a9632a807485470d5c03a41f783ee01d2102c20500e90826104807485230d7403a428f86da01d2146c27706f109f620284a90a3a0f842f784c11026206440b821310961e5c5248881105602ac20a884505fe115c18242798dbe384a136c0e10f09095e148807482c305841358de9077506361b782990e0209b40c6425391ce00d618e8035063e2384475802312021d1418d8045004e0c0c03783e311ca23dc189840311d2154405b88fb070229aa125cac3167500d601a8bec83e71e5426c4035980600d447d80230e8a240418f88e103e636ec331867104961d8415d88f10dfa18bc146424b80461d1406b890083e700d447d831f060e2384011874512020eac0a988e90c5a18bc37f86fd03e60dd429b834316f107ce011890103e62dbc33882bb049623da01ac0230e8a24041d58e590c0e19340538ce906360f5c47b867116f200d41ba824b86de0dcc60588e484470dbc03a42118b3a0842105ca4b0551054e0a981c39202008c68088ea82a7070c10581531666088c364420b8db630ec47d8aeb0ca6190c68f81a707c61674317820b056a022c04a88f111ee17bc108c845014620fa105c6530c86347c0d386db0d061c820e1c1c30db62bac32986430d02347c0d38720838703dc0a988f70c1e23c43038611004e328c47d88e1067a10142a883e1068104e607781c304160f8c65186b30dca347c13c824b0271082e0e1871d05aa069c1ec84650422094c68f41f58e6208e20f9c39505ba0e8c36d86550416087c23d8479035623dc077829903e607d40a9c26d02a507ce1ca821f0d360e6c47481f311f623944708bbb14d61f0c5248c088417195436d87071bc22b3409a8aeb06e6237c07888f7057637b41a1415382a6347a103cba900e907e6103807482432bfc7058b78820b23ac39885230312008c480889711da04143b0860711e2101c12b833d080a272447085f303f204842c18a771b9a122413d83bf0fbe1f8452e86f90c5e1a44331884f0bba082c2ec427b85860b24130c69b046f194403a41f98be61014418883d106620d442587e714ba1fd41df86f9058618bc3498cc50cc608dc2ee41059b1e3012080ca7f00e900d632d803506aa23aa01ac9c9075604040fa8105006a035c19741058cb600d41ad82f5033e347c27f85030602041435f41018d92110c1ea85a90c8e33ac09b83610201065e2a28aea8043106c010841482ff289401189be822307e403a40698dca069c1c6401d86960a3c077801d16021acc1e883450e461c84211829308ce10ec34c83c307160ac4197825f06ca0e9200fc01b11f500761a586b3032d000e39888b103ba0b2400e8003148e36d45338260803b00dc16487311a7a22c41db82a303ba0a9400e88830f86351c184801f05da0bac58a85130a3e05fc21f401d806e07743db827b04fa007422f863500d21d643aa875b02fe253c350811082ff260c19088ec822310443688110800700dc1648731077e05fc45882a303ba0e9c1ff87b7003e000c4a78309147222040118260874f1cc445882c9077e05fc01b81dd076e1f0c523802307f1098639883b7077e05fc01b8d47074e0fe2001c4090f5a000c219842704c10e9e39880b7148e1b4c17483a704510d3639880b70da6315411441ad932a008c18e89c28327)))) (q (q (q (ReplayFast.packedGroup 6 0x29ec02180a91322328c0df867106ea0aec10f81cd0726028422e8265178a132c0604043834e1c8433c819905ae010c134821f072611744c880c18be6167453587bd01462632054c321015202ae0d28c1a8153032c1168aa70642014400a802500c606641cb82bf073a1a5c06e862f08de2642031c2af00ab306c1b4816d07dd01460088001013a0144499832d11e1014602a8011000202740288063012f0c84196892880c723dc03188e080ab0044000809d004e08b406583f111c204e4168405189760044000809d002a0094028805511c201f618f802e80ab0cb40658aa7127901462ce85ef00a2122c41f884901461f1c3738d9880a302740f6805100aa1b6c4a0832d11fd01562f783e10b3a101406a80a30422116c3f880ab00aa1052028c09d00d203840284069912e0cb444f405183b607b42f783e10b3a12a420280b700a21b2c373845d05d206f4358405183b607ac0f685ef0976035410885170c6207bc1f9832d125d005e20281e5016e1ebc12180cf045e215442982cf058e18dc318804b0f8e201418486af129e157c26c401594aa0054193800f064a004418d802f002200040c58045012a2a9c4c880fb02b5005673683270022000436d815300360b2c04a805108f60ddc18586530211004619180110db60eac0128015063a005a00ac01507563104030c08b1601005e38381228023005c03082e307220e0c3928011037d018600b8d9d00d200463b081cf0646009418e83ab0e0e00444ca806101e200b2034c60f0116066c034847c80c30dac0a54017987e0056060840d00c20cac194810f18922a9c30380d9002a1104327869b034a025c625401580c231243038329060e045433880170d661b946ab8117001a00541d682370b91005e08a867100c231243038329060e01f4041800d002a005c35d83ad0b9217341b7823680fb19e418e810f00c2312430383ab0e0e01f4054869b043e04742808aeb0245047618e83c11cb20472054c31d00c2312455383ab0c9a1a0c0a48995015202540ab81cf029703c448441498e0e069c091c0111329045618e810f00c231243038aa70d321a4c3268641022a096408ec0a91329045e35986e51aae003400a836f075a173208ac7210dca306a087c32906560c7420682db078a09dc06c8929058607742f980650f861d2412480fb80a6239a06cc407021d0186195831d081a101c0618231021e0eac47380e5121200b41b3836b00c2265406e863908dd030e19484d681830c8c01240a98e0e0eac008408798962a9c0f84079889a02a2009c0131b2209d414a401180020c74000832900f226444cb8001049e073c49481e51156260c000832b0ec201144738987067e060c2ce8405045e30b410b821907be0f9404386630022037423780e50c720d9c0164087880a167405b85d9070a2134429863110821fe4402813f01b101e60008aa7063a0ca4303832b1252265c473808700f2073c3b08987012e11343728d9d00fa024417180c10cc603ec11b869b018602e419e829701ca0d9a07dc4050be607740728909005a01841e080650e4a1f1c2a881fc8183000403983c101ca00b204bc09701531b8c1a14097863a1d844c3832912520cac47381830c0e2ffc60d864f054e17440e88a4708ba018453640878c0e0c74087815d080d01e618e824e80eb005c08b405d863600ba01cc6c504f900be4c083b31319003e191800e803f007c508402991fe041446f400f80720c8c000802316ba017417b82f9064e0064007822305322bfc0cf853305ca0032007c05d05ee0be435e83270032081417a86b7001e1b24266830b005e095c1a286891ac60c4a007c05d05ee0be4193801905ea0bcc35b86bb01f6003c272802911ce07fc08e85350a8e0d0c006402989ca017417b82f9064e006410282f305ea1adc07d83ab001e22dc1fd802f00f20c9412b809700ea0d4401481230e4901e602e82f305ea03ec007828f0151017602e810b010e03ec1938079064a030418d81150ec20476007809703f20d7208ac28f0239030635a82a306e6099c1cc4079822a017408586bf0dc6030403c4097812e1172060c1f9040501e6007808700ba01e414786bf0dce03ec18d80a880f3017435f86e70dc60454193810b010e03ec1d5800f06960c5c18d830d040a006400a80a90a8e01e40a5814902c606c404980c1048d0456193805d0216003c1548114823b0c5c15b830c822b04543718d57022f00540068018822b020c310838e82171b94541408784461b6c14c8aff033e14cc172808280bb03ec011805d053209c4181820e80bb0c6c07d800f010e0a3c02082a3064e1ae435983ab015207e4192805d031624244ca8105130e060c2f984050216064c3ee87e10996133c42587f50d8e1714662410b8e62062453e83bf06f61c942a8860704f6122441b40a988ba0c9c3b08325012f062c484809701521cc44ca40a992121b144ca811d08a6316436988ab1306239c4c88987030617c420280a9115e095204bc7df14ba26546708a5e810f1ae435980fb001e0d2c1868097089a021c31382fd0e4103ee192804480330064439400f82160254116800f051e0c6c484814f02160c9419383230002062c38380950d9217b418d838711ce22ac4c1899103021d844c3818301020f6c2688369194607341ba4081880a1674362841905de) (ReplayFast.packedGroup 6 0x7c01e80010122183c00480610e6200540078313004a089c34d80410c5e10ac0b383db013a00fa00ac011000200243b08b0109de01843988047003e00f4048860f00b600940f58051034218e41e7801511ee00fc25483db0b6e2c6c215845d005e01040374015802200040048731003e07fc04e8793002a1b2c1f1406191fe006c50a4051960213bc008805b004a00043b080470122183c004825f04021a6c0c582c300a200ba02dc761160213bc008805c808f00f40048b0100f213bc048860f0ec200440008047066e080434d804105860c4c21583ed00ea017402ac6e5002200040c58009004a0cbc02886ff01ae2bac29b82cc80a3014422e8b3b14721f844408055003634f450a405591fe07d447b4047807a2c040088001001201e4277860f0ec218bc32782370c9a01d43728047004a02dc02a88ff11ee00fc398851d07b61be4215887b080601041098d0f0aa20f8a02ac76100220004277860f001207fc00d809d065e285413d80511b4a2cda01fc8ff11ee1cc428e84a9007d011e326862f007a2c04008800109de183c3b08009064a0b2c18d815d003612a402088ff08561cc428e8aa4807f206c260403d96020044000800900f213bc3078761008e02f411386990d3618bc01f864f046e193403a803d04f600bc37286c5063600940ee805108ba0ba459d87bd0f8628e410987490fc2090412485d500aa1544392837b17d615e41da405589b2343c35388f7166e2852028c6e505f60e6c03f8725051a141c28280ae807f13bc048876100120044000801f007e1c640d0871f0a0e141401e804306360094316845d05f62d141ac834e80870044017403f8ec20044000803d005e0c6c012862d08ba1b9c5c7403d8122024c01f805b0315005600f818b0c72059a004c0610022005401280510462010c197805500120e541d0821f01062a9c01e801f11f6098c0a88145055d02d60ee82c90153092422787a2807b005400880510462010c197805500120e6c22e802500021c1c316803d0062054c31c88fe807b00440008015004a01440218055001208c419783a3073611741ca821f010602a4316862f06ea06ac01e871f06760d7c03a40a994d61f0c52487bd109618b431781e50b3a02dc3838071091623dc01881ab0cc602aa041c015002201441188043065e01540048395043e0e6c22e83a3061e009400086c7012a02a405f808310aa1f1c05a8a6b0626098400f408380e202dc041801f0b3a18b4055862f0cc60f5a041c07106f602dc13d80c10cc619c438f80ab0106166c35f813709fe0b7c0bb823704960ed2060c72107ae069c3208074817f014402a80110002010c04a807101521b1c00a802504620cbc004839b08ba0ba41ca830f016e08ac05a8855017e02ac33183d70c5e193c237801e817f11042cd859d0d7e007c25c864f041a172a05ac1dd0ce502ae2f98d28815302543638015002201441188043065e01540048395004a000437186e50e3600f403a80c50c9e007a02ac0510462009c11683f100ad002600482c10086004400080550dca01d40548aa7003e05d44ee40a98022000402182c10dca01d40d286b70d66002400a805104620cbc3638095003e193c2e4869b0b961a4423482b303821c6416f831902ca0e2202ac0090582010c0288015004a004400087230e4a198c33c8551034e06fc03a80a100aa1b1c04a822b00c601c6478801b13d5018e2f980b7080a07f43e38a750d5a1abc6d74055834a010c00a802500222a9c47d801f02ea0abc0a2826280130b040218051002a009405b8011000216742f8803d0e461c9433181a7037e0154004845d14d6018c3de40098022000402182c1002a0094028803d0e4a069c03a87230cf206fc0508231065e0bec03280090d8e025412e80ff0456035c146807103760c6411a819080cb0bec1a4816b025100261608011000200540128051008600f4391872504620cbc17d8009034e06fc02a86790142087c33185f103ca02ac1578065028a0aa432980a88157005400880510462010c19782fb00020094160803d0e4a16d40b6805f0d7d02a6146816880bf02fc0474009834e06fc02a86790142087c3318011000200540128051008600f42f881e50462020c36486890d0201940fd817508e2031c25c800900bd01962ce80b7055e02d423a83db0b7e20fc031c84b1a51015633c80a1043e014400a802503ca1674008823100860cbc00088f10a4e006c4f5809502ea1b2415784cb0d02051425384b5032e04bc08189f3053e049201ec1e50b3a1ad436586e70dca1174535862d15fa1ef43e1884b149200f44788527003601544f5403d8be207942ce85bf08b202dc144803c80ab02540ba84ca807b16742f8803d080a1ebc2ec82170c2e1092021c051002a009400880010642032c1168a7b0be6010c02a859d03ca018c36586db0dce1174032862d15fa1f0c4c188ab132a18c431b84af0962292400b840f05121d02031c2c10e461c9433c81a7037e0664050821f00c501560658aa70365010e0658321002a009402186e30dca1c7402a80ab0569010e02880cb045a29ec5538321002a009400880430152110c4c880c1019e1aa406e83930352087c157850f021a265407b812707dd033e2ce85f314e611bc3de862f0c72028c4ca83af131903060288015004a0c840658aa7045a)) (q (ReplayFast.packedGroup 6 0x18c421b8a390fbe22046488229077100ce39880250842091428f851301d217cc029818f016e101402c804f03fa0fac3e380fd01a229ac21c8c84805f27cc02685f3080a112a015c9f30056288a014c0150016002400880010dce00bc18f839b1b7601bc17d82c10e4a198c2a88029006a0c6c019803d00be2d1408584b5034202cc0b8829e807b0e6c373829100c900ce04e80250066018c4f940338e62027404f87df01d2036c51a884114ba29d43e781b905d62c5446789d70a3e1cec0194035801200440008029031e1b9c017839b0e4a15446dd866300de0c7c00a800b154e181c18d809d004a02dc01a82c903ba00f4398809f01d21f743ef87e10fca036c1098a3514ba1dec41c8a751a8e31842bf84870d5e0bac289843f079a136201ec9f300a617cc20282490f5607f201ac39b00de1b9c032818f0e4a15446dd867905f608dc1488233042a064466180f902d605c4141843b0d36133c24483db006a27cc02985f3080a0bba01ac18f0e621604418821301ca0552014c6e7005e0e6c39285511b76198c037831f002a002c0048011000223c44708035063600a4012806500c60a4201ac8e10be623fc3988dbb0cc623ec01a81e1175618e435483a914ea0c6c012403591f6167447085f30e6223b444b800f004a02dc5dd87b9090a2134055402f91ce00bc00a800b0012004400081ff008a062c4ca87310062003c05689870592063c02985f301bd00c6008800103fe0cba017c01500160024008800111ce07fc022818b12122654017800f01ca0092017c9870e62148c04f87df14ba1be431e863511561f9441c87e10f4a0b240c7812d1b9a29dc10c898310c5005612980110002005422e8031005e1c1c053803d0966113401a835b004a1b6c0ff804514da0e6c17d8b4500be1c9201ec0110002005422e8031005e00f401f865300e900f636d8343001100d60088001002a1174018802f0db62bfc37f819f0a66190c03a40318db60d844f0801b024100be008800100ba0094017809d04a500be118832f006a006c70840158db6002c004801100021c1c017831f006a006c01e8015127200c4021cc4b154d00c600d84ab003e00c40728a90807b00bc18d802f063e00440008035031600940048079007e004400080450e0e029c005803c807f1c1c6f6819700e900f6174862f054a08742f98053016900be19886db0016002400880010e0e010c0538079080e00bc012803d01de009c14e8293008a05ec11083a4807b1c1c473899102620274018836514d900be3838043014e002c004801100020c9400782d306e2062c16489090312261c4738991130617cc02981e11cc633d405282430f520df410b8abf01c6105a00ac00b00120036625822c8017004400087610a3600240058497094201e403a86e5001a0e54017400d85821c8c39280750cf215a4050400b8a3600340088001002a00f422e800b0c1e1d8400480610e621b4c01f832503fe2c5c012889711da23dc0508179029a221c07980e10fce1f1c03682c4807f004400080090ec200540308731001a00f422e818b007e1f7c51a8a5d167608e4255403f8e62114c04f889711da23dc017831b008e009201ec00d002a002c3078761002200043738393032a0b041f4872502e205bc2b48041007a018403a803f0d36193c235801f0856014414f802e80a300240088001064a07fc01288f702860b9c126802e807f002c373839307d206543928041007a004400082c10ad201d43b080150c1e1004006800905aa07fc01f8251085500fe03083db07da00fc31c801e807b1b9c005839307d201043078401001a1d84008832d09de0b54553842f036e10a2006c00b0c1e1d840088001007a0aec11b82a900a21b9c1c9819507d21c942b48075001a01042778d9f0851014628d845d001e00941748011002a00f41548237057618bc3b080b70016183c004800100c2007c03a87310da613cc3728a37080221ec44380a10f9231543e3814d0ad2291c535872503b6363c04e806906f623dc1368334807b183c34d831305b21d8400a800b0012004428d814d0586003c012800100c20cbc0c58395007a225c47688f7008e117437382fb05060bfc392812b0165011e39881f5110e03843f387c70282291a01ec731003634f446389cf0fba1f7c3e48a3514ba039448c828508ba007636982e9146e291c570851f0a26033200ac60f0022000436d8b330d9213bc00a800f054a0d5c180802515d60b7419780350036039429040158016183c36d840101421b24277801116661d8400a869b00fa0b5200ac6db0022000432980750ad21c941d1802e8017183c3b08009002200040488b0109de01e401e8047003e005436d8051001618bc3298075003a089c020859d08560f6c08c80c7035e09e42398361004a11740f5820b0b810076008800100122c0403c84ef002a002c32980750c1e024402886db0ec2011c00f803d01260b0c1708685031601cc390837b0a0e141402a805700b6071c04c826f003a25ac18d803508ba00940c786a314d5016e36d8d0305e201ac0e4405589de0104215802f027a0c3c681400b8c1e024400a80510db6011c01e8009160201e427787610022000419b82010d361bfc5758041058610ac234811f00ea002c02a84ff011e0c2c35f405186260a9434d40158ec22c042778011008e) (ReplayFast.packedGroup 6 0x17b43078929130e005c00f8991132e20fc411859d0c720f3c237884b01561abc202870b09b1007e52480168037001c183832f001a03b404281ce802f1f3c4c84013802a00041918135002a004c0004015800e000c1c3829a8017001c001800a802700341c3801181da073a006c0070006070a005c08b0135002621a8e090555001e001832b0002008c5a64003801a000c193802480070084001800d064224a2001c0070db6000c00d8011002e0024075800b14f60032008c00d002a0042003c0210016101c00880170012001c22e86e70006006c006833f0026147406a8a7a802727cc075894080230034013832d00ad001e00880010012005c25480030036002c2038225000e004c4ca400785d202dc39886d30a3a219a001c00300220004003845d001a0c8406e80170976039c05b800b001212a44c388ab132a338420287310a3a22bc248886701c203cc00f400380220004004800b002e003425d80e7065a0c8400380030db60d540a5400381ba01e44c389290be6000c078899512121b6c6728c3a800f0024006807906420cb400b84bb01ce002c00880010dce261c4948007005226540a3814a805317cc398851d00061ab458a80a310f5001e00683210dce181c00b802b01e224240ce8291005221c435d82090202001a015c11104e500a6303823706ba06142e44021865a003200fc3dd07f9006e0d9800c802f003400d84e906422a9c4c8800d0642002c4c3801b001a0c841968929001a13a4116801f0f5e213442088550f8e167419380250d9217b4190801100020794121822f14d616fc164803708ba0f2c1b680171329007e0048079001a0c9c01284e9045a0c8400f8021005218bc318899502622baa014c1e5080a0a042378385107e1abc06e866304261b9c15687208043025c006401f801a0cb41908327004a007c0f28928803f0034196832112521c1c004800d09d208b436485ed064e009405b832d064200844c1859d080a00ac00f84b105da00ec10c846f06121ef43e282130ff20d1c1cf8e44803f00ec202859d0e76007c42e8281107e212c014402b87ca30b40258928803f00ec202859d0e76007c42e8b8710461fdc014c48d0bb1008610b8928803f10fc2188c2b073d006e009898c802b068c11640138642003600580090022000400a801300e20184398800d0056006c47b84ab118e273c49c818f00a617cc0af802901ca2464010845d0dce0a44017801f0f72263424281290ef22eba017c0090026006c255800b0b6a021a010c021148d00a600880090026006c255802b1272002c0f28043003d006e0088001003600a2015c011000207fc014c01311ee23b400680110002002400a80610e62002c0388c4b154e00e400f400d8012004c005800c802700a4009803111cd00a6009802908ba0054005800900220004192800f008a062c4ca82c90e62261c4738983030617cc0c7809f0842101456e8b6b0fc2074c0ef87f5027e105a009c31b063e0114014845d0022000400a84bb0016002401282e90316004c44b88f111da23fc2f980030042291c0e881e303aa2eec0838273020a0fec1d680c901e9008639880b70f7a28e442587e11102114c62c88b115c228dc205851f0a26103c30b85a30155000e0ee82c906121f0c51c87490fc2000c1244013863e00440008025031600a422e82e9002a002400981dd00422efc04f40218022000418f80450592077400589f300a617cc0544013863e00440008025031600a422e801500160024009860700f200840048aa700f2181c11b8233011212ec07289210906133c5ff83fb0dca08ec1d886bf042a0c4c05085c704ea1a6c05c82948043063c17480b709761cc436980210f92315401587df14ba2b8451b851f007900ae398818f08a6324469e8c59077209ec024837b091220d42c085510e4a184c372808d00e9008639885b5031e1ddc3de87dd0fe221ec6308a4701b6114c6488d3d18b22b84204814104f608f428f87ed079a271c2448020802700240088001031e0c7c012818b005211740058045002a00ac2a8802f0cc619e4019873101b6004c3bb87bd0fba31845238a6b08a6275c0a04013831e00d4174805301b603a407285f30da61cc42a88ca3016e1f2462a803f06f60dfc39286b50dca01d422882a900261f7c52e86f315c200f62898046802700d42f987310842063c6488d3d058601244408ae10a1e133c1ed862507ee00f400983ad119e06d40ec40498ef628e4630817c808f039417487df0fc228d43bd8a4718c2033201fc6d30e62063c53782bd066a1f8427d81590fea086c20f4033816e27cc511804d0b3a1ef442580aa805f328c39087270dca0e541038074805700540128009002200040c7831f031600a422e82e9016e01140058707005e00cc4f988d713be288c026802b00a617cc23780810f7a0b3c163861707be084c1f340338cc6002400880010052117418f818b00f2063c39886d3152a143c28f8513006600fc1bd87230d6a1b9426780750d8e11841548690807f1b4c398818f05d202dc53782bd0fba1f7c30b8c55146a10f4523403395960124656820704b500be012818f08ba00bc39886d3006a014c2f98033152a1ad428780e9099e0f6c01e88cf13ae101402780d105dd00f62ce81e515b229aa01ac6d30e62063c17488bd138e27bc10e81e514d6))) (q (q (ReplayFast.packedGroup 4 0x14c11f80050c6e18c4058851310c611142c0400f9a7a1f7c004c0db0e6228d452e813b00110036005800306460c7409a800f002204cc00683ab132e00b44c8836706d60a2c0d64011863a0c8c09a800f0266003400f80c30756002c00186070396265c0168995078a0d4c1b386cd0e5611740ee83090f7a28e4547888118662ed451b400f801e001c18e8323026a0394473400f863a2422006c3ab01ba2e74016400b801a002c007813500260044009831d0016003c09a800d002a054453640158016003c09a800d012a004c18e8003099629b403b82d7068205cc0e240138016003c09a801b001a001c001800100460a6c00a8943144a025405d87610be207942ce89f500a610140728c2d0936248a005c0070006005c0058001004611fc14d400b80360084009860f0082002a009c01b063a24a418e801b0042005c4ca8013064604d45cd8987064604d418e800d0be6014c4c884050b3a03b461681cf07b6025407b8b19099209fc35a847a804302ec00fc1cf064604d4076800c802f005c00f8135001a02ec001800705360044000401f800e000c191822d03d2000200bc01b0006005c0a781348037001c001861106520004042829a802f004c00680070006005c18e800102fe008c14d89430ec227d4029815a802f004c05b80030036) (ReplayFast.packedGroup 3 0x1c118832f000a05fc14d802b06c6003c104831511920062008c73100390026001800d0002008c03d8a2b026a02dc00587310266001c480818f13c6236c53783bf06f60a840048231013e3244197800f08ba0ba43698c5b02fa10243de8a390f061f2444089a1069a28dc30d8619067229e4069811a801f000c006800502fe00ac00380010536008c17d830506c60a4470d828704122ffc1cc84ce80130034000802300062932002c00b001a0004001802300f6001c000802314561cc4480818f13c6236c4cb831f0636250c09a800f05920b1c00487df0ef220cc1678a6f000a044c02483f9110235fc114400583ca)) (q (ReplayFast.packedGroup 2 0x1449180071202002407281348013000c0a74005801a0004001802316ba000c00680010046293400487df14ba28d4001800d0002008c03d8a2b026a002c39880071202278c46d8067000a29d46a386a908590016005800d0002000c01188db13c604cc03d8a2b026a00243ee87c90fbe28d452e801108ba) (ReplayFast.packedGroup 0 0xc00680010046))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1723948 : (runProg 6 (evenMask 217) (s1723948,get4 s1723948 0) p1723948).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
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
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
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
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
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
  intro h10 h27 h28 h30 h43 h44 h58 h92 h120 h122 h123 h124 h128
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u74 := (R u10 Z440 10)
  have u37 := Z1871
  have u101 := Z1872
  have u107 := (R u43 Z2170 43)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1723948 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3665,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z904,Z4121,Z904,Z904⟩,Z1763,(R u120 Z2680 120)⟩,⟨⟨(R u7 Z305 7),Z3876,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1103,(R u101 (R u71 Z1988 71) 101),(R u120 Z2886 120)⟩,⟨⟨Z531,Z3959,Z531,Z531⟩,(R u121 Z1279 121),(R u101 Z2310 101),(R (R Z3207 u122 122) u128 128)⟩,⟨⟨Z770,(R Z4035 u27 27),Z770,Z770⟩,Z1557,(R Z2460 u44 44),Z3439⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3719,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z950,Z4153,Z950,Z950⟩,Z1846,(R u101 Z2729 101)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3900,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u7 Z1137 7),(R u120 Z2056 120),(R u57 Z2921 57)⟩,⟨⟨Z628,Z3978,Z628,Z628⟩,(R u124 (R u92 Z1430 92) 124),Z2344,(R (R Z3258 u123 123) u128 128)⟩,⟨⟨Z797,Z4054,Z797,Z797⟩,Z1597,(R u57 Z2497 57),Z3508⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3776,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z991 u28 28),(R u101 Z1891 101),(R u120 Z2780 120)⟩,⟨⟨(R u71 Z368 71),Z3918,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1177,(R (R Z2138 u44 44) u58 58),(R u57 Z3010 57)⟩,⟨⟨(R Z699 u74 74),Z3997,(R Z699 u74 74),(R Z699 u74 74)⟩,Z1489,Z2370,Z3327⟩,⟨⟨(R u65 Z840 65),Z4074,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u92 Z1633 92),(R Z2566 u58 58),Z3566⟩⟩,⟨⟨⟨Z192,Z3824,Z192,Z192⟩,(R Z1049 u5 5),(R u101 Z1932 101),Z2804⟩,⟨⟨(R u10 Z450 10),Z3940,(R u10 Z450 10),(R u10 Z450 10)⟩,(R u120 Z1227 120),(R (R u43 Z2195 43) u44 44),(R u121 Z3138 121)⟩,⟨⟨Z728,Z4016,Z728,Z728⟩,Z1536,(R u43 Z2401 43),Z3385⟩,⟨⟨Z877,Z4100,Z877,Z877⟩,Z1726,Z2633,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3689,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z909,Z4129,Z909,Z909⟩,Z1814,(R u120 Z2685 120)⟩,⟨⟨(R u7 Z315 7),Z3880,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1109,Z2011,(R u120 Z2892 120)⟩,⟨⟨(R u10 Z547 10),(R Z3963 u27 27),(R u10 Z547 10),(R u10 Z547 10)⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),(R u101 Z2320 101),Z3218⟩,⟨⟨Z774,(R Z4039 u27 27),Z774,Z774⟩,Z1580,Z2465,Z3449⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3745,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z961,Z4161,Z961,Z961⟩,Z1865,(R u101 Z2742 101)⟩,⟨⟨(R u7 Z339 7),Z3904,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u7 Z1146 7),(R u57 (R u43 Z2067 43) 57),(R u57 Z2925 57)⟩,⟨⟨Z635,(R Z3982 u27 27),Z635,Z635⟩,(R u124 (R u92 Z1438 92) 124),Z2349,(R Z3263 u123 123)⟩,⟨⟨Z802,Z4059,Z802,Z802⟩,Z1605,(R u121 Z2519 121),Z3514⟩⟩,⟨⟨⟨Z155,Z3783,Z155,Z155⟩,(R Z996 u28 28),(R u101 Z1898 101),Z2786⟩,⟨⟨Z387,Z3922,Z387,Z387⟩,Z1193,(R Z2164 u122 122),(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128)⟩,⟨⟨(R Z703 u74 74),Z4001,(R Z703 u74 74),(R Z703 u74 74)⟩,Z1496,Z2374,Z3335⟩,⟨⟨(R u65 Z851 65),Z4080,(R u65 Z851 65),(R u65 Z851 65)⟩,Z1659,(R Z2588 u122 122),Z3589⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3835,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1058,(R u101 Z1936 101),Z2824⟩,⟨⟨(R u10 Z454 10),Z3944,(R u10 Z454 10),(R u10 Z454 10)⟩,(R u57 Z1242 57),(R u124 Z2265 124),(R u121 Z3149 121)⟩,⟨⟨(R u71 Z740 71),Z4020,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1541,Z2424,Z3395⟩,⟨⟨Z881,Z4104,Z881,Z881⟩,Z1737,(R Z2644 u123 123),Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3696,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z914,Z4134,Z914,Z914⟩,Z1824,(R u124 (R u120 Z2691 120) 124)⟩,⟨⟨(R u71 Z320 71),Z3884,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1123,(R Z2032 u56 56),(R (R u120 Z2906 120) u128 128)⟩,⟨⟨(R Z594 u74 74),Z3967,(R Z594 u74 74),(R Z594 u74 74)⟩,(R u92 Z1369 92),Z2330,Z3232⟩,⟨⟨Z778,(R Z4044 u27 27),Z778,Z778⟩,Z1586,(R Z2482 u128 128),Z3477⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3758,(R u65 Z71 65),(R u65 Z71 65)⟩,Z970,(R u37 Z1873 37),Z2758⟩,⟨⟨(R u7 Z344 7),Z3908,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u71 Z1163 71),(R u57 (R u43 Z2080 43) 57),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R Z651 u69 69),Z3986,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1447,Z2359,Z3280⟩,⟨⟨Z809,Z4065,Z809,Z809⟩,Z1616,(R u121 Z2532 121),Z3524⟩⟩,⟨⟨⟨Z160,Z3789,Z160,Z160⟩,(R u92 Z1013 92),Z1905,(R u120 Z2792 120)⟩,⟨⟨(R u1 Z402 1),Z3928,(R u1 Z402 1),(R u1 Z402 1)⟩,(R Z1205 u56 56),(R (R Z2169 u74 74) u122 122),(R u57 Z3111 57)⟩,⟨⟨(R u7 Z710 7),Z4005,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1528,Z2382,Z3357⟩,⟨⟨Z864,Z4086,Z864,Z864⟩,(R u37 (R u1 Z1678 1) 37),(R Z2593 u122 122),Z3608⟩⟩,⟨⟨⟨Z288,Z3841,Z288,Z288⟩,(R Z1073 u69 69),(R u101 Z1940 101),(R u120 Z2834 120)⟩,⟨⟨(R u10 Z459 10),Z3948,(R u10 Z459 10),(R u10 Z459 10)⟩,(R u57 Z1254 57),(R Z2271 u107 107),(R Z3179 u58 58)⟩,⟨⟨(R u71 Z749 71),Z4024,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1545,Z2435,Z3424⟩,⟨⟨Z891,Z4109,Z891,Z891⟩,Z1753,Z2651,Z3652⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3712,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z924,Z4147,Z924,Z924⟩,(R Z1842 u44 44),(R u37 Z2706 37)⟩,⟨⟨(R u71 Z328 71),Z3896,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1127,(R u120 Z2051 120),(R (R u120 Z2910 120) u128 128)⟩,⟨⟨Z611,Z3971,Z611,Z611⟩,(R Z1393 u123 123),Z2339,Z3251⟩,⟨⟨Z791,Z4050,Z791,Z791⟩,Z1591,(R Z2487 u128 128),Z3488⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3762,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z977,(R u37 Z1883 37),Z2771⟩,⟨⟨(R u71 Z364 71),Z3913,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u71 Z1171 71),(R Z2112 u107 107),(R u121 Z2942 121)⟩,⟨⟨Z680,Z3990,Z680,Z680⟩,(R Z1472 u30 30),Z2366,Z3321⟩,⟨⟨(R u1 Z817 1),Z4069,(R u1 Z817 1),(R u1 Z817 1)⟩,(R (R Z1629 u28 28) u30 30),Z2560,Z3534⟩⟩,⟨⟨⟨Z185,Z3818,Z185,Z185⟩,Z1028,(R u37 Z1911 37),Z2796⟩,⟨⟨(R Z436 u74 74),Z3936,(R Z436 u74 74),(R Z436 u74 74)⟩,(R u120 Z1221 120),(R (R u43 Z2191 43) u44 44),(R u57 Z3118 57)⟩,⟨⟨(R u7 Z720 7),Z4010,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1532,(R u43 Z2389 43),Z3375⟩,⟨⟨Z869,Z4092,Z869,Z869⟩,(R u101 (R u65 Z1704 65) 101),Z2615,Z3612⟩⟩,⟨⟨⟨Z293,Z3868,Z293,Z293⟩,Z1089,(R u37 (R u7 Z1962 7) 37),(R u120 Z2841 120)⟩,⟨⟨Z493,Z3953,Z493,Z493⟩,(R u121 Z1271 121),(R u37 Z2285 37),(R (R Z3184 u30 30) u58 58)⟩,⟨⟨Z761,Z4029,Z761,Z761⟩,Z1552,Z2445,Z3433⟩,⟨⟨Z897,Z4115,Z897,Z897⟩,Z1757,(R u124 Z2675 124),Z3658⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3666,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z906,Z4122,Z906,Z906⟩,Z1765,(R u124 Z2681 124)⟩,⟨⟨(R u7 Z306 7),Z3877,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1104,(R u101 (R u71 Z1997 71) 101),(R u120 Z2888 120)⟩,⟨⟨(R Z541 u107 107),Z3960,(R Z541 u107 107),(R Z541 u107 107)⟩,(R u121 Z1280 121),(R u101 Z2311 101),(R Z3209 u122 122)⟩,⟨⟨Z771,(R Z4036 u27 27),Z771,Z771⟩,Z1562,(R Z2461 u44 44),Z3443⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3721,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨Z952,Z4156,Z952,Z952⟩,Z1849,(R u101 Z2732 101)⟩,⟨⟨Z334,Z3901,Z334,Z334⟩,(R u7 Z1139 7),(R u120 Z2057 120),(R u57 Z2922 57)⟩,⟨⟨Z629,Z3979,Z629,Z629⟩,(R u124 (R u92 Z1433 92) 124),Z2345,(R (R Z3259 u123 123) u128 128)⟩,⟨⟨Z798,Z4055,Z798,Z798⟩,Z1598,(R u57 Z2499 57),Z3509⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3778,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z992 u28 28),(R u101 Z1892 101),(R u120 Z2781 120)⟩,⟨⟨(R u71 Z369 71),Z3919,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1182,Z2144,(R u57 (R u43 Z3011 43) 57)⟩,⟨⟨(R Z700 u74 74),Z3998,(R Z700 u74 74),(R Z700 u74 74)⟩,Z1493,Z2371,Z3328⟩,⟨⟨(R u65 Z843 65),Z4077,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u92 Z1637 92),(R Z2567 u58 58),Z3568⟩⟩,⟨⟨⟨Z247,Z3825,Z247,Z247⟩,Z1051,(R u101 Z1933 101),Z2806⟩,⟨⟨(R u10 Z451 10),Z3941,(R u10 Z451 10),(R u10 Z451 10)⟩,(R u120 Z1228 120),(R u124 Z2261 124),(R u121 Z3142 121)⟩,⟨⟨(R u71 Z733 71),(R Z4017 u27 27),(R u71 Z733 71),(R u71 Z733 71)⟩,Z1537,Z2406,Z3386⟩,⟨⟨Z878,Z4101,Z878,Z878⟩,Z1727,Z2636,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3690,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z910,Z4130,Z910,Z910⟩,(R Z1817 u107 107),(R u124 Z2687 124)⟩,⟨⟨(R u7 Z316 7),Z3881,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1113,Z2022,(R u120 Z2895 120)⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z3964,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,(R u92 Z1315 92),(R u101 Z2322 101),Z3219⟩,⟨⟨Z775,(R Z4040 u27 27),Z775,Z775⟩,Z1581,Z2466,Z3458⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3746,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z964,Z4167,Z964,Z964⟩,Z1867,(R u101 Z2745 101)⟩,⟨⟨(R u7 Z341 7),(R Z3905 u27 27),(R u7 Z341 7),(R u7 Z341 7)⟩,(R u7 Z1148 7),(R u57 Z2070 57),(R u57 Z2926 57)⟩,⟨⟨Z637,Z3983,Z637,Z637⟩,(R u124 (R u92 Z1439 92) 124),Z2351,Z3267⟩,⟨⟨Z804,Z4060,Z804,Z804⟩,Z1606,(R u121 Z2523 121),Z3515⟩⟩,⟨⟨⟨Z157,Z3784,Z157,Z157⟩,(R u92 Z1001 92),(R u101 Z1899 101),Z2788⟩,⟨⟨(R u10 (R u1 Z389 1) 10),Z3925,(R u10 (R u1 Z389 1) 10),(R u10 (R u1 Z389 1) 10)⟩,Z1194,(R (R Z2166 u74 74) u122 122),Z3105⟩,⟨⟨(R Z704 u74 74),Z4002,(R Z704 u74 74),(R Z704 u74 74)⟩,Z1497,Z2375,Z3337⟩,⟨⟨(R u65 Z853 65),Z4082,(R u65 Z853 65),(R u65 Z853 65)⟩,(R u37 (R u1 Z1666 1) 37),(R Z2589 u122 122),Z3591⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3837,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1060,(R u101 Z1937 101),(R Z2829 u56 56)⟩,⟨⟨(R u10 Z455 10),Z3945,(R u10 Z455 10),(R u10 Z455 10)⟩,(R u57 Z1244 57),(R u124 Z2266 124),(R u121 Z3150 121)⟩,⟨⟨(R u71 Z742 71),Z4021,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1542,(R Z2430 u107 107),Z3397⟩,⟨⟨Z882,Z4105,Z882,Z882⟩,Z1749,(R Z2645 u123 123),Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3707,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z916,Z4135,Z916,Z916⟩,Z1825,(R u120 Z2692 120)⟩,⟨⟨(R u71 Z321 71),Z3885,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1124,(R Z2034 u56 56),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨Z599,Z3968,Z599,Z599⟩,(R u92 Z1372 92),Z2332,Z3233⟩,⟨⟨Z780,(R Z4045 u27 27),Z780,Z780⟩,Z1588,(R Z2484 u128 128),Z3479⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3759,(R Z87 u74 74),(R Z87 u74 74)⟩,Z971,(R u37 Z1874 37),Z2760⟩,⟨⟨Z360,Z3909,Z360,Z360⟩,(R u71 Z1165 71),(R u121 Z2096 121),(R u121 Z2939 121)⟩,⟨⟨Z652,Z3987,Z652,Z652⟩,(R Z1469 u30 30),Z2361,Z3317⟩,⟨⟨Z810,Z4066,Z810,Z810⟩,Z1626,Z2537,Z3528⟩⟩,⟨⟨⟨Z161,Z3791,Z161,Z161⟩,Z1019,(R u37 Z1906 37),(R u120 Z2793 120)⟩,⟨⟨(R u1 Z405 1),Z3929,(R u1 Z405 1),(R u1 Z405 1)⟩,(R u120 Z1212 120),(R u43 Z2183 43),(R u57 Z3112 57)⟩,⟨⟨(R u7 Z713 7),Z4006,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1529,(R u43 Z2383 43),Z3359⟩,⟨⟨Z865,Z4089,Z865,Z865⟩,(R u101 (R u65 Z1692 65) 101),Z2594,Z3609⟩⟩,⟨⟨⟨Z289,Z3854,Z289,Z289⟩,(R Z1074 u69 69),(R u101 Z1941 101),(R u120 Z2836 120)⟩,⟨⟨(R u10 Z460 10),Z3949,(R u10 Z460 10),(R u10 Z460 10)⟩,(R u121 Z1265 121),Z2276,(R (R Z3180 u30 30) u58 58)⟩,⟨⟨(R u71 Z751 71),Z4025,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1546,Z2437,Z3425⟩,⟨⟨Z892,Z4112,Z892,Z892⟩,Z1754,Z2657,Z3653⟩⟩⟩,⟨⟨⟨⟨Z35,Z3713,Z35,Z35⟩,⟨(R Z938 u27 27),Z4148,(R Z938 u27 27),(R Z938 u27 27)⟩,(R Z1843 u44 44),(R u37 Z2710 37)⟩,⟨⟨(R u71 Z330 71),Z3897,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1128,(R u120 Z2053 120),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨(R Z621 u5 5),Z3973,(R Z621 u5 5),(R Z621 u5 5)⟩,(R u124 (R u92 Z1424 92) 124),Z2340,Z3252⟩,⟨⟨Z794,Z4051,Z794,Z794⟩,Z1592,Z2488,Z3500⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3763,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z982,(R u37 (R Z1888 u5 5) 37),Z2772⟩,⟨⟨(R u71 Z365 71),Z3914,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u71 Z1172 71),Z2117,(R u121 Z2943 121)⟩,⟨⟨Z681,Z3992,Z681,Z681⟩,Z1477,Z2367,Z3322⟩,⟨⟨(R u1 Z823 1),Z4070,(R u1 Z823 1),(R u1 Z823 1)⟩,(R Z1630 u30 30),(R Z2562 u58 58),Z3550⟩⟩,⟨⟨⟨Z186,Z3820,Z186,Z186⟩,Z1032,(R u37 Z1913 37),Z2797⟩,⟨⟨(R u10 Z443 10),Z3937,(R u10 Z443 10),(R u10 Z443 10)⟩,(R u120 Z1223 120),(R (R u43 Z2192 43) u44 44),(R u121 Z3132 121)⟩,⟨⟨(R u7 Z722 7),Z4011,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1533,Z2392,Z3380⟩,⟨⟨Z873,Z4093,Z873,Z873⟩,Z1712,Z2618,Z3613⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3873,(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z1097 u30 30),(R u37 (R u7 Z1971 7) 37),Z2843⟩,⟨⟨(R u43 Z497 43),Z3954,(R u43 Z497 43),(R u43 Z497 43)⟩,(R u121 Z1274 121),(R u37 Z2291 37),Z3193⟩,⟨⟨Z764,Z4032,Z764,Z764⟩,Z1553,Z2449,Z3434⟩,⟨⟨Z901,Z4118,Z901,Z901⟩,Z1758,Z2677,Z3660⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3668,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z907,Z4123,Z907,Z907⟩,(R u43 Z1773 43),(R u124 Z2682 124)⟩,⟨⟨(R u7 Z311 7),Z3878,(R u7 Z311 7),(R u7 Z311 7)⟩,Z1106,(R u101 (R u71 Z1999 71) 101),(R u120 Z2889 120)⟩,⟨⟨(R Z545 u107 107),Z3961,(R Z545 u107 107),(R Z545 u107 107)⟩,Z1282,(R u101 Z2313 101),(R (R Z3210 u122 122) u128 128)⟩,⟨⟨Z772,(R Z4037 u27 27),Z772,Z772⟩,Z1563,Z2462,Z3445⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3722,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨Z956,Z4157,Z956,Z956⟩,Z1855,(R u101 Z2736 101)⟩,⟨⟨(R u7 Z336 7),Z3902,(R u7 Z336 7),(R u7 Z336 7)⟩,(R u7 Z1143 7),Z2059,(R u57 Z2923 57)⟩,⟨⟨Z631,Z3980,Z631,Z631⟩,(R u124 (R u92 Z1435 92) 124),Z2346,(R (R Z3260 u123 123) u128 128)⟩,⟨⟨Z799,Z4056,Z799,Z799⟩,Z1600,(R u57 Z2503 57),Z3510⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3780,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z994 u28 28),(R u101 Z1895 101),(R u120 Z2783 120)⟩,⟨⟨(R u71 Z370 71),Z3920,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1184,Z2145,(R u57 (R u43 Z3013 43) 57)⟩,⟨⟨(R Z701 u74 74),Z3999,(R Z701 u74 74),(R Z701 u74 74)⟩,Z1494,Z2372,Z3331⟩,⟨⟨(R u65 Z847 65),Z4078,(R u65 Z847 65),(R u65 Z847 65)⟩,(R u92 Z1643 92),Z2573,Z3569⟩⟩,⟨⟨⟨Z261,Z3830,Z261,Z261⟩,Z1053,(R u101 Z1934 101),Z2817⟩,⟨⟨(R u10 Z452 10),Z3942,(R u10 Z452 10),(R u10 Z452 10)⟩,Z1229,(R u124 Z2263 124),(R u121 Z3143 121)⟩,⟨⟨(R u71 Z736 71),Z4018,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1539,Z2411,Z3388⟩,⟨⟨Z879,Z4102,Z879,Z879⟩,Z1728,(R Z2641 u123 123),Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3691,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z911,Z4131,Z911,Z911⟩,Z1818,(R u124 Z2688 124)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3882,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1117,Z2024,(R u120 Z2897 120)⟩,⟨⟨(R u92 Z578 92),Z3965,(R u92 Z578 92),(R u92 Z578 92)⟩,(R (R Z1339 u74 74) u122 122),Z2325,Z3221⟩,⟨⟨Z776,(R Z4041 u27 27),Z776,Z776⟩,Z1582,Z2468,Z3463⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3755,(R u65 Z67 65),(R u65 Z67 65)⟩,Z966,Z1868,Z2748⟩,⟨⟨(R u7 Z342 7),(R Z3906 u27 27),(R u7 Z342 7),(R u7 Z342 7)⟩,(R u7 Z1149 7),(R u57 Z2074 57),(R u57 Z2927 57)⟩,⟨⟨Z638,Z3984,Z638,Z638⟩,(R u124 (R u92 Z1440 92) 124),Z2356,Z3268⟩,⟨⟨Z805,Z4063,Z805,Z805⟩,Z1614,(R u121 Z2525 121),Z3519⟩⟩,⟨⟨⟨Z158,Z3786,Z158,Z158⟩,(R u92 Z1004 92),(R u101 Z1901 101),(R u120 Z2790 120)⟩,⟨⟨(R u10 (R u1 Z392 1) 10),Z3926,(R u10 (R u1 Z392 1) 10),(R u10 (R u1 Z392 1) 10)⟩,Z1196,(R (R Z2167 u74 74) u122 122),(R u57 Z3106 57)⟩,⟨⟨Z705,Z4003,Z705,Z705⟩,Z1498,Z2376,Z3339⟩,⟨⟨(R u65 Z856 65),Z4083,(R u65 Z856 65),(R u65 Z856 65)⟩,(R u37 (R u1 Z1672 1) 37),(R Z2591 u122 122),Z3593⟩⟩,⟨⟨⟨Z285,Z3839,Z285,Z285⟩,Z1064,(R u101 Z1938 101),(R Z2830 u56 56)⟩,⟨⟨(R u10 Z456 10),Z3946,(R u10 Z456 10),(R u10 Z456 10)⟩,(R u57 Z1245 57),(R u124 Z2268 124),Z3158⟩,⟨⟨(R u71 Z745 71),Z4022,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1543,(R Z2433 u107 107),Z3412⟩,⟨⟨Z884,Z4107,Z884,Z884⟩,Z1750,Z2647,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3708,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z917,Z4138,Z917,Z917⟩,(R Z1839 u44 44),Z2700⟩,⟨⟨(R u71 Z322 71),Z3886,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1125,(R Z2035 u56 56),(R u120 Z2908 120)⟩,⟨⟨Z605,Z3969,Z605,Z605⟩,(R u92 Z1373 92),Z2333,Z3234⟩,⟨⟨Z787,(R Z4048 u27 27),Z787,Z787⟩,Z1589,(R Z2485 u128 128),Z3481⟩⟩,⟨⟨⟨Z88,Z3760,Z88,Z88⟩,Z973,(R u37 Z1879 37),Z2762⟩,⟨⟨(R u71 Z362 71),Z3910,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u71 Z1167 71),(R u121 Z2100 121),(R u121 Z2940 121)⟩,⟨⟨(R u10 Z663 10),Z3988,(R u10 Z663 10),(R u10 Z663 10)⟩,(R Z1470 u30 30),Z2362,Z3318⟩,⟨⟨Z811,Z4067,Z811,Z811⟩,(R (R Z1627 u28 28) u30 30),Z2541,Z3530⟩⟩,⟨⟨⟨Z162,Z3792,Z162,Z162⟩,Z1023,(R u37 Z1907 37),(R u120 Z2794 120)⟩,⟨⟨(R u65 Z424 65),Z3930,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u120 Z1215 120),(R u43 Z2188 43),(R u57 Z3116 57)⟩,⟨⟨(R u7 Z714 7),Z4007,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1530,Z2385,Z3372⟩,⟨⟨Z866,Z4090,Z866,Z866⟩,(R u101 (R u65 Z1698 65) 101),Z2604,Z3610⟩⟩,⟨⟨⟨Z290,Z3861,Z290,Z290⟩,(R Z1075 u69 69),Z1957,(R u120 Z2837 120)⟩,⟨⟨(R u10 Z462 10),Z3950,(R u10 Z462 10),(R u10 Z462 10)⟩,(R u121 Z1268 121),(R u37 Z2278 37),(R (R Z3181 u30 30) u58 58)⟩,⟨⟨Z754,Z4027,Z754,Z754⟩,Z1547,Z2438,Z3427⟩,⟨⟨Z894,Z4113,Z894,Z894⟩,Z1755,Z2663,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3716,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z943 u27 27),Z4151,(R Z943 u27 27),(R Z943 u27 27)⟩,(R Z1844 u44 44),(R u37 Z2712 37)⟩,⟨⟨(R u71 Z331 71),Z3898,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1129,(R u120 Z2054 120),(R u57 Z2919 57)⟩,⟨⟨(R Z625 u5 5),Z3974,(R Z625 u5 5),(R Z625 u5 5)⟩,(R u124 (R u92 Z1427 92) 124),Z2341,Z3253⟩,⟨⟨Z795,Z4052,Z795,Z795⟩,Z1594,(R u57 Z2490 57),Z3501⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3764,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z983,(R u101 Z1889 101),Z2773⟩,⟨⟨(R u71 Z366 71),Z3915,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u71 Z1174 71),(R u10 Z2126 10),(R u121 Z2944 121)⟩,⟨⟨Z682,Z3993,Z682,Z682⟩,Z1483,Z2368,Z3324⟩,⟨⟨(R u1 Z825 1),Z4072,(R u1 Z825 1),(R u1 Z825 1)⟩,(R Z1631 u28 28),(R Z2563 u58 58),Z3563⟩⟩,⟨⟨⟨Z188,Z3821,Z188,Z188⟩,Z1041,(R u37 Z1914 37),Z2798⟩,⟨⟨(R u10 Z444 10),Z3938,(R u10 Z444 10),(R u10 Z444 10)⟩,(R u120 Z1224 120),(R (R u43 Z2193 43) u44 44),(R u121 Z3136 121)⟩,⟨⟨(R u7 Z723 7),Z4012,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1534,(R u43 Z2394 43),Z3382⟩,⟨⟨Z875,Z4094,Z875,Z875⟩,Z1723,Z2619,Z3614⟩⟩,⟨⟨⟨(R u7 Z303 7),Z3874,(R u7 Z303 7),(R u7 Z303 7)⟩,(R Z1098 u30 30),(R u37 (R u7 Z1973 7) 37),Z2850⟩,⟨⟨(R u43 Z500 43),Z3955,(R u43 Z500 43),(R u43 Z500 43)⟩,(R u121 Z1276 121),(R u101 Z2304 101),(R (R Z3205 u122 122) u128 128)⟩,⟨⟨Z765,Z4033,Z765,Z765⟩,Z1555,(R Z2456 u44 44),Z3436⟩,⟨⟨Z902,Z4119,Z902,Z902⟩,Z1760,(R u124 (R u120 Z2678 120) 124),Z3661⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3670,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z908,Z4128,Z908,Z908⟩,(R Z1813 u107 107),(R u124 (R u120 Z2684 120) 124)⟩,⟨⟨(R u7 Z312 7),Z3879,(R u7 Z312 7),(R u7 Z312 7)⟩,Z1107,(R u101 (R u71 Z2000 71) 101),(R u120 Z2891 120)⟩,⟨⟨Z546,Z3962,Z546,Z546⟩,Z1288,(R u101 Z2317 101),Z3211⟩,⟨⟨Z773,(R Z4038 u27 27),Z773,Z773⟩,(R Z1579 u27 27),Z2463,Z3446⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z3724,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,⟨Z958,Z4160,Z958,Z958⟩,Z1856,(R u101 Z2738 101)⟩,⟨⟨(R u7 Z338 7),Z3903,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u7 Z1145 7),Z2064,(R u57 Z2924 57)⟩,⟨⟨Z632,Z3981,Z632,Z632⟩,(R u124 (R u92 Z1436 92) 124),Z2348,(R (R Z3262 u123 123) u128 128)⟩,⟨⟨Z800,Z4058,Z800,Z800⟩,Z1604,(R u121 Z2516 121),Z3512⟩⟩,⟨⟨⟨Z141,Z3782,Z141,Z141⟩,(R Z995 u28 28),(R u101 Z1896 101),Z2784⟩,⟨⟨Z386,Z3921,Z386,Z386⟩,Z1187,Z2154,(R u124 (R u92 Z3098 92) 124)⟩,⟨⟨Z702,(R Z4000 u27 27),Z702,Z702⟩,Z1495,Z2373,Z3333⟩,⟨⟨(R u65 Z849 65),Z4079,(R u65 Z849 65),(R u65 Z849 65)⟩,(R Z1656 u128 128),Z2577,Z3570⟩⟩,⟨⟨⟨Z262,Z3833,Z262,Z262⟩,Z1054,(R u101 Z1935 101),Z2819⟩,⟨⟨(R u10 Z453 10),(R Z3943 u27 27),(R u10 Z453 10),(R u10 Z453 10)⟩,Z1235,Z2264,(R u121 Z3144 121)⟩,⟨⟨(R u71 Z739 71),Z4019,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1540,Z2418,Z3390⟩,⟨⟨Z880,Z4103,Z880,Z880⟩,Z1734,(R Z2642 u123 123),Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3692,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z912,Z4133,Z912,Z912⟩,Z1819,(R u124 (R u120 Z2690 120) 124)⟩,⟨⟨(R u71 Z319 71),Z3883,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1121,Z2029,(R u120 Z2904 120)⟩,⟨⟨(R u92 Z589 92),Z3966,(R u92 Z589 92),(R u92 Z589 92)⟩,(R u92 Z1368 92),Z2329,Z3231⟩,⟨⟨Z777,(R Z4043 u27 27),Z777,Z777⟩,Z1583,Z2472,Z3469⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3756,(R u65 Z68 65),(R u65 Z68 65)⟩,Z969,Z1869,Z2753⟩,⟨⟨(R u7 Z343 7),Z3907,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u71 Z1161 71),(R u57 (R u43 Z2076 43) 57),(R u57 Z2928 57)⟩,⟨⟨(R Z647 u69 69),Z3985,(R Z647 u69 69),(R Z647 u69 69)⟩,(R u92 Z1441 92),Z2358,Z3274⟩,⟨⟨Z807,Z4064,Z807,Z807⟩,Z1615,(R u121 Z2529 121),Z3521⟩⟩,⟨⟨⟨Z159,Z3787,Z159,Z159⟩,(R u92 Z1005 92),(R u101 (R Z1904 u69 69) 101),(R u120 Z2791 120)⟩,⟨⟨(R u10 (R u1 Z395 1) 10),Z3927,(R u10 (R u1 Z395 1) 10),(R u10 (R u1 Z395 1) 10)⟩,Z1199,(R (R Z2168 u74 74) u122 122),(R u57 Z3110 57)⟩,⟨⟨(R u7 Z707 7),Z4004,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1499,Z2377,Z3351⟩,⟨⟨Z859,Z4085,Z859,Z859⟩,(R u37 (R u1 Z1677 1) 37),(R Z2592 u122 122),Z3596⟩⟩,⟨⟨⟨Z287,Z3840,Z287,Z287⟩,(R Z1072 u69 69),(R u101 Z1939 101),(R u120 Z2833 120)⟩,⟨⟨(R u10 Z457 10),Z3947,(R u10 Z457 10),(R u10 Z457 10)⟩,(R u57 Z1253 57),(R u124 Z2269 124),Z3166⟩,⟨⟨(R u71 Z746 71),Z4023,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1544,(R Z2434 u107 107),Z3415⟩,⟨⟨Z887,Z4108,Z887,Z887⟩,Z1752,Z2650,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3710,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z921,Z4139,Z921,Z921⟩,(R Z1840 u44 44),(R u37 Z2703 37)⟩,⟨⟨(R u71 Z327 71),Z3895,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1126,(R u120 Z2049 120),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z609,Z3970,Z609,Z609⟩,(R u92 Z1375 92),Z2335,Z3237⟩,⟨⟨Z788,(R Z4049 u27 27),Z788,Z788⟩,Z1590,(R Z2486 u128 128),Z3483⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3761,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z976,(R u37 Z1880 37),Z2770⟩,⟨⟨(R u71 Z363 71),Z3912,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u71 Z1169 71),(R u121 Z2109 121),(R u121 Z2941 121)⟩,⟨⟨(R Z676 u30 30),Z3989,(R Z676 u30 30),(R Z676 u30 30)⟩,(R Z1471 u30 30),Z2365,Z3319⟩,⟨⟨(R u1 Z814 1),Z4068,(R u1 Z814 1),(R u1 Z814 1)⟩,(R (R Z1628 u28 28) u30 30),Z2544,Z3531⟩⟩,⟨⟨⟨Z164,Z3816,Z164,Z164⟩,Z1025,(R u37 Z1908 37),(R u120 Z2795 120)⟩,⟨⟨(R u65 Z431 65),Z3935,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u120 Z1217 120),(R u43 Z2190 43),(R u57 Z3117 57)⟩,⟨⟨(R u7 Z719 7),Z4008,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1531,(R u43 Z2388 43),Z3373⟩,⟨⟨Z868,Z4091,Z868,Z868⟩,(R u101 (R u65 Z1703 65) 101),Z2614,Z3611⟩⟩,⟨⟨⟨Z291,Z3866,Z291,Z291⟩,Z1076,Z1958,(R u120 Z2839 120)⟩,⟨⟨(R u10 Z465 10),Z3951,(R u10 Z465 10),(R u10 Z465 10)⟩,(R u121 Z1270 121),(R u37 Z2281 37),(R (R Z3183 u30 30) u58 58)⟩,⟨⟨Z758,Z4028,Z758,Z758⟩,Z1548,Z2443,Z3432⟩,⟨⟨Z895,Z4114,Z895,Z895⟩,Z1756,(R u120 Z2674 120),Z3656⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3718,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨Z947,Z4152,Z947,Z947⟩,Z1845,(R u37 Z2716 37)⟩,⟨⟨(R u71 Z332 71),Z3899,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u7 Z1132 7),Z2055,(R u57 Z2920 57)⟩,⟨⟨Z626,Z3975,Z626,Z626⟩,(R u124 (R u92 Z1429 92) 124),Z2343,Z3257⟩,⟨⟨Z796,Z4053,Z796,Z796⟩,Z1595,(R u57 Z2493 57),Z3505⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3775,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z989,(R u101 Z1890 101),(R Z2776 u56 56)⟩,⟨⟨(R u71 Z367 71),Z3916,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u71 Z1175 71),(R u10 Z2135 10),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z693,Z3994,Z693,Z693⟩,Z1487,Z2369,Z3325⟩,⟨⟨Z833,Z4073,Z833,Z833⟩,(R (R Z1632 u28 28) u30 30),(R Z2565 u58 58),Z3564⟩⟩,⟨⟨⟨Z191,Z3823,Z191,Z191⟩,(R Z1046 u5 5),(R u37 Z1915 37),Z2799⟩,⟨⟨(R u10 Z446 10),Z3939,(R u10 Z446 10),(R u10 Z446 10)⟩,(R u120 Z1226 120),(R (R u43 Z2194 43) u44 44),(R u121 Z3137 121)⟩,⟨⟨(R u7 Z725 7),Z4015,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1535,(R u43 Z2395 43),Z3384⟩,⟨⟨Z876,Z4099,Z876,Z876⟩,Z1724,Z2620,Z3615⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3875,(R u7 Z304 7),(R u7 Z304 7)⟩,(R Z1102 u30 30),(R u37 (R u7 Z1974 7) 37),Z2858⟩,⟨⟨(R Z514 u27 27),Z3958,(R Z514 u27 27),(R Z514 u27 27)⟩,(R u121 Z1277 121),(R u101 Z2307 101),(R (R Z3206 u122 122) u128 128)⟩,⟨⟨Z768,(R Z4034 u27 27),Z768,Z768⟩,Z1556,(R Z2458 u44 44),Z3437⟩,⟨⟨Z903,Z4120,Z903,Z903⟩,Z1761,(R u120 Z2679 120),Z3663⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1723948 ok1723948)
