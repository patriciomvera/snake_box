import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H4_R1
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
private def s2425602 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 15436636262) (lf 286725) (lf 286725)) (lf 8486322024707295297670) (lf 14698586323) (lf 1859763)) (node (lf 95118293049477) (lf 132503030849709) (lf 53332555702301) (lf 3187075)) (node (lf 954846693886673028) (lf 12819292335) (lf 4353927054535982596166) (lf 3309923)) (node (lf 14966579355) (lf 8560262142083443753096) (lf 139104127590573) (lf 109961632350236))) (node (node (node (lf 2483200005) (lf 14227767375) (lf 2483200005) (lf 2483200005)) (lf 8560081976655523119240) (lf 9002984002601856041108) (lf 7986667575)) (node (lf 1433759) (lf 417811) (lf 140202833862875) (lf 3293455)) (node (lf 118209782161559) (lf 565315) (lf 7047274537) (lf 11274616839)) (node (lf 2617548835) (lf 5436448837) (lf 69826438291503) (lf 13892911144))) (node (node (node (lf 319495) (lf 117661971955796) (lf 319495) (lf 319495)) (lf 130304007577741) (lf 8191327264458147414166) (lf 8389501021)) (node (lf 1204243) (lf 531458844581576742) (lf 17248821465) (lf 3326269)) (node (lf 1269787) (lf 117111478853765) (lf 1080992019110461640) (lf 14362402902)) (node (lf 125905424130211) (lf 1712335) (lf 62129856946225) (lf 15033794656))) (node (node (node (lf 79791760605864921497911300) (lf 138553498501216) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 12819243183) (lf 1794139) (lf 1153061708850118878)) (node (lf 1946361877) (lf 12752142506) (lf 128108474179749) (lf 3195211)) (node (lf 10537361557) (lf 8486430125394151096454) (lf 68727060930637) (lf 13087473688)) (node (lf 56628540137507) (lf 132505178579145) (lf 974899) (lf 131953610063926)))) (node (node (node (node (lf 1335429) (lf 16913031292) (lf 1335429) (lf 1335429)) (lf 26940786663433) (lf 14698569875) (lf 16980549845)) (node (lf 253969) (lf 11879686313) (lf 68725718556701) (lf 3260675)) (node (lf 30238247673875) (lf 17114325151) (lf 135805726957799) (lf 3309933)) (node (lf 10671595673) (lf 876623) (lf 9298240007368016167084) (lf 117658213859356))) (node (node (node (lf 11074084997) (lf 15033172047) (lf 11074084997) (lf 11074084997)) (lf 96218878664867) (lf 52232641470487) (lf 16577781975)) (node (lf 1187857) (lf 12282388643) (lf 122610245099679) (lf 3277079)) (node (lf 6715326495144419672198) (lf 1614019) (lf 62129453998121) (lf 12214255623)) (node (lf 11476967587) (lf 7315497029) (lf 132507192090799) (lf 126455112319016))) (node (node (node (lf 1368199) (lf 131955623329876) (lf 1368199) (lf 1368199)) (lf 1062946280693907596) (lf 9076798001593970114710) (lf 140754468897004)) (node (lf 10134659219) (lf 101717107957911) (lf 6913024035) (lf 3309887)) (node (lf 10671595675) (lf 125907840311429) (lf 7449976939) (lf 15435874311)) (node (lf 125905424130181) (lf 1712209) (lf 508967238012370992) (lf 16912842876))) (node (node (node (lf 110511187370117) (lf 16913301628) (lf 110511187370117) (lf 110511187370117)) (lf 16040452267) (lf 14967070931) (lf 1148553160883421374)) (node (lf 5704458261) (lf 104465551409306) (lf 9003074085041039229124) (lf 3342667)) (node (lf 2080595991) (lf 44535120437257) (lf 139104396091627) (lf 116558433779736)) (node (lf 88859811120685952352403462) (lf 132505178546321) (lf 811091) (lf 13423370312)))) (node (node (node (node (lf 1335443) (lf 116561655005256) (lf 1335443) (lf 1335443)) (lf 468396903785332744) (lf 46734747664404) (lf 974951)) (node (lf 647215) (lf 132503030833297) (lf 69825498701911) (lf 3178761)) (node (lf 47832447000599) (lf 140200551833775) (lf 9076843046387410583718) (lf 3309935)) (node (lf 1286297) (lf 1794253) (lf 62129856929895) (lf 131951865233436))) (node (node (node (lf 13221601413) (lf 15435874383) (lf 13221601413) (lf 13221601413)) (lf 15772000427) (lf 531476438915366934) (lf 8523849851)) (node (lf 5436219409) (lf 417829) (lf 9371954918370892693662) (lf 3211559)) (node (lf 1677901844) (lf 1613893) (lf 128108608659625) (lf 13422362631)) (node (lf 12013887651) (lf 13758931085) (lf 140203773485287) (lf 12215222326))) (node (node (node (lf 22541666164741) (lf 15302574166) (lf 22541666164741) (lf 22541666164741)) (lf 3288719399) (lf 123709622509769) (lf 2089087)) (node (lf 12013756563) (lf 9076626847213796245654) (lf 15369789603) (lf 3195205)) (node (lf 14698127515) (lf 8412670172895966150788) (lf 16040960235) (lf 16912449543)) (node (lf 1026913085091496068) (lf 53331750395921) (lf 9445818464107210014896) (lf 109963377180726))) (node (node (node (lf 110512261243017) (lf 139653412798566) (lf 110512261243017) (lf 110512261243017)) (lf 8781505959783715651750) (lf 53332555817045) (lf 17249067249)) (node (lf 117108257235091) (lf 69823216672815) (lf 9003074083391570215076) (lf 3342675)) (node (lf 6375858207) (lf 468418346611146760) (lf 139104127639725) (lf 131951596797976)) (node (lf 100617059377319) (lf 1728595) (lf 2023669) (lf 14227767363)))) (node (node (node (node (lf 1089541) (lf 126457259802696) (lf 1089541) (lf 1089541)) (lf 128104447402149) (lf 119311307415701) (lf 8523800663)) (node (lf 1433745) (lf 16174686353) (lf 69825364418591) (lf 3162383)) (node (lf 84023517546408279781031942) (lf 2105529) (lf 7584161895) (lf 3219847)) (node (lf 1843353) (lf 1794243) (lf 62129856897071) (lf 100066832859176))) (node (node (node (lf 7231862348606289805445) (lf 16912449615) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 97318390292645) (lf 135804653084887) (lf 8523833435)) (node (lf 11879456905) (lf 1499191) (lf 6510329936) (lf 3244337)) (node (lf 10268893333) (lf 117111747322053) (lf 132506789388489) (lf 1695879)) (node (lf 2751766563) (lf 663631) (lf 9372026984762365821102) (lf 1409103))) (node (node (node (lf 40133852274697) (lf 139652339056726) (lf 40133852274697) (lf 40133852274697)) (lf 7449468967) (lf 119311307448473) (lf 572024230805094462)) (node (lf 1677893651) (lf 12416639129) (lf 8634112179769926238370) (lf 3227975)) (node (lf 981871590655615122) (lf 98531217785703672605851654) (lf 15772442795) (lf 92369177608216)) (node (lf 56627600613411) (lf 62128917192721) (lf 9445818463007429755056) (lf 117659958689846))) (node (node (lf 1155085) (lf 1369121227842846736) (lf 53332555767885) (lf 17249050849)) (node (lf 117108257235077) (lf 1564855) (lf 57731273252903) (lf 3277151)) (node (lf 1564831) (lf 7969930299079227113608) (lf 139104396091597) (lf 11544002588)) (node (lf 127005875298467) (lf 6107619411) (lf 2023651) (lf 15033983072))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 16107044931) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1384489) (lf 14295916691) (lf 1728691)) (node (lf 112711552966797) (lf 11879702697) (lf 68725987057693) (lf 3195139)) (node (lf 954848893111279748) (lf 12819292319) (lf 4353927054535982596134) (lf 3342691)) (node (lf 12819095703) (lf 647245) (lf 130307497500845) (lf 10469629980))) (node (node (node (lf 4630814725) (lf 14228774996) (lf 4630814725) (lf 4630814725)) (lf 8560118005452542083208) (lf 1098995421161226388) (lf 17114783975)) (node (lf 1695903) (lf 3691405347) (lf 140202833862871) (lf 3326223)) (node (lf 100615985488019) (lf 581699) (lf 57731273269289) (lf 11275395112)) (node (lf 6644097059) (lf 6241787981) (lf 110620845065368920025317422) (lf 116559507521576))) (node (node (node (lf 581639) (lf 123159530176596) (lf 581639) (lf 581639)) (lf 792728653582860428) (lf 9076798002144061571222) (lf 68727664902236)) (node (lf 1543675923) (lf 531458844581576726) (lf 1153045214564909264) (lf 3211583)) (node (lf 1270031589472165906) (lf 125907571875973) (lf 1080992019110232232) (lf 15033491552)) (node (lf 125905692565667) (lf 1695943) (lf 62129722499121) (lf 1867948))) (node (node (node (lf 92918464454789) (lf 139653010145376) (lf 92918464454789) (lf 92918464454789)) (lf 16040468655) (lf 6376104027) (lf 1153061708850118846)) (node (lf 46731190542357) (lf 12752142490) (lf 134706081079493) (lf 3244363)) (node (lf 10537361549) (lf 8486466157489704943750) (lf 1639371844329750604) (lf 109961363914776)) (node (lf 56628540203047) (lf 132506252353741) (lf 1007715) (lf 138550679928886)))) (node (node (node (node (lf 1597573) (lf 17047249022) (lf 1597573) (lf 1597573)) (lf 26940786647049) (lf 1744981) (lf 16443547861)) (node (lf 385041) (lf 132503030833321) (lf 1826911) (lf 3285391)) (node (lf 47830433718291) (lf 12819292335) (lf 9076870068535266394310) (lf 3342701)) (node (lf 1302685) (lf 12175328519692063703106) (lf 9298240007368015970476) (lf 123155772080156))) (node (node (node (lf 13221568645) (lf 15034081376) (lf 13221568645) (lf 13221568645)) (lf 11745468587) (lf 47834326425623) (lf 16577781943)) (node (lf 5435957261) (lf 12282388627) (lf 140202699579551) (lf 3162395)) (node (lf 7895918115861830975622) (lf 1630403) (lf 7047028777) (lf 12214919222)) (node (lf 12013838499) (lf 14027432133) (lf 140203907735783) (lf 131952670539816))) (node (node (node (lf 1630343) (lf 138552693194836) (lf 1630343) (lf 1630343)) (lf 1062944631225090188) (lf 123709622509781) (lf 17181942004)) (node (lf 10403094675) (lf 7010591510958326464662) (lf 13060772241828601151522) (lf 3326271)) (node (lf 120407194837147) (lf 125908377182341) (lf 7315742819) (lf 15436144742)) (node (lf 125905692565637) (lf 53331750395977) (lf 508966138500743216) (lf 17047060606))) (node (node (node (lf 110512261111941) (lf 17047519358) (lf 110512261111941) (lf 110512261111941)) (lf 12819226791) (lf 14967070875) (lf 141304359002353)) (node (lf 5704491029) (lf 1024029) (lf 9003074085041039229092) (lf 3178833)) (node (lf 6375596059) (lf 468418346611163204) (lf 132507057873069) (lf 117657945423896)) (node (lf 96218610196643) (lf 132506252353681) (lf 811059) (lf 1695811)))) (node (node (node (node (lf 1597587) (lf 117661166649416) (lf 1597587) (lf 1597587)) (lf 468400752277372936) (lf 414377900465750036) (lf 974935)) (node (lf 9961593105864873607174) (lf 11879653521) (lf 53332690001951) (lf 3211529)) (node (lf 47832446984211) (lf 17248542905) (lf 9076870068535266164902) (lf 3342703)) (node (lf 1286289) (lf 1925325) (lf 69826572574827) (lf 138548935098396))) (node (node (node (lf 11074183301) (lf 15436734566) (lf 11074183301) (lf 11074183301)) (lf 11745452195) (lf 531472590289027094) (lf 8389615723)) (node (lf 9731940489) (lf 417813) (lf 1843297) (lf 3227943)) (node (lf 13745371906056) (lf 46734412161093) (lf 132506789404873) (lf 13422878792)) (node (lf 15235113123) (lf 15906480269) (lf 140203773452463) (lf 1409091))) (node (node (node (lf 40133852209157) (lf 126458199326806) (lf 40133852209157) (lf 40133852209157)) (lf 4228259887) (lf 119311441666201) (lf 69827243663423)) (node (lf 14161240211) (lf 9076653869361651826838) (lf 15772475619) (lf 3227973)) (node (lf 10671579283) (lf 1630279) (lf 15906726115) (lf 16912539772)) (node (lf 1026915284316102788) (lf 62128917192777) (lf 8892402629997261095088) (lf 12214460470))) (node (node (node (lf 6198790635083801870468) (lf 138554572243056) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1450033) (lf 68725987057755) (lf 17249067233)) (node (lf 117108525670547) (lf 69823216672799) (lf 9003074085041038983332) (lf 3162463)) (node (lf 423372451913875478) (lf 119310502125765) (lf 139104396091621) (lf 138548666662936)) (node (lf 127005338443943) (lf 5839167571) (lf 2007267) (lf 14228676692)))) (node (node (node (node (lf 1409359877) (lf 131954818023496) (lf 1409359877) (lf 1409359877)) (lf 128105521160357) (lf 1098997070630109380) (lf 8523800631)) (node (lf 1695889) (lf 1466419) (lf 105784551419033653416149022) (lf 3211535)) (node (lf 100615582834835) (lf 2105521) (lf 62129454243913) (lf 10201653272)) (node (lf 1843345) (lf 1925315) (lf 69826572574767) (lf 13087604776))) (node (node (node (lf 1105927) (lf 16913129596) (lf 1105927) (lf 1105927)) (lf 130303739125925) (lf 122609976533143) (lf 2072701)) (node (lf 14026940553) (lf 34638307680279) (lf 6510313552) (lf 3309873)) (node (lf 10268893321) (lf 125907840344261) (lf 132506789388457) (lf 14227767303)) (node (lf 2751766533) (lf 647239) (lf 9372022478413690945710) (lf 1695916))) (node (node (node (lf 40134926016521) (lf 15302656096) (lf 40134926016521) (lf 40134926016521)) (lf 7449600047) (lf 1008925627905638552) (lf 572024230804963390)) (node (lf 46730922074131) (lf 101717107875993) (lf 130307497681093) (lf 3293511)) (node (lf 1286173) (lf 98531217821735768159698950) (lf 1071986469458690218) (lf 11543969816)) (node (lf 30239724216359) (lf 101553310987325458780586000) (lf 1007735) (lf 123157516910646))) (node (node (lf 95117487743109) (lf 1369155862660497424) (lf 68725987057749) (lf 17248952545)) (node (lf 117108525670533) (lf 1564847) (lf 61029808365639) (lf 3318163)) (node (lf 1826975) (lf 8560226109437932765320) (lf 139104396091565) (lf 100066027552796)) (node (lf 127005875364007) (lf 5839151123) (lf 2023635) (lf 1867843))))) (node (node (node (node (node (lf 1106053) (lf 16107724912) (lf 1106053) (lf 1106053)) (lf 26940786663461) (lf 14698602707) (lf 1108019663920054450)) (node (lf 918820095555379332) (lf 132503030849705) (lf 68725718556749) (lf 3227907)) (node (lf 1237015) (lf 17114325175) (lf 4353900032388126785574) (lf 3178861)) (node (lf 14966579351) (lf 876621) (lf 139104127393965) (lf 13892812828))) (node (node (node (lf 2508919334607006007301) (lf 14362001487) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 8560118009301034123400) (lf 1098997070629994644) (lf 17114783959)) (node (lf 1695919) (lf 3691405331) (lf 140202833862815) (lf 3211543)) (node (lf 118209782145171) (lf 680003) (lf 7584161865) (lf 1409031)) (node (lf 3615787041520735256611) (lf 7315529805) (lf 132507192090855) (lf 117659019165736))) (node (node (node (lf 1122439) (lf 15302557780) (lf 1122439) (lf 1122439)) (lf 1062946280693907620) (lf 9076770979996205891734) (lf 141304224719085)) (node (lf 5570207763) (lf 531454995955236886) (lf 1859683) (lf 3244351)) (node (lf 1270064574955225115) (lf 125908377247941) (lf 1080992018976014504) (lf 1867783)) (node (lf 95119098552453) (lf 1827023) (lf 508967238281003088) (lf 15436447846))) (node (node (node (lf 110510650499205) (lf 15436906598) (lf 110510650499205) (lf 110510650499205)) (lf 11745452199) (lf 6376087635) (lf 1153061708849987774)) (node (lf 1677893637) (lf 12752076954) (lf 134706081079461) (lf 3260747)) (node (lf 86322065875085) (lf 1646665) (lf 1639378441399517260) (lf 10201194520)) (node (lf 88858040197222780681601030) (lf 132506252353737) (lf 1007699) (lf 139650191573046)))) (node (node (node (node (lf 1204359) (lf 13422420040) (lf 1204359) (lf 1204359)) (lf 216195324652584968) (lf 50583239802948) (lf 2023543)) (node (lf 647185) (lf 11879686289) (lf 53332690034775) (lf 3326211)) (node (lf 30238650343447) (lf 17114325175) (lf 9076870068535266394278) (lf 3211631)) (node (lf 1302681) (lf 1695949) (lf 9298240007367613317292) (lf 15302098972))) (node (node (node (lf 10000375941) (lf 1867855) (lf 10000375941) (lf 10000375941)) (lf 11611234467) (lf 52232641372183) (lf 16577650871)) (node (lf 3288473609) (lf 1466531) (lf 8265145767599913156766) (lf 3244315)) (node (lf 1253401) (lf 1728707) (lf 132506789404901) (lf 1105987)) (node (lf 11476983971) (lf 15906513101) (lf 132507192058031) (lf 138549740404776))) (node (node (node (lf 1122313) (lf 139652204838996) (lf 1122313) (lf 1122313)) (lf 1062946280693858444) (lf 119311441764553) (lf 17181941996)) (node (lf 12013707411) (lf 9076653869361651925158) (lf 15504023779) (lf 3350935)) (node (lf 10537361555) (lf 7822338331541218279556) (lf 7449960547) (lf 16107044871)) (node (lf 774711505958748292) (lf 62127843418185) (lf 132507192107241) (lf 12214362166))) (node (node (node (lf 92919001391241) (lf 131956831289446) (lf 92919001391241) (lf 92919001391241)) (lf 16040452263) (lf 14698569883) (lf 17249067261)) (node (lf 5704425477) (lf 21207416860) (lf 8707908163813707907236) (lf 3211601)) (node (lf 4228112407) (lf 468414498119122952) (lf 139104127639781) (lf 15302066200)) (node (lf 100616656707747) (lf 8265082710607389065360) (lf 679987) (lf 1597519)))) (node (node (node (node (lf 1597603) (lf 123158724870216) (lf 1597603) (lf 1597603)) (lf 468400752277356552) (lf 50583239688212) (lf 974903)) (node (lf 1187975) (lf 16174686377) (lf 69825498701855) (lf 3227913)) (node (lf 47832447049751) (lf 2105535) (lf 9076870067985174806694) (lf 3252619)) (node (lf 1843357) (lf 1794255) (lf 62129856929839) (lf 139648446742556))) (node (node (node (lf 13221666949) (lf 16107044943) (lf 13221666949) (lf 13221666949)) (lf 15771984035) (lf 531476438915268630) (lf 8389615707)) (node (lf 1187981) (lf 303125) (lf 53332622934096) (lf 3309863)) (node (lf 1677901832) (lf 11953832472922519257092) (lf 132506789404841) (lf 1695751)) (node (lf 8338730055520019054755) (lf 1062963875027648652) (lf 9372026984762366017742) (lf 1597612))) (node (node (node (lf 40134925950981) (lf 131955757547606) (lf 40134925950981) (lf 40134925950981)) (lf 7449485359) (lf 123709622493385) (lf 69826438225983)) (node (lf 7748434236364146507923) (lf 9076653868811560468630) (lf 15504007331) (lf 3342661)) (node (lf 14698143899) (lf 56630687899719) (lf 15906726059) (lf 17046757502)) (node (lf 1368103) (lf 53331750363153) (lf 9445818464107209818288) (lf 13893025846))) (node (node (node (lf 7379382255801213173892) (lf 139654083887216) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 62125695688745) (lf 53332555816989) (lf 141304224686305)) (node (lf 86321931657349) (lf 1432179319744348190) (lf 1892455) (lf 3211615)) (node (lf 1302683) (lf 128107668906121) (lf 132507057823949) (lf 139648178307096)) (node (lf 127005875314855) (lf 6107603027) (lf 2007251) (lf 14362001475)))) (node (node (node (node (lf 2483101701) (lf 138551887888456) (lf 2483101701) (lf 2483101701)) (lf 6789194545579406164104) (lf 972894631594852500) (lf 7986798679)) (node (lf 1302663) (lf 450611) (lf 105785658223678075989245982) (lf 3244303)) (node (lf 118207768879251) (lf 140750240546992) (lf 62129454243881) (lf 10469212167)) (node (lf 1008893188419813520) (lf 1925339) (lf 69826438324327) (lf 109962437656616))) (node (node (node (lf 73735) (lf 17046683727) (lf 73735) (lf 73735)) (lf 130303739125901) (lf 135804116066455) (lf 8389615725)) (node (lf 1450129) (lf 34638307581975) (lf 141302345490649) (lf 3178813)) (node (lf 14563877015) (lf 112713432342661) (lf 128108474212521) (lf 14228185172)) (node (lf 1315073083908046852) (lf 778319) (lf 1974385) (lf 14228488276))) (node (node (node (lf 40134926082057) (lf 126458870415456) (lf 40134926082057) (lf 40134926082057)) (lf 11879702699) (lf 1008925627905540248) (lf 572024230268092478)) (node (lf 5704425491) (lf 12416524441) (lf 134706081112293) (lf 3342663)) (node (lf 6241361941) (lf 127008023060679) (lf 1941613) (lf 100065759117336)) (node (lf 56628003282983) (lf 101553901283135817486237712) (lf 974947) (lf 15302311990))) (node (node (lf 95118293082253) (lf 97318524526761) (lf 53332555767837) (lf 1157564759124345056)) (node (lf 702645114753925252) (lf 1564831) (lf 61029808365607) (lf 3342687)) (node (lf 10671579287) (lf 8560262138234951729288) (lf 132507057627309) (lf 10469531676)) (node (lf 6715398561535624495238) (lf 102157552558725185994768402) (lf 2023603) (lf 1867971))))) (node (node (node (node (node (lf 1204357) (lf 16912449603) (lf 1204357) (lf 1204357)) (lf 22542605918217) (lf 14430134419) (lf 16980549861)) (node (lf 918828891648401540) (lf 16174686383) (lf 51132995575837) (lf 3252619)) (node (lf 17044108140563) (lf 17114325167) (lf 4353927054535982366758) (lf 3195245)) (node (lf 14966841503) (lf 745551) (lf 9298240007368016167116) (lf 116558702215196))) (node (node (node (lf 10000343173) (lf 14362992726) (lf 10000343173) (lf 10000343173)) (lf 8560118009301034107016) (lf 1761367) (lf 17114783927)) (node (lf 927837191354318982) (lf 1499315) (lf 140202699612375) (lf 3227927)) (node (lf 118209782210711) (lf 811075) (lf 7584161833) (lf 1409159)) (node (lf 11208532131) (lf 6241755205) (lf 140203907735787) (lf 15302197288))) (node (node (node (lf 1237127) (lf 126458065109076) (lf 1237127) (lf 1237127)) (lf 8707655931444491223180) (lf 9076798002144061472918) (lf 140754468897004)) (node (lf 3025491222364862709779) (lf 531458844581478422) (lf 7181492323) (lf 3277119)) (node (lf 1270064574955216914) (lf 117111747289221) (lf 1925227) (lf 1867911)) (node (lf 125905692598437) (lf 1958095) (lf 508967238281003056) (lf 16107536496))) (node (node (node (lf 92919001325701) (lf 16107995248) (lf 92919001325701) (lf 92919001325701)) (lf 12819226795) (lf 4501428942933745877018) (lf 1153061708313116862)) (node (lf 46730922074117) (lf 11946770586) (lf 130307497435301) (lf 3293515)) (node (lf 86321998758028) (lf 44535120453641) (lf 132507057873125) (lf 13892780056)) (node (lf 88859811084653856798556166) (lf 123709085524113) (lf 1007667) (lf 13422362691)))) (node (node (node (node (lf 1335431) (lf 13893173320) (lf 1335431) (lf 1335431)) (lf 468400752277372964) (lf 50583239802900) (lf 1040503)) (node (lf 647199) (lf 16174686381) (lf 69825498701915) (lf 3350935)) (node (lf 47830836387863) (lf 17114325151) (lf 8781695141208057757862) (lf 3285391)) (node (lf 1843359) (lf 1679555) (lf 1957999) (lf 126454307012636))) (node (node (node (lf 11074117765) (lf 1867983) (lf 11074117765) (lf 11074117765)) (lf 129204227498147) (lf 531476438915366982) (lf 1144050110474928310)) (node (lf 5435957257) (lf 1466515) (lf 9371954918371161129118) (lf 3178789)) (node (lf 13745439023113) (lf 1859779) (lf 128108608659657) (lf 1597575)) (node (lf 12013854883) (lf 15906480325) (lf 140203907735727) (lf 139649252048936))) (node (node (node (lf 22541129293829) (lf 123159664394326) (lf 22541129293829) (lf 22541129293829)) (lf 1433647) (lf 119311441764505) (lf 16980541676)) (node (lf 10403111059) (lf 9076653869361651925142) (lf 15772459235) (lf 3178821)) (node (lf 120407060603027) (lf 8412634141899923931268) (lf 7449960491) (lf 16107233392)) (node (lf 1026915284316102818) (lf 62128917192781) (lf 141303419363561) (lf 13087719478))) (node (node (node (lf 110512261177481) (lf 138553901154406) (lf 110512261177481) (lf 110512261177481)) (lf 16040583343) (lf 122060489244826) (lf 141304358904033)) (node (lf 86321931657363) (lf 1564735) (lf 9003056068993060733092) (lf 3342673)) (node (lf 6375596055) (lf 468418346611163144) (lf 130307900350637) (lf 126454038577176)) (node (lf 127004935774371) (lf 8855446076609906966672) (lf 549504032302579762) (lf 1695939)))) (node (node (node (node (lf 873787397950718084) (lf 15302459464) (lf 873787397950718084) (lf 873787397950718084)) (lf 92919941079177) (lf 117112149942421) (lf 8523800679)) (node (lf 1302673) (lf 132503030800529) (lf 69825364451415) (lf 3326217)) (node (lf 84023517438318590189256710) (lf 17248493745) (lf 1908841) (lf 3187075)) (node (lf 1253521) (lf 1925327) (lf 69826572574823) (lf 11544100904))) (node (node (node (lf 13221798021) (lf 16107823216) (lf 13221798021) (lf 13221798021)) (lf 1053937981860438178) (lf 122610110881991) (lf 8523833451)) (node (lf 14026940557) (lf 3355738132) (lf 6510329948) (lf 3178801)) (node (lf 1677885448) (lf 11953868503918561476612) (lf 128108608430249) (lf 1105999)) (node (lf 1351717) (lf 1695823) (lf 8855513644349823500462) (lf 13423181896))) (node (node (node (lf 22541666230281) (lf 138552827412566) (lf 22541666230281) (lf 22541666230281)) (lf 4228243495) (lf 123709622493337) (lf 572024230805094494)) (node (lf 1220629) (lf 12416639145) (lf 15772442787) (lf 3211591)) (node (lf 14698111123) (lf 98530627489893313900199942) (lf 16040943787) (lf 85772107743256)) (node (lf 30239321546787) (lf 62127843385361) (lf 9445818464106941382832) (lf 116560447045686))) (node (node (node (lf 7379454317793767399558) (lf 139654889193596) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 62125695639569) (lf 68725718605909) (lf 17249050865)) (node (lf 117108525703317) (lf 1432213954964602910) (lf 61029942616135) (lf 3244383)) (node (lf 1302679) (lf 8560262142083443769540) (lf 132507057823917) (lf 92369446043676)) (node (lf 100617059360931) (lf 5704933395) (lf 2007219) (lf 14362894422)))) (node (node (node (node (lf 4630585349) (lf 139651399532616) (lf 4630585349) (lf 4630585349)) (lf 8560118009301034123428) (lf 1098997070630109332) (lf 7986798647)) (node (lf 1433735) (lf 417827) (lf 123710025195735) (lf 3260687)) (node (lf 100615985504407) (lf 1597507) (lf 7047274569) (lf 10470088732)) (node (lf 1335331) (lf 1053962173398220994) (lf 69826438324271) (lf 11274936360))) (node (node (node (lf 188423) (lf 17047347326) (lf 188423) (lf 188423)) (lf 130304007577765) (lf 9076798002144061571270) (lf 8389615709)) (node (lf 14027202705) (lf 279253416822489110) (lf 17248821471) (lf 3244349)) (node (lf 7969822186296669536392) (lf 125908377215173) (lf 132506789159081) (lf 14362001415)) (node (lf 95119098552483) (lf 909391) (lf 62129856946257) (lf 14362706006))) (node (node (node (lf 79791760533807327459983364) (lf 131956428636256) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 11879702695) (lf 1008925627771322520) (lf 572022031244836926)) (node (lf 15944596496389) (lf 101717040758936) (lf 130307766132933) (lf 3162443)) (node (lf 414347110381682700) (lf 7896134315035445444742) (lf 68727060930667) (lf 10201096216)) (node (lf 56628540153895) (lf 123709085556937) (lf 974931) (lf 126456051843126))) (node (node (lf 112711552868493) (lf 11879702701) (lf 68725987057741) (lf 3162371)) (node (lf 954848893111279762) (lf 2089151) (lf 61029808136231) (lf 3228003)) (node (lf 12819095707) (lf 8560262142083443769480) (lf 139104127590605) (lf 13087506460)) (node (lf 8486285992611741450374) (lf 14430150867) (lf 1859795) (lf 15435874371))))))
set_option maxRecDepth 524288 in
private def p2425602 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x24a497c003125e1a9250fc2eb0f15279623d89e4943b189c3344a198cb2171c13a8a1894370fdc2f74a198cae171c0b88277129b253417a4a1782220b1250ac5f90be213c2509c1f304e122ee24d838b11761bd2341c68300052846031821c941f18c45004a0d8b2e1962505c62b0a1a13743024a0983be0842503c3270bdd28162938866940717142e5859304ee22f2500c47b0c851abe23d897e84c302f413041b589a206d233fc125059d06f600181bd0cfe1c5c35749ff89460f9422884c285230534171428185220a0405349fd820a27ee0ea82c493f308b4170470d845e06d2370c38b0b461b8438c870c93ef18b409382ce93eb011c02487550c4e0b524f9c2a7008e012416549f1854e27be11882e093cb26142f286430ac2157c4f249ed81d225fa4f5c57709e527a60ac82e293cf0bfc33349e592fe103c0dd81b907ee0fd444649e38932125c45e49e18e82122c22049df8aee071c27949dd85fe188c2d8866293b70bac3c8444783be165c2834441888217ec22349d98c520d7422349d781d2103a4eac27504ee274e17b894d929a024a34fc70f0d3d27460db88908fcb183c3f249c1938210524e7c29d1131273630986150fb1272e17789a70eaa23a24e4c0e90ead0d461948350938f0bac3bc49c58a6616ac2eb49c387e610324e0c33109e526fe2ae84f289db071c26684ec90e3183c43848b18b1e22c24dec3030602029a4ddc7230a561cca471c29311c526e615382e289e713cc2f984ec936f0fcc21949b587a6172a4d9c4cd0a15252e035894a933713344cd49b1899a133c2dd49af8aae08da4d6c1bf045a090a4d5c22d036926a60378224891b0fe4246842e934f18c432d49a58e2e19fc00146d38e2a1b4a4d1c2510b8d26860888132933f01c4112499d821204ca34ac7150d29266e31185ab0a15266631184d50c09239e16b88e6932f11142238405095d2656211841d07fe1172374c6e90715264e2ae864e93230a74162498f8bf6106a4c6c3d506dd262e2ff8514884b03a409b441d883a17d4212498980e20df24c3c4c7099222324c2c47b081d260e2f2840e93030434084868692ff0adc2f6840e92fb122c224497b822218841614889851a09fc053427984f22224049469b8d36024a4bcc58512b925de0fa82cc92eb0fcc20749738a5a13aa4b8c0e312d125be1e984ba92db049416847e58c2a1f92371c6e3071525ae198841492d3017409b48718c2221c24b3c53109d52596074841092c703a415b4961827608724afc1ed05991b961a284f08d170e2c34586e492bb020c126495b80ba04ca4acc34309dd24ee2668531127500ae4a181c9044613ac27783af00560d324abc52907a60dba4aac12105a1254e266862906ba14bc28848998c3e22624a8c03f00820b124a7c17d02b1074e15382f905c5073e0e7800903a5253634f870f0d8d252e0e48222929302f405349478802108a4a2c4cd067e14bc27749438c1607241a584ee92830bfc331493f823e029a49ec29d058524ee0e084ea850b0a1405349398c62190a49bc3ff10f7182c43d49358ace133c274493381f21082034c06906820df236fc299050e029a131c0bd04c6029a340c6810dbe0e2a498c59709221972497c7190d0524b6171846b0cd124ae2a885b904de09a41704929830211ac257465f87e610c21b6c36d015e0daa32ec65f0bb61972493c5e10bce196a48dc22b1235249619f84e89247165c2e249218cda192248fc35d08912476370838a92370c2c170491989461894332491788f6105248ac151073d23a617d88e89227233c42549118922196a487c17512030b8c1738179120124362ff841e861f0c1c187490b844a069c113490988f612ea483c2f9059d241614581c7044d240e17782e29203099c05348ff85d61eb247ec4cd09d123ee2c084ea91f307d411148f786ba18a422248f58c160cfc27741eb837e09f40f5822091e70c14313866291e3005c477c32906560df2476c61511d70a7416043b3848609141d9808491cf07c4473830105a717f4169426184c223a60bc80a691cf0c0416548e5850607c411248e38506029a470c2ff05c5237e200841e91bb0dfc1be83ab06a1236e304864a9197182c2ff84d11196108246cc35d0a21235e14482950f8d235630385810c91234e0e3853d0441234622c80f1027d233e23e84148fe71fcc00b48cd8e7a208c05348cb81e2005a464c3f30821231e20180d4918b066442d48c38f3a205c29d881a918306040ac48bf8b32164445ec09307161a6c45dc7190dc122e61ff8444916f1334298850c916b05f406781289167124425b48b18916195a457c1df0a0522b62bb8291049a02dc2ec48ab87fe10fa454c0f10806107a453c09300c21a6438b8690914b052417148a38c3e140c2f582c4914302ec11046a38dba1a3e049868f0d45227e24184b6913b06b4100489b831e066c053489983be0b02443c61f110d225e2bb84ea912b102430248938a760a5c11380bb0bb11a1e00180930d061c6434d468580061a1c3424891853a0ada447c5730c8d2236001838b0d0a1c54371488b87d60a5c2eb468d80061a3c346430f861e029a444c6990e2e1ada1cdc39b002d221e0ef85030bd60b02442c62111070444219488183c61664281487f886217b4161487d879e120425d487b867e106a43cc51910cd) (q (ReplayFast.packedGroup 6 0x29de3798a9f14ee22f235dc69b01261a0c35d827b15511c2604986bb04f5158e2b1838b0e112b2e13d82128b3f167c32c4ac9821a04d2563c05d06dd2b162428ac38ac2190a560c3b9077a12d2097c12f04212afe1928321081925464a88728957b25a409b841500a20cd255dc3b9077e17124b5c55d0c8225ac2784ab9899a14bc2754ab78f721c943d988bc956b20b43fd874511792ace1828918956310143024aaf80b204da48fc629123d2ab61608a3b05852aae26884f0955308540d08212876b020c1da4aa79076005400580130ec11fbe41187ee911f181c4474579954615e2552c57b0b0a292a551c5730afe292e41b80150016004c00b457990ce20bc2bc80150016292a548c57b1521197e309865e95431f1c2b987c2953f0bcc178869a953b05b40984a9b836e083a54cc20f003a084a2cac6830d0a1a6c2ca86e2952f01741084a9587720efc2e44a9387460e8420a4a918b02219a547c32d065e1812546c3b9077a12e2545c3a908292a26028802304292a1e1e784790969104620783a7082129f653e849a950b0c941908410905320a433a8834950719b433b887495031f2c4358a7f8b02181c3274a7d87ea118c207492f87e60fdc08cc92f023129ee34c869b0d9e1a0c1fb840f08220e9c19a4a79877e0ef432b4a07864a281a53bc59b0cb129d63d0800b002a004c3814a73891629c62cb86170cad29be1fa8471081d29b619d852f09d129ae2b6864e8fdf002c3f74a6983aa041416a4a4180162902533c03f007a04ca532c3530b1e142a531c7d5002a002c009872694c3038c23e840e94bf142c288826d0b71297623884790dd1296e1a9836a922318644884a0d8c2e283252cc6890db20d6252bc57b0c99295624784951179294e02b81369317262c2244a5180a20842527c3f70212031a521c00b1485293602b82770429292e009870e94930fdc2074a47879e22f2522c48b06a61102521c013002a1c02520c01500261c524abc05d12ad1fbe00a87ee9477076c51d4a3f8df2126a51ec97b0efe0bbc24586649477075c4c04a3987761a8c1ad4a378c4616c4285490d8be6243251ac2a705960b3c31582e1045a07fa519c2af13de004a148c2af052128c606582e2945f1104221862906c128b630584cf0c09288615782ad073124760a881d285430a7c150868491df05540e9489d901609241d8842290170ebc21148098bf20b521bac7f305c501de1a5860b09e61ff401c85ff00ee0dd42104805854e0c3417047f784fe0a343fb48018bfa0b8a3fec60b09e11fe615788c68fef23a4053814905c9144e2fb86030845143e28785f90a251fce0ab83988fdf004c38f47ed8bee180c15687e98652108a3e7c22b045a1bec05347b5806202120e8c249048615ac2bb8015001607423cdc09d11dd1dfe3108a20802f1d3c00b47438e861ed23b0c7530f351cf638d87608e4f1cac3bf471f8e7a1fca38cc7410e311c5e3a587168e2b1c7c38a470f8e8e1c3a383c7550e0d1c0e39187028e031c9c38046ff8e661bfa1cfc739073d1b3639b86cc8657012c195431f8e5a0c7a397c04911390d8e1e1836286bf0f0c1af436187860d8237dc7390df50d6e1dd835a86b30eec1ac435787760d5a1adc32306b50d66191835886af0c8c1ab439f8e5e0e7a00ac015073d002e005839e8027004c1cf4017900a005a3dac7f9002d1e6e40480168ec31d8400b477f8f9e005a38cc7f7002d1c5e40080168e2b1dfc00b470f8ffa005a383c80b002d1c0e3cd80168e031ed400b46ff8fd2005a37dc7ef002d1b363f6801687330e6400b432b8656005a18fc31f002d0cb61968016871f0e3c00b43298652005a197c32f002d1b2e36686ca8d831b3436046978d9a1a5a1c5c6fb0715024e37d80928db71bec36d40038e1e000a350c7150d411ace38a86b28d4f1c5435346d98e2a1b62379c71912391a0e38c86828de31c6438346d18e321b4234cc7170d311aae38b86aa8dcf1c5c37944cb8e02132a350c6ff09951a7638184ca87fb1bc41fe438b8dce0e2a049c6a101251a6634c80928d131a7404940038d12000a505c4cd1415260601f8980930f0a9c170402b801600aa370c3bf0dc124ae1938986921f0f1c49548ef8146243a465c32f1195237647788dc914f00f445348818c3e2202276c53109d928ae200846e80d31164034491b854e246a482c53b1209239616b88e483d301040f441e5808207920f3c04103cd0ff619283fc89970c9c26543dd87720f7219ac3210669168e1df85a2893b0ef424e449b877a126a19bc321066d018601e806080bf00f402f435b80860d6a1acc04306b10d5e021835687b70ee41ed4119807e046208bc03f022d26c61e389b0943b0c3450e4263878e098a4a2c60b1289251e3048946869b0ca41a64073808a01ca03ac04500e901de022807687db0f041f643ef87820fba095c047025504a60238128913b099444e41ff809207fa2dbc3c70b6d07f602481fc8403012410044af878a12ba1a7c329069d16d61e385b48b730f1c2dc44d9865e1362256c3c5095912c61e284b086c70cac1b1435f86560d7a2ddc3c70b750d861958360935f09a44d74929878a24a245ac047116928a61e485c8922b1ce439782f913e22452513c449104d28961758784944718a41ae850a94430fcc088843093130d744c4469f8d3e) (ReplayFast.packedGroup 6 0x90a5fcc15105c52fde2aa82e097eb124456d84b70972164c2398a4697e7017409a4bf1837606e43424bef8c46143c28584d511e62d9c0fe49ab855a13540df89aa97db0a7430f81df05892fae0a8816697d308c42b585a50ab52f260a8846e959f17fc5674ba38c162b742744a778c3629da5b2c05702692bd61928af4966701644c64aef86462bba54ac28b166524be192892e949f036c5274375801a0dd2542c0490096143a2c6c3c3078e143a2c4c5890726163250cca79143129ee5428a7a94ef29e453b4a039576280a45fca95117d2bd62f48af48b2b0efc2ca4b45951a2d9201ec03d16892cc61df8b30948f0ee4523487f8c4221fa343c0410d0d2c263108b0893c70ef44f14a55877a2952588c61d1621236616b88d895df0ef45774b5f85ae2e8a091c00d02452cce2968b5e95c718e4599494b864a2b8a497c03f125d00ae4a5802a948314c45204ba98c162ea25dcc2d717912c9613a8b2496c314bc5b04a4f854a293a3f6c2af0fd9277633689dc974b14f45d24b9f8a7a2e7a5c7c671171d0c46313831096b718945ad4973899a25ca536c4cd14d928e60218a388f37025c3cd496d8c5a25b2552c62d177129ae3038a6a954715c45524aa18ada2a8a548ca9115412f9e33b8a56946f134c51b4a438f76290a3dac3b10f690d8e025836286c3012c1b04be58be217e4018802f09e12f8e0d681fe968b015c0288b4497c308ac1704bdf817601ca5eec33f08412f6e1e9851b06d52e561e9836a86eb055c1578011000e0e741ba8b9505cd2f6628d835516232c442194bd78bf217c42754bd583ea18ac57c4bd385262e1a5e8c581049928461498a1097970be415382cc972718b45c248d98a6e18ac0fa835d11b214441498283179523660fa853717262362577c491091e2bba4a5c53d12952e4e30085f903ea14dc5c94bcf8a7a13a257cc53115f12f365308792979718045e34bc991ca07c41418bc90052087a1afc04b06bd2f2604c807511c92f1e4de89f7014d088e05c807504452f1615381f106160b325e1c49116412f06301843e977f0a4c0318226977b0c741418b6296f7146c2cb8b7a977713540f7850c9773101c0928448976f0f5425c4bb5829a059a5d9c3d506e1060e168818305992ec63188656975f04943b04bad855604aa5d4c34b17510c460f8831105992eae10f80290449257e154895e9753250c07d8ba78bfe108a5d2c06b06860dea5c2c0cf17092e4e5c982cd044a01bc4de4ba3854e0be416681f116c52e862cb8ada973f01ac0e48226973b18c45064b9b88f612443188643096a16fc56d4b99935e19a25cbc35d06f92e56133823697270114024822497230be418e4b8f860e16bc3314b8d8c362a7c34d8b8b892a196a091c2ab137a029c09182ce971301c41134b8780de089a5c2c17d02552e0e0728053026d2e06250866496ff0aa419540b9843e02e41114b7d81d603843b4496d855625b2520c4cd03920704195851085a71e1452042cb85a60b2a5bdc3550c32124428085e30cad25260ba894896f316044904ab18c4a2ac2204c409019611ba5bbc0eb12e92d3e5a782c496eb260c3214b7388ea2dc624784b696df0f4c25a4b6d8b2e140a468c11b11a12dae090862d089e22e25b3c62316cd2da60ae84ba927f18ac49f4b678b660c1c33148f985b623e25b2c253097612dc05881710d112d8e0c9818b014d2d86266895315b2288a5afc4cd0aee071c27684eb049a2d76018860b07620d3259ac0ad015e172a131c3050c4e0c7459a8262933714b44cd4b5b894619bc33049258c1624920c3c5ab0c4619840c3866296b302bc25c4aa9955210ba5abc28b0ba12d5614e897a96a7026403a4b5186aa10d2343c1db03ae1a1a5a7c20702652d360c28128969706dc2774b49820a0d4c2224b438c3e04441aa8b42968f11ec25b4b4585461a6a5a1c2c5168317b42194a3b87aa28ea59fc13301b6039c3414b3d85460b1259dc4cd09a2080259cc5fb08412cde23986e2966b05ec3324b33892e18642cb8656964b14745924b318b36164c45e4b2f87e62cb6074898496570f4c28d892296530fc44c24b2780b60f5c5914b258b321722591c51b06aa0dba590c3d309712c7e222843f030a03240944b1d941a178c2804b1b891612e2581cb0309d12c5631b8b1496330fcc2174b1787fe106a58ac63911792c4e0828440962317a42804b0f89a61812586c6390cad2c2e1a08932948f0f645234b09822225ec2f68430960f03844b44b0586a610d2581c03706992c061aa850095ff0f4c29485c88207179456d40ff81fe001c0814afd83be285a57dc88113012be6266851095ef11642104003858a0b04001816d0d52045a57ac5df07e60fdc282868315e71b5c1ab429784ca0a5a4fcc2ad13f10a5e0d68236850b0a5c1424907854e241a578c11102612bbe1ab86d90dc51a8e281850103ba1a8c1ab4aed82ee04a2575c41b15d3107c01a834e95cf06bc0fe40df80a2037c09b4ae58bce196249fc2d9137a0b3416781fb127d2b8e1fc83fb11192b8615482ab06510a8e15182a50d052b7e305833f09de2b762f985ff08412b6e30c84910cad299630c842f14ca195a56cc26d03f92b5e092840711ed2b561ec890895a715342f748bf8b96171c1ec83cf117d2b4623d88b2959f17d42744acd82de12da554c5e90a09))) (q (ReplayFast.packedGroup 6 0x35c07780f30ece208c56281410c8230c20a0c03d10761fac39a83b7127227b4207855f17e20fd437140c787860f1430a87d50c26300a03bc077018d041e1e283c705fe19a2063c395071a0e5c16982eb107501de0c8883b072a0e5c1c68077018e1eec17582d3029a30ec417407790761d9c083807715fa20fa083c7bb105e0e541cb838d187605343844077907618c4328803d0f76041c41980771846283203bc2030aba20ec01e882f0f7601dc3b38141014a07fc3188833141a29c40b885970c1e16f41ca8397071a1194104854305d6190427982d30662053420a86fb0696208a232c2ef0ece00f4293829b0bd60a7428187d504ae0b54082813300ae314203bc767072a026c1cb838d01ae038407482d31046053437d808100ed08261b2803d107618c45068a7102e220bc2af85610aba0e541cb838d056e06e40dd82eb0c820b4c0a686fb0686082426285e90ffa103c4114209807a165c41d86310c1e149c3f58735076e14042f78aef08ca252c45d4141907600f4417855d040616f42fc85f1142a2f5c2a1833f104603a44b541078f7620bc2ae87670406041c2f8862b0c52315c3ea8827183e203a083c83b007a20bc26684f50abe1584293883f0c62183c2de87eb0e6a0f0c1cb83c70a2a297c0ea852f101e0174109827704ea17042e186590cae0dbc0b889e31471031e41d8767007a149c57e883f0c62183c0a0863b0b7a1cd41e18395072e0e341e387bb05d60b4c0a6820905720be41538a1913f2165c2cd85930df620cc00c80810c56262c28a8a5f03aa30bc2f580c7041e084415b8273009a035c126803909be161a063c5e90bd61fac39a83b703720ad434e8a530d1a1a3c08380c6985f0f0c1e3898b0a2a075401e8527185e0ac441785ef0a5e0fc4407860500ba13741098273049930be01e852704220174417852f101d262e266882e84130e341ca8397107600f4293876715fa20fc17582d3029a24e43dd860f04061cd41db80a50faa22d414e8c2f05de0bcc17889f903fa1bec00c8c591066262c4138111058a075c10485c70b96164c32a83a3129610c2104c2090269316641d86310c1e00f429387eb0e6a0edc0ef859714e2140c2e385c508c6131c13b83a311792bf61e283c7143a1f5430a829d185e0bbc33486250c46209c57e883293170f0c1e283c71315315e0528ab90a5e070c0fe858c82bb057425b483b90761eea5c9c2cd17260b2a41dc83b14fe20ba62ac5e514e1314e201832c989f0f0c05283c70c020ab40fe8514989b06b40fe4c2f987a25ec4134837820a10d201ec7bb106e00f461783c1078e0a3c2e94c498f9e0b9a622c5e30a05310e304864e9877072c0e186fa986b093404087ce98670f0c1e2844b1865300e5528826807b20dc01e87a10a7620ba5c6c1c518051c2617582d285470714016824c807b30bc41b83c1078e00f4622882a807b30bc41b83c1078e00f4624883a807b310c61a87d50c2a23ac6238767186a1f5428b8615106e30ec41f8631007a043439a83b705e20a8c108820f00ae1c2235dc6b704f50a8e28b8837187620fc318803d05e2043415186bb056a294a35dc109021a145c41b87eb0e6a0edc35d882f00ba14e440742a38e6a0edc0108a9914a61c2201ec7eb0e6a0edc16282bf16ca0bc41798b8d007a0a8c1088021026510ae2158504988f0e541cb838d05d606441694c43906e30d43ea81df106614b44174c3d87860f141e3889905820b0c41981d5020a262a61ac8370572310c3b38c47105631344138613186a20fc2488c3d0cee20ec61c8c211762300462780d90922145c3f5873518a6022402b82f509721b140588bf10429314e24888370fd60edc628810f096e12e409a847308fe017440783dd0a661bb4419859d0de5314639a83b71299313e39a83b714a62a744a64c3d985e20dc1e083c7187930d61e283c70ce230d2626cc430ece313441187bb01d2080c6178837014a0f041e3828f0baa0c6418a8131020a28d2626c62d07860f141ff88ab089211340828c4b97e6203a624c6771879311e41b83c1185e0f1c6224c43985e20dc1e083c71886311633d8c3c988730bc41b83c1078e310c61ecc3d0ba9310e41586710cee20fc41d8c41104e30b44594c4185b218b461fc121120d30c61ca8397071a28042448c31105530f614787ba987719c44f34c39878a0f1c3188a1d107d30de16b8b90986b0c143334c338c5a22aa617cc2f0f7530c60ca82d2985f20dc2bb882e93cf0f141e389e6854b0a9408482c4931718a44c54c2d872a0e5c1c68199032220ac24182d29857064c4748bbc98530f4c2e242c7908a03a43b642bf858e178415f4c27801e2d8c17d89f891070fcc44145dd8bd617741604c25957e03743414c2385de27e24d5c1ef13551b960e185830dc930863188910983715bc60d4c1f82222fca60ec5850ae200520e8c2490afa074260dc5830029306619c841a982f0d0407d8420931b016c4c6408782ce02d40434c1581b62922609c27704ea2952608c639091e195c2df84b4981f0bfc1704c0d85f60b92602c7d503261cac4748c0498170d2c2894c058faa1cac0c586df16c630143d84c098bae0eb42e84c078c16108c4ca8539159d301611582e502a2058c124857d0ad6298a601c0810499300632d825b0cad2ffe02e87d097fb159c2754bfb8456) (q (ReplayFast.packedGroup 6 0x113420d46fb8c162d8c30a812d099a279c37d89cd0fa20ffc5cb46fb8a4e182c309860d1696035c4cc812d1026117402e83d30df60dc25a5c9691332204a4f3c4cd0c26279c4a2852f139a24945a587be97bf2d8c5ef8bef10d1300e33885ab11e52fd6070896910352fbe3048bbc97bf2d8c30a86130c2218343058bdf0fc621bc512885697d3182c323c57f0c8d2f7e336860b0c952f1e2d888f2977b19b43254b638c1e2d8c4264b9780ba14ac1e98371066225a406b842296c7183c309885907fe21c43f2860d10d6182c266899696bf13443024ae7971e19c426685ab0a5a181428688f315cd2d6e1a2858309e52d36338835d0b5614cc5f74b4b8476201257ec52f0411266e2d58b5a90ab0d7c429899b10a9297e303864a946718444324a2794fe1f121a0c34108392896266899893cf0ffc305833f0a5e11341ae837d06ee305c5ef49cb802a1bfa4dec34b136703ec211466b8cd6192a4ccc3ff132f0a9c302498b8a56149c40d496b808e012c222426384c623ca4a5c1490959252640e88d50f6d24fe26681c709dd240e0ea82ef059507f60d381fc920316ac28648eb91aa1ef2474c7890c3a1e3a471c34b0e2923665a6843e88c712ec231849c912f071c2668896878f0ffc1e3403d807a30aa463c03d184d22ee01e88d8913700f44714889807a307241fc03d1835074601e81d0907700f44a44833807a2ef2417c03d16bd048e01e8122905700f45e34827807a2d8a411c03d127d0a1601e8284801700f40054013807a004a407c03d14651fde01e88888fd700f43fb4015807a00523eac03d1379098601e8260861f00f418747cf807a272a140c03d05011eee01e89968dbf00f436f47a1807a226a3c2c03d12011d9e01e88e8814f00f40534739899a15dc492433d80d60cf45cb4735855a2662384c5830e110d1e07d834708391c260e5834909e51bee198841c844714c411145c3883600d420f4223899a290401582228b7f13345358a5e817f02ec05f82248b1b09a42dc4429819a0ab439343c7889a21ea1e2c40517910f0e082890687832a443e4857710e50ede2698be887470cfc20e439790a216043df4395896e0e8c25c438d9522193a104c5df0bc203a44b282b706622d2a083c35517b5031e23e896e814b19e432540a381c204c201ec03d107501de16b8bca807b28940c8839500ee20fc51281070bfa303c17f8291018e1d9c01e80a50137035c098403d807a18ec2de84290e72028c04d8397071a161c3dd82891869029639c80a3013602943e787ba814b01dc41f86250bf617c40528209104610a41e183c1174a0d2c22e8420872b170c41740c7988e1d9c03b883f078a0f1c0838a1d0c4a031c3ea423781b20394346420980ee20fc0838077107e189441383f313ce19cc415898504121d9c0c880eb0f09082603b883f0c4a209c4f38673165e20aa03bc03d0b7a194431d80770cfa029617581950f0901de3188077007a0bac3c280a50c1e10a43dd8289063a0654177882b0cb228042df8908814b18c401e84290fd61cd416e82d70ece1f5407482eb0f0a2b140ca8131105604345008ad514de157c53b40778c6200f421480770fd61cd41db88230b1a209c41780a505ba0b5c3b387d5046e112c226882b101e0f4c29282091066165c4918a71141a17242b0855f092a123c17882790dc60164369837117060cda11bc7d5053a0ffc30783c3078a110421f8105116a0b0c094c2ef100102962c68827105e18c401e8429072a02943148833141a0bbc37d831c814b1f5414e83ff0c1e10a41e180a50146026c1cb83c511561124227844d020a22d40948007002201d416182c50b860bbc0ea82e5043a0a2411b43958b1a209c4178631007a0f0c1e2862d18660e54455882b089a203c1e982091066165c50685c905de09cc18e46fb85121eea2c6c60f0c6200f421487eb0e6a0bac3dd87850512064461b87670faa044449e82f305e206545fa882a8413183c21484cd0a62250c104858d0faa07540f786fb05d623ac3c282ef0521170e21481c70f75119616b82ca885301dc3d04395807a0f0c1e385170a3226cc419420980ee1e840fa858c82830d5421740c78222209a03bc1410faa0a7441d803d0c2a031c03b87390786028c04d83c70f76082417782ff11320b0461e893d107e20cc41386310cb6196408984290b2617bc262839503aa145400c85fd18910e560a087d503ae1fac39a868d0d39082641d803d02821f5430a80770a4e080c1e183c505c620043018c4f020e20cc41f81df0b2e18c416286570a0e04142168a26828320ec1ca8397071a1c240ca87bb0e72026c05180c705f201dc17287cf0102059c41587390136028c06382f900ee0b943dd87cf107600f41e383c5143a20fc61c80f501f61d9c411847b158a30540a040c7905e0e5c1ca838d10760abc03b88e1107e0bac169803d0182119449c8561018e208c0c88767028303a40a040c784120abc0638077118e04142e1811b0faa240c49e45c3872e0e541c6883b055e01dc470883f08ca0bac16980070406026c039803d07860f040ca882b12de12dc4078491067e0de4226882688cb08241cb8395071a20ec15782eb05a601dc61681950ece20ac23d88230806231c3058423020a0cfc625420990760e5c1ca838d055e01dc470883f0c620bac169803d0182) (ReplayFast.packedGroup 6 0xdda5b1c49108612d5e3048604969702c425c4b2d8c162f720d6c2a70359240e21785e50bd2196c48185048fd30cb43f442818aee0a041264afd854e0b841668ae784ca2f8a56bcb5904292ace19183250fea124421741ff88fa2dda0d6c1ad03fd29d63c783550f01296601f8043086906b616a81ad05c129162c2864e83ff0b54170826503fd2736248865e8db71b6c35a49338776296247dc78d14fe1de2438c4011791216631581fb06160b523bac029006e0dea2f0c14d01a900ae2fb860103ea00ac438407790b2185403b85e10fc6185417581910ef5178603b861310b20b642f0860d187d178642b82eb03221e2203bc8590eea185430780770eba1dcc18282eb0eae17843ad48598eea19b430a885911f6297c3ee48fb860a0b644f9826290b31dd433680770c96181c3b647af801600543d748558176174a3f2c60b10a91dd630780770eea184c42c87e50242183416c890690ab0d2c4994853894e19a2427c34b03961ff240cc197031a029a3efc53516ad1f6e30381c711f51ebe009873c8bbf002c00980150e1d0d1e516899885a30bbc2c7848b0ccd082616d81f505960b441308346805714c401540778c1a01dc30886150f5e19cc10488530fbe128c2ef420980ee1ebc104812d0fb619cc42a47db8ce618344e681f5060a0b5c2ef82cb059a12945d645df860a1992093c5b109a6145203bc2090c1a1ebc308861500ee1f7c18282d712be049c40c82638cda098a093c00d000a1c5a03bc6150c261ebc104812d0c1a01dc42787db03ea0c1416b82cb059a25b402385f71176088c42d40778c2a049c10485df0c1a01dc3eb8a45165a1f8a522c1270c2a183410487af00ee1f5c17f866d16ce185439589cd0bbe183433284ab014e064c530877a9467163c2928c28944b041452241278f5e082430681270c2218543ef8bef10332064417c2d7105e01245e549dd8ada13c2429c6110c26214a093c6150f5e082409382eb13ba1dec3958a250f620a240e28081048608ac4134a258f620bfc4d582910e4d2776104860d00ed049e30a87af024e2fbc3f141278c1a08243d78a250c2a27740fa830505ae0b2c0238127113628ca1a3c60103ea14445d5834694670c74336886893bb0ffc29884cd0c16250c51987e30e5619b44ee8be90c0a28845314a3383ea0c1416b887105992896104860d00ee27321b9c41f06e6108a444c88910cd27d60a889e692330c3415382d49113149440b487183ea0d1c57c4815933213ba3d7c2090c1a1f94438807783ea01da323c3ff089a30621a3c2ab16fd08263078209068e0bac3bb87af0c2a1e6418287970bc30a9c0e98149123627d40c980a6868f082430787af0c2a1e6418286130f4a18443d4860d0f5a19b45e38665094e29d41a387c30b0a19321a3c2090c1e1ebc2d387ac8413178417f83470412178417586130ce624640ca87888bc308241a3860f05d606543ca434784120d1c2f086150ce6191c48c8305060e1cac3d046478c2621422f0c209068e183c4354347868e19cc30a8613102a19cc32385e110ab0bfc48c45e18ce6184c308860d139a214c18288f3170216c42f046478c0e191a40ac7e31566215a2f0c00b0026005438c43478c1e21dc33c8a5e8413177c1a385e104122cb450f42098c220824432820910d20824444881484132054104885493cf004c00580150e85082640a85e1068e08242d38793108725c440e4209868e178410486110bbe29843c742098bc20d1c266852f0bbe08243038bcc902b17841a3860f0bbe218c53087948bc31784512885a8bc30d1c2f0884301d2279c4b4881490870d1c2f088430c261844512885d109e13342978a2312a616cc0248826944b0d1c2f080e913cf177c4c2484381d2183c2ef898510c517862f08a330bc221a42f08843111319b430a86130c1a21443ee830511e619942d884a70f8619342c288890026002c38748558b4e21822f0c843068e03a442a85e10b4e23ae4b4881c90ab18442d3886e8bc3210c1a380e90c2a184c2ef85e10a5e169c3f1885706ba28dc15b8965036e0cc427987c90b06247455348438c1e21dc43583470c1e03a44218969103d210e3038871099a2bf240cc54510dd176e0db8210868f2d8c1a388430bb61e1c175884b0cda23ac42245db908a184442386150fae300c42485270c2621042ed85a710962064408805d07a625a44ab837101ca0d6c36b86d1066e0ea423f864290331334182852f12a60d7451181f9146e0a4448e88050e3e1fbc38489ae8b4f19b452f454585d61e3a1a3cbdf0b4e0d1c175878c868f169c42d85a70c2221942d38b630c2a0d1c2a286fb980a1f822a2cc0310cd0d1e2d38b630c26184430685bd0a4e21443a287fb07fe0d1c2a2881700ba2e5c4ab89690be60d4c1ad80e501b2144436b81d50d0606e410843478c2a1f74182861310a21834226835d15ae22ac25387c3118e27c438783470015169e5ef85a70c16185430986110c1a0bac3c4878f144a1dea2d3c60b0c2a184c308860d0b4e21744278a250fb5169e3058b630c2a184c308812d0c1a1bec42a87df10a621b4182867111e619942d384a7078e20644b480d7132a26661a58345073e004c00a832890ab182c30a86130c2204b430684cd13ce21541ff8ae70c0a0a9c3f046fb8c16184c30886fb10a60ffc5cb8819067e)))) (q (q (ReplayFast.packedGroup 6 0x11cc321416b85e205aa2eec3e508aa2dda2cfc35900861b5c0ed8b3c87430434098436988fa185407181370262233c5378983096e17741b480af021a007c1d083350d9e1b9c34c8681093a0bc42cf45dd88fa12ea20bc401082e1772652ca7f10c9328e17581950f1d07b616b81ed1725319e1ea84b4955320fc55545dd8c1617fc2018c6706590b46308851f06aa0b421b7c52b0c26077c1aa8aa90a0a123428384930bd6132426385dd058a096c089836e961f188c5874ca18a9617ba4b3c4cd12cd2c4e29e8b12993f09d413b869e823b101c08e844486df263445e869b07961a0c02a836e95db0c740cb8766929719b417f864b0bee17c44708bf91296199208bc2c5058205b408b498f8be2263a09cc13901922bb264ecc230a7a2eb44a181c10655326e2a88bcd873e0054005801306520cb420d4207840e2f325e3c619178d32662cc81dd0a0d016e02d8c9784ee084a64ac0fb06961072649c05902692d06476810d05ed2cfe0708af0962304441f984330efe0b144bd81d703be076c0b8804306b2015c59f86d685a304445a08b1105a210d25c6c8d71719324613b82751179323e1708c5b0cc50fa61f485d6991b231c3ad4c53899a251443d89430382314a645c491086932261a58994990f2e4c4004c658c4e3192642c5f705f62f82641c8c7010601f404087670fd21fb45fc880e945328a41bd4c818cee223a5efc59117bd2fde3b38bf6981b209c1158c0c98ff2e9c3fe4c7d81c62bc263dc23505c12406311890098f3100443d4c778ae6193a63ac5830ade004a639c431085e04540214c718b2e14740ef88a2989314ec6244c6f82ee04aa636c16f1279141630983550a3e1412062c0c50bdd31ae2ba85d894eb29d43c44c698222215a617c60308022a3a613c56f185d19fe155867e97b72664613497d92fa2c8253aca7508691f9e19183210fce2f6c3ff4061803a0182633c83f09e131560dd8890954317d42f8804b08921d02452c8a5014d018e03181c5007115e620284a718a915a655085790ad2219a5a0c621168127fe33789fe98cb0c341664c6385c22fdc14b4c618a32140a62dc55704d216da547c39f151d0fd61fa840e951f004c5474b19877a2c62412c82518b52c661dd8b191049317e3098b18918311ac4604c5d801e08cc0534a1d8c4e287449688c098b71fd439f88bc98b3155c14b43b194f218c441c434d87620d32581cb0309d50d261a482d298af231c3d84b09918e1c5a56fc00d000a1cf21bbc2c10586078c0f0898080e712445844029867e0df41bb80bb00e600a40138ade876b0ce41f083b485cf15541734c55889222d42374c278aea13a25efc4c70a01146e28d851d0f392d060888b4112f52b9620f841b0b8603cc19443b58afa0ed215fc11115ca2f7c15f4bfd899e2ff21a7cbe3069e0ebc1234c23867e14f447a8c2715bd0d0607c8340983300dc194455980aa308a26cc0f301f61cf20d9c55903661362572c61b15ca25ea547c00b002a2a3a0b5c59b03b630620b4c16b02d2249c16147db8a621f6a0a3c61f028d30960768c24841318ac10449898a6e2622372c60b0dc92de63038b78989f184c62743d1877e0f42554c61d1551292630b8a48963b185c58e42098a6208225ecc61d17b10a0600282809313114c4c4433d8a6e0cf2499c0771321010e021893296171164585402b8bfa00aa44bc52d112d31463138996927f14c449f47398a5a1ce2372c4d10dc924f603b893c988f18b462349dd8c0e277242cc2a710b1214e31288529233189c48c41278c46049a214c2a708512f8e1d88be2989b099462647db899a1f6a5abcb570f862a4e3038a92970f149c10943db8b8e17241d283da93c729a409a49558c5a25522bfc57f1485272e009800b13950a1629f828513c607c410f49e38a7e0a145c380a6879b0f344f14c4f8a2a0d4c219432786460c9c28049e9852e0e744f449778c5625da2a6c54d0dc1312e0118414869b00c41a6428183960a02624c5770bb1311e2038125088530fe02e852b042930f631682d4987709a42dd4c3984ae140a61bc47d12fd2a4e2bf864e8ddf105425d8137015e2a4c1b483dd00c21a5c3774c3596b204d2619c5710462091223cc479079e12ea618c1510f5d30be26784ea985b30545f889ec98570c9419087f112ca1d7a614c1b9125d309e07c88ca9847016c3434b1d8b2e2c7260ec1bf03de08824eec4cf13b9300e30488de972f2e5c3c44ae995d22c5a5e6c1a103cd09f613e8bfa9553148c1aa8aa8940f201c3188a0682ff0b840bf82e696af290c53587c28e270ab45ab43d1948e168c370871307a21a3a589c34309e529262cb8bcc87ef0fcc1fb811681bb0374524417f82fe056244ac2af1129057e2cb865c828f077c290850711460d4c58940ab88fa03ac601840f0d5a1a241fb8147097602ac0af4c1b84a2095460ccae50581237646e803706f93016109805f9532017a5e0c5fd1781300e075897f081e0fdc5f84be9807e010415f4be380620d3a2f0c2af0bc12b662bd864e834f144428581a715b12f7e2c781d50a1d2f762f786530a05178620385e0979b140c2f18a70978f315421848f983ea18ac2988a4111f12eb60388903867e14f41be48378a3e0d5441b890297570fc42174b978f1e1e445bd8780970305b42184b7f96b2084a5bbc33f0a72) (q (ReplayFast.packedGroup 6 0x1d0404e844d0e660f8423f84730c7e190401d812900931ccc1398289051e26ec4da874e807702542268733076a012c024872d0e6e00ec438848b0872129c3e784b90eaa2fe41ea89a71762300430082f30b1e22f428a859d01dd0f8625b896f09161d3c438828f025325741228231073d04060078adf00e61d0404e844d0e662e0c3dd800d001e00140db83b515be1c0444880d700e61d0404e844d0e661d0c3968737132a0cc40808be3038e1c8c4dd805d0c86084451d8370820301cc3a0809d089a0ed40db889101ae265408084e70e8d04061da800f15be06dc44880d7000a0034070871517d61c040398741013a113439989950e8e26640e382310e4609241398c3e813701745044073876a003c56f81110136003c1da8adf022204d400783b515be01cc5aa409f86b21b6c0f34073801e00140068743076a185456f8111013a109c22e845b025210c4249888500e61c1c1b2872d007604043a58623013e1c8c5b280510b3d027e0258049013d04063a3800f15be0ed430a8111013a109c22e845b000a00343a18129110a13e4218849306ca012c02287370c160cfc395825709fe077c39181010a7a229c1bd80ad14521d3c60384230ace0f84306472b92660ed227cc3b50c2a13e44c84129801e001400683f10e1e182c093c33f084504061da801b003a224204fcaf90e8d01ce1b283b5022212440398c8b08620bc417985ed0bca0b1456d84ff0b1e1d2c0218a8516ca14dc391409d813a035c09483b5001e1cac56f8005001a0404093809f15e21d0204fc625013d049e09483b50c2a003c3958adf000a00343a1875511661d0404f85f110610276094800f000a00343a1804b008e027442e409f8096003c0028047001a22e4222871f07e2275a04ec095013e027443288cd001e1cac56f83b5022204a430a8005001a1d0c14e8b55058a095c459812701de078443683fb10de05c425b486f8e5a00ec17b86c5026204d400d868490db0ed4088829d058a077c391804b008a22141aa873312061d1a093c00f000a00343a1872b15be04a44598707012a027c04e8865119a0ed45aa82ef00960124093886d073e1d1c1a2841c90db003c002800d180610043a982eb0e2a2fe42fb841e90cb003c3958adf025203a44ba4129876a1854007872b15be001400681290e82219406b886d122a21bc2fd841f113d24563a08b55076921be0078005001a1cac56f83b50c2a04a43a0886d10ca035c43788df113f03a438f486f876a1854007872b15be04a404e874110da219406b8111012a067409a809d095a0bbc3a0800f000a00343a183b510de1d4c4a5864b0eaa19dc2488c8b05e60bc43a78b59178e2c84021486f813e027404a800f000a003423d88cd083a107c30183f105c210c424887070cd2155c4cc874690db219404f809d012a03a446687bb8c161d1a0afc6710cc904a60258047025217c42fa84448253012c02384410916003c002800d0e8620c438f847b0ea61eec4b586250c9624a433b874f0252057a418c04b008e110424588b90c4a1d544948129134e057c41887528ae715cc3a3486595e20ed23ddc09d0096011c2fd8bbd0f7521764f084b68e57003c002800d0e56211e0c887148e570bac38dc753001e0014006870114fe1d1a306c401073d0ed639583b5008e012415382f905a90ed639582f90be2003c002800d076a183438a82eb014a1d4a306c195076b1cac4f983b505b21c6a1dac72b0c5a1d040238049013a025404f89190eaa003c002800d0e8612442fd85f1054e0ed4306875315a2227c46687150e0227c45fc839f08360d143a3460d801e001400687430e5627cc31580ef0be20b5c39185210c1a20c632d874e876b04b4395862d001e0014006874313e620c422e872b0c5a1d04023804912321d54248862b01de003c002800d05ae1c8c290860d0e9e211c3a9889f0e2a074c38083b51229211e2f8865b8cee192a306c72b0c5a1d04023804912321d54248862b01de1834396803b178e2924498865b021e095c31b8639148e12e2418c2a7025a012402382f9187a116a32dc04b0092011c538865b0cae1d2c177858f0c56145430082d482bf18a431280ef02be1d52077c0ef106221ba077c0ef10ba19e452f8864906303bc651885c8fff048447388188f8b246c40c47a9839613c23c7c2df0e930be44c3471787b209dc2e54545838a09f2077c865144e21bc2a28749108e03bc38b833f0a261f143a58193104e1d9c5f047178e92211c07784b30f8a182c3a58c83176a182c463819119121c5a09ec819027a239a3b7c45917591d2665787a916121e3c3a48a2710dd1d265bb886d10621ffc3a489e501d206443b74caf96121e3c3a58caf0ede03a4513886f08f62dd42ae87c505122cf2657cb0903221e3a584c7c505d62c22655c07105ba089a652c0ad16612c2653f886e81df32ac3e28ca50e9603bc5844cad88fa12da584c0ff01eb058460640ef85d61f143c780ef01ea2c22655ccab0f8907b615682f903da074a655ccab0f1e0bac652cca510dd32ae07d80f3161122962fb8767190a2292654c2dd15d9329e3138b8f10312dde4328b77190221ba5bbc2eb0f1e1f143a58577051e2cf64138c0d0456058c12446e787fe113c20f464395920a7403b8b6502660b1407280d90d0d021e1c88beb02a200bc04346358c6a) (ReplayFast.packedGroup 6 0x15ac4fa49d7838e15dc29d824504d217424e2c2a7061a189c43249bb8a7e2e224d5c2310ade092a4acc53d12b10c3e18e8197061d097e12f81fc934727a43a445b1832e16c24cfc2a718c9245619f860b00e224543b781c10392027447883ff01e210824cdcab113312656268832e93230b744cf485d8076040442e4989820218124c3c7f7029224fa48fc91f031a1b7a4bbc9af07e904761ae811c92e71134299483b85ae2e440e98283107524a622c892892d70bc42cd89a311d9097612e883a92cf25744a2c18d1135247e18e830110312366074813090c321843e08a7f10b5047e08f82ca8fff07cc40c458989f22f2a2c3c22b014d05de18681ac817b097c0bb80bd014d15a648f818d0fed0b9e54887ff10e60b9c47b85690c1616242c3839102fe005c4a288d882ff004411688c702fd15a643987ff0ad223e600b880b85d623e43c8456985ce0044201856910e6100c4b3880b01e6276a4b3c8730b16236649f89da8ad3005c3f980cb11b10b9e1ce856905cd15561ff850f0c090b9e43988f705ce15541ce8945002e23e40bf4945829a276a47bc2ad055e005a3ffc9670ffe0e742b4887311ee0d2c01b80310b12090c3f589da91ef21cc4b588f70a26064c4a2496b81f6276a3ffc967152225ac3ff80fb11ed1ffe3ff851305c125ae3b388e903261e424b3ca9111ee209c11587c68fff0d2c1d785868f371e6c0534005800a1ffa3e2c0050f8904f6002813c81eb001407a48a5800a22924aec0051951254e0028ca69297001459e4417800a105a077c00501dd25160028bf6927f0014606493b800a3062494c0051939247e0028aec923300145724915800a308a142c00505091fa600287e884c700141314819800a2062104c005041100f6002803c8c870014321489b800a226a41dc005107520ce0028832905700144154827800a209a481c00515c116c600285b08fe700143f94901800a28823fbc0050fed1fb600287ec86530014194432f800a0cba1ccc005073123c600288f0873700141cd432d800a0cb23f5c0050fd50e3e002838e91fb001451747d5800a1f52130c00504c10c3e002830e8dbf001436f4785800a1e123b3c0050ecd232e00288ca814f001405348f9918e1f1a47bc79111d30bac43948d99016292a42fc8490aba23643c888e910e6065442f847b140217940c889d70ee123a63e380051546054460648d985d62a4443947a1800a1e8246ac1ef07c1233662b877a823300fc08c46fb8df61dea45dc495096d22e6226843e916f2364222489f8b5e0c1c33344f589ea30ea0d9c4f50365225e27a8c5a81df314c077486f92ce03ba436cb0f01dd219627a8c8e90bb240407747e789ea1f9a42cc4f514e90afe15f80ee908f2eec0774831989e03ba411c97701dd1f7e5ea80ee8fb71f6c07747cf983a03ba3ddc4f5172d1d5627a8afc8ea723e407741ad89ea06b20d3c1a701dd1d3e42c80ee8e9722dc077402b805603ba3a3c7df01dd1d0644b80ee8e7313d4474473791fa03ba39acb4d01dd1cce4cd80ee8e5f24fc077472d931203ba104c20901dd0cf619e80ee8e5713d4573472393b203ba38dc73501dd16fe2df80ee8db71ce40774223844603ba321c8bb01dd0ede1db80ee8c7f247c077462f935603ba315caf901dd18a652080ee8c472d9c077460d952a03ba2ddca2301dd16de5b080ee8b6b25cc0774187830e03ba2d9ca6501dd16c641180ee8b5b29b407745ab957203ba2d2ca3701dd167e50980ee8ae7282c07744ed89da03ba2a1c9c501dd150649d80ee8a6f2514077453592a603ba299c8f701dd07ee0fd80ee83e707cc07741ef83de03ba0fcc1f901dd0d761ae80ee8a6316b4077452f8b6603ba296c5b101dd14562d280ee89ab135407741f583ea03ba288c62301dd143e31480ee8a1b14d4077450b8a6203ba284c53701dd13e631580ee89a714bc07744cd8a6603ba23bc4f50e5d116e27a85b6840313d410043f58a2a03ba1f0c50f01dd0ed628680ee873f144407743638a1603ba1b0c4f50b690d3e2d580ee82cb1424077412989a603ba080c4cd01dd027627a8362812b13d42dd407389ea1502025c4f506c100ee29680ee801f13d42a1400d89ea18ba002c03b001e0014006804b0e2a0bac3a987010cf223543a3404b832a00ea024c47707e9011e18982e0808b083c056821080771c6c01d800f000a0034175884680770ed414e80730e820ed430a800f15be0274002800d0e8600ec38f845f01d210940988891003a012404a804508f61c6a022c48b01d20ed402580450e5a1cdc02384bb13ae10541e480af07e217a4198891f06f603bc28b83770caa0af42814095968e1c6a024c0e9001e001400687070092122c5a387530cda192c303874680931d040078005001a1c1c312804b008e2a84024844916521d4a024c00f000a00345de8706807701cc3a0809d089a1ccc1ff800f000a00343a1803b188615740b285730e9d00ee0808005001a003c3a1875305d61c540398741013a113439983ff076a185438080950aba18d4024812902ca1d3c2be839f10e2122c25b83950c7e00ea0b2c04b008e2c8424584490c5218940778b2b0ea904a6399874107fe003c002800d0e86012c023856b046215bc3a78243069e2c842458aa1089226542fe816505cd02560078005001a1d0c1da861500e6))) (q (ReplayFast.packedGroup 6 0x2b2c02a868517e206920a0c91105e62b6c307849118021c741b2842706be05042178431057a1ffc3bb852b13a6177425c86b706ce2b2a4e9c49113562dfa3ffc7910b1e14343ff83e08e7312442138365113e1ce42f285e912220af428249ab89222d2a133c2d70cf2099c0c7889b0639266e31889a70cb20b0c2c9816f0d1628fa2c4c2d703ea16224c0c2eb12571f2c49587948e8f15dc3a3496d83760394448494d855e1e140a980a6926b0a3403d824c8f3708c42b7860b099e26ac12284f1051a1ed2059c4f110de180423b80b30f3524ae463893f02c6053442d8707039621aa45ec057192d22e633b8a570f95229e17c81d303222e4a3a9c53d11e90eae44d829302921e121bec37f07560df2027c277009e0852104c20902361d4a446c51f160121b63b382e086ef02a41bb4837892220da133c19b0fa905e61268245016a05e4133483d831e066c053456781320fb2133c267014d145631284a30cc901be03782208997066c3b340c587161d9426580c4839b040428a8bfd126a159c2ad83b7039a06a449d483988d612ba40ac60b17fa2052059c0b3043920d628783ff117120b636985a4904b0d541e98b23086610d402983fb092620863428542901b163c1b1408d811a27921b4c08d06d10dbe046836e8fa7023464f479f811a32423b2c08d11190dde04683768ab302342ac4735811a2c5237ac08d129902ae04680aa84f3023413c46f3811a2972343c08d0d0d1ba604689d28dc7023457d46a3811a1a8a366c08d15591a7e0468a7a8d37023454f4699811a22f22b1c08d0ac50e2e046838a8d030234340468b811a1a2a347c08d0de51a2604686e88cdf02343474643811a1a7a30fc08d0d35024e04680928bbb023434c45a5811a1b8a2a1c08d0d11130e04689d488d3023449543bf811a26021dec08d114d0736003801103990eee3ef81f512da0d7a1dcc5250f390ec60ad80fc87131574595438787ce0de21c1c4690c09061e2368604812312a4237408f811a1bdc37a86d90de60d5c5ef408d8bba20b430f81870f3e134c1c4838707060244047808d07762094287835d0a6a190c0f787d3151a11441d8883d0b4a128c21f8405080e0cb419e86cc876318541d841878eca061c4fa883c830f0e240468091011e0e0c1c383bb104a0d742878203030e2084269876510720efc1dc87350b4a20d429389ef0b8a1144251855d087e2b3c202833b0d990eee0c383bb1041061e5468187077a20f433789e8894b0ffc436810113350ef63b289f4830f130c4f38835030e20341f285dd077a0ec441e84a50dbe150a1d8c76507610ef61c4838707060244047808d0c1e184c1de883c898727a44ff861f07ca130a504c3ff15d127fe22a861e93d320d44f3c389070e0e0c048808f011a061c2ee880d08aa279c55d85270f3e03bc55a49e7830e20342ee8389070e0e0c048808f011a157455a89df89a6040449248b986ba22e230fc18710190ef6251882487770ef41dd8c5e86ef187c1bb48378c2e20da42cc62118e51ce639c88588c370c3450e409b8a46026a0b5c61b02d526e61c88bda82d3186c0b4496185ba258248ac4591229247e16c891e913f18740a040ef8a1603ba294c51d1931016e294805a8c331864645488b8a7e279a3dcc17913710476229811c8cfb19c444f45458a76277a1a0c459068112ce259867c88bf12cc22f419d8966067222ec4b308b90fb625983ec87df12cc1f744af896612ba256c4b3095912c625984b08987130c2a2419b833615120c7c18f0a89127e24f85448897112c2a244c189821512228c4510a890fae1f5854487cf0f9c2a243e587ca151225fc4bf0a8912962528544894312842a244a3894615121f1c3e30a890f7e1ef85448cdf19bc2a244bd897a151233dc67b0a89115e22b85448ceb19d42a246738ce615120cac1950a8919e633c854488ab11542a240a5814a1512366c0150026002c36647658eca27a23d0c677052a25723b2c6790f421ee4642864a8e67143c1ae839e830f061c29287650f3e177455d855d0e661ee2414c60b038e21ba399c3bb07720dac19884ed1059061e54685450eca1e7c1b285dd106a1434414883d069e19bc445873306be0f840f98187014d27d603b83b0905320d45468077076220a403b83b1111e20b24f7c47b15811d961dc83bb13b21d945468199833215124ecc52b158d1e0e08884348bbb27a42ee883d0f7220b45bc883905d606543c145dd80ee17742f18a788bbb20b403b85dd106a14644ec45dd80ee276428f880d0bba32041d845dd80ee20f44f485dd104227fc58c49e9951a15124f3c295132117762ee83c7013927661dd83bf0a01218e5468b4508fe2cda1e5c3cb08fe12ea430ca9d17151f0619f845911951e2e008800901f91d0e2f88b388a8b218450f87c10a8a218c17f89f905221d0c040878b10b51fae3f5824290b7062c41387f717f51e2e2a288630f820bfc4fc82910e86072c42d45458f8227644f4878b130e06442a287c105be0a9c48e82f913de252c4f3858310b5276643089d90ca218ec33e87c1143e27ce0c588270fee0bec18e49d98f8227a414789d90f150c3e338830e93d30bac4304961903207c44b088e6937305d44dc454590c2151450f49e18a1e0d7458f45458f82231c413893f029a058c2a2874293b31f044a5893f0afa) (q (ReplayFast.packedGroup 6 0x19e452f404f8c2a0ae4248814105e60bc402a829d140e25440218093034a0bac25b847f08e612e409381910ef21e44143804f040e1dda143c1a505d6050402181910c2a124414e8055140e024c5d882f305e20ae44a884b708fe11cc3bc8819045612e40938791050e163c17784270b3e027439c87810ede1e32103c78d0f020f7436d41a580aa050402182b9053a18544a88a0705e20bcc2488191103212dc1ca84b90f2611d41e4815d036e049c4398287034a0f7427d87ad05ba26ec40e83550a0a0af430c41a590e60a1c2988869078212d2093c49107b20d9c39a8ada8127010c02a80930207212c0ff81910f25024e1758043116611ec0c8878680870ae414e861512a20154503814105e612440498bb10b1e010c0818769022230d415d8933086210d42ac88b303aa0fe41a984ff040611fc1f08b310a19040e56880928087024c175861509222ec4213820709ee1d5c021836508ba2f0c2a681930855010e04982eb09ee1d5c0a082070c2a12445d8863105720a744a88055140e1d8c02180a90856040c27d85ef0eda0fc409341038c2a124410384f70ec6050414e8055140e0ae44a8809317620bac0218757015210ac1b982ef0522040c0d2437386a62eac1b9442b914a1d6a0d2c4b907921d6c463873d0eea020442d404385e20bcc2488043091a0e540d24103828210ac15e84f70c2a0bc417985170a1213343ac877113a6040a215c4f70c2a12440498bb10b1e0a7402a8a07126610c421a81d507f20d4c27f83e108560d643b184b70db2133423f85a50b261dc2215c6150922024c5d88933086a13fc1a9843107e20754103858f084e0d9421544f7840e185424880931762163c0a0842702220aec4998431086a0d941aa81d507e20d4c215c45d0855081e04982eb0c2a12445d882b9053a254402a8a070282035c44884d90222081c0d0893289b31d5c64684d8840f124421883fb186a0aec099869b00a61a0a049c2b9053a18544a8805502820bc41798491084e1dcc088877f186a24cc21884351096024c0ea83f10bca0d4c35a8adb0b1e0aec27f836508ba10ac06b8891040e04ca215c41f121a17c41fa42bb8922044461a84350087124415d82f105e6010c27d84f709fe10aa027c04f0eed15663d18c1f0ed1153630a849102820aec2138ab30ca60bc4459847308fe107c1f8889f0a9a17ba25ac03b0ba5069624885dd16621bac0d243dd8282124430a865e870b116443d40558d1a01541ee8385096a15643d544b58d1a0f741c28491096e1e840c8879108fa2124160c60905810e161c2877087bb185425a814105e20bcc24883dc8ab332043e18ad9190a20621c2cbe70eb503360668a30841b07244ac415d82ba224202ac4b502820bc417984910c2a296402a85270a5608342ee809310b21bac3888384841b015430a84b5028212444d58b590ab22b6c2f28431057a08322acc05509222d644d58615028212d428b858f0b4608362ac820c8b47075415e8b0507c115660db85270a2e2a442a781010c0e13aa2a7ca0517ce1f0a217c10109d5015630a84b502820bc4179849100aa0f7608183d90971040e2488a59084e2acc5e1804310b212340818367872a2cc202ac0550922185452c842715661a3425a814106ce274c15e81d7086210d41fd83dd0dae2edc1ac43dd83761a0a1b3c49114b2109c55982f105e6177435b83dd0a9e10c421782bd04f60d9c109454f8a860fec5f843dd85e60bc42ee86b70d22010c30c82bd04f6301202ac6150922050415d8a59096a0bc417987ff0d36177404986eb0e22156416282110226015442c83858bca2b6c2d18385034b0f7425c4055892229640498711084e2acc02a868310fe10bc2f285e915b606942a785a290ff12441b3c367097115660a082f105e6124430a8a590ffe109c55984b5057a10c421a83fb0ab2010a3ffc49113562b5a2acc14105e20bcc2ac821513561aee2ee86ba8d1b05041798491084e18540888ab3057610c461a82c507f61a344b686868d1b12440888615086a0d4c0a082bb058a075425a84310bca2b6c2c783e105e20bcc61a80431642143634687a70a1a219a346c50b00761eaa25ac1410922185425a8111057610c421a82c50bca13fc56d44b58282124430a84b50cbf077c29084fb08560aee2f682bb086110ae21582c489f712442f484fb085d10ae2158bdc896b12d432f81ff0d1a1eac64087a68d1b1a343b886e183221e42346c6770f42223c3b644fb8bc613ec56d465f8282124432f44b58282124425a865f978e146415e8a48896b12d43d187ab0c12196a25ac4b50c121da43d08848896b12d432d8770896b1e841e8c84905830b9c327414189221854488863917d2109c559865d0c6e21fc08a8927058209642f2842f09fe0f4425c404f8922185438e877d0a560dbc0a0891110fe197449386390c6e045408982c104b2075c2ac83d1096a0dc41d387350eca1b84011804e8283109c1b2835f0e3a1df41b7852b0922185417981410862197c2f685e507f60fe41628adb03aa075c2ac858f07c21ffc1ea89ab18ce0dc410a83a700461a3436a83368fff1df42ac871d0ffe0f4c5b78b31074e0dc23ffc79100761e320a0c2f105e61c743be836f0a561244088811305760af43ab89d30bba024c2a18b21072a1adc388873515b605042d185e90a9e) (ReplayFast.packedGroup 6 0x41405e89cd0cf102f605e831c84bb085c132825d06390c160c786de84bb074c12e874884cb06a43bc82eb0f9219e40ff87bf0c5a0a9c5e589f71345085e3a482a7104e099445341a985f206a2090c1f50a1204820d4c7bd042e06a41de87c885eb0ffc226836085530ea41d283708353085c3e387bd05d61de41538bf905ea0aa42fc85f10bf61d2414887c30a7e08d40d48999148615d427842a9854e2fe441787c30c16074c1488755035a0b645c283ff05520d1c4d9870085eb1f1c3de85890f86182c01d8101039a123210bc2170f850ba631882b90e4a2e742cb8a7102e2140a10bc2170f9601dc18287c90c621ef415c87b30e4a13fc15382e909f218b45ce859714e21efc0b88adb092e140c2b0855f0d121a3c36586ed05ea022c12b82530a0e0d541ed45039432171c2e28253016302c413c42e989fe182c03b87cb0b7a0ba42cb850d03aa318c2838503098a18141ff87bf06aa1edc19f8bcf0e560b82286c60b059a0b5416c82eb0ef214341ff8125055214fe4de87008a1b2e140e945058c6201dc50c42e98c161f2c08086050aaa0fc420187bf0a0a0b5c16c87970eb6143416a8105170a04ac41880a10b72155c174450d880604040ea81f918c61c041a587fd159e06dc269821100ba1eda282c60b020215543df860508060fc403b82cd059e208c0ea81f9020a1e5c380834b16c6318c3fe8acf036e134c10881990f6e01743ad44ff8a4e14643cb84f903ea0b5c01582cc860b1ef410b87cb060a1f0a154c2a916bd0c1618284f90c5a1efc30487b30e4a165c28c864f0c96157433c89230b8e12444988adb01620f3c1298bc702da1cd2182c3050ef20a9c1708a6b052e0b3416a82d9020a028c3ad4305923a2d5a10bc2170f7a2fbc3e48305148624744e343058f7a0a9c3138305145a1f0a182c39d054e189c18283ff100a155c47986690ce612b404b81810f09085e31387bd17de1f2410b882f138d085e3de82a707260e4431383050f2e074c4028297059a0b5416c8217020a2e141ff87c30c1626641e384230f6e035c4ad44f78f9206544e344b585d61f22246c9b91485111e2258b16886b196c3e343e7819e0b8a1eec1c90e010ef646d86770f8d0ebe284821a873713443a9438181d227b420a81b7066227743e1437383321d6a1b0c35d0a660b2c455435185c60b840a481a9095a2e62188c51d088d0c0e06c868685b70cc44df42cb830a12ba112c631174108662b6857e842f0b643ad41bf8702113404e41ab8c0617ec20183ff18de0b3a09ec31d096620f209dc17d08dd048616b83030faa226c4d4411f8252156a039c18708dd01b61d7864e800b001409d806c800b00140d581210332085c08d83dd032201cc0e4871903fe1c52039c2db035604840cc8217023604141de858907ba01cc445895306e607140df87be80e704f40cb82db03220f7410b811b035624ec0cc8589013a0ef408f889b044a01cc1bc83ef0722056415387848357066409e8589013a0ef416d811f11360894090840b07ba00240d481ab0382086429f8819032e0c04188827106c20e4c1a883ef06f108661ee81c103520ef416d811f113608942c480730432173c40c831504e108661de82db023e226c11283dd0382162448f8072837f06fc41b886a837f273440f41218242239440c411f8606047a090c58907ba0b6c10c8121000a14fc04e81bf05961164468843506f20e6c0cb87d507de0e3c4c7895e87371624002809d08b20de416d88d107ce0f7c3ea898f12be0b341cd83990bee2f3221ac2db11a20f7449d89030352065c3ea82e085971f143de41bf838a0d043de412187ba08642c482db086a06fc16584b5039201cc10b8953024221342468840896b0f7410c858905b61c7c0d581c112aa01cc4208953109a123641b819885970b6c08d82f9059506fe1ee821905b6123425a84f7037e267c38341bf8b120f740df81c100e6254c3e544f7896a12342c4804b16d610d41ee84f70e3206fc3df44f78332162416d8836896b10d40cc858907ba07240398953038a1f2c2c483dd038a012c5b582db106e1efa21ac4351021123608d8216886b0f7421a85f10bf6123409e841e891b00cc07886ff037e1eda21ac3dd04320b6c5e5421791ce2062036c3dd05b6085c03687d5059510ae3dd879487f3124452443dd928a25821dec1f110310e564288491149221240ff879086e71c6437f88370e0d0d2630583490fd10d9e42580f90ec10d2630581c9069631fa15dc4030659086e26a81ef0e6507ae399872303aa0696082893281a7013c0d28757022224f449982ef05e6075414387870262035c06c80e505761ddc09a804d069219ec14a819b063a063c0538779190a08ac17282710b52034c2e6821b0489034e115822103d6071438a87f301a622741694349834a1d5c0888135009e24f4179871d05e204c406c80e505761ddc06b82870f0e24cc0ea82ef0efa109c32886150f220d241b383bd0a860d94342878d06be067c0f0850b0c560f842fe890f05c220a44d74367815a02bc02c85c90f02163c32a85970a12168a1a4c5190a4a1e343c0860b067e115429b84210e86100c31442bb8eae24cc3be8b650d0d0a1e08888d8847318dc56942078c1202920d2c04f0331050614687f704fe17f440089f905c225340aa823904621c541a48a14824f))))) (q (q (q (ReplayFast.packedGroup 6 0xd2c3f642f58a1e0bd2182c6830715073e22a8c7882e703743418c251896224202fc05f170d05a60868169092a05ca077c45501dd021e0c880d7010e1efc22683ff08420cfc3e14087817a1ec43ad8b5505de0a4405e87b10eb6021c0888b5505de109c182845500861f2c1c68797039e2fb419f85110a260d421c6c7c306db07041ee430587461f0a0d7ca490916051a036c181107100360d787cb001a1de417585a70f9100360d787cb001a182c03683ff0c4a108c07d80f30e02086626882ad0c0901b60d787cb001a182c05e87b100da1d6c1b287bf0432106c211845d01f603cc380871b0ce60b4210cc5ff07e217ec05e87b10f7e04441b2835f0f9618543928b55126610cc21881d506aa122c0b888310c56217410c858f0f2e1f1c2618afe843302f43d88b5505de19cc33241af835e1de40ca80bd0f6201b43ad800d04321f2431881af0ef2182c30a87b30e4a013c3df83ff162e108c06b80fb01e62184380805309a20ab455584ef0aba145c49c863508fe0c1452185750f8e0f4c595896b0a16280c3cb430587fe21c421c8604843306bc3bc860b00da0d94621838d0c962d5c2ae8401128e0dd4438841b01f612f44808701165611742688554835f01b43ad80e10c1602f43d887b30e4a0bac3e48c770c9e297c3e3855d043219e4292846107a60e842e285cb026e21f46524053817a27443d8400d817a1ec4036875b06ca0d2c4cc80530f9606bc2fe830507b61f1c006850f00761efc1af82bf00860bbc1ba82e305c2066c380815518b9003605e87c9001a02f4036836506da02f43d887cb0c62118430a83cb05d61de4438848b134e300432b84b905e616741ea8ab686db10041b643db817a01b43ad899900a61f2c18287c90c6206bc200834b068a182c1b285bd0b160f6c0068a71091611bc5e488b50ef223f4225848312dd0f6e05e87b10a1e1efc0888bf30f2e15040994305835e17f402987cb0c1601b43ad8365017a1ec463b864f0f8e157426f890f07b60a7418243db88020d940068b2b06db112c24f8a2b116a23f2182c0bd0f62185428787bf06be04444fd83e0835f0d2c20089010c161814268813386ea1c02029c40106960cc4305806d0eb606bc06b841900a604cc174c9010c0904ce20080bd0f6201b43ad83650c2a0404268804b0e022c7c20487bf091604445a84053817a1ec430a87b30e4a1444312851f0f7e04441aa8b4303c2078c1d0843302660db41fd8053104106be1a5860b11be06bc17485110ce60c12174c401094211bc3f9860b09a20ba20d7c40106960cc430580bd00da0d9422e84a70c4a11bc2bc8353009612940688701035e21743e3852517290ba63f6860480db01b417443898aba137c26d880d0b8903de288836280db01b45f787ca80db01b43df80bd0f620154103406d87fe113c036860b0fca1b9c45480f70e021de41c487c7190212d21c4c4d10c160ffc17587c914be1c4c33686790c9e143c1c487ca80db0d9403682e985d21f22036c44f0c122c5c0368a08860b02f43d8844b08ae1efc168875a8563083c0b684c2835306a4075877901d200860c8875a8037006c01082108163171c05885c4853f0a7430a8b55133508160888932835306a418241158d4a09dc102861f022e045416241a9817a1ec43d987250352157c2b0829f0f2e01242d288910c8203745f8429f835215842af829f017a1ec430a87b30e4a080c15880490b4a1a9c14e88910c8225d420a80dd0046045c0f081bc85d30bac0c88778835306a417443618c2a148445742e98f6601241748562853f06a4024829e835306a41988415122e12240ca8778853f0ba43d9856306c21e5c05e87b1053e18c43d982e90d161be4347872505622e7453882f30d362bc456a849a87171a6c366429f853e0d863d982e90b4a1c94150429f853e1f1c05e87b10f2e0ac428c87b305d20e2c36487251122190460a840f082a17a40118881037a07845a08932856302f43d887c30aba142c4488641036e270214fc2e90f6616f42b141a98f86157c3e385490a96157405e87b10c2a22440db84f30a2e14ec01d88af0f2d02f63d98725035202f416b82d90f2e1d6c074836107b61f24024829f0aba0a8417485a50abe1f1c33d86af122e06dc3e183310562145c27942e9890a2a2a158c7250f6606a405e82d70f2e0b643ad83db0f920a7c150855d06c201dc074855f0c66152c2a487c70cf619c4529891708f61f2c19888bb0cb213cc2a18c3900750a863208c2c853f06a405e82d90eb603a403b83db0f92012416b879706c20ae43d9872516ea121423d867b0ce61f1c3e585270a0a18c417485930b361694359846d03d30a7c15882a103d22942236c077056e06e45f886a114350f6e05e81a905ae1e5c16c8361054e01dc3ad80e905721c9433c866d0cee1f2c3e3878f03a6149c1ed87c30c0e29ac32782970432243c48e846d0ae61de42cb847d130628621edc55d0c9e0ef630387c286c31f0c05e81a905b21d6c0748a5f0f920b5c3cb87b30e4a0d841de89ed182a10540dd81b9075226943678abc877b19041b0c1a9017a0b643ad80e9060b0bac3bc8b7508f60652167c52b152d09962228405095d097633d8305063902f617c825d0352085c3bc82eb0f9202f42f8862d0c961efc0ff8678817b098c3e582ab035219fc16682cf0f7e) (q (ReplayFast.packedGroup 6 0xe3433440bd817a1bd2165c67905950b6e3ea831c8597192c090c00d190a20f2015c12100550a4e14986750c990a062f8866a82ab0b8c49681550fe6116c053807b05010b0e22a887a852f160400642938af60032141c577001909be456800c8437172c12a85c4838f14f40e38caa83bb14742cb83d307b20f3c071826f1492197432b81dd0bc6179431b87350a021a3c10d8af284df14742cb83d307b20f3c24884950d46131c52a8aef0a5103d64638193104e24fc07a822b029a058c3f5893b0a2621b2135ca01130e15744a542678db60032132ca7f0019070e0e1800c84c7135419740bf838e003205dc5d718120fb405f80990176242c100421580a2085211ccbff0f3108d63088c44805700ac41142238a4a26d210dc4931701085e2398c110c69081e318860f0b36196412985c883db11fc56140e7982a165c0718bdf0a022c7428385e90992095c45d840f081a291c07385c507521d920ecc4c903b22db20f5c9eb0019078e3d4800c83830eec0fa822283670d54599861d168604440f081e3104906a6147800c834709bc13583b482fb0b7440c830705060c72099c5970161014e16b8005054e0be43a481d31726014c53f8a6b052d014e41d8677000a0b5c17c82a703a62e4c0ea82630b1221e41338749036604cc428805310d60e541fc82c08267001416b82f9054e074c5c981f11076014c0f6882b0c5a27dc149867f02b2268c05a87f3030e0714322824c824f0c84416833681c7123c58640bd84b630e2049c47b0d5e06dc5ba82db122d021e352811680db07041cd404380861daa034c84101261f5a029c2d7042d011e21180e3083900861eb85ca801b00343ad819100a50036034800d00a602f43d880210f7a1f0c52f866d0cee1f2c3e3804f00da1efa010c047001b014c05e87b10c2a1c943e481a903221d6c14e8069001a0bbc17f876712f623b416187cb015204240868631134e196424782590cde0ff42f7823909fa068c34e400d8f8601a43e4805300421edc0d487bd0322182c006808701f60d2c64a842301c70ffc22e408780a60a4438082ad18f501a60ca805380a61ef43bc81a90f920ef401087b703521f24034847d12de10d2034c1a90f92049c3e140538ef20bac3e480478f8600843db8a6b001900863e180bd0f62011c3df80690f7a00843e482eb0ef206443ad81110c16038c3cb8bed0a6e021c02940e3808e1efc05e87b101c6013c3e580210f920bac3bc82ff052201a43de836d0a7a0e6c5d4870081c7008427b406987c2008602387bf017a1ec4010804f02661ef41b980bd0f620444071402180421f2c33681330f7a02f43d8829d008e1efc32585f1147a0dca010c7cb0cda04cc3de80470f7e02f43d8829d00d217c40ff8779147a0082099c0470f7e02f43d88609040e013c034cbbd0f95011e023844d0f7a114c3ad8451084e02f43d887b30e4a01a41b4877880d3011c22687bd03521f24229875b08a201a433686770f961f1c036c1a90f921ecc0ad87c3152603a453782ed0d8201b434486f3150e0e0424583c5148501b605e87b10c2a151c31b85931486195c24583c480d3011c22687bd035201b43e4404780d21ef41f0804700db297c3e14047808e1f2c33687c9138e011c3e5866d0f9206a43de82ff00da182c3e1406d87fe01b45fc8c170c8e290c14882e1046a1c02036c5f7055a0abc60b8700808f011c3e386770f9206a43de8069926e1f0a023c06d03d619440be85bd09660994287835d043601a409985bf008d04ce1ae850f080e0dd429982cb087d011e0be813304360d7428780bd0e0222dc19e806b0bfe180c1bf88dd0e6616ec1f78c59008e2f4a099c21b06ba143c396811d00e20b74380893b06fa0dfc5df83ee80d30d7405e82f507b601a40994265817a1ec413281af8a3206ba132c5190b2e19440be85bd0966080c05e87b10e4a0bcc17887c30c0e264c05841eb83d601b20d7c5970c2a28342f38b1d0586289432e406d8b7a02f43d8879700da273c32880bd0f620d74287817d035e0bf449e810504ca1c8a036c7970ca205f42de80bd0f620bbc0d783dd05c601b4218844106a60c42218c0bd0f6204145f643dd817a1ec42fe860317da2d2418841af82fa02f43d8850f06ba06bc3008603055a2f04299806d020a24cc17281d512ed06be17082e300da0f742ab858c82fb19cc33d87cb0f8e05f40d784d30f8506960d2853287bb143c21f8bc10bfe0fd462682e0835f145c05e87b10b2e0f740ef81ae87bb1e5c0f5c53d0f8505f633d87c70ce61f2c05e87b10c2a07ac2cb851902fa10c421c8353098a14020bec1eb0cf21f2433d87c70ce61f2c05e87b1087a0f74220810518e204142fe85190b2e02f43d88797173a0bbc45182e303aa05f445a889b132110f62fe85190b2e02f43d8872506a610f41888797173a0bbc17982f101620b8c2ae87c317ae0db406585e1138d10e60f586790f9219ec3e386730f9610c41a980bd0f620c4428c85970e4a2e7417982f1016215743e1892503521ef2188c615062110c60f5867907ba22ac3de83e183521f221eec67b0f8e19cc3e586790f9218c453941eb8cf219cc3e587c90c6202f43d8861503d604043e141eb8b7622c40f5416985e605a2071c1950262038c3bc43db87fe278460182f4871b0604256438b867e134c39b43518a26) (ReplayFast.packedGroup 6 0x6e41df449f917a0efa1f7c631009e124424f8c2087ab0f541678c3f04a21aea1edc2eb05061e32146c5f705c5056640c818d05020bec172828d02b20abc170428d90320a0417d82e507ba066417581a90b7a11ac0ab867d06ea0e5c1cc89810df618c4027878904861e1c500855d049200bc122428b835206441f7828d051630c41ed44ad854e16c224fcc010de90a3e0d4849f0ce20ae4101812d05be0a3a22bc4570f0112962b385d280bf070c02f449d82de127224fc981117221da1f1c3e318d5126e1408244805b00b407e44939362174a247c28303d613a45d18033119512362918b0089130a9c1718b8502ed12163d28759165e1eb2241c03d0f5508be26b822f0ab511fe29d8bfc882f105c43d4067892e16ca006c067001902be057800c82ab055400641c7838e0032239c7470019119e3cd800c828305040064463909e003222dc935001905e60bc800c88af27cc00644418ad200320bfc17f001910f64eb800c887320a400644358e5e0032218c4ed0019105e20b800c881b1f3c00643fd8c5e00321fcc7c500190fbe4a5800c876f0edc00643e18c1a00321eecc8500190f6e49f800c87b331d400640f581ea00321ebcc490019018e031800c84fb09f400643d1984e00321e7c54500190f16522800c877b30cc00643b396b600321d5c74100190ea6463800c85470a8c00643a58e1200321cdc83f001907460e8800c872f27e400643958dca00321c6c80f00190e063fb800c86ff28d4006437d935a00321bbc9f100190dd648d800c86e72414006436d91a6003203ec07d001901ee03d800c847b08f4006422984520032120c241001909fe13f800c846308c4006422f845e003211fc23f00190d862b8800c86af15bc006423b84760032040c081001908b6116800c85130a24006424b84960032123c24700190926124800c8107020c006407f80fe0032160c58300190a462c2800c848b0914006424d849a0032146c56b00190a2e2be800c838b071400641cb83960032115c28b0019036e146800c81670be43aa40a581b6267201ec357007a00343ed8866807b0a4443982c11092235c006829110e602943b889670cf2014c3f082dd007a1e440758891119e06dc19888671522181c5e88245045602ca052c0a506af21cc148c03d13b50296052835710ea2fbc148435790ea17dc2f88a8305fe2192052c03d0f22200c3a680a50c12212402987e104d60482188c2ef06ee1d9a052c03d0f22200c3a680530fc2029413583d08523217c490426b809e0da207ac4d70e1900f601e887303221dc402987e1053a0b0442480e9056e00340db803d10e60a244bc8c331496054449f403d84d600f407a863b0966065207ac1910ee2080c1488873032a0aa407a8848855303a4357847b084a007437742918ca209ac5418827060e20ca135c1910ee20a4442480e9055200340ca826b0bca2612154c31910e6064c32588a500190a46173829111ee0eac00682e712950a465c6800c81eb03d4006428f85fe0c72121c44f04850a06115800c84870ffc58b88a90b860ca20bec2ad046621b209fc66d02f9019e12182dd126604140c881970766019c016813e84b3096412d88ec841705c463641898a7a24520a3c2430019050e2cb801a822f1a043828564822b1d5c08887888227215c42883970c0e19e432440c38c1617fc58587c0815f15bc2c18a4a8037006c0cc831080bf2aa4006404588c612e200dc361099217ac290888703be228c0b6803f0c2a0c9c188812d00be06dc10780450fa61aa400d81170186224200dc16d007e044c00d405f822a003402a836109921314290888703be228c0b6803f0c2a141c1938311025a051c02f8113003602bc107401b84a609dc2a186850036315202fc5210406017c139825304ee19bc36e835706ca0f4c00785c50aba09342758b5d09e502be1b084c70bc6148444381df114605b401f86150a0e0c9c188812d015e044c02f825304ee082c33781430dba1c2c1ab83d30b8a0aa42b2414383da130c071879e80bf2bfc2e4835707b21b7434b805e815f06ec1b084c7099217a42f185eb0a42221c0ef88a302da00fc30a8507064e0c440968bf10d061ab435280af022e07b4175842d08d2050c2398466828f003453f887305d61b8208ac521110e077c451816d007e16f402281b702290116107804504a61aea08ac00d00aa15dc188828f048a08ac40c40af8c2a02bc129811480ab01544348521110e0bbc0ef83110502051c0548045036e0bac3e1878d118e0a4438780810312161c3f54281849e20620a3c05510d20d842638521110e077c451816d007e185428383270cde190c36e86c705ee013c071835707961a6202ac0550ca218ec290888703be0d8426388a302da00fc188812d028e130c057caff0426171c2e480af074a017c2b286f10d25051e433881905022e3a02ac521110e0d842f181df114605b401f8615064e0c44435805501c6195c17888510916051c2278845015606443c6431186220db40ef85210222228a1b6c31103be148430a82a511460c9c1b08507099214840ef803f06da0d5c36b868300a2006c09b436d81360cf615a896886230c4419e877305d606543ab433d86221dcc1b085e3067a1da400682eb01ea1d5a19ec77305d61d5c190c26b00190c46132876c85eb0b8c1708897125a))) (q (ReplayFast.packedGroup 6 0x394024878708ce1df438e855d05060b043c882d307a617142c7800716561e5417f80cf10a61dec1b78788800f0a0c3c8855d044a1e0411182770a560f4c10d80e500921e1c23382c105a61004305877d0e3a039c080860505360a9c480877b0032001c3ab805d12ae1b345648a3907de130a003c0490f0e0d2c30580f90845000e07282250f02001c00880030ef60b6422088190636126a001c12d0a5601243c3877d0e3a0a7404d87150576030415782b1055206ec0dc836f03be000a04dc0490f0e1df438e8463069603e40808add06de071a008c22d055a21b406d8244800f039411287810eae001c008877b01360364084895a80231d5c02e80490f0e14ac00881d5042609cc1268245005a08b4044871480230a9c17c80490f0e00440448715045a06d2044c60b08c60d2c5d340118eae01243c380d701fa256c23181051011001e3ab80e5044a1e040248787000e004406082af01361dec17c808903aa0af406580c9054102263bd805d0a561df438e8213042206ec5f881b90d72046c08c808904f62c840b78134823304642a1411b85f2080c02487870c16095413a82530f2207a406782350cb21e5208ccb65169604644c6409b80ba25b4564833d00921e1c305877d187e0b3c04d86870b6a09dc3c840e580921e1c05f81cb03861ddc38a82bb055e039418082a881cb08943c081b7017e1ddc0e181cb0e2a0abc29580490f0e0aec07282b10ef60b6408d837506fd0ac638e829d02b21e4415481df17da22640a182b0855301243c3860b01ce2622072c2250f0206dc05f87770386072c38a82a9018214ac02487870efa1c743ab82cf00ba07544b480e5057a1dec0eb8ac9046e1a1c36a8bb307960cda15ec2af06ee0f9c15782bb0c161fe416a87f30c5a266422e842085530abc024878701ae03c406580c911221d5c3bd82cf05f20754150c80105a9089602487870c160cfc15082b305520e2c21180d70f1608940db80bf039622443bb87150ef610a418080cb01922004172872b05a908960248787067e182c211838b09e614e429e82250eee1c5418080cc855301243c3833f05660a8430584230f1601243c3860b067e0acc21183c705820d5c16982830542089438a87f31202033420488e105fa12c2112c0490f0e0f1c3c4860b067e108c3c880330a6e08943ca82ff055217e430082f4855301243c3860b041a31443bb82a90ef50ace02487870c1617fc200840300be1c5423182c106ae0b4a154c11517d90a860248787067e116420e829f80921e1c22c80f901e21c540e1841682ef157412241558cde1bf2067c377054e189c1ba839705c605dc0aa80cf129d054e1e9837080ff0abc17082e30502055c0a980a7071a226c03f824c84e309943c940e789f2039a0f4c2830b69071e227878881cf039c3bd412187fe25ca062c289038d024e2848071075e0474478404981260124047c1990ead01260628203012623ec3c9812105521e543188ac5011e1df438e80e9009216243bd829f11220bbc17882f3036e0a2441e813703e60a040268271048a08842c7855d0a2e02c2062c09311f61e4c09082a90f2a18c4562808f0efa1c743bb8527018a1d5c074804905660bec2d286b30542141415e859b03d10bee2af85930a090af623685a48567149c03b829d02d60a7c4b6889103722d3c1df82bd117903160cc809391f61e4c09082a90f2a18c45628077011e1df438e847b042e28045cd80dd1176157c3c485a501261ddc293808d0f3e0a845f880ed056603143ab820f1882075c3bd409391f61e4c15481210f1a16f4259808f0512142c4ae89c901250aa647d87930242023c3be871d05521d5c07482fb08f6023448b8b750eee0cc43c6855d08610bee04782b58ce6188c41e42a991f61e4c047851105fe06645a3848b0cd214bc40c415f8a6220f2090c79111f61e4c047878d007604840db81eb0506057c3ab80e9012606a433d826f0f6a09320afc2a90f21048647d87930242258c0af412191f61e4c047803b0bda0aa43ab80e912ca1abc198828302421cda154c8fb02b21e4a0afc1590ead04ce566868681cf1444287879501a61e22047c15f040623ec3c986110efa1c7415a8757011e18c4099883d08f60aa425b896f1402146423c80e70abe2bba099c08f02be23ec3c982b50eae03a409881050512080c38e824f0502239c3bd8891021a06dc122855d07b61e4428c8132811f057c47d8793056a1d5c074813104061df43ca82ff011e19cc41e851506ea04543bd408f81d20124308847b05522cbc25b896f0a3211e4047849c856b057c14488fb0f26066440c82dd12ba11ec17d8281056a1e541878c0f072e1e44157896f0e2a1e345cf8780856b1e4c32881590965057e47d879302be0ad41fb875718820664568878887ef03a415a88fb0f261ddc1808131020a06b431683750f122cbc41e42b591f61e4c0af877706021dec0a1801b139e1e4432a815905be2d1c12e415f8eee0c0429088fb0f261c743ca815f0ef6006c0ef8bed139e09640b686e905ee1b1436986a7085a04b40ac83f70f22130c02d8213041e2a6459a82b50c82158419a8412885b1d5c0748a5282bf0a9c3a481d30c4e10b40d68489024a186c460815f112d10b63a482d90e56267a180c2ef05f2273c3bd427f85b22064180827f063904662168118896b) (q (ReplayFast.packedGroup 6 0xf741ff8b1704fa170c47e833901090dee15381f1190e2f121b7c0d703322bc43b9434f85de0be45aa87e284c701f40408767072e1d84157814d0f0906760a68760831b0ffc2278197031a029c1ee841e823b0ffc585819d106a0474287890104c60e0a1a4c7ad00361f8a19ec2b30562029a19bc25d05160bd20c2c2a105a504ee0c2813a86430c7440c82de833b04840ce8834862f13341f4430f81e6107a186c445033b06141834083810609320b3c29f05a5056e0ad819c810b056c04240ff82b603fa001c1670005062e0c5800280fb01f400140818102000a07dc0fb000505860b080028327064c00140f381e6000a041c083000505460a880028297052c00141498292000a0b1c1630005053e0a78002829b053400143098ca212ca183c651095d0c0632884b0812b194404a42ff8ca216e2028c66900a10bee330805085eb199402842d38cc60142168c66700a10af63398050856b14b402842b386120142158c30700a10ab62538050855312ac02842a38a5e0142150c2ff00a10a7e2d7805085370d3c028428b861a014213dc67100a109c6336805084c31444028425f8c4a014212ec62700a1019e31c806684ab188458841dd8c2e07720c3c2ab030d094e307865684a30bc460d40ef8a3203ba125c60b091d070600281c0846f185c27d42358c3a22320e6c03b039908ae30e848c82a714940a9401183860042114c6310cb102260e1808880570b5c015417f855a05fa0bcc26102f101ee11583d680c701ec0314225800a2ee20f1c4cf03c502be14180ae823b143c08e41c983922c4a05bc0c3016d086e2508050842f18241e240418c160e4c4dc403f807e01044998728842b1324630421188ee091a08fc231023d04fe2518050801b00143ee88c511220034028813f10d2081e175808e801b00143ee8509036e01c416e804f10a2114c144821d03aa11dc006412787a612ec3b6847d011d007e1e985c504361d1410181690b26007c00c8b35176625bc5c183a7024d00660698018836b18c40da41f788e22dc20acc12d051605620dfc1bf06f5078e1ab8462830f04941ff81870706035420c8c4683b3097c25281fc83af31342ad41c785d6212a0e2c857009e1f8a0dac2eb0642000a0cac91d000506462008996830718c456d4171852620720b7c2eb10390506175802c827b07ec1da412f8686078a077c5270a4a1eb443480ef1039046e42081110fad046642388d50a1e0d7a08ac1c504f9041e1ff844d165903f602787a481f3082c59040f78f3a2dec3d240e7903a2dec42b40e580060aec48c40db817e14da069cb350849033e59a8136819706e40eb8891025e24ca064c3430e5902de305833f125203c42018af681370ea4001409388a6143c049408f8322000a044c1f7045206d2028c92b05d62a0443b404981d629ba016c1950005009612c85c704a2094c476401f92d6006613c85ca8007000c3c640078662296c1c4400384e201243c3860b00ee000c00387910cf606a4141801f017e10f400c401f800e1e4403b8003003e066441e837505bd001e00380770006023c2ae863d005a009405b877b0aba14642de80490f0e182c3bb81df0036050c2c785c10f2a250410782ff0a2a17e40db809b001e13aa012c02d011e15842af855d000e14642de8077000618ec4e2819905f2032c3ca87570eee2e7453881d902e20144012824d00f3063c1c04051891601243c3877d0e3a0142016c08f0ac2157c2ae80070a3216f403b80030c7601243c3877d0e3a19cc3ca8b9d14e20bbc245817101921dec0cc875701961ddc0ec802d00a306dc0e581c30e2a03040448789092e1e7c10a8764805b19cc3ca80c90ef60a9c28c8025049a092c1c0831702821cac0c140258eee06643ab848b00921e1c3be871d00f200b406080890f12125c34485a50f3e1d9411b8bf11512014401240898896311a016c0490f0e004438a802d0111032e05f828905ae0914140813c8193050c3bb80b7817e0a2412282811079023e003851900ee000c38e808f0ce602da047c0070a3201dc38e808f016f1e543188b9d0b2e29c42e3817104a6140c00d80b0811f001c2de807700060bfc28a89c50f121dec04d878105a2023a04dc77b00921e1c305833f08aa0acc21080d7053e1d5c08a8130803f132c12e400780921e1c00386030802100c159817f11c5001e00387950202039c03b800300921e1c30582190c0a0a9c157877b0e2a034c1a584470f11001e03b82b5000701243c3860b044a1e04072846700061ddc144800705060b041698401003e026c073843502020d2c174401f844a1e0400382830f2214942ae83d30b8a163c07280490f0e119c16082d30c6a000c3bb82ff10a61e241af801f0a16040407b401f87a617142c881071646007c1e58126800f000c3bb828901ca08943c080490f0e182c0088439048a0a04003801901360bfc03f834881371e441e9851f0c7601243be871d0f2a12cc3188923042e29c42cb820712ba07b42af85c914aa1d5c2d280ad0da62e0c19b815280330a2412683cf0a761ed413784eb016e19c4249400780061ddc14480e5048a0934024878708720044233822505461c5415d82af0196032447084f5000e1e441e7853b0f6a02dc2e940078f2a18c402585bd173a29c421582ef091620042244003800608943c0852b0406) (ReplayFast.packedGroup 6 0x42616c81aa81df163c02840cd82720284053408386be032202ac2cb0ee5014e1588166803309ec18b80b6801b003443482eb003100e616b800505f20dec41e403785160af416b800504ba063c41e81f111ce0b341558337027e04aa00fc28b06ed006601b8019005a003418a831b0326062c053828105ca05440a68163003e074418440378326062c0538381011e1d9c140831d05ca05340b1878f003f04541be870e803b064c0c580a7072e0a0405082e5055e058c0b085131276051a00cc01905420e5c0c9818b0702029c14080a105ca0abc0b181610e1e144c01b8146803300b40068869108a11ec047819303161db41638381014e27b45ba8281036e05da006c019007219dc433867904e201dc3fd8745001a03840518137020a015410180530fba013c135889102122144422801d037a068400f81210b2e085200fc03904e21d1433c87fb001a006402a80530fba09ac4228c430aba2dcc33b8867102e222400f4055807219e400c800d04e2028c0828b730cee219c43e87fb0e8a1e9c50280df005e211402a87dd05f20dd418c837e80ab03840658054805f028c070826b08fa29844bf88bb1851003601c82710cf21db404187a7000a1f740278851003219dc4338745001a2114304844f042e00bc1fe8242805f0a2428c8597035e0bcc17880b1032e20642ae8281005d0036144876d01d611f44bf81b7024e205c0068caa810700e433b886704e2006433c87fb0e8a0fe43ee804f028605ac4288083108a182410b83ff089e0474575408383ee089a00cc0190fba0196153837503260522030c5530aa216ea00cc019108a310c10b83610bbe05440c9878501de240200cc0390cf209c403280e9112206dc5378169009e214433b88670c761fec3a282ed0d7e1af434a86ab028a293c5f887a705120ef404185df080a0544096846f0c9e122c2ae801906ca04dc5ac806081070a440414065811e1db201cc03903a6055c032876d019a0b2c3fd874504d619341b082910bbe192c096c5f702a2064c3c240cd80ca1db416580390ff61d14096805311b61f74066884483a7014c3ee415791b62112096c64d06c20a44325810d0bbd00663a2881711120f4c0128018821b0a840a8828c80cb259c01cc7a70a9e19341b082910bbe236c119810d0fba0b2c42280e9025a074c3a4837511de06540ab823b047a08b405380ff12e2233c38788170662019401c410d80ee1e9c2a7864d11b6211411980e9152215743fd8745053a25b444881b9169e04345298025026108ce3268a910aba1db413f87dd0332009413f87dd0c9a0d8414885df11b6211423087fb0e8a023c113c0ab041632b210ec0e9053a095402e89a084130cf417a4205959a24ba098c69f077e256a02ac0df0ff61d144b48a5302622bc41d08817020a0424428859500aa04820f7c58f00360a6a0a4c7850292029a0f0c615142d06ae0c5819307020b6a0d2c193014d01e603c831c82730acc09c40a18562028209cc14905c500be1248245005e021205bc261067a02da081c13f05e903be10b85f701f60204327800306c2054400540db80ba054a064c261056a075c1fa40b7853609ec169409783fe212a038c0710fc62074101809f100e1d4405b80970ee502de03b896f01c2028c1d0848108ea2e0c09b810908d2016444086e304f21a640f082150a9222fa04bc0971039028614082e0812f025c43482dd0b7a110418482a1103225bc140847d05c20d44425409785ba16f422083090542031c04b407180e2024e00282d70ee60f0c051407184ba18b407340018f5a207443480930002066429e8070800304043d6881d0a7a1ccc42b86130ee6036c42583f300561f8c0888000812721a43d6881d03aa07d43f1809310ae028405b8103033102861028772812707d43f188690a7a16f4403875101261dcc050844d08a2212c06681aa814307d43f1810103de03bc0ea81a4813f1464293852510d204043d6881d014203243b9809f03aa07bc0fa87e3040a215c22881a501df17d4203820d06590326050819881270324049409f8a3221a408085170a4a207439988570142149c3d6877300561f8c04f80ef1095027e088861302020fcc000c0e908222324441835306b20e7c36b82610da20afc19a82f11266000404f40a18a4a207429387ad10d21464080851702721ccc42b80710ee6184c01587e3167e013c08882610c560d4c4db843310960fc43058537067e108c079862880e301c410487e30142206209cc525103a149c3d68869018a1dcc28c85270f5a149440e88690a2e16f409c81ab8ee607d43f181ef03e60754080893311da041408882ef10ae16ec1ae817d0ec208340e48ba50bea15441d6863f05fe0ab4553417d855e053417141398a32149c3d681f50fc621a44038751019a036c42540cd98fa0da2050c10103e61ccc42b804f04c20a8c3a540978512212c09c809701e20d9c0cb817d1031025e18e821d0326033404b8009006a00cc5df8a1101421dcc06b8131020a089c3f181ab120e17c412e862d0612106c142845c844f0ae41008338843b028405387b902ea0b941198033004e089c10e84770673142c43442338142029c0c580cd819a0ec2050c0990142056c07d80f302c21d8411982e482730c7406b884b107a066c0cc802d097e13041bd87e302720dbc4488857036e)))) (q (q (ReplayFast.packedGroup 6 0x32421b817900a1008e1ff810103220ab42aa842308de0e9418380d102960ca41c081b10489000e00180230fc6013c0cc4119820202dc0f1817f0ec20c34157811e809f013c42b83ff0a1e0644205818d01e208641b340d99316073424140b783220c2c1ad83448047081c001c0b700061f8c3a888730ee6027c01181b7017e22443d680d9149a0682011c7e30ee621cc1bf8023023203840a988eb0f59054e0808191072a0c641e1876106c20abc44a87f30aaa20041a7885680470dfc40e8873013e1dcc3a88191033e008c3d6816b12da00442ae802103420efc06c895a82331dcc1bf881d0fc600a43d6816b005a013c0b4895710ae0d4c51c83ff0a1e05ec5b2402986fe08fa011c009072a0a241ad811880070bac00180b7032e070c0e582bb017e00a40c8855d05ca0b9c0e6842301e6068a001c0b70052064412482df05d6000c0cf82410a2e00fc008855d060e0e6c4058401119a108c06b84d9005a224401280770612054c0b480cf08ae008c4b481d08483064405b802904920bac00182df02020e9c185855d0662202c0e688cd005a054e0128309009e115c1e9815301f20dac59a8a38839b262c1dc4003816e00a412482df000607341838196839b00a412482df0006145c08081910636157417381a3080607320d1c02d05be0c24023845701ae13640f780fb07a603e4067804f004a1c0c51c89d8800704040c8835b074e0c2c1a282db0652053c079800311be00b40c581930482117418480a70a1e068c18e424985d608fa08cc395023210345a982fe847f0e5414481010632062c0c98075014e07cc1104029832207f41d6837f07060eec11f81c303960b7c124802908aa0bac1dbc3090379092615d81fd03220cac17581cd81e6108a05bc101032216f401d8267050607a41d582c7036e02dc19881cd0fc61d443b9881d0f5a14ac02e8169049107360c880b703d2070c01d810105060b1c49d8267039a143c22e82eb01e6237c1db8344839b06440f481c30076040414182c712760eac0e688950689003659d800c87a3265400641e383c60032097c12f00190046008800c800f001c00643cf88fe00320f4c1e90019092e125800c87970f8c0064107820e0032044c0890019072e0e5800c817f02fc00643c798f20032015c02b00190316062800c8187030c0064297852e00321e2c43100190f0e21c800c8783118c00643b387660032057c0af00190e6e1cd800c8387070c00642c385860032132c26500190ef6596800c877710d400643ab8756003210cc219001901b6036800c875b277c00643a988e600320e7c1cf00190e161c2800c874f10bc00641cd839a0032106c20d001906260c4800c874b302c00643a3877600321cac50b00190e4e3a5800c871b1f7c006438b90de0032080c10100190e262d5800c8707134c006437f8a6e00321bdc5b700190dd61d1800c86e714d4006426784ce003201dc03b0019017e02f800c86df0f84006436d8b5a00320e4c1c900190d861ec800c80f701ec0064347868e00321adc3d100190d661e7800c86af2c0c0064029805200321a8c94900190d2e3f2800c868b2664006434394be003219fc3c100190cee1d2800c86732f940064337872a003219ac8f500190cb6314800c86432e7c00641eb83d6003218dc7fd00190c664a1800c862f0dcc006431586da0032186c35700190c2e277800c860f137c006430589ca003217dc53900190bd61a1800c85830b0400642ed868a0032172c4e700190b86270800c85b70d2c00642cd89c60032163c4e900190afe275800c856713c400642b189e6003214cc4d100190a46267800c85070a0c00642858a760032137c26f00190a0626e800c84370cec00641fd867e00320ecc53d00190706449800c8323182c006418183020c1a023c00d0c16011a0b2c00d0c1606420afc00d09f200ac16b81c08083003413081010c1600ec141829b03d201040ec83b4823f003408084630c16004408f82bb02ca1812039c00d0c16086c2008072816f003433d803b050606a40af85d0808b0d6c36c804481330034080803b04c20a6c13d80b7076a0d8c17d809905320c5c0fe835f055a205213fc3c7001909de175877284930f541b841a5800a0b5c17c81a4832f062c0c983810ece029c1408197049109ae047876884ab03ec079873c8487023c3ae423d811e1dca11dc2f90359076e34d81db11d905262fb83dd029108ce52983be845b053438f4217822a1f8a010c277004105c60b8881a835f2d540d78856842b03cc07d876083ef0a043a7830b170a0b920f7c0f301f61c9a0f3c30d087d074e053828105c9074630f85430d061acc0f382a480c316ec030873304da0bfa0dec31d03261d9a0d2c37b02c10686307829d019625b4182401781e6005a0cbc16305c9051613d81a90289063e153818e81430a84101827b035207bc19082d30bfa0282086c2a10bee043417082310f5d0076150801c8167097416c80b30959063e0c980cc808b1bdc022417b820a25f2094c26102520ad41da4019853606a400c413385de0cf4476893d015204ca0bbc14502cf062c1c04161831606920abc26104f60a6c0c24145863a04e60c9833c80a709ec150805305ea05ec0d2412b84c21014156835d0891049e0758c36824301744f182ce823b0544001410384be040a08ac3751079) (q (ReplayFast.packedGroup 6 0x20440208c1f04d50106001815710920bac135803587a601744ab8ac9008900c600c8077000e0e0c00187a305d60984018826b000621043f8829d020225b408d81e116ca07541cf83530f06221410583fb0d0d00c604d837a8033001c0208019006a1f8a00cc00700620064020803510ae07fc04782870ee5010613082a30081010e0b686e88033080c01f801900420dbc2ae803d00860bac23e896f0001010e1018043011e00043b9809f07a603a406980250b960e8413c404388f62dd401dc08f01d225bc3b14019872a080c0808365003216ec01e82a3000200d6175816080630a7403b800700620e541308003020200d4408835f00420dbc1b1855d146600f201ac289000603143b4811b058a075418a804d026900c60ab803d053a098400180310aba0b0418687ef055a00d4408852507a617142c782a100a100d61b989fd025500c605f8003078a00841d782f50e3e0a8403f4013853a183c074816912da224452981b902620bc4366400784ca001c0018035007600c4003800300260084103884b0ea2201c3f187ad011e049c23e80490372089c0b9808b03b500c60038003006200d62ae82c1061a020c49c847b0fdd00c6001800700260084018884b0ea21dcc40387e3103a1eb4074805d0a56294c05281a080630bac0cb4021800602fc14480fd0789004e0bf837b017e0a241e281c9048a086c19482310025001e018855d000e000c1418309004201a450781c480430a0c001803505061574230844105ba0364103884b0ea2201c3f1833f103a1eb407c83d30042171423c8b308063000c018803b80d206d40e24031800e11840018031007600fc04782eb1096201c3f187ad10e605ac113403b873a143c01880910722000c080803b03520d5c08480b70259001e00380430252018e0a880618326062c3b381d2806b04041c18060800f1014287800705060e740018101006a17dc14082cd060a0f74096806105fe03fc22f8363076a04641c080a700c6313405a814680c710141fe806307321fcc237843b01a900d6202850f000e0a0c18480030202181410c8901006a0b7c1bd845f02320e040de82eb16fa1dcc3d6896906a100d6001810107760834198834d006a047c08e4007800e036c021812d02530bac0518c690fc5047e5be82eb1225036e06d8006823312a409d8442821307ac07ec34d0499024608083830b760dcc136809081b700c42f8839d00060f74096809101a30bac42587730133210c3d6409182020e0c2dd835d06e60bfc0d38c4d03520912018c39d000604041ca80bf05120f141268245069a00c42dd83af04d20e6417f80bf00fe2534137831317a5001e08080990122010c00380db025e0e2406881c30bf61fcc400846f05fa0c0206dc19705d62c1c40e40d182020e0c1c482c70386225449d40918202143c20280910c0902de17581b7024e212a048c405032e24040e5845b02b605d40484099817e0e2a003c0fd0f31000e1328007000609840c88101054e0594302809903c60f04160800a808307cc1c9400780820664003408385820c34553404181a2000c020887304c202dc041881d07a61f8c14e80070322040406d8b69056e06dc08c82a1072e0644205889506ce042208cc119154e0d1416082b282130a841cb81910802225430283a5073103d60c88401112a08641a58398816f06440808395063202fc1dd83fd016e2254194404183220eac133804081b7023c00340d1840e001a041c261000e040422c838306fe020c0d381c30396100419580f10779000e00384ad0005033e18482eb0211000e001860f019e1f32003c00701a20b04186800709f20644617800709f20644080899681a304041e084f903220a9c302809988020aec19b81f9038603d400a402385560ffc0118125154a060406a407985b603ec023402383220e640798187008d001e003802301a2201a003c0d1000d01ce1388342800f036c00380230ee60af43f18073036e02fc44882df01c205da039c2bd00e600a616f82a100f1001e011877301b600a440e87e3053a098404c8873013e0f4c00387ad12da255c02e8ac9008a04440f089a119260c0a04cc27b05360ea404c402986fe06dc3f1889101ae00a2021c0430eb9036e00180d1852e310a011c0230f9a1d7c19283230322040444287f50a1e0ffc3028219055e0bac18f80fb0749033e14e8a06804718ec01140c9850a00f2011c023028101ce1308101072a0c6405b890100e5008e001802305d603240e181cb0e4e053415782a105c503261bf87d10eba0bac1308101032207a43f0852507a6001c3cc80db06620c6c2ae822304e60072003c1910786001c1dd40238006008c0db88910386072c06b82eb0052013c04182e1008d020e0e581c3017e09840808191034e0cac1b082c7068a0ad40eb8128809f0aec0c888df073211740a782ad08dd00a60e581c3057606440fe84228047000c1bf8261020206440f482eb0046035c26c80fb01e623e401480d90192013c0418345060e0ca415a822e8107064418d805f0aba1bfc3818025019e256c4b680cb077d013e04d839880470dfc1308101005203240118083020209841bf80c9009e1172011c37f0322237c011845c8193064418580b705b6100417440838202064420e841f068a0c1c1ff8082809f0ffc13081010322108c1a28307056a) (ReplayFast.packedGroup 6 0x9c42582a10206215c01787ad043a085a017c77301c200ae15e82a10206215c3b9803915e21f8a013c001002a0084015809d004d005600080190ee6008400a88730b2e017c00080190a32165c00081d90406002c0708751004200bc1448039017e015c3f183a100ce15740e4824500760212033c02501610056010801480bf04541a4403380420662013c021057a11540e781fd0322002c161898f06ea17fc20183b1004e00cc1c3837906360cf41ef8c9b05a500ae15e813f04be066c1044021803200ac42b800b012e008422c81fd03220e141a083c700be0aea015c0210032310400083650ea2002c3f1802b109611f407580c50f5a14840ef8127037606e457a840e80571f8c229840b032207f4061810701e20d9c015825f01ea017a015c00103121eb40fe814310e60bec12540218042002c00c877310ae038401587ad00ce07fc42580a3026e041402682f900d6000412e81ac80d700040fe88070ea2124425c83c903ba06fc17d88728057002c04b800b167e00ac3f14021803200043b98807001601ac316827f109601b4010828b035a0414051406d8c5a024c005406b80161dcc4038751084e1f8c13f83691095019e00087e3100e1eb41a48bed04b222444b68a5309690066175800b801600b200ac2fb0029002e047800b003206540338083032d019e0da818e80330004005836500321d4440387730fc6098c074829d00ae0b7c3d68349002605144b18873037606e42cc83a114a61a7a02bc00103b20a2405f837d04fa0804110806f00d625343b04019801611ec03181970aba0b041868b7501d21eba005c00b0032011617c8195008900663eb873b0fe2212c3b4801f00321e8a01dc47700dd006601780190be617e40318030805f02fc0ec82c10075007e00086110a4225b406581df0036273c5f682a504b205b41df86830d0a015c361821310c6167417b40198002076414480bf00320f740a4809b040201ba00cc0bf03b20d6c185821b0031002e0058067003e07f40c8806d03fa0854017401f803e07f40c8806d832a017a02cc00103ba248a00fc0010c220ae40c8805901ae03ec07984d914ce0aec1c7870307320cac2908a53003e18c4430806d0e3218b422681e680db00043088237017a308200fc25d054e007c5474067801607f40c8806700c6017a033c1fd00ce095401740678002184402c80d701f607bc079829d11220c7c38181bb03722d3c44c8a530036096c1df405983fa00ba018c60105222a3a017c191084617ec0c884230a2617fc20082bb0782078c1608a8e80570b5c03681d9051202fc190821f066a2f4c19781f10bf2048a005c1d9032202fc19a83b306b617e43008063151d000e16382b30a2e176a000c265000612b400040078676002a001c0070006000402c884b0ee600bc0158031013100ae001884b05720e0c01580670f5a20f423e81270146298406f81b90409019e27c8101054604f202cc2eb005f00040c78007805e001c001800100b200c41758055103a1eb45be896880b300bc003800105d60be4001884b00aa03ac01587ad100e1d441c1860f09f20ae40808a53002a21cc1bb809f00b207540fd82ff0b760d8c42b835307e6019c4648c5f136e042c24c841106622cc404385e70c6e0adc5f885a4810f196450c86f50aba09d454d82b080b30e0c27c810106e60ed40fb82fe806313e4018402f805a001e001800109f200bc00380d1006307d41ca838d02be089416b835f0bee20ac1d18030800f001c017800109f20a9c17c858900b206d43b9881d0f5a03a4295805d12b6041416a81d5059e084c0db8273010601de131824c80b3000417c8007000601161bb87ef0582065a018c32d017100be0018001005600bc000803105f201140da838301060ddc553821b06760db4158828d03860672022c383000604041bb87ef04360b0419d82b1058e070c116828c806300040158003000e00be0e3847d157e0bac010c47d0ea21dcc3d689ed037600ba003c19500030994003800104c20af441e82a303090006018800300ee001c00082eb10961eb4075802111d60162020c1170c6e328201ac283021100861c182eb0fc60a74001884b01d61eb4403801510e600d444881b902d601641198b4e800300c400380410fc6000c4258001103a201c3a8820306de00f429280210aba020c0128461008a01660cc8772808b149407583a10162164c02c841513060ccc0228a7680b3121c34c804580b21092000c39504060d940008015007901061758030806b03b462a4031800e00b200cc0630fdd005633d83e503520a0c2ec4007800e01cc0038003003200543eb87290f9a1f8c3cc815705d61f8404680e90485005600c800700621eb400a881d0006212c0ab8873018e000c42588070ea201040ab8873006a08f200ac0031096005442b81ff0f5a005440387510006212c42b8041843a08f200ac38302020dec2dd837303860ad40ea8933020a04ac04180150077086c1584031800e006403b803108f60bac01f8abf00820114034803b011901a623d896f0f390116175847b007e010406e8383008a023407680e9026601a404781010ed6026c4e1833102fa1cf40e5833b021a0c2a034c0dd007e0a74213837b06e6067c0ea8173010d011604d837b011e1212020c19700c602ba018c007000600643d182eb0062))) (q (q (ReplayFast.packedGroup 6 0x2c025844b07fe0bac3a8877301c200e43f181af05e20e8417780b1072e1574126807f0ec20ce445b40098002001400184830526003428f88ff000206a4141867b01920d6403d80bf0ba20f2c19883c907d60dc4026831704420b5c23b826d0402091c0048084801b0a4c00a4005805a000e0018073001a000c00280b300250056005816e80270014005803500ca0032002c001000a002c01781a5001b000c0398001000a16f4001800b001a008c007803f0026081c00087e306921eb42cc80170001004e0008519001620743e8879d05d6006c0ef8bed139e16640b686e9098602a438b820f019a05242ae81b70c020afa006c001000a000c005803f0fce003400983d30032005458388fe803300043ae8759164a005e0ef8bed139e016c02140158002146401f800b0fce003400980150fc60d243d6859903be2fb44b680cb093d0056150800107a600fc005801704722c8c3ec800104be14640cb855d05820c342e2801514c5005e00083d3001614643f381b3003e1e9412f80690f46007413983810b920aa40774013801620743b187d1003e1e72006c00b00ae003409c8012802b0ab40774013807e005400982c1061a018c531401580020f4c10185190026157411180250b8a163c590848b0416014413c85fd01520332009c397051202fc126807f00fa02041e8832902920aca006c2a10512002c00682c1061a018c4e5400d872e02fc126807f01021bfa002c005000601ca002c003001a004c000825d05160b6400287548027003404788e900060034047801305d61f8c05087ac8027000413d800b05ba032414a80bb053e2062006c00b000600342058013003200d40c74013801a102c005801505d620743b98971003223fa006c01311d2002c0098003001a05bc0e3827b002e23fc5838276802f0a0c00582d7019202fc03d81c107660fb2009c0010006003400580170406004c424881b0ee2003c173819104ba002c018802105b6240c19482bb01e6013c1a340218322097414582b1058e06dc300812080270a2c009401784ba014c241401384f60a0c0d48161053e175416883c9163500360058003002600540e3802104f606a400688ff160e02843ae400d8506064406480bf00f60ecc2e882bf07da0a7c00688a0802b000c37d803f002a21cc2418803003e1dc200ac14505be032400a80188027002c408881d0ec6206c3e882eb051e1e7446180148007099400080030b2e004c005801701ce008c62083488047002c02b808e802f081c00940038002000c009800b002e0b64011881d106e310442b402382b2033a00bc0010816005c01f8207100e1f8c1a487ad139e1684179808f009202aa00bc00100160b7401e80c9052a02fc1ac8283043e0d3410840138006004c01185bd0612005c00582d700bd008e001840b0032005e00b81b50ee61eb407489688027000400180130b2e146401f801707a61724011803b0286009a01dc1b50fc5009e000861701f2094413c4023815a242421287728027000c01f840b003206d43f1840b18561dcc00987ac8033002c013803c802f002c0da881c8007099400140118002227c2f4822a8007000c42582eb008a0062001c019002e00ec00880190002185c2cb800b0a360c9c2de800f0322008c3a8881d0ee6039c3d68059160e157401880028047000430b85970016146c193863103062ec40f6802301ee204c39f8aff1826157c59540238002185c2cb8bb1091616f4184800b05d606ac31881ed00960ffc3168449020a0b240b0824f0112008c595855d0006011a011c0010c2e165c5d8849501c6146c19387630e621e7402c8b650abe1a62008c0190022005e000800b05b2012c5b5808f05d6207441b885680230064005801110e60bac405801708ba018200bc079002e008a030c07900d5004601d800b006a006401d8283008e0184005845d050601e4008806b83220392030c28300060a0c0084003801601e431681910046035c26c80f30dfe0ca41e8895b00ba000c15382f914d1011e0058191002201e4023870305761174187404780f2008c079870280630a640e182be8047000431683ff0322012c03c80470fd20bb44818023024a2a94018846b01a900ee0058061007a00ec013c295004d0186005801905ae16f4184805f8356015e01780008077002c00c800505ae00f40648295044a00040c880bf06b20c5c14183cf05b601d404a88548043120c5fa87708033099400c80210076000400582eb007e201c40e884b0fc607141a487ad07fe113c2cb85a1139e0d2c32a82f3176e057419f854300222fc406087608077023c010c0190042002c01ac2eb103a1dcc019cb070f59008616f8167076e0a0c0cb40198032212c1758020804f02fc01e80c90069006601d803300320b7401e80c9052a009a01dc08f0031009e0008283017e091423b821e8033006401380338002002c017c2eb00e1009e000800b051202fc013881d1656157403b40278002185c2cb80e30a320c9c01f8203176212540b0824f0162157c52386410975008605f816100c2058c13e4019807a032400c80010322002c175828306b202fc403881d0fc61dcc15f82db053a0f445c1831100fd006601e80c9002b000414a800b05060d6405f824d05b6091403e847700ea0882005c265006600643b988070ea200840058015057a) (ReplayFast.packedGroup 3 0x6b40038bae801b000c0058171005a2c1c02a400980060664000800b001a184400182cb0012165c28c8327002a1eb43ce87210eb208a41aa8ae317b208d45ef85070222043c264825703ca02c435885610d1d0056000800b001a00243088003059614642cb801300aa20741aa8bd9163a141c082811105de075423287e28027000c0a0400d80060664001800d0282044a006c0030596001447f8001000a000c16580090a32165c308800b001a2df419382eb0ea220743b9884b00721f8c14e83a100ce2abc00985e50c72104402040138002165c1298a0d14fa0bc40aa400d80020a2405f800500060b2c00485190b2e)) (q (ReplayFast.packedGroup 2 0x415e807301c200ac01440018002000c0cc40018002002410180030016004c00685bd001e000400580550a42165c101861105961d4440e83490022044c003862d01c2256c082823a8023000402e8597064e0d545918011164e2f7c29483cc800f0004101859705960d24089819501360be4000862d06ee) (ReplayFast.packedGroup 1 0x303320004001801300aa001401b800b00e600b4019881c800b0014001801300aa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2425602 : (runProg 6 (evenMask 217) (s2425602,get4 s2425602 0) p2425602).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H4_R1.H1 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z652 := (m.sepC 13 (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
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
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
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
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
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
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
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
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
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
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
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
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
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
  intro h22 h26 h28 h30 h44 h50 h58 h60 h64 h80 h90 h93 h96 h110 h125 h188
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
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
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2425602 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4094,(R u1 Z6 1),(R u1 Z6 1)⟩,Z969,(R u121 Z2096 121),(R u121 Z2943 121)⟩,⟨Z290,Z1212,Z2344,Z3318⟩,⟨(R Z490 u90 90),(R u96 Z1584 96),(R Z2615 u179 179),Z3773⟩,⟨(R u71 Z746 71),Z1870,Z2797,Z3968⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4114,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1019,Z2167,(R u57 Z3015 57)⟩,⟨(R u71 Z330 71),(R u57 (R u26 Z1245 26) 57),Z2411,Z3388⟩,⟨Z529,(R u37 (R u1 Z1666 1) 37),(R u60 Z2656 60),Z3899⟩,⟨(R u1 Z814 1),(R u37 Z1906 37),Z2824,Z3989⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4132,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1118,Z2218,(R u30 Z3178 30)⟩,⟨Z387,(R (R Z1363 u28 28) u155 155),(R u80 Z2480 80),Z3604⟩,⟨Z599,Z1753,(R Z2694 u124 124),Z3924⟩,⟨Z894,(R u101 (R u71 Z1988 71) 101),Z2863,(R Z4010 u22 22)⟩⟩,⟨⟨⟨Z164,Z4151,Z164,Z164⟩,(R u71 Z1163 71),Z2276,(R Z3258 u125 125)⟩,⟨(R u26 Z452 26),(R (R (R u93 Z1495 93) u94 94) u125 125),Z2583,Z3663⟩,⟨(R u80 Z679 80),Z1814,Z2767,Z3947⟩,⟨Z932,Z2049,(R u57 Z2922 57),Z4046⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4100,(R u65 Z22 65),(R u65 Z22 65)⟩,Z976,(R u121 Z2109 121),(R u121 Z2978 121)⟩,⟨(R u7 Z304 7),(R u96 Z1219 96),Z2348,Z3323⟩,⟨Z496,(R u96 Z1589 96),Z2625,Z3816⟩,⟨(R u80 Z785 80),(R u37 Z1880 37),Z2801,Z3972⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4118,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1050,Z2183,(R u121 Z3039 121)⟩,⟨Z334,(R u121 Z1276 121),Z2421,Z3427⟩,⟨Z540,(R u101 (R u65 Z1692 65) 101),Z2666,Z3905⟩,⟨(R u65 Z843 65),(R u37 Z1911 37),Z2836,Z3994⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4136,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1126 u94 94),Z2222,(R (R Z3206 u94 94) u125 125)⟩,⟨(R u65 Z415 65),Z1370,(R u57 Z2503 57),Z3611⟩,⟨(R u93 Z628 93),Z1757,(R u37 Z2703 37),Z3929⟩,⟨Z906,Z2011,(R (R Z2884 u64 64) u184 184),(R Z4015 u22 22)⟩⟩,⟨⟨⟨Z182,(R Z4156 u50 50),Z182,Z182⟩,(R u71 Z1171 71),(R u101 Z2313 101),(R Z3263 u125 125)⟩,⟨(R u26 Z456 26),(R (R u93 Z1499 93) u125 125),Z2588,Z3670⟩,⟨(R u7 Z716 7),Z1831,Z2781,Z3951⟩,⟨Z943,Z2056,(R u57 Z2926 57),Z4080⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4105,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z994 u28 28) u148 148),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u60 (R u57 Z3001 57) 60)⟩,⟨(R u7 Z316 7),Z1224,Z2388,Z3351⟩,⟨Z503,Z1597,Z2644,Z3824⟩,⟨(R u96 (R u80 Z796 80) 96),(R u101 Z1891 101),Z2807,Z3976⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4122,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u93 Z1058 93),(R (R Z2193 u44 44) u171 171),(R u57 Z3106 57)⟩,⟨(R u7 Z344 7),(R u30 (R u26 Z1293 26) 30),Z2433,Z3500⟩,⟨(R (R (R (R Z569 u16 16) u28 28) u44 44) u140 140),Z1712,Z2677,Z3915⟩,⟨(R u65 Z854 65),(R u101 Z1938 101),Z2843,(R Z4000 u22 22)⟩⟩,⟨⟨⟨Z155,(R Z4141 u50 50),Z155,Z155⟩,(R u7 Z1135 7),Z2254,Z3211⟩,⟨(R u65 Z430 65),Z1391,(R u121 Z2523 121),Z3633⟩,⟨(R u93 Z635 93),Z1763,(R u101 Z2729 101),Z3935⟩,⟨(R Z914 u90 90),Z2026,Z2907,Z4038⟩⟩,⟨⟨⟨Z187,Z4161,Z187,Z187⟩,Z1177,Z2330,(R u96 Z3299 96)⟩,⟨Z470,Z1571,Z2592,Z3706⟩,⟨(R u7 Z725 7),(R (R Z1844 u44 44) u164 164),Z2788,Z3956⟩,⟨Z948,Z2064,(R u121 Z2930 121),Z4085⟩⟩⟩,⟨⟨⟨⟨Z35,Z4109,Z35,Z35⟩,Z1000,Z2158,(R u57 Z3011 57)⟩,⟨(R u71 Z321 71),(R u96 Z1228 96),Z2401,Z3382⟩,⟨Z519,(R u96 (R u80 Z1651 80) 96),(R u60 Z2652 60),Z3868⟩,⟨(R u96 (R u80 Z803 80) 96),(R u101 Z1898 101),Z2813,Z3982⟩⟩,⟨⟨⟨Z87,Z4128,Z87,Z87⟩,Z1103,Z2202,(R u57 Z3117 57)⟩,⟨(R u71 Z366 71),Z1341,(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),Z3547⟩,⟨(R u80 Z573 80),Z1749,Z2685,Z3920⟩,⟨(R u26 Z866 26),(R u37 (R u7 Z1962 7) 37),Z2856,(R Z4006 u22 22)⟩⟩,⟨⟨⟨Z159,Z4146,Z159,Z159⟩,(R u7 Z1148 7),Z2264,(R (R Z3233 u64 64) u191 191)⟩,⟨(R u26 Z443 26),(R u96 Z1426 96),Z2537,Z3645⟩,⟨(R Z647 u69 69),Z1788,(R u101 Z2745 101),Z3940⟩,⟨Z921,Z2031,Z2911,Z4042⟩⟩,⟨⟨Z247,(R (R Z1203 u22 22) u32 32),Z2340,(R u96 Z3306 96)⟩,⟨Z481,(R u96 (R u93 Z1580 93) 96),Z2604,Z3754⟩,⟨(R u80 (R u71 Z739 71) 80),Z1866,Z2793,(R Z3961 u22 22)⟩,⟨Z958,(R u57 Z2076 57),(R u121 Z2936 121),Z4090⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4095,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z970,(R u121 Z2100 121),(R u121 Z2944 121)⟩,⟨Z293,(R u96 Z1213 96),Z2345,Z3319⟩,⟨(R Z492 u90 90),(R u96 Z1585 96),(R Z2616 u179 179),Z3774⟩,⟨(R u71 Z748 71),(R u37 Z1873 37),Z2798,Z3969⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4115,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1020,(R Z2168 u110 110),(R u121 Z3036 121)⟩,⟨(R u71 Z331 71),(R u57 Z1250 57),Z2414,Z3390⟩,⟨Z531,(R u37 (R u1 Z1672 1) 37),Z2657,Z3900⟩,⟨(R u1 Z827 1),(R u37 Z1907 37),Z2829,Z3990⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4133,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1123 u94 94),Z2219,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u1 Z389 1),(R (R Z1364 u28 28) u155 155),(R Z2482 u110 110),Z3608⟩,⟨(R (R Z620 u5 5) u29 29),Z1754,(R Z2698 u124 124),Z3926⟩,⟨Z897,(R u101 (R u71 Z1997 71) 101),Z2875,(R (R Z4011 u22 22) u50 50)⟩⟩,⟨⟨⟨Z179,Z4152,Z179,Z179⟩,(R u71 Z1165 71),(R u37 Z2278 37),(R Z3259 u125 125)⟩,⟨Z453,(R (R (R u93 Z1496 93) u94 94) u125 125),Z2584,Z3665⟩,⟨(R u80 Z680 80),Z1817,(R (R Z2776 u22 22) u50 50),Z3948⟩,⟨Z935,Z2051,(R u57 Z2923 57),Z4048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4102,(R u65 Z23 65),(R u65 Z23 65)⟩,Z982,Z2117,(R u121 Z2980 121)⟩,⟨(R u7 Z305 7),Z1221,Z2382,Z3324⟩,⟨Z497,(R u93 Z1590 93),Z2641,Z3817⟩,⟨(R u96 (R u80 Z787 80) 96),(R u37 (R Z1888 u5 5) 37),Z2803,Z3973⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4119,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u93 Z1051 93),Z2185,(R u121 Z3040 121)⟩,⟨(R u7 Z338 7),(R u121 Z1277 121),Z2427,Z3441⟩,⟨Z541,(R u101 (R u65 Z1698 65) 101),(R u60 Z2667 60),Z3906⟩,⟨(R u65 Z845 65),(R u101 Z1932 101),Z2837,Z3995⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4138,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1127 u94 94),Z2250,(R (R (R Z3207 u94 94) u110 110) u125 125)⟩,⟨(R u65 Z418 65),Z1388,(R Z2511 u50 50),Z3612⟩,⟨Z629,Z1758,(R u37 Z2706 37),Z3930⟩,⟨Z909,Z2022,(R (R Z2885 u64 64) u184 184),(R Z4016 u22 22)⟩⟩,⟨⟨⟨Z183,(R Z4157 u50 50),Z183,Z183⟩,(R u71 Z1172 71),(R u101 Z2317 101),Z3292⟩,⟨(R u26 Z459 26),(R u30 (R u26 Z1519 26) 30),Z2589,Z3689⟩,⟨(R u7 Z720 7),(R (R Z1839 u44 44) u164 164),Z2783,Z3952⟩,⟨Z944,Z2057,(R u57 Z2927 57),Z4082⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4106,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z995 u28 28) u148 148),(R (R Z2142 u58 58) u170 170),(R u60 (R u57 Z3002 57) 60)⟩,⟨(R u7 (R Z317 u5 5) 7),(R u96 Z1225 96),Z2389,Z3352⟩,⟨Z509,(R u96 Z1639 96),Z2645,Z3825⟩,⟨(R u96 (R u80 Z798 80) 96),(R u101 Z1892 101),Z2808,Z3978⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4123,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u93 Z1060 93),(R (R Z2194 u44 44) u171 171),(R u57 Z3110 57)⟩,⟨(R u71 Z361 71),(R u30 (R u26 Z1294 26) 30),Z2435,Z3501⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z1723,Z2679,Z3916⟩,⟨(R u65 Z856 65),(R u101 Z1941 101),Z2850,(R Z4003 u22 22)⟩⟩,⟨⟨⟨Z156,Z4142,Z156,Z156⟩,(R u7 Z1137 7),Z2258,Z3226⟩,⟨(R u65 Z431 65),Z1392,(R u121 Z2525 121),Z3635⟩,⟨(R u93 Z637 93),Z1765,(R u101 Z2732 101),Z3936⟩,⟨(R Z916 u90 90),Z2028,Z2908,Z4039⟩⟩,⟨⟨⟨Z188,Z4163,Z188,Z188⟩,Z1182,Z2332,(R u96 Z3300 96)⟩,⟨Z473,Z1572,Z2593,Z3750⟩,⟨(R (R Z728 u16 16) u143 143),Z1846,Z2790,Z3958⟩,⟨Z950,(R u57 Z2067 57),(R u121 Z2932 121),Z4086⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4110,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1011,(R Z2164 u110 110),(R u57 Z3012 57)⟩,⟨(R u71 Z322 71),Z1235,Z2404,Z3384⟩,⟨Z522,(R u96 (R u80 Z1652 80) 96),Z2653,Z3896⟩,⟨(R u96 (R u80 Z804 80) 96),(R u101 Z1899 101),Z2815,Z3986⟩⟩,⟨⟨⟨Z88,Z4129,Z88,Z88⟩,Z1109,Z2214,Z3158⟩,⟨(R u71 Z367 71),Z1353,(R (R (R (R Z2461 u16 16) u44 44) u64 64) u176 176),Z3550⟩,⟨(R u80 Z577 80),Z1750,Z2686,Z3921⟩,⟨(R u26 Z878 26),(R u37 (R u7 Z1971 7) 37),Z2858,(R Z4007 u22 22)⟩⟩,⟨⟨⟨Z160,(R Z4147 u50 50),Z160,Z160⟩,(R u7 Z1149 7),(R Z2272 u124 124),(R (R Z3234 u64 64) u191 191)⟩,⟨Z444,Z1428,Z2573,Z3649⟩,⟨Z652,Z1791,(R Z2748 u125 125),(R Z3941 u22 22)⟩,⟨Z922,Z2033,(R u57 Z2919 57),Z4043⟩⟩,⟨⟨Z285,(R (R Z1206 u22 22) u32 32),Z2341,(R u96 Z3310 96)⟩,⟨Z484,(R u96 (R u93 Z1581 93) 96),Z2606,Z3756⟩,⟨(R u80 (R u71 Z740 71) 80),Z1867,Z2794,Z3963⟩,⟨Z961,(R u57 Z2080 57),(R u121 Z2937 121),(R Z4091 u50 50)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4096,(R u65 Z19 65),(R u65 Z19 65)⟩,Z971,(R u121 Z2102 121),(R (R u121 Z2945 121) u125 125)⟩,⟨(R Z295 u69 69),Z1215,Z2346,Z3321⟩,⟨Z493,(R u96 Z1586 96),(R Z2618 u179 179),Z3810⟩,⟨(R u71 Z749 71),(R u37 Z1876 37),Z2799,Z3970⟩⟩,⟨⟨⟨(R Z61 u130 130),Z4116,(R Z61 u130 130),(R Z61 u130 130)⟩,Z1021,(R Z2169 u110 110),(R u121 Z3037 121)⟩,⟨(R u71 Z332 71),(R u57 Z1251 57),Z2418,Z3424⟩,⟨Z535,(R u37 (R u1 Z1677 1) 37),(R u60 Z2664 60),(R Z3901 u22 22)⟩,⟨(R Z833 u145 145),(R u37 Z1908 37),Z2833,Z3991⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4134 u50 50),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1124 u94 94),Z2220,Z3195⟩,⟨(R u1 Z396 1),(R (R Z1365 u28 28) u155 155),Z2488,Z3609⟩,⟨(R (R Z623 u5 5) u29 29),Z1755,(R Z2699 u124 124),(R Z3927 u50 50)⟩,⟨Z902,(R u101 (R u71 Z1999 71) 101),(R (R Z2880 u64 64) u184 184),(R Z4012 u22 22)⟩⟩,⟨⟨⟨Z180,(R Z4153 u50 50),Z180,Z180⟩,(R u71 Z1167 71),(R u37 Z2287 37),(R Z3260 u125 125)⟩,⟨(R u26 Z454 26),(R (R (R u93 Z1497 93) u94 94) u125 125),Z2585,Z3666⟩,⟨Z683,Z1818,(R (R Z2778 u22 22) u50 50),Z3949⟩,⟨Z938,Z2054,(R u57 Z2924 57),Z4049⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4103,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z991 u28 28) u148 148),(R (R (R Z2138 u44 44) u58 58) u170 170),Z2999⟩,⟨(R u7 Z306 7),(R u96 Z1222 96),Z2383,Z3327⟩,⟨Z499,(R u93 Z1592 93),Z2642,Z3820⟩,⟨(R u96 (R u80 Z790 80) 96),(R u101 Z1889 101),Z2805,(R Z3974 u50 50)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4120 u50 50),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u93 Z1054 93),Z2188,(R u121 Z3041 121)⟩,⟨(R u7 Z340 7),(R u121 (R u93 Z1279 93) 121),Z2430,Z3445⟩,⟨Z546,(R u101 (R u65 Z1703 65) 101),Z2674,Z3913⟩,⟨(R u65 Z849 65),(R u101 Z1934 101),Z2839,Z3997⟩⟩,⟨⟨⟨Z141,Z4139,Z141,Z141⟩,(R Z1128 u94 94),Z2251,(R (R (R Z3208 u94 94) u110 110) u125 125)⟩,⟨(R u65 Z421 65),Z1389,(R u121 Z2516 121),Z3613⟩,⟨(R u93 Z631 93),Z1760,(R u37 Z2712 37),Z3931⟩,⟨(R Z911 u90 90),Z2023,Z2886,Z4036⟩⟩,⟨⟨⟨Z184,Z4158,Z184,Z184⟩,(R u71 Z1174 71),(R u101 Z2320 101),(R u96 Z3294 96)⟩,⟨(R u26 Z460 26),(R (R u30 (R (R Z1524 u22 22) u29 29) 30) u32 32),Z2590,Z3690⟩,⟨(R u7 Z722 7),(R (R Z1842 u44 44) u164 164),Z2784,(R Z3954 u50 50)⟩,⟨Z945,Z2059,(R u57 Z2928 57),Z4083⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4107,(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R Z996 u28 28) u148 148),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u60 (R u57 Z3003 57) 60)⟩,⟨(R u71 Z319 71),(R u96 Z1226 96),Z2392,Z3353⟩,⟨Z512,(R u96 (R u80 Z1642 80) 96),Z2646,Z3854⟩,⟨(R u96 (R u80 Z800 80) 96),(R u101 Z1895 101),Z2810,Z3979⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4124,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u93 Z1067 93),(R (R Z2195 u44 44) u171 171),(R u57 Z3111 57)⟩,⟨(R u80 (R u71 Z362 71) 80),(R u30 (R u26 Z1305 26) 30),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3505⟩,⟨(R (R (R (R Z571 u16 16) u28 28) u44 44) u140 140),(R Z1735 u50 50),Z2680,Z3918⟩,⟨Z859,(R Z1957 u110 110),Z2853,(R Z4004 u22 22)⟩⟩,⟨⟨⟨Z157,Z4143,Z157,Z157⟩,(R u7 Z1139 7),Z2260,Z3231⟩,⟨Z436,Z1393,(R u121 Z2529 121),Z3641⟩,⟨(R u93 Z641 93),Z1773,(R u101 Z2736 101),Z3938⟩,⟨Z917,Z2029,Z2909,Z4040⟩⟩,⟨⟨⟨Z189,Z4164,Z189,Z189⟩,Z1189,Z2333,Z3304⟩,⟨Z477,(R (R Z1574 u29 29) u32 32),Z2594,Z3752⟩,⟨(R u80 (R u71 Z733 71) 80),Z1864,Z2791,Z3959⟩,⟨Z952,(R u57 Z2070 57),(R u121 Z2933 121),Z4087⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4112,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1017,(R Z2165 u110 110),(R u57 Z3013 57)⟩,⟨(R u71 Z327 71),(R u57 (R u26 Z1239 26) 57),Z2408,Z3385⟩,⟨Z523,(R u96 (R Z1654 u94 94) 96),Z2654,Z3897⟩,⟨(R u80 Z806 80),(R u101 Z1901 101),Z2817,Z3987⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4130,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1112,Z2216,(R u30 Z3167 30)⟩,⟨(R u80 (R u71 Z368 71) 80),Z1358,Z2467,Z3598⟩,⟨(R u80 Z579 80),Z1751,Z2689,Z3922⟩,⟨(R (R Z887 u22 22) u50 50),(R u37 (R u7 Z1973 7) 37),Z2859,(R Z4008 u22 22)⟩⟩,⟨⟨⟨Z161,Z4148,Z161,Z161⟩,(R u71 Z1158 71),(R Z2274 u124 124),(R (R Z3235 u64 64) u191 191)⟩,⟨(R u26 Z450 26),(R u96 Z1437 96),Z2578,Z3651⟩,⟨(R u30 Z671 30),Z1799,Z2753,Z3943⟩,⟨Z924,Z2034,(R u57 Z2920 57),(R Z4044 u50 50)⟩⟩,⟨⟨Z287,Z1209,Z2342,(R Z3311 u124 124)⟩,⟨(R Z487 u90 90),(R u96 (R u93 Z1582 93) 96),Z2607,Z3757⟩,⟨(R u71 Z742 71),Z1868,Z2795,Z3966⟩,⟨Z964,Z2086,(R u121 Z2938 121),(R Z4092 u50 50)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4099,(R u65 Z21 65),(R u65 Z21 65)⟩,Z973,(R u121 Z2106 121),(R u121 Z2977 121)⟩,⟨(R Z296 u69 69),(R u96 Z1217 96),Z2347,Z3322⟩,⟨Z494,(R u96 Z1588 96),(R Z2619 u179 179),Z3811⟩,⟨(R u71 Z751 71),(R u37 Z1879 37),Z2800,Z3971⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4117,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1022,Z2170,(R u121 Z3038 121)⟩,⟨(R u71 (R Z333 u69 69) 71),(R u121 (R u93 Z1274 93) 121),Z2420,Z3425⟩,⟨Z538,(R u37 (R u1 Z1678 1) 37),(R u60 Z2665 60),(R Z3902 u22 22)⟩,⟨(R u65 Z840 65),(R u37 Z1910 37),Z2834,(R Z3993 u50 50)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4135,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1125,Z2221,(R (R Z3205 u110 110) u125 125)⟩,⟨(R Z410 u137 137),(R (R Z1366 u28 28) u155 155),(R u57 Z2499 57),Z3610⟩,⟨(R (R Z625 u5 5) u29 29),Z1756,Z2700,(R Z3928 u50 50)⟩,⟨Z903,(R u101 (R u71 Z2000 71) 101),(R (R Z2881 u64 64) u184 184),(R Z4013 u22 22)⟩⟩,⟨⟨⟨Z181,(R Z4154 u50 50),Z181,Z181⟩,(R u71 Z1169 71),(R Z2299 u173 173),(R Z3261 u125 125)⟩,⟨Z455,(R (R (R u93 Z1498 93) u94 94) u125 125),Z2586,Z3668⟩,⟨(R (R Z703 u94 94) u110 110),Z1825,Z2780,Z3950⟩,⟨Z940,Z2055,(R u57 Z2925 57),Z4079⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4104,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z992 u28 28) u148 148),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u60 (R u57 Z3000 57) 60)⟩,⟨(R u7 Z315 7),(R u96 Z1223 96),Z2385,Z3328⟩,⟨Z500,(R u93 Z1595 93),Z2643,Z3823⟩,⟨(R u96 (R u80 Z794 80) 96),(R u101 Z1890 101),Z2806,Z3975⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4121 u50 50),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1056,(R (R Z2191 u44 44) u171 171),(R Z3050 u124 124)⟩,⟨(R u7 Z341 7),(R u121 (R u93 Z1280 93) 121),Z2432,Z3488⟩,⟨Z548,(R u101 (R u65 Z1704 65) 101),Z2676,Z3914⟩,⟨(R u65 Z851 65),(R u101 Z1937 101),Z2841,Z3998⟩⟩,⟨⟨⟨Z153,Z4140,Z153,Z153⟩,Z1129,Z2253,(R (R (R Z3209 u94 94) u110 110) u125 125)⟩,⟨(R u65 Z424 65),Z1390,(R u121 Z2519 121),Z3632⟩,⟨Z632,Z1761,(R u37 Z2716 37),Z3932⟩,⟨(R Z912 u90 90),Z2025,Z2890,Z4037⟩⟩,⟨⟨⟨Z186,Z4160,Z186,Z186⟩,(R u71 Z1175 71),(R (R Z2325 u110 110) u125 125),Z3298⟩,⟨Z467,Z1553,Z2591,Z3696⟩,⟨(R u7 Z723 7),(R (R Z1843 u44 44) u164 164),Z2786,Z3955⟩,⟨Z947,Z2061,(R (R (R u57 Z2929 57) u58 58) u185 185),Z4084⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4108 u50 50),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z999,Z2152,(R u57 Z3010 57)⟩,⟨(R u71 Z320 71),Z1227,Z2394,Z3359⟩,⟨Z515,(R u96 Z1650 96),Z2647,Z3866⟩,⟨(R u96 (R u80 Z801 80) 96),(R u101 Z1896 101),Z2811,(R Z3980 u22 22)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4125,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1072 u69 69),Z2201,(R u57 Z3116 57)⟩,⟨(R u71 Z364 71),(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),(R (R (R (R Z2458 u16 16) u44 44) u64 64) u176 176),Z3545⟩,⟨(R (R (R (R Z572 u16 16) u28 28) u44 44) u140 140),(R Z1737 u50 50),Z2683,Z3919⟩,⟨Z864,Z1958,Z2855,(R Z4005 u22 22)⟩⟩,⟨⟨⟨Z158,Z4145,Z158,Z158⟩,(R u7 Z1146 7),Z2262,(R (R Z3232 u64 64) u191 191)⟩,⟨Z440,(R u96 Z1425 96),(R u121 Z2532 121),Z3644⟩,⟨(R u93 Z644 93),Z1787,(R u101 Z2742 101),Z3939⟩,⟨Z919,Z2030,Z2910,Z4041⟩⟩,⟨⟨⟨Z192,Z4167,Z192,Z192⟩,Z1201,Z2335,(R u96 Z3305 96)⟩,⟨Z479,(R (R Z1577 u29 29) u32 32),Z2600,Z3753⟩,⟨(R u80 (R u71 Z736 71) 80),Z1865,Z2792,Z3960⟩,⟨Z954,(R u57 Z2074 57),(R u121 Z2934 121),Z4088⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4113,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1018,(R Z2166 u110 110),(R u57 Z3014 57)⟩,⟨(R u71 Z328 71),(R u57 (R u26 Z1244 26) 57),Z2409,Z3386⟩,⟨Z525,Z1659,(R u60 Z2655 60),Z3898⟩,⟨Z811,(R u101 (R Z1904 u69 69) 101),Z2821,Z3988⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4131,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1115,Z2217,(R u30 Z3168 30)⟩,⟨(R u71 Z370 71),(R (R Z1362 u28 28) u155 155),(R u80 Z2471 80),Z3601⟩,⟨Z596,Z1752,Z2692,Z3923⟩,⟨Z891,(R u37 (R u7 Z1974 7) 37),Z2862,(R Z4009 u22 22)⟩⟩,⟨⟨⟨Z163,Z4149,Z163,Z163⟩,(R u71 Z1161 71),(R Z2275 u124 124),(R (R Z3236 u64 64) u191 191)⟩,⟨Z451,(R (R Z1444 u90 90) u124 124),Z2579,Z3661⟩,⟨(R (R Z674 u16 16) u142 142),Z1813,Z2755,Z3946⟩,⟨Z926,Z2048,(R u57 Z2921 57),Z4045⟩⟩,⟨⟨Z289,(R u96 Z1210 96),Z2343,Z3317⟩,⟨(R Z489 u90 90),(R u96 (R u93 Z1583 93) 96),Z2613,Z3769⟩,⟨(R u71 Z745 71),Z1869,Z2796,Z3967⟩,⟨Z966,(R u121 Z2093 121),(R u121 Z2942 121),Z4093⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2425602 ok2425602)
