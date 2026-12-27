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
private def s2292839 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 123155772080156) (lf 57349) (lf 57349)) (lf 88859811120685952352403462) (lf 1712209) (lf 140203773485231)) (node (node (lf 112711552868493) (lf 13893173320) (lf 112711552868493) (lf 112711552868493)) (lf 11879702699) (lf 119311441764553) (lf 16577650871)) (node (lf 5704491029) (lf 101717107875993) (lf 6510329936) (lf 3178773)) (node (lf 1302559) (lf 98531217785703672605851654) (lf 62129453998121) (lf 3309935))) (node (node (node (lf 873787397950718084) (lf 131952670539816) (lf 873787397950718084) (lf 873787397950718084)) (lf 216195324652584968) (lf 132506252353681) (lf 141303419363537)) (node (node (lf 1302673) (lf 16107044943) (lf 1302673) (lf 1302673)) (lf 97318524526761) (lf 14967070931) (lf 17181942004)) (node (lf 30238650343447) (lf 1564847) (lf 7047241765) (lf 3260715)) (node (lf 1302685) (lf 128107668906181) (lf 16040960235) (lf 1597447))) (node (node (node (lf 13221666949) (lf 12214362166) (lf 13221666949) (lf 13221666949)) (lf 8560118009301034123400) (lf 51132995625029) (lf 811059)) (node (node (lf 1187981) (lf 139652339056726) (lf 1187981) (lf 1187981)) (lf 1466419) (lf 51132995575837) (lf 1148553160883421374)) (node (lf 7896026205551422750854) (lf 17248542897) (lf 61029808136231) (lf 3195205)) (node (lf 11476967587) (lf 1679555) (lf 132507057873069) (lf 16107044871))) (node (node (node (lf 40134925950981) (lf 1695939) (lf 40134925950981) (lf 40134925950981)) (lf 792728653582860428) (lf 52232641470535) (lf 2023543)) (node (lf 14161240211) (lf 34638307680295) (lf 123710025195735) (lf 3252619)) (node (lf 1270064574955216914) (lf 5167980613) (lf 860263) (lf 3342673)) (node (lf 95119098552483) (lf 14027432133) (lf 62129856897071) (lf 117657945423896)))) (node (node (node (node (lf 286739) (lf 139648446742556) (lf 286739) (lf 286739)) (lf 100617059377319) (lf 62127843418129) (lf 9372026984762365821102)) (node (node (lf 918820095555379332) (lf 126457259802696) (lf 918820095555379332) (lf 918820095555379332)) (lf 12819226795) (lf 119311441666201) (lf 8389615707)) (node (lf 117108257235091) (lf 12752142506) (lf 17248821471) (lf 3326231)) (node (lf 6375596055) (lf 8486430125394151096454) (lf 128108608430249) (lf 3219847))) (node (node (node (lf 4630585349) (lf 1409091) (lf 4630585349) (lf 4630585349)) (lf 468400752277356552) (lf 6107603027) (lf 8892402629997261095088)) (node (node (lf 1433735) (lf 17046683727) (lf 1433735) (lf 1433735)) (lf 132503030849705) (lf 53332555817045) (lf 69827243663423)) (node (lf 47832447049751) (lf 12819292319) (lf 7046996005) (lf 3326257)) (node (lf 1286289) (lf 8560226109437932765320) (lf 15772442795) (lf 13422878792))) (node (node (node (lf 73735) (lf 13893025846) (lf 73735) (lf 73735)) (lf 163830319898658) (lf 50583239802900) (lf 2007267)) (node (node (lf 1712273) (lf 139653010145376) (lf 1712273) (lf 1712273)) (lf 3691405347) (lf 105181121517887267174711324) (lf 141304358904033)) (node (lf 1677901844) (lf 2105521) (lf 4353927054535982366758) (lf 3342661)) (node (lf 12013854883) (lf 1925327) (lf 132507057627309) (lf 17046683655))) (node (node (node (lf 40134926082057) (lf 14362894422) (lf 40134926082057) (lf 40134926082057)) (lf 1062944631225090188) (lf 531476438915366982) (lf 974903)) (node (lf 1677893651) (lf 531458844581576742) (lf 140202699612375) (lf 3326211)) (node (lf 10671579283) (lf 5704818693) (lf 62129454243913) (lf 3178845)) (node (lf 1368103) (lf 13758931085) (lf 69826438291503) (lf 138548666662936)))) (node (node (node (node (lf 1204357) (lf 13087604776) (lf 1204357) (lf 1204357)) (lf 127005875364007) (lf 101553901283135817486237712) (lf 62129856946225)) (node (node (lf 385041) (lf 14227767375) (lf 385041) (lf 385041)) (lf 16040583343) (lf 1008925627905638552) (lf 68727732019293)) (node (lf 117108525670533) (lf 1024029) (lf 843875) (lf 3277083)) (node (lf 1302679) (lf 44535120453641) (lf 128108541313192) (lf 10470088732))) (node (node (node (lf 9463472261) (lf 1695916) (lf 9463472261) (lf 9463472261)) (lf 128105521160359) (lf 6107586579) (lf 1007735)) (node (node (lf 927837191354318982) (lf 126458065109076) (lf 927837191354318982) (lf 927837191354318982)) (lf 132503030833321) (lf 51133398294557) (lf 572024230804963390)) (node (lf 118207768879251) (lf 12819292335) (lf 57181181870116) (lf 3309885)) (node (lf 1843353) (lf 647245) (lf 68727060930667) (lf 14227767303))) (node (node (node (lf 1122439) (lf 126456051843126) (lf 1122439) (lf 1122439)) (lf 15772000427) (lf 134704738771141) (lf 2023635)) (node (node (lf 1812127763) (lf 138554572243056) (lf 1812127763) (lf 1812127763)) (lf 12282388627) (lf 53332690034719) (lf 17249050865)) (node (lf 10268893333) (lf 581699) (lf 9076870068535266394310) (lf 3162443)) (node (lf 1351717) (lf 1053962173398220994) (lf 1080994218401956012) (lf 11543969816))) (node (node (node (lf 92919001325701) (lf 15436636262) (lf 92919001325701) (lf 92919001325701)) (lf 3288719399) (lf 135804653084887) (lf 7986798679)) (node (lf 5704425491) (lf 7010591510958326464662) (lf 8265145767599913156766) (lf 3227913)) (node (lf 1286173) (lf 117111478853765) (lf 57731273269289) (lf 3211615)) (node (lf 30239724216359) (lf 663631) (lf 132507192090855) (lf 100066027552796)))) (node (node (node (node (lf 1335431) (lf 116559507521576) (lf 1335431) (lf 1335431)) (lf 1384489) (lf 132505178579089) (lf 508967238012370992)) (node (node (lf 647199) (lf 15033172047) (lf 647199) (lf 647199)) (lf 62125695639569) (lf 6376104027) (lf 68727664902236)) (node (lf 954848893111279748) (lf 69823216672799) (lf 6913024035) (lf 3309863)) (node (lf 12819095707) (lf 468418346611163144) (lf 7449960547) (lf 1409159))) (node (node (node (lf 10000375941) (lf 15436447846) (lf 10000375941) (lf 10000375941)) (lf 6789194545579406164104) (lf 14295916691) (lf 1007715)) (node (node (lf 3288473609) (lf 123159664394326) (lf 3288473609) (lf 3288473609)) (lf 11879653521) (lf 68725987057741) (lf 1153061708850118878)) (node (lf 118209782145171) (lf 140200551833775) (lf 61029942616135) (lf 3277119)) (node (lf 6644097059) (lf 876623) (lf 68727060930637) (lf 15033171975))) (node (node (node (lf 1122313) (lf 13422362691) (lf 1122313) (lf 1122313)) (lf 1053937981860438178) (lf 9002984002601856041108) (lf 1728691)) (node (lf 10403094675) (lf 417813) (lf 69825364451415) (lf 3162371)) (node (lf 14563877001) (lf 1630403) (lf 9076870068535266164902) (lf 3293515)) (node (lf 2751766533) (lf 7315529805) (lf 1957999) (lf 109961363914776))) (node (node (node (lf 110512261177481) (lf 16913031292) (lf 110512261177481) (lf 110512261177481)) (lf 4228243495) (lf 9076770979996205891734) (lf 17114783959)) (node (lf 1677893637) (lf 9076653869361651826838) (lf 53332622934096) (lf 3244303)) (node (lf 10537361557) (lf 954875284410613892) (lf 860201) (lf 3309933)) (node (lf 56628540137507) (lf 1712335) (lf 132507192058031) (lf 10469629980))))) (node (node (node (node (node (lf 155653) (lf 126454307012636) (lf 155653) (lf 155653)) (lf 96218610196643) (lf 53331750395977) (lf 140203773452463)) (node (node (lf 95118293049477) (lf 116561655005256) (lf 95118293049477) (lf 95118293049477)) (lf 11879702695) (lf 119311441764505) (lf 1144050110474928310)) (node (lf 5704425477) (lf 12416524441) (lf 6510313552) (lf 3211543)) (node (lf 2080595991) (lf 98531217821735768159698950) (lf 7047028777) (lf 3342703))) (node (node (node (lf 1089541) (lf 138549740404776) (lf 1089541) (lf 1089541)) (lf 468400752277372964) (lf 8855446076609906966672) (lf 141303419347177)) (node (node (lf 1433745) (lf 16107823216) (lf 1433745) (lf 1433745)) (lf 11879702701) (lf 14967070875) (lf 17181941996)) (node (lf 47830836387863) (lf 1564831) (lf 7315677221) (lf 3309867)) (node (lf 1302681) (lf 128107668906121) (lf 15906726115) (lf 1105987))) (node (node (node (lf 13221798021) (lf 13087719478) (lf 13221798021) (lf 13221798021)) (lf 8560118009301034107016) (lf 46734814781461) (lf 679987)) (node (node (lf 1187977) (lf 126458870415456) (lf 1187977) (lf 1187977)) (lf 450611) (lf 68725718556701) (lf 141304359002353)) (node (lf 1253401) (lf 2105535) (lf 4353927054535982596166) (lf 3227973)) (node (lf 12013838499) (lf 1794253) (lf 139104127639725) (lf 16107233392))) (node (node (node (lf 22541666230281) (lf 14227767363) (lf 22541666230281) (lf 22541666230281)) (lf 1062946280693907620) (lf 52232641470487) (lf 1040503)) (node (lf 7748434236364146507923) (lf 34638307680279) (lf 140202833862875) (lf 3260675)) (node (lf 10671595675) (lf 5704851525) (lf 7047274569) (lf 3227987)) (node (lf 95119098552453) (lf 15906513101) (lf 69826572574767) (lf 123155503644696)))) (node (node (node (node (lf 548883) (lf 11544100904) (lf 548883) (lf 548883)) (lf 127005338443943) (lf 62128917192777) (lf 9372022478413690945710)) (node (node (lf 918828891648401540) (lf 131954818023496) (lf 918828891648401540) (lf 918828891648401540)) (lf 16040452267) (lf 123709622493385) (lf 8523833451)) (node (lf 117108525670547) (lf 12752142490) (lf 17248821465) (lf 3162395)) (node (lf 6375858207) (lf 8486466157489704943750) (lf 132506789159081) (lf 10200743943))) (node (node (node (lf 2483200005) (lf 1597612) (lf 2483200005) (lf 2483200005)) (lf 92919941079177) (lf 5704933395) (lf 9445818464107209818288)) (node (node (lf 1433759) (lf 17047347326) (lf 1433759) (lf 1433759)) (lf 16174686383) (lf 68725987057755) (lf 69826438225983)) (node (lf 84023517438318590189256710) (lf 17114325175) (lf 7315431461) (lf 3178813)) (node (lf 1843357) (lf 8560262138234951729288) (lf 1071986469458690218) (lf 1695751))) (node (node (node (lf 188423) (lf 116560447045686) (lf 188423) (lf 188423)) (lf 163834346455083) (lf 46734747664404) (lf 2007251)) (node (node (lf 1204243) (lf 131956831289446) (lf 1204243) (lf 1204243)) (lf 3691405331) (lf 1826911) (lf 17249067249)) (node (lf 13745371906056) (lf 140750240546992) (lf 128108608413863) (lf 3211591)) (node (lf 15235080355) (lf 1794243) (lf 139104127393965) (lf 17046757502))) (node (node (node (lf 79791760533807327459983364) (lf 15033172035) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1062946280693858444) (lf 531476438915366934) (lf 8523800679)) (node (lf 46730922074131) (lf 531458844581576726) (lf 122610245099679) (lf 3350935)) (node (lf 14698143899) (lf 97926090784102505085681668) (lf 62129454243881) (lf 3244381)) (node (lf 25841275035683) (lf 15906480269) (lf 110620845065368920025317422) (lf 139648178307096)))) (node (node (node (node (lf 1335429) (lf 109962437656616) (lf 1335429) (lf 1335429)) (lf 6715398561535624495238) (lf 123709085556937) (lf 62129722499121)) (node (node (lf 647185) (lf 14228774996) (lf 647185) (lf 647185)) (lf 8781505959783715651750) (lf 1008925627905540248) (lf 8389615725)) (node (lf 702645114753925252) (lf 21207416860) (lf 876643) (lf 3326235)) (node (lf 1564831) (lf 44535120437257) (lf 131957033337000) (lf 11274616839))) (node (node (node (lf 10000343173) (lf 14228488276) (lf 10000343173) (lf 10000343173)) (lf 101716168319113) (lf 102157552558725185994768402) (lf 974947)) (node (node (lf 1187857) (lf 131955623329876) (lf 1187857) (lf 1187857)) (lf 11879686289) (lf 53332555767885) (lf 572024230268092478)) (node (lf 100615985504407) (lf 12819292319) (lf 59380205125668) (lf 3326269)) (node (lf 1843345) (lf 630851) (lf 8389501035) (lf 14228185172))) (node (node (node (lf 1237127) (lf 131953610063926) (lf 1237127) (lf 1237127)) (lf 11745452195) (lf 1098997070630109380) (lf 2023603)) (node (node (lf 5570224147) (lf 139654083887216) (lf 5570224147) (lf 5570224147)) (lf 1466531) (lf 69825498701911) (lf 17249050849)) (node (lf 10268893321) (lf 680003) (lf 9076870068535266394278) (lf 3195211)) (node (lf 2751766563) (lf 1679437) (lf 9298240007368015970476) (lf 100065759117336))) (node (node (node (lf 110511187370117) (lf 16107044931) (lf 110511187370117) (lf 110511187370117)) (lf 4228259887) (lf 9076798002144061571270) (lf 7986798647)) (node (lf 15944596496389) (lf 9076653869361651925158) (lf 9371954918371161129118) (lf 3326217)) (node (lf 6241361947) (lf 117111747289221) (lf 925801) (lf 3244383)) (node (lf 56628003282983) (lf 647239) (lf 140203907735787) (lf 10469531676)))) (node (node (node (node (lf 1335443) (lf 117659019165736) (lf 1335443) (lf 1335443)) (lf 26940786663461) (lf 132506252353737) (lf 508966138500743216)) (node (node (lf 647215) (lf 15034081376) (lf 647215) (lf 647215)) (lf 1369121227842846736) (lf 6241869907) (lf 141304224719085)) (node (lf 1237015) (lf 1432179319744348190) (lf 15772475619) (lf 3326247)) (node (lf 14966579355) (lf 468418346611146760) (lf 8255299691) (lf 12214255623))) (node (node (node (lf 11074117765) (lf 16107536496) (lf 11074117765) (lf 11074117765)) (lf 8560118009301034123428) (lf 14698602707) (lf 1007699)) (node (node (lf 5435957257) (lf 126458199326806) (lf 5435957257) (lf 5435957257)) (lf 16174686377) (lf 53332555702301) (lf 1153061708850118846)) (node (lf 118209782210711) (lf 140200551833759) (lf 61029942616103) (lf 3326271)) (node (lf 3422904355) (lf 745539) (lf 8389501005) (lf 15033491552))) (node (node (node (lf 22541129293829) (lf 13423370312) (lf 22541129293829) (lf 22541129293829)) (lf 130304007577771) (lf 1098995421161226388) (lf 1108019663920054450)) (node (lf 12013707411) (lf 303125) (lf 69825364418591) (lf 3187075)) (node (lf 7969822186296669536392) (lf 1728707) (lf 9076870067985174806694) (lf 3342667)) (node (lf 335909) (lf 6241755205) (lf 62129856929895) (lf 10201194520))) (node (node (node (lf 110512261243017) (lf 17046683715) (lf 110512261243017) (lf 110512261243017)) (lf 7449468967) (lf 9076798002144061472918) (lf 17114783927)) (node (lf 46730922074117) (lf 9076653868811560468630) (lf 53332622934096) (lf 3260687)) (node (lf 10537361549) (lf 1630279) (lf 7047028777) (lf 3162479)) (node (lf 56628540203047) (lf 1695943) (lf 140203907735727) (lf 13892812828))))) (node (node (node (node (node (lf 286725) (lf 131951865233436) (lf 286725) (lf 286725)) (lf 100616656707747) (lf 62128917192781) (lf 9372026984762366017742)) (node (node (lf 112711552835717) (lf 117661166649416) (lf 112711552835717) (lf 112711552835717)) (lf 16040468655) (lf 123709622509769) (lf 8523849851)) (node (lf 83418980732527781374738436) (lf 101717040758936) (lf 15101321433) (lf 3227927)) (node (lf 6375596059) (lf 127008023060679) (lf 132506789404873) (lf 3252619))) (node (node (node (lf 1409359877) (lf 139649252048936) (lf 1409359877) (lf 1409359877)) (lf 468396903785332744) (lf 1728595) (lf 9445818464107210014928)) (node (node (lf 1695889) (lf 16912449615) (lf 1695889) (lf 1695889)) (lf 132503030849709) (lf 14698569883) (lf 16980541676)) (node (lf 47832447000599) (lf 2089151) (lf 6644342821) (lf 3178801)) (node (lf 1843359) (lf 8560262142083443769540) (lf 15906726059) (lf 1597575))) (node (node (node (lf 7231862348606289805445) (lf 109963377180726) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1400875) (lf 51132995510293) (lf 549504032302579762)) (node (node (lf 11879456905) (lf 131956428636256) (lf 11879456905) (lf 11879456905)) (lf 417827) (lf 105180088500219139439820828) (lf 141304359002337)) (node (lf 13745439023113) (lf 1515697) (lf 4353927054535982596134) (lf 3260741)) (node (lf 15235063971) (lf 1925325) (lf 139104396091597) (lf 16912449543))) (node (node (node (lf 40133852274697) (lf 14228676692) (lf 40133852274697) (lf 40133852274697)) (lf 8707655931444491223180) (lf 47834326425623) (lf 974951)) (node (lf 1220629) (lf 34638307581975) (lf 140202833862871) (lf 3285391)) (node (lf 10537361555) (lf 4899512325) (lf 7047274537) (lf 3277139)) (node (lf 92370051022980) (lf 14027432077) (lf 69826438324327) (lf 126454038577176)))) (node (node (node (node (lf 9518817198302440767492) (lf 100066832859176) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 127005875314855) (lf 53331750363153) (lf 1974385)) (node (node (lf 139271) (lf 138551887888456) (lf 139271) (lf 139271)) (lf 12819226791) (lf 123709622493337) (lf 8523833435)) (node (lf 86321931657349) (lf 12752076954) (lf 1153045214564909264) (lf 3195163)) (node (lf 423372451913875478) (lf 1646665) (lf 131957033582792) (lf 10201653272))) (node (node (node (lf 4630683653) (lf 13423181896) (lf 4630683653) (lf 4630683653)) (lf 128104447402149) (lf 6107619411) (lf 9445818464106941382832)) (node (node (lf 1695903) (lf 117661971955796) (lf 1695903) (lf 1695903)) (lf 11879686313) (lf 53332555816989) (lf 572024230805094494)) (node (lf 84023517546408279781031942) (lf 17114325167) (lf 59380608024644) (lf 3244349)) (node (lf 1253521) (lf 8560262142083443769480) (lf 1941613) (lf 1105999))) (node (node (node (lf 319495) (lf 117659958689846) (lf 319495) (lf 319495)) (lf 11745468587) (lf 414377900465750036) (lf 2007219)) (node (node (lf 1543675923) (lf 138553901154406) (lf 1543675923) (lf 1543675923)) (lf 1499315) (lf 53332690034775) (lf 17249067233)) (node (lf 1677901832) (lf 1597507) (lf 135805726941351) (lf 3227975)) (node (lf 15235113123) (lf 1925315) (lf 1135039063399416012) (lf 85772107743256))) (node (node (node (lf 79791760605864921497911300) (lf 15033983072) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1433647) (lf 531472590289027094) (lf 8523800663)) (node (lf 1946329107) (lf 531454995955236886) (lf 140202699612319) (lf 3178761)) (node (lf 14698111123) (lf 117111747322053) (lf 7047274569) (lf 3277149)) (node (lf 30239321546787) (lf 1062963875027648652) (lf 110621361578709332567638062) (lf 92369446043676)))) (node (node (node (node (lf 1597573) (lf 11274936360) (lf 1597573) (lf 1597573)) (lf 8486285992611741450374) (lf 132505178579145) (lf 508967238281003088)) (node (node (lf 253959) (lf 14362001487) (lf 253959) (lf 253959)) (lf 1450033) (lf 1008925627771322520) (lf 8389615709)) (node (lf 954848893111279762) (lf 1564735) (lf 811043) (lf 3211559)) (node (lf 1826975) (lf 468418346611163204) (lf 1925227) (lf 11275395112))) (node (node (node (lf 11074084997) (lf 14362706006) (lf 11074084997) (lf 11074084997)) (lf 128105521160357) (lf 14430150867) (lf 974931)) (node (node (lf 1140957193) (lf 138552693194836) (lf 1140957193) (lf 1140957193)) (lf 16174686381) (lf 68725987057749) (lf 572022031244836926)) (node (lf 118208171548823) (lf 17114325175) (lf 59380607778852) (lf 3211583)) (node (lf 1008893188419813520) (lf 876621) (lf 8389533805) (lf 14362001415))) (node (node (node (lf 1368199) (lf 138550679928886) (lf 1368199) (lf 1368199)) (lf 15772016811) (lf 972894631594852500) (lf 1859795)) (node (node (lf 3025491222364862709779) (lf 139654889193596) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 1466515) (lf 53332690001951) (lf 17248952545)) (node (lf 14563877015) (lf 811075) (lf 8781695141208057757862) (lf 3244363)) (node (lf 2751766563) (lf 5436448837) (lf 1135037413930401964) (lf 10201096216))) (node (node (node (lf 110512261111941) (lf 16107724912) (lf 110512261111941) (lf 110512261111941)) (lf 7449485359) (lf 8191327264458147414166) (lf 7986667575)) (node (lf 1946361877) (lf 9076653869361651925142) (lf 1843297) (lf 3162383)) (node (lf 6241361941) (lf 954875284611965122) (lf 7584161833) (lf 3277151)) (node (lf 56628540153895) (lf 778319) (lf 132507192090799) (lf 13087506460)))) (node (node (node (node (lf 1597587) (lf 123156577386536) (lf 1597587) (lf 1597587)) (lf 22542605918217) (lf 123709085524113) (lf 132507192107241)) (node (node (lf 9961593105864873607174) (lf 15435874383) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1369155862660497424) (lf 8255152219) (lf 140754468897004)) (node (lf 30238247673875) (lf 1432213954964602910) (lf 15504007331) (lf 3195179)) (node (lf 14966579351) (lf 119310502125765) (lf 7449960491) (lf 12214919222))) (node (node (node (lf 13221601413) (lf 16912842876) (lf 13221601413) (lf 13221601413)) (lf 8560081976655523119240) (lf 14430134419) (lf 1007667)) (node (node (lf 5436219409) (lf 131955757547606) (lf 5436219409) (lf 5436219409)) (lf 132503030800529) (lf 68725987057693) (lf 1153061708849987774)) (node (lf 6715326495144419672198) (lf 1564857) (lf 57731273252903) (lf 3350935)) (node (lf 3615787041520735256611) (lf 12175328519692063703106) (lf 13429788193594314408012) (lf 15435874311))) (node (node (node (lf 22541666164741) (lf 1695811) (lf 22541666164741) (lf 22541666164741)) (lf 130303739125925) (lf 1098997070629994644) (lf 16980549845)) (node (lf 10403111059) (lf 3355738132) (lf 105784551419033653416149022) (lf 3195139)) (node (lf 1269787) (lf 1859779) (lf 1908841) (lf 3178833)) (node (lf 2751766533) (lf 7315497029) (lf 69826572574827) (lf 13892780056))) (node (node (node (lf 7379382255801213173892) (lf 17047249022) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 7449600047) (lf 9076798001593970114710) (lf 16577781975)) (node (lf 5704458261) (lf 12416639145) (lf 6510329948) (lf 3293455)) (node (lf 86322065875085) (lf 56630687899719) (lf 7584161865) (lf 3211631)) (node (lf 88858040197222780681601030) (lf 1827023) (lf 140203773485287) (lf 116558702215196))))) (node (node (node (node (node (lf 548869) (lf 138548935098396) (lf 548869) (lf 548869)) (lf 127004935774371) (lf 53331750395921) (lf 8855513644349823500462)) (node (node (lf 112711552966797) (lf 123158724870216) (lf 112711552966797) (lf 112711552966797)) (lf 11745452199) (lf 123709622509721) (lf 8389615723)) (node (lf 86321931657363) (lf 12013887643) (lf 141302345490641) (lf 3277079)) (node (lf 4228112407) (lf 7896134315035445444742) (lf 132506789404841) (lf 3187075))) (node (node (node (lf 2483101701) (lf 12215222326) (lf 2483101701) (lf 2483101701)) (lf 468400752277372936) (lf 5839167571) (lf 9445818464107210014896)) (node (node (lf 1302663) (lf 16913129596) (lf 1302663) (lf 1302663)) (lf 11879702697) (lf 122060489244826) (lf 2089087)) (node (lf 47832446984211) (lf 12819292335) (lf 7315726373) (lf 3309873)) (node (lf 1286297) (lf 7969930299079227113608) (lf 16040943787) (lf 13422362631))) (node (node (node (lf 1105927) (lf 12214460470) (lf 1105927) (lf 1105927)) (lf 58827026554915) (lf 50583239802948) (lf 2023669)) (node (node (lf 1450129) (lf 138553498501216) (lf 1450129) (lf 1450129)) (lf 417811) (lf 105181121531399715726917660) (lf 17249067261)) (node (lf 13745371906056) (lf 2105529) (lf 4353900032388126785574) (lf 3293509)) (node (lf 11476983971) (lf 1794255) (lf 139104396091565) (lf 16912539772))) (node (node (node (lf 40134926016521) (lf 14362001475) (lf 40134926016521) (lf 40134926016521)) (lf 1062946280693907596) (lf 52232641372183) (lf 974935)) (node (lf 15944596496403) (lf 279253416822489110) (lf 140202833862815) (lf 3293443)) (node (lf 14698127515) (lf 5704884293) (lf 7584161895) (lf 3342675)) (node (lf 94569074278532) (lf 15906480325) (lf 69826438324271) (lf 131951596797976)))) (node (node (node (node (lf 1106053) (lf 11274838056) (lf 1106053) (lf 1106053)) (lf 127005875298467) (lf 62128917192721) (lf 62129856946257)) (node (node (lf 253969) (lf 139651399532616) (lf 253969) (lf 253969)) (lf 16040452263) (lf 119311307448473) (lf 2072701)) (node (lf 117108257235077) (lf 11946770586) (lf 1859683) (lf 3244315)) (node (lf 1302683) (lf 40136939708425) (lf 131957033582760) (lf 10469212167))) (node (node (node (lf 4630814725) (lf 1409103) (lf 4630814725) (lf 4630814725)) (lf 101716705222823) (lf 5839151123) (lf 9445818463007429755056)) (node (node (lf 1695919) (lf 123159530176596) (lf 1695919) (lf 1695919)) (lf 97318390276241) (lf 68725718605909) (lf 572024230805094462)) (node (lf 100615582834835) (lf 17114325151) (lf 59380608024612) (lf 3277117)) (node (lf 15100747921) (lf 8560262142083443753096) (lf 7584194667) (lf 1695879))) (node (node (node (lf 581639) (lf 123157516910646) (lf 581639) (lf 581639)) (lf 11611234467) (lf 50583239688212) (lf 2023651)) (node (node (lf 5570207763) (lf 139653412798566) (lf 5570207763) (lf 5570207763)) (lf 12282388643) (lf 69825498701915) (lf 141304224686305)) (node (lf 1677885448) (lf 565315) (lf 131407143297191) (lf 3342663)) (node (lf 8338730055520019054755) (lf 1925339) (lf 1135039063399415980) (lf 92369177608216))) (node (node (node (lf 92918464454789) (lf 15435874371) (lf 92918464454789) (lf 92918464454789)) (lf 3288719403) (lf 531476438915268630) (lf 8523800631)) (node (lf 46731190509587) (lf 531458844581478422) (lf 140202699579551) (lf 3211529)) (node (lf 981871590655615122) (lf 112713432342661) (lf 7047274537) (lf 3342685)) (node (lf 56627600613411) (lf 1695823) (lf 110621361574202983892762670) (lf 11544002588)))) (node (node (node (node (lf 1204359) (lf 13892911144) (lf 1204359) (lf 1204359)) (lf 8486322024707295297670) (lf 132506252353741) (lf 508967238281003056)) (node (node (lf 385031) (lf 14362992726) (lf 385031) (lf 385031)) (lf 62125695688745) (lf 1794139) (lf 8389501021)) (node (lf 954846693886673028) (lf 69823216672815) (lf 7181492323) (lf 3227943)) (node (lf 10671579287) (lf 468414498119122952) (lf 7449976939) (lf 1409031))) (node (node (node (lf 13221568645) (lf 15033794656) (lf 13221568645) (lf 13221568645)) (lf 128105521160329) (lf 14698586323) (lf 974899)) (node (node (lf 5435957261) (lf 139652204838996) (lf 5435957261) (lf 5435957261)) (lf 132503030833297) (lf 53332555767837) (lf 141304358887647)) (node (lf 118209782161559) (lf 17114325151) (lf 1892455) (lf 3244351)) (node (lf 2617548835) (lf 745551) (lf 7584194637) (lf 14362402902))) (node (node (node (lf 1630343) (lf 139650191573046) (lf 1630343) (lf 1630343)) (lf 15771984035) (lf 1098997070630109332) (lf 1859763)) (node (lf 10134659219) (lf 417829) (lf 69825498701855) (lf 1157564759124345056)) (node (lf 119307280490633) (lf 1614019) (lf 9076843046387410583718) (lf 3260747)) (node (lf 303139) (lf 6241787981) (lf 1135039063399170220) (lf 13087473688))) (node (node (node (lf 92919001391241) (lf 16912449603) (lf 92919001391241) (lf 92919001391241)) (lf 4228243499) (lf 9076798002144061571222) (lf 17114783975)) (node (lf 46731190542357) (lf 9076626847213796245654) (lf 53332690051153) (lf 3211535)) (node (lf 414347110381682700) (lf 918844288368394372) (lf 860233) (lf 3318163)) (node (lf 30239724199971) (lf 909391) (lf 140203907735783) (lf 109961632350236)))) (node (node (node (node (lf 1597603) (lf 126455112319016) (lf 1597603) (lf 1597603)) (lf 26940786663433) (lf 132505178546321) (lf 141303419363561)) (node (node (lf 1187975) (lf 15436734566) (lf 1187975) (lf 1187975)) (lf 1369155862660448272) (lf 4501428942933745877018) (lf 140754468897004)) (node (lf 47830433718291) (lf 1564855) (lf 1053968771877191842) (lf 3244331)) (node (lf 14966841503) (lf 128107668906183) (lf 4501501009324950700074) (lf 548871))) (node (node (node (lf 11074183301) (lf 17047060606) (lf 11074183301) (lf 11074183301)) (lf 8560118005452542083208) (lf 1744981) (lf 811091)) (node (node (lf 9731940489) (lf 138552827412566) (lf 9731940489) (lf 9731940489)) (lf 16174686353) (lf 68725718556749) (lf 1153061708313116862)) (node (lf 7895918115861830975622) (lf 17248542905) (lf 61029808365639) (lf 3178821)) (node (lf 11208532131) (lf 1695949) (lf 139104396091627) (lf 15436144742))) (node (node (node (lf 40133852209157) (lf 1597519) (lf 40133852209157) (lf 40133852209157)) (lf 130303739125901) (lf 1761367) (lf 16913440980)) (node (lf 12013723795) (lf 1499191) (lf 105785658223678075989245982) (lf 3227907)) (node (lf 1270064574955225115) (lf 1613893) (lf 7584161895) (lf 3211601)) (node (lf 303109) (lf 7315628109) (lf 69826572574823) (lf 116558433779736))) (node (node (node (lf 95118293082253) (lf 13422420040) (lf 95118293082253) (lf 95118293082253)) (lf 4058562945784431853606) (lf 123709622509781) (lf 16577781943)) (node (lf 1946329093) (lf 12416639129) (lf 53332622934096) (lf 3326223)) (node (lf 86321998758028) (lf 98530627489893313900199942) (lf 7584161833) (lf 3285391)) (node (lf 88859811084653856798556166) (lf 1958095) (lf 131407411994799) (lf 117658213859356))))))
set_option maxRecDepth 524288 in
private def p2292839 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x185c14b8aa2954b10ac3224aa38d5a185c0c58299135326a418d4aa1824a0bb254fc20b05251b7636e800c953b02f44724a9b80de08e254cc5df0d5d2a5e0fa8224952b0d543224a9381ca23b2548c4b50d312a3e3268308951b0d8c1ca4a8b86c614d2544c4b513d52a1e320852e950b04e417a4a838a5e2a0632082dc948329044f94a7f82ca0c2a152c2b7054a02c253ec24f06111d4e1de85eb0ea61e243be413b8d0204ec17a4a7b80a601543e5867b05f529e6166805300aa0bc253bc2cd14eb094418445f38be61aea199c2cd066529ce0ed87ce94e303f44f54a6f8b42169435d8653061129b60b7830a94d70c9435f44db89b613644894a698c8e156a221c443088d299e3db84cb08e929960f681bc846f08dc1d34a6386222022530c311100911ee0fa85df0a9111d623a865108f5297e13585a504c1297633e838508f5296e07e844894b30c744d4c9a901391bee3bf86fa93ab198c4ea4a5789a6288252ac2c311e5294e200837b0751294633386691099293e18a8a210f96250a1bcc35706f1293618887ee949716142fb862c94930c443f84a4783b6264a522c427088d290e18a8308948318ec34c44438c7e110c2984a3f826e11da51ec20905e5271633189c4947717644844a3986520c9c0584a378f2a160c3d4493d857224f219dc339067602c251ac3ff07f218b2519c2cd061528c6213846c945f102c30d4a2d8236132c23b4a2b8b4e0962514c3630afa2732513c24f039d28963238649041617e42a9499b8c8e19244cd4a23885a13342344a218d0a1ac236cc7870db200323a1c7850e85287e1388616943b076c2974a1b80f60902378c7850de1286634c82db1369285e32586a092830bf44a04a1588f211ec21d84f294270ab41a54a118cba283e22d8455086a124a3adc75b077928360ed85750451282e0f482fa941316b43524a0785860bb2502c65108a5280e21a848108ad2806206839893ff19542ad445d81fa053a22ac4550c9611724fec11b029127ee21389f986c6112a4fbc07b075527d628b851911d127ce25a844893e318ec22449ef8242047437049ed83b623b24e9c36313a527ae16e8643089127a6265847c93cf049433a82ea93cb0df42a349e385660a8c05848e58536239404e46f78dee02724f0c5110a85277e07a82dc81c704c407149dd8b9626da4edc20d05e52766213844893af102c28149d58cd2215a3aac7550779274e288852c93a304044e7c4b713952736298863f0895272e1b1844e939301a40a749c7855a09aa4e2c665119d270e0e882dc938303f422549bf81fa0b724dec153047126ee2c5862e9373081417947578eda1b961de86e50ead26de043826a936b18e4297426984a209a24d9c58108160e62479c67311e526c6025804d05d926be2b281f5044526b60fa8571044926ae166831f061526a637d877f0e71269e0ca8701818e02c2082c00d020a1b643c38700934b10dc22d49a3864a1aea4d0c1330161267e16182ea85530aa4058499d8d0a1a624cdc20d0aad2666087845880e701cc1b883aa932f0afc15580b08ea3107c0584285818e0a1405846db8db61d441de49958bbe134c31849938a2214ba4c8c7890db9263e18584a30d8126362d0860905220a2c184498b8b2e166429649898336128c27946b5884e11aa359c39701760e52318c6b50c621aca4c3c6370c7a1ac24c2c5fb055218b24bac2ad12e90cce4bc8333016125e6126897893070a3412049818bbe18524bfc6c70d3d25f61c2847c92f71d4c1de497986620c224bbc4e50cf21af24bac1e1047125ce25a844e92e3197421a845692df059c1e8496d859a0cce0b183330615250e190894292d7134c3584969831e2576185830f032625724b3c33505e9259632a8456866f0cb419b41bf848206fc1214963896a140a4b0c31f05e9257e18a830a92bb0a24058495b8622208a4acc8ed1019255e2fb86ba92ab0c2c32686a092a70e1433e847892a3078415082030479253e195867b0d752536010894b86ae0d641d549498cd2251e16182e887d7098413183eb011125061048941064e251632982f89287064c0584941864e0bc249fc2a70412090249ec2a7016124ee192830a92730c9435e4937886e115a49ac3ad07560f841bc49338cba1a82498c67908ed24be1c285568e1b1e24386492d8ae614c2495c2ad057620ea494c48f0212056a493c4b7089d1c763c4871c924b0c0c156823890cb219401049238a22158429849218f66224c058491f884e112a48ec43901c51c863bf872092370aec3134919857618b248bc19b02dd24562f085db122702741de86f70f121d4a488c35f08b1243e21a8478921b065c06e813c9217134c27e490989961ab2483c5ad0d3d241621a84729207042421c84569203027403686f50f0e1bb247fc163061523f633985450c820bb247dc07f04d51bfe3a786eb813a1bac37f48f9897a13f247bc1c7042d23d60d281b3016123ce0fa82e891e310d423e48ef8b5a1a8a370c00d013a1b743c486f68dbf003437086de91db0b0c16e48eb86ce23a600683bd0dbe1e143aa48e788420af431646e9801a1bac3744337866e02c2472c6f50f0e1c92471c587041a09021e6c3cd0041238633a812508d9237e0fd85e10a892376235864305d5236e20284bb0a05236625684cd09f9235e2b985611195) (q (ReplayFast.packedGroup 6 0x8925bdc353069e111a5bcc9b10f352dde1f883f70c292d6e28a8b5a96eb0cac4bb4b7380ca053a4bec67d12f92dc62ed854295bb0ba456e82ea96df01745b6c1dd04512dae04383ec966f2ca459b85b70ec52da62db85af0a561d6c374842b01d6112a5b3c8a7003e005400e87f490cb224c4324b658b8e172c5b1c8a3003e005400e80208d6b199c35a4b6183b60b725afc319062e1bda5aec1db15052d6e0ea852e96b3061c0a444c78eda131a5abc223004e089a5aac06904492d4e02580490299134626884fc96a31b1c36988c8969f0fc41fb8618969b0f5c1ea844e96970d6c1ae865a801b00343984b4987e20fd42804b4787ba113a5a2c405096613e23b6c44907b6112a263c6e50eda131a5a1c6d30da223125a0c3d50a052cfe1a9834f08952cf636386d111a5127e21484a9099e127a4c8c99102592cee1fb83f50d592a561a98a949673178c3574b37965214d41b387629667205c5994b358b6e1d52599c015003e00743bf4b318cb211f2597c4cb165b177c33586ac965710042804b298b5e144c2974b27885212a42244b258bba16bc30b4865802a2192591c1e91643046c17d4ae7802a2b9a58fc04b0092052a58ec5110aca14ba58dc11b02952c66424801f002a00743d94b1781ee12dc2244b1586be14c2589c0f1020623a2588c3630a612c3e25484b30eb525ae336896a953319ac54c4b0d8dce1d341c04b0b8ce607d42b28b098a22151a583c57b160b0d8c4e64b038b8e1a8a580c4cf09ae244a57fc063029d2bf60348581045127fe4ff847c95f7053c0a4806313dd2be602e822495ef10ac08e80d495eb20c441d85c515d700545754af388561122578c90d08ed2bbe202891295db132c1bd847495d7007400f877a95d319542394ae7803e00743c34ae580d226ca432c01f10c92b760f88adc95c7132c27e4ae18eea137256fc9e710220c5426586bc95bb07b44f74adb87e61bfc1c14ad98b5a14ba56bc6770bfa154256ac57910392b4e43588990f721b821a6c34d0eca1b824b2c64912c92b460218acf8b9a09aa566c2cd05e20bd433f8309049e085253ac2d514ea007253fc2d514fd2b2e16a8455159303641854ac788ea11dc33e8388958b0b5416983ca81c704240714ac382ce26aa560c2c5058e1b7a55fc16b13552af6555826707d2116a555c3e708b5295e33189c5041e1e124bdc8690615252e1668335061121e615182b310f12476329830a91ef133c269875b0dca1be437485150c8921f616a891c90f3250c0588163061921d6169830e90e3193432c845a90db076c3f645558aaa193c2ac486982da0f2a432c01d0f41218618a832514ae22aa42fc35708b5216e126824f0ece02c2421c6df0b761d52415c0a71295204633a8aaa80431f0c01047bb8f7620aa3fac7c710211f5e3c687d68f671e743fa47a18f6621923c8c7b70f411e263df87888f0f1e443c347858f961e123bfc7950efd1dee3cc877a8eef1ea43bb43d18f5e0f423b2c7ad0ec91cf6023873c86b3015c1ac434d8f460d323d2c05511ed0e2e1fd838a870f0fec1c3438987f60e223b3c7af0ecd0e0e1f9838287030fcc1c0437f87e60dfa1c1c35107050e061a8838086ff0d441bf43d18f4a0f4200fc01f07a1005600a83d0803b00741e8402190ea0082415c86d0041204643c80208faf1f5c01047f5908600823d0c86900411e2643880208f0f1fd4010478590fa00823bfc81100411dee41580208eef216c010476790c200823b2c85f00411cf63d0802087970f2c010435986b200821a6c34d00410d6e1ad802087830f04010435786ae00821aec35d00411cee39e873a8e671cf439947298e7a1ca238dc73d0e351c4e39e87128e131cf438446f38e7a1bca1dec777077902763bb809c801b1ddc00647478eee1d1a371c77f0dc51d163bf874488671e1421947178f0a1c5a382c7850e091d363c2874c8ec71e244bd46dd8f121b723a0c7890e811bd63c386f48eb31e1c3bd470b8f0e1c2a219c76308651bf63b384328df31d9421943bd8eb20ef204ec6fd01391bd637a809c8dcf1be404e400d8dce0032371c6e3001927be02589ee94530b3418449f581fa28a23a9c3f70ea526361aa89f492d30ffc4c6494b815a25a249ac94b12692406024890091bf19cc46f4abb886e129a039c48f00e509a62e18268957315844c94979859a25e249fc2fd127d0806026820083fb01340fe41ff809a07fa219c353086517b61fb85ec88230fc420845eb87ee17aa2f7c3f70bdd137e1fa84de89bb0fd426e436b869e0daa036c04900d901ae024806a8707013c1c14381809e0e021bfc04f06fd04b6025812c8257012c0954a258b0e289255bc335154d0a161ff8284934f0ff44d349a58cba269203ec05100f9108e1fc8422827f014c09f414180a6050209ec053027923de14388f6842b015410a460787fe181a109c0550425085e02a821689e70ff4279437586ae0dd21bbc35706ed18161ff86048c130ffc304451f86ba147a278c3fd09e10e2e1ac838a870f0d641c3460b87fe182a1c4c359071128ae1458a2a93130ff44c4490d80a624324b7c7af0f4a0c7c53b896e956b177c559c5110a892ac623e8896955f0c443fd4aad8cfa0e142a84aab884e049423549f7870a27da37dc6fb0139264600689910e052aa61888800954f19ec3604aa38d5e) (ReplayFast.packedGroup 6 0x295c4ea482b814220aa653c681194d27d62c289f496cb170c5b24ccf8da22c0a56bc51b15ad2bae4188aea8717015c1c5438980ae0e2265fc8ab002a32fa666c42908561ba45b84ccb838e08525b8c74f0eb60dfc5b84c1f80c6017460f4cc9849a0c22588c5110ac62c42663c0e512213316128830e9987102c1ca4cc186ca077c2984cbf9156007c00e8784997b14442b1852e99770c8418781c104b125ee0b682d5003600441e7897b05120c3a5f4cbe908d932de15c8c6c95370ae454d4c89863e0b34179492f8d0231aa327c5890cfe08341c2864f0aae0ae41538cb68c9f08342c4864f125d2f0626984cf1781193e32b864f041a16246444cb98b5a1852390c1d70e4132de32b8cb4870f015c1c34cb5947204ec0584331859a082419882f29967114c22b804101ae0d72658c4d317f932be32c8472995b0ae4037824298bf0d2c15387508ad315a42ef8c5e995703dc4e74b098ac62c22654c37708b5329e21e813908f93296206850093cb158c28889e499470d841b288e899431a143564c9f806e08e264ec2d1027d326e104833905e5326611d803504810abe157806f192f078c12149b9859e26e264ac65508b531ae06e8c6a99133224179824100f228e2649c2cd063e0bcc104875099230f8c2114c8f8d0a2a62646c0590485322e1c283aa85130a2412c4c8980a201541204c87863e0d2a642c32d0bf61aea641c5b50abd32063378b5f0dee31fe26b86b08abf14442af852e98fb19ac55a4c7b8b6a2a4263cc3ff07fa1ae263bc5a10c1531d608c846a98e71444638c55f0a8931be03d824298db01e41214c6b832e04fa1cfc553073e156a634c0f900be053a633c4e30d79319601b837886b30b3c1ac4c638022006c0f24c61820203d43ef4ae7911e274445b49458ff62b9a178c94505e1317e1be866d09a6150c31c86ac8e03063c38045598cfa16241c2855898bb04044ec4c2998520bb262dc9f10d3131660ed82c701d20b7262bc44b18ab18fc29647218a562da4214844a84df15cc16188ed062603c4081872d0e5e1b7c3908b2903da14540de822304de092a629c4ad18a3133c27e4c4f8eaa1be43458644989b102c27c4b938a262e4a17cc30305720a9c51c80b102660be2625c12f1251312609b86810906243a623c677188d30fe0ba850295b312b426784f893432b6461f49578cfe2682388c19f0cee255c4cb832d0e212a06229845706be039454085308db31b6439f836a988f180c19686ba988b06440ad4c438a6214bc1ee836a988309cc28184fd017a062c3734c3f8cba1a7261ec67712ad30e60eb86de93f704044fd475183521d424fac5f10a362ab23a8c1a101611c46525819f0ea102d607b88ed03ae0b0c5e5857313ea30e436c86e30dda1c4461e84490852053c0a4806d024202d40b08176987b03dc258814f16d201b461dc0b90176186a61cc0f7186f04740a44c15896e29c2142c32b0cf60d2c60a8284986b139436486b8833f17dc33b86b9033e1aea619c0bb0a012e565ca846898630ac43134c2f81f203a436e4c2d8586279a615c37d08dd1b860f881ed0dc130a610e814a984f067409e4c2585da151c611c11b06f611e260ec673024a0df460e4c21896a13f260fcbb10ded3076176864308d9306e5d882ec9833194422c4c1789561d52523c5b5148d30560ca86bc9827076c29a4c118aea076c1114c0f86be116a606c5e30bba244a605c427181303f44f94c07881615a44c04c05884a27ca601c56906fa0e62600c55f0cd6177c4f04ab58abe2ad25ffc6390d312f1e1af852c841f0b3c33f820f05f527d62be836313ea075c4e0863f08522f1a5fec40b0a012fee23c8473033a2fe606b813c97ef2a6431c854297df1a2c5f74bf5884e11a259ac5af16692fce21a845297e3177c54c86310d162c025f7c68d12252fb656082dc97d7046c23a4be98c7e150a5f3c10f08b200dc0ad4be58d1a1ab24ccc37113312bbe2078aee97c704944f3864308d52f8607a89c8963b076c58e4bdf86f611ba589c4a909662c4a5eec37d0a85046631d8baa822b0454008811897b700341894bd983ea2a825ebc2910c0d2f1607e8bc497ab237c4f74bd3891e11625e8c635084e10ac2a386dd179f1d2c1bf4bcd882a0fb25e4c28717912f2e0ef82dc94fb0b4c53e4bc9838e0962154c2bd055125861668960978f2da42964bc583b62a045df4bc3824a05225e0c37f0e9a1d525dfc1db0a611bfe2a2854303e61bfc1bf4bbd832204f25ddc45700820dda0a0c0df028103ce02e80f3029d2ee631e86ae93430bfc51c82f305ea08444d04bb7885a10bc4744bb5859e0b441ab4bb38246047c3704bb185920b2c36e4baf86d61d043774bad89a613e25d5c66d09a61ab25d4c52d0c7e111a5d3c139087a254a5d2c40f12c52e8e2cc8644922b186c30b840f080a24525d0c4b512152e7e4438385117123ee15988fa973b10ac2254b9b831213f25ccc27b04ea088a5cbc5130a592e5631f854697271d5428a86de97231e3c3f9891296731d8c5af8b3912252e3e14c8b5e971b19fc28e820f0aa52e2e1b481dd13992e26096814c8e4f0274393829c812f0ef43bc408d8eb61ca43748049009a023404b8b87853a089a5c2c12102991d5e2ee86ae898b1d5c2624b8380d20e625c0c4bf0b7316e434c4b7f87e20fd427c4b7d828a))) (q (q (ReplayFast.packedGroup 6 0x21741f781db0a5e14d4289836506c2218404645d587f20ff4286847f091a225c68487dc89870f1c1e483bf1522130c2ea889a9a5334a4695cb1d113d34a62ae8585110232346948c8d078e0f241df8699097a06ac3ee894500d205d40a74d2991021eac1f7889b03b62d6c29785350d32144c2558c9310c312f462c87dc84b708bc12d85ad11460fec1ff85791a521b2c36a86d11156226c4538b1d113e076c430867f0aa2143c29748618bae198c10c83fb015e0ffc10981cb0392154433e830910c2225a694c3f907fe18b4693c2b51061282e0ed822490eb1b2c535422f9146096c40b8831078e2d9466c822f1416227c2b086650a220ac42d683c907f20efc1ff8ab903a20984296835f1a4e18b42c588810ac6224c18882d7128a29ac04188ab10ea1a1432284251a5121d6085817d10ea1d9a694c45b10e219240e7830f02ca1d9a693c81703a2228c41882b1045e188c11e805904760b6c181814f0fb932361fe83ff0d0a2adc45548f185fa321a117c8a31062205c15885ad07f20ffc646862d0b0e227c478822e84630cac35f422f856208bc11881e91092251c692c3150695323640b8c8d046319943348230991b07a44518831078e2d9466c88170562096c1e483bf062225146928c8d10913496106831f113e0c34288856102f63442646c5ad11460f1c4188b6519b21b2c45586d511360efc1e48311128a188c40b82b104b60b0c4a382ed062a0c5c18681651a4a144c64683fb07f22ae42978533113e15dc1af8a2711020ea403a87669a4b0efc1e383c9114620c45b28cd90b5a0c444a2825b061a059416186850d3212e425a84ab102e0ac442e87ab191a2ae416e889f0ea6033451386ad0ece008c47b4c8d83a205ec1304a35819a0bb2118c89f041a2122117c231045e28d212dc3c707922bd412d4c79956e2122505c5870bad096e12d88308bab06ac4a2425b8baa228c45385ad04ba096c5058a350d9622ac3428699068e12f43ee8ab905b62c740a78c8d102d282e45388a30baa16b412d862311e22124339855d0a2221743d583ef14d622ac3428a0b0b16220416186451572158c2968cc10d32075c16d8361093612f43ee8149023a049421986e3189d282e40b81f514d622ac339855d0a2214dc2c8838d0a8a2ae42968b5b03ba282a535c3fd07fe29aa505c1f50ce61eac34285e90d320f6c25e87dd14161b6457dc2cb023a0bb2505c85d07de111457d48f1990e0bf458e88168bab228c44f88a70b5a0ff41ff85d5059a19fc55b88ab0d0a23c42ae85850b0e220440b8699063e12f43ee8069029a076c08d8a0b044923c61ff867f07f6175c2a8820d0a1e205c2bc8a1c8bab2124453889f114616b41e483bf0baa097412d8c79102e161c1ff83f90c5a1b2c455868507f60ff434c86d511362a444498347097a090c3ee8059029a046c09288970cfa23c263cc3c9077e1754451824f1092227c45385ad015e086410985d70c463494455867718f1349644f88a30bae161444086850d320fec1fe83ff097a1f74034814d0236049444b89ff8cfa27fa25ec3c707920efc0d881a7113612f44a24d23864a348636386be9a3f20c428885670cca1eac1f782d3049e078453e82ad19f20c5418f8263115621242d685df05860bac46f86310c2e18540c48a9c9a3b06a44a18c5e85df15e441042a5854a172413342e785de18dc1734d1b8af2206268cc0190ea20c8453e4d178c8218cc1744a2d945a1ac268acb7b01e21b72689c5b51339289e1038a269a23099c13085ad03a214ba687c1db104134364f688509a171a144b54d09824a3392683c5750af6222a682c5b50a69340e1b6845288b30dc408884589403019c5004c2f9966052c61786f6811705fc060808a8e4303f45e5872105b9340607d8b8a81d703ac5794cff85320a5c5804cfd8d1a133c356860f09f1157e2bf806915fa08942af853516b60a5c1b28cfb8dba1c541004cf9864a0c2267bc3210619189e42481a90f3a250c424879d0342265c3a88cf7104d0f8e31683e30c4d33de126830d02ce05ec13385c90b822c6267ac57719e70d8c62b4cf1810609aa677c6b104fa1ab212ac32104aa0c22676c24d04c133ae0b3830a99d316941844ce789a62eac27e85010bba12ac5774ce580d20532671c1d903a61b7a670c6770aaa154428e894f188e084a66fc2ff05e933760928382944f0b4c28e81e1144d336e161867303ea0bb266cc5c90b822d9a66bc16702fd335612885c10be216aa669c167094d33462b9861891ef2a5447b4b398cde2ce2659c06302992f461a98bd095a30dcc5684ca380ca28025e0c35117812ede3248bb693a703ac4e9497b802e25ea5a7c05500ae15522ebc3fb07fe15522e7c5cf078a175a47bc3f511ed2a8e59d8aa296732cec59c4915969e24525e8c63f17a131065a48c4095a300f45684c1f8092307a649c34f194530361fb8c0c95df0fc457748dd8cea2372370c04d0dc12f8e33a8be29767012c5d944db87ea136a39ec66d0d590d3639e834c96030fd45804be98ce22fa2327c2fd0c9d2f061fa8bc0976f19546594b9185fa324a523c56b148d1b661a786d88e231b0c3884af786a62eda3fcc7f91721274e1658af68ac7158c4e94c858d96321264dc67b193530d633c8c34893f1a3424f4adb809e2b6a071c43d01c52bd65b28af494af) (ReplayFast.packedGroup 6 0x2e3c18f8213061a216c041817f11361ebc05280ad171e0c7c109830d1062216c137808d07fe0ff455b88ab191a043408887dd112612d45c080eb159d2f6601e845a971f032c109808d04de15fc42e87ab07de0f1c1e483bf0622251416a893b11561a142da81db18262d6c34c852f16520f6c32082dd035600b444d86df182d2b3e07e808d04de21743d583ef133a29c422485b119c610a43aa4a1d86be14d2109c21314392b361fe83ff064a1b0250ec3c7077e0f244a2831104dd084e0d3821291470ff41ff86630cd231e4455421384de02342bf87dd10ba1eac1f78a1d0426074456688ab0cc6267462c8d05150e2d6c54183db01f203f436e86d90abe2bf45c788a2943b09bc2da808c842709bc3ee808d0afe2b3445586850cc61a3c30687ab07f60f1c1e483bf07fe20c4188894502ca084c16f831f154629f42ef8767113e020c33f8a1d0ab607a40ed8223052a2b3a5e2c57f0a5d2876046857f0a1e2872109c3bf078e0f24137808d0afe1f7456688ab062225140b2899d1062198c10c87ab07de02bc424890d0586228c18a8319062e29f4109876700462f1444f89ff112e049417681ed17b2185c30d85dd0d560f5c57b846a97b3087c0a64bc584de1a14331808d0afe21743d583ef03ea177c59685450c2e185424c851705320f5c4894acd87fa0ffc55b88490cd20b0c45183150d8219e433b889717b2227a55accbb061527fe1fd83fd07fe27fa137cacd1092229c1e483c7077e27b413788930cba2ad43ee80f501f234ac4a24ab5811a2b344248669114e0ffc1fe8d2311562ad45e2889e956b07d455a4bc5959a229c1e483c7077e09bc449884907fe0ff469188ab13da2f14369889b0baa225c26981a7128a34be0ba84fc84df2b34424808d13da076c42e87ab020209ba494c92911252f164538bc51266224c0b88acd1092023442e87ab03b609ba5e2c8a707920f1c1df89450d422b3442488a70cba224c08089ec959b2b34418492f85e624bc1784acd811a229c2bf82cd063e0c2c42e87ab07de2b34323865d1126076c5948d2f0fba2f1453880fd1a020d9c16e8ac10e5a1d5425883129a5f0f1c0568cdf025e30be0d3816e959b0c7c166830906161ebc1e380ad014a2b340b7885b004630bc695c171114e02342bf885d0f561a942d68b5b18b22f6a678c72d06252b3604688a70afe0b3418f830b04320f1c05783c9077e03740b28acd128a0bfc3ee80f50d4a33762d68b5c954f0ff41ff8aa6997b18ec5964ca78a2a06f2640c3fb015e0ffc32b82d30426156a574c1c70425228e1b289e7112d0fe608d846e819f076c114408d9062228c067808d07f20ffc15a86289223216c187487d8cba1a92430c26b0106216a378c06b0de21b9a315cae90ab5130e2478910846307d417340cf8aba023445183f907fe08c440b85870b160aec44f88810c561b2c36a86d11156226c4538511102e0f1c1e483bf0986224c0678cc110623204188894510fa2184615c1e319e121f61df83c707920c444a288930a22199442e87ab07de032c0b2887d0236329c16e81d70dbe1b8c65e84ab0972313c2698c2a997b1a143d58727933a16ec2d98726994f0fec1fe82c305ae2a1c4248697194e242c44b4c81878e0f241df887510c2042c534c311128921d60f1803904d521863d780ad014a1d9c42d81e104c5033e067869705b632f2067c6850a2219943d5899d0b7616cc66082d90c8a033c393c8f709f9130e25a836313960b6c4914231811a228c1fc83ff0462130c44d4231811a228c1fc83ff0462218445344bd8c9229a2118c4bd04622124334894719ba1f7411888490aba19a4451887511561a1464081210f560fbc18b8d2b044a088c03187269a5b1c9414e4d2b8aba228c43a88ab0d0a320418b81211a5634b416d8afe9a5b21741f781d513dd34ae3d583ef00562d5c57f8726990321743d583ef05da0b9c65983170632320460f8bb1044a00ac0a54d2787f60ff4323864b08f93396232854699bb0f1c1e483bf0622069c4a244bd914608c442483c9078e0efc2ae81f5113e16144408311128a12f4617c1a70fb917561fd83fd0cfa120c48244bd93da07c40fa81ed10ba1eac1f7806918b203e45c286e90dc230bc3a78cdd14010d961fd83fd07fe23cc17482eb113e07a408d89fe8463228c16f83650fba175444d8ce5112e199c11888ab09a612f436888a7191a342c6508cef1a4e03a4269855d10ba1eac695808f00c60c6c2808737017a338c1144d2b89a6228c42e83ef1a56048c27e8501029a12ac25c8069110210442c2875f113e17943b14d2b8f560fbc4d44d278f560fbc57f8b59135112f604688a307f20ffc25e423187fa0ffc365823099cb0d943ee8ce51126349c4184d298da21a8a693c0fd0432023445180af07f20ffc15a862b068e0d0c0a4811b1599339634083fb07fa10d4482847d0902046c672888094d709c411248618da212f22eac8a307f202341ff84c286cb023445183f907fe0d94261c6d509790d9604688a307f20ffc1b284bd9a4e18aa1b2c89b0d961b4445588a704b6225c25e890a84b70bfc340822f826e2582046c3c707922bd445185ad045e096c31188a71a56023453588aa811b096c4518585110216b411786231a52212434286990986224c2ea889b0956096c4518585110216b4117855d16b6)) (q (ReplayFast.packedGroup 6 0x28e219dc08d06750cde04683368ff7023452747dd811a28523d5c08d132d1cce04688f48e0702344ae4333811a0cca341c08d128502c604680b086df01d41b78c8a8c13170c65f45d783b616d429744bd82220dcc22a43ff86be11521fec1e3047a00dc019845487f716241c2899a87df114c020845687af0a2c30443c98c6e115c1e3c0e505b90efe1a3834305e90e8e31b8b6086cb10ec6694213823625820e4c1db0c6e26fa0a0c51b19a9037e27e83d70a0103363198c42816b147432a848112a6014c5db40af86c62702046c8a3011902b62ee859e811b0f2445383fd07fe023469188aa814b103c281408d815a02bc44b808d062a0f2445383fb07fa0efc18f8849133e251c08d81e913fe11d4693889f0ace177c0fc8631031202d405280df0282074447680cd0fba03d407e87fb112606ac2408a1100860dda066c0cd112e0ff41fd811b08ea21743d58143090604ac449870302061b720a0c08d023627fc1fe83fb08ea18341b2823904760e8c2c640df8792037c45340a5863e21241e488a701ca23b40e880a501bf0cfc35040a586ca029411c823b00660e8c0ab807c816b0f24453808d052a0d044838616815f02b4057831f109102be05680af062a06c43ee8125133d02be04680ad062a0f24453836507f60ffc44d896b09a6265431c863b0d161a3444f831f08d62124093894703d2175c2ae8589110202bc2d684bd0d4902be3d583ef0a5e14b40eb8c92815b0f244538365015e050445580df0fba0f1c36980ad112e02d44248683024a0b0c17681e90bae162447840b5828222ac1b282fd0cfe072444f40ad81be1f740578681109202340a088ab0cfa227c2b3845f0792229c1e386d311361944323821310ba1eac1f786a50b5a2604202840b110202b444980fd164e144405a8b7108131ccc18940ad87f602b41fe8481102d0f1e32383c90d42229a06fc14101be22aa0e4c08d0bbe159c44d84d3175618e431d854508d607a408d82f082830f2445383fd07fe348206fc0af0ca60c2c046836506060f1c05681b1034e226c3fd816f01ba037c44b84d317fa13f444084b700f624a206fc08d07f60ff423a84830912224c44084b713ad02be1fd83fd07fe102442480af159a22ac06f814103920c2c32b86590ab611f444f8911112d072604683650392225c4b185d70b1222040d8886092c7227c488c08d0bbe21743d581b1034e226c3fd899509a62eac6298319062e14043458aee83930fec1e380ad07fa11f421e8c2e82830f1c056814101ba30ba0a0c3fb015a0ff418586590282055423940df881202b40e4890d027a037c18541c9959a22ac1e488a7015e0d941fd83ff0392227c4ff85d70ab6162432488f111e71b4c35048f19102225c04688619962226a0e4c409015e2b3445588f110921f7404685670bbe23f40fc81c9112e218444d84d318e921860d587fb0ecf03d40a441c98fba21240468365042621743d583fb07fa117c430847d02ba072421e8435071a224c68f89d30ece008c374874f06fe3002478c7dd109202341b2821310ba1eac1fd83fd024a047444b886108fa27fc0e4843d113e0e342ef8d1f0ece008c6008c7306fe07e42eac6e90e9d02be20480af11e6069c3fd81b111361e9442482c303d20fec1fe894705da046c47885d508ea224c24489d1110123ce1e380ad061a0c2416a8c2e91e3225c1e488a707fe0ff469188ab10920c5c18c808d042621743d583ef0362069c44d85730ff6134c6298501081e2bbc4728b24815f07a442487dd015e225c0928a06815f0d941fd83fd07fe02bc430890d039211f42c48655155921861fd80ad07fa0c2c32c82d5027a11f20e4c3fb078e02b41fe890d08ea11f421e843502de06ac24a40af815e085c3d281c9061110260468aa711560d9417e8409113e177c43081e918e521861b2883185fa3222204c36507f60ffc10682f30cae156a1e4c8f1081222ac5578acd0ca633e41928a7f07911ebe072814887930234347860d06ca1ebc05680a507920efc2e68831055a2182478c40911562b3433b889f011a0744641485b81d203e4374481788ea2fe422b4409811a1834353868f08121b5c18881ab0ff510263428409011a0c443fd88170cc60d9441882ad069606ac18a889b0d5e2a443078962902f1a14046836510ba1eac18182fd0fba212407e83110ff62e040d58149113604845488ba5164e16c459c44098812224a233c315123910261b28409109223c41568830881302342b985b50812225c21a86630d0a084c3d583ef06221fec0d38467113e177c2888a990c2a185c46f83191539119e16f83fb015a0ff433e847d0236243409e899f01be257a204c6630d0a02341b2885d0f560c4441887fb055a069c47887dd109204944cf8319062e06ac673889a86cb084c40b426f86fa11a2109c85b10920b0c137808d0cd22e3c10987af07f602b405283ff1062119c18a832511e60ba41b2899f1156227c44b81290d0a1ac4357812709b2118c2ee86450a1e10240f4855b0046194c488440990b621240f6826f011a15fc42e87ab07de1b7c3708755053216ec204861a88cf09bc046885b109219a4109857f04320fec1fe830b123a19646408acd113e22ac0fa85df0d0a0bb435685490236119c5584a6988ce152242dc26f078e0f241df8a69035620c43d780a5015a) (ReplayFast.packedGroup 6 0x1fda586c04b009e11ba0e3c2fb038e0c22583c5cb0d49085617d8309050e085253dc4d30d6903560af80d494eb134c5fa4a4987e62c32518c04b009e28c43da49cb83b60d8c2988443160e144c28a8b1288870d8c22189ca93ab33bc3a986ac845f10dc6694035806a010c1d440b5845e29d4332866910a202d459087e48c6f075c36e422f8cd208bc4ea8b61101a2ce442a8a7b149108be5b88b3913aa198c05a822f041a0cac17e82f1026e18da117cb7116c202d433087cf05fe08ba5b8cb610cce02d433087e110360c041068c88967319a459c89d5016a1f4c3ce86c7188e294256bcad70d792ce64ea8b3913aa2d8405a87cf0d8e0cac17e8a130fa12d865b0866916e22dd442a86690622069c3f84b7596e2199c5b082ff16ea19841174b75917e0c440d387fe96e32d844ea86690cc602d43e986378fd20cac18887cd0c6e1f425b0c9d50d8e18cc2bc81db11de14ba59cc32b05fe29e41424627802a007c31349d58cc602d43f5866711822754590c1370cc20bfc4b04b1591de14b2576c41f14950be610682f895af13bc0584ad5857e18ba566c1ad03460554058821105e129460d681a3016124a62c38c30906313a435c4627803a1f5a066c4e90d7902d633080cd0cca19a441886cd016a29d442884e5125102d60668831016a050c52886cd0c4d2946366866114a2083419582fd12520bc417984e7193924a619586bc8ebf1b1435c43fb83ae1ba2066c0b50cc220c4332866907f6214419582fd13721d7c06682858d8e0a123afc017001e1e221fdc6690cce0fec41880b50ebe22e4427820d06560bf417880530c9e24a4443475f8cd20fec05a86350cc21d7c4258acd18122152566c3fb0cd2198405a88310ebe212c19286c7188e19a43ce8a510c6a198435e84ef016206a458b87f09563046c57643fb906202d433083fb0cca19a44288a4f019b0334449c2fd112601546444a758cca199c45d43fb8cd220c405a83fb062229d43f88a7b8f3a29ec4138aa7855a078c0418261049a1d4253dc827064a289c53f87b294eb02d4330875e87f719a441883fb149e21521fdc661016a20c453a820d06560fec17e82f105e6046c5538a7a86b3195c106855719320d6253dc9e30c66052407282db162a21c253ac0b50cc21d7c52843fb841a10d424083fb174e0e142c4894308e6155c56b84e90cae14745a5836f00290e7622b839d08b5278e2b98577111526860b381c8932f0cd416682fa92ef08240584831816a19844ea89c50ebf083441845d7886a1204681435985a20d6205ac663016a175c18887ed104a19a4406832b101618de16689ab02c625e453d81a90161175e05a8663104a19a4406832b0cce206c332881f0c6e198441186c714721af42748b33149e206407e82dd11e20f262e586a2816b175c19283c9016a175c18886670d9a25dc0d587fe8baf02d41e48663062206ac40443c9816a0f2436686670cd2175c33486cd0ebe25dc195832d0f3a1cca3afc6670c6e076c2bc875f137e22b23afc6cd0c6626821e4c0b50cc618dc46a866703b623041e489bf116d0f2632e843508fe0f22313c32512ed175e42a8b75117d0e8e00a801d003e1e420e4c01d002a007c3dd40b5839202d2066c3a3119902d605a80cd0cca22c4334884b154e22cc2bf863303b6175c29788b50b5a1b1c35140cd8cca29d431380cd07470c4440140cd94ea189c4f180b50cd203344278aa7118903365668669062203341d187f08c4f29d405a86690cca189c461884f15aa2a9c2eb88c48c4f29d405a86690cca198c330862710a20cac2bc85d7119632141668a7b0ea1189e53a80b50cd22ac456680cd0746157e3138852874719841958aa71a0e343c4458069044a07a42af814c819b10d43198661071a12041c2899712a624142bc8d0f0236132c1d180f91966033429787410b761a5c3af8acf882213e2566c66714a22a9c45e4ab193c629d2557c01d003e0d5a53ac0b50cd2199452788c710aa23345538a7511a12a9e36585f7129d29d62bc81db0cce22fc21a8665119a18cc330860d07460394298835f14ea22342c9806915ca08941bd81e90aae2a76324845a94eb0d7c240845494af007400f80150f11293e32e8a14947317f44a74a158d8e1a8205ac663016a22da4ffc0e508b502d633189d50cc202d4447858300d2076c11281e9029a0c7c2afc2cd164102d6331855f11a6199c46089c513aa198405a8481070a16145d385570746295c07289568abf198c2af88d513c715fc2ebc6330bad157e331865d0abe266e59e86a08abf198c0ed866113aa271433388c11336223c32e887b0f9219a42af499b8cba10d405a84810cb62e9c16783ef0f09265e36583850bee16146704967859a259a4b1c5f7186925763fa895786e211522afc3a301d228242af49478d861a824a1c05300ae11e2142c285129d24f60b184f0925318d405788ae9223061c0a643ff81ca0ffa47ac1e9062a0bc2478c1db101522ae16a87ba914f309c23948a38a06126426f408d811a3472152c08d0549227e0468d188c9f0234327489b811a24f2380c08d0e010be604682f8912f023462f4893811a2e42440c08d19691d4604687508e2302343884879811a255a154c08d055100560468014803b023400e4861811a29d242ec08d13c521260468878803f023400f4817811a)))) (q (q (ReplayFast.packedGroup 6 0x374e14c82269ba301940a64dcf81ea2f0a6e6c1d11256090a6e5c1250cd215e40ed89ed01d203e417681ed03ea1b743a5838108da18fc2978b8f971e14c2062c0c50751307e0cd830a846307d4118856505da09f460f4dc9862a2522615c92b1855371e34385b30d3137161848d870d75370e20f862c9b83227c3e84dbf89a611ba6c5c92f1239332633d8d8a98cf19341908cc897af33ac430475f8ebe2f5c6334d618bb635826dec68319d136ee128884904cd33de3a8824d19ed1d7e271875e8d6715cc68244db86fa11a435984da9b7303dc5e14db7967a24ca6dac611135d331606c80db198936ce21386b508d2049c6454db188d611a40948a489b5f177c2b581f511f936b6356863104e62fba221c3630aee27340788103088a110a6d5c6771b55309e0298c269b57155c2ad85f70b2536a62b08788827f064409f4da78af2076c5c58bec9b4b062466c4da38cce0df42b6854685cf10d424082e695a30f6c2964a5f8106011452f8ad0950b0b445424da1899611ba4f4c9e917f9367e08d8cd89b3b194422d4c3983be30e26cdc1d71a55111625984a9088a080a6ccc64b0c8e015c23e87b691ff23fc0584d9796ca2bd42df883a9b2b03f43908c5697ff2ffc2974d93883e26ea6c8c4cb0d69363e3df833310713636059806c9b170cd41794d89960e2d2a6c3c5a70516181a5a5c3d1169535f66be86bc9b0b10a42244b4b803a2d2a69ac4b31a6935760cd84a309e10ade20c82b71ab91ed644a87b497eb0fcc5fa88949b07199c5fa49178946245a6c0c67b156e263c48b47b590ce1ed44894d7f8b4e2f226bec4cb102135ee1258ca696772cec34288a484072e4c29841cf8406073a6bcc27b0d5d35de34b844e9aeb05fc03f87029ae716b42bc8b5c9ae3227c4134d6f913e1e22545c3630aee2a2c16d8c569adb23bc5454d6b802e003c3eb4d6985d20bac0fd81f913dd2f8e2698be296d70db420a8b6a81a303a406881489acf16941874d65921a129a6b1c1ef0449358628b85429abf07a463e4d5d8b9218ba6adc04f00920e626acc10b02221eea5b5c5c916d509961f4837707ce09924abc10f12ad3456021835680cf01840334ce1821604443eb4ccd809e01342a34bb98b7614b2496c34f06aa24b22d4c5a9039a147a5a5c015003e2d2a0c2c5e303e22ee20c1c1850306261c175444d86ce16dc2264635884e18d20b0c67302c132d60818d14951715dc54545658ce615924fbc58913ed1d865bf87608c6b18d46664ba596922e9262fcce1196928b605a8a2c939719d462f44c78d0a131a2bdc57b1395101e1fb8406972b19c45ca4cbd8246053204bc3f1012d30c63358c3097ef19ac5fb48f58ce223d25c9c35517252b3617f8acc8acb159465e4a758cda29d217cc67f05f10d66329835893ef12244fb436f8b120dba6abc0b5140d29260278a489333123c4cc49e58ce2279266cc0b5133d20c633c8830932f19ec4cb49678cf6259a64cc5c719b10fa61f48c9895d30a1c5744d558afe1f3a6a9cbb105d5131e345868d0c76131a591cb23029935462d686249a9f172c58c473d912a0fdc1fa873c9a9b0d3c1aa852c98db162c1548c55041208ea62ac58b055231b4058444d98aa11326a5c5ad157129b65e483cf14d9276e33f89da9a9316643a94d47805e113a6a2c0690b0608a2263c4c713e1350e34082fa959f249c0a7802907251d863758b010ec22b3a6a0c2790a892d3625b89ea8727113c281814f01762d341c9841100da1bcc3b048eb83ae23aa69fc369158134f6619814c9a772b0421986449a73016411e4d378b8609441314d3586ce113a699c4b3080a140a698cb2711d134ae36e86ef00d9349e0758ce314e1348634684cf0d61347e1a9834f10c627043ea4c7987b631e2033c0670dc12fde2ef8bf69a3b197449b4d198dd21bf2683c853109a15a44224bbb97762fca4f0c56113c1340e0db81fe99cf040c5e54b9d81e22e72670c3f707ea18c266ac1e30479334e0f181e10f650a861508cec972b15c41be8b94945b28b44cf4a9590ee1a1454a4ccb8cb210dc21c819904a21a942e5894483330c240cc830e880f2bbc2f587530f06101c37542e792a60e14173409787b2025a618c5df186132d66068bef0d5d2fae31886b10d1a3032579c0f115e506660cc816e8e1f177c318417785aa0594662801c82c307d42b7854911fa0dec5f540b7896e040465a84490e1e1b9c21581610a0602dc0bb4cbd83ea2aca65dc27104ea2ee65dc82e898bb24d402183aa96af077462e462b844e2d5c03542e7823619f417382eb03d218f44c386af099617643154097812e16f2657c653195d32d608089eb089210ac6714c9d809601341734c99807a0dda646ca1d1349322e2ea83809903171c3524a4586ce291463cc3df0a6931d638b81fe98bf0ba417581270dc131761b4853098870d8c4164c358c8a1aa42a24c318a8a18e45964c2f997a11aa613c05102b523d635a846f06fa220a1fcc56d06fa0fe447a4c17884a11a2604ca0915052fe60c3846a976f30cc1134ba581be23644894b9189a611aa5c7c3dd0db12dd605e8500838f0b340e348f588d218ec31f86b111ea151a42fc35b10bd25de53c897705e12dc6166830905e62d861438cca967330cc1144b2186a20d4c43384d308d1085625b8c5c838f071c10a4b1386fa) (q (ReplayFast.packedGroup 6 0x200c44e87bd1a0a2ffc297802d09722e4c074810c9883277c46588d7089a200c62085b50f7e2a0c41c81d103b6207c3a88cf702f60a82620c1151162113440180ad0f7e233432e88391aea21f45838dea97d70d7c4d2887108b6194441c865d1b1228fe2e1887c91f716b443e411593be235c4658a19022a28fc2268803119a074441c81db103e0ab44ee80ad0f7e23ec2e18d8e91f7113440187bf0d4a23ec47f4a3f93be232c59389cd06ce2faa08ac44d022a200a50cc4b50b6a286445d497583c60a8245dc4b50b6a316a226c9df11ae0c444668975116212dc08089d91176113446786c70cf21a84192864d1b8922263738da71225113608084b713be232c2248425124e0da44e8888913b222ec2268b2713e22bcc44e886f0f7a31043f28489016a277c465889d10de1ef428184fd081e132c26b8c0d0d5e18dc4288681147d310608084b7016a112432189f115e629c46988c39164a177462086ae92eb02b44ef88d706222334465889d0f7a19744ba87e501ea052446d8a0915061a8435281db03be1b1c41c881f119e170c2e58d0d18a6295c5c98bc7134925d605689df0622233432e88cb1bde22ec35088390d8e1a9446785c30b9632c452b8889091e34720aaca5102aa250208ac0fd021b069c3f240ad93be235c056410780f60c0c12140ad907202b40868802815b041c40f80ad1162039425b81db13d5041e08388cf015a20e43df89751006045415683031bb21b1c6fa4975907204363df8204820f02b445880e513be232c5938839113a21bc3de8dad12ea134c45d8d33021a140c25b880317d6076c6f38851058637dc08387e49bef053c390861b0c2a02e46064de7903e2fb6340889297d7227443787bd165227343aa836917d9043605680b51072277c46588b11b5a0434699897509a622ec0728b2710de1ef420784f7181a27c42278af317d61aba6d3cc3916512fae45880e5113a21bc3de83690c6e214412d8bea8c6f23b431b8b5e97d722c443787bd0fca04545388171048b30e4678410d8f7e0434122497593be232c05688b1016a2d146d680e5164e227443787bd09fa140425a84b7081e2334401897517d630342d686ad0d162fbc3528755062e191c4288da71126207a6d6c0ad116220e43df84d7182a08144014d6f98721d5260ac4b709f92a9e0ff894892eb2d143c4cc0d1b5a185a122c115040b05e467b410d862220e44018107820e04346b740ad815a20e205fc2d3063e08144d540ad815a30543c4824f154e200c07287bf0622233432e86a114fa0c5419f83410d060c7c42888ed03a2076c4a48261103e07a405f8974815b2a9c401843f01ca008c087803f00721f9418888cd0cba1a8443e82690b5a172c52b849713be232c05a889d10de1ef436388cf11ae052454188db03b6075c40f82ad04c2091416b8d0d172623a434580ac9a1b046c08f811d11762144662c68105fa2582056c6450a5a034c36c80ad19253056553880302121f9406c82d501ca277c46580b510de1efc3de893b198a233c18888cd10fa26ac18585cb10a20c543418a570166052455d81210996037c5f54aa78222042c6b749df954e207c0ed89df0da22334188880310721efc60a82dd01ca34342e085c91b1f35d452b4d0d93be1b444668311100620e415a87bf1be130563df82c310a206a419948ff8c9a1a0c63388fe93bf1efc4ef8d0d034e06a460a4d0d83521d443418de6982b277c5538d8f0609277e40189df0f7e1eac19182ab154e207c3808a510fca28cc07a8d0c93bf200c553881f03b61efc60a8c871bb221443f282c313bd3056553881f03b637e43f283111bee233432e8c15116137e6553881f03b60bfc4288311119a23b40808dfc9bef0c4435088cc954f2a9c4018311119a32ae6678838954f1efc5538cab111237e40464cab995637dc4014cab8f7e0aec5538dfb0fca0c4465588cd1bfb24cc4584dfb860637626fcc30309ea37e460d8df79bee20e26fcc7bf154e0aec3a888030622233441c85c71b261a7c058864d10552b5e33c833715ad37de15d87bf1be233dc2e485c102ce295a553c6d1119a1efc18888031072227c6fb8aa70f1137de41c831110061efc0b28cf698ef107c051858b0c5a31dc6c94df5862223326f9c67b190a29426f8c75119ee09340bd82669bdf10d424184569a7702d469d469d8d861a72344c68909561a620c2c3170309306e05180ab036907c61c08a490e9607c460d4ded824205226f5c5c314ad37a633c86ba9bcf0aac1a54de586d21b7a50ec5ad1439378e4668ddb862206ac401420585fa08144974c8b88d611a408f8c8a9a2f018c28180bd0451303e6078534972b160c33381f506fa2e546d18a230a92135432085190a2e345c176827d024e376a6f0c0fd14e21a5c541423f80f6162411f449b89361912698c57301fa29c40ef81d71b2a0d9c5798d309bbf161c1ac89da9bbb0a5c14c86fa826310f409884789bb7280448986f708061b7403083989bb30d2c0d686829baf19146608bb9885e10b457b8c93177135d60b3817f1aea020c562493d8d8e0c94350864d0c8e24ec675893d0d792ef617682e9030e04aa11bc237074928163238a0482a3054406b8bbc955f0dc41b68aae9bab0b0c4134d0387a2007c00a801d06ae0d6c229421d843a340a617c66d185d17862f081f30a91) (ReplayFast.packedGroup 6 0x9e41c680a70f461eb43df83810e9e1d3438d81170bee1f0c1cf81ff036e15cc59a852e873f1d343a7827909b61e8c3d68047196607b437386e900ba244208bc67700aa2d3c1cf83a1153903561c684db024a134c5f18dbf08d60c5c18c86430c760bb45d585410bb21efc5248b4f196616243ca40a7814e039423384db00321cd46b5800f002e045c29d80d517861eda06ac67901a914ee23384db0cd2006439a8d6b001e005c3dd87cb12161edc06a86470a75029e2338019001e005c3dd805700a6029c3ce40d580ae00640078053002e243c23c87a1084a296a053c0190e6a35ac26d812508ce19a400780170f760b0c61682ed04f2242c05380ad03f2373c06a842f0d0e062c27e46878f46011c18e87370292053401286de81ab136c09282c305da07e4616827908d6135426680d5015303e45e540a78032003c00b87bb0e6a35ac233890b0f0a136c3348c2d024a0b0c1768279062a027c05480a7108624843d180470cee21442fb87c310de18ec23584cb09aa133435e86c70f8e1a1c577850290df006400780170f761cd46b5846712161e1422f809f0152029c421892109b630b418a88510bee1f0c33b886f09e21af436387c70b6a1a62437c019001e005c68e84370f8e0c443c38ceb0c9a115a428c67700ae01544b2855a9087006439a8d6b08ce20e607e89d888cf136c33480190e6a35ac00780170f76119c3db885101ca20e444e88430ca2115c437489d8f6e30b426d48438032003c00b87bb0e6a35ac26d866908ce1edc41c885101ca210c49b886f81fa1e82421c4db0cd2006439a8d6b08ce029c00780170f761edc41c885101ca049404f81b5029a029c27883150f6e006400780170f76136c42187c7127a1a843e586d109a636fc18c83170f8630cc6178bfd1491210e05480a7013e015c02a8019001e005c25a892112ca115c32c8425061211ac27b84d30f0a1c3436087c31b0e17642ab855d0b6a185241cc4db0cd2214407281250152029c04f87a30f5a011c00c800f002e193407e89210cba11543e3835f058630b407a80f901d212e42558b9305da0c543c3877b19d60c2412883d106da1ea42bb82030a5a06dc2d988428e1b1b2c35e446780ae014c23386470c9611e2233c05700a611d42658019001e005c3dd853b0f4212d43e38839128619e435089890da21f0c233870c8a77015c02984750996136c4878bf30cfa19e41af80ad0f9626242338a21130e1ac431887c705d218e4352853b0b5a14b2428cbc309b520e6053805700a6194450a87dc903f15741af83770a5a162428880ac8e6b006400b800f0e6a1e843dd8839103e04043c648398032005c00787350f421eec25b878c903f015c02989d90f3b299c27e47358032003c00b87350f1b069c3c3473586221f1c32e870f01ca309c1a386a08e1f136c02a80510032003c00b88ed03a21dec4f689250f2919860d8878c89b71e7426d805300aa0b3418f82fa89b71e7418f86470032003c00b84db0cc21e1c18888f30f8d19860d584db8f3a29e426d82ff0f19136e3ce86810f6e014c02a80a7013e02a44cb87cb0032003c00b87bb09a619fc05686610ca2191c16687a30f5a011c39a870f0f8e1a145d08ca119de23e449085e50f0e1dec53b8ceb07a2114c1e9836d06be1ea46d484db0a222a0466081d717711c3e00c800f002e1eec3ce8a790cfe02b432382fd0f2a15bc38787bd0f851cd60a1879d0d02006400780170f7629e439a84930f3a1a043db805300aa265c3e584d30cfe02b400c800f002e0bf43ca856f0e1e1f0c3f287c711f21e1c4d5877b16d625ba3f2c6470f7b1b44350470f8f3a1a043db805300aa265c3e584d30cfe02b433087a3008e30bc61889950e1e048c13c868b0d1a2bbc2804735859a050c02a8053063e350c248470f80ae01540298b2d0d621ab43df83150bb219fc2ad865705f51c3633e8679015a1c3c3e540d580a6015400c800f002e1e144cb879d0f46011c18e87370e6a1b7c38680e9023a0352146c6d30d4501be0378cd4815b0a3405681b111851c7e35d86bd0e3e28ac184830d05aa245a38fc01b05a6245c185428d851a3414458428d851a3434466459f81fa0d8c6bb8cf4851b23ac65580ad11861f9436980fd051a02d444e886f0f7a232c46b86a30b5a2a0c62b81db03be075c1b38525103e20e417e8d89079221443238a570586125c3af88cf098e197c4f88af3164a17746d382498d5e09cc2cf871f0491131e22086450d16131c474817313a523ae05688c30da61a8c2e188388cbf27ac2278d8515e6077c475428d815a230c6f18d890fca341445880fd051a207c0ed8c410cbe363e2bc88ef1505362605688f3118534360568ddb11850a361468d05815a230c68289331bc534160568d0511850a3605688c3051a34163698de2851b0a344584c418fca03f405688c3016a1b4c36a86cd119a232c46b88cf0b6a37844ce868518ae0b5c29284410c890a3614682ad10710a363f280fd015a230c3df8c4106960b7439981d108ba0a3402c823898830b0c643885097d704dc4a08a5093bf19ec19586c70d79200e4bc8a50889b0c1408ac31f1451043620782990c3502b6056810d119a045447d88b0815b0454458810d119a19744ef88d7015a11345f58534889b0b6c620410d98820b6c4ef88d7119631042da8689089a))) (q (q (ReplayFast.packedGroup 6 0x33a44d587ad11a2277c2518af48e67003c39947ad801e20ec4bc83110ea220123d4c3030fce03dc4ec47a59ae21fc23d1c04b1321157e2af87f08f43135c27e479d890211ca3ccc8a708f11e562fd832d0d7d14de29b8c768b5314dc2d442e78a6e361a056c2e701591e3629b8dc48ebf36ac056423f847e02b239acddf01591c464ed80ac8e1f14dc5b841c78a6e071a17cc2f901590d661ac80ac8d3b2bb40564691925202b2343c537138919fe51c80ac8cfb258c0564677959a02b2330c9f701590dbe1b780ac8c9f14dc5b0462194ba02b2305c64f015905060a080ac8c0f25f40564605944e02b22acc5590159180e62380ac8bff2ab405645fd987a02b2107c20f015917e64fa80ac833f067c05645f78e2202b22f8c879015916465d380ac8b1f2e7c056458d971a02b22c4ca250159161e54f80ac8b0b292c056455b92a602b2108c2110159082e10580ac8a9f153c056454b8a9602b2103c20701590e161c280ac8aaf17e405645558c0602b22a9c5fd015915462f880ac8a9b17fc056451d8a3a02b2106c20d015914f633b80ac8a7719f4056451f8b0e02b228dc5890159136e29b8590895f19fc05644718b0a02b2233c5370f49114629b8606842f14dc10b43d18ab602b21cfc55501590e2e2a980ac8713155c056434d8aa202b2170c5370c090a3629b88d684d317dc05642658a9a02b206ac5370a3d027e28d80ac80af14dc1c540558a6e182a029c5370b1d014629b858c808f14dc1c4401991c602b200bc3251bd1003e26d86690586014c27a809f00aa01443d187ad008e0064007801704ca1e1c02b831111da1f1c3bd81d10da60f2404481df13da075c134879507a20354156823d092e35ac146855d0d42333c2d686470cba1f0c3d08cf318ae1ea41b385250b1202b43af86350f96131c52d42658356014a053c4af1b09015e07a866080a7006400b800f00ae1e843dd826500a6029c10a87b7091227443d44265801e005c00c8787034e014a118c33f0611045e11180b90449035602a80511249015e02b87c70cba029c02984830f6e123c3d48019001e005c3dd81a70f0e1c3c6978c3f09a6102c4cd405780a60064007801706221e32029c4db058603543db84db0cd200646b580a7001e005c3dd81170f4212541c680fd08ba0524476811d004e08c41708053096a0992029c4cb01fa136c02b80510f461eb4029850314b6113c20080bb084a18fc1af897d075202b42ae8d690d560b942a2426589b603f44768149023a0992170cc2109fa099625b87a3008e0912118c4db08ba03f44768027029204743d180470462132c61989ed1b3508c63db8019001e005c3c2867900ae014c6cc823108fa30143e342318032003c00b8a150f0905f633c86c71271045e06a87b7014e12043d484350032003c00b87bb022e21f42d682650f86171c3cc4117822e003c00b80190f761f1c188878701aa1edc05384810f5210d426d86690ef608c42d68689073e05f413287c30b920f4411784cb09fa037c34a834c84cb015c0298bfd099611f433e8679015a301c3e5417d8f521edc21a8019001e005c3dd805700a6170412887c304c209945fe84cb1b3211f4507865302fa359a118c019001e005c3dd84db0cd203543db80a709021ea417084b909561a5434b834d04620e7e3d48295055a0ad451b8a2f0f850d3604f84810f52136c02b80550f461eb4023822f099611c427487fb0a021f2c675840d14423284677865706321764489855b0bca02b2170c4fd13ae132c3e1822f056a08c64db826304a20f4208bc0191ad603543db80a709021ea426d8c69001e005c3dd81d111da039407482310f8e045c0e884db11da039406a87b7014e120450783e905c1045e3d6804700a6366426584fd01be15dc2558697022d0b8626d80191ad6074447680e5001e005c07a878702fe03543db80a70902283c1af84db03a2005c00c800f0ef623b407287a9086a07941bb857712461acc49585310f7e2af4287867d060e196a118c019001e19745088377160e079a0f8c069152d045e5c9852e81ab136c00c8d6b024a1ebc00c84db1ad604940a6801909b635ac6168019001e005c3dd84db0cd235ac09280a708be124c248811708d6133426a84cb11c203543c2843f071a1e8c023831504621efc1c086770e961d3436087410bb217dc3e182e10f2a32cc02e81f085c30e3402b80550f461eb42c485570a1e15cc59a853b0a5a18541ea836a8463006400780170f76136c3348d6b024a029c22f84930922045c23584d50996238406a87850f461eb41a682310a76281c3ca8511062a0e3426d87ad04f20b842a089010c8a02e405d85030c321f0c2c5839f06be114429685ad0d221a743e3439f80ae01441d4839f0c8e36721cfc6bd0c421b021a6c4db0cd214f4503411789b619a400c800f002e1eec06a8785024a109432189e705da0c541a684cb09aa11841cf8149029a009405c80bb0a06045c05681f91b5218fc21287ad008e2fa42ec86c10c8e116c1af898b0a5a0f7c57b4117814e045c2ec85f719a21f0a1cfc7ad04f2011c52c434d89b619a432189e7024a0bb413c842d085e18fc2128019001e005c3dd80d50f0a0e34237839f03ea07e469e8467069a14ec07c814a8a77136c012802711d9119e3d1804716b224440128d2a87432ae4017852c873f) (ReplayFast.packedGroup 6 0x324421183e5138d152e29d851b0a96125423a81950fb90e5e45787e301fa23b40e882c3103a2d0c5a887b910d62264187823d072e146c443872119e90e5e45787e305861ee443588990e42177c2ae82c3016a1ee443588990c2e185405e851119ce237c17ccd69063223920acc8c716861b1c5a888af02b20a0c4278d5f061e0be403b80710d060d04184889d049a20da187c2ad106d0a0e4018836826704cc1784159915e0564141884f047e20dc187807106830b4c455430f855a0be6181830f04710a0e18182cf05a2083417c87bb00e208e40f1883682b3056411fc20b113905662b98303115e0a0c427830f047e221c41b82ad0472054c1b183030472016403b83970d060dec18581a702b22624400847513f622e2187c1d111da0a2608081a710010a0e181825f895e322212cc335038d073e10580b0839b2e740818b92839700fc08941c5990e031e1418191018e02c2071c1f5058602d41768a55030e26bc505827301721bc206ac8c303462172056c2d304a6073a010c25f015a096446885a5077e173c2e683c301c600842e980d481c7006c127889f033103564678a60815b097c12c85a5077e25a446987c70caa143c32e86630d421efc1df85ad038a008406a80cb03960c3c4d5830b10a60c543e588bd01c61f9c05689491116278c29682890cc622843e08b65092e2aec46784cb100a03d435888ed036e1a2c64941cb804221a406c87a8838b07140e581cd0a3a0c2455c868306820cfc687823b047201e402847c784be234c12c83bf12d21f1c32e87e70cc60efc450887310560c54341831f0166214c1618c2d015222f46b487c291c312bc17d47c78cba1efc1df85ad0f8e22f44708853063e20aa470c5ad0f960c54415c3bf061620ec6cb8a7d10d11f1e21a87c70cb51f2e33187c110e6134c4cf8129129225ac31881e90c7218ec346868b04f611a41bd8541073e101c3a9855d15a213e23e3c4830a7628141468511178d16961e78d970b491f0e21a853b0cb5169646883bf1ace16941e785d300421f2c0cc45d382ca29821dfc2d305aa008212cc259077e0f3c6cb85d28f7f19745a186a08ba723442e98043007a173c130884914c1174e46885d30f861eb643881a911c1174e0888a60877f096446983bf0f5a174c08887c28ba7174c3dbc87106111eb634187bf035220121dfc65d0d420d0c08a865d0d422d0c184830d0cb20fbc3d68805077e314c3e343bf86121964186865d08b62aac021803d16c617440b5885d04c1096646985a50f6e197435086d310560b3418f89ab04b22d8c55f843715860fbc402892908b617441b8880309261f9c34080f513fa0efa494c31f059a198c01185ad114221cc072810f0fce052408d883b049a35cc058882101660bf4388892f12c20a3455c851103d21a040eb8545117a17a45d942598b4a004c00883c30b962f2412c80ab02de069c1a3892e905720ac1e18d969057169432e8b63086e20ac402811117b2335a415c5a50cba2d8c21b83ef092e214c01185ad11421f0443987c708b617441af8371049a222c4f1852d0c72145444e87e701ea19bc0a4814f023a019431b89ef1af225223e3c8530cde008c2d688a10f8221cc072810f0fce23b45e18767029e075c45e811d0902222c4f180650c6e27bc4a4827b0d5e18e43458c930a591ede3e18751049a20ea2e9c3e70b99141641580b084bf0c940be85050d8e23443db87c70616193432c82d305aa008453085a502222aac5b185d304be335a007c00f17d5200e007880282ab003c0aa4205801e081247fc00f11fd24960078dfa9243003c56b48f9801e37ca475c00f1be1238e0078dba91c3003c6de48d7801e35d2467c00f19ed23360078aae9197003c68a48c3801e3762458c00f18a9229e0078c6c90bf003c42f4285801e0a1217cc00f05f122760078a508cef003c33b42a5801e0a92046c00f0119182e007860a9137003c44d4701801e1c0244bc00f112d220600788808ea3003c3a845f7801e17da43cc00f176917c600785f08553003c1544869801e21a2437c00f15892176007885c86af003c1ab435d801e0d721e5c00f07952146007894c879b003c1e6435b801e0d6a424c00f10910f0600783c09087003c5634817801e205a19dc00f06750cde00783368f57003c3d547fb801e269a381c00f0e050cce00783328d07003c34140b1801e02c23e3c7c302c61f1a3e5c89f10751f1e00781a9016209342e747c3900a1efe18888d08f6f1b1c468832519f20c3432686530cb20b4c16a80210f6e1b042d08a610f5b059c3d647b799f20b541698021064a0c340cd8917022221c401bc00f0222010c01b85cf10ba297a282c17d064a29bc2828cf9061a1934329865905a60b5435e8021122e128c3d6c1110f532aac5b14505864a141435f86bd05ce14f2282c32502fa1ea453784a316c60f9c2828acb08aa05e448b45058a0a05f43d484a309961a9c4628d5d002e0a2c3d68db70b9d1eb60078b6511a21d4447c88048f53003c192891d06161aec32682d30d4228ac4688cf714c105f645985ad02fa20143d488d10356231425a8a910c76069c52d87e68f5320ec0078b6502ce33da0bec3250f5a214c0b881010622234441d86c702fa22f44f6882114261ea425b86a1118a319c399417d8d8e0c9433c817d0e3e13a45b247ad859a)) (q (ReplayFast.packedGroup 6 0xa2236bc6cb0f291436247895689eb13d436b449589ea1252248c4f5092106d627a81b4892713d4249442389ea108a279c4f509e513c627a84f082af14340ab41af835e055a0d9c1b302ad06960d2815689c313840ab447f88fe055a285c50b02ad121e2438156890b12140ab44218842055a20ec41d02ad106e20d81568a1314240ab45078a0e055a273c4e702ad138e271815689cb13940ab4417882e055a209c41302ad1b2636481568dab1b540ab448d891a055a367c6cf02ad1b1636281568d9b1b340ab41ab8356055a369c6d302ad122e2458156803f06ac36587510f2a321432981a90e0617ec00b8d5c803b23cc0ab4015803e007400a87648e031ccc3804801847e0f1a3f1c6d105762492399c6d30e6620bc63386a08fb715cc30a47b78a760e141c4467d9b06225217bc2f70afa2ddc2d6867d0fb6224233ec3f307e22a3217bcb4902ae1edc40a838d0c12228428f82f7115209a436488e70cfa0e1c1cf820b033e02c23eec0b516750bde45080b516760fcc1f88577072a0d8c44882f7105d1f6e2da887d11491f2e2bb8a8c8f8f12d45bf47b787e20fcc3db87db169206c60d881568f6f160c5c146098a2202d42b086088e032d240ab46f185760f1a304c3f307ee150a2f8c06d1221178e43e8b070c11100e20184b90a0507965ac8c7e82af055c41b81e5118a0ad418885e2871f0e3c49143a983b6248a1c7c9ad071e2c2a1a0c6471831079630686f10be220dc0ab868f0622200444f8d59075200dc1a081e50e021ea201bc37703421d444758037049a1eda3ddc2c303b602d462c8afd0dba0a645af8adc8f73212413047a983421d4442e8cec8e0320dc04387008de320dc378880106ee069c2f8881d0f5223142bf8837115e1f8c07e8cdd11d51ea641b86f1056a178e2f188008e0320dc44f808300fe1eec3418bd68b9f1b2c2e746f18622055a358c89d041226f44a0469d9b26352c34e465f990a248231bc18f146517c60ab85f11551180629d838517f517c641b889f0ea2233c0b2817b12ea1eea2f1c83711d6233c2e485c11341174e2c58c6e8b9f0d2c0d683368b9b29b408a45a5835a17c21f2c2cd19910f1e1818a1a875320040d4868286ef21740b188ce861f0f940d187aa85f328ac1e84289870a04c2124c2690d710726240855a82af055c41b415985fa321c4d582a70e01055e463815904920bdc144881d147e197435285cb039210dc0ab81e303c21eec4818109091e32a20abc2f70cba1a942e585ad0512207418182ad02ae0be401e82a111390be640f810706ed055e21b865d134a114c0848157021e123c12182390f760144103424982b2231c17b8289103a231432e87e30d422d44124880105f2213c17e82cd063e26ac3888d5f125d0be63f180f505ee231432e80b50f7221ac44c82c3061e159c2ef88ed0d4a16b40ef82830c2e185405e82f8861f0b0c3f180f50cba02d43dc886b113215cc47681df03ae1a942d68283029e37b461d89ef0dce31d41764283862e178c50f89488493231c0ac82f7118a0c3c51f8289103a0ab44ee81c910fa16b42b982490a5a0d7c14189a4859f14741674249918e056417b8289103a144412442cf895e0b3c32d435981ca2692187c159118e0bdc144881d118a19740e881e303c21eec2b98439061e20046ac845b06be248c124430f81ea302217bc65d19010a26462887d0afe16b42e185cb0392076c6098bc506be19041e389a48493231c43e865d0c0a2c1c2e18d5904910a0e44f8d588493235c0e441598492207414188af01fa05644638289118a15fc66e86a28493231c144824880330834257835900320bdc02c8b1a84930a0c0ac88af118e2314187884f04920c941d44249909e23243dc886b1132169452d863f01fa27c457988ed058602d42b9872103ae197c61c85dd04922c922d2c0fd11da0b0c05a87b910d62264351857319ce075c6ca883706ce14942e185cb098e125c0e443a9875222e435086471af90ea607e88ed03a208640a186791bd21af427784e911360ea43008c1b0392277441b43a9858603f43dc886b11321c844768ce708ba052454581d7024a047445c86dd12421bbc6c6430f918a0a0c457814302b20ea4195830f0b490ea61d488c88b4b0bf41a5428185021c02141c1590fc60a0c40e858f924a152e0d1889a87cb0d2c193889c8513333c41b428383b61f8c14188ae82b3056445783e50fc6076c141c28305121f8a141c8ed0506213a1f2c159115e03f44f688af118e2d440ac8b43109e0f940ed85df01fa15fc05a87b911320b7431e8641153215145ac827915fe26a21f2c2cd063e03f41f281e913fa23821f2c0fd072e076c2bf80b504460b7408b8225052e18f416282c700ba2b4c5ac81890d610e5e07e814882b3231c5a18b51115e20740ac8397109e0ea63f180fd029202d408d82fd063e0b344b082f10e221a040f485670bbe30c453488b8872f20740ac87e3115e0e5c02c845c872f20740ac87e3016a0b0c16f88c716862d441cb81e905d20bb418a811b024a22e41d485670bbe119c61885490612132c1bd865316610ea60ac87e3058602d445781e905da049445c811d02360ba44638b430d8e2d443dc886b1132152c1d4872115150ea607e88ed03a20b0c5a186d10f7221ac44c88870b1e15cc6738d950c6e0d7c41b80b30752) (ReplayFast.packedGroup 6 0x101c2698669122615be0fa856f0a7e2484171c64305c611aa490c92105d914fe269863f0a7e11a2490cce51869244e4898427080e134c33486b514ea0b8c172853f0ac230d229fc6390a7e2eaa489c40709a6244c617856705ca30c2489c9131032208432e87bc9227244c32e87df0fc622ca489c91312371ef43f349138fc6237645987fb80421a92203c4d30cd225ac3468c9d08be2c84318868b11ba04a44c382e904f618ec2348541080e140211fc5d9073d016e26986690f1e1fcc2c187fb047e25ac46e8631130e1a343458129024e0ba413d81ed00ce101c27c839b07b61d8c3c48753005e016a11fc7f30b06134c3348319062e08fc23586430c7610bc21682ed1756019c48988f3019d244e3f980670f1e0fc437087251226102c6268c0d07b60e6a489c29d16d908fe18b83190f1e1fcc3fd858309a6049409382e305ca1f3448083f1013a0ee45fe80df0e4a1e043b18bab047e17ac31f859d170e018436f8ce3037908fe4b583191756198c2698cef0f1e0e3422f838704de11a423582e5047e1fb42c1890107e214043928391170d240626988f3176d08fe40285d90a3e08fc1cf48f389a62dd2454c2fd0da622a40d2889b069523a617e82bb11521b541a548e78d0a288435782eb0bba06242528ae091c712943ba44e789ce1bb2463c6d512351eb617e820d04bd1c8e1888037907e00dc40442a583b203e4476424b9762354c174811d03da1b720ddcdc7054a16ec1de83e30f121c8c3d681bb03da092c13b82e88f5b1b7c3ad81d505922992152cdc716b61a6431c852d16ae0d9c3c441778036004401b8809063e29dc0bb8647123a21a465f8b07118d05de18f8a7705aa006c008817711aa26ac4bc886902d203740588cbf10ba0bd404085cb05fa318c135417794c600de44f8037078a0f3c0bb878504a2020c3dc88e30b82234c2e188d5119600fc3d688b7034e06ac47387ea806f08141bb889f034e233c0d5818f11d61d440bd87eb02ca059c12683210f0a32fc15285cb11a6235401b88b711cf12d407e85b5148107760ee8af891cb018c6e948c98da22c0c41f48c786222352462c31f1356069c49748c38d02205c51e888087c3226c15c81630e050ebe2c5841b075d0eae1d683e10755016e14c805b045115b62b68bdc8a6f1a0c18442bd857a14da45cc58b130922be059866a87f3134c1fc48ab83ea2792454c1b3102d0d361c3834c914b0ac44dd48a1890a055a44cc1a5036602c244ac5b50d3218e45e247698992139c3b448378b1620da448c67909ca1af2444c079047921fe60f86c090d706cc341484f8382232a424c4a309e51e5636a81b3034a1e52124c53d04911e7629d84350f39211e1b5874307c520c6247850d12061eca417cbaf00d91d063a0836a9057170c6a7435986be0d62236c37d0816300c236846f00be10bc26a86df0771005600a8d6e8f7700543dd41cd802a0732071c01501c5131e00a84c6903b005444447fb802a2e523eec01517711f6e00a8ddc8f97005459a47c7802a375a3dac0151a61111600a84448f1300544744203802a080a335c0150cd5019e00a80668ec700545f7475b802a2e4a3aac01513951cf600a89a8816f005405b4635802a18d2390c0150e411c0600a88e48dff005462746fb802a324a37bc015161d1bd600a8bf08dc3005437046eb802a2bda373c01514b11b9600a8bd48db7005437f467d802a2da2312c01515b9182600a8b5e8bf3005448944c5802a13122c2c015166d0ef600a83bc89cf005436d44a5802a1b92250c0150ec5105600a875a87ef005437543f5802a1bea1f9c0150ded027600a809c87e3005437a43e3802a1d521dcc0150dcd0ede00a898c876300544f74375802a240219dc6d30d450bde0b88112818b16b4603409b8942196a04cc4a50cb5024e00a87730ee21d343b1837f1ac100563048701114a0fdc273889107e60fc400a87cb10fd005600a84e711221c0445287c708350056049801505ee1f6c43f40158132024c2c284e7112218cc3318015115221fc134857706c6354429640939692024c04cc471105d024e273889107ea0fcc049837518ca1e24273889107ea0fcc1d683850cf9024e2c284e711221c0445283e70c4a18bc134855711521a1439e881d10fe12143fd8156802b11c42c283b9076e0ec404d80990126198c333866911521ed44238269070a17e441885fd002a0cec20a80c507c51f6e5a4841b08e2139c44883f517ea0e961c284850749161638080b516921b3444a43f787ee2282273cb4909ce161445486c9109d0fde1fb83f10b6a1f6a2c2c7010fb9139e435884911420bdc43f841b0c1220ac44c88a909ce1eac2c248998e022cea415c3b9076e0ec404d80990126198c333882b115121ae427886b105e106c0ab4895967622a2443c435177521ae245882e909f2284424c8490ae62dda424c7010b6a22923cec3850f3920de20d862e905f0bdc43f482b89ca1ed240ec3f307e21f2a40ac157032a06cc3cac0b10f56155c3164789890a19f23b2cb770f1119d633a8db28033147c00c466b8ce635a21fcc66b07f11cce33a8db088870bdc221457b866a36022b8c2f70af507c62b881f0830b19bc0c241838cde060a358c3030d610c3e17f830e8de319c413745e18ad61782336c66d1b7d18de2c586f08327064c31b42898912))))) (q (q (q (ReplayFast.packedGroup 6 0x78441a466d83621eb418083f88cb716640d887ad0a96014447c81e3107e1eb42a581e3008e312418083f9106916662cc88828c3b04bc11545998a96166432386510c3a055422b461d807e04243bb81e1105917d63f1888c8b33152c1168301191108ae4a0889c80ef152c180822b00ee205c178456f89a630c22a5c54b0d611506104889c8a7f22f463e88c08a7314e463e88bc8a73134c61888b3042a2012235c88b18fa223a216c7910eee0fe43c244118cb61b0421b84f0821f22d408787f4880f273c44543b5892e1e221adc43906b50e7e6cb86a2840f147410387b6872f1edc31081e90723046c6ab42ab89160fa2113c05b035506e602d80670f9a049466c8d57062a0c640f482ab0ffa052407280e901f20e5c3f6814d00b206e436a82bb03660d2c0d280b10fde319c126830d052617d4113861d046a098a113c24d047a25440f1878710d2038455e89448373019c3e68125029a336418c878f062e052407480f907220e5c3f68d570fe619a44028573037202e405d80650c321fdc2ec86ab0bbe146c11341b987720fc436f872b037214bc2da8312873b102420a43978f9a355c3f98cb30dc10e4603387cd024a0b8e16d8148855704941cb42218d162e8a0ecc65d0039019e0d8805b8cd20b7c269840706320c5c03082c3152a2de401a8391062213f425c84ab0a02019c0d3880503b221b402d41d987220c442038035034e19a426982c300c22a546508319062e0b7c5bc84fd097212ac3f7889d049a140403388050556176418a83b50b0d016e33484d3072232842ec831105be0b0c5bc8061152a101c02d87ed05c61fdc0ec8c3311e611c4113822087230184203803505be0b0c3348b79152a0c5c18c84d3034e227427e80df0a02201c256829d03a2019c46882ab0722076429f88230606174c446837d1b460b94336439191a207441c881db10450e4615583030a3e082c11d406789a6103c03387631755017e01a806100be22d410a81a7100d046608c838117561d2c34584a082331aa4322853f0b31017e1888035121612d40d387fc806b0b7c161866916f2018454a8407062e0c6426987251942176401a805f0fbe049469e85391aae11ac237809d0ade242c0f4863f085a0dec2a087190f02086425c839f03fe30340db892880bf2e8439240358e4a0c4433484d31942117c02f875d0f9a00d41c68493196210440d48390806b1c9433484d319420ed433484d300be1d743ec84070586018454a82df16f21c94650831105c61f340598391073a0c5453f811900690e761bd8c1707390e4647f87d0806b140420087d1113e1f5c01a80830f510b8e18b831909a60b8c51180df0721046620386f105ca1d7433483170632157428d84710f9e1f9c48081188de31d7433484d30e4a32842ec82c300c22a546ab846b08de07a4216837b0a820e7c37883810fb213f43a6847109720f8c2ee87e68de319a426987251942355c237854106f611ac21281e900be176422f838d0de11d7602f866909a61c9465085d9080e117c09285391aae11ac237838d06fa07a4212837b0de3124c378405f8e4a0c4433484d319420b7c1618b7900c22a5420380e511da10bc092805f036e355a217c7cd1b82338202fc4d308d610bc69e85390296182402f86dc8e4b0b7c161866916f2018420383170632134c22f87e9024a204469e8d5708d611bc45a809d03d2109431d837b0e322eac2ec85390a820e3424986f101ca23b410e814a8de3115c4b2864707a116662cc83810ddb1d341f1453989a6049469e846f05c7134c17183170632292429f85390a82248202dc05b0fd915be40c8d090fbd104633484d3080e0b8c22f8b210d520c5c48584ab0972115c21286f11a9219121dac66909a6101c171853f0ac22484172854108dd0e4626983f1181a1d7420841d9880e134c334856e80c3134c49b806103b20e443768821076a0a740d387ec8ddb24dc0ec839109a613f43f181a7100a12dc459862b8cba1fea1c8c3910fcd07663348913080e0c5c18c84d303b10ed64788c8118ce22721c8cccf0fa1036e06d8ac8853b34bc47640618af20182113c1e905ca2f7c1cf40618cd2244c20383170632134c03081d98232049e20785008233134c586845f164232c4524873314460464033c0df1819018603084d30cd22c3422f8b21126e244c203806712020b940f6846b08de10bc093874b194a0e02093c1d90db9019e2698b0d08be2c8418b831907e21c94033812708d611a4172829d0722089a093c3b9085e338a033c319062e0fc439286ed149219b4172829d0c55018633484d3080e0b8c5868913062e0c64114860907e202743ae878100ce0bb4112812700c21ccc31d8bab0bd60ed4208c4110a0101862698b0d013a1e0422f8b2100c21b744a184690c7618fc5d581bd0b3a17aa4a1c4d307230e442804067880e0c5c18c84d30cd22c34114845f1642244c172846b08de10bc0338a488453134c4798b3880cf101c18b831900ce08a4479893d87e234b249bc4070632134c22f8669024a2c84171846b1a7a0bb42178937054a1b8249bc4d3024a19a4237837b080e0b8c17681e9122611ac31d8bab0bb20e7c18b8319161a34f404e87810e32292431f81ff036e2ff4494c55d0bd6165c2974913880e134c3348913024a0b8c235846f05da18ec2a08baa9227) (q (ReplayFast.packedGroup 6 0x6c41389730a5623b225fc6090c490fe600d89ed104d0cae414847907c61e5c20e42f18b3e20b2063c6ad0d5e0c6426e401b90521e5c00d80c705fa0bfc40587d101fa0bc4195883d014e0fe420e847907c616c441d86d511e22a2223cc4bf168d107634b8d2687f3006c06382ff0fa203f4195883d05fa202c1788c5b096a1b5441d857f16b90cae063801b05fa202c17f82f10fa203f4368883b0afe2d7406382fd10160bc4368883b0afe006c17f87d101fa1b4c59388290f2e2e2c3e58ac10e410bc600d80c705fe1f4407e82fd1016076c2bc8a8314e216b434b86a310790af618887ef18b612d40d542878b062d52140c479087613ca137c2bd1075071636a82810695031e18f81c50036070c3f78311107a031c32386810d4220d410a86d2818f0a1441f82d100362a1417982f5106a046c0638a7b0da5031e063834a838b070c0e2826f06950a060d287aa84df26ac1408114838b006c3f78311107a1b4c10a88350d020b34644813b0b99070e08a82cd0ea20a1c462401b863e20cc0e1801b083a20f200dc1c310760cac41f80b5038a09bc007892b05fa1cd4178882d098a20d41be83f9161207a400d44c58d02187a178c92b107616b42c5837906221fbc1788bed10690de636a883685e316b43428bab09a61764595862884df0714195883f0d0a070c41988290f2e202c2bc88f10b7616cc18887ef158609bc25782f1105a06ac34b834d106a2eac1148b990f421d821a6c43509020de2178c5b30b7602d416f88290f2e06ac34b82f1106a1e8412d87d100d2351468b822504e22c0439e8a2085e31a145d58d0b04522e643d0873c84df02d419581c3107e071447882cd0f2e202c18887ef0b6615e4342851112460d3441682f1198220d44f281ef0f8e1f74163826f09b21bea1a6c5110b6616ec2bc832b107e02d44148797071a1a5c0d5890b106a096c3e88d170f421d842f486da85e3096c34087d100d22c8c11241c5838a15e42b085aa838b0cac41f8685038602d43cb83110fde1a640e282f10bca0d343408835157214440ef81d705ae14b432283db0dd50d364498b1d10150bc618887ef059a02d455c88f105fa083446241c5865620fc3428699016a0c4441487970f5a202c47881c516b631e429786ad0c82144c24c82dd098a10545d5885b0cb620d20e2c80b107620a43cb88f116b631e42978b990c82144c2f5875305ba1e0c344885b0daa0c3c3e841c3865620fc05a883305be1e5c30682f1107a15cc2da899d059a19b425787ad101623c45e28c1308f631e4287864106be176416e80e508aa0d3427a861d0fa2070c66f81c505e50d36245847f0b260d32336c68505be1e5c64785df165a062c55186170c2a09cc2bac0bd0e0111ee34280b515450bc6419832b107e0bc4478847b0ae6197416689ab06121a942d68ce9157214bc5e4850f05e60bec3e182ff18d511ee419865d095e282455c42f18ae602d417e847b095e1a042ef8835041a0bc408d8c2f09a622a223dc2fd059a1c446af82f2865720cc195867b1126293c2a087ee865715d44198a4f107a0cac5758ac314990cae23d867b11e20f3c41d880b0afe0cac52385b50622304c44a867f0aa61fbc1ed86cd0d8225b430e84f10cb7096c3e845758cf620cc527883d0aea187e4498a4c8aeb20cc527883d08f620ec166857507a60f1433d832b12962f2417981c30c3b202c3cb88f1045716d411545ab8f5a202a2bac5750b0320f40d58a4c8aeb1b34499447b88f620ca2a5c6d711311506188883c88f711ec41e801f803e293223dc65d128d08360f48ab3041910ce23f8bf2885b1ef441d41fd86fe150c2a3827b03f9107649986d11075104e28d8206879b0d9c1ce43c183621f421bcc3850ab60b84482432988ae115421c884f06110c062b5847a85c30674279422b98b215d410d8bc50a6a2d6c36c86410151086e2da858118b22d6c6098b290d121bea0f3c21b0c2d070e17f87d08383034c092843283232dd4380413f8cb2194421c8435027e0bd20aac34b09ea22620a9c5950f1101f61668d8b1911006e17e82f1027e06cc0c880110036079c11c88a700f9010e0218c9e826f027c2d5413387ce1a92097c335059a0c24185891705ce2ada03bc071192d003e007815300ed003e0078301038204dc0d8822b025e046c2a087ad0a960744099863711f210b40f18329106904ce0aa81ad0602069c2a5822b025e070446581b10f5a015c2a081331136090402883a708460f0c0b782cd0e0507060d881550f5a015c2a083010266226c1208137087e152c00981c103860f042c5889d035a0c9c64d829305c20f141bc8423074d0f062a581c10a820c04099889b04821eb402883c10c3e22741a18292878315041808133113609043d6830f00a10ca65888a7b111d04de09b893f113904ce1948132826f1eb42a58301045a04dc007858b00ae14342cc848f189618741d383cd035a205c21183c1140a26e21e6c7ad001e015c24783a70602312c20e8413102e28144dc82f3079a0f2c3268d028c3b0c04625854b119621e40e081ad102e0c222ccc803106514360f1850d106504de3d683010b321874028822b11f204dc45b88ad07f206c230ec54b045a0c0430e865b0cda1aa41f287848d531eb42a581e100a223e441f466d8cb618743d68047189216642a5866d0f22) (ReplayFast.packedGroup 6 0x1a8441e407580ea20fc363883d149a031c03a883f0d8e20f402f8833086a1b2c41d86790036209c4148797034e1f4419280ad14fe0c2c3cc890d06f60e1449885670a222c2c64185b50996237c16d86891bda06443544075818e006c353807510761b4441e805f106610d418887ef034e02b4045833f02c2191c185862515e1058621a80ad19d611642eb8aeb14fe0c2412b877a815b193416982d508b21dea045c07510761b4441e805f1066022c18887ef015a0f3c117816719d613ac55a8321116102b603a883b0da220f402f883301160c443f7801b104e05844668aeb17e6115425e864901ca042c476877b03a202b43a8416184aa1d42045c80b107a0c4404587ee80eb01d40b0420798220b2c01282990cfd01d617686a7018e183427a8281040e0c0403a83850a7610f44bd855b05c211ca03ac0c70646081c1c2853b00361dec3cc836f00ea195432c83ad18ba1edc2ff84231afe08c465b4323840e0e1429d8661051201ec181877b11960eac1d68cad08450c061c2801b069a1bc4039832a8503006c4138281032f159c0cb4281818e086422f838d0036209c414879706320c5c14042f9941211e2140c5670bbe0a0460042ed818e117c1c6801b104e20a43cb855d02c2086428d85df0a22237c0cb8c0106320a061bf84790e9a16bc2db87cb17821a3459641978bbe19a454c863d17ee0bac558863082c3183400d88271016065c52a86a70036209c1c2853b018e05841918cd902360a04310419790161a9c063860d0036209c18a8161032e0c2c31282ed08ea0dec18042ed8036209c08d8cda832f006c41386530cb2336c611830082c3031c00d88270a760e140b086570cb20b4c657855b0c4a046c6ab830d03d20be20b0c309061618941d285a707ad031e22f801b104e19a43cb86d30d9a1b5441e883f10761a140cb855d02c214ec1c2851b101616d44ce80c70bb20e5c510831505da0f4428788f10a5d0bb600d88270cd207a4574830905821964176811b0ab50e9629d8473195e19541e88ae906110e5e3cb801b104e19a422f86850b6a267406384cb0d56367c31040c78d5a1abc30b818b09321f6c3ba80c682c3157400d88270bbe0e5c0fa8160872f177c2ae801b104e1e5c2da8c8f06320c5c23c41978eba0e5c369883d0daa20ec366883f0036209c3b083a508ea046c6d7811b0ca6159c2ef801b104e202c647831511fa0c2c0f48197121a226c1e3475d872e1b5441d86cd107e1d743b0c37b18010c0633483008ebb0e5c36983a5120a20cc283c05f10790e9636a883b0d9a20fc369883d0d0a2cba1cbc6d30d9a1b543a983850a7620fc41e86851076006c4138669072e143c32a84730a0e16d45e383a4872f17fc51d83968ea715cc41d4727912206cc19b4725981a1d9427b86148cdb0c64336471d9886249a38cc1ab029203dc3f7471190761b446cb869e8de310d43008d1d069913c6251819b833613c22fbc5610ae617dc41d434d8a760d3225fc6dd097d1b1621a853b14591ac621a847f08ad06be0d783368d53159c48a459b8b362e8a34acaf30dba32d46a388ec8cff0b0c6ab8949030e0fcc1dc871d0dba30e46bd466d8242060c26b818c8cb70dac0168029029d022e0f884c5105a0864478801b104e23b407282c310521e5c0a189bf1066372c41a8481086a11541af836d06e2248c045890d0ab507c610c81a70fa207c40d545838036209c2c181a70fa20a9403488290f2e1b44363883b107e282c0f687ba82c330c426581608c4b066c424461f8b6a102c517861504ea1c0230ec01b1ba90fee3cb88290036209c02f85eb058619a4054857700b61a1439384ab0d2e0fea2f5c0e9186d17466e386990b7610521fdc685133a12e43ad86450a5e0fec37e421b8eb61bfa0f8c01b104e0b0c054883d0aee20a43cb880b11e201a45058c5903e2086c5c281ed0dba1b8441d874b1946089c1c145ab80ca0ec210ec21d08671c5c1dc40358266197435086a50da220ec2e883e7006a1b14219883f0b5620d201ac3e702661f4400d88270b5a15dc1c687970816185430d85d904ea00d421a8aab01ca27b4208cded16e61c0201ac7d10036209c41a8493006a30b45028453107e0c5432a865910fe10422d5c01b104e00d4369432b92f61dea099c32b0266293c41f45758a5a2e5c28885ee826704cc41a801b104e01840ec4227907a006c4138311003e1fbc113883e82670e34099832b865620f2099c4830cba2fcc09988868ab31b242fe44dd84f207fa26cc5570525017e02f81010fde03f4262c1a70fa100ae34a8644804b0094015822485970b2c51a44798c2e15d430a42bd858619a461688e680bf0af42da805e86570c440d387ee80bf16cc02f42f1858619120ddc2cb1549017e17887d100be202c0d8801b104e19a42bc8b8b014e20a43cb84b513e610ac0dd405f898a10fc178801b104e19a4053882908f21e5c1f1832b0e0a20ec3e885ad125613641bc863700be27cc0f4842b17791366053882908f21e5c4168c430aee27e44e6842b0029131626284b5107e20ec178801b104e19a44148797014e11e44b989f313b20f8c1b183690c8610ac41a8705105a1b7c5de801b104e07a40f681f9101609a42ac44c585e20f02195c64305920b2c6f2844a85e316cc05385ad0656202c2da883b125613141bc82f0898b))) (q (q (ReplayFast.packedGroup 6 0x9d430a432b8cca2782154c56b0bbe102c207840503860aa461886310d5a07cc31c863b0d161d8c2a184a105722f3a154c56b0bbe102c207840509a6135c36d851716022f042f04205913e06a43a888cf040a09340b2817b0f72232c4388536833f2a441bb85ad11d50636134819f04920aa42658b2b0c59060e26b83191736060c0c643238b42169c547869e86032cf402d86d285db120437842e98a3a0d72170c673184906fe0df8216857313545fc411989a62eac0e186310c7a18ec08c8468856f105439d831a856b16dc2d7857f081601a41cd852b1a8a33fc5fe42a7895633f43444285897216e2137c40b094217e43a58383073202e413740fb81d6177c0e18d610a862fdc2a4863f0a3209e43d08449088e2bbc07d861507ba1e22140c37d194619c460e812503f207ec236426f8b6a28ba12bc2b50035095615b801a835f06bc35e422f96b21cf20acc303113a0cb4153834a8277177c23c40bf8a220d8c1b38634806b006c0ac86d1001e0bf418f82cd135624bc0f482850f5a0a3445481150b5204ec29f8209006a02fc2828193045e14e42b7862a8277003c17e831f059a26ac497820902b200d405f88810d0204ec15c8a8502de173406088690132078c34d826a845f086405982fd001e0c7c03e81e90f5a1a1c36887eb167a21ec404817701ea1e140b78023055e125c0288c73029e236c1c685db09ce01b2113c59b094106460c885028387133c5f2419189321402099c4a9088d031e223842b08521e2203ac27d1a81017e2b086a30b5a264a01ac2fd0385007e10582388037007c00d822703b220ca00dc075105a04cc00f805f0036209c3cb8227106619745278035107e0f3c336871110fa24cc0638577081616b42c183170c2a186c3558190844f04cc00f8075105a089c41d86d111de0342113c01b104e0b0c03a882d026620a43cb81f18e420342066c6790199054e593878882671f440d3805e81a303f467a40c7803e01d4416801b104e19a43cb865d149e00d441f83cf00b61c4435288350aee183420585ad0b42168c336861d0c2a186c60382e904f614ec0f4838b07a2164c1bd821919461c0200fc83d018e017c03a882d034e1f4406883fb1076007c41f40d180ea20b4063840b0afa20f400d88270586017c0d387d10f2e07c405485b5145e1a2430a823104ea1042063c1ab00bf031c41987ef020201d4416805f107a310c2bb871d08961b4c31f8b14818f1fbc188883d018e01d4416801b104e0b0c0ec842d081630fc16e80d102661f42068c075105a006c4138311107a0764063842d10521e5c4eb876711b631a4256811d006a075c0a940798ee60b0c33488db13ae2ff4256821b09bd01d603c883d01a201d441a801b104e1e5c1618311044e1fbc41d81a70fa2049411780a90b6a1a24122c14904630b6c0748bff0a5e12e43ad422f80ea20d403c82270ea503462c0807980ea20d400d882700f2016c06888330782006c41381250e3101e603c883f0d8e0344419801b104e0b0c03a88350d42191c56f83c080f320fc36380d1106601d441a801b104e0b0c03c8647042a1fbc56f84c482c3133433a40d180ea20d400d88270cba076402d8079942a20fa03ac075090220cc02f883d09121f44242801b104e20a43cb80790fde02b441f86790d8e0c9438f40ad896e03f41618a710cda27b405481d7124e2c9c07583930a0619f436f8529081e0a0c1dc407980ea1204419805f107a12243e8848500f21b1c368883f1076017c3cb88290036209c0b880fd164e19b416189ed015a15cc3908d35062e0c4c23c872f0bba129203cc17100ea1204419805f107a12243e8848500f203442b98365073d034607e801b104e0b0c02f88290f2e26fc69a8b2701a203ac12240d18036209c33482c3137e075c0ef80fd00be20f441487970d4616b462b852508821914350864701161a2c49c883e81171e2406889d280f3006c41380fd00be20f44f68171058620a43cb84cb00f20f0c1e986a30b5a365c2b98ded137e077c0eb8b2718ae13f4220808b02bf1e2420a89d30e26057a045c01b104e19a43cb859b08f209b43a8407982e2017c41e801b104e20a43cb86a300f2128c350864d12be02b203cc01b104e0b0c02f883d10521e5c5758d970b2a1ed420486f680eb022c419850700ea1a8c2d6808b106601d40b087ef045e1f4403c85110ac2006c41386690a5e0744296836906ce08c440580f710521e5c16181d704aa2c5c22487270962131c41f425581ee0e34414879717a218d40f4883b1256053c2c58d3880f308c44058075011608bc00d853b070a146c50b855b0f32243400882d50e0601e449a4231811620cc0b087ef045e1f4407b83f8845f01d42c781610116202c3f7883302020fe20b0c1a70fa205840d5808b106603f400d8827058605c434788290f2e08bc41f831906261cb4395870b05ba2c9c0af89d3187108be18a801b104e01d4045883301fa19a42fb8de90bb21d440a4860305ca2aca0b0c1a70fa2006c413808b106605c434788290f2e02b607e82c30cd20bac16e811d0489022e03a89330116006c0d38075086a02b41178ceb02c20c24185864702c6243423b81ab0ea213cc1458016845f20f418a83250d0620fc342801b104e01d43628a55191e09bc405408b8fde022c063c65d0a81022e3f780750622) (ReplayFast.packedGroup 6 0xaba2a4c57904622d722a1c64d0615150644e81a3049a0c84186854102de0b541844541913a0934190830d08c606c418882570c1a128c0b686d707c210441e587230abe1a1402d87ff06ae1ff454885ad04ce00ec131453f859a1692115c1db045514e669084cf0a6f33bc39e452985760bf400c451d8aa2231a0c4c72311a9047e0c484de81cf047c073814882271c8c46488d4807300e4089451788fe138444386471132241402385888a0f0b0c2af4259859a0c2c6358258837f06fc12044eb83a209aa273c78b0f36003c3c944d5803a2082077c42b01de1122263c369017d031e5948535139a14c42db84450a2a031a262c301169509861f384528037098400d407780ee006a25ec82b0035127e452801a82ef05dc00d40d581aa006a24cc5e3003501be037801a88db181400d446b9006006a0a0c141003511a6348801a88c7319c00d446191ae006a150c2a10035117e669801a88b32c1c00d44519a6e006a225cccb0035111e43a801a87fb0ff400d442d9932006a20acd110035104653e801a855f0abc00d44099426006a203c86100350fee42e801a87f32af400d43eb94ee006a1f0c97900350e4e1f5801a80ff01fc00d42a38546006a128c25100350c062e1801a84bb097400d40838106006a127c24f00350ab6156801a84cf099c00d4087810e006a042c08500350206040801a8567172c00d426384c6006a135c26b00350ac62e0801a851b172400d41e383c6006a102c2b1003505f6159801a80430c7c387401d87f20a343f3801d0042201410c87ad10a60c0407a88ed029e009c0be865d116612dc1c9417d8042201400e87ad051a1f9c429830110e61f04102817c860300843698301117a285c14687e7003a1efc459880501ee052408d86a30b5a365c06884e10c0e222a180c28d0fce00743d688530f7e22cc0108db910090a361fc800f10a6007401088050c56163c45986d30602040445e892706be1984203401d87c2234431588b307c2234400e87e70b1e0a34369803510a600844028101096e23b44938449005e0fec4e8888a87f70744495801d0fce0c0c3e0838d00f608e40f481d717a1007600e83f991a20f860108a60803b00741f0817d91a6293c0be43e191a619343238b3d064a1e3200ec021100a21cc3e0801d0cba22cc01a8853015a0e2a148c315115e1a0a00ec021100a21cc3e0803510a60074102c0ad11b905f60be897e833f0da43c4408d85221142010c02111a2069c3f3803510a60b0c31588b301fa0b7400d81d10042234415689dd1a6e2d8c0b388ce80430084046819f0d1e13d40d5419f834e1f9c10c819f11a206ac1df820511650efe07e8a89096a11740138392833f1a9c0108b3d0ea20cb444b4021834e1f9c01088b301fa0efc00d81ab033e18ec4f943bf868e23440d486a111fe006a045c0fd0c761a2c225876d005e022a010c02107f20efc1f0801b004223aa1fccc2b00350816102801a87930c941a543498792197444e81ad079e163c1a18349034e1b4c0ac87e307f20c041ab88bc87f30b0c05a89b10cba09b41fc887b1012223c46d857d08162ff40c883c70d4a0d5c2d688c10c2a0fec2cd846108c60e6466c8c3b0dcd0fee30a84a10bf21df461d8c030bdd0fe602d865d0d4a16b41ab888508160fe21abc48306ad0fe62be8c070c2a082c2ec8293049b093400d43c9913a06b41e7826d0b1e069c36981590fc6003c42988570fe20f241fd865d07f22114658884d06af10d45f9890307de0d5a1fdc7f111b6314c05a88410f36212c25b85030f42103c39e8c5e87f3197441843d789ae2bba1e7c2d304a614da1e4c3c91096120c247884d196221121e4c4b7042a213424489d710890566363815884c309841818d570236069c0d683eb00e200e40ad41e18cba0c0c00d87e303c209f41e481e91b920d2a0f0c1d103c60784476892306b6331a1e4c6c70cba0c0c007827d03d2119c6ab853f08d6098c08d8435020e16b42e58be7103e114a13ec239047601ec028427b84f609f44a443c783163692012c2c3016a26c40fa802513d90d061888854826304241a081308787098400d40738a760a241c2807b0a36104c0398850876b003c12d881a8667177c2b243238d161d5a113c1250536140c0c887730ee212e425a81c1044d0b2e403868909721fe2071c7cd024a1ffa012c1db004a038a14dc8a30a01041601282cb0209066e0cf801a82bb263c0cd86c080d712bc03540b78a22177c3378c0111be070c1bf874f0e9a1ca43e586150c2e103c14d406b806a29cc18f89ab00d61fac363894f13be0c8c251862701330f2400d406b803602641da87e71aaa1f7c3e7806b0123040c5c5406b872e35543e787d50f1615c44d5815d093e1614594868f078601ac04880b3016e0ccc3e6406b8dde01ac1f98a6b14190f0e26b8b45182a0e721dac099006a29cc3e785790fbe1e2c3ea8d290b5a16fc2e285350a5e2d6c5ae862706d20d9c28980f10769026600d865d013232043f340998cba282401a87cf0cba0c7c16689ab14ee2c1c31380990a1e29cc5e243c18cba031606286a48757028c05581b4874b162c34e81d111110e5e3698396873f205c1a543978d420e2e00d8c6711310dde20d84710f290dbe667801a86cb0d3436786a286bb1b242728248869b171c00d40e181c2036422d433f8c36)) (q (ReplayFast.packedGroup 6 0x201c00b853d064a06c461084cb0d82155444e412b825604e43e6412b803e201c09583bf02561fb440282bb002e058419e88990333155c0c3c24d0b0d0586402812b0fda0aec00b851f02c2155c44c41618daa18b42108683038904ae2bc812b100904e6402801f0a82201a095c219003e201c436811f0a821f3208fc0fd16ba1a5c4f5401f802e007c3f887ad0fda047c40286d1061e1f3407e886d1b1d047e00f87f1002e1eb43f6857f08d61f3434787f30f1e21b405ccd01137e01865608cf0803f0184404811f003e15e434787f30f1e0b0c4f68ce701fa03c40b08317063202e409c8d568173076c172812b1416088c38380b907e905864a4813983da2f6a030c11f0ffe005c0338061100a007c2bc87f30f1e1b0c2fe835d062a0cdc05982c313da339c0ed894919b203c42228b9b0dc1047e00b806700c2201400f87f30372202436185fd04920c5419b84cb01661ad409482c319ce1d52033c53d0a7620240dc87fe80c3007c4f680fd0f9a15e40ed8b2901e20b0c6738669002e1fcc3c780610ffe019c404811f027629146b686750272132c0d7413b83b60b0c28a81ed129206f413b8206827305843c4411f803e27b407e87cd00ce1b1c4044061803e076c10c82df002e1e3c09c86d3088601843fb86550cb2192c21d843d070a066457483d10b4e047a09cc01f13da03f43e681db002e285c03081391ada1fda09cc487142e0b0c33483850512156c239811b122e0bac18a895480c327b407e87cd01e2076c1618ce70af2005c3c78443088a1fdc1c2848915c611ca00fc7ed002e1fcc3c782c302721f8c2c78159100a1b4c40480610ffe007c16e810301e215cc22180c70fee0d7c330401f802e1fb40e88303055a06b444e824d003e01c41c9413985861f3407e82dd0d1e1fcc3c783130e5a30dc61c411f88b2251207dc1e908ce290c4a4409386de201a00bc1390432005c40386650fe61e3c0c387cd01261a1408f8899096a0efc27e89d71522159c69980fb0b622f0208fc0930272005c40381870f9a03f40a4811b055a08643c7826d064209344a087f111da04840e882630b5a004440285670275024e09c8017100e061c3e680fd029208643f98809064a024c366889911220f8407187f0812703f40538665096a0efc60584fd13ae159c6998093023d061e09c82ad002e201c0d88303124a061c40485cf100a159c50c4187900e1a9c2a084f48273005c4038139030e071c3e6825b03622e843ff41c781fa061c00b88070fda0b8c0a4811b038e1a041f087ff181622620c3c017100e04e43f682e30fe20ccc2b28a55100a1aac2a083051842071209cc7ed05c6005c403878f101204e43f8856519b6295413d81870dce0bd42a08a4710090bd63e680fd15fd04e61668115135619ec17a81c704b204e42bd89170e1a0b9a17ac11505fe193c1f24017802e0dbc40242e3862a0c7c52a87f0855f16f41de8778802f005c36986c71012177c3f9878f055e159410f87f108d61f32157c0170d8e20242b086d318fa07a430687f30fda00d43f88061016e0e341b18b11081601440e8839b055a34e200bc29f00be1fb401a87f10b1e199400b8c7303f200d43f8858f0f9a1a3c3f9878f01fa077c0a48313023a003200bc5d90bbe202400b8d230ffe038c6c842a98aca36d455c42a385fe227419382a306950a7e4778b1c843f158433285df18fa0aa40e181f319a2260414c821f0b5e16dc37a89110bf1091e1528c5903da1ba43a78069141a26cc14c8383197a1b8210dc2dd07fe304a096c2d705b6086418888050a821f34342878f016a0efc0a4814f004e086c3fb840300ca091c096827f89563142123c68500b6134c29b8d0a825b046c10c878f0fe61ffc09686450eb60474662855e836f0bf417a412d81a61bf437c87090e521ba41fb84a5025a0a7c12381b7062e179c13f421b85b60c4440285410f9a053c013805904320efc0a482d703a2095c342878f0fe602d42c58243031a075c17e86990d12157c25c81b9023a30e4371821a84cb09c449e418d862216ec2d986930d2e1e3c3f980b500de0b1c07482dd0a46191409ec0d3029101be62883e3158202d427e801514e223da018c2fd0f5a0bd455c811b05c5004618882b1051a25142088031002221a4437830a80630c442a087cd0c1a154428380a905620a344a284970b5a1e3c18287ed0a920712008c011062218342a8855f0a821f340f1806f1132118c12682a1061200e401e80310ca6196422d8c850ffa044c2cf81b90fee1ffc24283ae80df15041d582b106220a344a2860d0a821f3410c83bf0ffa10dc2a885070152157c24b85ad0f1e1fcc132813d032a06d4059856b00dd04f61588311051a129c4a2406f84ca24741588311051a251430685410f9a08641df87fd086e00442a8855f0822095c05a80a101920abc037813d068e07a410b862d1aae06342ec854f01c61c8c23e8685121109961588311051a251430685410f9a08641df87fd086e154428380a90abe104424b85ad0f1e1fcc12b818f121a128c0da80b301920abc1a3856b0c5a01bc0f482170a9e355c132847d01c515ae05a855d0a3e08c455c85110cd605240eb807507610abe12b82ae8aa30ac4188828d128a104424b85ad0a821f343c7825713562afc1f08869113202c401185490fda0bf4157c34b0c46) (ReplayFast.packedGroup 6 0x6e433683231a420b0c148894919b21ffc08d811d086a07243fb840b006216dc2fc81f70f1100ee186824d11320044186824f06160b543c3803b0fe209442a186590286005c3fe83ef00ce038c24983710f5e21c2033c659002e1ff41f78011100a086424087f700ce251425384cb17f9019e0088805002e1ff43c7845906e6201c43880e51bda2dcc040403d8bba09ba01dc30d049a0ab416682fd006a24ec0aa40398286004401c87ad059a0bf401a892f055a08240aa896701ba04ba01cc143002e1ff401d82d505a60c1c3c382ad03c60f0c01c803d10e100ee3f88219002e1ff401d864700ce0c2412688990192201c49986a50d8e16b404e880881930044402857300ce050c10c878f0b6a1a2404e88090cf2038c122409d802220142b987f30372301c05b403b828624343f8803b0139030e0ec8806813b004440280170ffa0ab404e880903721ffc21a847f08ee243c251891706f6101c06c8c0103b2156c22a880706be0fa41f384eb0d65027600886cd0f1a058201dc7f1002220142b980170ffa1e3c01d8809149e201c2da8689012602741188dec813b00444028cf904a2093400b87fd149e201c2da8689043215cc3f9878f08f217640ae86c1131e13bc48b89450162032c1e980b31039024e13d861704e209cc4a440858e020fc404e84790c361cfc3c08405025502062b9861e8077050c48687f10022201410c8573002e1ff43c786a7037219b431287ff086a11f423b837b09021fdc2058ca3006216b42da887d100d00c614187010c35004600b87fd0f1e183404088090126004432686470c96118c0428543113218942a087cd01861fb401d818d0d1200c43f8890d037219b43ff847709021fdc2bb80e08077030c3f68093002215043e680850822150c323864d0c1a008c01d80a8818700442318899012615043e6808110121a14331860d0f1e15e406180f903ba2dbc57f81e504c9030e04980110a821f342318899010220243c7818d0d12152201dc7870a0e03740db401184ae0204049803b0fda021406187f111d21eb417e800f07d601f40c98209036a015406080c9002209ac1168628818700ec3f680811012024c30680170ffa1e3c0dc82c30ffe033406b87cd015219b406184810fee15dc0c6868901c308c409688ec8187035c06187cc81af150404940c3819a020440480930cda00ec3f680170ffa06e43ff84350c1a04b406140cd802e1ff4040880903721ffc21a808504ae024c23f88990022093413181d101872a4c22b40858d0606cc34180b3063e1fc404088090126198c12d83c70f1e1a1418a86af04f60ee41fb8cd90c1a141c34780170fe634842e885410d2e1f3416581c1044100ee04280170ffa0204404803b0fe206e43ff84350af2024c12481db13da03942a087cd054a063460740858126150401d8219060900ee10c8257002e1ff418f81db010a2c7449185ad06be030c17f803b0ca2247422d80e1039600e413540c3863e04541f0864f113a01f2042c1db0af2020440480930f1e04e401d824904be25840f482110236227411287cd00ba05240c6827f046100ee0ed82cd063e15e410c82570126005c3fe878f05fe1f3462c803b010a2a04061845b01ca2a0c16e85ad0b761904162826b0a6200e410380d70db20bec0f481dc818731640ed831f0af2095c040880901261a1400b87fd0fe61e3c1af85311826004432085130b761a5c13580a900de0aaa042c31f07d6095c00b87fd086e10e420889450f0e0a34042826a80770bfc18f83eb059a005c3fe8c630396030c3c388cb00760ca422d8437086a11344a2825d179a0fb424984168187093c5144081818609a42b085d901021ffc33385110a8a07a419280cd0fe219ec64482ff05fa0962066c0c304d215842ec80810ffe199c288854503d20cac58985fb0d961a9c3f9878f058615940fd81f90fda0aec31b87cd01c6279c05483a50162060418e8737029203a436f40c3838a0204365832513461afc32984f10615020619286cb0bfa19e435d85d906560dec2f980cd128a197c20c82bf01021fb400b87fd10da2c7449185ad06be18bc26d848101860e9a040c2bb0cf21b2c19285f30e1a13a432f894507920a3412a8081046a09aa0e2c325038a1fb417187f10cd206c42a584cb09ca1ffc071846f05ea2c4c2ac42f58d96106c45c8898838b08641718325038a06c418242e38cf6321444c42bd84c60a4e126889884b70c541928a211011092643581c4840f0b5400b87fd01ca042406c80d711da1f343f88287063e07a448e82fa838f140c27e83d5099a211a0b6c40b073505a616a8309061609340b681690162101c44d808104d506f607281af8d4a287422d4139895e019c3f8412b86d615d2053c4350391007e28d807b08260a244284017835e005c0d887cc802f06f410c81af003e201c095813910121a145c080170fe61e3c07e80a70f5a1fc415e88ed062a0c5c18c81d1055a22640a7820b049a01641498263047a17642d6855d08f106f60d7801f100e04ac09c88090d0a2e043f9878f0fda15fc0de87cd01fa029c0e3820707c610745ae42078b62177423d41c78afe02d41618185057a0a9447681d318520ec417288e4837b06c40d7c01f100e04ac09c88090d0a31ea09cc01f100e04ac09c87cd01fa22ec00b81618d9a180c44c4139803e)))) (q (q (q (ReplayFast.packedGroup 6 0xa2617e82bb0e6907360e6852c84d308ac12e4261886a0984443419d886a029c3ce8601033a34741344283833a09a20dac08704d50236132808d04bd05fe11a825c80e303d4038417182e206d2044c171011105be0b8816e802305fc00841a18342004203fc07f0021020e041801082230444008417982f200420d4c1a90021042e0858010810f021c008416782ce00420b1c163002105ee0bd801082cb0594008426f8d4e13d2134c6a709e501563538054806f1b0401b42658d7200da12fc6bd006d097635d803684b71b3401b42598aa600da12ac4ed006d0946197803684970cb401b4249867200da123c4e9006d09162aa8036847f0c9401b42358bf600da117c269006d08b635b803684570cd401b42218d9600da10dc6c7006d084629e8036840f19e401b42058cf600da0e3c34f038d08065868c8a83ef333436d41e1993a092a0e9c5110741072e33186ac83930c5c65d41c5993a354a0dec6710ad906e63328c7082db15f40b641b7869e211a099c429026501f618f807c805300a44174131890604c20d7c2bb06f106ae29d8288803b007417741a789c600da0cdc65d08b10636008842f08c1062e07f80ed0f110626025804d1aae1e6a0bbcb2705ba273469f83e282c31464638415d840a147c03b413784a204da0acc3d507b214d20aac049009a0892039c48f00e504ee188808082271a14089413989523142097c6e1044504b6368834d0f7a04b432684630a0904b620f8ad48257276445f4115862222d2089c31103360042082cac3002103ee39b831a81c70d9444640e18622005a06ec2fd1185036627088a081af22b4092884a81a32a1c4df40cd8b5a0342064c1e305410276330884c810b0f1c5fe4079911a15a445f403980ea062c23c4037806e0e2c01c40719bda024c0a78c3b06e900e60c4803716a21a8201bc11311a615cc01b402785860b740a780270ece04746e78ded03ae030c61c86dd0dc61dcc03c86ef0536103c0364037807200dc3f5811311a60274038887b0f920214061cded05860b7405481f10e42075c04980c307620dd40a540c398761172042c039058600dc3f5811311a6027439188d500e237b43e488b710fa16b40548093010a02fe61d814e810b02143808a2e813b0b6c01b87eb01fa22dc072872311aa197443e84990b5a3232038c0370fd600e443d87c9054a019c03886df0e5a027407a8723062502764f6803880e30b0c05a80e9023a30a416e406783a607b44768b7d1aad00de03888b70072019c41289ed020200da038c067104a1c8c46a865d0d421b444698b51010215e40ed803916520aa447680b510f61f240ba80ff01da04ec4eb86e9111e1d3c03883811182288c46d878880cf06240338b510b1d007e244853b003d019e0338081834e0042033c067116e00e4161821902261354673857310f61f2408084b7042a249c57388ed089223041af81d7017e1982033c0370e4623541a4872311aa19743508b3d0ae61b441568303087e00e4161887b071a123c01d81e100ce09f40e882dd1652248c0ba80ff038d019e01d82ad00720b7c0f4846701f6006c16a82d30a1a1e1201dc2ad0a36200201cc1890072209401a8856807300dc01c811311a500e642b831111aa11ac18f81770fd610443c2802301ea15fc43d87c903b6316416e8641058a2b0429785310dd216b43e585b70e920cec0168be10cb500b60808b26802f06ac008c0170ffa00b44038039149e00444044039802e07643fe401180ce1f3400b87fd005a201c32e803910da1fb400888050ae61fcc3c7821f00761ffc03887f70b260a1c572840b056a07a41bd823f0c2901c621a8481150100ee3c787f300721fb4008880500ce1f3410f886d016a15cc114803b0c761a344da8b910b6e0ad40918c0d023100ee00888050ae600e43f6886d0452134c03387cd005a201c00b87fd0cba00ec05a878f12d633bc117844b0379019e01d846b0fe100b601d87f1007221b43f68011100a15cc00b87fd0fe61e3c52385b50d6622545ad8bc5063e0f6c320821b05ba00b403386770f99019e62c86dd0db21c541438d45052e080201dc011100a15cc01c886d16521fb405a80170fe61e3c4f682a900761f3462c82a500ce201c359889502760f6c11586d902c21eec40440678076005c3fe8a4f002e1ff432e87cd00721fb44f680e50022201443682a905be1fcc3c7880903721ffc35882ed0fee091c143403b802e1ff400888050ae600e43f6886d058600ec40481b90ffe120c03389ed01ca10d4403865d035d019e2da821a807700e43f689ed002220142b987f30f1e005c0a180b510da2ca409d810503d20aa4033803b0c062272033c017149e1ff201dc0390fda27b40728011100a21b415480170ffa201c2da86b3178a0d7c2878455091a120c24784f5070e1d7a01cc01100721f34181803b055a03541a181b1113a13d41268cf9061a104432982d5122e1e1c360807103c60a3c11c403b80721f3400787f10432005c3fe865d02b2076440481b90ffe1a941ab85ad013a11b201cc011100a15cc01c80a903be1904161852f0fe216d401a88068073005c3fe87f300720c54192831f00ce20243f881b905860a443ff8139086a11fc5168685018500e601c803a80cf00444028219016a15cc00b87fd0fe61e3c18a8325063e1a0c40487f10166) (ReplayFast.packedGroup 6 0x69440787931032203408084b706de007426a892706ce2564295802d15e60294049821310390266181821b081206b41764053834a014c3e28877116a026411088d101021fa407e81771046030c42a822b05fa092204cc8b510ee1f1404087e9013215e40ed80b8819b0da403040998fd222d443b87c510460ab419682fd10aa030c26a8099045e033416b409990aa0b0c45a87e901fa21dc4df81df00fe06840d481490162049411a825d117d01fe18a88af05d9014e10d80530432020403f80d7060a08ac169830b034e04fc03583090132219206bc21b065a06841fd407f80a6086c14f405384360694040805306de135400e807f101e1e4c40c87cf0186203411582d3034e086c351813f05ed01fe03f821b0d421a8c1598301042e219203fc03504361a8435182b3060201fc10b8b1880ff086c35185ad1a9a0dbc26a86a10c9601fc046c189018501fe10d86a306020acc2d6836f09aa08443c58627012607343ec83250fc2109c03f84cb024e1cca03fc09304ca097c2ec831508f204a466c4053834a020410d85110ac201fc407879310321a843e780fd00be077c0eb8b27011a135402980c30cfa20342b1852d04d20b4c409835f0bb2132c22e850106560164529408d8c8e05fa03fc56104aa183404682ad04361a84323807f09961f7c19680350a221a8c2d682b3060214b4432835f048e06a402b849101ae22b4211823711e9023601a82550c1a15843328511199a086c156832d06661f4c42081e301fa017c59381d103ae06d433e85630a5a21141af86a30d420c0425e86470662023203fc5110436099412f82e705da01fc20a4333843615843328511199a095435086470c1a1a8c2d682b30602158c2968d4d011a0d7c06182ad065a189c3ec8331848e06a402b8491084608da12ac4d50fca05fa09fc255027d028e2ec80a2864b091c6b28324865f046c09280a7117d0aee03d851b065d0aae0d0813e845f08bc411888d05760aaa028c1a900a10cbe622889b10010cb61a581a905d9071637381c507e5054e25b80f701de054a194cab90c8e241a0bfc221047e05fc12f8195027d0b861038483086a0b8205dc6ef0ee201b426f80bb09f506fe4c181be864f00a42964325842210ec123838508f907361b18133175212cc0e640278ae603d401343218cba094a18ec57306c6102c099816d072a01941c18adb0e9a1f2c19f40eb896e08543b3892714e203ac5cd836903ae1e8a061c0fd0ae6030a0f1c36903be248a022c2311505010e04181e30086011217bc2b305ed0c2607e82e885df15e4609835916b905de2bc81db14e203f459484b302ed0976103825c85ab04045a6425b80d22c8c14341a7848a0bba00ec5730039069611f801704b60a4c18481a50ca6069c1498309061a0b540b7430f87c22262185c21104b2097206ac0d5008202c2087c205021d069e0d3825e821f082408742d7845e11a2015c0b505ae00aa17bc30116650bce2ce85ec85d3076c6c7424b872e1fa20e6c3630aee073467a417f849605fa155c22105560142167c2fd001e0c7c183889882f306a40d080b108220934020830d05aa05ec0bc887111960f0a129c46d06ad094632e843514060a0c08882cf079509260d481a10292046c4bb4243859a0f840d48162836b0acc0da42398c9a059c0d48702842f08fc0b3854284270f1c60a40a3814629520e4c1c9127907862fc8789023a32ca0b1c70302c602c20c7c669154105460d081a907f60e7a09fc1a90161043e12482f281ab0944055404184960102055c1630615028e18a825c80a3084417680508143049408d887705ca07d40f0874b117e029c1c18a01111901e6088837110e101de034816c80a308bc110825c806700cc42a888d043215cc43b87c500ee01443f44077816a275c07a87671bda12ec2568c69029e04741db806511be1b9438085f903f205842cb891480a318341818051055a035403b834308221fd444e82d5008309341844033806600fe00782fd0fd2084c3b34033840a1a0403c4013855a22d40a880130212043c0d683cf1139004e1a58033035202ac0d480a10026010401f8cad1536028c3f480e50292046c0c78855027e258432382050d0209bc22988a70925063e2ae821910ee1f1416f821705d100ce05187e90696039410c88770f8a02c40d08193031e21541868253007e00cc12182390aba119c174c51f11a209bc0134253814602c40d080ab81b60bda051c0a3015605c4088810b02f21fd4129830c82a30d2c07288b5113206cc0d880170a12142c183885502a20ba447688bf03a2118c21a8bf305420fbc421836d01110c1e16682091b160cc2174c0e503622f0c3f4415b801e215447680e5060601ec0d8805b117e12240ad811b1aae07a406a863704dd08ee03f80830d0610443fa82d502ca1c0a105c2ad03a2223405a826f0b1608ec0d081e9111a22c4453820b10aa14442a3805b06fd068e21a8483035a068c058846308ad0376340800f0fd20bf416680dd12c2046c3b381a884c31904660419d88fe098204dc43513320a0c3ce81ab0a7621bc174809a80e71204039819c84d3081413442f58fd2223407b8cf485df084412e42ed84a2092c05842e38b16106c36a891885a70814115825e859708fc12e42bf8902067215ac6490c8e0e22141c0a705061e72155c4711b85)) (q (ReplayFast.packedGroup 6 0x22543598b29010e1a2425c804f00022b940db403383b6014c43988b300660a541fd80770446033c5b781810abe018c370404180a2014c26a85b51a9a28640c4808703be075c02080331096024c0d64041831202d414a82ad07f6185c406818104f60b0c03c4027834a006c01280270ae616d450c86890082076c6098b5d112a2ca404380f9097206dc02682868083069400d8025004e15cc50c8041034206a419e8345016202e417e8033103102e604381d102860c14150824d013305ec18640878b6a1a242b98a8300ff03e4022407988f201e42078c3b044e053203cc3b10389009e0a180270432076c2bc83051bc201dc03c8033116501e6102817e80ef05f416680d480831e4c17e8188804b006c0d2802500820c440ed85790102014c3f38a190d661f7c1af8033085e21c40be80d480a7088412b832c8083009400d821900820c141888051859a0482020c13b003500fe0ed8579024d00de188801a804b006c188802501021f7c3e782ad006708fc0bc4025803606940128a19004f13540d4817f0ca60352012c56100a20072010ca870a5e18cc5bc875a80370694029843f01321f1401b801b0af2076c01080f50145008610c87e9004a0884468823f0822009c42a820505fe008429f402783b615e459487c5087e23b415480ff01da05d44eb888d004e22fc46c81c702c2080a013c435014e06ac3ce81350fea091c4cc816f0a8500963f4802505462152012c7e901720b0c3f485790a2207d401288ab05c222fa012c5790049006e0298099104600dc43b87c5034a006c07a803303a208fc020822111a2009c01f404181ea050c41182ad10ee1f141a582fd10aa009c5e184d5117e081c12f8195048e05c421680c104d500ce476803e8037014c04c88230fd201040e880770442006c15681288037014c04c81a511a2003c42a8303055a00dc13e803303d2119c247801a80ef208c2c787e88087146c083404180a60264411800f10aa00dc0d280430442234447680e502ea275c446889d0076010423189230cb2130a021c58f104500de0298099034a02043f480430432076c03f8855040a08ac0a582dd01ca043c0a2822111a200dc1c6828700ee2b942c981e906be0dec15a8c95071100de0ed8579016a2ca416e80a910aa316443b87c5087e223403c8cb3006e088c0b080870a2a2d6c2988613032206da0b0c40518f2140a043c1db16521b643c48c130c26064201bc88d10ee1f1421f81e902c207ac36f8087078a00dc0bb88be82c32ca467d851516b614c42db81b706d61cfc1f884d1093a126a03cc1db00f1051642a822b034206a40d3408790ee0a5c5cc86190c2e10042d687cb092e23345b3808707d901e608d8145041e08940f488e105a201e43fa410f8fd202d403f8855029602a462c81db0af221dc3e2843f1572248c1ee810f0442234459481610db21e24205819082c307bc0b086110445052e160812183520352087c7e903b6248c1af822b040a10fc0a8810f04b62724326865913fd043e0ed87e9157202d449183dd0a2231642bc87c5021e048407c82d906d61b6439f81ef0eb2088c2a28ca704ea1844179412185ba052c162805d0db1043e3f48c5903b608643e2811b021e02a416e86d9028a358a087c20505820bec327844c80ff1fa462c857910ee1f14152806717b5010e029809901021fa441182ad00fe2154102822b05fa26e40d081a9016225dc087820902360b440a4814d0fea039402c804280ff014c04c81a501021fa403f8221003a234443b87c5058602a40e682110816085c074821b03ae1b7438a81211aae137466c41218242084a10dc7c510ee102c10b8b290436355c66c8dd104f2275c5fe819118f20f1c2fc421b88160484092814502da064414d836111c5085e4768ded0426052c6ab8cd91ba209e410e4213824a047461c877305350846411888d0a360cbc6ab81e9055a053402c834704810736029809901021fa40d2807f058602a4110801d11a221dc3e2843f0a22237c1088281117e10d40e68207071a011c205892311da2ca407482131aae07e40c886fa8427046c4f442118a22237c10882c301522ae449185b706260dac3a3873080ff014c04c8823055a0204196807f034206a419e81a7834e02c203fc2ad065a0bf442a82c30fd221dc054807f02f1084616180a9039b075c0d6c2db030f052408e83b10dbe02fc20781910f95027e07486d8806f084404f825907a200dc1bd8da082ef08443ce8385045a091c1e8809f16cd049e1c78024817734946164099843624ca029c1a500a6026445a81270fd204fc0d28823017600fe42a8205007d02ee43b87c5096e0b0c67388390202249c4df836303ae1a540a78ded005a02ea093c127027f076c16a412790460ab41818127025308fc44e8245030d049e41184b7020221dc3e28561124e0d8c4f5888d089207440eb84c70ba61352051cc5916ba0b740798be10c820b145c7409980a60264051821b18c20ba2051c1a5014620643ef88630f6200d4425802701af0dbc26a40a3834a12dc10d80a3042208fc571825e814712dc05a856101de2dec2888ccd0436318410a89eb13a2078c493844903ae1b74263874b09aa0dfc3f2832b0bb20b2a04cc0530132086c15180a3017308fc0d3889c814706940ed82d51096086c2b283290145026604c821b0546) (ReplayFast.packedGroup 6 0xb400a855f00ae005c21f8019005a00544f68001002e016c331843f003200b400a8579012203c4189872d0e0a02ec36f402d805a10fc0a18d1f011a01c401680010cc6005c017804b009e02543c98a3114f63004305831d0f4d00be04682df005a000433180170ae604e401784b701ee2c5c49380a513e2236c32183690f423034357873d04f209cc13b8b250c2e054c2958ca6805f02e42b9808d00e200b400c802f01a202ae0e882cd063e00d41f580ab020a0fec0da8b3281730234038860d0032005c000826f10460bf40a8408d80e200b406180b9011a1e6a061c02d028610fc68f40b980e200b400b80fd018603ac038802d0186203415685730172006401780d103a203360da84511632059c11c86a10342033a05cc071005a00640468854813b07b400b86e10dbe1f2c0864071817a01c2016c0010cc6005c2b980b9096e02945bd80ef005a040410a8d35089227c431f87a1017a027416f84e7181a20743578075076a1eb43e7409d8ae602e405e80170002198c25b810113e21e84227835f089218fc69a821513a200b40528b7b01de0624606881d0d5e01d418b87d3013a211205ec13f002d02e603880b9003202043f4808b806a1f3a038c57303b60244045815500e102ee0f682c9177902e60c480b9017602f4063c0810fa502f60ef80170002198c2b98b271a6a2cfc00c80af015a2e7429281ba8177005c2b98b271a6a2cfc00c8b29073902e60c482db020603c4038408b858e03c416e4071802e00042b9892d02722ca400c83cd018d006600c801680c3072409740278c9a118c0b14017804e005a02bc1db0af2340407e89bf163e0182017c7210c8603344e04027805e009c1cb8114805f0c440d8824b005e15e407b8b5d13da16b419d830f10a900be0d8824b01ee015c038802f09aa0d9436a841b1046127c21680d9025501c602b802f09aa0d9441186d50836127c2d6836510ee1f140d8824b11d22154038856106ed01c616184c1096203dc000866301a2077c0eb8c5702e6110429289d30c8a1a2c3c4402f872e06c412580f7163e2cfc2b98057071a208c04580d1059e315c017807110a9015e0d8824b01ee02e426a805706ca095c2bb82f5160a16b40e882bc817306c412580f7167e02e44fc8643163e07c205cc3971119010e1568042815f075c0008c390dba1e243e585dd06462c9430a80bd0c11027e00087890dba0c8c59282990c11022e2db85af0e42190c16282c714b62704258819e809b000428885df11be11e2024c049009a282a044c4a10171009e0d8802680bf15e400085df1572079c63e402781c2005c18780270495015e071888a808f0394088810b13da1e943d94027804e03d44f681d910a9009e01381d901c2208a013c1b101c20b3c12580270ae60004023848b071a10fc0ec87c510ee215416180a900ae14442ef8c7d11be0a440fc805f063211e42d685b701120744491809f11d902260ec82ad0916098c127808902d22572044c44701b61fd202fcc2d032e22fa02bc04703b20ab428d832f002e355c0f480f511da074411e8059028d011e0d880e10496011c00b4055821604443fa404781ea0b3c0ec8877111a215416188ed0152075c44c814f029209b42d540398002198c2b985b50d0a14442ef8c8f00722cb2013c0e109aa0d9441181b106ca095c3f488e910aa0b0c013804700aa22fc4f3818f062a07a444c829309b1015628f847f00ae145c02a842d0a39015e36a8417102901561b2851716cd011e1b287e910aa0004331888d0586144402388bf024a0df40de89e70d5611ba023c01704ae03d447681d111320a4c231819d04c5009e1b288e910aa1b5412b80010836005c245858b035e0b8c216828d05620ddc0ab805503661384147828b117e015c1fe80bb075a022411983c2803f0b0c05485110ac2007c25584b90d2e2ae4118852d03ae30dc36c401f8586000434286630a2219144ce8dc70b7609fc27e83e31782070419586ab05d500660898000802b135400a836f1169005600a80d71045005626a80011256007c013838d0aee0d8c4e88133173a017c24a8d1f0abe0bf40a886d10f8a1fa407e80af123e00645828d35015a109445f8047002a1a042f284730996072a02fc9d1001e157a013c01f00021354331808b004e03f402f855f05fa14a458f8d1f1a6a2c9c0f181510a22158436880ad00c20b7432281d7041610ac2ea40ad80021a2c1ce408b801e0dbc42a401f89aa0b7c161818919ce007c1b189d108862e740eb808b1a3e2f6a045c9d10101007e161800119ce0b7c0c48663003e347c01380fd015a19b44768d35164e075c189815f01161cb428981bb1871009e3f487d90b1604b200fc00100b6009c181836f02ba22fc00f888c804f0c0c16f892b0bea01ec2c581bf1b9a0d2c3688026819f06a41a180b1049a0c32060c3f307721b7438b81ff15f501ce4068855109601cc426409d813a203205cc66f0c12288203cc4810b22094203bc74b0e9e12841fb868b09ae2cb2031c8bd057e222a02fc0f7096e2b3a029c34b03521a0a028c3070555010657d811d03fe374421940378cc60b0c03382a5097d00ce368805e804f1f14000844302b62232012c5f907e61d045cb401b829e05240328125023a0fd437c4001806e009400d81a5004e014c00e804103b6316408f80330b6a))) (q (q (ReplayFast.packedGroup 6 0x2c742888c59002e000405687a1055e17942a28bab03e607bc0fb83b9004e1b7a004c017003615e40168005001200040ed80031a2e1f1433182df0056007c34684d10a7100ae2bc8019116a005c000815909f22eb426588bf0f3a223403483610735007e00d8579005a00140ed8003015a007c289852f004316b4024401f802e15e40008d170f8a006445a86630f4213f42fc84cb09a62e6445f86af0f3a09cc6a2888c80070014004801b005a1f1416f801f0002005c0ed857918f2316400c84c90ed21dac289868b0e0a14bc2cb81cb1756135c0018d3a803f000400b802d000a006400d81db0af231e462c87c5092e133c02485ad085a2d6c5ae8c1311a203e45fe86d8803700b40028009028600444114005805a005c000866300120b7c00c8685000a1ec400f88191a36076c62c801a803f007c004400580021a1401680170cc6002416f80050af2076c62c81550037006c34c8dc70f42345c02085bb0a7217e45b7827103b9006e2bc801703b60554255869700fe2d72001c00300ba2e22002c001005a005c00482df0036008400f8c510002005c01685110cc61584666868500421a642dd85ad1b8e00e426a82570ba20f8c38d874d09fa134c00280411582032c07482dd03a2012a00fc01f005900162888005198207f2010c001002e14443318561199a1a1425584b90d2e2ae40e9823103ae00ac0f280450396288467785e5056d006e01680090286006c00887928037000401686850012006c017869909aa16b412b801f004215dc0138041019603a402582c71385012e13582630106093c3bf402784c202a2010c017004e13f200fc1430021006e0008017005a1a14331800905be12ac00d80210d2e007c289852f03ae077c16d802b03ca01145108cef0e7a30cc0a74045802e000400c84d3027a346200fc001002e12e425586850cc612941f18739003e288467789d50636021c16d8b58803f1d3400080170d2e12ac26984f7003e0e0c409839518d208c402281490a4a00ac0698c38804f007c40940218002005c016831f097212ac342866305be00642ae85730aee204c34b801f1942288467789d50bb2144c2c68021004e0dac29982db0056079407d873d1872034c69e40278e921d0c37980fb011e17c2010c02303be1dfc1ad8533021605941af854308b5007e00b80010996134c3ce881a8037000400b82fd02a209bc1a1828880230bf418f8050801300b400b80010cc6006c00487c510aa0b0c05480110af2076c62c80371966028408b40118012208c00885110ac20ab411d8415049a0aaa008c01b0012208c11d846d00aa00440d081a902ca02c4013804e801300840008685005a005c33181890012157c2b985b5005e0a9c142808705b6079405f87248013000400b86850cc6006402d82c30152002428885610c8a007c2558697157208c40eb8056803f0b0c00086850cc6005c28886450032007c054866d133a371c02085bb023a2bec2188dd103f617e2004c0170012012c25584b90d2e15dc0008017058602a402d86850cc6006402981d705b614843228057986e3462029c001002e0b0c054805b0cc6006447680e90eb634ec29986ff0e8a0daa025c001058602a44ce80410a4e03a447640098002005c16180a90cda016c33180190096002402084ab09721a5c022875b03ae30e404040418002005c342899d1b8e16ec03740098002002408e8041062e3362025c2c3002e02a402984ab09721a5c118804b0089014e0008017058602a4342899d1b8e16ec2f5806e8097075c0384021800200b400b857903b631640c480870abe0a9401b8d17095612e434b80208037006445a87b1005a212c02585610a22005c000866d0d0a198c16180a9003e191400b8019034206a402480b10b5a09b434482310035012e00c802d1096014c02b88b310320ab402540818dc61bfa038cc3700321d6c36c852c80af006445a801700021ec433185730b6a0a9c16180930152021c11881d7030d014e2bc8019116a00b400b87b10002076c16180a918b200dc0248d170b5a12ac022404f88da032442f4049834206a41fd86830162093404c8266805b090c00c802d01021f7c32e804e805b00b428880810ac201243e782ad034206a40588683049a0c340bd8414809300b4024803f10a9012601681db157200fc2da855e805b090c01680490cba0204027c19b0d4a0c040c686268093006404087de807b005c205839902da0e0c1b086ec805b062400c802d016a02043ef87e90fa61f3c2178001002e016c3f082ad00321f7c02487d90aee00f43f3804b834206a40588683033100f60008685002e16d420582a701260a14042803d0c290126240851b034206a44b281cf0f6d00be6898000805b15e40248019005a02043ef87e90fc210d400086630fa600643ef8579043200bc21783050fce095c0a08053034206a41a180b1004e093418683f902ce189a019c48f09062212017c1db00021a1400b85b5030a2ca414282a7021a2c04044402d802e000402d80c680330064016802f10ee0dbc439402f802e10fc00c802d002a02f40178017087e006401680150096015c00b843f003200b400a81db009e00cc23587e6809f14fc035404b802e10fc00c802d002a020402b87e8805f005c21f8019005a005405e8019005a00bc3e2836f0f8100be00b843f0032) (ReplayFast.packedGroup 6 0x142cc884a800b006400487b1000e050c00b80010cc6000c02d800b000a158401f8015103231f430685df016e0ab418181e903f2070c603827d0b5e16dc0e8818b11d9001600c8009000e002c45a8001002e016c45687b10cc6000c1b788b3003a00140ed818513da2ca407f80ed02ea00344418489070a003c27f8405081e19fc0f686e1013e0c64690400f802e000426584cf09ae11d404e8390800b005c00c8009000e002c45a836f1166000402d88ad1032003c441840b003a1ec4001808515b200143e5874d07060e542958c3f11d9003e244807b00860e1428d8c5c80130024235800680170c440014009800e000c005857903120c4400488550022003c42640118002198c00b800303b615e426982291a5e0b7431e8643130e33bc15c873c801f19740ed843509062a02004c0030016000400b818903b60c44003814300b600fc47680e501fe03b40068033001234740cd800f07460c0409b854d1139003e000801700b600cc4b840098002005c02d88bf00122232006c00302ea000433180170af2275c61f8183081a0182004c0170002029c141879d0012046c2518cd9062a150a005c007002e0004005865d001a203415683030fc613540078c7d180207a41bd827d03a2117c491810908720d7c5e981311a0d003e00b8001001e211465883211099003e181848f00860aec084845e801b001c005865d002e000402d800d0ac21ef426a83c1016d0036000801700b6001c005865d031200340cd881b09060024443400d800e1974000801706de007412984d500b6000c01d88850816021456c88fb0009002e00183410006256c000801700b6000c0058311117d002e18182ad00060064188892503460d0c0094009802e026c00040078006006400387b10fbe318418888b50012212c01a88191a360032004c017000600046298767062200643d88663058627b4476811d1796002c00a4007800e002432e819b001e0044035891b1412017a008c0030af203d447d8b5c801f002404580170002000c00c80f516a6314c0a7831f006a0f843de89ab07d61044599801d09aa05ac43488db001e02c40118a09016601b401486ef172e1282004c00300320c443e287e901ea00244118579001b076c05140098006000400b83110fd2198c3b387c505fa03743d6807d117e15840c98171041a134c09180b30bca17a45d24007802e0004003800912661b443f3801d0f161f4c001800d03b627b40c2829d165230fc26783d6801b005c0008007001224cc36887e7003a1f4c02d865d001a031405b400d802e0004003800912661b443f3801d0fa6016c3f0878b0cba000c15f87d90816021456c8a09000b005c205800100b618540028030800f002432e8003002e000407a81890f7a00344f689c910a6087c003400d8006005c3de801d01ea053c0c4801909aa236c0078a09001a02fc2888326801f005c001800111b6314c2058bfd00ca135c6068cb90d49003600b80030f7a135446d801d01ea053c0c4868f0032282405f8a83001a00a40eb81df172e007a004c00300120c443f44009802e00043318003062203d43e2885513da0b0c41182dd0292314c05482ad023a0024005c57311b602ba004c00301ea005c0008149023a0b0c05483110f8a0b740eb86e30dba00646298dcf1a321b7c0e8814f13da208c33188d1001614442b086450dfe1a2c004400b80b21f1428f832f047a22340f480650c122522004c00909762d042964009802e000c0008c53055e025c1ef8502800f005c00086630006314c5a980f30032001c429884511b60afc42684d30232039c28085dd0eb61e2430781b703aa14ca003c0170002000c6298b5301e615e400c805b0cda001c0c288db001216bc0868024801317e40f081ed11c9001e00b8063000100162ee802a80070064001886306aa0d3c002836f003a23ec296400580060d3c43b8007000a0ea44074005800a003c0084007800621dc00283bb07660d3c00580070f3e1eb4407857903b6080a002c00300021a1442080010cc60d541a982f0800700840028579003200243d880030d1e009c0164005803200240028003006a2062004c02d0036000c1b7801d0d1e076c0aa88fb001100ae61d803c8037000400b800301ae198c1b7801d0cba006c28885df0656333401584d3132a30bc23282b900ea0be2015c0010cc6005c2ef81c306de00742888ccd03720cac43e85ad180e260430b837f080a103c13880768037000c00280010cc600b400b836f003a1a3c43e85ad0036134c586802e8037000c002887d0b5a035c000802d002e0dbc00e868f003601e4015840b1ab600be0558008805700d4409401b806a206a002c0030d1e00b400c80170002198c00d8579000a1ec44258c5903b627b4033803710b632cc68b81170ede31e41728d210991001600d85790006197400282ef008e304c1af845b10e219440cd84c50d49009e0ed80088037008400d401f802e00043318019108a01cc26980df0dd6080200dc001005a005c00180d70ae60624347800903a2006c336804d0019006e40682ad019900360ef81d70002198c00b85730cda024c0c380c108f203a420786dd0a021c543558aa680132a1c541852f01520c4c07485150019001647d8003805a005c0008663000a1f1400d857903b6000c68b8009043e2c7449183dd18a2)) (q (ReplayFast.packedGroup 2 0x141aa834f06a200043318841000e1f54161800b101e002454a8c010fc621ca005c579177d00260028841000e1f5400c88630002005c02d886700060c441908876800f001400080171082016c433801910c60d3c1a8866300060b0c3b38a95023619743de8873003a30040538cc310b1001600c80070012) (ReplayFast.packedGroup 0 0x2801910c60004001831110ee19743de803510e6203c0ed892c8003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2292839 : (runProg 6 (evenMask 217) (s2292839,get4 s2292839 0) p2292839).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H4_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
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
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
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
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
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
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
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
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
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
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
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
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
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
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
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
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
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
  have u114 := (R u50 Z2541 50)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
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
  have good : Claims4 f s2292839 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3973,(R u1 Z3 1),(R u1 Z3 1)⟩,Z943,Z2011,Z2847⟩,⟨⟨Z289,Z4104,Z289,Z289⟩,(R u71 Z1158 71),Z2251,(R u121 Z3041 121)⟩,⟨(R u26 Z459 26),Z1428,(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),Z3412⟩,⟨Z705,Z1788,Z2666,Z3824⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3995,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R (R Z991 u28 28) u148 148),Z2057,Z2893⟩,⟨⟨(R u71 Z320 71),Z4124,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1209,(R u101 Z2313 101),(R (R (R Z3207 u94 94) u110 110) u125 125)⟩,⟨Z499,(R u96 (R u93 Z1581 93) 96),(R u50 Z2545 50),Z3522⟩,⟨(R u96 (R u80 Z787 80) 96),Z1858,(R u101 Z2729 101),Z3912⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4036,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1021,Z2122,(R u57 Z2927 57)⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4146,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,Z1235,Z2347,(R Z3263 u125 125)⟩,⟨Z545,(R u96 Z1641 96),Z2613,Z3633⟩,⟨(R u65 Z843 65),(R u101 Z1890 101),Z2783,Z3931⟩⟩,⟨⟨⟨Z157,Z4084,Z157,Z157⟩,(R Z1123 u94 94),Z2181,Z2999⟩,⟨(R u65 Z431 65),Z1352,Z2409,Z3322⟩,⟨(R (R Z625 u5 5) u29 29),(R u50 Z1724 50),(R u60 (R u50 Z2649 50) 60),Z3696⟩,⟨Z891,(R u101 Z1932 101),Z2813,Z3952⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3979,(R u1 Z15 1),(R u1 Z15 1)⟩,Z948,Z2027,Z2856⟩,⟨⟨(R Z295 u69 69),Z4109,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u71 Z1169 71),Z2258,(R u57 Z3111 57)⟩,⟨Z470,(R (R (R u93 Z1495 93) u94 94) u125 125),(R u80 Z2471 80),Z3430⟩,⟨(R u7 Z723 7),Z1814,Z2683,Z3868⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4003 u22 22),(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R Z996 u28 28) u148 148),(R u57 Z2070 57),Z2908⟩,⟨⟨(R u71 Z328 71),Z4130,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1215,Z2330,Z3226⟩,⟨Z512,(R u96 Z1585 96),(R u50 Z2557 50),Z3551⟩,⟨(R u96 (R u80 Z798 80) 96),Z1867,(R u101 Z2745 101),Z3916⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4040,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R (R Z1044 u5 5) u22 22) u29 29),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z2932 121)⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z4152,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,(R u57 Z1250 57),Z2354,Z3298⟩,⟨(R (R (R (R Z569 u16 16) u28 28) u44 44) u140 140),(R u96 (R u80 Z1652 80) 96),(R Z2619 u179 179),Z3641⟩,⟨(R u65 Z851 65),(R u101 Z1896 101),Z2795,Z3937⟩⟩,⟨⟨⟨Z161,Z4088,Z161,Z161⟩,(R Z1127 u94 94),(R (R Z2191 u44 44) u171 171),(R u60 (R u57 Z3003 57) 60)⟩,⟨(R u26 Z443 26),(R (R Z1363 u28 28) u155 155),Z2420,Z3327⟩,⟨(R u93 Z637 93),(R u50 Z1732 50),Z2653,Z3742⟩,⟨Z917,(R u101 Z1938 101),Z2824,Z3958⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3986,(R u65 Z21 65),(R u65 Z21 65)⟩,Z961,Z2034,Z2863⟩,⟨⟨(R u7 Z305 7),Z4114,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u71 Z1175 71),(R Z2272 u124 124),Z3166⟩,⟨Z484,(R u30 (R u26 Z1519 26) 30),(R u57 (R u50 Z2490 50) 57),Z3446⟩,⟨(R u80 (R u71 Z736 71) 80),Z1825,(R (R Z2697 u114 114) u124 124),Z3898⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4007 u22 22),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1005,(R u57 Z2083 57),(R u57 Z2919 57)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4135,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1221,Z2336,(R (R Z3234 u64 64) u191 191)⟩,⟨Z523,(R u93 Z1590 93),(R (R (R u50 Z2565 50) u58 58) u178 178),Z3603⟩,⟨(R u96 (R u80 Z803 80) 96),(R u37 Z1873 37),Z2755,Z3921⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4045,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u93 Z1058 93),Z2157,(R u121 Z2937 121)⟩,⟨⟨(R u1 Z398 1),Z4163,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u121 Z1277 121),Z2386,(R u96 Z3305 96)⟩,⟨(R u80 Z573 80),(R u37 (R u1 Z1672 1) 37),Z2641,Z3661⟩,⟨Z864,(R u101 (R Z1904 u69 69) 101),(R Z2802 u114 114),(R Z3941 u22 22)⟩⟩,⟨⟨⟨Z181,Z4094,Z181,Z181⟩,(R u7 Z1135 7),Z2202,(R u57 Z3013 57)⟩,⟨(R u26 Z450 26),Z1388,Z2430,Z3353⟩,⟨Z652,Z1753,Z2657,Z3752⟩,⟨Z922,(R u37 (R u7 Z1962 7) 37),Z2833,Z3963⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3990,(R u65 Z26 65),(R u65 Z26 65)⟩,Z970,Z2053,(R (R Z2884 u64 64) u184 184)⟩,⟨⟨(R u7 Z315 7),Z4118,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1201,(R u37 Z2278 37),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R Z492 u90 90),Z1572,(R u57 Z2503 57),Z3505⟩,⟨(R u71 Z745 71),(R (R Z1843 u44 44) u164 164),(R u37 Z2712 37),(R Z3902 u22 22)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4012 u22 22),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1017,(R u121 Z2100 121),(R u57 Z2923 57)⟩,⟨⟨(R u7 Z340 7),Z4140,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u96 Z1225 96),Z2343,(R Z3258 u125 125)⟩,⟨Z535,Z1597,Z2600,Z3610⟩,⟨(R u1 Z827 1),(R u37 Z1880 37),Z2767,Z3925⟩⟩,⟨⟨⟨Z141,Z4079,Z141,Z141⟩,(R Z1072 u69 69),Z2167,(R u121 Z2944 121)⟩,⟨(R u65 Z418 65),(R u30 (R u26 Z1294 26) 30),Z2394,Z3317⟩,⟨(R u80 Z590 80),(R u101 (R u65 Z1698 65) 101),Z2645,Z3668⟩,⟨(R u26 Z878 26),(R u37 Z1908 37),Z2806,Z3948⟩⟩,⟨⟨⟨Z186,Z4100,Z186,Z186⟩,(R u7 Z1146 7),Z2220,(R u121 Z3037 121)⟩,⟨(R u26 Z454 26),Z1392,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3385⟩,⟨(R u80 Z679 80),(R Z1763 u114 114),(R u60 (R u50 Z2662 50) 60),Z3816⟩,⟨Z932,(R u101 (R u71 Z1988 71) 101),Z2839,Z3969⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3975,(R u1 Z5 1),(R u1 Z5 1)⟩,Z944,Z2022,Z2850⟩,⟨⟨Z290,Z4105,Z290,Z290⟩,(R u71 Z1161 71),Z2253,(R Z3050 u124 124)⟩,⟨(R u26 Z460 26),(R u96 Z1437 96),(R (R (R (R Z2461 u16 16) u44 44) u64 64) u176 176),Z3424⟩,⟨(R u7 Z716 7),Z1791,(R u60 Z2667 60),Z3825⟩⟩,⟨⟨⟨Z35,Z3997,Z35,Z35⟩,(R (R Z992 u28 28) u148 148),Z2061,Z2896⟩,⟨⟨(R u71 Z321 71),Z4125,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u96 Z1210 96),(R u101 Z2317 101),(R (R (R Z3208 u94 94) u110 110) u125 125)⟩,⟨Z500,(R u96 (R u93 Z1582 93) 96),(R u50 Z2548 50),Z3524⟩,⟨(R u96 (R u80 Z790 80) 96),Z1864,(R u101 Z2732 101),Z3913⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4037,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1022,Z2126,(R u57 Z2928 57)⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z4148,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,(R u57 (R u26 Z1239 26) 57),Z2348,Z3292⟩,⟨Z546,(R u96 (R u80 Z1642 80) 96),(R Z2615 u179 179),Z3635⟩,⟨(R u65 Z845 65),(R u101 Z1891 101),Z2788,Z3932⟩⟩,⟨⟨⟨Z158,Z4085,Z158,Z158⟩,(R Z1124 u94 94),Z2183,(R u60 (R u57 Z3000 57) 60)⟩,⟨Z436,Z1353,Z2411,Z3323⟩,⟨(R u93 Z628 93),(R u50 Z1726 50),(R u50 Z2650 50),Z3701⟩,⟨Z902,(R u101 Z1934 101),Z2815,Z3953⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3980 u22 22),(R u1 Z16 1),(R u1 Z16 1)⟩,Z950,Z2028,Z2858⟩,⟨⟨(R Z296 u69 69),Z4110,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u71 Z1171 71),Z2260,(R u57 Z3116 57)⟩,⟨Z473,(R (R (R u93 Z1496 93) u94 94) u125 125),(R u80 Z2480 80),Z3441⟩,⟨(R u7 Z725 7),Z1817,Z2692,Z3895⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4004 u22 22),(R u1 Z43 1),(R u1 Z43 1)⟩,Z999,(R u57 Z2074 57),Z2909⟩,⟨⟨(R u71 Z330 71),Z4131,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u96 Z1217 96),Z2332,Z3231⟩,⟨Z515,(R u96 Z1586 96),(R u50 Z2560 50),Z3598⟩,⟨(R u96 (R u80 Z800 80) 96),Z1868,(R Z2748 u125 125),Z3918⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4041,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R (R Z1047 u5 5) u22 22) u29 29),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z2933 121)⟩,⟨⟨Z387,Z4158,Z387,Z387⟩,(R u57 Z1251 57),Z2382,(R u96 Z3299 96)⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R u96 (R Z1654 u94 94) 96),Z2630,Z3644⟩,⟨(R u65 Z853 65),(R u101 Z1898 101),Z2799,Z3938⟩⟩,⟨⟨⟨Z163,Z4089,Z163,Z163⟩,(R Z1128 u94 94),(R (R Z2193 u44 44) u171 171),(R u57 Z3010 57)⟩,⟨Z444,(R (R Z1364 u28 28) u155 155),Z2421,Z3328⟩,⟨(R u93 Z641 93),Z1734,Z2654,Z3745⟩,⟨Z918,(R u101 Z1941 101),Z2829,Z3959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3987,(R u65 Z22 65),(R u65 Z22 65)⟩,Z964,Z2048,Z2875⟩,⟨⟨(R u7 Z306 7),Z4115,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1177,(R Z2274 u124 124),(R u30 Z3167 30)⟩,⟨(R Z487 u90 90),(R (R u30 (R (R Z1524 u22 22) u29 29) 30) u32 32),(R u57 (R u50 Z2493 50) 57),Z3449⟩,⟨(R u80 (R u71 Z739 71) 80),Z1831,(R (R Z2699 u114 114) u124 124),Z3899⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4008 u22 22),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1010,Z2086,(R u57 Z2920 57)⟩,⟨⟨Z334,Z4136,Z334,Z334⟩,(R u96 Z1222 96),Z2340,(R (R Z3235 u64 64) u191 191)⟩,⟨Z525,(R u93 Z1591 93),(R (R (R u50 Z2566 50) u58 58) u178 178),Z3604⟩,⟨(R u96 (R u80 Z804 80) 96),(R u37 Z1874 37),(R u50 Z2758 50),Z3922⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4046,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u93 Z1060 93),(R Z2164 u110 110),(R u121 Z2938 121)⟩,⟨⟨(R u1 Z402 1),Z4164,(R u1 Z402 1),(R u1 Z402 1)⟩,(R u121 (R u93 Z1279 93) 121),Z2388,(R u96 Z3306 96)⟩,⟨(R u80 Z577 80),(R u37 (R u1 Z1677 1) 37),Z2642,Z3663⟩,⟨(R u26 Z866 26),Z1905,Z2803,Z3943⟩⟩,⟨⟨⟨Z182,Z4095,Z182,Z182⟩,(R u7 Z1137 7),Z2217,(R u57 Z3014 57)⟩,⟨Z451,Z1389,Z2432,Z3359⟩,⟨(R u30 Z662 30),Z1756,(R u60 (R u50 Z2658 50) 60),Z3753⟩,⟨Z924,(R u37 (R u7 Z1971 7) 37),Z2834,Z3966⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3991,(R u65 Z31 65),(R u65 Z31 65)⟩,Z971,Z2054,(R (R Z2885 u64 64) u184 184)⟩,⟨⟨(R u7 Z316 7),Z4119,(R u7 Z316 7),(R u7 Z316 7)⟩,(R (R Z1203 u22 22) u32 32),(R u37 Z2281 37),Z3195⟩,⟨Z493,(R (R Z1574 u29 29) u32 32),(R u121 Z2525 121),Z3506⟩,⟨(R u71 Z746 71),(R (R Z1844 u44 44) u164 164),(R u37 Z2714 37),Z3905⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4013 u22 22),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1018,(R u121 Z2102 121),(R u57 Z2924 57)⟩,⟨⟨(R u7 Z341 7),Z4142,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u96 Z1226 96),Z2344,(R Z3259 u125 125)⟩,⟨Z538,Z1598,Z2601,Z3612⟩,⟨(R u1 Z828 1),(R u37 Z1882 37),(R u50 Z2770 50),Z3926⟩⟩,⟨⟨⟨Z153,Z4080,Z153,Z153⟩,Z1106,(R Z2168 u110 110),(R (R u121 Z2945 121) u125 125)⟩,⟨(R u65 Z421 65),(R u30 (R u26 Z1305 26) 30),Z2401,Z3318⟩,⟨Z596,(R u101 (R u65 Z1703 65) 101),Z2646,Z3670⟩,⟨(R u50 (R u26 Z879 26) 50),(R u37 Z1910 37),Z2807,Z3949⟩⟩,⟨⟨⟨Z187,Z4101,Z187,Z187⟩,(R u7 Z1148 7),Z2221,(R u121 Z3038 121)⟩,⟨Z455,Z1393,(R (R (R Z2457 u16 16) u44 44) u176 176),Z3386⟩,⟨(R u80 Z680 80),Z1765,(R u50 Z2663 50),Z3818⟩,⟨Z935,(R u101 (R u71 Z1997 71) 101),Z2841,Z3970⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3976,(R u1 Z6 1),(R u1 Z6 1)⟩,Z945,Z2025,Z2853⟩,⟨⟨Z292,Z4106,Z292,Z292⟩,(R u71 Z1165 71),Z2254,(R u57 Z3106 57)⟩,⟨Z462,(R (R Z1444 u90 90) u124 124),(R u80 Z2468 80),Z3425⟩,⟨(R u7 Z720 7),Z1799,Z2679,Z3854⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3998,(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R Z994 u28 28) u148 148),Z2064,Z2906⟩,⟨⟨(R u71 Z322 71),Z4128,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1212,(R u101 Z2320 101),(R (R (R Z3209 u94 94) u110 110) u125 125)⟩,⟨Z503,(R u96 (R u93 Z1583 93) 96),(R u50 Z2551 50),Z3545⟩,⟨(R u96 (R u80 Z794 80) 96),Z1865,(R u101 Z2736 101),Z3914⟩⟩,⟨⟨⟨Z87,Z4038,Z87,Z87⟩,Z1023,Z2135,(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨⟨(R u71 Z366 71),Z4149,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u57 (R u26 Z1244 26) 57),Z2351,Z3293⟩,⟨Z548,(R u96 (R u80 Z1649 80) 96),(R Z2616 u179 179),Z3637⟩,⟨(R u65 Z847 65),(R u101 Z1892 101),Z2793,Z3935⟩⟩,⟨⟨⟨Z159,Z4086,Z159,Z159⟩,Z1125,Z2185,(R u60 (R u57 Z3001 57) 60)⟩,⟨Z440,Z1358,Z2414,Z3324⟩,⟨(R u93 Z631 93),(R u50 Z1728 50),(R u50 Z2651 50),Z3703⟩,⟨(R (R Z914 u90 90) u114 114),(R u101 Z1935 101),Z2817,Z3955⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3982,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z952,Z2029,Z2859⟩,⟨⟨(R u7 Z303 7),Z4112,(R u7 Z303 7),(R u7 Z303 7)⟩,(R u71 Z1172 71),Z2262,(R u57 Z3117 57)⟩,⟨Z477,(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z2482 u110 110),Z3443⟩,⟨(R (R Z728 u16 16) u143 143),Z1818,(R (R Z2694 u114 114) u124 124),Z3896⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4005 u22 22),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1000,(R u57 Z2076 57),Z2910⟩,⟨⟨(R u71 Z331 71),Z4132,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u96 Z1219 96),Z2333,(R (R Z3232 u64 64) u191 191)⟩,⟨Z519,(R u96 Z1588 96),(R (R (R u50 Z2562 50) u58 58) u178 178),Z3601⟩,⟨(R u96 (R u80 Z801 80) 96),Z1869,Z2753,Z3919⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4042,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u93 Z1051 93),(R (R Z2142 u58 58) u170 170),(R u121 Z2934 121)⟩,⟨⟨(R u1 Z389 1),Z4160,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u121 (R u93 Z1274 93) 121),Z2383,(R u96 Z3300 96)⟩,⟨(R (R (R (R Z571 u16 16) u28 28) u44 44) u140 140),Z1659,Z2638,Z3645⟩,⟨(R u65 Z856 65),(R u101 Z1899 101),(R Z2800 u114 114),Z3939⟩⟩,⟨⟨⟨Z164,Z4090,Z164,Z164⟩,Z1129,(R (R Z2194 u44 44) u171 171),(R u57 Z3011 57)⟩,⟨(R u26 Z446 26),(R (R Z1365 u28 28) u155 155),Z2424,Z3351⟩,⟨(R u93 Z644 93),Z1749,(R u60 Z2655 60),Z3746⟩,⟨Z919,(R Z1957 u110 110),Z2830,Z3960⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3988,(R u65 Z23 65),(R u65 Z23 65)⟩,Z966,Z2049,(R (R Z2880 u64 64) u184 184)⟩,⟨⟨(R u7 Z311 7),Z4116,(R u7 Z311 7),(R u7 Z311 7)⟩,Z1182,(R Z2275 u124 124),(R u30 Z3168 30)⟩,⟨(R Z489 u90 90),Z1553,(R u57 (R u50 Z2497 50) 57),Z3500⟩,⟨(R u80 (R u71 Z740 71) 80),(R (R Z1839 u44 44) u164 164),Z2700,Z3900⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4009 u22 22),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1011,(R u121 Z2093 121),(R u57 Z2921 57)⟩,⟨⟨(R u7 Z335 7),Z4138,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u96 Z1223 96),Z2341,(R (R Z3236 u64 64) u191 191)⟩,⟨Z526,(R u93 Z1592 93),(R (R (R u50 Z2567 50) u58 58) u178 178),Z3608⟩,⟨(R u80 Z806 80),(R u37 Z1876 37),(R u50 Z2764 50),Z3923⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4048,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u93 Z1064 93),(R Z2165 u110 110),(R u121 Z2942 121)⟩,⟨⟨(R Z410 u137 137),Z4167,(R Z410 u137 137),(R Z410 u137 137)⟩,(R u121 (R u93 Z1280 93) 121),Z2389,(R u96 Z3310 96)⟩,⟨(R u80 Z579 80),(R u37 (R u1 Z1678 1) 37),Z2643,Z3665⟩,⟨(R u50 Z868 50),(R u37 Z1906 37),(R Z2804 u114 114),Z3946⟩⟩,⟨⟨⟨Z183,Z4096,Z183,Z183⟩,(R u7 Z1139 7),Z2218,(R u57 Z3015 57)⟩,⟨(R u26 Z452 26),Z1390,Z2435,Z3382⟩,⟨(R u30 Z671 30),(R Z1759 u114 114),(R u50 Z2660 50),Z3754⟩,⟨Z926,(R u37 (R u7 Z1973 7) 37),Z2836,Z3967⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3992,(R u65 Z32 65),(R u65 Z32 65)⟩,Z973,Z2055,Z2886⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4122,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R (R Z1206 u22 22) u32 32),(R u37 Z2284 37),(R (R Z3205 u110 110) u125 125)⟩,⟨Z496,(R (R Z1577 u29 29) u32 32),(R u121 Z2529 121),Z3519⟩,⟨(R u71 Z749 71),Z1846,(R u37 Z2716 37),Z3906⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4015 u22 22),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1019,(R u121 Z2106 121),(R u57 Z2925 57)⟩,⟨⟨(R u7 Z344 7),Z4143,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1227,Z2345,(R Z3260 u125 125)⟩,⟨Z540,(R u96 (R u80 Z1638 80) 96),Z2604,Z3613⟩,⟨(R Z833 u145 145),(R u37 (R Z1888 u5 5) 37),(R Z2777 u22 22),Z3929⟩⟩,⟨⟨⟨Z155,Z4082,Z155,Z155⟩,Z1109,(R Z2169 u110 110),(R u121 Z2978 121)⟩,⟨(R u65 Z424 65),(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),Z2404,Z3319⟩,⟨Z599,(R u101 (R u65 Z1704 65) 101),Z2647,Z3689⟩,⟨(R u50 Z880 50),(R u37 Z1911 37),Z2808,Z3950⟩⟩,⟨⟨⟨Z189,Z4102,Z189,Z189⟩,(R u7 Z1149 7),Z2222,(R u121 Z3039 121)⟩,⟨(R u26 Z456 26),(R u96 Z1425 96),(R (R (R (R Z2458 u16 16) u44 44) u64 64) u176 176),Z3388⟩,⟨Z683,Z1773,(R u60 Z2664 60),Z3820⟩,⟨Z938,(R u101 (R u71 Z1999 71) 101),Z2843,Z3971⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3978,(R u1 Z7 1),(R u1 Z7 1)⟩,Z947,Z2026,Z2855⟩,⟨⟨Z293,Z4107,Z293,Z293⟩,(R u71 Z1167 71),Z2256,(R u57 Z3110 57)⟩,⟨Z467,(R u93 Z1490 93),Z2469,Z3427⟩,⟨(R u7 Z722 7),Z1813,Z2680,Z3866⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4000 u22 22),(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R Z995 u28 28) u148 148),(R u57 Z2067 57),Z2907⟩,⟨⟨(R u71 Z327 71),Z4129,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u96 Z1213 96),(R (R Z2325 u110 110) u125 125),Z3211⟩,⟨Z509,(R u96 Z1584 96),(R u50 Z2554 50),Z3550⟩,⟨(R u96 (R u80 Z796 80) 96),Z1866,(R u101 Z2742 101),Z3915⟩⟩,⟨⟨⟨Z88,Z4039,Z88,Z88⟩,Z1036,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z2930 121)⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4151,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,(R u57 (R u26 Z1245 26) 57),Z2353,(R u96 Z3294 96)⟩,⟨(R (R (R Z567 u16 16) u28 28) u140 140),(R u96 (R u80 Z1651 80) 96),(R Z2618 u179 179),Z3639⟩,⟨(R u65 Z849 65),(R u101 Z1895 101),Z2794,Z3936⟩⟩,⟨⟨⟨Z160,Z4087,Z160,Z160⟩,(R Z1126 u94 94),Z2188,(R u60 (R u57 Z3002 57) 60)⟩,⟨Z441,(R (R Z1362 u28 28) u155 155),Z2418,Z3325⟩,⟨(R u93 Z635 93),(R u50 Z1729 50),(R u60 Z2652 60),Z3706⟩,⟨(R (R Z915 u90 90) u114 114),(R u101 Z1937 101),Z2821,Z3956⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3985,(R u65 Z19 65),(R u65 Z19 65)⟩,Z958,Z2031,Z2862⟩,⟨⟨(R u7 Z304 7),Z4113,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u71 Z1174 71),Z2264,Z3158⟩,⟨Z481,(R (R (R u93 Z1498 93) u94 94) u125 125),Z2488,Z3445⟩,⟨(R u80 (R u71 Z733 71) 80),Z1822,(R (R Z2695 u114 114) u124 124),Z3897⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4006 u22 22),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1001,(R u57 Z2080 57),Z2911⟩,⟨⟨(R u71 Z332 71),Z4133,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1220,Z2335,(R (R Z3233 u64 64) u191 191)⟩,⟨Z522,(R u96 Z1589 96),(R (R (R u50 Z2563 50) u58 58) u178 178),Z3602⟩,⟨(R u80 Z802 80),Z1870,(R u50 Z2754 50),Z3920⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4043,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u93 Z1054 93),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z2936 121)⟩,⟨⟨(R u1 Z396 1),Z4161,(R u1 Z396 1),(R u1 Z396 1)⟩,(R u121 Z1276 121),Z2385,Z3304⟩,⟨(R (R (R (R Z572 u16 16) u28 28) u44 44) u140 140),(R u37 (R u1 Z1666 1) 37),Z2639,Z3651⟩,⟨Z859,(R u101 Z1901 101),(R Z2801 u114 114),Z3940⟩⟩,⟨⟨⟨Z179,Z4093,Z179,Z179⟩,(R u7 Z1132 7),(R (R Z2195 u44 44) u171 171),(R u57 Z3012 57)⟩,⟨Z447,(R (R Z1366 u28 28) u155 155),Z2427,Z3352⟩,⟨(R Z647 u69 69),Z1751,(R u60 Z2656 60),Z3749⟩,⟨Z921,Z1958,Z2832,(R Z3961 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3989,(R u65 Z25 65),(R u65 Z25 65)⟩,Z969,Z2051,(R (R Z2881 u64 64) u184 184)⟩,⟨⟨(R u7 Z312 7),Z4117,(R u7 Z312 7),(R u7 Z312 7)⟩,Z1189,Z2276,(R u30 Z3178 30)⟩,⟨(R Z490 u90 90),Z1571,(R u57 Z2499 57),Z3501⟩,⟨(R u71 Z742 71),(R (R Z1842 u44 44) u164 164),(R u37 Z2703 37),(R Z3901 u22 22)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4010 u22 22),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1016,(R u121 Z2096 121),(R u57 Z2922 57)⟩,⟨⟨(R u7 Z338 7),Z4139,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1224,Z2342,Z3245⟩,⟨Z529,(R u93 Z1595 93),Z2594,Z3609⟩,⟨(R u1 Z814 1),(R u37 Z1879 37),(R u50 Z2765 50),Z3924⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4049,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u93 Z1067 93),(R Z2166 u110 110),(R u121 Z2943 121)⟩,⟨(R u65 Z415 65),(R u30 (R u26 Z1293 26) 30),Z2392,(R Z3311 u124 124)⟩,⟨Z587,(R u101 (R u65 Z1692 65) 101),Z2644,Z3666⟩,⟨(R u50 (R u26 Z873 26) 50),(R u37 Z1907 37),(R Z2805 u114 114),Z3947⟩⟩,⟨⟨⟨Z184,Z4099,Z184,Z184⟩,(R u7 Z1143 7),Z2219,(R u121 Z3036 121)⟩,⟨Z453,Z1391,Z2437,Z3384⟩,⟨(R (R Z674 u16 16) u142 142),(R Z1761 u114 114),(R u60 (R u50 Z2661 50) 60),Z3756⟩,⟨Z928,(R u37 (R u7 Z1974 7) 37),Z2837,Z3968⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3994,(R u65 Z33 65),(R u65 Z33 65)⟩,Z976,Z2056,Z2890⟩,⟨⟨(R u71 Z319 71),Z4123,(R u71 Z319 71),(R u71 Z319 71)⟩,(R (R Z1208 u22 22) u32 32),(R Z2299 u173 173),(R (R Z3206 u94 94) u125 125)⟩,⟨Z497,(R u96 (R u93 Z1580 93) 96),(R Z2537 u114 114),Z3521⟩,⟨(R u71 Z751 71),Z1852,(R Z2722 u181 181),Z3911⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4016 u22 22),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1020,Z2117,(R u57 Z2926 57)⟩,⟨⟨(R u71 Z361 71),Z4145,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u96 Z1228 96),Z2346,(R Z3261 u125 125)⟩,⟨Z541,(R u96 Z1639 96),Z2606,Z3632⟩,⟨(R u65 Z840 65),(R u101 Z1889 101),Z2781,Z3930⟩⟩,⟨⟨⟨Z156,Z4083,Z156,Z156⟩,Z1112,Z2170,(R (R (R Z2998 u90 90) u114 114) u124 124)⟩,⟨(R u65 Z427 65),Z1341,Z2408,Z3321⟩,⟨(R (R Z623 u5 5) u29 29),Z1712,(R u50 Z2648 50),Z3690⟩,⟨(R u50 (R u26 Z884 26) 50),(R u37 Z1913 37),Z2811,Z3951⟩⟩,⟨⟨⟨Z287,Z4103,Z287,Z287⟩,(R Z1151 u151 151),Z2250,(R u121 Z3040 121)⟩,⟨(R u26 Z457 26),(R u96 Z1426 96),(R (R (R Z2459 u16 16) u64 64) u176 176),Z3390⟩,⟨(R (R Z703 u94 94) u110 110),Z1787,(R u60 Z2665 60),Z3823⟩,⟨Z940,(R u101 (R u71 Z2000 71) 101),Z2845,Z3972⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2292839 ok2292839)
