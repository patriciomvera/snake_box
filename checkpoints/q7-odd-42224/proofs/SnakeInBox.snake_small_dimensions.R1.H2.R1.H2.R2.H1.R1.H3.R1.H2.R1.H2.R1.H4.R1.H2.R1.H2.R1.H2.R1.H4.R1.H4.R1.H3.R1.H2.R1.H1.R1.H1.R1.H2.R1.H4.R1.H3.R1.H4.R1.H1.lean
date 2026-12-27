import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1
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
private def s2472822 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 15436144742) (lf 155653) (lf 155653)) (lf 6778363941) (lf 8412670172895966150788) (lf 1080992019110461640)) (node (node (lf 95117487743109) (lf 105565330604086) (lf 95117487743109) (lf 95117487743109)) (lf 11611234467) (lf 1712209) (lf 1974385)) (node (node (lf 30238247673875) (lf 17047388286) (lf 30238247673875) (lf 30238247673875)) (lf 132504104607913) (lf 1008925627905638552) (lf 8523833435)) (node (lf 2080595991) (lf 11732696719620923834398) (lf 15772475619) (lf 3326257))) (node (node (node (lf 4630585349) (lf 123155503644696) (lf 4630585349) (lf 4630585349)) (lf 56627600613411) (lf 468418346611163144) (lf 62129722712165)) (node (node (lf 927837191354318982) (lf 13893107776) (lf 927837191354318982) (lf 927837191354318982)) (lf 1062946280693858444) (lf 8855446076609906966728) (lf 9445818464107210014896)) (node (lf 100615985488019) (lf 1499191) (lf 1843405) (lf 1153061708850118846)) (node (lf 1318945) (lf 140200551833775) (lf 9003074083391570215076) (lf 3162443))) (node (node (node (lf 73735) (lf 123155772080156) (lf 73735) (lf 73735)) (lf 127005875364007) (lf 1679555) (lf 132507057823949)) (node (node (lf 14027071633) (lf 15033172035) (lf 14027071633) (lf 14027071633)) (lf 16040583343) (lf 14295916741) (lf 2007267)) (node (lf 88520954929289) (lf 9076653869361651925158) (lf 140202833862871) (lf 3187075)) (node (lf 123708011454623) (lf 869299194036617376) (lf 9076843046387410583718) (lf 3309935))) (node (node (node (lf 79791760605864921497911300) (lf 126455112319016) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 101716705222823) (lf 15906513101) (lf 69826572574767)) (node (node (lf 1946329107) (lf 139651399532616) (lf 1946329107) (lf 1946329107)) (lf 91880723694654925561987088) (lf 8191327264458147414166) (lf 974935)) (node (lf 14698127515) (lf 12752142490) (lf 15101272273) (lf 3244303)) (node (lf 11476983971) (lf 55530505183301) (lf 7047258185) (lf 12886007872)))) (node (node (node (node (lf 1335429) (lf 17046757502) (lf 1335429) (lf 1335429)) (lf 125905692565667) (lf 98531217785703672605851654) (lf 1080992018976014504)) (node (node (lf 918820095555379332) (lf 13893025846) (lf 918820095555379332) (lf 918820095555379332)) (lf 15771984035) (lf 62128917192777) (lf 508967238281003088)) (node (node (lf 47832447000599) (lf 131955757547606) (lf 47832447000599) (lf 47832447000599)) (lf 450611) (lf 1827035) (lf 2007277)) (node (lf 6375858207) (lf 12953575583) (lf 1876069) (lf 3326269))) (node (node (node (lf 2508919334607006007301) (lf 139648178307096) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 30239724199971) (lf 128107668971721) (lf 62129722662957)) (node (node (lf 3288473609) (lf 125357211287616) (lf 3288473609) (lf 3288473609)) (lf 7449485359) (lf 1728595) (lf 9445818463007429755056)) (node (lf 7895918115861830975622) (lf 531458844581576742) (lf 1745053) (lf 17249067249)) (node (lf 53328528777241) (lf 4362592305) (lf 61029808136231) (lf 3293515))) (node (node (node (lf 1122439) (lf 139648446742556) (lf 1122439) (lf 1122439)) (lf 1384489) (lf 1925327) (lf 132507057627309)) (node (node (lf 1543675923) (lf 15435874371) (lf 1543675923) (lf 1543675923)) (lf 35737416622121) (lf 14295802005) (lf 2023635)) (node (lf 119309428072601) (lf 9076653868811560468630) (lf 140202699579551) (lf 3260675)) (node (lf 123708011454621) (lf 9445602264933327044768) (lf 62129454243941) (lf 3219847))) (node (node (node (lf 110511187370117) (lf 105564659515436) (lf 110511187370117) (lf 110511187370117)) (lf 128104984289445) (lf 1941709) (lf 132507192090855)) (node (node (lf 1946329093) (lf 15033172047) (lf 1946329093) (lf 1946329093)) (lf 106114751783085) (lf 9076798001593970114710) (lf 8523800631)) (node (lf 981871590655615122) (lf 532509) (lf 141302345441489) (lf 3178773)) (node (lf 8338730055520019054755) (lf 117111747322053) (lf 62129453998121) (lf 13422878792)))) (node (node (node (node (lf 1335443) (lf 100065759117336) (lf 1335443) (lf 1335443)) (lf 125905692565637) (lf 8486430125394151096454) (lf 7449960491)) (node (node (lf 1302673) (lf 125356540198966) (lf 1302673) (lf 1302673)) (lf 7315267629) (lf 101553310987325458780586000) (lf 508966138500743216)) (node (node (lf 84022336846697872777953286) (lf 131956428636256) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 3691405331) (lf 14967070875) (lf 69826438225983)) (node (lf 12819112095) (lf 140200686117047) (lf 468429893160960036) (lf 3178821))) (node (node (node (lf 13221568645) (lf 105563585773596) (lf 13221568645) (lf 13221568645)) (lf 88859811120685952352403462) (lf 8560226109437932765320) (lf 13429720636300764741676)) (node (node (lf 5436219409) (lf 13422362691) (lf 5436219409) (lf 5436219409)) (lf 11879702695) (lf 14430150867) (lf 1007715)) (node (lf 13745439023113) (lf 105015777091751) (lf 53332690034775) (lf 141304358904001)) (node (lf 53328528744465) (lf 35738289045536) (lf 4353927054535982366758) (lf 3342673))) (node (node (node (lf 1122313) (lf 11274838056) (lf 1122313) (lf 1122313)) (lf 468400752277372964) (lf 1053962173398220994) (lf 15906480301)) (node (node (lf 10403111059) (lf 17046683715) (lf 10403111059) (lf 10403111059)) (lf 26941055115281) (lf 52232641372183) (lf 1728691)) (node (lf 7969822190145161576596) (lf 106115288604825) (lf 1843297) (lf 3350935)) (node (lf 123708011454609) (lf 581699) (lf 7584161895) (lf 10469212167))) (node (node (node (lf 110512261177481) (lf 13892943916) (lf 110512261177481) (lf 110512261177481)) (lf 8560118009301034123428) (lf 663631) (lf 132507192058031)) (node (node (lf 86321931657349) (lf 16107823216) (lf 86321931657349) (lf 86321931657349)) (lf 132504104607919) (lf 123709622509769) (lf 17114783975)) (node (lf 144131132739452940) (lf 1564735) (lf 6913040483) (lf 3277083)) (node (lf 55528088969251) (lf 117111478853765) (lf 128108608659625) (lf 1736711)))) (node (node (node (node (lf 1089541) (lf 109961363914776) (lf 1089541) (lf 1089541)) (lf 1026915284114751620) (lf 40136939708425) (lf 16040943787)) (node (node (lf 1433735) (lf 12885450816) (lf 1433735) (lf 1433735)) (lf 792728653582860428) (lf 132506252353737) (lf 132507192074417)) (node (node (lf 118207768879251) (lf 139653278580836) (lf 118207768879251) (lf 118207768879251)) (lf 1466531) (lf 14698586269) (lf 572024230268092478)) (node (lf 14966579355) (lf 12819292319) (lf 9003074085041039229124) (lf 3342661))) (node (node (node (lf 11074183301) (lf 10469629980) (lf 11074183301) (lf 11074183301)) (lf 127005338443943) (lf 745549) (lf 15906726117)) (node (node (lf 10805715081) (lf 1736771) (lf 10805715081) (lf 10805715081)) (lf 12819226795) (lf 14430134419) (lf 811059)) (node (lf 17593863946248) (lf 135802505322663) (lf 69825498701855) (lf 17248821441)) (node (lf 87046201075363972919820304) (lf 141300197744801) (lf 131407143297191) (lf 3195245))) (node (node (node (lf 40134926016521) (lf 14228455464) (lf 40134926016521) (lf 40134926016521)) (lf 97318121824421) (lf 5436448781) (lf 69826572574827)) (node (node (lf 7748434236364146507923) (lf 117661166649416) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 35737416572945) (lf 531476438915268630) (lf 16443547861)) (node (lf 1270064574955216914) (lf 12819259563) (lf 53332622835744) (lf 3326217)) (node (lf 11208532131) (lf 1630403) (lf 7047274537) (lf 11543830572))) (node (node (node (lf 7379454313395251101828) (lf 125355869110316) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 8560118009301034107016) (lf 1712335) (lf 140203773452463)) (node (node (lf 954848893111279762) (lf 15034122336) (lf 954848893111279762) (lf 954848893111279762)) (lf 106114751766673) (lf 123709622493337) (lf 16577781943)) (node (lf 1302559) (lf 69823350956079) (lf 6913024035) (lf 3309863)) (node (lf 55528357437477) (lf 125908377182341) (lf 132506789388489) (lf 15033491552))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 16107044871) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 6778298373) (lf 1630279) (lf 1080992019110461608)) (node (node (lf 95118293082253) (lf 12214362166) (lf 95118293082253) (lf 95118293082253)) (lf 129204227498147) (lf 53331750395977) (lf 62129856946257)) (node (node (lf 47830433718291) (lf 123159664394326) (lf 47830433718291) (lf 47830433718291)) (lf 132503030800529) (lf 1008925627771322520) (lf 1702429936633856090)) (node (lf 6375596059) (lf 11732696719070564040734) (lf 15504007331) (lf 3195197))) (node (node (node (lf 2483200005) (lf 125354526933016) (lf 2483200005) (lf 2483200005)) (lf 30239724216359) (lf 468418346611146760) (lf 62129722712109)) (node (node (lf 1187857) (lf 14228652096) (lf 1187857) (lf 1187857)) (lf 1433647) (lf 8265082710607389065360) (lf 8892402629997261095088)) (node (lf 118209782145171) (lf 34638307680279) (lf 1843357) (lf 1153061708849987774)) (node (lf 53328528793629) (lf 140200551833759) (lf 9003074085041038983332) (lf 3195211))) (node (node (node (lf 188423) (lf 125354795368476) (lf 188423) (lf 188423)) (lf 6715398561535624495238) (lf 1794253) (lf 132507057823917)) (node (node (lf 14027202705) (lf 15033983072) (lf 14027202705) (lf 14027202705)) (lf 1450033) (lf 14295916693) (lf 2007251)) (node (lf 119307817394327) (lf 9076653869361651925142) (lf 123710025162911) (lf 3195139)) (node (lf 88521223381137) (lf 1153027620231119024) (lf 9076870068535266164902) (lf 3342703))) (node (node (node (lf 84122371432581) (lf 131952670539816) (lf 84122371432581) (lf 84122371432581)) (lf 97318121824393) (lf 1679557) (lf 69826438291503)) (node (node (lf 15944596496389) (lf 1736783) (lf 15944596496389) (lf 15944596496389)) (lf 91882494582086001678942224) (lf 9076798002144061571222) (lf 974903)) (node (lf 10671579283) (lf 12752076954) (lf 15101272225) (lf 3260687)) (node (lf 12013854883) (lf 55530236715013) (lf 7047258153) (lf 1597447)))) (node (node (node (node (lf 1597573) (lf 85772107743256) (lf 1597573) (lf 1597573)) (lf 95119098552453) (lf 98531217821735768159698950) (lf 1925227)) (node (node (lf 918828892453707908) (lf 14228570166) (lf 918828892453707908) (lf 918828892453707908)) (lf 1053937981860438178) (lf 53331750363153) (lf 508967238281003056)) (node (node (lf 47830836371475) (lf 139652339056726) (lf 47830836371475) (lf 47830836371475)) (lf 417827) (lf 1794259) (lf 17181868268)) (node (lf 3468267126628559306774) (lf 17114341567) (lf 59930162274341) (lf 3211583))) (node (node (node (lf 9463472261) (lf 92369446043676) (lf 9463472261) (lf 9463472261)) (lf 56628540137507) (lf 128107668906121) (lf 62129722466349)) (node (node (lf 5435957257) (lf 126456722931776) (lf 5435957257) (lf 5435957257)) (lf 4228243495) (lf 6107619411) (lf 1007735)) (node (lf 7896026205551422750854) (lf 531458844581576726) (lf 1679517) (lf 17249067233)) (node (lf 53328528777233) (lf 4362592289) (lf 4353927054535982596166) (lf 3342667))) (node (node (node (lf 1237127) (lf 94569274638376) (lf 1237127) (lf 1237127)) (lf 26940786663461) (lf 1794243) (lf 15906676941)) (node (node (lf 10403094675) (lf 15436636262) (lf 10403094675) (lf 10403094675)) (lf 62125695688745) (lf 9002984002601856041108) (lf 2023603)) (node (lf 119309428007049) (lf 106115288719529) (lf 8265145767599913156766) (lf 3285391)) (node (lf 106113677861009) (lf 1153027619828400288) (lf 7047274597) (lf 3309947))) (node (node (node (lf 110512261111941) (lf 11543273516) (lf 110512261111941) (lf 110512261111941)) (lf 128105521160357) (lf 1679501) (lf 140203907735787)) (node (node (lf 10182728842672787832836) (lf 15034081376) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 132503030849709) (lf 123709622509781) (lf 7986798679)) (node (lf 1286173) (lf 4362444829) (lf 123709622460577) (lf 3211543)) (node (lf 1351717) (lf 125907840344261) (lf 7047028777) (lf 1695751)))) (node (node (node (node (lf 1597587) (lf 105563317338136) (lf 1597587) (lf 1597587)) (lf 774711505958748292) (lf 8486466157489704943750) (lf 16040960235)) (node (node (lf 1433745) (lf 126456051843126) (lf 1433745) (lf 1433745)) (lf 95119232770189) (lf 101553901283135817486237712) (lf 132507192107241)) (node (node (lf 84023517438318590189256710) (lf 139653010145376) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1499315) (lf 14698569883) (lf 572024230805094494)) (node (lf 14966595743) (lf 140200686117039) (lf 486444291670442020) (lf 3195205))) (node (node (node (lf 10000375941) (lf 10469531676) (lf 10000375941) (lf 10000375941)) (lf 100616656707747) (lf 8560262138234951729288) (lf 132507057873125)) (node (node (lf 9731940489) (lf 13423370312) (lf 9731940489) (lf 9731940489)) (lf 12819243183) (lf 14698586323) (lf 1007699)) (node (lf 18143619751945) (lf 105015777091735) (lf 69825498701915) (lf 141304358772929)) (node (lf 53330676293657) (lf 106115691389105) (lf 131407277777063) (lf 3277139))) (node (node (node (lf 22541666164741) (lf 13087604776) (lf 22541666164741) (lf 22541666164741)) (lf 468396903785332744) (lf 1679437) (lf 8855504637150434525356)) (node (node (lf 12013723795) (lf 17047249022) (lf 12013723795) (lf 12013723795)) (lf 62125695672361) (lf 531476438915366982) (lf 1108019663920054450)) (node (lf 7969822186296669536392) (lf 105565532897448) (lf 53332689952801) (lf 3178761)) (node (lf 8264866511433774596240) (lf 680003) (lf 62129454243913) (lf 10470088732))) (node (node (node (lf 110512261243017) (lf 14228488236) (lf 110512261243017) (lf 110512261243017)) (lf 8560081976655523119240) (lf 647239) (lf 140203907735727)) (node (node (lf 117108525703317) (lf 17046683727) (lf 117108525703317) (lf 117108525703317)) (lf 106114751766697) (lf 123709622509721) (lf 17114783959)) (node (lf 10805813403) (lf 35738356211759) (lf 7181475939) (lf 3178785)) (node (lf 6778298403) (lf 125907571875973) (lf 132506789404873) (lf 1736839)))) (node (node (node (node (lf 872488965) (lf 13892780056) (lf 872488965) (lf 872488965)) (lf 1026915284316102788) (lf 44535120453641) (lf 15772442795)) (node (node (lf 1433759) (lf 13087801408) (lf 1433759) (lf 1433759)) (lf 1062946280693907620) (lf 123709085524113) (lf 132507191877809)) (node (node (lf 100615985504407) (lf 131956831289446) (lf 100615985504407) (lf 100615985504407)) (lf 1466515) (lf 1794205) (lf 572022031244836926)) (node (lf 12819095703) (lf 17114325175) (lf 9003074085041039229092) (lf 3211591))) (node (node (node (lf 13221798021) (lf 13892812828) (lf 13221798021) (lf 13221798021)) (lf 127005875314855) (lf 876621) (lf 130307900350637)) (node (node (lf 11879456905) (lf 1736899) (lf 11879456905) (lf 11879456905)) (lf 16040452267) (lf 14698569875) (lf 679987)) (node (lf 17593863929864) (lf 135802505322647) (lf 69825364451359) (lf 141303419248833)) (node (lf 88521357631641) (lf 141300197695665) (lf 9076870068535266394310) (lf 3342701))) (node (node (node (lf 40134926082057) (lf 117659019165736) (lf 40134926082057) (lf 40134926082057)) (lf 101716168335525) (lf 7315497029) (lf 62129856929839)) (node (node (lf 1220629) (lf 125357748158536) (lf 1220629) (lf 1220629)) (lf 62126769446953) (lf 122610110881943) (lf 2023543)) (node (lf 87421711769747) (lf 12819194011) (lf 53332622835744) (lf 3178765)) (node (lf 11476967587) (lf 1728707) (lf 57731273269289) (lf 12214255623))) (node (node (node (lf 24740957888517) (lf 126455380754476) (lf 24740957888517) (lf 24740957888517)) (lf 1342130966160048171) (lf 1695943) (lf 8855513644349823500462)) (node (node (lf 954848892909928580) (lf 15302557796) (lf 954848892909928580) (lf 954848892909928580)) (lf 132504104607917) (lf 119311307448473) (lf 16577650871)) (node (lf 2214846487) (lf 69823216672815) (lf 15504023779) (lf 3195179)) (node (lf 2751766533) (lf 8412670172896167502018) (lf 132506789388457) (lf 15301640199))))) (node (node (node (node (node (lf 1106053) (lf 16107233392) (lf 1106053) (lf 1106053)) (lf 95119098552483) (lf 56630687899719) (lf 1049465172316979368)) (node (node (lf 95118293049477) (lf 13087719478) (lf 95118293049477) (lf 95118293049477)) (lf 15772000427) (lf 62128917192781) (lf 62129856946225)) (node (node (lf 30238650343447) (lf 125358687682646) (lf 30238650343447) (lf 30238650343447)) (lf 132504104607889) (lf 8255168603) (lf 17248985325)) (node (lf 4228112407) (lf 12953575607) (lf 15772442787) (lf 3277117))) (node (node (node (lf 4630683653) (lf 126454038577176) (lf 4630683653) (lf 4630683653)) (lf 56628003282983) (lf 110514274869385) (lf 59930565189677)) (node (node (lf 1140957193) (lf 117660629778496) (lf 1140957193) (lf 1140957193)) (lf 3288719399) (lf 8855378520966094717072) (lf 9445818464107209818288)) (node (lf 118209782210711) (lf 34638307581975) (lf 1745101) (lf 1153061708313116862)) (node (lf 53328528793625) (lf 9371810785588483047582) (lf 1892455) (lf 3244363))) (node (node (node (lf 319495) (lf 126454307012636) (lf 319495) (lf 319495)) (lf 8486285992611741450374) (lf 1925325) (lf 16175177933)) (node (node (lf 7674638256168252833928) (lf 15301640259) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 26941189365801) (lf 14564368581) (lf 2007219)) (node (lf 119307280507017) (lf 9076626847213796245654) (lf 140202833862815) (lf 3227907)) (node (lf 106113677893785) (lf 1153027620231119008) (lf 9076870067985174806694) (lf 3252619))) (node (node (node (lf 92918464454789) (lf 139649252048936) (lf 92918464454789) (lf 92918464454789)) (lf 128104984289447) (lf 15906480325) (lf 110620845065368920025317422)) (node (node (lf 1946361877) (lf 1736911) (lf 1946361877) (lf 1946361877)) (lf 91882494649641645491191824) (lf 9076770979996205891734) (lf 8523800679)) (node (lf 14698143899) (lf 11946770586) (lf 17248821457) (lf 3293455)) (node (lf 15235080355) (lf 11953832472922519257092) (lf 7584161865) (lf 1105987)))) (node (node (node (node (lf 1204359) (lf 92369177608216) (lf 1204359) (lf 1204359)) (lf 125905692598437) (lf 127008023060679) (lf 7449976939)) (node (node (lf 9961593105864873607174) (lf 117659958689846) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1417261) (lf 62127843385361) (lf 4169459615997977296944)) (node (node (lf 47832446984211) (lf 125359358771296) (lf 47832446984211) (lf 47832446984211)) (lf 417811) (lf 1794203) (lf 2089087)) (node (lf 10805829787) (lf 106115691372719) (lf 486445941139456068) (lf 3277119))) (node (node (node (lf 10000343173) (lf 94568469331996) (lf 10000343173) (lf 10000343173)) (lf 56628540203047) (lf 8560262142083443769540) (lf 59930162339885)) (node (node (lf 3288604689) (lf 131954281152576) (lf 3288604689) (lf 3288604689)) (lf 7449468967) (lf 5839151123) (lf 974947)) (node (lf 1253401) (lf 531454995955236886) (lf 1008926177527169180) (lf 17249067201)) (node (lf 53330676293661) (lf 35738356162593) (lf 4353927054535982596134) (lf 3178833))) (node (node (node (lf 1368199) (lf 100066832859176) (lf 1368199) (lf 1368199)) (lf 26940786663433) (lf 1925315) (lf 15906676909)) (node (node (lf 12013707411) (lf 16107044931) (lf 12013707411) (lf 12013707411)) (lf 62126769446959) (lf 1761367) (lf 1859795)) (node (lf 6789122479188201341064) (lf 106115288719513) (lf 9371954918371161129118) (lf 3293443)) (node (lf 123705863905425) (lf 1597507) (lf 57731273498697) (lf 10200743943))) (node (node (node (lf 92919001391241) (lf 13087637548) (lf 92919001391241) (lf 92919001391241)) (lf 128105521225897) (lf 15906480269) (lf 132507192090799)) (node (node (lf 86321931657363) (lf 15302516836) (lf 86321931657363) (lf 86321931657363)) (lf 106114751783081) (lf 119311441764553) (lf 7986798647)) (node (lf 1946378261) (lf 368669) (lf 9445746397715736690848) (lf 3277079)) (node (lf 24741763391523) (lf 112713432342661) (lf 132506789404901) (lf 1105999)))) (node (node (node (node (lf 1597603) (lf 10201096216) (lf 1597603) (lf 1597603)) (lf 1026915284316102818) (lf 1646665) (lf 15906726115)) (node (node (lf 1695889) (lf 131953610063926) (lf 1695889) (lf 1695889)) (lf 130304007577765) (lf 132505178579145) (lf 132507192107185)) (node (node (lf 87421443301523) (lf 126459138850916) (lf 87421443301523) (lf 87421443301523)) (lf 12282388643) (lf 1843419) (lf 572024230805094462)) (node (lf 10671579287) (lf 140200686117023) (lf 486445941139210276) (lf 3227973))) (node (node (node (lf 11074117765) (lf 13087506460) (lf 11074117765) (lf 11074117765)) (lf 127004935774371) (lf 8560262142083443769480) (lf 16175177963)) (node (node (lf 10805715085) (lf 1695811) (lf 10805715085) (lf 10805715085)) (lf 16040468655) (lf 14295916691) (lf 1007667)) (node (lf 17593863946260) (lf 100617327796375) (lf 69825498701911) (lf 17248952545)) (node (lf 53330676293649) (lf 141300197744825) (lf 128108608413863) (lf 3318163))) (node (node (node (lf 40134925950981) (lf 109962437656616) (lf 40134925950981) (lf 40134925950981)) (lf 468400752277372936) (lf 5436448837) (lf 1957999)) (node (node (lf 14161207443) (lf 13893173320) (lf 14161207443) (lf 14161207443)) (lf 62126769446957) (lf 531476438915366934) (lf 2007269)) (node (lf 7969822190145161576584) (lf 101717040758936) (lf 6510329936) (lf 3211529)) (node (lf 2617548835) (lf 811075) (lf 62129454243881) (lf 11275395112))) (node (node (node (lf 6198790635083801870468) (lf 117659287601196) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 8560118005452542083208) (lf 778319) (lf 140203773485287)) (node (node (lf 117108257235077) (lf 17047347326) (lf 117108257235077) (lf 117108257235077)) (lf 97318390276241) (lf 119311441666201) (lf 17114783927)) (node (lf 10537361557) (lf 35738356211743) (lf 6778806307) (lf 3211559)) (node (lf 3020234789) (lf 125908377247941) (lf 132506789404841) (lf 14362402902)))) (node (node (node (node (lf 1409359877) (lf 14228324376) (lf 1409359877) (lf 1409359877)) (lf 1368103) (lf 44535120437257) (lf 1071986469458690218)) (node (node (lf 1695903) (lf 109964048269376) (lf 1695903) (lf 1695903)) (lf 1062946280693907596) (lf 132505178546321) (lf 141303419347177)) (node (node (lf 118208171548823) (lf 139653412798566) (lf 118208171548823) (lf 118208171548823)) (lf 303125) (lf 1843413) (lf 141304358887647)) (node (lf 14966579351) (lf 17114325167) (lf 8707908163813707907236) (lf 3227975))) (node (node (node (lf 7231862348606289805445) (lf 14228357148) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 100617059360931) (lf 12175328519692063703106) (lf 15906726061)) (node (node (lf 14026940553) (lf 14362001475) (lf 14026940553) (lf 14026940553)) (lf 12819226791) (lf 8043744303020015894674) (lf 549504032302579762)) (node (lf 101715094462613) (lf 135801968320663) (lf 123710025195735) (lf 1157564758318907584)) (node (lf 106113677910173) (lf 141300197695649) (lf 9076870068535266394278) (lf 3211631))) (node (node (node (lf 79790579942186610048679940) (lf 123156577386536) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 92919941079177) (lf 14027432133) (lf 69826572574823)) (node (node (lf 15944596496403) (lf 126457259802696) (lf 15944596496403) (lf 15944596496403)) (lf 62125695639569) (lf 122609976533143) (lf 1040503)) (node (lf 10671595675) (lf 12013887643) (lf 6510215200) (lf 3162383)) (node (lf 12013838499) (lf 1859779) (lf 7584161893) (lf 12214919222))) (node (node (node (lf 9887797121270329483268) (lf 131952938975276) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 96218878664867) (lf 1827023) (lf 9372026984762365821102)) (node (node (lf 954848893111279748) (lf 15436775526) (lf 954848893111279748) (lf 954848893111279748)) (lf 132503030833297) (lf 123709622395033) (lf 1144050110474928310)) (node (lf 4228128799) (lf 69823216672799) (lf 15772459235) (lf 3178801)) (node (lf 6778331173) (lf 7822338331541218279556) (lf 128108474212521) (lf 15301927012))))) (node (node (node (node (node (lf 1204357) (lf 17046683655) (lf 1204357) (lf 1204357)) (lf 125905424130211) (lf 98530627489893313900199942) (lf 1080992019110232232)) (node (node (lf 112711552966797) (lf 109963377180726) (lf 112711552966797) (lf 112711552966797)) (lf 15772016811) (lf 53331750395921) (lf 62129856716849)) (node (node (lf 47830836387863) (lf 126458199326806) (lf 47830836387863) (lf 47830836387863)) (lf 8855234388183685070992) (lf 549490837693284378) (lf 2105581)) (node (lf 6375596055) (lf 12953575599) (lf 8634112179769926238370) (lf 3309885))) (node (node (node (lf 4630814725) (lf 131951596797976) (lf 4630814725) (lf 4630814725)) (lf 56628540153895) (lf 128107132035269) (lf 62129722662989)) (node (node (lf 2214731785) (lf 123158187999296) (lf 2214731785) (lf 2214731785)) (lf 4228259887) (lf 8855446076609906966672) (lf 9445818464106941382832)) (node (lf 6715326495144419672198) (lf 279253416822489110) (lf 14295867549) (lf 1148553160883421374)) (node (lf 53330676293663) (lf 1581121) (lf 61029808365639) (lf 3260747))) (node (node (node (lf 581639) (lf 131951865233436) (lf 581639) (lf 581639)) (lf 8486322024707295297670) (lf 1794255) (lf 16175177901)) (node (node (lf 1204243) (lf 15302418532) (lf 1204243) (lf 1204243)) (lf 62125695688749) (lf 14564368533) (lf 2023651)) (node (lf 119309428007061) (lf 9076653869361651826838) (lf 140202699612375) (lf 3252619)) (node (lf 106113677893777) (lf 1153027620231053472) (lf 1908841) (lf 3187075))) (node (node (node (lf 92919001325701) (lf 100067101294636) (lf 92919001325701) (lf 92919001325701)) (lf 97318121808009) (lf 13758931085) (lf 110621361574202983892762670)) (node (node (lf 1677893637) (lf 14362992726) (lf 1677893637) (lf 1677893637)) (lf 97318524526761) (lf 9076798002144061472918) (lf 8523800663)) (node (lf 14698111123) (lf 532525) (lf 15101206689) (lf 3326223)) (node (lf 15235113123) (lf 11953940561512599404548) (lf 7584161833) (lf 1597575)))) (node (node (node (node (lf 1335431) (lf 94568200896536) (lf 1335431) (lf 1335431)) (lf 125905424130181) (lf 7896134315035445444742) (lf 7449960547)) (node (node (lf 1187975) (lf 123157516910646) (lf 1187975) (lf 1187975)) (lf 3288703013) (lf 62128917192721) (lf 508967238012370992)) (node (node (lf 47832447049751) (lf 126458870415456) (lf 47832447049751) (lf 47832447049751)) (lf 3691405347) (lf 14967070931) (lf 69827243663423)) (node (lf 10805829783) (lf 106115691372703) (lf 486445941139456036) (lf 3350935))) (node (node (node (lf 11074084997) (lf 100066027552796) (lf 11074084997) (lf 11074084997)) (lf 88859811084653856798556166) (lf 7969930299079227113608) (lf 13429734148749316948012)) (node (node (lf 5436088337) (lf 139650862661696) (lf 5436088337) (lf 5436088337)) (lf 7449600047) (lf 12470404365078690807826) (lf 974899)) (node (lf 18143619768341) (lf 531458844581478422) (lf 1826911) (lf 141304358904033)) (node (lf 35736342700049) (lf 4362477601) (lf 4353900032388126785574) (lf 3244369))) (node (node (node (lf 1630343) (lf 105564391079976) (lf 1630343) (lf 1630343)) (lf 26940786647049) (lf 1925339) (lf 130307497500845)) (node (node (lf 14161191059) (lf 16107724912) (lf 14161191059) (lf 14161191059)) (lf 35737416605737) (lf 47834326425623) (lf 1859763)) (node (lf 7969714099905612644488) (lf 101717107875993) (lf 9371950412022486253726) (lf 3326211)) (node (lf 123708011454617) (lf 565315) (lf 57731273498665) (lf 10201653272))) (node (node (node (lf 110511187435657) (lf 109962706092076) (lf 110511187435657) (lf 110511187435657)) (lf 6789194545579406164104) (lf 1695823) (lf 140203907735783)) (node (node (lf 117108257235091) (lf 15436734566) (lf 117108257235091) (lf 117108257235091)) (lf 132503030849705) (lf 119311441764505) (lf 7986667575)) (node (lf 2214830101) (lf 173727132516380) (lf 1859683) (lf 3326231)) (node (lf 2751766563) (lf 125908377215173) (lf 128108608659657) (lf 1695879)))) (node (node (node (node (lf 873787397950718084) (lf 13087473688) (lf 873787397950718084) (lf 873787397950718084)) (lf 1026913085091496068) (lf 44535120453701) (lf 15906726059)) (node (node (lf 1302663) (lf 139650191573046) (lf 1302663) (lf 1302663)) (lf 130303739076749) (lf 132505178579089) (lf 141303419363561)) (node (node (lf 100615582834835) (lf 131956697071716) (lf 100615582834835) (lf 100615582834835)) (lf 12282388627) (lf 1794261) (lf 572024230804963390)) (node (lf 12819095707) (lf 12819292335) (lf 125909316706469) (lf 3293509))) (node (node (node (lf 13221601413) (lf 109961632350236) (lf 13221601413) (lf 13221601413)) (lf 100617059377319) (lf 8560262142083443753096) (lf 132507057873069)) (node (node (lf 14026940557) (lf 1695939) (lf 14026940557) (lf 14026940557)) (lf 11745452199) (lf 14698602707) (lf 811091)) (node (lf 13745371906056) (lf 105015642742935) (lf 53332690001951) (lf 17248952513)) (node (lf 87045020344130017658339344) (lf 141300197744817) (lf 127008828350631) (lf 3178861))) (node (node (node (lf 22541666230281) (lf 13892911144) (lf 22541666230281) (lf 22541666230281)) (lf 468400752277356552) (lf 7315529805) (lf 62129856929895)) (node (node (lf 14161240211) (lf 14228717640) (lf 14161240211) (lf 14161240211)) (lf 62125695672337) (lf 531472590289027094) (lf 2007253)) (node (lf 7969822190145161560200) (lf 105565532782744) (lf 6510329888) (lf 3227913)) (node (lf 3615787041520735256611) (lf 1614019) (lf 7047274569) (lf 11543085063))) (node (node (node (lf 7379382255801213173892) (lf 123156845821996) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 8560118009301034123400) (lf 909391) (lf 131407411994799)) (node (node (lf 702645114753925252) (lf 14363033686) (lf 702645114753925252) (lf 702645114753925252)) (lf 132503030833321) (lf 123709622493385) (lf 16577781975)) (node (lf 720662262378037388) (lf 69823350956087) (lf 7181492323) (lf 3227943)) (node (lf 24741763391493) (lf 125907840311429) (lf 128108608430249) (lf 15033171975)))) (node (node (node (node (lf 2483101701) (lf 117657945423896) (lf 2483101701) (lf 2483101701)) (lf 30239321546787) (lf 468418346611163204) (lf 1941613)) (node (node (lf 1695919) (lf 12885549120) (lf 1695919) (lf 1695919)) (lf 1062944631225090188) (lf 132506252353681) (lf 9445818464107210014928)) (node (node (lf 118209782161559) (lf 139654083887216) (lf 118209782161559) (lf 118209782161559)) (lf 3355738132) (lf 15101239453) (lf 1153061708850118878)) (node (lf 14966841503) (lf 17114325151) (lf 9003056068993060733092) (lf 3342663))) (node (node (node (lf 1105927) (lf 117658213859356) (lf 1105927) (lf 1105927)) (lf 127005875298467) (lf 1695949) (lf 16175177957)) (node (node (lf 11879587985) (lf 14362894422) (lf 11879587985) (lf 11879587985)) (lf 16040452263) (lf 14564368595) (lf 2023669)) (node (lf 119307280507029) (lf 7010591510958326464662) (lf 140202833862875) (lf 3162371)) (node (lf 106113677910169) (lf 141300197630113) (lf 8781695141208057757862) (lf 3285391))) (node (node (node (lf 79791760533807327459983364) (lf 125355600674856) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 128104447402149) (lf 1712333) (lf 62129856897071)) (node (node (lf 1677893651) (lf 131954818023496) (lf 1677893651) (lf 1677893651)) (lf 62126769446929) (lf 9076798002144061571270) (lf 974951)) (node (lf 10537361555) (lf 12752142506) (lf 15101321377) (lf 3211535)) (node (lf 15235063971) (lf 1613893) (lf 62129454227497) (lf 12885426183))) (node (node (node (lf 86321394720901) (lf 139649520484396) (lf 86321394720901) (lf 86321394720901)) (lf 11745468587) (lf 1958095) (lf 9372026984762097385646)) (node (node (lf 1237015) (lf 16107864176) (lf 1237015) (lf 1237015)) (lf 106114751733905) (lf 1008925627905638600) (lf 8523833451)) (node (lf 6375612447) (lf 11732417495893667069982) (lf 15369789603) (lf 3309873)) (node (lf 55528088969221) (lf 8412634141899923931268) (lf 132506789159081) (lf 15435874311))))))
set_option maxRecDepth 524288 in
private def p2472822 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd8c1b086cb06322a6c39047738ee6023256bc555082e134a56ac57b0dee17120dbc08d036e1dce3ae87c70ee52b4e23e84790ad9139e113865d0b61138627086c909cd2b4637b840d09cd2b3e3a08790959b0b2c16e838187021e363c6808c8ec71efc3b14acb89a216ba564c1eb1275294e36e8a52958f07f443c4ac586122522561c50d06c12b0637086e31119253624e894c957f020c0bb440187ae100255ec38b078d2aee2f9866f0d4d2ae60d083c6956f0d441e54ab58232138a4e0c3430682046c4e04ab3846e0d02558c5d10bca2372557c50b0a12137a521c6dd14852ab636884e295570e3c1c680a0955308040fa885e92af255c2f585d710c1255e4ab885493130bfc4c443a387420e8c0504aa7823e0552552c06d01892a8e35f871e8b4711fc23c86a684cb09941e0459d8b461b042ce4aa185862a7e2448690942301ac5084a878af62a1a54ec0ff0a5e138a54dc61905152a6636a820f0b352a5e102828105312a5614081e895271afc36082390ce216f2548c303151f01c413b4a8d895614c4269473f8f8e1cfc00147958f8a1e52545c2a50d152a2603982768eaf1f143ab4a878de219bc2dd4a1987b61b0c385850b143126361a5898c950b139427384b70a992a0e17983c2950311ac04447ab8f5610f253fc1fd0bbe095a53ec309065929ee2458420931f0d141a182bd131d29e636685c494ef039409d4a7581fe04d2539c073086529c608281010e8d29be0fe893a94db12242114a6b82121bbc1954a6985f20ba4050493185c224c4046475f8ebe0232533c5710b552996100897294c707f4530c0e5063d297e043829e94bb194451a4a5b84760d0252cc5ed0b35295e244855c94ab048c1a24a538dc6225a3d2c7a50879294608f84e4949f08741284a4d80a2095a525c11f068529261b88340948f06a4522c05b0275290e36f891c9483047c1a78342947f036c0f5831e947b17c42cd4a3b86021aa251cc14104dd28de2ff86a88f4f08cc1a0474b887a1d2c3d34a35810e0a82519c2270b5d28c602d8136945f0fcc2cf4a2d8d62163a515c285053d28a6505820f04ea166c2cf846500620ff2513c5e909121082512c11f0689288e2bd86f7081a17bc2e049498dda2522510c043008a0cb250fc5cf044e094250ec19502d1286e11385db04a5086e189838506c1085610a800904352866234861708a1285e0658a158a1a05a2509c1cb05fe0d441e44383811a0e0c3c6c7630f7e1e32508c20f04e9283e0c98769817e0282075c00301d61cfc3e38768941b15ec1f785ef0b3d282e36c820f07f2167a504c66b140f18d434f4a058cd216042dd4a03896e137a500c11b014127fe184832a84e7086413949fd86ee1c5a177c2ef014127ee2be859893f303d426549f780d20fc421949f5860a0bc405049f3893a02823d0c0bf056a02823a0c7410f4210f24f8c65d0a6a1aaa4f7c5710b1d1c6e20985f7081d1c660cc85110a991aae38d86ab0e3127b635786b50e2d27ae362808313d1269e0e789a693d327744e980a093bb09fc4ee49e785da0f0415e827693cb0fbc2cc49e38cba1a224f0c72d0e15277e3d1843c93bb0e5c1af4935873a24d24edc8a90c7e22b24ecc5410de61c8a4ebc28106c9275618989d382ba0e641b04993870e264a4e8c5350e2d273e43389c310d126ee0c6836106ca06444dd49cd85ce02824e5c39b0685272611b8397067d24fe4208849105a1cac49f49c787260e5405049c584ee076413c49c3870a0d0a4e0c237014126fe362870a937b0bdc106827893770ae405049b9840e09d24dbc57b0b3126d6326859a93671b7c3708861081a216a4d8c63f0b3526be17b86470d5126b611d8274935719bc39049a9881a1bdc27249a78e720f2a4d2c6d907de167a4d1c233062a0d124d0c3910dea1c824cfc38f0781267600b899b87ae0f6421949998dc6265e1848328932b24ec4474993871202824c6c237131a0e341a3c6cb068d26461198315067d0ace159898f832202824c6c38d067d262e176823704ed262617680a0930f18a434849858c8e1c2a4c1c43508661174200493f8dae24fa4c0c1cf029d25be36c86cd0afe25bc265497f8de6138a4bec40d0b8125ee2ee859092f325e417982f7115925e6434830110f925de36a864d0e1525d627d80ef02a51dee3e4877a917722ec00b49738ae2172c2c849718fe62394050496f81de005a4b6c72b114d25ae0cc816892d3197c32b8967811a10f43af87c90f4524fe385863d127d259625884e492c706b42ab4961832a0344093495f8a6a155a4aec61f0e15256e11385ac92b312c426f49578bb2237234ac2c30d321a5412881eb0b35255604680610eba1f1c3a9495382ba0d824a8c6ed0b5a1ae4196494f81060a823b3c79f0ea302343a88766929b020c062494b83c2091a4a4c227065124ae376892a928f0e6c44349458ae2250e0fc858e8e8f000c04687430f921d7a3a2c0030e8e1d124a0c4b709d124fe28b852508a124f607f832a92770c2418f49398402163a49bc003087a1d143e287a48e9f000c3a8874e926b0e7c0504933811a0b8c498c75d0f8e1df2497c35b053924b62fa823b04ed113622680169257089c2d686b9065124a6116865f0b59249e087853706ea249626a86bb0655248e242855c9243248448a85d1122d24862ee85cb1235) (q (ReplayFast.packedGroup 6 0x2dde2b885cf0b1d2dd6309867a96e7222400a800b00261f8a5b8c1250a9a137a5b7c5bb0b820afc33e4b6d87be16425b5c40d0af6288c2dd82bf0cfa090c30981d90b352da61698629153d0ad615a867a93a31b9c4e84b178dca2c5a5b3c74d0f3a10225b2c6ed044e173c2b885ae96c714cc29c896696c3015c0d8813a96bf016c2f4825694f329e42744b5d90e221f43228b4f80162d3a5adc0130f892d6600a801300161f625abc08d0f8219925aac48512cd2d4e27084e3009e12dc25c801507b52d46297840309c12d3e00980150f692d3600a80130f8d2d2e02d8a26916f005445b4b4584462d125a4c52f0aad2d1e2408436968b087c53841ed843e07b41294b4388e61d9c2054b418b3e166c23283fc967f1bc433a85ba91d30654068812a9183020c14c47f7918223a43fb8746967b19d42c0861c95e30bd41738af096770c4c1408205046607a436383450682046c1cb80a100da0bd41374b3981de045c08a814d139201b40504b37870a0d3459a83c105d229a408d8b32966b0bcc1a883c096670c4c19f83430df20d7c140824495d70c6c575801296030c6c5804b3186b60edc14e4b2f89c2138c37b8410965b1b642be86d296570c6c18c844a963f01bc24e80c495b3058410d49df86160c343a2499b917e0d824a5c31307360d7a49fc0650189232e17482f91195234e3658360895f14cc29a87ab0e9612bc3a785750d79233e36c85a0822b0c6c25a811502c60362465c993014205741b148c786320d92461c82b03fa210a2dfc5bf0d8e170a45fc167089522ee4728281050a002c45bc0130fa522ce13f82810f52028244dc0370111221614e82990c6e190c00a800b042d21b6450828500162284140828500261f62429c73115b120d641d893e902f025c4cd4017900a005a3fec7f910a51fce3e788168fc71f7441a47d98fc21f8a3e9c7f311751f2e3fa87ca8f9320043e447c78fa61f1a3e2c7fd0f891efe40487be8f731f543dc47b58fb21ed23d9c7e90f651c6e23d871a88a31fbc228478f807e1e3a1ecc04f07b10f363f283cc8fcf01344a5441388f6104a207c47b081d104623d84108f531fbc3d4440b88e6102a204c4730811101e239840688170f44205440987a21022203c3d1080d11463f38450802b0054228400b80161142009c01308a1005e467801690a7230c00b4817902e005a41ac885002d1f8e44d80168f9722fc00b47c99196005a3e3c835002d1f1646380168f7f234c00b47b990a6005a3dac86d002d1ece45980168f5322dc00b478f8fc6005a225c44b002d0f661ec8016879b0f3400b43db87b6005a220c441002d0f5e1eb801687bb0f7400b47898f1e1e223c0c78f0f011dbe3c7876e8eb31e3c3ac443d8f6a10f2046c7b50119000e3da80028f2f1ed43cb47498f7e1d223bbc7c50eed1e763e2879c8f271f244ef47438f921d0a3c1c7c90f711d963e487928ec31f243c1475d8f8e1d72381c7cb0e0512be3d984ae887b1ea421e408d8eca02323aec75d01191d363b0808c80071d3400147498e92000a56ccb1f15b12b3616d8acc93830d3c4e04a71808629c2514c31306bd26ee0058a28927f20d449f49278dde249a3d1c4770f45266e04e89ba92df0f744b749839336260a4a2c5cf12892556020895492531bb44944b1f85f62c7a548c5ff152127de27d89f6945718f45154a098e5228224f7c5cb13dd1c6e1ec871a93bb0c4c4ee49c9862627224dec5fb1379262e1a5898a84630114118411180860442117c045045d12be1e984ae892711c4249466588ee1992333c4770ccd0f9e1e783e687cb0f3c1f240618082018202fc04100bd0176020805c8817011c2054409808e1022203c047080d124623884908227010c0894a938bea2a4a594c39b16391e8623f87a0941b1b645064a0f88fa283a1fec3d707f901e6024807880eb012403a4077809201da252c4790949128e23c84a2894f11e425344a188f21282094c04b025104ae025812a824f012c093494b856e252a122c04d048919ee23f867a848701341214247809a091a2a6c47d0a9912f61ed84bc87f70f5c1fd43ff87ae0ffa33ec47f0cf919fe23f867e8b0f0f742c3454f88fa153a2a5c47d0a95104e1ec8412881f0f64207441187b2104254dc2bb1535285e0ba8a168e3311f438c496180962582593c3910e620f22592c65d164715c42d64b218dee10342dd4a73881a29ca3b1c76301192c7e3988abc963b1bd4393478d8f1a0dfa58dc6c70d7e16823a1c74300052c66032826e962f197438a4b15844e094a589c3d50d792c462f185e7122d2c3e141829a961b14bc3934b0b8d8a0d7a159c0bf05652c262bf81e8960f1ae42c74b0582460d0a581c58f0d720c7a580c15f06c10bae17e82eb01412bfe140835e929b01bc4a647bd850607a23d1c43d0cca1e8c3e487bc939f0c4c434834d06421bec08f89ce95fb01b4552815708d600cc0454afb8df604941a14af98a121c8a57bc46908d60a7257ac04b009a202437a834895e70e141e04a4d81b60c74526815695e30284577c3130096013419f4aed86262bae142835e93d30c4c4f4417382e60f1a574c0f100ce0532573c17306c12b96321859c95c7184c30b8ae30e412b6656c8abc95c71b2c1af4ae182d20d8256fc38b0e492b7635f85c495b714bc2aa4ad987160bc439889f502ba) (ReplayFast.packedGroup 6 0x9dc0388aaa99cf01ac107827899cb11842534ce3889e14b216ac8a505aa21d2670c40d08650ae615c828a99bf0124026827699bb0e141e14cdb8c2e0a2a66cc39319af19cc3904cd58dd22ecc3af85390e2d17262b885c90b1d334e3728b2499970c5c5558ccb0141334623f847d0e3d333e07e84d4999b15c42e485ac999704841a14cc980e609e2663c07104f133160d98a44998706540944cc18a7e1c8a65fc315047e0d12016c151005a055265ec31507b132ee0038011042d02ee13880bb04e932e6227861906ca03440b44cb781ca207252ac31714a92d362bd820f040e0f642e0434790762d3219fc347067d32d620286e70a6a16ac358871293fb1b744fe4769831a1da22e1c6f70bee10342e141e985720af40f44cb38026002c07b430d83fa0c3406f831e996314cc2ab4caf843a09ba5f0c4890aa915ce2b98be0995b045c4ba4cab823e1bec2778964994f1bc465349a786a20bcc4d34ca982de157256bc5330aa9280627784ca8a6314c456b49ab8df228023c8cc8b0de226ac4fa839302e11cfe39f879107c9329e33c83930e4126b61a789ac994b0d3c08d81549947055c0c7815299431ddc3a64c9f868a1b444bf4c9d8e521bc44d54c9b83e61d1264cc5ed192f15ec64ac6d50b3130960e38c24992719a42c08b20992319a42c085bc946b0bdc51a4c25837a028255dc0370db2119c1fe49f38daa30920b8cabb191627ca0acc15902e1323e05480ab0d2132360e28ab698e30e4437a83c5078631c43d043e780420f9a543c5ed150d301e2068c068e5f1504397871e93cb1b644f24c8b8cde1bc438f819f0e41322605580a70ab5321e5f284d2990b069409c4c83880a1362640c1b102711d1e111821f0e8d31fe0ce812698fb03fc20184e498f714242a64bdd97ba04e263cc22718ef0ddc374899698eb1b242654c738a6e14c44b34c7183261c8a637c1fd0b2931b616d8c6b8bbe07f41284c618baa3182634c6610cb2259a633c4890ba6278a632c1a90aad318e06d8a9c98c3197c3474c5f8ba610142104a678b921b9432e8a66964b17245924c5d87be163262dc3150df208fc1a44c598912156a62bc4630801315658b86b10b551a1e3438b550dfe1c52629c3b10d5627440d386610cb21c045aa855498a315f410b4c4f83ea095a626c4e109ca2a14368819f15f5312e20285b0986b30d42cc4c478dfe311a5c8c6211721312632e8b170d561bfc5b14c478e02259a622c05513be0c7a621c0ff09c1310635b85aa987f1604369403181ea132c0188152987b1c043894c3b87e227e25aac48f16a930e60728a4696ef07f45bb4c3789aa1acc4e84c3580760ff2619c4050b5517a624485e90d1d30c60d983b081fb1acc5fa40f981f2001c07e4c2f838e30b617f83ca98571a142c74c2985a62d7a613c92914e128ce2028a32984b18fc3854c2385b62d7a610c2090422113260fc57b0b8126c62fd89b0983b13ec2654749865a0ca43a481850eda044a60dc15502a6070c07d4c198e86305e3cd840698270adc6094c1584060c7a57fc31915fd30463748c109827078414542ef86060bba608c30906ee0caa4e1c31313852f660fd8bd8949308745244c0f880e1e743d24c0d83fa16423b3c5ad0b5608943b34a9d826a2a742ab47678ece101a095c0d30255302e36586cf0b7617142fb81e30485038e02980e302752fc635a871494030d3455583410686090450046258c4a2fc2604c4ab095a24da603c6fb023e2592602c28903d1300e18a831707ad30060fc82d3143d0c3e18783110e852ffe1f287650ea928ce2ed8a330d722522519c6ed14652ff636c83ef0b3e2fee36086cd09952fe629a855497ef089c12a4bf58dce14d43894bf3857e090a4b4c6910d16123c242896897e315cc4a14bef88161082336c66d0d492fb60bd81870aad2fae15682a904a12fa62b9858c97cf237c4848a2312352f9635b85ae97c7094410e834097c31e942ba874497bf1f44419896697bb0c9412a4bdb8df2160c11f85bc97b31d7c0f7874297af1dfc1724bd5815a04ea5e9c2c30d152f4632c8714979f11c423a8554979b04c41294bcb94421f6a5d7c575175d2f262bd85ef0b352f1e1948b4506552f162bf85a083ff014c0ff8256978706a409a4bc1855a09525dfc6550c3922de47288b696b72eec5ad4bbd8c8e19445dc4bbb8c7e192c5dcc8f1002a002c009801696b7245c4768645002a002c5ad4b9f8c8e2e7a5dbc87d0c7e21e25dac1fd063d2ece1be837b0ebd2ec60fe8b02975f07c42c74bad830a04d25d5c1ab0ab92ea6128801f04a9196e3a187450ebe196c3d24ba780b6094a5d2c043008204e25d1c72d0e72244a4b6c96d115d2e8623884770d1d2e7e3268916973b0b6c1d8478787b60f74369400380061e1a5cdc47108ea156a5b5c6f70bde2daa5ccc2c304a12e5e5ca88af0e5222b25cac72d0e6e247a3b9c17d02fe1c5a0dcc77303712c4e1e98b1297270f7c01e4b8f90ae2e3a5c8c6270f492e3e005801500261ee25c6c37107812e2e32e86e50e252e2631085730b1d2e1e1a283b50691154e34785530d552e1632c86210d152e0e1f585ef0b312e062c782510ade08742de48b7801622da5bfcacf07c92df60d2813496f70f2c1e2838f14d12d664508b58969b002c5a64ac783ea2b1a5b8cb7109c92de61ef84810861))) (q (q (ReplayFast.packedGroup 6 0x111c2d18d7f1776228447685e30c3e21c40fc82cf13de23bc6c0ca4f18a535fe2238bb695a7073c5694d7d83fa094a2d1c5a31af7111c5dd4d7987221c926b8c0c90659168e42b88f110e2168c39b83671141168e43888f108f211fc6bc88a10602168c35388ed0bea35c26bcc36710e135c66b888ee9aef14744724d75965222226b9c9ef11dd35c630f8d6f840227ba2d1c5fb0602168a56fc47d08fe2b7a6b6c31102020cb253cc6f714f135ae36684e89ad314ac28d80149a0b0e2c679c72d0e490a3e147893a99a314a44724c5b8e5a3342617c2c10cfd275e61789931a09273667b8d0d014123065888862910b07f448a432f943e222a193c32f0d5e0c9a3c2c40d19e504f637c823f18b604f41a0464990b2178c47d45538d721ab419442958aa60ec20f4c1e90a52192447f41e98a52003c00489d7050207a446088fb001e0a5418c828106be07a41cf89cd129614a400489d7110a0a7c14e81eb05861e1442c4d67829a03fc4ff47858a56005459e87851115359627a88e88f0b287c47e4295801e00244eb828103d235943c28d690bce14a4007800913ae0a041618d67052a077c18c890106be0dc41d8852b002a187432a85530a4623e26b4c5291ace081442c4d67801e00244eb828103d2221414f47859ace003c00489d7050207a4460828d063222bc454835f06ca0dc40cb89cd109e221414e82c30bba1b7444c889f02d607f45c4852b002a1e142c28bbe8f0b1a2c38a86270e021d2c3c2836e9acf003c00489d7050207a44658d65910a0a726b1c40b14f507a60f48afe952f08d454a49cd801e2a5c17a89cc9ac30a7414c861f03d6163a460c209052e0a7a324c31905020d7c1b2819703d2003c00489d705d6230432448c790ba0b6c48842978c7635820f4c281001e00244eb8319010e020c00a8993126a1614463819713d20e940f482c1052e1872460c281001e00244eb8319040a2a5c4608087002a161446381e9032e0282442c6510c7a0052324c29d0c9222126b0c64f0029357e234870a94f7016453d4d5d8bb6089c20286ef129216bc2d886b70e22134a6adc5170a4a2dca4ebc1611656275a6acc2dd05962d8a6abc7010a661c4c34185549aab1dd41184d5387160d7a230c6a708c21a826a8c289118d353e04282a09a9b1c5c15787129a970e1c143835e9a9318cc2cd4d4784fe0a626a2c16106c1185e30b835e956b12e455a4d4392320ddc4484d4183f607bc3a24d3f8de216fc2dd85831342329c1214d3d8a6a134c644840900be1d643cf4d3b869a0d0a69cc9ed12912a5618c8583040a2a5269bc3090dda089c1964637850a18dc334861c97f727941f784fb17f534d62ee868e9a3b187c323858f040221fa589c35100da0532257cb13095d1a1e23886869903015c6404b39801a2ce2607c3d1181d28460078a1082cf00340b34c058b0a301268dc04d009e16fa629c47b08fe16fa257c475095d2e8629a8c5292d32e844b4465b88ee196a298c4ab0a6133ee1e78cfa99f31b9c67c4c6988ee31a25aac47116a931ce23a8c72924b1bbc4924747808a1d1a59cc34f16712d8e23a8b6298831bac6204ce5841e33924bec34b12f9303e23a8c0e9a2f1b5468d4ccb801a332a604c34b1a391cfe1e7873e8f231ca43c84bdf87a630225b8c83917bd2cee37d8b7094230d3c59d498f99da263a4ddca1113752d362f88b4c9a270d2c6894c618596318251ac64914692c3e31d8b0e96330bd458c49fb8db227ea680c6cb1a2d339e2fe8ce699b31cc466c472f8de61cba528c6fb14a129662bd8a5893631b544d84c05863230125c1c57b17052d0e0238b4296bb2eec5ae48178122205a52ac6fb14a9326637d8d00992717cc6494bbd8c7e32625ddc63d17792ede31c8bba92db2e8c4b64b9f973e2eda59fc581167d2d3e4388b4e822b03bc08a489b88ce226a38dc04f0e35104e02784128823013c2084b0f84122c3a2e6c8f500161732699c1e1048934c613f835e9a5f0d9c43f4079817201e2696c28506c934ae1f784ca9a5318f43854d2782122f0a692c4890ba6107a691c489083d266e1f182030b21173647a801500261efa15cc5710b9a163a0b3c16706360044003844f13360ae41b24ce98ba61014620cc4109ad33962fe83f319d233942ce4d2184761be460f4cc785fe331a68fc64d054134561c2831306812c661058b1898bb187c62e4cdf8df6330a4bec5f70df208ec206897d0b820bfc1768d1492fb08ec2fb8cdf12f9303e29a8533181d28462fe8a1099bf1b3c363823b0bee337a4fdc3ef0bfa27ea68ecd05185e2aaa68dc3f90b4215f428b85250015307e2f88c1e9a3318e43854d178da20cd42744d158d9e3442689c98b046e0bb4689802f04e134261c28d08881f013c2074d13812601dc4c54d1195562bec0504d0f817601dc13a4d0d862608dc1cb83409a1714d462c4d098626086c66183429a0f1b4426f406585fe019413c4d0587860f141768c249a07174c32e8cb49a0312e409184e899ff122c0da855c99fb122c2ad4cfb87c20f8c49b4cf98a6a274435984d299ef0d140cd834099eb067c2744ce3888a338a679c4bd0da5172631482010b9133c618b812899df132c23183fe99db012c026834499d70bd4032820b04f11e9e18a87a697cb2f9426b4ce980d60fcc2184cc381a2330a66fccdf0682) (ReplayFast.packedGroup 6 0x11f44b084e109d212e425881690a46140a0f1c09f048e1f9c0f1835e95a70b3c58e88f510ae0d2c56e88ef0cba174423d847d1856087466685ad0b6223b42b786b10daa2e2c5698d091a021b4c69ec4b111c9342642b834b1a112b4e42b834b15ba23bc58e88f51a7a239c29a840511d6235439c84fd15a534f623d847d023e340469d4c2b90ae302e1a58d1495bb215c23d847f04760d0436785c495ab037c073874e94f3215c23d847f0af617c42dd4857860e215a526c40509a5228623e847f0dba1b8c6ba88f48fdf11ec23e847f14f10c1e6c588a1060e1ce44758da111120b3c2f3847f08fa341447a83090dc6092445a87eb08f61fbc477822712921974196837106fa0dec2d680ff0d6215dc5c58bf50a66239c5aa84e10aba1a3c0d082c307820d54438c4ef11c91fbe3f78a4d10e2193436a8d8b11420c1c39c88eb1b422224167847f08fa341447a83090dc6092423d809f15ba235424485550a6a239c6b98ad506e22bfc1214add813e2f242f782090486314a526c7ef1b162284183873911d6368444482cf0bce11fc23e8d0511ea11ec16981f504a2087411388ef15aa314c47385ef0a6a2f8446a47ef9b162284183873911d6368444482cf0bce11fc23e8d0511ea1b8c23d88ed03fa29bc59288ef0fde21c4169862918d629fc56e858f0d22087400e856f0d6e12242e286f71a7a239a3f7cda111121124223843f11da29bc3f7881b01ca36223f7c8ed11ca0b3c6d088890dc6362c450847f08fa341447a85e7164a23bc0fe83070e7223ac52687ef1b0a0dc447389d10a6a1ac461586aa964b089c59247ef813e36841248449088e10fc57f824311da239444482cf1b16228423f847d1a0a23d453780db060e1ce4475868108f6314c3048c0b06c20d7c6c68d8509f6239c29a87ef068e22ce0b785568fdf1fbc04e8095038a2c040a78069116529365268da111120b3c6c588a108fe23b453780db03fa0c1c37182490d0211ec04f8c6b14fe287c10e805111de314c3048c0b1aca0ed41de83611b1a053c27d88e49b1b36844748d679b0a23926b2c0db1aca0dc41dc8d669acb111c04e83c106c207140b480d112ea2392526cda111120b3c2f38d8b114211fc23e8d0511ea23b453780db03fa0c1c124868108f6027c16183b7077e0eec6358a7f143e087402888ef18a61824605836115ba206c5268d6502992b761678a6f14fe007463583090dc622d42378add061a015c1be8746860f368444482cf0bce362c450847f08fa341447a83090dc6092434088b508de027c04a8d8d10360d5456e837106fa0f0c161830712ee23b41868c6b03fe29fc02b87469b1b33446d68449088e10fc1a38d8d0e16187c6d88daf01d2038447582cf0bce1fac6378baf02de295c6d9c9230e7d36c66d0888914de36be1b688ed0c9a21c26d6cd8b114236ae56984f911c936a60d5855a9b43362c4508447013e0274224838506260d841af8da11b4f0a2c0088da299bf0d0466f833e9b4b0d340e283c09b43362c450838506260d84223809d1b42368e66881689b43362c450847f08fa341447a8313070a0d84124847b088e027c224843f193203440af88e716660d1c1a6881b1b3f239428e88eb1b3b14d46324d9b88f611fc0f381e10b8932866508230963b11f423f8b1c9b331acc5c54d978aea075a6cac1e104852b766b98a6b11cd29de0d48a7691e303fc26c447983fa095a167cadd059e23c423c847f0d3e1cdc6c9cd8b1141292e37d8a4a9b23257c4734d8f8a52140a56ecd8b15b9363636b88e49b17111c224843f06d2362666883469b03017c3ab874c9af7057c580833301b1353e113832695bb0b3c478847908fe228456e8857060235ea627c20b1a9d2b76627888911420b3c478847b08f211fc39b86a51b02087411388ef0e161b0456e4d8788f611f435f86c309d1133e26785ae9b0b11ec23e86f71b0713bc4ac4d8185f621c416185c71aff07d41284d7388f611f423f894906520cac477821d01fe29e2627c8a10b8e23c46b98c4f0e6e0b3c478847908fe1a9416182fb10e207d4128821d070a0c4c10d870b19861afc1a44c4f8b8e22846b9881b189e23926bdc7370d49313e37d88a108f611f44ac84ed189e23526bcc2a504a5313e02d82cf11e211e423f87370d4a0b0c17d8c4f10e135ce2e388f10e6e23c423c82cf08fe1a9417d887105860d340fa8251043a345456fc6bf0e151a761a686fb0b47047c4e142cf888e2edc6bf85a311e223b434e88a11af621c40fc88ed0b8e187c23d847f059e27bc4778251128608742b785c50de21be46b9469d91da23c46bf869d0b8e168c30f844708922d7456f8d7911ea251447785f311ca14740fc88d50dba239437c88b50fd611ec23f88eb0c4a250c2ca856f0d6e0f842e2821d04a2094c16282d100b610645b1881b09a632ac4734adf91da222456f88f51ae635dc37181f90b8e11ec23e847f11d627bc47785f31286165446a856f0d721ac435b85c51b02239410e88e7065a12c407f84e89ae723d444486e303f2171c6b985f30dee235447389430b2a1ac435b88e50a3a23ac6c0c53513a2135426983250832094a6b9c1f91ae535e623e847f1af135fe2d188f11afe360c39b88ed0c3e11e423f86a705860bec43881f91b0236144774d8191da21c40fc85e31b0136164f788ec9b07)) (q (ReplayFast.packedGroup 6 0x210c4618b6c950b103427684b10dae0fbc2f784cb0a4a14a459f8a84999f1b7c3708907114a333c482847d01ca3346294883e999f16242f7857b13ca0d9c21f426d8dba22bc432826d0aa21b74615c369185509b636e88af025a244c1368ccf11c2140c66280e51965333e36e86e1121613b4480426d8dba22bc489826d11c233140728ccb920232ce294884884db1b7448086dd0dc2242c521840d14a61b6c258826c98ff012c02784e498e30e8c39187210a9219cc0504c5b98e22682629c8f9189b148c41e4c2b9226148c4244c278c7a309628d88b69813146c31e8b8e976b061409c4bab843a2dee1b8833e96a70f7c2114b398a8e250259bc1d904852c7633785bc963725dc4394af18a4a2d62575c52911852ba646e884501ca2912554caa9158e212a573c31b0ff92b4e63f84de80ef01dc6b449d780ee275a4e6c077139925f603b897c931301dc4c4429780ee0a5a0f4c07703d11da603b8768955701dc68b4a8580ee32ca53cc077199529d603b8d1094d301dc604417180ee05c2520c0771899286603b8c248f2301dc3c849ab80ee26aa177c07705dd284603b8b7a801701dc005401380ee004a4fac07715d527ae03b8b3893d301dc53449c780ee2bc24e0c0771421269e03b8b52919701dc465401580ee00524c9c077166d263e03b8aaa856701dc15943a380ee0e8a49ac077126923d603b89c690a701dc42948ef80ee2702175c07705d523ae03b898e91cf01dc54248e580ee286246ac07713e922d603b89ea914301dc4f4488980ee264a050c077014121c603583ed19c1215e38c84e2907708441fb859c903701dc5618013001611443c347ef80ee2bb4575800b0f0d1fae294842b050a20b23d4c5f10af62d344dd8d0e8f1302f406182768ac70aec33e447f819a0c643f143bd877a0ee41a1447d8d5e2ed223dc5810c6d11be44584498a5220ba223c04f133910fe482864d10e910ae29485170a4a0d1a183c4b91af50b3e07f828b86260d12136c9590a122cea130c5f50e7901de45080771b25078e2028d24826f1bec1898a4081a70b7c1d8409d81561a3a03bc47d08fe01dc68288f4812b123c5d54077813a034c47382cf06e20e1444489ff132e03fc10e87ef1b0e23bc2e8865d162e08b411586ab0d62141437f8187026e078c03b81eb1276025440d80e519a220ea04ac8e708fa11ec07f887109c101de16780ff0fde23bc32e847d08f613846c3868110ae22d43f5843f04de09c4215860100ee13cc277806711d60ff45aa89e30c3e168458d8d6a80ef235402882cf116a1fac2378095103601dc0808019184e1d3c24687ab0d12116c21141e3874e0c1c16787eb08de0ed43858cd10c3e20ec345868901620db44984137859e0b0c1db895d0d15034e04e80d3070a2222069c09d01a60dc409b881b021227fa09bc7391b55034e167809d06e222d43f588eb13a214d435986ff0e021aac1c284d50cc22224087809f96aa155204ec85701a604dc47a809f1036027439c826111ce078c44486fd02120c24196821d18a617dc53c41e3826e23d442b834b0df2078c47742658f120dba130c09f1036034c04e873911d60b3c23d847d11ca14a441d81a901ca295c09a88d501fe13b4270409d90360b3c09b88f50d7e1b2c385861f04c21bdc47785d10cba1a2c16183c7013a02541328ae703a509960d0881b08f611f4291851d0ac620ec65b8a7509c10986473826511d604dc47a88e70a6a215c23d847f0aae06841e283c7069609b413085bf0df9099609b88f50a46367c41d409f826e027c47a41e3859e19742e888eb0a6a2fd435886b30b5a135410e80ff067d04de23e847f19e5027e06986cb088e027c04e844906be0d846d38857088e027459a89a703420714475816901a23644167847b08fa138427a8a5711a9034e23d809f089211f423f8ad31112078c62d88f501a604dc132836106c61b3c36883190b8a13a414588ef163a239a132c85706a2111c04e826506be0c6418d81690f5207145744265859e215c04f844904ca239c6158c530bee366c46a828b166a269c0d08d0b11d530ae223809f013a11244778da7163b0b3c32e8857116a1fac59a89a7034223ac4f8853517ea32c41be837b0ab61bfc5aa426588f6111c04e847d04c904de223809d026e03446d14add89121a3a09bc85708f6027c04e844908fa0d841b186d1063204ac26f828b02862cd2069cad3013a04dc4b0812701a60d8209bcc5b11ea078c42b813711de1fbc62985f71aee29e646a88e7059e23ac476c48917f104de5698c5b11ea23b4444881b059e174432e8951045a29e44738ce9026e23ac29a8cce826f2b4c4448c5b11ea0c1c2378523107627fc072837d127604dc09a80a7003e255253cc47b08fa34f427448ed9036222423d8447013a11f408488e7163a099627484b91b45078e56981e304ca1f9c444821d132e359c476426590ae0d4423d8447013e027423f836306be1b3c18c831b048e05a42dd81c504c923b6473847f08fa341447a888906f60df416783a710ae0c1c45a87eb08de11243f38c1314f20a3459a89a711da068447585dd0a6a32c42ad848f16aa24c45c241e3843a222440d81e311ce042453e41e390ae11ec23e847f03c62c744b08add09d217dc3668b20963b11ec04e847d06c21b4418d812709d12b7623d8447013a) (ReplayFast.packedGroup 6 0x98413682730dba228c1b48367107a21cc189894b152e2c041b08af50fa60584450820b11760bd4328894e874303fc5a8427384c209cc1d0826d0dc61b7c449834b07221cb42948a83108a0db443d4bdb8c72168241ac6df0dc2241a1d0c6e304e609841d0872d0e3b14a441786d706da1c2c433863d1ab50e86136826104e60e8411d839106960cfc025812513121c7210cc34b04760e4419f804b024a26243d3872d0a522a0c69f87230792074c2a380b904de149400582188e3b1cb41e143a184e609b436d8ac1060708ec60542738dc61b8436f826104da1b6c18188ab114a2204258823b0dae11841d088ad0bea19bc6488d1b17b609ca1d0c30304da098445386db0dbe22ac37188810dc2229411d83a10d4f22742948a57035220c2230c5f10af6282c6ba86d287431b5c25884ed081a17dc2e184df167e151c38e8d5f16b10c0e130826d025a338441a42738e5231c438f83030a8e1a9c3508461017a191c005827282e317d43378d1b158208ec3948c9d0b7e322c1d0840f05de05c2670c6e30dbe1b6c1b489b30892343c11d85f50cde16fc6bb84dd89ba2ca24d9c6e10dbe26ca661c525150920d636e836906ce20d41308cc31ae606cc1b48ce11a0135ee29488429aef0e6c18983489aeb08ec2788c1e9ae70da41368d1d081a17dc59f842a9a3b0da436f8d0e99871b8436f826104da04b44d9c6db1582241c11d839b062626cc1b04c29846e02824d9ccc30691098613686db14a6290c11d8c0b0dba240436b86dd122630a448c88af03661b844858a4314a609b435689b311c21784130870b1a3a295c48f42618dba1b6c5218a5304761cf41308c911ad71494660c5170b9930a636e8c29120132f625c86d298531b74521857b0db609b4529823b0be2307c370890b09621b645058b1b8da613c618b8cbc84db13c436e886504da1b8c42683910dc2216c36f88610db61cb469f87230a8e2e3c42c8aeb8e5a1b5c6af44f189e209b457584f10dba14744804aeb8e66148457589d987162762575c7330dc21b7c36d8ac1120e0e444d08cc10cea2ba60058013002a1f2a542c013001600543fe4a6383ea30a2518c5eb0bc6236a278ca3104da13c4531883d01ca11f439688fb06da2c6a531c26d0dbe23f4371888b0e5a14ac4d0851b0cea22da249c4930aa928361fc83f508a21abe009801507ad13c65188a0d0d5e14a4278884114c62432278c5290dc61b7c2788a8515d209b45758d69071632726b4c0e5148e237a575c847105e0e4464e4a858bce2a14072847d148e236a542c6d704da1ab457588430b1e187c4f044f18a521b7c2788915150a21125b6c013002a002c3e444f184da14a436d8d6b096213b420684f11352256458880ff0a8e09b42948d6b0e5a1b8c5b681a90a4a35a26b5c6e1107e2414542c0e508f9283651885290dc61b8436f826d0db635ac5068a849ad71cb429286d9121e240c447857b09620e444d086d30e4619d418b83150a8e002c3fe4a8584da1cb436c86e30dc21b7c36d8a850962149428b8d6b15d321140d48ae89ad715ec6b480e5148e33cc4434d69868e20bc69fc67513412a1641f8c3911b1283637086df025a28345424cb38af617bc4f28517176d2a1648789030a2e2a12506c6e10dbe1b6c5068907108a12c42768b3b81ca06a454e4a0d8d5e15ec50685ef03d6279418f86390c96039428b834694631b7448086dd0dc2242c4898a4314a626cc470805b14ee32ca4d9c4b109da103428b8b3a89e31cc4206866f0be634fa136c4f1136609b4370885b0dc6213428fc72b128d13c64d9826d09e2147c45149cb8626272a28fc6e1114a150436f88ab0db612c4275895912fe103407f889d1462039428f8830928f0e6c4ec488586d22112278c4f113662214136472f8cde1cba442c72b0dbe1b6c44286e11ae522162a0871f0a3a23f433788fe89e30da416d86e30dc21b7c4d9826d025a0d5c36d84f11ad21cac6b989d9128e2d7c44288c30a5235aa6b4c3690aa21b743958367163620d6294883489e30da437086df136609b436d8d731ad213c42a08551081a25646294d738a3a23da6b4c8fd0a3e21124d9c9b3114626cc6b4826c9ad723ec4458313073632741a088ff18db08746364d698dc6359e1b483671acb222c41e88730a56146c45d894a998b00543d949b384da26cc662884f10ba215436f86e310c2213468b88631a7b0e6c64e4d178366295a688c3691a1f14a44224cc5998a26cc36f88ab121e06cc2948ae8998b3314685c8a71a0b0da46824cc584da26cc662889d00b614a453b88309a1314a44184cc58db606cc66287290cde2d2438f4d058a522102679c3130da5331667988df198a0394680c529108d33ce0d9836919c314a452b883694c317ac2f388de936709b409686db14c2213c42e86df0dc226cc0d9886110b612c427684e509be03fc2a38a8510be2db42e385dd167e218c5c787290cde333e32284950d3d298666786df14c222ac4878ce1122a11f429480e5108933860d984ed09621b5c36d83ef18c6132a530c6e304da333c27684b1025a1abc36d840d1352256407f8547150a33846808cf3121a07f42948a611081340636b86db110214945ac86750b02171419a86d299e706cc5b64ce18b8e178c5888891193a19bc19b85be96db12c436b86ad026a036c07285290996)))) (q (q (q (ReplayFast.packedGroup 6 0x3cc39749c38a520c0e46b88730a3614ac45b88bb0b0218dc31e861d060623fa4bfc54d09d1253e37c8cbe928f2ef4449c73d12ed0c1e189830690af069c2ab483b977a18fc1fe803b14b120d61b88c368e67050c13644bd86261be40f488a1097a03b467044bd8106070c0f481770a3614ac0af84bd0f0e30fc005472f81da03c43e945a3980a01da28fc06300fe129601e852b07f511260a4826d838623aa091c4b90246036438c8c9884c30c5c25c812310ae0362120c58318e105c6017803b086102ee05d88350dbe1b8c4498261104a1b6c2d186df017623f405d86df1156347405dc6e304c21b6c4e18241017609b45608811109a150427981710e5e11241a88733039e15b422f8c2d09491126371826d1102112405d426d8176270c36d851f047620ec2a0826d023e0d3c2798c9e84db1b6c4e180bb107615041368733129d09b6130826d102524e63ab805c9077147c05d89c30dc2098436d881f069e32741c887331b26284c577811b1a25147e05d824113861b8413086db101a216c08f84f30a3d1c760af80d88b470d342d140bb8dc602ec36d89c3158209844088241109a1f7438e88810e5a329c1a88d8910760e544c483ca9077284c2a4c5490e451c7605d86e311161ab6294847d86d220ba0b8c4f5081a01cc2fb8a73167e10d422e8b730a8e280a05dc9c3017611f40b84273823e13bc655803107b1086636286cf047609cc6ba417193860e6c05d8171023e09046c9884f06d20d9c415884b06262bb41b081610a562e3a0b8c0bb0482270c370885b02e224241cd86e10482216c11d834f13861ab436d8d9315de0d043d3811702361b3c36287cb1a2609cc58c890510ea177431489388177270c12086e104c21b6c40f880d04da204c1c8834b15de02ec10c881c84db270c1cd82610482203436e826c89b714943f7426d86d20d9c405880f06262a5c5768b0115ea0d8460587f28483270c120872d0dc609b423e871d111511f61c8834d15de322a136c4db1386090439686e304c21b6c40883911a7e09b43f78d5f0dae1b54411847d196e14ac40547ef801600546c344db9386090439686e104c22b0440f8391069a2bbc62d424189b63274120826110261cae27788a289bb2d0c20f44db993a090426d84ef0dc6359c4e144db86ce0da436d86e313863274120824904c20d5c408880b101e272c1cd831315da2bfc1b0812309b60d043f981611652002c2d986511076137228fc541128e19d42a0897f096e148400589a68893270c39586e30db60da422485410e3e19d428f8b51105d11263708523107d090622482411386228c37088a50dc6220408f86db09621b5c2948c7f09c620c42a3852506da0e6c18989cf15fe1fba543c0f119a1112654384490dc60da4237836913860d9c65e8d651a7a211a65ec6db138609041b48367023e0b6c6b28843197a31aa6b2c6e30a5235926d3c52b001532860228ca099a3070c0a74cbd843a35da64ec9c30dc22b04452836906ce20fc43a839b18db0c4c5768ac3163714ac574444984821b8c37086db089222944408b1b114511264e186e3150e359c2bd86e30db61b642244b1b896227e436c857b163632aa4fcc6d913f1112625883690da60c4c2244a878dc223dc1b48cd08483098412084dd90460984371881104920d5c40989c30db60e6c1898c9d068231b4413424184c2204c124835704c21b8c40886e1103e270c36d8241104e19bc54384dd1395090613086e310221b8440f89c30dba1b6c16d85e706d2202c1cd831313962bd41a08afb02460874120823f04a2095405087f303d607d4028807f101e2bb41b0816100160fdc50b803c94a70c5c65e49c39b4e1b7413088290dc2242c529811f0db60d344e14da78dba22bc36e89010dba368e2948da186d221226cfc4ef1201366e36a870a9b270d3c11d833e93f30fe44fc45498a9202826c8c3050d51363623183fc9b170fe410888ce9b13072c0df80a0936b1b5410689b49b0f004c3f94d8582a2055c08e806d014135ce0e180a09a37002c00980150f892cf61428b3c981320ac604884a86071954181492d85de24b2689c23b069e0e8c05086cf0cf21c6a4a6c2fd03862532687c69f19e3030c3504ce181e21e1a638c23f0b810e8e67683a311dd26e611989b89487083c03f803c93b32cb450649b380de26ca4ddc06f014126ce0e1815686070b6c2f442738be226ea016c067005a054c159803904dd09b62a3872284c31b6c13082730dbe1b8c181873304da20d44498541129d09b61398261060609b409689b30e6627624d9c7330db626cc560430384e609b436d8a530606290a05dc34b047629544be85f10f522d3468980bb0d8a29d24d9c23b07220d2c4a7833f06821514678494f87221c8a4a3c72b0e3d1c6e2e2871b0b7909ce13982610dc622041b48523105d09ce130826d0dba04b4139872b128e26ca139c551185622ba130c26d0db6098436f86e3129e09cc449839106961e9c6388c8b8e5a316a638c00d000a1f22139c94f0dc609cc13686db0606222a4a7c6e30dbe098413686dd129e22ac449836906ce211443d81e907360c4c5768b0115ea0d843e48c0b9142058410582f514ba002a4a7c6e304e6222c4a7839b04c1253e371826d129e22041b48367105e219c54b8b010fc602141058a2b16a3146c2958b72929f) (ReplayFast.packedGroup 6 0x27ae4f584498342112252fc34f16360dc44c88b7900ce297a5bcc9630f8d2c6e1a78a5f069e2724024806700da02841cc89910f662c6c3e54a0389de316a497c9ad082200244978a029637101467c494d80da070c0a6492f869e1bec27789a30e5e0c4c15e48c7837635ca399c0f10579048e18b81228c070d841af8161050e2c6a2d1cd0d014111264af886087a72724050800d000a003c4af87ca875f2bbc614833e868b03b407883130df633b41a1834504660f6c22584e90732153215ec11f0df60d3c6768343068a1ccc0918233057a0534033806d07b633d40504245856e34ca0d3cc8904ad04461e883d3117a14d42694009935a0c840968009113e1f7c457884f114e22ac2ec81a710621cac4528535114613ec44e8405196a326426c84d30cc61acc25689d1030a1d8c3b68110834f0024638413f837605da004c9ad0012012c08f8117027e050c0d3814b08260d9c43b88a103d2020c3fe81770a52146c295800b09fe18f45158aed129a08444978603018605c20d3c1a71b420ebc0d3c009022e047c02589ad048a21941b3887f123a2284224852906e2069c27f444983d22bb43df83078a36369a122caf50012046c08f807f0a5226b427f89dd0a3614ac2d1837115da22da03fc52905d500264d6800900fe052e1b4884080ff244c42e890f0bb21fe418989d300fe104c1b3887713ba228429484ff0a3e253439e8911118e25dc32e890d0c061a3c0fe8b7912e501fe189807f028f0d9c43b407f8df6112427a84ef13ba07a41228345028e052c183807f0ff900260048da10012302c1898865135a24741b3887f0a5213fc64e837106c22bb40b085cd8a56173264ec36710fe202445081a7882a23cc403812d0146253439e891f12ee0b6c5ce8919034e07f453f8c6b12e600841128d80981700246cf49c393863272004c31300120ebe62d84fb075d302629a8cf90aae06b45e2c8451743101441b48b58086011c26c486186d220fa004c529001111ce1b38b4e801300240a4c1e905d500264e9800909fe26b4239886110b60d9c42589dd02922ccc1b889f110c62534450800d000a1ee20a4c84b02d6051c0a487190f72001404280a102ee25340b0852b181219fc39e8b8f0e160a14360861c88e7274c00484ff135a11cc4a082450a3e0cfc1b885a307ee22d429a8a5f829a26ee0d0855692830e5c19f82b706bd22d607680f106ce1ed228fc049137511ce4d689d3001213fc0a3814905d6277438c89410d7e32741b88b510a3e33e429a804708e61aac32a8abf14be0d6c14281770a3614ac22888b494bf274c1b2816114bd2afe16d8ba094bf1b5436089dd1776187452f80a1129a14ac005801694bf0014228821714bd25064e989dd0e3225041b08aed02c22afc30f86510c8e19345dd800b16220b6c345865d0f912afe385852b0e7a11444a680a09283274c4ee83710b47168c28f4719801a057c55f80a08b4723f44b889f1129a23fa28fc9070bb2241c60582db0cba0a521fbc36710e90bae1b3887283bf18fc2fc859a80130c4c0ef89ad09ea104437d834506860af4122800905d50cc61b4882a85d7004419840098df6077c1a289ad06860af4122800903d20d9c42540098df6077c1a289ad06860af41228d3309ea255c37d8733068a079410e84f5082213bc0f489d306ca1c6427486c3142e0534028825300122b1a0efc31303bd01fe00284110df6274c64e8397014201fc0bb871909d21b0c17583f683bf051c4d684f50822048c28f81df06631bec4e1839916320a044a0836483bf147c27a84ef03bd08563268bc483bf1bec0f489c30662077c36a82150b45270e1a481e106bd077e19885a3042a077c0ed8009801214ac03b83fd1385147e277851f18b5250638c894102d132f61b487c696330d9c34bc3691059147e0a389ad09ea10440a5814909de1bec28f89d30d8613a428d854c8a3f104409186fb13a632741cb8b190fa60fde20880050142147c03f8177007a1c640b0835b07ee13a400586cd0c72166c385861d0d2e181a58cc2eb163132761a4835f056e091258cc213042e1e1c6c6851b0a5611442be828513850bae0028035007605dc38c816106b614ac274800b0d9a270c10a863d053a1c2c175873c938718e438585990c3a1a5c39e49ad93860d3c4d688af114e1cac54ac8a50a6a08ec37c82cf993a1acc16784d4935b270c4d689cd869e08ec37c836906ce20b4189828b152a33b44e6811716321f1a64fc0c901d5327629a823b0df2274438983710caa0d04367871a935b270c1b38c9d0a520d3c11d86f909fe21cc54a828b00e617dc08b89ad04161f4a64ec34f04761be408f828a993306ac67e49c393861be41898b3f114531c629488a2985b122c2ae49c3938623e437c8313167d270e4e184fb185a316e1b4883c96cf11cc5b34c2d938613ec48084fb10b20d9c27d84f511ee238c45c87f110e60c4c29a89d313ba25c44a688ff05b6155c1d58ba0981707a4484894d1142003400287ca96a30f4467c88bc9387270c5a84c05928e2f06231883a96a30ebc6d04b3f8dae145c29284bf187e1b4c228800b002a004c1ee43af86d220f441b882b10661f4441c84ef0bd620fc29a8cff0aaa155c24183af034e0eac4e88cf90d56311c20d8bc096530eac2ab49c386ce270c57ac52910b1280e29484fe939f)) (q (ReplayFast.packedGroup 6 0x2403b8429062634344e980a1136603cc47d4447869e047c3998303134603c41ec4429869e01cc44985fd1372267422380f10826328c21448d1809601341454893822e03b40a944478e660c0c07880ed088d01de031834f001210441818077120a245446d853505ab175c202880680ef018c1a780770a52224c10685fb137a28d4572806707f901de0048063069e104418188d10a521cf403b870b0a362ac45db407785aa23f439e8d5f0e16146c31c8bb700ee002c00988f19a061eca16ac90911b2241c16a865d15b923462fd834f0626343467689d301420bbc03681c3138a09e40aa820f022e1e1a239cd5f0e16146c31c8472906b15f430e480791e22c6a3fcc65d199a29244f845b7908a211c6818836884b127421a4303823e290215ec31303d233b43c3407f90ea21bc681887c80c701fc0048062828b145c578407f80fe051442782bd115614a441883130df2002418188a50a6a0db44348425115207f445986d706260c7c4f6837115da2bfc292881a884b15ec4a384c111e50ebe0c284d486071be408f84b10606138c1cc83338a2e153215ec07f114505266448254827b3014449407f80fe05140a480f3110a0da437c80ef01ea03cc18987c7027a160c1cc88f306ce12cc0b482bc8293052403fc07f068a216403fc36900fd0c0e37c8313023e0d244b284b10b6e23ca03fc14500fe0d9c422883d105a1be41898425096612d415e816907322bb42cf42bd8fd60d9203fc07f028a14a447e8009051a0af402588a1060626cc19983ae857b2774146831313a60c0c15e89708e5712c4212c6d7187e167a09fc15d027d0516004814500c7229c031836910820d9c39581e910ed018e18987f906d221041b3887703d2109445089dd13a6070c38c815700c61ff2212c3130ff222844ee89d303861c6428d852b0ffa2a140318a8706662bb20a2c145084a201c45147338df6047c520896902a625042084425828a109228fc9bb02a10516468814483cb1b5c18986fb023e12c41458ced0f0e079447943458a520cc20a2c14500120d14294831312d2218429a8b1913ba147c07f88350e65147e28f8b32868b0d140a4c369029220f24a0c06909e10d161b48009028a0c4c41e82eb13a627740f4897103860d140ab40b98626054c0a88941017202824b4c6fb023e054c0a880b911d505160a288a312d2201e07980f501de20c43ec831506da201c43449ad8a6a13524b4c145084b213c4518529106200242d286d7084a229429a831306da21a44b489d106e20d84576850d15e125a64518899113e1ad435986ff0e02134c202889d12d222a40fe8b7712e60c7c012845b16fd25a6326897712d21cf2212c11f084925a62fc8bfa92c7116c39f44258df62594258841109c6132c28484250a9a064c0a748f38dae1b4a0a2c1450662051457a48ef8162156a473c6d91a5505160a288d182920c4c1b48b19107a03d407787c7100f0a0457f83650732285a0a4c0f302921cba0a2c14506660ebc189873386ce0da41af86978fd620f21d7c31306c20d7c0b0852905d614ac45d4145875e00242ec8367028a2c644ee800910c214d428f8aed12c6167e215883c8a3f14d42d283710732302428f84c78aae06840a741458b4a1bec34b89dd066a0e644738403009e10440a280a10a3e053c15980b506d220f442386470fd60a721d7c31313a6002429482eb03d227744b881c3029e0d1638c80630fa50cd618989c2857b147c66842758da213c4528414b8ae2172c2d741478daa167a0a2c65d0df616ac2d886b1043a2c5c38983710a5e2ab41a44009828e22bc48989ad0012052c4858335123a240427d88e1080a2a342eb8809069e03fc08b811b028a136426b8c410a6e1adc2d7821d04ea0d143df8367057a21fa13ac91d11c210142eb880911e62344403826f04ea0b0c177891f0c0212244b48d250cae162462f845b159e0f9a1a2c20b1a5d0cd66d089011012280a15ec20504de0b9c17a80a08377172443f4171823601cc1a782ef04ee09e419b833502e21274477414b89ea104408f834f06d221241a286fb023e0d3c4a6831313920ebc1cc8ced0141051e26388a7135a00240a3811f022e050c0a281bb02960af4453442987e6290c67282ef19cd0af63fc834f06ce21dc4e088a101060bd43fe80c5085233aa0ddc8a71a0a13fa0a3c2bd0376051c0a5872b81e21caa0a3c9c1028d06ee3fc834f0e6601cc0a689c9029625340dd473389fe052c3fc8a02857b0d3c37d84f51346104415e831302961ccc395c0ed0ff90af618982bd0295131e2638b1f0a6a1cac4524b1f898e26b44558b1f01fe047c45288a309f6320c44e4b1f898e26b44558009069e1cac45288a309f622742eb84051637134c35986b70e2e2eac2d74a9180ce03c44a6814d037706ec0504a03869e03cc4a689c9075e0e6405049b1841e26c21d7c34f129a27541d744c780120d3c4d684c701fe012c08f81170236050c0a28a0309f623dc47e853509aa1acc38b8b8b06260dc447f85ff05de09e413b89c5067a1f4c4778035163d280e27f8529125e14d4430492f90c213641b48bc4898f00244d684c709ea13ec47b88fd18b60d3c4e489d512e22534397823313222a441b889f111fd131e263892f0a6a280c43044c7935a131c52fcd1111f9131e004892f140613fc4f584c714bd) (ReplayFast.packedGroup 6 0x77a09ec1e5027a0ddc193812d117223ec608899706ce05d4537821f10e6032407581e900321f4a09ec6d5099a0024096826d11fa04f40efc40d0dee17bc2bd8b6b086e077a1fbc6cb1a0d0796004888a82eb03b40ba40b983ca0fdc05c43ff8a2e330a1fbc3ff09de13ec0f2800907ee22044278831114a111c44e444983d6287a223c53506123574455836d116621a453788a9098a251a181c53506050fde00483ff09de13ec0f28369105e20ac3e88839106620fc41b83770a6a28cc1fb433b93da0cec19443ff87fe228a181c7171a7227b4355855517c21bfc380832909060c0a1ffc1e518b50c9e0218045064d079629481e4842b00dc1ff41e591f221640f288a282eb0c6c0ba41e583ca00241bb888a82eb04640ba41e5914600240f285a5042a13d444587f11172238c47b853507ef2afc4cb89270677155c11181b5067508560b58009025a13fc44587f111720d9c43981e913fe265c39780ff043e085447d8a6f019203ac00c83f70fa5085636a821487ef0c6c0ba419183220e9210ac1e5027b04f41fb873c827b04f423941e58012079420a84f5042a09d447e4215842a241a0f2c009025a13fc266888b12ae079447e44378b8216ec0ec8bf2884b089c2ec8d391a9e154c56543f78a5620ea1e9c0ad11dd0e5e04284a4867727f44f686ab0dfe2f2c23b8b568607088c3d142cf8d7a1c3c2d642758a6a27b44a4888a842b04b410a84f5111a216c136c5d906ee079210ac88710aa0ddc4ab81e5844e25246a7892b0aa616bc18889ed008611dc33183d10a72044c3b5876d061e1d8c16c8ba882eb12e438e417199de00ec2654009801222bc6d08529001224020a5c6d50429018e2d686b1171500260048063017321041b488a680ef366426a40638a52002447c402d92ea03d41ec400980c60d3c00480770fc202e40168a9481731f84031834f001222ac05c8413114a14d416a889d02961afc36488a3187605d403987e1069e05544ba87d913220dc40c889f102e222b20a5c34f0a6a0b5444e87e11146052c0bac0ff022e046c26a81710d662e2c456414b80e60d3c4d1815312ea03ee07a87d8817322ac1a780090df6047c399830303ca10440398155034202e43618b4909c502e61a786fb023e0024145821d0606100c07d814b115101de05c8077139a018a05cc00900c601dc1a786f911a200b405c834f0df22344016823b0d821b1438d8cf706820b04050806d038624b40ab867d0c3205d41b240b98a5208ec37c834f017214d416740b9897a0fda016c23b0df20d3c08f830314aa364c4d1802d07b101de03b86d718b601dc36b86bf00c600240f288f70a6a104c36b86bf069e02e4039826d01fe046c26a86b31a1a25c447e8b8b084a23fa136c6bf0d8a09b40aa40b98a6a1b5c47e86bf069e1b1467686d704ea03fc1a18399072e028454880b900da03b460d42bd8dae23ea0f2c34f0e6603b4223417180e610da03bc1e502e201dc37d806300120af419d8413110a14d41a785cb100e10141b4883700e60f4c07f804b022e046c26a86b31716211c21bc5ff05de27dc2d143d380e60d3c4dd8154867705c419d8076867b01cc1e941e582e201dc37d841300c6002415e833d00e607941e9c3ef0bfa10ca19ec885069e0cec29a8369106e2f142eb880686771bec43042bd98b605c603b852902e223f41e9833b0a6a018c03986cb069e0af44e980ff00960cf426a86b3171623fc2ff82ef04ed0cee37d806307a601cc2098009057a0cec636843710ea0f7c2e484330bfe24221e9c3d311f902e605c804902a50f4e03183d30a6a09d407f844905790f4e37d88f682e301dc37d841300c60d3c00483d300e6224c301800900c60d3c03988930a521bec363859702e1180e48a85fd086626e41f987c88b2f14d40048063069e01cc44986c7057a03fc025833b09aa234c47d86b302c217f45c58bb7153226e44ce43d38a5201dc47e806307a6112603680490df61b2c1a789d3014227241cb80ff0c0614d413a43d38df61b1c031834f0012224c0b8853504ea03fc15ec063069e00240aa81c303421bec36589d307a509d626c840511ad05c6482851b0a562ba431c870b0e7a17ec54c89b90f9501de0048063069e01dc13a82bd0b2e316c4688170884b17fc212417188262214039834f10c20da418987f9089227ac423811b0bfe0bbc0b885a3938a2672224c44902a9165e031834f057a047c004828b043a01dc18184030296221215ec06304ea01cc03b834f11a200244498447057a03cc4d98ca30b450af6209834f00e6224c2c483131a1a274c05089b301e2260c15e85ff11fe23f4214c5c910e509d6031834f00121044181842900c60d3c0048411060623442948274886f241c532887484eb0d3c1898d0d13a6028403681c31126055c0aa80f101fe1e1c3d3837111ee14d461b407780c60d3c468800900ee24bc13a841303ca01cc1a785fd137210d421983f3133a300c08b8155018223aa13ac34f00121ccc07d81e586d2210a07dc34f00e6047c0aa88d104ea0acc07d8ce712ea079213ac34f00e6047c0aa8343067e1b4413a823709c6283c67340fb8bfa0d3c039811f02aa0c4c09b88eb056603046738279086e03ec2cb80cf0da524be031834f00121044181842990c20d3c1898535125e03fc1a18371181101de031834f11a2))) (q (q (ReplayFast.packedGroup 6 0x19545864a5b891e1572524c72115f2290e6af870b0c260cea15dc619057619ea19dc45100260cea520c5df03f2094251ac1990a22152a512c17d17590bbe1778a2492d714444b54a338c32304a13dc27b1b2d289603880c4943b30d42cd4a0394060da462647f3801a00143f942238446280a507c3691015280e36e870d074e002440e49ff86520cac116822b14e123ce0f58714890f121c479831b07b11906320859893fb15dc2d545d38ba6175442a4129817604a24f5c57d1a911cae1f785fd134a1cac5fe49d380760f5a38ec0550e39273607a8016939701cc0338cee9393011c02285ae92f71be411d8348924f0f3c1ea897b1189079e30d81e70b0d1dce3748bf114d50cee00580150f0d088e1b4892682f705ec3b986b50655060e3308223067506060c1818113da0caa4e0ca2b00661c6a496c5f1125911ce376847288c31b6423044478dda111a1d1c6f50745215e2fb89c0829708240a544778dc2215a1a2c477068904f6375813c9387041c64240638dca018a38dc4450e3512ce37284b28ae70f542b944618df21182139c4b104e5180e3758ce88b9f14a430144478b9e111a1d1c34f0745270627a8a7290e317dc43849bd8dca2c924dcc0bb14f9048618b8120806315ec01849b3808e2d9a4cbc4fb187526462768c0684331b2c10c49838dea33ca4bac1cb162525a605d89fe87ff14741ff41918daa06424abc6f51aed251e37a89ca84831be412049418b122e7a23fc31308fd08562338214925f0adc6ca492d8af626d2493c523101523be2f3825491d71a2c34784570921034e0d780d291a31bec51248a18c962d3a449c013001633120adc05b04a90486090815b01b12216036815690af171420184d690771b1c30e483987a20f542d5480798261fe62278ae08f871be452d47b180b617ac12b42618df60982094c12911451e9e15585ac8f4719445ac477f8eb21ec2212c52b08491cce64481388e5f2f045de47158c7a0a1414d462f8a56146c3f742e38afa166a14ac1e9094a14ac28d84bd0fe504a647c8369107a04a41b3800911721fc414a862f06ee31dc17181b310390b8e1cb8bcf05c518be445812906ce0c4c4e9885910e627744b882f5010614ac28d88b711760de631e829c82530da441e800902520e5c5e783671172222c1bb8c7718220d4c439872f11f629bc064874701ce2072164c7010a661c5a094c2950fe22f3c45c8128852b1c042998b290e2d04a6004836710e61cbc47d81fd0bc604a4164859508ae0a52164c455052b20740d9855c8253178c0fe839713ba0c4c4e9800904920d5c1b3873305921bec295851b097a04a4599837106a60a5430586ff13a22ba2164c31311a2228405182950dfe183438a837107522f8a14ac74112ce1edc164837917d60a5431747338bc607f458185950b1e00942b9830d10391cbe0f484a50a56146c25e87d28e5703d44b7471d80b21d1a31bc07307da00f22e6c51b0b99002631b80091b4622ba31bc009120112ce32e8c54832315f45ed40318be2051a004c0090c6e064429486d70062145c29284b28e3718f41428a2b05360bd404444b396b220c41b6886910da18f4385873d05ee0a6c14e82050416022425987d88b6f16dc41f46ad912a223468188868c6f0644018800906d20d9c29486d7105a145c29287eb085618f4385873d05ee0a6c14e820504162a043e384b3812602441d289f4884b146c5ac42e387620b8c2ae43978a72215a171c2a505c50d4e0da83b1016215720c8c03100120d4c4518369107a07a40c8872f0fa6019c1058085094a00f4515839707da30921cbc06704160e5a1a9c2eb11450c0e10582050fc509b61738d46806309b40188d0a84db00c447c40fb81de03ea09ec5db080a321a05cc58508f900c61368637114a14d435688310012213c44087df1132227c09e80b906a60c0c1b880310da212a425984b509aa03fc1b08169031a130c0a843038a6a27444928425132e1aac18186b30dfe1c04087822309a60d146d48b668c6f04f425886ad001209b442780b906a618dc1b880318dae145c292883106da21a457f89f510da1f641b18a1d006118de00488810c6e03bc07a87d910620db443483190502145c331463789621b5c26585170a4a2d641ef86d710620db4434863d0e161cf438d88a90bc607f45628591115615bc31b471b8afa18dc56288aa8d931b4425984b50fd6198e1af866306c9121e2c1847d863223ca1a2cb550cca1e8c3e184870ea10cc628b8a0c84db04f41a2813d066211f41bb8367025a09b435683690fa220e4419882d107e211455f842b08f6211a356c529027911f600486ac84db0ddc212826c866304f4294833106d2002409e86d7017214a423e84b1099a0d4c096826d108a1bdc3958c7f182210ac18c831b01fe00c4226468787e61672031c65d00c5198e0cb81688c07357c385851b0b4718d445b4597843e327a0c8c0ed0636057c5808365050a09fc0c88177010e146c00944bd8636057c6968012894b146c2958085042228ac005413d827a228a239c2270bb216c44a884031885111e1138b2285530a94154833b97e20ca2171c0b1011a1a1c3bf82e2827b0da409e883c84eb260c01d843283cb09540efcba900bd04f642c813d03ca00241bb832716a2238c47b8535124e09d455f833a827b04f442c41758daa) (ReplayFast.packedGroup 6 0x1ff429487c706da1ed43f688b3195214d42448b9715e10e96007800d000a1f640078005001a14a465e404f801e001400687d311ba1fd419984ed0fd212c43f9800f000a00343fe804f0c3e202440286350c8a145c228404f8dae23743fa833309da1fa4258803f001e001400687fd0642026404b804f0096295c40285170a52155c0b4852f09d21c2c37988d30e6e0e92404c04f0096316429784e90dee1bcc1518c67101123f602d8b148fe70014006800f0ffa1fcc0d487c70666363c0078005001a23743fa833309da1f4a46ec00f11b91f76055855c8e6706c43994333812e013c02583330fea13843ee804f001e0014025800d12ca1f4a199c00f066623763f98005001a1ff404c8097011e25c401f800f000a00345b588ab8a521f1a400c0e718291f960828b7c8667003c00680050fa60ccc3fa800f000a00343fe803f0dc6012402587e51012002429a88010f8e03cc0e2814e9003012402587ed01b6131a3f6c16b007e003c002800d12760db40f587b50a2e023c0028525150228ac22847e5801e001400685290f8e0da41b687e10f6a149428b86d70e5a34a42284333812e013c02583328fbb1bcc63d433392ca138437983328fab1afc026c737130900fe3ee803f00960134007800d000a0c4c1a483850fa900fe3ee803f070a003c00680050fab1f543e386db8132025c04786da8fab003c006800506d21f6201fc097001a00fc50a88d2807f148c01f46db8a5225c201fc7dd15de1b6c025804d12ae00fc3e7834d001100fe0078005001a1ff43ee8aef0df61fd437c82a30d7e012c026895706261fb41d3834b0faa176401f88050e6e1c2c6af8ac30fc91fb6404800f000a00343fe87d90366257a3f2c61708a100fe3ee86fb0fea012c0268957101214d437c82a30db61f943f6803f00ee018c4f88801020e0aac37f87010f1a2d540d8855a9003013c026804b17161c5c389880106e2195437c85c50d9e0d2243dc35117560f1417f8888904b1c84391882515360d7c1b1831b12d52096008831912d60d82151c8fd0546147448747ff80e6047c553898d1b111f264c989dd1b110a8e151852511f90a8e45582a3104a2f6c0b5836d10f6302c5f1855119c618f414287ff14be1f2446480111089232622786630d9e1874617867f06c6026c50a48458ffe0a1431e844f000e27d461783b70c3a314438a47c9850a18f41a882f30e2a0a7401a820515021f240e5806d01de0c6c0a680d11a591ffe396838b15c61ffa41dc38b15c51ffe396838b13c21b1435f8b5a854723f448a88ab0e5a2474608870717c6246c46487ff0a52149428b884516da0db40d48cb10c1621ec52b81350aba155c4af828511ba03fc5f6852f120e2d5425884ed0546138c33f883a984f08442d04915922a23f452fc6d70e1522ae52f88aa922b11a448a8c0b96da145c47e49158c3e2f8c608863d0c7221ec48a8921181528a61c28a289837123c16e8690982303945ed4c0b84022c0a0a1cd890286263219ec4fb06793026039835104f1301e1178998954f13d45534c0587960f1417c888897e71cb44d04bc586320e145e2821a85e32fcc0e38a1911120bc25f9c3c517e60f2a5fec38506a9254e444895297e70c144444a958d8a1afc54a4be397c623f43408bf297f70d445d54bf38a521b5c422870b06da2fc628b8a988a931bcc47a854897c7297c39b88aa964f0d2c1808b270dea33646c44bdb908a14a447e4bcf8bf227920c1c37b03052f2e6a9838b0c321c92506c6f30e410bc617883c284c30f2c1e2838f1311048e0918a0d04c12f161a5823319bd2f062458554977f1cdc3854bad8362015c2ae80b104ad28f62f986690d4104f62f586e1044e101409e8b0d151a16c429b86b90af215dc2a9832d055e04345d646878af628f2016c07309de0d3c37d811f1956268c016815288cf17f43434401806e119c2004bbb85960b743b14bb5897204642724bad94f6259c3af84830e8601542104bab87960f0c0e5888882270cb4194818502252e7e65d81dd13a51abe1f883e90d5d1e8e3d18868846308c41f287970ef101de373807696ff197c11285b096f30b7412a4b6b81ca349a3d1c63d0f450916360821d048a2efc2d644d782121b8c2f181fd14de037c073832d043e089c3a1879b0812135c35b858f12c7258c2c8415b8bb6056a54ac935152a1c8c0cc836096cf04a44574b5d85ba0b2c4b347af8f2a1eba5adc35f05761c825abc53509b1088e11183690a52202a53ec6f514f90e1e36283871a61136e28b84da96a31cdc4f949fd8cae27f2465c28511960a725a4c28906bd1e1600885830f092cce0728b299a12228a592c36d10d12c763788b1c96471a1450f40cd819603346964b1f89aa134c08789b294830b4c5204b1b8e261aac1538c4696270eac0db4187830e25a20e6c1cd1b120022586c6e1080a175c2d74b0582fa2ed257ac517171d2bc6385851717752b962958c270e150b8e31d82e295c30c5c5824add841a0642506c4ed082119065068640959f1b3c2be833a959703fc4b44abf87a20f3c4588d2511912ac61018c9a955b07ec49d495392a6028254ccbbb16ba18d443e4a95814224d466b4a37893a28da548cbb716b618d448b4a098bf22822543c071086129f61cd834094e7118c3258c9694d717442d6434386ae0d0a532c68f0ab6)) (q (ReplayFast.packedGroup 6 0xfbc36c80730e560cf4103820f0132267425880ef0995244e2bf83dc92230d44544490d809e1044502490388221b4a47ccbe3037e2352453ca9b0b89223e2068bb490ef18fc3f3485d8b021c7a422c2cd06e60ec2420c4ed0cfd1da61a58cdd070a086c1e282ed0ed1208610e8bbc8fef104c334861c809b013443b87f711f11ff631c89fa8fef14a45c047738bea1cdc18086350cd21a821ffcb1d02a9013647c8c05009a0ffa14fc37b0cc22a2c4cc404d914e013414f885d05e6111431e852910820a1438a8a29053a07ac1058205111e2b9c3fe808906ca033449d80d101ca25d4410402d805a023c655404d8dae013214fc249150a0ffc3fb857d0dae34a4294844f088a27844898285145218744478655053e08441048aef15ce21144fa836516de0dc41da83b911122cc448180b3019a058c65c8773029a208214fc2850a520a7c38a8aab05f22a023fbc3ff121a07f414287f7145226523fbc911150a1b5c4f0891307fe14a442080e51042038407480db121a113c2f3824901761f24142888f137a060c209861d0caa19dc5978715058627a463584790d1e05e410f80ab0fed2cbe65d8b370cc61b2c3688ae7165e265c265860909de103c2e04a858c7a194428b8a84980b341447c49839296079c4c1418f8b021c846878934824f049c0cd818f078d300e444836097f72cf44c481bf10f52f8e5e483c3071a2c725edc98f07912f261a683c507960c144c74bc38daa34625dec2d31afd2eae36a87070df12e7e1a883b713122e0e08d833e95cf0c645734b8186da21025bec3c106c205744c44b3f8c0e345250fc11b014102a6113830901760cb45628185143e35f415380a91b012cae59f8b2b037e27a25bdc2ff15492dd6008828103d2198a5b7c4b10cde1b4a5b6c3190636005a5adcaa7089e2a642948a96969b14744884aa78a4a145c5dc4261915a1cb45534005800a098243dc00510f51ffe00287fe8f9300143e44143800a050a59fc00518090bc600282f092a700144a94a95800a2a5259ec00517f515260028548964f001459341cd800a0732465c00511951abe00286ae965f00145cf48c7800a231a4e9c00513a52cae0028baa85df0014177472b800a1caa590c00519152c760028d88962b00146c249d7800a275a48ac0051229262600289888ed300143b44a75800a29d2534c00514d128660028a188f2300143c84af9800a300a577c00518411f3e00287ce8f0f00143c34a11800a284245fc005117d2b4e0028b2a93d300144f443d7800a0f5a1eec00507b9112e002844a933b00144ce444d800a11321edc00507b51106002844095a300145974993800a264a4c7c005131d0ace00282b2926b001449a48f5800a23d2429c00510a51e8600287a091ab001446a4889800a22224b7c00512dd028600280a0957f0ac41214aa7915a0e2c5718abf1aa60d8c3658aa70e452afe456838b157e1c9439182bb0cf52afe456838b157e2b8c553c511154d2afe1c58ae311a611a457c8bb8954f11a45dc4a9786da211a549c4ed09bd2a1e0728bc294e70da400287d3089a10aa528c2d30d1525fe37d8a51023e13cc4bf4a598bfe12745434603880a175c32e860301fe2dec2594a3d8bea181c11d85c094472b4c27248c98ce60e4c39245a58b4a2322422c5a510890ad62d282b48247169409141e78b4a079a15dc5a505750a8e51e82a28d0f1a1c15142458b4a09123c2c7850545281658e82a2936f16945ba49ab8b4a2afa4d4ca730545121e24382a293232814151497b92f60a8a23bc47705451f0e3e182a293033484151492d925a0a8a018c03105451cbe39782a28b6f16942db497d967e0a8a19ac5a5066910de21b82a282eb05d4151497193220a8a4a7c94f054525ae61f82a284330864151495799660a8a490cb3d054524764db82a288c31184151424184820a8a42bc857054521c643882a292372b4415147a98f520a8a48ac97d054511ee23d82a2921f2a5c15145c38b860a8a483cc1f054523765a682a29013329c151480596420a8a3facb6f05451fce64b82a28fdb324c15147e999220a8a3f3ca5905451f865de82a28f231e4415147cf93560a8a37ecb8305451be65e482a28def2e0415146f195260a8a36dca23054519fe4d482a2847308e415145b98b720a8a2dac5b5054508d611a82a2847f08fc151440d881a0a8a338c671054516ce2d982a28cf319e415146758cea0a8a334c669054519de33b82a28b07160c151423b84760a8a33dc6f1054519be37b82a28beb17d415145f18be20a8a2fbc5f7054518162d286048c0f1be415145ef8bde0a8a2f9c5f3054518062d287e68bdb169433d42478b4a091a2e2c5c5054516fe2df82a28b7b16f415145c18b820a8a2ddc5bb0545161e2d289208b0319bc151457b8b4a19fa228c5a50b0d104e2c082a2882315ec15140998b4a104a04bc5a50c01023e2d28410809f17b415140498b4a181a01fc5a50df9003e1c58a0c801b18cc34f40058db600fc0078005001a32f201fc03f009e023c0078005001a1f8436d87c700920db449d87b503d614840448a2b0a2a1142025c3c7078a0bcc1aa404981b6026404b808f0092012c07289710f9e13e44c0404f800a0034007804f0fa50e961da835e866709440548252809f1b5c1d283a70666013c27787f509f61fa40078005001a) (ReplayFast.packedGroup 6 0x32e36b8b6b14be0db4065887e96d706a4004891f0ada35ac52b88e109da242c5b5836d112e21fc1c28aec86f30a141bc4bdb870a086c6d28cde97b31a3c1488688979317f44d24bb392ee2ace2b682f6929b1bec4c78ab314e915ae39c856a82bb262417f815d1805048608b80ed129a0484050445d886a117421942fd8c3e23fc480858911161c2c35f8a9505fa228c1c58bb30e410bf61b3836910e620f417e852b0a36020c45d829c89231654248869096bf10445af88d70bde094410e85bc978f175c6194a4d91120d7a3cbc1bd07120f1a3b2c5150a4222da333c0a311f1189637d85150a1212dc55784e9023e140a16ac53505a90f9660082d303f2177431481d30d221a2c12b8beb0c4a165424484850042199c1f287970f81168e16981f90bba18a40e981830d22095c4a185950912121424780210d620f943b28a8a83a3263c0e8800483a7177431481f905a6095c2ca8691191e008420e8490817f02fc0e943598382074405042eb8c8a168a159c1611a8a0bac069cbc711160acc40e8bc903d20dc445c86c506362b9429587d30012006404288ff12d226640698a4d10b2082c5158c24856707a44e78bc90d8a0c6c1ac8ae50fa602140bb870705660a725e4cd2d17912f1e1898d2d074e2f1a5e4c51b0a5622da5e3c52b0a36197a5ddc6350e1614b43628d4b12a52ece47d8655088d2e4611385d904922e4447d8605088e19545d986a105860bec12881f910e52ece30f8647128a21ca5cdc49f00992e4636a8b9085a3089c02d85db02b607b40fb82c505a228d25c8c97710e60db42e7883c9703024c251499586e23514580835f132a22da5bfc1c9078d15ae24f856b17b52dee37985410e452d9e315879296cb228c5aec3690aa12d5e28a85210cbd2d1636a872e967b179c47f8b3d114600242e78c5a967b092436a8648823b04742a64a938a22153227bc4b10cde103454985f309ed0036334800c90bb19ec42e4b3382d2198c04d8cda954702cc13749218cde12c4490479587ca1e543d2445997fe0182094caa30e1501f63b283e48037006c22c807c815304a4054413d825204f2597c12919412c7e0948bba963704a45c84b1982522d72471c12911c52c4e0948b1a926f04a449b48f9825223e238ec1290e3924ce094893295cf04a46234573825215ca3c6c1290f1906de09481b6926304a44984acd825233ea545c12919a92a260948c488e8f04a43a34a8582522f7a1c0c12907011d9e0948766837304a40dc4a7182522f1a52ac1291765259e0948966887b04a421e474182521d023a5c1290e951e4e09487928f5704a43d5475182521d423b1c1290ec51d7e094875e811b04a4046475d82521d72526c12916891e9609487a48e9b04a43a64a3982522b3251ac12914e10e0e094838292ab04a44aa4a2f800e00441094a07930208ec52a840e913f122432e8c6705221a3a357c00913e5197e5ac8013002a002c53940f782d603da29ec89f1791143e28786d28a27144c36942c78cbe0b1c34744f7893213dc29e840d0fda1abc21649ff8bde10444f24921881a2a4a47ec5170a9a0bda47cc6ed13fd0b5637282d48ddf1bbc58f48e382fa2c4a0bdc17d02f5176e2ed88fc83071ba40c14641888619020c0c6e9030123261a88a388e5713ec395489f869a23e2447c6eb149922162ea8b7e8dcf1b9c5ab42ef81220bba436c39f145d214e1a888848fff13d444747a383962dea39ec34d0ffd00161a580048e771cc446441cd812607322a8c2f718a5002639b800889ff154427f45038aa2140a280c5510a01074e2a881d28a5b1544296456d8aa21cf2251c5510945129e2a884a689431544250454d8aa215322a5c5510a9501362b6804c83a3074402641c18382013229ec53d0099145628a804c839f073c02644eb89d60132279c4f3009913f627e804c8acb159402645678ace01322b0c561009915ae2b5804c893f127c02645698ad2013224dc49b0099126624c804c8abf157c02645438a8601322a2c545009914fe29f804c8a83150402645218a420132291c52300991ce639d804c89f313e402647358e6a01320e4c1c900991bf639c804c89ef13dc026451d90a607243988a191192336436581c7180619cc0078a3488eb19a450340098e521cd400444718daa192c37e43978e6e0c0459e43538cde10342e041298252238a17bc51d009904a623a84710a3a155402641238c7a2482065cd5f0c7a3302004c0bb00120134091889f102622bc5b387df11321b5c29285290a2e05145998831150e0db40d48bed10d21e8c09d895f0aba21b438588a501561cf423d80cb11020c2449d810103d6007c38a89ff05ee0dec5ec884e82472a246d08a89009a2a140d98b9b174a04a436b8b1906ce0da428b842b0fd6257c1cb863d107e1c2c39e868108f6032c2378c7706ee089c11683b106a624ca065c3130cc634b4065812295132a242948900951314a40944a85817600241118828943710644b9496f87de13ec4b74419943610645b242f58d7e31d2173c2f505ce028251ccb1d046e28e44c6454999b21522517c193102e1b2c39149eb869e045c4a347af8bfe3322248c45507ca1ebc24849bd8bfa28ba442c1cb11090ac61588b36900f201c51447cf83961f3a4cac289089918ce36c85fb0c6615f459689eb0b3212d410389d28e57))))) (q (q (q (q (ReplayFast.packedGroup 6 0x554036826303ad128619c8237163a0d3c08d833713120f02249cb1d069e214c50f815086730d3c5cf88c904de09e603681d7931e0f020a1c06d195d00ce37e8143062603441a784930066262417f8b9f02360e8c4a6823304c6053427f80f5090500ce0eb80d10926023c0a18313069e0f044c7838f072201b4137827904660cdc19c8097029a1b540198787019e03bc27f862512fd00ce019893f08be12820ebc143070a075a241c08f1956120a249c34f09260c043d744938e7a13ec18984bf05fe2e7c1d1821d11ee034424985d111fd124e2498900897f050c1a78af289532424254890a895b124c48484a999a62412249c53500c623fa241c0ef0f961ecc16a87be887714242a541bb923e06ec48c4425869e0f0220bc8ff06d234021cfc4b507b5070e2908515177103b60768b01126a0e741cf81c30e3108d62c1823506a50cf619e84ca881303fc4dc437981ea01a40a7433d81de2732193c49f1111099613287aa85cb00a42a842cf821a35043a641f780520bda0f6c1ed08122fd43cd86ff0f25075e1a881d683db1c3c35e833d0c1e10240f2c79d0f49075e18083c082930bb458e407f8026005459940558e162b0c5484029864e0ddc1b8853503aa00a402a814900fe213c4318737034e027c415852b038a14a41e3851b060a2eec5c7407f8a6a0c9c1b8837700fe015438681d7115a17d45b584a903ca027c59441e5915a07ac100897910d2074438a89af0d8a1b5c22f8ac3084a14b20ebc535064e0dc41bb807f03aa00a4371805502920dec1be8535116a133408883970aaa02bc04687c111fe2a9c305866517ea1acc57384830ddd0526409880d0292209a02ac6e300fe0c9c1bd837d0a6a01520d3c73716a22aa417d81d1070e2c741e341498e6e0c044dd83c681fb083c4de40af9052155a04fc8b3127500a603f832706f60df429a86e3116a00a42f385eb013e1d7404686ef0f5a1f040eb409f8a6a2fe4057855680531b8c03f832706f60df429a802900ab0154247855480ab14d445a84cd022223b44d986ef151a03f432c809e805300a429a86e3116a133408881d500fe0c9c02a8149064a087c26a84d9095a069c3cd8bc10811069e0fd874280ab14d445a84cd02220dec1be837714aa1d743be81e503da1354269810d064a01540d3825483db1d342568d4083cb0df41bd875d0efa1d4c52a83770a6a26cc37786e7095a0c940f28055849e0b940fb81ed0e8500a63718535064e12fc45a807f06f60df403d8a550eba02343d687c100520cb4129810d00aa1bbc0ebc6b317ea199421d849280ab14d445a808d0f82133408880550e860b3c26986b30d6e2fd40eb86110cc90b3e29a81a788361552014c32706f60df429a86e3116a01ec266811103aa01fc19284d509b212b401489b280f714d41bc81a680530c9c1bd837d06ee14d438e825706f21d743a3877d05ca0b3c03d88b30052105c2aa42cf836e155a0eac32706fa14d426686e30212044425f84d50e660cb425681d501961d1a0eac53502121b8c26c8403064e12fc196821d00fe13543598bf50caa16fc1bd837d116a1ccc04687c10ef226cc35b822f03aa2f842e386650c1a163c167885f0bea245a167c5f1009e218a03fc3270a6a1b8c03f8109097e135426c832d0d6616a45fa407f864e14d4371807f044e176419e82cf097f1aec19184d4859f0b3c196433d8a6a1adc19e84d2859f133c16744a996d622b44f988a8867b1ac42d38bf480ff0c84193837706e214d403f80770ba20c94031407f80fe216442788630dae1cdc3858d5f0c6a2bd203fc07f0dae2074451839711fd01fe38684cd007e026429a807f097e147c432839711fe0cf446f8aa7111e12a4596451f914622b43198144897f1b3c18c831b097e22b44d887d8897f21941cb88ff16b62db41078aaa80ff1c3401f851f097e01fc432c81d104e1cdc385863509b501fe18d86d10e1a0e5c47f8b5b16da14a44cb8aa7108e1694142836d00fd12fe25f835f104e079c39b88e50da5147e5b588a3098714a45788b25106112fe1a8839706be0d8447f81e711d21b4c26184bf0a3d0d1603984fb02ad0ca60288b52864f14d426686e3064e044449289d10d5627b408786b30e021bfc19484d3055a16a41a28554905302bc2aa45cd8caa16fa0a4c53506f205221e9c739039e0f221bcc53507a50b6667f82f683a300244c2416385b22fda073c34b0dfa00140e881c113120f0a068c34b04762cfa065c1fb01ce24ea048c31b1806058c050402b920217344248d6b0dae0bdc1428d2901221c5451582f913d20edc1df83bb1502226c1af8363005600cc3688195099605340658828812324046b586d71a520a1451488970c7a145c29285cd109207ac048891915de15f418d89f5019a187449d8d2d077222241c483b51972039459880b3029a20a2048c1eb120235ac1428a29112e0e9c06888650dae34a45cb85e70a2e14942e688490b1202441bc82c313d20edc1df83bb04ae2bfc1b189f500a206543df803914de05340728828812303444808d6b0b9a00d4540809112ea354410b497599762852068c9011ad60a1451488970b9a2124179871506f207ac10582050f7e2a0418d80cd127634b407280d112ea20a2465c889078d17360f485cd088a113c25e87bf010a18f44654b7980ae2de25b5c0090ad9) (ReplayFast.packedGroup 6 0x6543cd879f0a5e1d843a8836f091e36a21fbc5d10cba15bc11987d704f2187c4f28872832b0fdc270835f06c225840ca860109f10e862e8865d0742299a27fc51f099a1054119825d10ce21ac3eb85c7028209242fe85f710f219742b88929066e299c1be83a1880e09e43ce86210c4e2c6c607870117150cde32e86e3162e1ad4259832b07421aaa0a0c68104ba219c4258141158a1c3412e8867081a19bc28f823310d213fc1c4896901fe0cdc48d414190961c3428f868104ba219c1b884ff0a960d841df856309c2100c0a0456384ba219c07f8d368a97097443386cb0da234dc63e814089ff147c12e88670cde103427f86cf0da20c641fb867f077e03fc4dc8363043a229a27fc35f06c20efc27f86190ac5147e11986fd10d113fe33784df07ee1b342e2892f06bd0ffe11383fe89f3262448841418dc60502275c239122110960d2837d0849139e0d48a5689b308cc434887d0e6e2a6438544938a2e124a26ac2ab16a9133e28881990a9512fe1f785ef1239126e0848d36892719bc0aa44838356068c498434f8e860d3a16fc65517a506d605182df036a123c49a8a6488d324a411683730aa5112e5f6842986ea0caa13dc309137226640c2875f0e9a1dec3a18ab104f5109e0da8a5a83bf077c4774425820a060429c818a880b2b2c0a643ff80c614bc23943bf83322a4a1d1ca3502690e662f28d22818b072c18280c481e31bcc0784023803a008c1294311862235c213cc68b04f21a22125c76b05ba092c3af8113021e0cb21c7c6e30bb2256a1a7ca5514e10cfe46a83c6867317ac5d3433789ca12dc2a642b78e720f141e181c111a909a65148313077e286415b8bda84bb09a41c2825c810308ec2fb808084d321cc13486d7056b21f400481dc82ab12c427681548517116c22b842284f302c4498426990e609a443f82790c0e1bec43a85d104ba0e9c19087d705ee14d41e489f10aae02bc155817d0f1909e6294831304ba0d7c10d882d0dae0bdc2928517169e186c36984b509621fe443a81950a6a34ec2ab81a9101d09a637a825d072221cc18982678dae1cb452442638a5221ca12fc0090b9d0976434823390e60da4294882c840b0aec1af41dd97e21c2a0edc5f70469075e2bf8bc8839b1b544814155881a19fc09b8958828317542734137833a153208dc289169d03ce31c88a081e313ac4b2408b841a2a8c68f408186960e3c4c78989151d01b6209861c8067192c31c8012805b00cc03686fb023e00141a7828b047600b4451406d86d21bec1a7811f051608ec016813707323434050806d128e02ec0e6814d107a0d3c37d811f1346022c0788a7280670014452836701e60d3c00288a5128e046c01989eb0f960c4c1d1839b10ea2bb44e38081041621841508d4508d22ba2019c0f3069e00ca090cb6b0a4503ce079883f12160014452812d0a52280a079c00506d22292045c317069e234425c8237024100ce18a823314f90016002803304ce0d3c12e814104f100ce1a7803313162c74079808b02aa1f4c08b8385067e001412c842482ab00cc045898b163a0014068834f041e00ec01c8035097e124c08d811f1312028404c8277127e0cdc509856909fe29640ee408b81e6262c58e8005069e022c01c84bf023626240aa827681e700141a781d9138a26241c78b82811703cc27c808b09b203440168005089a1f2c0eb830104b20ad400b8b9f134210120ebc08b01e613e44c58b1d069e09dc10e899f09b2034401687cb089611343d9834f0a96098c07f84bf09062c9c1c886f50bda1c9a079c08b09b20344016898b163a0d3c0798ca501fe26244e282770f661f2c10e826281170344016809909b2262c58e834f09f627dc652899d13122712019c0d1000a0d3c13480330e7a17fc2fe809903ba10a427d808b085e075c12f8385039610920ebc0d10e7a026427d842f039e126c4c78565067103ce1a783fe81170d3c656800504d2274c57c842707d2076c102808b0396263c1af408b869e0d14079808b0f46075a214c0330bfe17f447f88fb000a07ac06889ef0c520f4e3e4887283bb026401d80390416077427d851f10a610bc12fc45f094d077647f842911f500ce002825f04d203441a784d5099e169c019820f007200d404b84bf164e047c48088f705aa073c1e98157131e15ac5524033800a097c13480d1069e1f4c0ee8205040e234404b88f7164e240416a83d30e72263c534849f00661e8a2d3c34f022e0e1419f44cf800a097c1a784d90b4e133c2d487bf0dea34522d4c0d1000a081c04b86810b51133e2d384d901a2023c65584d5000a16dc3e58207099d16de38684d901a2023c655800504be09a41a785b7039e13e428f8ca501e61834225854f0c1e180c00b460f839e0f4c39c8b9b131d18360e7800504d203441a78205040e025c1e9898f093e2bf22dbc0d1069e0b522d4cb950a79169e0688005041e133a28fc1cf09f2055a26ac00511ae136428f87b3041e135228fc005040e135226cc11701de12fa26ac0d1099f0e5c04b43ff931a0ffa25fc34f131a2c740a6425d800a0d3c12e806d131e0cfa250c5b71091052607780f50f9500ce235808a800b00cc0a48004880b23c43df43c98a6a018a0a4c14911910ce61a783c9194a2622131c4050bae1b7c5f24155866e0f02019c033067208dc58e834f0942)) (q (ReplayFast.packedGroup 6 0x2952110c23911f617740078629120219ec4048a1907161c8416f83c683a7003c11c88fb10b2074c48085df05a618a41f2888b0d1619544d041d391f6003c3f885df05a618a42d181d3148229fc5d78c6f0d1608c434841f98472172447d41959146065447d85c90e5a240437e85dd0c52235c3f8822110b20b4c0fc85a314822ebc345869104ae1654118c661090a008411842218bee1cb448086fd0bba18a445c82010282163c1ef856f0d7215d40d5831f11160094014829f11ee20141a988570caa087440e86890d1626e40588a34832b228c39689010dfa235c0ca826904b2088447b86db04b62eaa12cc4110bfa1cb448086fd044223dc40286db122a0afc5d5821d04b2222c50c8b8d133109a639689010cba174429586d50dba1bf446b87f1117208840d5888b04d208b415a84b30b560dc42b78b0101fa1f4c18c8994856b1974203879f0f3a0ad44f1868b016212143a8837d15110ad6311862b181e30f43d242698cba018c4cc85ad0b6214cc29c837b0aee2d54607862b0d11088601481ab11150656451872d12021b7437e87f11172216416985e7032a08841348bbd0d161a3c10e8227044a188c315848f11162d8c544821b06260e14389878d19be292c3598185135a23da134c5e7177a087436d8b3f04c723dc014888a8443179c32a865d0bde104440288f70052222c30388210b79065642c85e705a61cb448086fd032a195432e85ef0822201447b802911160d34303881d03ea2d7a0cac8590bce0b4c345868f10b2179c39689010dfa065447b8221111605d4119c22717790886247862b0c46179c16986dd0fe222e41a6881d03ea094410e86db1aae088411287ab15122d5456a8a24832b188c2f386dd0fe222e4014853511160d3440e8bbd12be355c35581a509a901960078529114622e43f8806510b208cc2f5819504721cb439b86fd120223fc24486dd05a617a434886590cc219743158d5711da2f843d28b630f3a358a0cac8590bd623ec0ca87370dfa2da447f425d85a6261a0cac85911f6065435f81f90bd608d447f825d12e61064445817393aa086c1c288d502e5097642c81950d8a097430f852b0a46146c45b8d4b0cd21fdc5dd8a1905120c141e386a5070a0d6c05b8355139e05da12ec859032a1b140fc85eb0fe222e45818141175e0f8c075812d0f620c3419c8355058a1d0c1908d5481d71fc445c816b103a03ac0e2853d0a56032428d888b12d222dc1b88d4b078e0c144a9423583f2105434082d30c5217243048a7f028208d437b42338a52003c0328233114508e62958bc3184908ce42c81f5082a17ac0ca86c10d7e1b5447d823311fe18241698629128a094410e85bd14fe050411ac655083a1a32119c73705e106560ca825f11fd065616981950bd61c2c291861f153d06562f581f50fe222e439687370dfa240447f82d30912095c2f4869100b22fac32c862b16c61552032c8a300ca222c0738a6906962c8439b890111fe17940ca41ab869609a41c2831316f9065644f80d080cb019439687370dfa240447f852b02d622e43f8816711f61b542f28415113e17c420887071439059e2f28489017608043148b03171205042c78a2d053e1a441f083e30aea0b5c5458b630e861c5c62c80df11c5019620a89d706a2148c28d852b0a0622dc5e188fb0a3614ac45b852313ae0d4440e8309082a08042f080650572163c3b986b111fe2a840b340658c3e18a438588ff0d8a1afc36187730a3a0194047890109be00a447b416784020c7c06f88010bc206542ba85910b1e0f8430f89bf02cd0656100831f01be20042f0860b0fe222e456a879f032a24dc566862d0b290656100831f01be20042f080bb0872059c362870b04be187c47f81410572295c244853102662fba0b3c60b01761fc46a5806514322f2c1e3890106e212bc38b415d847209ba0a0c2010b2904de2468690801f098c007411b8dfa2dfa079c3191691003e439882d0236003c43786d705ee145c29284d9169e295c0b781a30356003c437884b0bd61224340823310d209744338a6f127621e40f580f3032215f44f083df0b3621fc20f80490052060c5a1411b905a1b5c007886f046621a412e886705ee0ad42f2848902360504407835114ae068443d872d10fe00a443a84b109de132c1948156823720b40a0880f01de04dc28b85250632046c3314141801e21bc17b86d709ce0ad209bc0f501de1ed2007c873001e21d4119886904ba219c36b82f7005221fc39689e11abe145c41d8b4e801f003c276887280cb05746a5879714322af42a6400f90e614a4258882d0dae003c36786cb05ee11f418d87b5132e2cec407400f8dae0194119886904ba219c3858d5f0a2e2a645a786130c2a185c0078b6f06e20cdc43f4065846621a4032872d10fd0196119886900ca1cdc43e406580ca0502035c5e70cba0ffa032c4ff0e1a147c3408195046a124c03587b500ca083c5d5406b881a19bc25c81670cfe04dc26f40658a3e019411a840d0cde08cc434825d0f6a288c438806b0d9a1b4421a827506a620142538a33074a331a032c235081a19bc119886910ae1ffc03983510f6a274c22e843500ca129a0cac25d10ce065419bc5d1066d06562e8865d0a3e092427f84cd082a08cc434825d10ce1b8c43587d706e20df41bd83a110f20fdc2d58403080e) (ReplayFast.packedGroup 6 0x92446f88cd0092176c1c781eb0ade25442cd82d112810a5607882270bb223fc08dc6d50e6a18fc2fc84990d3e148428a86a90d2a1b1c56740f1817e0adc11385d90dc60c844958951088e16c407f81090806241408d8d4301e223ea08dc0bf056e046c11385d912a224ac191824906420d5414a42b7844e17643718d6d1256254441c838f0b62010c08481050af204c415382e1056e101a170c79b0f3e1d0c3a8802316c10ade15b81b118590ade1138951088e24ac0978a470401046e11385d90dc6046c6b6895110720e3c2d88b7900860424082857902620b2c3a682570f3a014c20382530912009c211411b8bb21b8c08d82db044e11a441c8b791752095a08dc44711520e3c11385d90dc616c42bc86b90ff6231411385d90dc635b4196810902621b8c11386b9065a154c1b885790dfa231416182cb05ba28d408d83c710860684071413182b62ea460c412f826204bc0118bdd054e28d214ac949088e0dc445482b7122d02fe2238823017e0d9c0078295141d02fe2238823061225241138371064209241aa85d9102602fc1708445089e18e45e18737104e2ef40078295050a27d42d242e189b6207205fc3e70e5a2f0c1e283c30c5e21b405f42b58ae219743748a671252075420382b50f3e1e743c08b1b0d121a2c24782e08317122453d82dd03161a421ffcd2909b5088e111881280bf1d5402f875f1af229fa1fbc81d07fe100403283f7101510661cf83170da510061ff8813070a2bb426d43ff86d20866405852910390206040821887ef0db400743e785ee2072197c5f310090a26144866283af12c425a839f081e23740eb432b8c86003a03fc6d713c20e2c3968aeb104a2b8c36588d30a2e01fa177c28d074e019456086d706da20bc41f880b061200a4084832b10920dc44f0872d15c610aa106c5fd041a3022031c5d50cba1224247848503aa098403186ab0e26089435886b30dfe2b9c2d587930572305a130c5d50cba122424784850a6a14e43b3857716c6303c44240378422168401b8d1e83ef10841f3841e8317102c5a1879b00b20a2c3c941818a720df45f6818102f6062a0e1c6130c322c2c385418f85de178c0e1818f123209240fb8648831f070c58885e70bc6171c1138729031e21742848a908387089c17784cd0b8e08740e18a61081e16fc334833083870bbc2f3832f04c200a420b88ad07ca366c31c81c284c3179c48f8417172e09846cd43e5972a00a437e432f844e104410e85c7140a0bbc12480090fc20fbc48087e107e60fbc238863f0daa21dc0148499065e14543548b57002a0bec10943a18cde1b6c3f483318fc21b5419842ef843a089c1d085e30bce0bbc12483e5162228c44828649092613da1f2c5eb0bce171c5f383e50cde1b6c3f4889d0daa1cbc1b4842a87cb23641d7c95716790e8610e82270bc6179c2f583a10cde0ebc48243a1843a089c1d0433186621cba1d0c5eb0bc6179c2e383af146224141d283530d9e0e821d7cb5117cd0e962f18a31081a24121d0c5c7049216fc2e086c108222c4439b8a430a2e19221adc70b0d7e1fa2197c411088a00343f484990d7e2872194c209001d0bc600a800b00260f62177c5eb0b8e0bbc46d8905162210342c085be85df24345f342df8b060f7205ec20d001d024e2518789012602f4123c9c5048d0b165aa8688843308643e1417d8a6e05f42ad42b98a6e0eba0f6c53517ea075435586b50d6607b426942a38c4e18842f386dd0912016c211858b0f621a146ac82dd18b21aac0be8b128523309c00742699422003a12fca0704761ea212ccb190bd1095e11386ed12b625442bc8a348473125c354423185f6003a110c79d0e99079e4a2800e8377242452b88d883570d440d58b1d07260bb41e141ab878a0f2c1ca8988831b1b5c694842a816b039c1a58b21000a0c4c3b4838501a21cdc514821b0356337c0dd818d001e304c222844f0c7215f429680b513f60db425041bb800a0d2c1c283130436337c10e8769035628a459080d10e6e039c0f38587016a12a4110800f03760f2454b42218ed21cdc002834b070a0c4c10d8cdf043a2c84068858701ce28a40f380b509522bb401584ad07922a9a05ac00506960e14189821b19be08dc3b481ab178a29d437d8afb05fe2b841e08169100e02d445f851304161c14150418d85e6083468f846b12ee0d2c1898385043606ac38a8ac3078206340098168840335ec47d41f989561af4282888e83ab14cc61e41d3855e1e9a0c7c67b031d065667884a280f3054403c815280cb14a40324173840e075a075c029103d01964518065001e065447f80eb0a4623fc46b873713e623ec6b7861f02e614ac42c851b060228dc5dd88b682e723fc39b89f311f608041488173065d03ae46b873713e623ec00782010be603ac30f852b0a3622dc3b982a30e16216432482c30d7e293c3f440eb81d6222c0b9c73702e503ae46b879112021cdc4f9800f01d619241808c8d103a148c0ea88f7081a097c3cb86f10142286424e82ef08022962075c3210e6e27cc47d82010fe224ec2ca858f004a15d4178825f0d8a03ac09680df06aa1cfc3b984531849065645180650fe222e40078195047223ec100862903f2074c1248a6911161774110893b053e16542c780250aea275c1a8881d01be1d0c39f877508aa08bc348899905ae))) (q (q (ReplayFast.packedGroup 6 0xa0c007428f8c7a003a144c63b001d0a1e1468652810b021400742818502003a13fc2f3001d084e146821284af0a740074087810e003a12ac651001d094e14d800e849f0a84007424b8c8e003a11cc64d001d082e105800e84230844007422185f2003a0f3c1e7104e105c47f88ad016a22545fd83e51212066408e420986e2199c44441e7882e079c42388ad016a225418480e511fe0db40078979063e23cc55341fb8b0a1ef20f3c52911fd077e13585bc837f105c456415392ee003a08ec5290a2e149417b86d717f60e5c383811d00220c641448014823b0d4425884ef023a214c265809b1112077c039899702a604641eb411d899a00b427780db01ea03bc26487e311560f641ee81bf1b0604744b241bf86a2133401686cb0cde198c300893b06da07ac00785a105e6061a04dc351013606fc58a41df89de1534050809b09622b4408c8a1511a60d8c6c1828700160f620d5c27f001d069e29c8b5483331cb40d5418784de09c4039809682c70ab4157899882b706240c340a9861202ec5108227015229ba097c5fd0e55042638d800e820b03bc17a8bb481e30a6400740c98cde1ffc20680730bee076c4fb899c816f2204016884e8157123c34780ad0ab1027632e802680d71d043db863080a71bfc5e840479016042441f4027809a009c064804709e61b8c0828371071e11cc358852f0a82150c389891f185622bc0e78739067d0136013812d044e1764371804d020a0dd405585b0809b009c064804709e6089c2ec8bbd001e111c03584730a8222bc37e84f3039e1a044bb891916f61bcc029854111ea0e4c1d9871f009a02dc15d89b70539014e1e583c505f223d2023c0c9088e014c2ec8227013a095416982db01e20b2c16e8253020a1b8c41c85b112a2011c0c282ce813b014c0648027025a089c2ec86e3025e16c404e868f0836077c3bf88ea825f014c06482db025e0bdc451412f804e03240e782c3020a0dc437e83c681e32414452843f0daa1bf4385409d85ba0272055c04706e60b6c34782550156106c07881de8237046c09741318db21b344cb896e825f1b644678d8b04120e7c19e411b8c76193c5dc405380a603245a688fe80a7032401382270dc61cd40988c7902362b141b88053025e1c2c36b88f680a71cd42ec8249189622740e78052823703242ec815b044e046c22388a882b7032424c802709fa1c3439a81cf009a0bdc28a854f033e0664175813d937e0d82098c1311216032411385d90dc6312c470844702362462098c1310192089c2ec86e305ee111c09e87651896235c24c8a08827b032417b88fa8263032439a812f0e161b542238904825f187c31f864703ce2412086c589113a22b44ed8bce815307f401180a8820b176449540f18eae1d32064c2270bb21b8c4a88839071e16c44958043030a15e4064837301e204342688105075a155a082cba904aa1d14644874c81e3176449580c9044e254437185b106e6061402182270bb20eac07887510f3e1574203841b07520952078c7dd02c503261c786b90bb224ac1138951030a010c3718027025a03c4082825106660a9c3b1876d025e00a408980c9051d04be2ec892b044e041412882a7066625440c28043070104160fa80f1871e15e435c85d91256089c4a8818500861b8c41c8027025a03c40f58251020a2c7c3b6812f0226032449d412f830a010c086815a81e304bc00780bf071e15e42b785d91256089c4a8818500861b8c2d88839004e04b4098813d021a056c078825082b70a9c16e874d0e8a008c556413d8bb2092409e82c3054e0b743a8879f080e105424480490d12187c150859b15761672078c38f0aee1764495822712a2061402186e30b62111c013812d01e2043409e82a705ba093c3a8879f0f76101c2448689051618c209ec5e90d1e101c247879f0eb2077a078c1fb071e15dc2bc86b90bb224ac113895100861b8c2238839004e04b43a180f08263003c12486d50c9a166c2d0804907de23fa097c6af017d04161288333054e0232078c6e3020a0a9c12540bf871e15dc2ec8227088e009c09680bf11520d9c00780f1122e002415e898481e30b6c08240bf817e1c3422385d912560dc437182270b62100c1c7857712a2061407f80431072009c09680f1177a28e4082c5e904aa1a2c34780ab08ae077c31887830ea903c639682270bb2245c0788105025e0f1c16182fb158e0942097cb1d037e10ec39d41058e5a1bcc50684f5167215243358965093a01bc68d842f07da315a078c9170e5a092446d8605027a24143798a0d167215243358a91060a08e468d40bf888e0e3c35886e3004e24640148713120a14bc23984ef11f5014e0d38b99078d009e11385d912a202fc3718839025e03c42d88d6d008604141c78579125604c415382e1080e176c02d805302b629b40138256825f089c2ec810912a1014e2ec8227008604c41538105025e101c3cd879f0e861d44029802317a904be15381050086089c2ec85db05a2056c097808d075a29120adc0ad063a2912046c08d17ad03c614a85d9017e089c5bc868101e2092437186d505ee088441c838f082a056c2ed856f00920b2c0f58b410032095a110c5d9044e2de43718d6d10720e3c2d889510af2011c0988407020a0b2c110429585ee03c436a8295056e1cd45c88b64856f03c405f82270bb2) (ReplayFast.packedGroup 6 0x211c461838d10661f4442482e5107e1544249883709420ce208ec17f108e034441580c71086230c1c684d114de036c41e819910920b9441f84b109de1b5c2a8851702aa05c441e86d708560ffc023811d035f0eec19e4199808e20f436b872d07fd059e396818c823b034441580c7108629bc06d8047107a10e436b86c90e5a212421582e5067a0a6c41f822111362802068c04701a2202c002882f107a066442482e5023a20fa068c047018e210c0688801061202d441740d1907a03440b382f681a304b406881af0369059e0bf8847025a034402380c7049202ec42185dd074e20f441987d106e20e2c1c28889109220bc05182e5084a014c1648309041226644b4883f01fe04042588841106e12240c5862712ce08a449b40d182fe211c02380c7108620f441987d10b920344417807f05ee21241778167092620da0dac69706c506be02380b5025a20f40d782f7105e05fc4238047018e210c41e88330fa206d42e482ef00fe124c4248167106d06d6023831906361f1c1ae827f0416094c078846d0a1a0cf41a341af905e05fc42380c7108620f40d784ab0b921fac1af41af8aa2011c41e81af04ce21220b1c1630d160a941538998835f04b44b0882f02fe211c0638843107a1c3417283bf107e12c427484e30806299c4be418b853e24c4348417f808e1cdc41e86d70e1618d4215410f899e0d82063c83d0856043c41e86d9008e20cc3e8860b0c720bdc0da861905b2211c0bf883707de1ff425f819110561b7c2e881eb05a6094411280c7105e2fcc21188490cba1a3c0ea84a506262d540bc87f882ff0b6442385e5107a043c30581af008e0bdc1d388330fa201fc42488ed0cc2197452b8be1107e05fc29982071056062c1cc42d98c7220f436c8bbf008d06d641e80470c7215f408786d90c3a19540da8837035e2efc42341b58afa18e430e8655107a1b6402387fd097e20ac0138a29105d06be41e82f70bca12245ec410f808e20f40a982390856145c292857d088e043c1db82f905a21f1a087c4d9105608e441e8047085615f422385250a2e1b6418287c7073e1fac18d82d114521b4c25284ae82130a0418c8a4d0442094a063c21d044e134420885ef0b7901361cf8c1c808f12cc2a88047105e20f436b804d09a61b241ff898316d5011e41e86d7008e07444234047907a1b5c1b986810d920ffc21f85510212202c16c841509a6013442185cb106211a40638047035e296a084c373107a1b5c269804d1086172c364868107fe10fc2a882d9082a04b460e899701520f7c1f48517105625cc1a381eb0211011e41884d30dbe0c2441f810f009a210c41987d11016011c26b81b31002255409c40c785b21f44269804d1086172c418883308d20c2441e86d70dbe1bcc27681b50856132c22580b907be0fc43a687c712e6031c55842d989a620c4184883d106e023c24482d9107e1bcc68b880b15b6360a16cc83709a6013442185cb106211a441e85710dbe043c5d081f903c627f41f082d916e10dce02684d3107a036c36b81d10d920ffc21f8983105e24ec0f588c306e610aa21fcab310790136279882b096620f436c84d303a208e421f87eb0856211c4a5857d105e187432a804c89e712cc26cc0bd107a08e455581090855134e4188367107a1b5c26983ff09ab2dac2a843ff87fe1c2a269c83d024610aa268c607095d12f619587e689670d9c41844af895620ba256c4b11081083613f820c83b717dc03981db0ffe2672255c67b0cde2124172883e87332d0c5a581b6840f19bc1cc820f040e1f1c18d84a9897207321ccc5f10daa1044337884700621a1c1ef86390fea100c2068399106d12961b88385158a20ba1c6c027164627ba14ac34d04d22c741c68295078509362e586df0cba334c03181d5044a34d44f182dd049a18843138a89160a259a250c0cb061a087c3a7879f00b629fc51382dd0816270c3a3449989ca138436884b7077e0d841c4854c892f03d44fc8997099605c410a824e891b1b141b0447d855a0c4c3e744298dae10ea081cb810d45037608180dd026909de0428256821f043c2144247848e09da23dc1e710c50a0e2c282830c3911ce147814488bb1a64349825287ff0a3c2cf4297852e166a08dc93d134d003e08d800e851b0ffc007407f851a01fa106c20d001d00de01b800e8117022c0074065851a0192229cd1f001d06360c6800e81db03b4007402b8056003a223cd8b001d10fe5d9800e81a7034c00741d183a2003a21dc985001d048e091800e88732cac007443596ea003a173c2e7001d108e1468a2e883b243c007441b9a52003a200c7c9001d0f9623d800e875b1f54007404b8096003a1d5ca5d001d0e1e1c3800e819b033400741fb83f6003a136c26d001d0ea656e800e85c70b8c007438f95ca003a1c0cd2d001d0dd6627800e86e72704007433f925a003a181c303001d0cf638a800e86671294007432d897a003a0a5c14b001d0c8e4da800e83d307a40074297852e003a182cb0f001d0bee6b0800e85f32bfc00742f59506003a179c28d18250ba6577800e85c322ec00742d193ea003a167cb35001d0b2e4f4800e857b2cc400742b795ee003a156c993001d0a861468a9a853b2bb4007429b9456003a14cc9dd001d020e041800e85270a4c007427d84fa003a14ac2e9001d0a16142800e8507)) (q (ReplayFast.packedGroup 6 0x1fda092c20f08cd048e0f388c0823b003445141178c7220d2078c2f70e160a3c3b2402d805a2604266840e81db03bc08b40d38a7e00aa068c369008e14a4006406781d2038449b40438db21114320403d808601144dc87da801b003408e806503d20ccc28d852b065a1f4a006c36711f60e9c068803d00ce06fc1b4804710b20b6c40e800d005603b40f487d30a36021429582e1116e252c091829b0892222a033c11d01a22074006802b00ce0f9407681e9060e1f4a033c03d10b223ec068881d0d0200340158b7701da07a439487d305fa0c1c1cd829c807b23ec068881d01a603c42b885cb06d2011c0f487d3139e019c1058085027e00f462e825c81a7034440e80f101a220740698369083a011c3e989cf010a019c105813f007a097423283fa81e3003401583690249034e006802b06d2011c20e89cf01da1f4c042820b03b604fc31b88c703de05dc0b082e081a323ec006802b0fe20344340806f0e52092c0d9843b01761afc54a80a30aae14bc094872310ba19541b8839b0b9615c42d683b11116256c116815b126503465ae83a7037e06cc0688369173a0ec40238859058607a406987d3010a082c07883ab0a360b82069cb0102be034a068c5dd084e06cc1b882f902660344166884505560abc1b4888b18d61a2c02389d510b2187c580825d0fa504ce0d981890aad03461b8800d11721fc41c183690612011c4008b010fa6021406881f3063a0e8a068c7f1070617745c4893b01be006445c87f107061d3413d893b0e8a1d1c19280db0aea216409c8591041601445c9400d823a148c38683a7023a2dac1b3838f0d8a04741d38a0306ce14ac0f481b3001a216415980d107620b0c196865f089a082c19e40d1823a0acc1b3837106be14ac170406d850a01b202bc45508ae1652006c0d1140604b447d8249074e0d5c0fe8369008e09ac36286bf00ae0d9c0f4800d05860b6c0df824b0a3614ac19682e104ee1f4a006c70d001a0944618821d04d9015e386800d061a07f43f8806f082e0b6c6118a7f18d607fc02b821d0922189c13683b102660c7c35c830b0e7e1642136c37106ee0d04445426b8e1a0da402383a706ce13541c740d18e1a0e9c0684267896e33ca12ec2e706e9032627d80c88243148c0904195832a1a7a0a6c74704a10496076804682331cdc118824b03a2040c36283870142205c465410d86260e146af881a816702cc0a64103893a364202ac289088d00ee1588103166d003601d85c70bd617642f38055024a04344ab8a6104ce1cdc3f0863f06620fd43348195001901e608c8078821b1044086412580aa179c01d825d115a049403788ac84bb01542f38b5111fd063e56c804680ab179c2f1891700de178c01d88a90bd6236c2ec802b04920154448818f005224141d2866f137203fc24c84ed0c9101562f1803b00aa22a20bac51b008d01562f385e30492245c39b8313070a015436b864880770e9c2f185e7007623ec48b806f0dae2dac1b485cf008d00ee2f383a7037e00ec0ba825d0bb2181c26685c704d6103c4c8833084d71b6431f84be84bb0e9c59e417582ea09742f388950bd6221c2ec83a70fc20fbc59e425d84ba00aa133c06f14c105d601d802b0bce178c48b8891005201ba01dc02b007605d412ec18f18ed076628c80468077178c01d89050bce24241d3806f024b2dac4f9403b8bb2181c2f185eb0b8e049436a825d14c20e843f0887703b200ec4e98af9095109762ec85e7074e0eba092c8fb11b612c44208921024a23f20bac5e30bb217ac1248887111a05d4448423d83560d64025423b87e60a4211ac60712f60d0a037c06f029f0bdc5b2406f8452148c39a863517861c2c362823b029e08d41e383cb047a0f9c037856109fa1a9435486050cd1053e291804706da08c2037c235078e22241c4849f0d4a1aa43348619197218141b2806f142e053a11ec12d17f908ee18087350c6a08d41e583c70a46011c19386a50d521864135836d08b908d61ac85670cd908a617b87648413073c55b420780ca092a0f7c2e7041603c20edc20b04d9045e08b807883af12c427688e6833700a442d417b8176056c0bd8c58825723a41b28363033604aa0e4c27f0795007e184831f035204ec00f8a87020207cc3a184e70eaa15742478060836b06c4647813a83330394083417f83de087c49d8bcd137101961b3806482cf0fcc42b415583d2011a0a0c4f50cde076a090c36d008d01961b68065008d04761b4804681a30da4023836701a1042e4c085f10476104430384611416075a083c529008d03460908152818f08f413e8b08805700ac665405f8e86017a015c36906da00ac457407f8392011e063884302fe211c2ee8047107a1f44068882b020e0b4c52086290b9211e410e814112862ebc26880210ade1adc11a807f05ee20dc4248a510926168c12e8c8f0caa198441f8485165e11dc085873e820f011c41e855102ce21243868155101620f406380d1118620ac421817f108e177441987d1049a041c41f8493106e182419c8b4b09120a8c10e84030b9a1a22083c7d110660344415817f108e031c42181551016093446180bb0bba01ec08e86b30e0228b44d686270546041c63481ec823b20f408e882f13a20dc414e842a82ab011c08e8401105d047608e8047107a059c41e880b01a220ac063884302fe) (ReplayFast.packedGroup 6 0xc4403781cf01e22e8c2a881c3050e1b14246835f02d2004415042878e16357c14340f1829e2e8c1e382cb05620b6435f80f0847b01bc2e488fe824700d42ee812280ff09fc03f41c1974608f4025835f03821b2c187831a865f0f141e181c10f410c6e5d1823d06be0d8c18d816880ff01fc1e3432584c20abc1664311852e053a187c0d305b10bae37086e3016d0aa61478b8e840309f417c41f781a2213a0bbc2a902ed06ae13e829c817f09fc1a583c0806b00d406888a8806b08041b68035040202fc05a889111f6149413f80e5127607ac19e81aa817f0bac37e8201006a06a41358cb10e6e245c491885f162223ec29280bf112228a414281ab8a2e346a05fc0e502fe02fa01ac2eb04d61bf441181f710be00144488029120a09fc1008737122e1fec47d86d7096213bc2928035083a032433788db0e0e2f8424b852f156a1f1201ac27f074e174432e833706e20df41bd82cf04f2072c58e861f035600d20fbc2eb0e6e245c1358b1104021bf43fd8401112200a404e8183120a23ec36b8525033e236c244817b0a2e1c1c04a8d1b0ea22d0c0368799083e07dc32a845b0d110bce30a86131009021e12a808685d70194175828f04aa346c28b88fa85d7297c47d411382262b1205fc1a901c623143fd8a4516c204d469387e511b603fc08089050cb602fc256408d841e0232174c967126e040464042df8caa009c14442b785660b3412f84ce854b071c050422785fe0432089c371059900d612b8253006a0222011c5d9044e0c440118113080e16bc35c85790e91044e3cd879f061e1dbc0894251893a1a92121c4c107f22be44ec41678afa0ca4223841905d1016e02d81da8283059c0a0415f8636057c1b041e189d62c7209ec6d70279067e2588997032a248409c866f15a60b7c287413d8a4a1c2c28b828f0cbd04a613082cc824f009c5c7410d854e0a94050410384ba0a4416c40c58e6e0094144826100eb0a5c166406985e60a842de4025804a01a42f9873700ea040c385850d0d8a300a03ac13d00d300942f98737024e01a4003810d0252004c24a8645199e040c062867108c610c403a853d04861c2c36086bf0b8104a631a8adf1321043608680250be61cdc09485b9199e0bc431a810304a104a60938069004a17cc39b82b7064a004a093c0250e6e17cc0cf8129056e049a094c5f303c216e40948ccf0029067e2c180250be61cdc0cf85bf0b76078435f81291abe00520cfc0250be61cdc3348127802a12541754069821a009439b85f3024e01a40cf82b700160c9601284950be61cdc175c6450d5208c41b68306856f18d41ad419f8e6e067c24e849504a2002a0cfc5f300de1cdc23a800b0c8a0fb406286a90d3e2afc2dc853d0a0210b2034c0250e6e17cc037866f0fda103400584950c8a0c1c1f6869f08620314338805100d2067c1a9824314ee0fda0cfc6c10d9e290a093c10d004a1cdc2f983db089a0b7c1ec83d708820adc337832f06a619c4175824314b20c040a080a1024e13a40cf8193078d0bae33885f300de1cdc29e8a3d040e040c4c78075014205ac21881bd0d360f1a15bc10d004a17cc037873715d200a45b9853d147a14042168433093a01d2086c02500de1cdc36b85170a4a1c2c31a8015032a2ba40148d5b0c0e04320cac4ad064a2482012c737004a019421440c180de0cc431f804f135219a40ca4025804a030409ec24b06da05d2060c025027a110c0ba836d046201bc39b8859018a1204251855d018206a41e58351103904f60128b45027a23ec537888b06260e14561413d840e01bc39b88b900ca05d428680e1196e03a409e829506e222244458999014606043a3428186a207141e54025804a18d4334806500d903162fa8a3a804b235c39b8b4500de22dc175830706da08c415b845f08d61aa414081ab049e17d442c8217187200bc40e80c5163a232a00ec025003a076a0cbc285089e0e041af819702d108160f188a4805709f4102802a80e310cc2168071094d00ae13e802a8537139c0834215842a0a6a17ec4ad1242067428b82fc865b11cc385432789ca0c960ce82fc851b0c1c146431d82be0e02043c087049d0a360ba8b5882ef0a34166416b82d614b2044c16b011105a60b5816881f305ac07c404782ee011a0dec1bd008d020e0418046810b021402341c7838e011a0e2c1c5008d021e04380468633149c02343078a56011a0afc15f008d0c16386856c807f1c3401f42fd8e1a1532177c70d0af50b96386867c80571c9c01542db8e3e00aa16cc72300550b36390802a85671c9401542b18a8a00aa157c67500550aa61ce802a854f0e5401542a5872600aa151c54700550a7e33c802a852f0e2c0154291872200aa146c67300550a262c0802a84fb0e6c01542778e6200aa136c729005509ae396802a84c319ec015425f8de600aa12ec6f5005506e61cc81b883031ba40c04251977601ba031c6e500c508b63728260841f0dec15441f98dd607e2076c00701d907fe36b828c806f08e401b41ef8bce2942016c02d04bd022e13f808a83d31bac5e341dd8dbe29aa0edc5e514d90426194810883670f3c3ca418986520a5a010c02108b1058636b81dc818f0ca406340818696020209fc319086904162778104814b13ec1bc40558afa015200dc0a5003504e633787fe82671b5443b41298c6a)))) (q (q (q (ReplayFast.packedGroup 6 0x87c02b80350e8e1d1458d8c1a826f018c5fc881e821f02d440640e7838a0ab2043c84d04fe0cf4043817516e502360e2813680df0e1419a405f811a053202bc55100221b7401a82f700ca053c3f888b901ce09242f181fd00de1bf447f8143196e039407480e108720a54445818302da056c2ca858f175e1ac43a28743021e015c1f0805f0d21043e35b86b1002200d439f8573021e141c29d874c82b71bf4032895d0d8a08a4142819706be32ec1d9833c828700d407382f700ca053c0fe893b11160e1414e822881cf053c03282f710b209fc37e80e70412222c65b893b03d60cf4114413786a209fc16783711112050c4cc40a984fe02a2058c03503e600445588743126e2c6c32c8053170a1a240588a548233004401a89370e86014c5c282dd14a901160328011006a15c432e892904f1010602080451af9017e16e805f14aa056c38b410f85ba04da012c47b0022019408e885904960eb439b8025072e043c04785030232055c47b802912be222c0d0834b04d1055e557811282331b0c3854113864e137a087c11d00ca17fc08c410d8ebe1d343a18777045e35b2081c5f706a6170c20982c105c9032e44582fd111902ee40282f306a60afc17240af92120bf446f40ab8dba0c240bf80cb069d01f63c98a548097259c3af807d17d1007e0fe85e3003d0046008804a815317dc6044099826a296c51a407f9332165c4b4401f943602a2008c0650132004401a826b0dae106c0c685250a2e1c2c0058013002a187c1258a990f1e0f3403f81ff01ca048c632852f02062ec400f8d5a80ff1b5c032809904d6106c28b85250026005400583cd0e162a64125861f031a004401a8295015e356c0e1812303fa24ec4f7829701d20384130807e8097012c0088035015602ec2f1881d0fe232dc0fe81a901870c345d8831f01c630e435c830b12c502ee0088065013209ac01a8859103a22e43f88cb704fe02d4445801f08f6092c38586c5127607ac14b835f049e2b0c23582e08157012c01a80bb0bc60264032826b052a00440fe88b91116030c13080c511fe24ec14b80e901c201fe03f8b1d0155030e01a81fd11160264135802702c2044a05dc09900ca2164057c35104d6072417a81cb0219012e032809904d6012c12480af021e030c1aa82910175046e0ba8307116d030e13581770442030c165410f802200d402585e30492026413580650ae21b7c0e381fd0d8a1afc4f7861f060e05d445b8245021e222c1488103069214bc0ce855705962ae2057c09904d602bc08d80bb82ea0c1c19288b681570b3416c83c70caa14bc16182cb015631ac0bc8746815f026413580650176071409680350096178c1d380110ae202bc47f89c916ee257435f811b059a0b641e386550a5e0b2c0ee80ab0aae05e411281b682370a5c04c410f802202640138655052e01d415b88d2815f02641358065052a0714124824b046211bc1e382df021e1a82025c09900ca012c42c826104d609fc05a81771116071c360870902ea0c1c45b8325055e0dc40868999010608740ef824e809700440ab809900ca00d442c85cb04d602d413f811b0d02207444588b9061220040e386bf02ba14bc057855711f206841b8804a838f106c6af8175116d05762b8826b05b60b6415d810d01060bea08dc27f08f60eb408d4157813202e442c41138caa044a087c10f0c09026e27781711396026c0ab898902ba2c720c9c0730bee064c0ab41bd8bee0d1458e82ed03c106ae0de82a48327328c4c481e0818704340de80c282ef0f0c1e581c7021905864f786bf12b904a614b807505b20f141e181930f41046e13b829702ee0f1c16c81930549043e153810d11aa0942061c26b078902e60e2835104d60f1411382808133019404c40b78042163204cc0d101322e5c0b0811c81330044340811d0dae02e404c888104ba08040d5802b0a4a197c22882668133034c01a8011013222643ef80b7025102e60088099025a04a401a80d30172220454380ff062609f411a40b991321f7c05bc249003f039400f40998d0204a400880351026034c05b84cd01720264440802b84ba0c4c13e810f0055026608e85dd0ae224a419084cd01320924175868111321f7c292811b113a13ec03980c30c42189c0a28517012a0a1409f8c73025603ec26340c38ae227bc2c681eb07be10bc28b84a701860cf45ac411b861215c42ee81f903c607a4586899b07c2195c115843d150a1c0c35e40b9839e047205bc8130252092408e88a5016e073c01a8129023a13bc25886d7017203d41058997099608540a240b98a4a0c2427784b104be092417581f701f604fc17c80b905460dc408d41f789de12c436b84cb0a2e05141ef813f12e61f640f5811505ce0cf20e7c14502d30a3c0b44129825207da0e1c5250e16145c15441c18dae130a094c0d101a60db4069803500220474094888103560512094c11d0252187c0fe80f1172e05141c68169855e01b2094c11d01e2178c0fe87df172e24ec0b780e101d2295c5d78db318dd03c636b832c81a7041c08e407f853e04a2008c011029e0c445d183c5065e157c159401180ca053c0088ba306a20d2c14b81c100fd0046008855106da053c14880f105320d62008c3550622053c0e780f1174600d4069801105b1034e13082f7047900460a7831117460b3406982b1029e) (ReplayFast.packedGroup 6 0xd4410e822b03aa319c0c386210c4e07ac033893a80370064000801100ae00a447b87f1023a1b7401a800300ca031447f8123003607f40c18a6f171203a4070816f0096235c27a840d008a1564242848f04f6087c3a3811906fa0b22022c057002214bc299853909c2050c204401b80ae006408e8001018a23fc008802911ee216400d88d7091200d409187f1000605ec56b804516361e74205841f0b1632a449d401b823a019427a8073015210342fb82748033006400d8001008301942004005800a0d342778971023e03b44a782728037006c00cc6d700ae019400c80108037000402b8011006a019402085e303fa00f400d86d703a222545c4805d111a014432e89ef00c634d43138d590aa9017600886dd00ae00d400181fd0bc614d403d88b3063e1ad435d89ed1a9a0ae43c6405180ca1b5c0e88895006a015c00884b109de19bc0cf8157110e356c2018be109120a3c036841f0a6614e432a83e104b1006e00180410022015c01a803d03fa01941248001025a00a400f893b01b603a4070816f0096053436b80c50a2e149409f801b03762ba4147841b00da0a1433b812b163a02940a88217035d006e00880570052053428b86d700ca12c400d84cb02e20854449404b800605bc00886dd00ae00d42f1806514ae32a40c0848b00bd006e02b8011095a0654490801b01fe14444b48371091901060008057002200d403286d70082213413f8351072e11ec0258cd314ce0874201818703d60c0c4b980ef096a0f7c60e81050d59012e02b801100ca014444388ed00962232028c35109f602a40c980ef0605012e1a886d7096219bc064809b1ab603d423f896a80831b5c02b8011006a000c0328029008215c42e5803d03a2021423d40418022015c014806500021b5c096803500060314091847b007a010442d84b109de19bc00d815710aa100c244817b012a107c2108ad703160f8c49c8b1a8083000436b80350022015c062812300420d4423d8029025a000c032841d029206f402588d880430d4402b801100ca12c4277866f0036026c07a80ef083a0f640ab401b80ae067c0084001806a000c02b8001023a1fc440e8cb70352006c44580b510b2192402e401b80ae000c0d4801119622a1c3f886dd006a0c24537893b0202305402880248003015c03280110036000436b801983a20c1409e400180ca1b5c2928001070a0a7426d86d700ca015c0088003006a07442f1804103fa06a407280e319622ec418f89df16362a9a000c10f006a015c0088065000606a40728a87196204ec1c280b50532074410d829d05f22e3c091847b02ca22fc49180830142006400080a300c200843aa8be90f2501760fe80c28037015c0088035003601940ff8009104e048c3e68811000601740fe8a6f0306027c5c48ca90a66069a02ec057002200d400d806503fe00244138123102200a43e6800300ba15c4042c65d056a24a42448d3500ff120c52b405d80ae004401a801b00ca07fc004882702462044014881f0f9a000c17e8819009712240bd8ad7008a188458d807f0f3a1d5c2058095083e0f8c02e404580ae1224008802900ca1a24022818a8037019436b800300ae004401a80e5007a074400d8a6f148e2254126804a80370194001805703a2048c0d480e5027604d401a847b1246020c000801b036a15c405b408380ae139c001401b80ae000c0d4806503a211ec09180e5027604d401e803500022c0c04280988003015c0088003124632c401a80650c422c6c3a587410eae1dc43ad80950aba2fb4030801b00020562028c5dd124602c2025c05700221b7401a8003035232c45d280e300962254443892305fa223429a81ed01ba156c32c8573126e1a0c0d981f10b25012e02b8011006a000c0d48cb1174a038c2f18029084a01440c189230106188460d804a8107259c174821f16f1014602b80af0021011632c80448007034c00181071171000e083800300ca0e1414e811a808b323c03f401d816a216a001c01d00ae004401a80030bc6041c3f880511115000e04180a700221b7401a801d00ae177401e83a700ca000c04b81eb03e6080c0d881a5010e058c022810c814f004436e803500ae01941d386270c42355c132409980ae0044443895f0195025e0088035003a015c04185dd007a0e9c032800303d6021c2128045010b00d410181f300221b7402b85dd00ca10940b18099021a09e406f848f0e86156c3ba8711180d000e01a8065160e2c0c2c7880106de037c2ba80028107015c083802480a307f41868bad0155007600e8051010a2072028c01d00ca039a00ec219003a00d42e58057002201941d381c5020e1fc44458029003e21640128cd306a20e5c16782b5043a1054444809701061e243d1401d803a0144029808580ca0e1414e814e80a7019423e4051803a019423e881c803b041c062812300ae004436e8065103a222c47f81c5005223dc184801d10b209fc1a882cf06e2014c1648999043a040c46b807f00a2101451f826e80ff015c24480350842076c20583e103c9007601a888b00ae004406288ff030600a447b881d0fe2048c53780db010a235c244801d00fe157447180ad014e11e2042c66f038a019402b801109ea103409c81550fa6046c0ab8085051e0a1436886c3008e1c2c15e835e829f0c640ec87ee829b13ec27788d88287)) (q (ReplayFast.packedGroup 6 0x29e2000c0010006014c003800180020472003c00307ee001c072800b06da000c06280010c0e0fdc07e813b006201ac00881a90a0604d407f855712be14bc0dd8ad109c21b442da8b868017000c003836d0186028c01a8607000202b407e80310156048c0168af901bd001e001800b000e00d400d80c500020fdc46b885914c623fa003c551018a00d400d83f7000205d41838007002a0c5409e4007860e05d407e801100d6181c0008007062e004c1fe80df010e035406b80cf170e0ef402385b30095005646b885911fe1f4c45b805b021e0f7c043400b806a000c00d80ad0146030c033802f002e09ac0698175002a002c0304017800600d400d80010c0e019c01780a3002e0c54120818f0f0900be01a8607062e108c06f80a7097600ca00bc003006a006c000855100ce028c06280ad002e017c16985e700c2015c05080850c3e02ec01786910a022d1a030c21307ae021202fc0a3006a006c30380ad0f72015c050805f00d228a200bc01700ae02840c7806080cf030c05180350c0e02b407e80ab014e048c0ba80e713a62be418e833a808b015c08780448007000c0908001023a00c637e806a805b142c0b54011806a000405680ab08c6025a001c001023a000c09d826100220db4135813b006a034c6af870b02ea187c03a8061171e19540f74011827600d400080ad016202a4016809700be0db405880a9002205d4005402d827600d405680cb06da004613580b1015209840698175052e04a40af82f1002a02941eb825b00610036016804480070004001800d110200a4452801106da016418280d3051901660048066802300d407e801101d9013e0ba806080970a4c08b40038006019407e40038002222c01480c511fe098c1d380350096013c46b85e5091205ec07a88590306295c2aa853300b201940014059891202b404a8b43083e32a41ef810b1275000e00087f11172046c0dc860b00b2306c1458002809700044458029018a23fc13187f1074e00d440e842501ea2164025818311ae30e452b81b10371013e097804a80230044025c66f015a028c2068437014d004605e80ae80030194000400583362132000c04f0002034409f400181fa037402780b30c0e004400f80ad0276001417b85170a4a00040258125154e2ba44768892809f03f406e81090266013c0b4852505ee05145538517020e06b452b889282130bdc02780fd01ba03b605980c1860a01aa059c0090181013e292851701fa0bdc035813b015a03b40088109073e013c05987e300521f2a059c0ef022a0b4400982cb11120ed41dc828504ae04ac059404f802202b4277866f090e044a008c04f002104fe303801f00ca03f428b814500020494043413d847e039c0fd8014809f0fdc032804e821707ac025404f85ee034408580ad01fa0374303804f01fa007c28b8525020e000461c804b024a224a027c0fd01ba215442780c5053611ea008c04f05ee0044032813b01a2204a07ac06501e900460328010826709b4060401181fa03d406e801102660344353813b84d601aa099c417172e01aa075c0eb1021013e03282f7009e07ac07e80dd026620441118819018a041c413893b027305bc52b413381fa037407a80b7109a221c61c8106816f066449d404f85ee02b407e801f00960f7c02785c7016e037407a813310222134443805b112904ce07a80fd01ba0f7c0148107026606044068819104e12240c1809509b904ce26284c1020e03940d481bb0cde2a7201dc03b03cd0006121800081830304000413192260002097c141000104960b3800080ab015400041238476000208bc1170001042608480008217042c000411f96a2000208cc1d70001031e0638000821f0844000410d8752000205ec0bd000104163fe80008207083400041018262000207ec239000103d619f8000806f00dc00040ed888e0002007c00f000101ae0a980008007000c03540e983120002073c329000100ce01980008117022c00040e382e60002070c4530001037e0e6800081bb27fc00040d397860002065c0fd000103260978000818711c400040b782660002058c5f1000102be3438000815b104400040ab8fe60002054c9a90001029e37c8000814b241c00040a38bde0002018c0310001028664a800081370494000409985c6000204bca1d0001021e0c88000810b051c000408382960002040c323000101ee555800080f32694000406d99ce0002033c9f3000101865db800080bf18e4000405d8bf2000202bc3f3000101462cc8000809f166c000404b8b420002022c59d0001010e2be8000807717ec00040358daa0002016c3eb000100961f78000804317f4000401f8db2000200dc0010c0e02041a5802c803313bc03c40118002098420886d9009e0cac14484bd008600ec2de40038b120006068800100ca226445c8003006a1b5c0e880b5119a21440fe892680070344000889907aa0f3c1e88011006a000c40a801b10a2006453383971199006e2f18c0c8033034400088830006205444c88b90022015c01488bd0dae0082001c0d10002004402b8883005222f445c83cf07a200d40018065150e03fc36b81d1119a048c53384ad1a4622c2000c0650002006408e801b07a6222a00dc0190fe20474000812d00ae004436e803500060194014801b0b96007c012885919a61a0432e82b504fe) (ReplayFast.packedGroup 5 0x2074131848918ce05ec19b868f06f6046c52b8be10c1606c45b1862b1261000e009800300820032007c10706da1002006c003001e004400a800d0002174409d826b006a02e40698d5f02ea2dcc1198b8e802b004409d826b06da00d4027870a802300441b680148023004400d802c803b000432e8044803700041a88073004207144f3824705fe0b0c008865d0ba200d4345861f0e16026c1db811b01e6024422640158022040c0164011825a00fc1b680010dbe1054237811f005211ec466880303ea008c49d400f800e000400181070022003c32e836d000204040648025006a03f40418123002e11341cf80ef1839003e01284fb020e145c080836d001d000e00180138aa20db4018400d86da04ea001c003000f04ec1b68006801712c408c825f09da318a003c26b020e034c08d40038002002c00380030dca0e9c00d8321001a14d400a85d117161ac437f870100ee272408889f1030a074c3c68b551b5100361b6803f00660072005c0070006006c0008321023e1b941d388ff0cba174408881d5001623dc29a83c9116a27c45fa8077055606141bf86ff058a2d9c3c5400b80021b9408f88ff0222004c0ba830711ee14d445a8bf900c6002a003c01b07ee000c00a800701f2000400380e5035204d407f86fb001a01ba003c68100ca001a022c06305a61a3a003c6fb006a03f40ba8307000e048c0228047800203f408d87d3062a031c1778282808b1bec01a8a52807f01ac39b88fe8073047c0f3401b8006005400d80f9005a2074006c021150e0db407f80fd0102003402286cd0d9e04c40b5850d01b1006e00d802d8002216404e888a803701940108035010200343638175000d00560018005823e23fa001c0030022001400a801b020e00b4019c0010dca044401787cd026d00be00081a918ca15745d2822c805b20346ce885a803724244138d9d020d005601280350962046437d84ed0a2e14940ab800705e21b4c043803909e100160088003074e005400d80010cba0014075809d111a220c3ed853500c61aac2ad8c6102fa06c43c6401b921200a444a40158022000c012811901b60054000865d020e009400b80870072019406680f6802f00042928517024e356a00acaa7112a2b240434011804a01740084003804a00840088015002e01940014017800200fc010803500ca14940408517000d00560828021004a13b428b852505e201c2008c035040e149405085170021004e010827f017a0d2c1388cc7046e263c0d580be801b02f4010825500190046363800680172e3c1c2829c800f1b3c021833a80070d2c071802104fe02f4036827100f2331c1ee82370d8e))) (q (q (ReplayFast.packedGroup 4 0xb5434e88f6801b00d4006801b002200b447f8737040e1c2a008c001001a006c00180210d020124000865d0006174c372803d1072005c008801d10990046000865d0ba6009c0088854802f000432e8681006a000c07e810700d6149428b80170086015404c80e900a207ac4e984c900461ab400c83b505a1008e0008027127604e442a4021801a006c0328001000600d4083806b0e6e2a9c024847b112a0264562802703d61c4404f401b80020d44010865d04921b9400183a70036235c3f888b91116175c24480110d1e02f4107807f01190086000800303ce00ec39b820706021aa422f809280370d44032800101fa041c292827f017a038403d825301121804045401180021b9432e81d50912319c34782c70c56188c16b807d15110036000800d0006004408f8049002a019401680010cba00d400180fd002e010c04c805103d60f7c00d88871022016c426401b8002027405b880c802b11ec6b48826802300040068003020e235c4458859103a00b42ed81f5007d003600680030022235c40e80650352295c01f4011800600e4008888709ce2042008c039007a019400085d10cba09243728003074e149413f80bd0a2e00442448a570d1e083c2414011867a224a006c2490072000432e86e500060e9c2e88839007a041c46b888b0a06) (ReplayFast.packedGroup 3 0x2c1b68005000e25b4035400b8aa20016001811d0006001c409800f020e000c0008011109e06a43408c39113a002c452802b0009004600181a9028a295c082889c801f000c08e800d800e000c5cb81c0800f001c1b68003023a000c02c806b060a0bda003c06500b2000c0608550800b000c00088810936213a001c013000e0004001800d001e235c00880010006003c46b85d7006a00340478503103a0014340865d1a06122403288f70d1e1bec161815714ae1b3425c81a9006e011a007c00d001e003405a8015020e005c52b81a907ed005e0008003135620640178854802b000c08380150e6e0db40354011869a)) (q (ReplayFast.packedGroup 2 0x68c3a680a103d60f7c6548c4503b50016001800501fa007c01281010246020c07d804c800f03440048065000a0004001884f0192023c00584890d0203c40a283050aaa043429783df098a001c1024009820e00241b5800c8013000c0df800900d5002e00180050002213c064889c800f097c4ac400581a2) (ReplayFast.packedGroup 1 0x2000c08e400185ee019408383690002000c08380090d02001c124801f11321f7c07e8005009222742448c61028a295c04a80430132))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2472822 : (runProg 6 (evenMask 217) (s2472822,get4 s2472822 0) p2472822).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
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
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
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
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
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
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h26 h28 h30 h42 h44 h58 h60 h64 h90 h93 h110 h125 h126 h188
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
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
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2472822 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3930,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u26 Z882 26),Z1763,(R Z2694 u124 124)⟩,⟨⟨Z285,Z4035,Z285,Z285⟩,(R u93 Z1054 93),Z2011,Z2859⟩,⟨⟨Z496,(R Z4139 u42 42),Z496,Z496⟩,Z1226,(R Z2272 u124 124),(R u57 Z3117 57)⟩,⟨(R u7 Z716 7),(R Z1577 u29 29),(R u121 Z2525 121),Z3551⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3953,(R u1 Z39 1),(R u1 Z39 1)⟩,Z921,(R (R Z1843 u44 44) u164 164),Z2754⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4069,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R Z1128 u94 94),Z2058,Z2907⟩,⟨Z531,Z1341,(R u126 (R u110 Z2369 110) 126),(R Z3259 u125 125)⟩,⟨Z758,Z1597,Z2592,Z3661⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3973,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z961,(R u101 Z1890 101),Z2791⟩,⟨⟨(R u71 Z369 71),Z4089,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u71 Z1175 71),(R u110 Z2148 110),(R u121 Z2932 121)⟩,⟨Z577,Z1389,Z2414,Z3318⟩,⟨Z794,(R Z1653 u94 94),Z2644,Z3824⟩⟩,⟨⟨⟨Z164,Z3994,Z164,Z164⟩,Z1001,(R u101 Z1934 101),Z2815⟩,⟨⟨(R u26 Z446 26),Z4113,(R u26 Z446 26),(R u26 Z446 26)⟩,Z1203,Z2218,(R u60 (R u57 Z3002 57) 60)⟩,⟨(R u93 Z635 93),(R (R (R u93 Z1496 93) u94 94) u125 125),(R u110 Z2472 110),Z3385⟩,⟨(R u65 Z849 65),Z1724,(R u60 Z2661 60),Z3910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3938,(R u65 Z22 65),(R u65 Z22 65)⟩,Z897,Z1788,(R Z2699 u124 124)⟩,⟨⟨(R Z295 u69 69),Z4040,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u93 Z1067 93),Z2028,(R (R Z2880 u64 64) u184 184)⟩,⟨⟨Z503,Z4143,Z503,Z503⟩,(R u57 (R u26 Z1239 26) 57),(R u110 (R u101 Z2304 101) 110),(R u126 (R u110 Z3201 110) 126)⟩,⟨(R u7 Z725 7),(R u93 Z1582 93),Z2541,Z3604⟩⟩,⟨⟨⟨(R Z61 u130 130),Z3959,(R Z61 u130 130),(R Z61 u130 130)⟩,Z928,Z1861,Z2766⟩,⟨⟨(R u7 Z340 7),Z4073,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u7 Z1139 7),Z2064,Z2911⟩,⟨Z541,(R (R Z1363 u28 28) u155 155),(R u126 (R u110 Z2374 110) 126),(R u126 Z3292 126)⟩,⟨Z771,(R u30 Z1608 30),Z2613,Z3668⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3979,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z970,(R u101 Z1896 101),Z2795⟩,⟨⟨(R u1 Z389 1),Z4093,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1187,(R u110 Z2161 110),(R u121 Z2937 121)⟩,⟨Z591,Z1393,Z2427,Z3323⟩,⟨Z800,Z1657,Z2648,Z3868⟩⟩,⟨⟨⟨Z182,Z4002,Z182,Z182⟩,Z1009,(R u110 (R u101 Z1939 101) 110),Z2833⟩,⟨⟨(R u26 Z457 26),Z4118,(R u26 Z457 26),(R u26 Z457 26)⟩,Z1210,Z2222,(R u57 Z3012 57)⟩,⟨(R Z647 u69 69),(R u30 (R u26 Z1512 26) 30),Z2478,Z3412⟩,⟨Z859,Z1749,Z2666,Z3916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3943,(R u65 Z31 65),(R u65 Z31 65)⟩,Z909,Z1814,(R u37 Z2716 37)⟩,⟨⟨(R u71 Z320 71),Z4044,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u30 Z1091 30),Z2033,(R (R Z2885 u64 64) u184 184)⟩,⟨⟨Z514,Z4149,Z514,Z514⟩,(R u57 Z1251 57),(R u101 Z2317 101),Z3231⟩,⟨(R u71 Z739 71),Z1586,(R (R Z2565 u58 58) u178 178),Z3632⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3965,(R u65 Z65 65),(R u65 Z65 65)⟩,Z943,Z1867,(R Z2778 u62 62)⟩,⟨⟨(R u7 Z344 7),Z4079,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u71 Z1161 71),(R u121 Z2093 121),(R u57 Z2923 57)⟩,⟨Z548,Z1372,Z2383,Z3299⟩,⟨Z776,(R (R (R Z1631 u28 28) u64 64) u160 160),(R Z2619 u179 179),Z3696⟩⟩,⟨⟨⟨Z141,Z3985,Z141,Z141⟩,(R (R Z992 u28 28) u148 148),(R u101 (R Z1904 u69 69) 101),(R u126 Z2799 126)⟩,⟨⟨(R u65 Z424 65),Z4101,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1194,Z2188,(R u121 Z2944 121)⟩,⟨Z595,Z1437,Z2435,Z3328⟩,⟨Z804,(R u37 (R u1 Z1672 1) 37),(R u60 Z2652 60),Z3897⟩⟩,⟨⟨⟨Z186,Z4007,Z186,Z186⟩,Z1018,(R u37 (R u7 Z1962 7) 37),Z2839⟩,⟨⟨Z477,Z4125,Z477,Z477⟩,Z1217,Z2254,(R u121 Z3036 121)⟩,⟨(R (R Z674 u46 46) u142 142),Z1553,(R u57 Z2490 57),Z3446⟩,⟨Z868,Z1753,Z2677,(R Z3921 u42 42)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3948,Z35,Z35⟩,(R Z915 u90 90),Z1822,(R u101 Z2742 101)⟩,⟨⟨(R u71 Z328 71),Z4065,(R u71 Z328 71),(R u71 Z328 71)⟩,(R Z1123 u94 94),Z2054,Z2892⟩,⟨⟨Z523,Z4157,Z523,Z523⟩,(R u121 (R u93 Z1279 93) 121),(R u110 Z2362 110),(R (R Z3235 u64 64) u191 191)⟩,⟨(R u71 Z746 71),(R u93 Z1591 93),Z2588,Z3641⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3969,(R u65 Z69 65),(R u65 Z69 65)⟩,Z950,(R u37 Z1875 37),(R u126 Z2784 126)⟩,⟨⟨(R u71 Z365 71),(R Z4085 u42 42),(R u71 Z365 71),(R u71 Z365 71)⟩,(R u71 Z1169 71),(R u121 Z2106 121),(R u57 Z2927 57)⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1385,Z2392,(R u126 Z3306 126)⟩,⟨Z782,Z1642,Z2639,Z3811⟩⟩,⟨⟨⟨Z160,(R Z3990 u42 42),Z160,Z160⟩,Z997,(R u37 Z1909 37),Z2808⟩,⟨⟨Z436,Z4106,Z436,Z436⟩,Z1199,(R (R Z2195 u44 44) u171 171),(R u121 Z2980 121)⟩,⟨(R (R Z625 u5 5) u29 29),(R u93 Z1484 93),(R (R (R Z2459 u46 46) u64 64) u176 176),Z3359⟩,⟨(R u65 Z840 65),(R u101 (R u65 Z1698 65) 101),(R u60 Z2656 60),Z3902⟩⟩,⟨⟨⟨Z190,Z4011,Z190,Z190⟩,Z1022,(R u101 (R u71 Z1988 71) 101),Z2850⟩,⟨⟨(R Z489 u90 90),(R Z4133 u42 42),(R Z489 u90 90),(R Z489 u90 90)⟩,Z1222,Z2262,(R u121 Z3040 121)⟩,⟨Z705,Z1562,(R u57 Z2503 57),Z3505⟩,⟨Z877,Z1758,Z2685,Z3926⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3931,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u26 Z884 26),Z1765,(R Z2695 u124 124)⟩,⟨⟨Z287,Z4036,Z287,Z287⟩,Z1056,Z2022,Z2862⟩,⟨⟨Z497,Z4140,Z497,Z497⟩,Z1227,(R Z2275 u124 124),(R (R Z3129 u29 29) u62 62)⟩,⟨(R u7 Z720 7),(R Z1579 u29 29),(R u121 Z2529 121),Z3599⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3954,(R u1 Z43 1),(R u1 Z43 1)⟩,Z922,(R (R Z1844 u44 44) u164 164),Z2757⟩,⟨⟨Z334,(R Z4070 u42 42),Z334,Z334⟩,Z1129,Z2059,Z2908⟩,⟨Z535,Z1353,(R u126 (R u110 Z2371 110) 126),(R Z3260 u125 125)⟩,⟨Z762,Z1598,Z2593,Z3663⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3974,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z964,(R u101 Z1891 101),Z2792⟩,⟨⟨(R u71 Z370 71),Z4090,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1182,(R u110 Z2150 110),(R u121 Z2933 121)⟩,⟨Z579,Z1390,Z2415,Z3319⟩,⟨Z795,(R Z1654 u94 94),Z2645,Z3825⟩⟩,⟨⟨⟨Z178,Z3995,Z178,Z178⟩,Z1002,(R u110 (R u101 Z1936 101) 110),Z2824⟩,⟨⟨Z451,(R Z4114 u42 42),Z451,Z451⟩,Z1205,Z2219,(R u60 (R u57 Z3003 57) 60)⟩,⟨(R u93 Z637 93),(R (R (R u93 Z1497 93) u94 94) u125 125),(R u110 Z2474 110),Z3386⟩,⟨(R u65 Z851 65),Z1728,(R u60 Z2662 60),Z3912⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3939,(R u65 Z23 65),(R u65 Z23 65)⟩,Z902,Z1791,Z2700⟩,⟨⟨(R Z298 u69 69),(R Z4041 u42 42),(R Z298 u69 69),(R Z298 u69 69)⟩,(R Z1072 u69 69),Z2029,(R (R Z2881 u64 64) u184 184)⟩,⟨⟨Z506,Z4146,Z506,Z506⟩,(R u57 (R u26 Z1244 26) 57),(R u110 (R u101 Z2307 101) 110),(R u126 (R (R Z3206 u94 94) u125 125) 126)⟩,⟨(R Z728 u143 143),(R u93 Z1583 93),Z2560,Z3608⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3960,(R u65 Z62 65),(R u65 Z62 65)⟩,Z932,Z1864,Z2769⟩,⟨⟨(R u7 Z341 7),Z4074,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u7 Z1146 7),(R u57 Z2076 57),(R u57 Z2919 57)⟩,⟨Z545,(R (R Z1364 u28 28) u155 155),(R u126 (R u110 Z2375 110) 126),(R u126 Z3293 126)⟩,⟨Z773,(R u30 Z1609 30),(R Z2615 u179 179),Z3670⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3980,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z971,(R u101 Z1898 101),(R u126 Z2796 126)⟩,⟨⟨(R u65 Z418 65),Z4094,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1189,Z2167,(R u121 Z2938 121)⟩,⟨Z592,Z1425,Z2430,Z3324⟩,⟨Z801,(R Z1658 u94 94),(R u60 Z2649 60),Z3871⟩⟩,⟨⟨⟨Z183,Z4003,Z183,Z183⟩,Z1011,(R u110 (R u101 Z1940 101) 110),Z2834⟩,⟨⟨(R Z462 u42 42),Z4119,(R Z462 u42 42),(R Z462 u42 42)⟩,Z1212,Z2250,(R u57 Z3013 57)⟩,⟨Z652,(R u30 Z1514 30),Z2479,Z3424⟩,⟨Z864,Z1750,(R u60 Z2667 60),Z3918⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3945,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z911 u90 90),Z1817,(R u101 Z2729 101)⟩,⟨⟨(R u71 Z321 71),Z4045,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1108,Z2034,Z2886⟩,⟨⟨Z515,Z4152,Z515,Z515⟩,(R u121 (R u93 Z1274 93) 121),(R u101 Z2320 101),(R (R Z3232 u64 64) u191 191)⟩,⟨(R u71 Z740 71),Z1588,(R (R Z2566 u58 58) u178 178),Z3633⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3966,(R u65 Z66 65),(R u65 Z66 65)⟩,Z945,Z1868,Z2780⟩,⟨⟨(R u71 Z361 71),Z4080,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u71 Z1163 71),(R u121 Z2096 121),(R u57 Z2924 57)⟩,⟨Z557,Z1373,Z2385,Z3300⟩,⟨Z777,Z1637,Z2627,Z3703⟩⟩,⟨⟨⟨Z155,Z3986,Z155,Z155⟩,(R (R Z994 u28 28) u148 148),Z1905,Z2802⟩,⟨⟨(R u65 Z427 65),Z4102,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1195,(R (R Z2191 u44 44) u171 171),(R (R u121 Z2945 121) u125 125)⟩,⟨Z596,(R (R Z1442 u90 90) u124 124),Z2444,Z3351⟩,⟨Z806,(R u37 (R u1 Z1677 1) 37),Z2653,Z3898⟩⟩,⟨⟨⟨Z187,(R Z4008 u42 42),Z187,Z187⟩,Z1019,(R u37 (R u7 Z1971 7) 37),Z2841⟩,⟨⟨Z479,Z4130,Z479,Z479⟩,Z1219,Z2256,(R u121 Z3037 121)⟩,⟨(R u110 Z682 110),Z1558,(R u57 Z2493 57),Z3469⟩,⟨(R u26 Z873 26),Z1754,Z2679,(R Z3922 u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3950,(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z916 u90 90),Z1825,(R u101 Z2745 101)⟩,⟨⟨(R u71 Z330 71),Z4066,(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1124 u94 94),Z2055,Z2895⟩,⟨⟨Z525,Z4158,Z525,Z525⟩,(R u121 (R u93 Z1280 93) 121),(R u126 (R u110 Z2365 110) 126),(R (R Z3236 u64 64) u191 191)⟩,⟨(R u71 Z748 71),(R u93 Z1592 93),Z2589,Z3644⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3970,(R u65 Z71 65),(R u65 Z71 65)⟩,Z952,(R u37 Z1876 37),Z2786⟩,⟨⟨(R u71 Z366 71),(R Z4086 u42 42),(R u71 Z366 71),(R u71 Z366 71)⟩,(R u71 Z1171 71),(R u121 Z2109 121),(R u57 Z2928 57)⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z1386,Z2398,Z3310⟩,⟨Z785,Z1650,Z2641,Z3817⟩⟩,⟨⟨⟨Z161,Z3991,Z161,Z161⟩,Z998,(R u37 Z1911 37),Z2810⟩,⟨⟨Z440,Z4108,Z440,Z440⟩,Z1200,Z2203,Z2999⟩,⟨Z626,(R u93 Z1487 93),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3372⟩,⟨(R u65 Z843 65),(R u101 (R u65 Z1703 65) 101),Z2657,Z3905⟩⟩,⟨⟨⟨Z264,Z4012,Z264,Z264⟩,(R (R Z1047 u5 5) u29 29),(R u101 (R u71 Z1997 71) 101),Z2855⟩,⟨⟨(R Z491 u90 90),(R Z4134 u42 42),(R Z491 u90 90),(R Z491 u90 90)⟩,Z1223,Z2264,(R u121 Z3041 121)⟩,⟨(R u7 Z710 7),Z1571,(R u121 Z2516 121),Z3519⟩,⟨(R u26 Z878 26),Z1759,Z2686,Z3927⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3932,(R u65 Z19 65),(R u65 Z19 65)⟩,Z891,Z1773,(R Z2697 u124 124)⟩,⟨⟨Z290,Z4037,Z290,Z290⟩,(R u93 Z1058 93),Z2025,Z2863⟩,⟨⟨Z499,Z4141,Z499,Z499⟩,Z1228,(R u37 Z2290 37),(R u126 Z3195 126)⟩,⟨(R u7 Z722 7),(R u93 Z1580 93),(R u121 Z2532 121),Z3602⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3955,(R u1 Z44 1),(R u1 Z44 1)⟩,Z924,Z1848,Z2760⟩,⟨⟨(R u7 Z335 7),Z4071,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u7 Z1135 7),Z2060,Z2909⟩,⟨Z538,Z1358,(R u126 (R u110 Z2372 110) 126),(R Z3261 u125 125)⟩,⟨Z765,Z1604,Z2594,Z3665⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3975,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z966,(R u101 Z1892 101),(R u126 Z2793 126)⟩,⟨⟨Z386,Z4091,Z386,Z386⟩,Z1183,(R u110 Z2154 110),(R u121 Z2934 121)⟩,⟨Z581,Z1391,Z2418,Z3321⟩,⟨Z796,(R Z1655 u94 94),Z2646,Z3854⟩⟩,⟨⟨⟨Z179,Z3998,Z179,Z179⟩,Z1003,(R u101 Z1937 101),Z2829⟩,⟨⟨(R u26 Z452 26),(R Z4115 u42 42),(R u26 Z452 26),(R u26 Z452 26)⟩,Z1206,Z2220,(R u57 Z3010 57)⟩,⟨(R u93 Z641 93),(R (R (R u93 Z1498 93) u94 94) u125 125),(R u110 Z2475 110),Z3388⟩,⟨(R u65 Z853 65),(R Z1734 u42 42),(R u60 Z2664 60),Z3913⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3940,(R u65 Z25 65),(R u65 Z25 65)⟩,Z903,Z1799,(R u37 Z2703 37)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4042,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1076,Z2030,(R Z2882 u184 184)⟩,⟨⟨Z509,Z4147,Z509,Z509⟩,(R u57 (R u26 Z1245 26) 57),(R u110 (R u101 Z2311 101) 110),Z3211⟩,⟨(R u71 Z733 71),Z1584,(R (R Z2562 u58 58) u178 178),Z3610⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3961,(R u65 Z63 65),(R u65 Z63 65)⟩,Z935,Z1865,Z2772⟩,⟨⟨(R u7 Z342 7),Z4075,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u7 Z1148 7),(R u57 Z2080 57),(R u57 Z2920 57)⟩,⟨Z546,(R (R Z1365 u28 28) u155 155),(R u110 Z2377 110),(R u126 Z3294 126)⟩,⟨Z774,Z1614,(R Z2616 u179 179),Z3689⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3982,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z976,(R u101 Z1899 101),(R u126 Z2797 126)⟩,⟨⟨(R u65 Z421 65),Z4095,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1191,Z2170,(R u121 Z2942 121)⟩,⟨Z593,Z1426,Z2432,Z3325⟩,⟨Z802,Z1659,Z2650,Z3895⟩⟩,⟨⟨⟨Z184,Z4004,Z184,Z184⟩,Z1014,(R u101 Z1941 101),Z2836⟩,⟨⟨Z467,Z4121,Z467,Z467⟩,Z1213,Z2251,(R u57 Z3014 57)⟩,⟨(R u30 Z658 30),(R u30 (R u26 Z1517 26) 30),Z2486,Z3427⟩,⟨Z865,Z1751,Z2674,Z3919⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3946,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z912 u90 90),Z1818,(R u101 Z2732 101)⟩,⟨⟨(R u71 Z322 71),Z4046,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1115,Z2049,Z2889⟩,⟨⟨Z520,Z4153,Z520,Z520⟩,(R u121 Z1276 121),(R u126 (R u110 Z2358 110) 126),(R (R Z3233 u64 64) u191 191)⟩,⟨(R u71 Z742 71),Z1589,(R (R Z2567 u58 58) u178 178),Z3635⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3967,(R u65 Z67 65),(R u65 Z67 65)⟩,Z947,Z1869,(R u126 Z2781 126)⟩,⟨⟨(R u71 Z362 71),Z4082,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u71 Z1165 71),(R u121 Z2100 121),(R u57 Z2925 57)⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z1381,Z2388,(R u126 Z3304 126)⟩,⟨Z778,Z1639,Z2630,Z3756⟩⟩,⟨⟨⟨Z157,Z3987,Z157,Z157⟩,(R (R Z995 u28 28) u148 148),(R u37 Z1906 37),Z2806⟩,⟨⟨(R u65 Z428 65),Z4104,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1197,(R (R Z2193 u44 44) u171 171),(R u126 (R u121 Z2977 121) 126)⟩,⟨Z597,(R (R Z1444 u90 90) u124 124),(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176),Z3352⟩,⟨(R u1 Z814 1),(R u37 (R u1 Z1678 1) 37),Z2654,Z3900⟩⟩,⟨⟨⟨Z188,Z4009,Z188,Z188⟩,Z1020,(R u37 (R u7 Z1973 7) 37),Z2843⟩,⟨⟨Z481,Z4131,Z481,Z481⟩,Z1220,Z2258,(R u121 Z3038 121)⟩,⟨(R u110 Z685 110),Z1559,(R u57 Z2497 57),Z3500⟩,⟨(R u26 Z875 26),Z1755,Z2680,Z3924⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z3951 u42 42),(R u1 Z37 1),(R u1 Z37 1)⟩,Z917,Z1831,(R Z2748 u125 125)⟩,⟨⟨(R u71 Z331 71),Z4067,(R u71 Z331 71),(R u71 Z331 71)⟩,(R Z1126 u94 94),Z2056,Z2896⟩,⟨⟨Z526,Z4161,Z526,Z526⟩,(R u30 (R u26 Z1305 26) 30),(R u126 (R u110 Z2367 110) 126),Z3245⟩,⟨(R u71 Z749 71),(R u93 Z1594 93),Z2590,Z3645⟩⟩,⟨⟨⟨Z87,(R Z3971 u42 42),Z87,Z87⟩,Z954,(R u37 (R Z1888 u5 5) 37),(R u126 Z2788 126)⟩,⟨⟨(R u71 Z367 71),Z4087,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u71 Z1172 71),Z2112,(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨Z575,Z1387,Z2409,(R Z3315 u124 124)⟩,⟨Z787,Z1651,Z2642,Z3820⟩⟩,⟨⟨⟨Z162,Z3992,Z162,Z162⟩,Z999,(R u101 Z1932 101),Z2811⟩,⟨⟨Z441,Z4109,Z441,Z441⟩,Z1201,Z2214,(R u60 (R u57 Z3000 57) 60)⟩,⟨(R u93 Z628 93),(R u93 Z1490 93),(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176),Z3382⟩,⟨(R u65 Z845 65),(R u101 (R u65 Z1704 65) 101),(R u60 Z2658 60),Z3906⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4013,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1050,(R u101 (R u71 Z1999 71) 101),Z2856⟩,⟨⟨(R Z492 u90 90),(R Z4135 u42 42),(R Z492 u90 90),(R Z492 u90 90)⟩,Z1224,Z2267,(R Z3050 u124 124)⟩,⟨(R u7 Z713 7),Z1572,(R u121 Z2519 121),Z3545⟩,⟨(R u26 Z879 26),Z1760,Z2689,Z3928⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3937,(R u65 Z21 65),(R u65 Z21 65)⟩,Z894,Z1787,(R Z2698 u124 124)⟩,⟨⟨Z293,Z4038,Z293,Z293⟩,(R u93 Z1064 93),Z2026,Z2869⟩,⟨⟨Z500,Z4142,Z500,Z500⟩,Z1231,(R (R Z2299 u46 46) u173 173),(R u126 (R u110 Z3198 110) 126)⟩,⟨(R u7 Z723 7),(R u93 Z1581 93),Z2537,Z3603⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3956,(R u1 Z45 1),(R u1 Z45 1)⟩,Z926,Z1856,Z2765⟩,⟨⟨(R u7 Z339 7),Z4072,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u7 Z1137 7),Z2061,Z2910⟩,⟨Z540,(R (R Z1362 u28 28) u155 155),(R u110 Z2373 110),(R Z3263 u125 125)⟩,⟨Z768,Z1606,Z2606,Z3666⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3976,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z969,(R u101 Z1895 101),(R u126 Z2794 126)⟩,⟨⟨Z387,Z4092,Z387,Z387⟩,Z1186,(R u110 Z2156 110),(R u121 Z2936 121)⟩,⟨Z588,Z1392,Z2420,Z3322⟩,⟨Z798,(R Z1656 u94 94),Z2647,Z3866⟩⟩,⟨⟨⟨Z181,Z4000,Z181,Z181⟩,Z1008,(R u101 Z1938 101),Z2832⟩,⟨⟨(R u26 Z454 26),Z4117,(R u26 Z454 26),(R u26 Z454 26)⟩,Z1209,Z2221,(R u57 Z3011 57)⟩,⟨(R u93 Z644 93),(R u30 (R u26 Z1511 26) 30),(R u110 Z2476 110),Z3390⟩,⟨(R u65 Z856 65),(R Z1737 u42 42),(R u60 Z2665 60),Z3914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3941,(R u65 Z26 65),(R u65 Z26 65)⟩,Z906,Z1813,(R u37 Z2712 37)⟩,⟨⟨(R u71 Z319 71),Z4043,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u30 Z1087 30),Z2031,(R (R Z2884 u64 64) u184 184)⟩,⟨⟨Z512,Z4148,Z512,Z512⟩,(R u57 Z1250 57),(R u101 Z2313 101),Z3226⟩,⟨(R u71 Z736 71),Z1585,(R (R Z2563 u58 58) u178 178),Z3613⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3963,(R u65 Z64 65),(R u65 Z64 65)⟩,Z940,Z1866,(R Z2777 u62 62)⟩,⟨⟨(R u7 Z343 7),Z4078,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u7 Z1149 7),(R Z2086 u42 42),(R u57 Z2922 57)⟩,⟨Z547,(R (R Z1366 u28 28) u155 155),Z2382,Z3298⟩,⟨Z775,(R u30 Z1620 30),(R Z2618 u179 179),Z3691⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3984,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z982,(R u101 Z1901 101),Z2798⟩,⟨⟨(R u65 Z422 65),Z4096,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1193,Z2185,(R u121 Z2943 121)⟩,⟨Z594,Z1428,Z2434,Z3327⟩,⟨Z803,(R u37 (R u1 Z1666 1) 37),Z2651,Z3896⟩⟩,⟨⟨⟨Z185,Z4005,Z185,Z185⟩,Z1017,Z1958,Z2837⟩,⟨⟨Z470,Z4123,Z470,Z470⟩,Z1215,Z2253,(R u57 Z3015 57)⟩,⟨(R u30 Z664 30),(R (R u30 (R Z1524 u29 29) 30) u62 62),Z2488,Z3430⟩,⟨(R u26 Z866 26),Z1752,Z2676,Z3920⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3947,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z914 u90 90),Z1819,(R u101 Z2736 101)⟩,⟨⟨(R u71 Z327 71),Z4049,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1121,Z2053,Z2890⟩,⟨⟨Z522,Z4154,Z522,Z522⟩,(R u121 Z1277 121),(R u126 (R u110 Z2361 110) 126),(R (R Z3234 u64 64) u191 191)⟩,⟨(R u71 Z745 71),(R u93 Z1590 93),Z2577,Z3639⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3968,(R u65 Z68 65),(R u65 Z68 65)⟩,Z948,Z1870,Z2783⟩,⟨⟨(R u71 Z364 71),Z4084,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u71 Z1167 71),(R u121 Z2102 121),(R u57 Z2926 57)⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z1384,Z2389,(R u126 Z3305 126)⟩,⟨Z779,Z1641,Z2636,Z3810⟩⟩,⟨⟨⟨Z158,Z3989,Z158,Z158⟩,(R (R Z996 u28 28) u148 148),(R u37 Z1908 37),Z2807⟩,⟨⟨(R u65 Z431 65),(R Z4105 u42 42),(R u65 Z431 65),(R u65 Z431 65)⟩,Z1198,(R (R Z2194 u44 44) u171 171),(R u126 (R u121 Z2978 121) 126)⟩,⟨Z598,(R (R Z1446 u90 90) u124 124),(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176),Z3353⟩,⟨(R Z833 u145 145),(R u101 (R u65 Z1692 65) 101),(R u60 Z2655 60),Z3901⟩⟩,⟨⟨⟨Z189,Z4010,Z189,Z189⟩,Z1021,(R u37 (R u7 Z1974 7) 37),Z2845⟩,⟨⟨(R Z487 u90 90),(R Z4132 u42 42),(R Z487 u90 90),(R Z487 u90 90)⟩,Z1221,Z2260,(R u121 Z3039 121)⟩,⟨(R Z699 u94 94),Z1560,(R u57 Z2499 57),Z3501⟩,⟨Z876,Z1757,Z2683,Z3925⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3952,(R u1 Z38 1),(R u1 Z38 1)⟩,Z919,(R (R Z1839 u44 44) u164 164),Z2753⟩,⟨⟨(R u71 Z332 71),Z4068,(R u71 Z332 71),(R u71 Z332 71)⟩,(R Z1127 u94 94),Z2057,Z2906⟩,⟨⟨Z529,Z4164,Z529,Z529⟩,(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),(R u110 Z2368 110),(R Z3258 u125 125)⟩,⟨(R u71 Z751 71),(R u93 Z1595 93),Z2591,Z3651⟩⟩,⟨⟨⟨Z88,Z3972,Z88,Z88⟩,Z958,(R u101 Z1889 101),(R u126 Z2790 126)⟩,⟨⟨(R u71 Z368 71),Z4088,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u71 Z1174 71),(R u110 Z2144 110),(R u121 Z2930 121)⟩,⟨Z576,Z1388,Z2411,Z3317⟩,⟨Z790,Z1652,Z2643,Z3823⟩⟩,⟨⟨⟨Z163,Z3993,Z163,Z163⟩,Z1000,(R u110 (R u101 Z1933 101) 110),Z2813⟩,⟨⟨(R u26 Z443 26),Z4110,(R u26 Z443 26),(R u26 Z443 26)⟩,Z1202,Z2217,(R u60 (R u57 Z3001 57) 60)⟩,⟨(R u93 Z631 93),(R (R (R u93 Z1495 93) u94 94) u125 125),(R u110 Z2465 110),Z3384⟩,⟨(R u65 Z847 65),Z1712,Z2660,Z3909⟩⟩,⟨⟨⟨Z284,Z4016,Z284,Z284⟩,(R u93 Z1051 93),(R u101 (R u71 Z2000 71) 101),Z2857⟩,⟨⟨Z493,(R Z4136 u42 42),Z493,Z493⟩,Z1225,(R Z2270 u124 124),(R u57 Z3116 57)⟩,⟨(R u7 Z714 7),(R Z1574 u29 29),(R u121 Z2523 121),Z3550⟩,⟨Z880,Z1761,Z2692,Z3929⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2472822 ok2472822)
