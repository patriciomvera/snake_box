import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1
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
private def s2292763 : Store4 := (node (node (node (node (node (lf 57349) (lf 1384489) (lf 132505178579145) (lf 141304291786976)) (node (lf 385055) (lf 62125695639569) (lf 121510330736797) (lf 3211631)) (node (lf 1237015) (lf 864792845361676440) (lf 925801) (lf 13087506460)) (node (lf 15100797081) (lf 117111478853765) (lf 132507192107241) (lf 12885450816))) (node (node (lf 2483200005) (lf 8560118009301034123400) (lf 414377900465750036) (lf 3162383)) (node (lf 3288473609) (lf 132503030833297) (lf 140202833862871) (lf 12080701492)) (node (lf 7896026205551489900678) (lf 69823350956087) (lf 7449960547) (lf 109962437656616)) (node (lf 1335331) (lf 936859236700815496) (lf 1007667) (lf 14227767363))) (node (node (lf 581639) (lf 130303739125901) (lf 6510256201) (lf 3227943)) (node (lf 10403111059) (lf 29140413874196) (lf 843875) (lf 14362402902)) (node (lf 1286173) (lf 12819292319) (lf 131957302050988) (lf 1695916)) (node (lf 10773132748219717271556) (lf 1794243) (lf 1040507) (lf 123158724870216))) (node (node (lf 110512261243017) (lf 11879702695) (lf 6241869909) (lf 3227975)) (node (lf 99516071190675) (lf 104465954168982) (lf 128108608413863) (lf 13087473688)) (node (lf 6375596055) (lf 1597507) (lf 132507192058031) (lf 123157382692916)) (node (lf 88858040197222780681601030) (lf 8707854109071898083468) (lf 572024230805094462) (lf 117661971955796)))) (node (node (node (lf 1335429) (lf 468400752277372936) (lf 132506252353737) (lf 3162371)) (node (lf 1187975) (lf 11216124835161333678096) (lf 995415378645057692) (lf 3252619)) (node (lf 47832447049751) (lf 1556634) (lf 860201) (lf 116558702215196)) (node (lf 15100780697) (lf 954873085387358340) (lf 141303419347177) (lf 13893107776))) (node (node (lf 10000343173) (lf 96218878664867) (lf 122609976533143) (lf 3293455)) (node (lf 1187977) (lf 132504104607889) (lf 140202699579551) (lf 12886007872)) (node (lf 12416393367) (lf 69823216672799) (lf 16040943787) (lf 117659019165736)) (node (lf 11208532131) (lf 1044949476249731208) (lf 1745077) (lf 15033172035))) (node (node (lf 1630343) (lf 8707655931444491223180) (lf 794697) (lf 3309867)) (node (lf 29139004465171) (lf 101167217803412) (lf 7315726373) (lf 15436144742)) (node (lf 414364153013239820) (lf 140200551833775) (lf 69826572574827) (lf 15436447846)) (node (lf 99517413531813) (lf 6241787981) (lf 8523833435) (lf 14227767375))) (node (node (lf 1207006482650996740) (lf 12819226795) (lf 6510321741) (lf 3244363)) (node (lf 117110136283283) (lf 101717107974313) (lf 1071984270166769830) (lf 116558433779736)) (node (lf 1564831) (lf 811075) (lf 140203773452463) (lf 105565330604086)) (node (lf 100616656707747) (lf 778319) (lf 141304358887647) (lf 139652204838996)))) (node (node (node (lf 1335443) (lf 101716705222823) (lf 8265082710607389065360) (lf 3252619)) (node (lf 1302663) (lf 106114751783081) (lf 69825498701911) (lf 10201653272)) (node (lf 118207768879251) (lf 35738221977629) (lf 7047028777) (lf 131951865233436)) (node (lf 12953264273) (lf 98530627489893313900199942) (lf 9445818464107209818288) (lf 126456722931776))) (node (node (lf 11074183301) (lf 11745452195) (lf 14430027926) (lf 3326229)) (node (lf 1204243) (lf 3557187603) (lf 6510338141) (lf 13422362631)) (node (lf 1270064574955216914) (lf 12953575583) (lf 7584194667) (lf 139649252048936)) (node (lf 1351717) (lf 876635) (lf 974935) (lf 16107044931))) (node (node (lf 84122371432581) (lf 3288719399) (lf 6376104027) (lf 3277117)) (node (lf 29138736029701) (lf 531458844581576742) (lf 57181181870116) (lf 17046757502)) (node (lf 86322065875085) (lf 35738356260913) (lf 69826438324271) (lf 105565196386356)) (node (lf 810740302977712260) (lf 14027432133) (lf 7315628093) (lf 15033172047))) (node (node (lf 95118293049477) (lf 16040583343) (lf 6241755165) (lf 3260753)) (node (lf 99516071190661) (lf 101717107875993) (lf 7584161895) (lf 131951596797976)) (node (lf 14966579355) (lf 5167980613) (lf 9372026984762097385646) (lf 12214460470)) (node (lf 127005875314855) (lf 1827023) (lf 140754603065534) (lf 139652339056726)))) (node (node (node (lf 1089541) (lf 6789194545579406164104) (lf 102157552558725185994768402) (lf 3350935)) (node (lf 1695919) (lf 97318390276241) (lf 105784551419033653416149022) (lf 11275395112)) (node (lf 118209782145171) (lf 1423172670715232284) (lf 132506789159081) (lf 100066832859176)) (node (lf 864778000343957648) (lf 8486466157489704943750) (lf 974947) (lf 13423370312))) (node (node (lf 1105927) (lf 97318390292645) (lf 5839167513) (lf 3326235)) (node (lf 5570207763) (lf 29140480991253) (lf 15101321437) (lf 1695879)) (node (lf 10671579283) (lf 140200686117047) (lf 893005) (lf 1409091)) (node (lf 29139809902597) (lf 1794253) (lf 8523800631) (lf 13422420040))) (node (node (lf 110512261111941) (lf 7449468971) (lf 14967070875) (lf 3178821)) (node (lf 46732801187861) (lf 105015777091751) (lf 4353927054535982596166) (lf 98966247473176)) (node (lf 990878240020267148) (lf 4362567728) (lf 132507192090855) (lf 12080242740)) (node (lf 56628003282983) (lf 15906480325) (lf 7248511036) (lf 16107044943))) (node (node (lf 139271) (lf 62125695688745) (lf 121510733455517) (lf 3211615)) (node (lf 117108525670533) (lf 106115288604825) (lf 7584161895) (lf 98966515908636)) (node (lf 10671595673) (lf 5704818693) (lf 508967238281003088) (lf 123157516910646)) (node (lf 6715398561535624495238) (lf 62128917192777) (lf 141304358904033) (lf 131956831289446))))) (node (node (node (node (lf 9518817198302440767492) (lf 26940786663461) (lf 132506252353741) (lf 141304291786944)) (node (lf 647199) (lf 62126769446929) (lf 1008927827197329612) (lf 3244399)) (node (lf 30238247673875) (lf 12819194011) (lf 7584161865) (lf 109961632350236)) (node (lf 15101075615) (lf 117111747289221) (lf 141303419363565) (lf 13087801408))) (node (node (lf 4630683653) (lf 8560118009301034107016) (lf 120960574849172) (lf 3211535)) (node (lf 5435957257) (lf 106114751733905) (lf 123710025162911) (lf 12214255623)) (node (lf 1253401) (lf 69823350956079) (lf 4501501009324950700074) (lf 11274936360)) (node (lf 2617548835) (lf 8560226109437932765320) (lf 811091) (lf 14228676692))) (node (node (lf 1122439) (lf 130303739076749) (lf 794709) (lf 3309863)) (node (lf 84672462880915) (lf 32988905898004) (lf 876643) (lf 15033171975)) (node (lf 270231922305826828) (lf 17114325175) (lf 130307833036972) (lf 14228488276)) (node (lf 95119098552483) (lf 1925339) (lf 1007723) (lf 126457259802696))) (node (node (lf 6198790635083801870468) (lf 12819243183) (lf 6241869853) (lf 3342663)) (node (lf 117108257235091) (lf 101167352037526) (lf 131407143297191) (lf 109961363914776)) (node (lf 6375858207) (lf 565315) (lf 140203907735727) (lf 126455917625396)) (node (lf 88859811084653856798556166) (lf 1695823) (lf 572024230804963390) (lf 123159530176596)))) (node (node (node (lf 1597573) (lf 468400752277356552) (lf 123709085524113) (lf 3187075)) (node (lf 1302673) (lf 97318524526761) (lf 1008927826794610844) (lf 3187075)) (node (lf 84023517438318590189256710) (lf 12752076954) (lf 7584161865) (lf 117658213859356)) (node (lf 12953297041) (lf 954875284410613892) (lf 9445818464107210014928) (lf 116561118134336))) (node (node (lf 13221568645) (lf 11745468587) (lf 14899929286) (lf 3326223)) (node (lf 11879456905) (lf 8855301943827497287824) (lf 8265145767599913156766) (lf 548871)) (node (lf 10268876937) (lf 11732417495893667069982) (lf 130857723322538) (lf 123156577386536)) (node (lf 11476967587) (lf 647245) (lf 1736884) (lf 15033983072))) (node (node (lf 40134926016521) (lf 1062946280693907596) (lf 794649) (lf 3178801)) (node (lf 46731190509587) (lf 1499191) (lf 7315431461) (lf 16107044871)) (node (lf 10537361557) (lf 140200551833759) (lf 69826572574823) (lf 16107536496)) (node (lf 95119098552453) (lf 6241755205) (lf 8255283293) (lf 14228774996))) (node (node (lf 95117487743109) (lf 16040452267) (lf 6510321693) (lf 3260747)) (node (lf 86321931657349) (lf 101717107974297) (lf 127558852591782) (lf 117657945423896)) (node (lf 1826975) (lf 1614019) (lf 9372026984762366017742) (lf 12214362166)) (node (lf 127004935774371) (lf 909391) (lf 141304358756543) (lf 123159664394326)))) (node (node (node (lf 1597587) (lf 101716168335497) (lf 8855446076609906966672) (lf 3285391)) (node (lf 1433735) (lf 132503030849705) (lf 69825498701855) (lf 10469212167)) (node (lf 100615985504407) (lf 4362575925) (lf 132506789404873) (lf 139648446742556)) (node (lf 15100747921) (lf 127008023060679) (lf 9445818464106941382832) (lf 131954281152576))) (node (node (lf 13221666949) (lf 15772016811) (lf 122060220711062) (lf 3211543)) (node (lf 1543675923) (lf 3691405347) (lf 53332622934096) (lf 13422878792)) (node (lf 10671595675) (lf 17114341567) (lf 893035) (lf 12081004596)) (node (lf 29139809902627) (lf 12175328519692063703106) (lf 974903) (lf 16107724912))) (node (node (lf 92918464454789) (lf 4228259887) (lf 6241869907) (lf 3326269)) (node (lf 46732801155093) (lf 531458844581576726) (lf 59380205125668) (lf 85772107743256)) (node (lf 121506572230805) (lf 35738289143856) (lf 69826438291503) (lf 12080144436)) (node (lf 1368103) (lf 14832771277) (lf 8188166236) (lf 15034081376))) (node (node (lf 112711552835717) (lf 8781505959783715651750) (lf 105180088500219139439820828) (lf 3227987)) (node (lf 117108257235077) (lf 106115288703145) (lf 860263) (lf 139648178307096)) (node (lf 12819095703) (lf 5704851525) (lf 9372022478413690945710) (lf 13893025846)) (node (lf 100617059360931) (lf 1958095) (lf 140754602934462) (lf 126458870415456)))) (node (node (node (lf 1409359877) (lf 8560118009301034123428) (lf 1744981) (lf 3227913)) (node (lf 927837191354318982) (lf 132503030833321) (lf 105785658223678075989245982) (lf 1409031)) (node (lf 118209782210711) (lf 1564735) (lf 131957033582792) (lf 105564391079976)) (node (lf 1008893188419813520) (lf 1646665) (lf 974899) (lf 1695811))) (node (node (lf 73735) (lf 130304007577771) (lf 794711) (lf 3178789)) (node (lf 5570224147) (lf 33538661720085) (lf 15101305041) (lf 14227767303)) (node (lf 14698143899) (lf 140200686117039) (lf 132507057873069) (lf 1597612)) (node (lf 3557105701) (lf 1925325) (lf 7986798679) (lf 13893173320))) (node (node (lf 92919001391241) (lf 4228243495) (lf 122060556427418) (lf 3227973)) (node (lf 46732801122309) (lf 105015777091735) (lf 4353927054535982596134) (lf 100065759117336)) (node (lf 1302559) (lf 12953575609) (lf 140203907735787) (lf 13893009460)) (node (lf 56628540153895) (lf 13758931085) (lf 2089087) (lf 16107823216))) (node (node (lf 253969) (lf 62126769446959) (lf 123709890928845) (lf 3277151)) (node (lf 117110136348821) (lf 864792845495992472) (lf 62129454243881) (lf 100066027552796)) (node (lf 12953313437) (lf 97926090784102505085681668) (lf 508967238281003056) (lf 126456051843126)) (node (lf 8486285992611741450374) (lf 62128917192721) (lf 141304358904001) (lf 139653412798566))))) (node (node (node (node (lf 1106053) (lf 468400752277372964) (lf 123709085556881) (lf 141304291655872)) (node (lf 647215) (lf 11215908654132681310224) (lf 1008927827197329564) (lf 3285391)) (node (lf 30238650343447) (lf 12752076954) (lf 7584161833) (lf 10469629980)) (node (lf 10537345169) (lf 954875284611965122) (lf 132507192107185) (lf 109964048269376))) (node (node (lf 4630814725) (lf 163830319898658) (lf 1761367) (lf 3244303)) (node (lf 5436219409) (lf 132504104607913) (lf 140202833862815) (lf 12214919222)) (node (lf 101715094462613) (lf 69823350956063) (lf 16040960235) (lf 13892911144)) (node (lf 3422904355) (lf 1044945627757707400) (lf 811059) (lf 14362001475))) (node (node (lf 1237127) (lf 792728653582860428) (lf 696393) (lf 3326247)) (node (lf 1220629) (lf 101716973625493) (lf 811043) (lf 15033491552)) (node (lf 414364153013288980) (lf 17114325167) (lf 131957301805228) (lf 14362706006)) (node (lf 99517145063587) (lf 1053962173398220994) (lf 1007707) (lf 131954818023496))) (node (node (lf 7379382255801213173892) (lf 16040468655) (lf 6510321749) (lf 3162443)) (node (lf 99516339626131) (lf 104465886920854) (lf 130857454854342) (lf 10201194520)) (node (lf 1302683) (lf 581699) (lf 140203773485287) (lf 131953475846196)) (node (lf 88859811120685952352403462) (lf 663631) (lf 572024230268092478) (lf 126458065109076)))) (node (node (node (lf 1204359) (lf 92919941079177) (lf 132505178546321) (lf 3195139)) (node (lf 1433745) (lf 106114751783085) (lf 1826911) (lf 3219847)) (node (lf 87421443301523) (lf 1392794) (lf 7584161833) (lf 123155772080156)) (node (lf 15100780689) (lf 1630279) (lf 9445818464107210014896) (lf 117660629778496))) (node (node (lf 10000375941) (lf 11611234467) (lf 122060220711062) (lf 3178773)) (node (lf 1450129) (lf 3691421747) (lf 9371954918371161129118) (lf 1597447)) (node (lf 828746454143238280) (lf 12953575607) (lf 1941613) (lf 126455112319016)) (node (lf 11476983971) (lf 745551) (lf 1040503) (lf 15435874371))) (node (node (lf 40134926082057) (lf 1062944631225090188) (lf 598041) (lf 3309873)) (node (lf 46732801122323) (lf 30239992635415) (lf 59380608024644) (lf 16107233392)) (node (lf 10537361549) (lf 9371810785588483047582) (lf 69826572574767) (lf 17047060606)) (node (lf 99517145063557) (lf 7315497029) (lf 8255283261) (lf 14362001487))) (node (node (lf 95118293082253) (lf 12819226791) (lf 6241820749) (lf 3293515)) (node (lf 99516339658901) (lf 106115288719529) (lf 130857387475110) (lf 123155503644696)) (node (lf 10671579287) (lf 1630403) (lf 8855513644349823500462) (lf 13087719478)) (node (lf 100617059377319) (lf 1712335) (lf 140203773386943) (lf 126458199326806)))) (node (node (node (lf 1597603) (lf 128105521160359) (lf 5839167571) (lf 3293443)) (node (lf 1433759) (lf 132504104607919) (lf 69825364451415) (lf 10470088732)) (node (lf 118208171548823) (lf 4362575901) (lf 132506789404841) (lf 11544100904)) (node (lf 15101075609) (lf 7896134315035445444742) (lf 9445818463007429755056) (lf 139650862661696))) (node (node (lf 13221798021) (lf 15771984035) (lf 6510272597) (lf 3277079)) (node (lf 1812111379) (lf 3691405331) (lf 123710025212113) (lf 1695751)) (node (lf 10537361555) (lf 106115691372719) (lf 925805) (lf 12215222326)) (node (lf 2751766563) (lf 1695949) (lf 8523800679) (lf 17046683715))) (node (node (lf 92919001325701) (lf 7449485359) (lf 14967087323) (lf 3277119)) (node (lf 29139004465157) (lf 531454995955236886) (lf 59380607778852) (lf 92369177608216)) (node (lf 121506572230797) (lf 4362584124) (lf 110620845065368920025317422) (lf 13087703092)) (node (lf 30239321546787) (lf 15906513101) (lf 8188166204) (lf 15435874383))) (node (node (lf 112711552966797) (lf 1450033) (lf 123709890978005) (lf 3277139)) (node (lf 117110136316053) (lf 106115288703129) (lf 7047274569) (lf 92369446043676)) (node (lf 14966579351) (lf 4899512325) (lf 1974385) (lf 116560447045686)) (node (lf 127005875298467) (lf 1712209) (lf 1153061708313116862) (lf 131956428636256)))) (node (node (node (lf 2483101701) (lf 8560081976655523119240) (lf 6241820741) (lf 3293449)) (node (lf 1187857) (lf 106114751766673) (lf 123710025195735) (lf 1409159)) (node (lf 6715326495144419672198) (lf 35738356211759) (lf 128108541313192) (lf 11274838056)) (node (lf 1008911880251736208) (lf 128106595147973) (lf 1007715) (lf 1597519))) (node (node (lf 188423) (lf 95119232770189) (lf 712777) (lf 3309861)) (node (lf 10134659219) (lf 32988906012708) (lf 17248821469) (lf 14228185172)) (node (lf 14698111123) (lf 140200686117023) (lf 132507057627309) (lf 13423181896)) (node (lf 2751766533) (lf 1794255) (lf 7986798647) (lf 116561655005256))) (node (node (lf 110511187435657) (lf 7449468967) (lf 1810525) (lf 3342661)) (node (lf 83418980732527781374738436) (lf 855785096552431766) (lf 4353900032388126785574) (lf 105563317338136)) (node (lf 4228112411) (lf 17248559295) (lf 132507192090799) (lf 116560312827956)) (node (lf 56628540137507) (lf 15906611405) (lf 69827243663455) (lf 17046683727))) (node (node (lf 647185) (lf 35737416572945) (lf 123709890928797) (lf 3318163)) (node (lf 117110136283269) (lf 833265998702641304) (lf 7047274569) (lf 105563585773596)) (node (lf 15100797085) (lf 117111747322053) (lf 508967238012370992) (lf 131953610063926)) (node (lf 8486322024707362447494) (lf 101553310987325458780586000) (lf 141304358772929) (lf 139654083887216))))) (node (node (node (node (lf 1204357) (lf 468396903785332744) (lf 132505178579089) (lf 141303352131776)) (node (lf 9961593105864873607174) (lf 11216124826914795094032) (lf 1008927827197264028) (lf 3309935)) (node (lf 47832447000599) (lf 1556650) (lf 860233) (lf 13892812828)) (node (lf 12953297049) (lf 918844288368394372) (lf 141303419363561) (lf 12885549120))) (node (node (lf 9463472261) (lf 163834346455083) (lf 52232641372183) (lf 3260687)) (node (lf 1187981) (lf 132503030800529) (lf 140202699612375) (lf 12885426183)) (node (lf 10268893321) (lf 69823216672815) (lf 15906726059) (lf 116559507521576)) (node (lf 3615787041520735256611) (lf 1044949476249747592) (lf 549504032302579762) (lf 14362894422))) (node (node (lf 1368199) (lf 1062946280693907620) (lf 696345) (lf 3260715)) (node (lf 29138736029715) (lf 12416622757) (lf 7315677221) (lf 15435874311)) (node (lf 414364153013288972) (lf 17114325151) (lf 1957999) (lf 15033794656)) (node (lf 99517413499043) (lf 1679437) (lf 8523833451) (lf 139651399532616))) (node (node (lf 1155085) (lf 11745452199) (lf 53332555767837) (lf 3195211)) (node (lf 117108525670547) (lf 106115288719541) (lf 130857454854310) (lf 13892780056)) (node (lf 1302679) (lf 680003) (lf 140203773485231) (lf 139650057355316)) (node (lf 96218610196643) (lf 647239) (lf 572022031244836926) (lf 131955623329876)))) (node (node (node (lf 1335431) (lf 128104447402149) (lf 132506252353681) (lf 3227907)) (node (lf 1695889) (lf 132503030849709) (lf 69825498701915) (lf 10200743943)) (node (lf 100615582834835) (lf 12752076954) (lf 62129453998121) (lf 126454307012636)) (node (lf 15101075613) (lf 56630687899719) (lf 8892402629997261095088) (lf 123158187999296))) (node (node (lf 13221601413) (lf 15772000427) (lf 14899929238) (lf 3227925)) (node (lf 1712273) (lf 3557187619) (lf 1843297) (lf 1105987)) (node (lf 1269787) (lf 12953575599) (lf 7584194667) (lf 131952670539816)) (node (lf 93469629776035) (lf 876623) (lf 974951) (lf 15436636262))) (node (node (lf 79791760533807327459983364) (lf 1062946280693858444) (lf 1794139) (lf 3326257)) (node (lf 29139004497941) (lf 279253416822489110) (lf 59380608024612) (lf 17046683655)) (node (lf 14832345243) (lf 1581121) (lf 69826438324327) (lf 100067638165556)) (node (lf 99517413499013) (lf 7315628109) (lf 8255152189) (lf 14362992726))) (node (node (lf 112711552868493) (lf 16040452263) (lf 6241820701) (lf 3342667)) (node (lf 117108525703317) (lf 106115288719513) (lf 1908841) (lf 126454038577176)) (node (lf 12819095707) (lf 1613893) (lf 9372026984762365821102) (lf 109963377180726)) (node (lf 127005338443943) (lf 1695943) (lf 140754603065566) (lf 131955757547606)))) (node (node (node (lf 873787397950718084) (lf 128105521160357) (lf 5704933395) (lf 3326211)) (node (lf 1695903) (lf 106114751766697) (lf 69825364418591) (lf 11274616839)) (node (lf 118209782161559) (lf 4094074909) (lf 128108608430249) (lf 98967321215016)) (node (lf 15101075601) (lf 8486430125394151096454) (lf 1007735) (lf 13422362691))) (node (node (lf 7231862348606289805445) (lf 1053937981860438178) (lf 712789) (lf 3326231)) (node (lf 3422724115) (lf 1482805) (lf 141302345490653) (lf 1105999)) (node (lf 14698127515) (lf 106115691372703) (lf 7584194637) (lf 12886310976)) (node (lf 3557072931) (lf 1679555) (lf 8523800663) (lf 17047249022))) (node (node (lf 110511187370117) (lf 4228243499) (lf 14832853147) (lf 3350935)) (node (lf 46731190509573) (lf 531458844581478422) (lf 1892455) (lf 11543969816)) (node (lf 14832345229) (lf 4362584112) (lf 110621361578709332567638062) (lf 109963242962996)) (node (lf 30239724216359) (lf 14832738501) (lf 8188035132) (lf 15436734566))) (node (node (lf 918820095555379332) (lf 35737416622121) (lf 123709890977949) (lf 3277149)) (node (lf 99516339626117) (lf 101716973658265) (lf 7047274537) (lf 11544002588)) (node (lf 14966841503) (lf 5704884293) (lf 62129856946225) (lf 117659958689846)) (node (lf 127005875364007) (lf 62128917192781) (lf 140203706269886) (lf 139653010145376)))) (node (node (node (lf 1409392645) (lf 8560118005452542083208) (lf 51132995510293) (lf 3326221)) (node (lf 3288473613) (lf 132504104607917) (lf 140202833862875) (lf 12080021511)) (node (lf 7895918115861830975622) (lf 35738356211743) (lf 7449976939) (lf 13087604776)) (node (lf 1008911880251703440) (lf 1044949476249747652) (lf 1007699) (lf 1695939))) (node (node (lf 319495) (lf 130303739125925) (lf 712729) (lf 3211559)) (node (lf 10403094675) (lf 32988906012692) (lf 1153045214564942032) (lf 14362001415)) (node (lf 981871590655615122) (lf 12819292335) (lf 131957302051020) (lf 1409103)) (node (lf 3557072901) (lf 1925327) (lf 7986667575) (lf 117661166649416))) (node (node (lf 110512261177481) (lf 7449600047) (lf 6510321755) (lf 3211591)) (node (lf 86321931657363) (lf 104465954168998) (lf 4353927054535982366758) (lf 10201096216)) (node (lf 4228112407) (lf 1153027620231119024) (lf 140203907735783) (lf 117659824472116)) (node (lf 56628540203047) (lf 15906480269) (lf 572024230805094494) (lf 17047347326))) (node (node (lf 385031) (lf 62126769446953) (lf 123709890863261) (lf 3342687)) (node (lf 6641530511650192507012) (lf 864792845495894168) (lf 7047274537) (lf 10469531676)) (node (lf 12953313433) (lf 112713432342661) (lf 508966138500743216) (lf 139650191573046)) (node (lf 8486322024707295297670) (lf 123709085556937) (lf 141303419248833) (lf 8486322024707295297670))))))
set_option maxRecDepth 524288 in
private def p2292763 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x128420484be93af04d418449d585420a3c04d49d384560c1a4e8c22d060d199e1d985550cce1a3434048a78226229a4e7c48d0855273621b84470dd5272e08d82e093930bbc17049c7862e175a4e2c045008e0b924e1c1b10489270608b842c937f026c4dec045008e0b724ddc55b0be126e62e085d2936f06ec36a49b581a60afa055c0ab006d26ce29285f0936304fc18449af866617d24d6c0d9129126ae19983069353125c24a8844934f074c0ed89a589da1f5a4d1c52d0b2126862a385f6933f10c4360499d888a110c3e041a783aa069a4cdc5e10a8e13b24ccc5c10b4d265e2a3858c932b0c5c4ab4993849e149c12249918b8214d42e946558caa021a313c6850c4d109e21384dc931f14b4127498d81a62472485c5ad1215262e22184470dd926261568826930f110c4c2c4370fd5260e22b8308930316c42d9877692ff0ab416849658a7a16424afc95f12c9233615b88cc87170dac1c5497d8d2a0624348497b8a26157c2c9497983762322244c141091125de18b80d9103925d6156882292e708bc1834971862e0afa4b7c1bb058125b618d830692d704442174969822e10ba44ac2e105be044c44a496783da0b7a4b2c5930b2a0f7429283c492c7151c2f048ff8b5a23fa41ec54710790cde19b8335013525861f7893c92bf0dac1b6839e90cb0a8c432495d86920d2c04d495b87e60fb42c9448b91720af2242c48b077212124acc59b057d255e2e085d692ab0404246842e92a714a411b4951838608b4122494f845a06ba4a6c1ef0ac2139a4a5c2a700be08824a4c8b9057d251e2e085e2928b061445b46098d161824001465b8d12196a4a1c31b05a1250618b85d8927f0184110461b8d12186a49ec55f09c921ae176886a825702a4014812b00c924ee44883549273192c143493788d6175a49ac2f3059124ce18987948cdf19bc1d949318b521fa2497c0cf057d24b629285929257074c1724929855a0b52493c16502d20c22492c313057921b617182e104da21b2491c5a90ecd248618d82e4923f01841d2461187261392082c1050206184248ec1bb103124261b989089237041c2df82d2860b04cc1824919831621ca48bc38f09b9204614e828d01350a161428811010d188e3118086922b130426c4913818a0afa488c0cf0581243e0f882de921b0464171490b8b661dfa334c6690765242626084cc920f045c218490583a60812481c11705c1240618d82de91ff16bc3fd48fd822e0bc417048fb81a60b0247cc127043123de28c85948cef07a416f466b8cee184e1d986130cd523d626088f383a61372478c075049d23be2ce84ce9063060441848ed822e0b8a413c5bd104d23ae01e803f05a923a62db85c11149239e267859d0ba9239606982c291c70cb418448e1817e115c09f46558c4e1a1432a48df8a6a175246ec0ad013518b600180dd0c121a2c31648db822a10ba46cc3330be1235e24e842a91ab0c841a948d38526026a468c05707020e92467c55f03e2139a332c2a9052a026a132c0ad04ca026a305c60b0cca0eca466c41b0b55232e08b88809193130426748c78732145c1ca48c5861211642fb48c38b821752460c51f0a4213322f3c17108b212b22f2c5e70b2e179245fc59b0b42178a45ec18703121e3a45dc52d049522e62d085d6916f22b404d88b582660d0418448ad845622b243fc2f310fd22ce1c98432916304d406148af8cce0eca456c33f060d20561a28814915712842f948a9845a0c32453c34105c121ce1978872914b12442f1488f86120c340b4888e91470a2c04d48a186860b8244fc22b113b0d14183489b83da0cfc16e433d86760cf404d4899844206a41114897865a0b8244ac1ed0135224e116824691230c6c184488f84d2026a446c52d0b1d222e19085e0911312fc0b58198910f072414d8222910b0d2c170488383e2087a440c3930861138e27185f690ff0a5c0e4822290fb07a4171487b83d2086243cc3390be121de26084f309a121d600b836b06da0e921efc245048e0f7c03b48738662026a435c1ed10d521c60f482dc90df098c436c169013521ae19a82dc90d30a440f6822090cf0fb41f783a690cb0a4404d486386660c22430c3150bb1217e1c984ea90bb146414d821c90b70a5c0e482f30431216642c829705361e4a42cc737054a1d2a42bc751109a1e2a42ac0e30259214e17b82f90ea11e8e3d1801690a310241d3484f8d7a1f2c04d480b8f321acc40546478d0a191a426c0f50259212e17a82f70e3521261528592908f05c409f4845810e0ecc311868d0ccd210e0ed84ff040921060b680c1023920fe2a5857a907b12342ef483b83e213aa41cc1db09b520de21f87be906b11bc2eb48338362088a418c193013520be0998308905b16f426d85a505a918ae3318619810e1864315482b835a07fa414c183032e026a413c1db05a120960d882bc900f16f4403482383760af2410c06d049d207e179835e8c23000c043860d0d1a188a307c0030c22183a40ec2ad057d206e219810105a5206615682c0902f000c1d9860f0d1219a240ac3470135204e043828710231884345864a901f0c0c125480d831a05f404d480b838a073400b48098a2a07c4110480783b6136c2d282d0900b201421d84490f7d20163f5843d0f81200e3f0843b0fc520063bb843b0ef11ffe28084f30ff1) (q (ReplayFast.packedGroup 6 0xbac1714235846a06ba54bc2b3056a183254ac10705ad2596150840712c92a4e250842a9523174c2e185c50cdd2a3e0ed8208951b1704545c3210b72178a2dbc5b70922177a544c26f03f12a1e23085d6950b04644404a8384fe0d62290c5210b4d2a061c9893c94d7298c5354a7f85fe0b2253ec0f701ca1a7253dc25d04aa081253cc2550ccd29de26184cc94eb156c2f74a73840a074c16f4a718cd213143074a6f8d261bfc4224a6d88ca255a527c281149d29ae533884514d30c941aa4a6784ee0c8c1a9407f8cde193c30b803b007e01e403f82890411299636787b51089298e13e83588cd711343de44738cd611ca530c33905c1297e23685370ba529761f283eb0af129362628a4c94b70ce44554a5986360d52082c2d1020a0b4a52bc07507c12956173833905bd1e0e3e5878294a71f6c00a800b0026005a528c5b30e9d293e19483270c4529360da84ce94970abc15881b90c1e28da515c57f14560fec311401d840a00741044a4981ca03dc3704a47809a081a2bec3e507d615f2522c31b13cd19e633c849894870fac1f485de93cb0d9c4f24a2b8afe15ec1fb8a2a947f1c9451f4a41839e0b2251fc00b002a004c3424a3d83a627ca51dc54b0b6a177a297c52f0986133a51cc5490a5e15ea3c1c00b0f05287e3c48a1e942b002c50a4a3786460c9430a4a35898213dc2674a218eb62882519c5250ad928c63b980150016004c35e4a2f84da07ea2b7c4e509d609bc2b74a2d86e61342515c5490c5122962db88a493cf16d44f34a298b7a076c513c4f709821372512c48f09262112511c04d0a1e082a50cc00b1431288600a801300161ab250fc0150026002c359467f8c7219fa50ec3f71089286e1c6842c9433004c00a867c942f09fc1ab4a15802a004c3454783802a1e0a082c1d703aa0412509c56509c905162358144942314243954a0f80da0912506c27b0a622112505c5650a5526fe14c828b137d282611681c303d206ba503c03513d928164b9801294071f4c22586e6930f261c3e94a018f7611243e949ff884602fc18449fd8dc210fc34a49fb88961fda4fcc70108961b824fbc7f708761fc24c3c43b0f9d231e3b7844d0db522be379844d0f8d20de45788370dc522be21e844d0dd520ae41586ed089a1f02415c44b08921b8a3dbc343061d0906120823f006d1ece09b88e28f5f0abc158860e860b04cc1a0830a853b0d0c183428d851a0a741824625891e124433786130c4a185c26285a68f5714d4397410d821a04e4061430590e60c1404d47a78bb2175423184710b8619a23d1c1bb0de91e7e15682d28f3b04f41e047998f9608b4117800b0f07004c34e4755845608b41e2809a8e7700bc03b471f8c1e14e433441d18496091429d801500160742366c789045e002c3c4822d045e004c35940178d9a005a380c6c50ea91b8634886e08d7b1a9439d46b38d521c7a356c6a10e011a7635e87a28d2b1b04356468d8d921a32345c6950d151a2636886888d0b1a64342467d8d3a19f233ac6b30ce91db61f788c68ce31adc33846578072195a1b6c04906d90d8635783608ce7011c415439987de0e621cac3ef07290e5e1f78396878b1ae4339439187ce0d941c84015802a0f12005c00b0789004e00983c4802f1ecc00b47558f56005a370c6e1002d1cee3b680168e3f1e0c00b47018eaa005a356c7a7002d1a363d780168d171c0400b46898f6e005a342c71f002d19f639d80168ceb1e6400b46738f3e005a338c79d002d195e356801687830f0400b436d86da005a1b0c361002d0ede1db801686d70dac00b46178cae185a329c6570ca5193e32b864e8c8b195c32246398cae18e231bc6570c6d18c632b86308c3f195c30f43b38cfa0eca043c67d010d000e33e80028c3b19f430e466d8d0a19c220cc6890831190634486408c5f1a2431746618d121982314c68d115d1836346860c8c431a2c31044198ce61062312c67508310ece33683b2810f18a404346218c42021a30ac625010d000e30a80028c2f185c001489585e222524afc95b12bd041601e81048ccf0fac333494b8a32252a464c4f31191231e1b688c690d30bb443441e5807e07920f0c03f03c1078e01f81e288330d9c20c455787d6155a2aac3eb0aa9126e1f4849a89330fa424c437b86c60dea027c03b009d0e46020839087fb0f941fe410b807a042a4a6c5151299254e1a185f684cb0fcc13240638086018a032c04300c910461f6841088270fb4209411f808a047a08ec0450239048602281209057099c41541fd808e07f20fdc04703f515b61f9856c83f3011c0fc41ff808e07fa401c987100512b61f884ac870b0dac1c2438786d60e1a1c4c36b071115ae1f9856a8adf0fcc2b7457187e615c2255c3f109550e661b68398872b0db41ca457387e615ca1cbc36d072d238613589528257010c095415382a623822f3c3f10bcd2106022884093eb152c4f9c4c109b527c62cb85d693df0c5c48fc46f12ad19561c9891e8c4f189c043432b8bc215ec13c832a882f105c2d3432b8bbe15ec0b182810caa0caa4f6c53f049d1836306800293d712344a349e980a608624f3c54b0bc127961b485a693c715e42bf8549050221124f0c4650ba521be28684ce815b02b443749df8b4a133a4eec11905c1138e27182e493b7133c2d282c0935b0c5c23789ac93b3) (ReplayFast.packedGroup 6 0x2f5c50b8bce95c70c6c5e98bd5101a0cfc5718bd90efe1e545e187fa97ab2f4c0b4831b17aa061404d833f17ba2b8c5a787630f222f7e18988c297ab2f4c5ea8bdd8ffa2f6e3ca8b290ecd2f565e98bd517b32d3c5ebca170f212f562e087d90fea1d9436587b10f262b3c3784bd38e5e2cfc3964bd1979e1e42571c7fd0eca2b8c3c94bcf89f61d42571c7f915c61df25e6c72f0e622d3c3964bcb8eca09fc38b4bc9845a0c1c186816f0486003c45489d5178a07425e3c72b04fe1fd21a6c31306a5090e116800f115201d4036801510e62054186816f116e0d341348271048614aa5e2c22d001e070c507830d04d205bc04d4bc384fe210a0e8c24b0a7a07425e0c263178113c627884f70a0a1fe2278c72f09e21cb25e0c28d06992efe29a84d4977b03543d748a9826e22a259ec50d009a288c1038b3d09aa293413c83751777183431f81e497730cbc1854bb38d4a1dcc0c5887317652ede1e8842297671dcc352817b0cca2bcc5d98734976b164c1ea858c976708ac1858137029a092c29e853b14612ec6038824e975f110c3ba4bad8bc6097c2ef4bab8b521d3a5d4c0870d0d08ce1978233060d2e9e36d84470ee92e961158244974704dc1844ba188ba26e2568c31315a12e7e2d082bc973b14e45cdc4690bb12e662e08b231186175c29c845f10892b3e18982c3057a2b3c5b74b97837206cc3074b95917e209a5b6c1c3129d2d5e09b8158968708bc29d85590a55279609b845a8c4b27943124a078706281a54fc365153d15161f783f309d115062a083bb0a8918961f486248657290c1954abb85062aea4f1ca5d13c518861a8862095eb0c441ac4a07805e281a55bc36316d92a561f58ab687f70f941fd45bf8b7e2a524d4c3e9135128961f48a24953f0fa454f497985da2d5a27dc4fb12f118261b1860894cb1f745324a6f8e0a29ba436cb5f10d92a1e29e8af493d317145434145862a0512484c29913d113d627a890896672ccc4334afb8bf62d0a53ec51315f503ee07d8a7c949303b45244a198e822862086c0e30219138602384e08e770f6c39d476d80921db21ccc04907310e5e024839697131f7c0058b88972706b40fd4a2d898213d45164b91845e0c325c7c52d0bb12e3623a847b00292e2e1ba81bf09a12e263ef801500261a225c3c4c109ea133a5c2c06b000e00d411f830907c2053c09f4b83865a0b7a4f4c1cb13d12e062968aae96ff07c442fc51710bd2a7e248848f153d2df607c80e70d590e56024839496f70cdc4e5809a96f307b419f82de96ef0d7c1488af296eb07ac2734b73823210ca5b8c13502b1245e27a84c1122d2dbe5918ada96db0dc41ba881682e70b8c0b982de96d71b645b4c3130db92d9e2e085de96cb16342c983d5015e10425b1c3430be12d86015821896bf011402382e296bb0a640298b5b8396088a410c29910412d660f882e2823f030408f4b57865a0b7c0f68af296ab152c29a84f10af52d4e1c98611107a10aa5a8c5b50646154c2f04b4f8b82279a5a6c53511852d2e18d85e287170f641c54b498c9e19ba139c27315e52d1e30c85330a7219ba5a2c32d06bd2d0e19d8b418ac617c259fc535167b130427884ce967716d44fa4b398a6a278259bc3f307e217ba59ac5250ae52cce1da83ed07de2cb41cf4b3180c2088a02fc05f0445047e0b6811e938f170423589c6965f07d417144e189c20e5a596c02b071510d6393872b086a1ca2595c5c1126d28563838a1496530c4c593c27f06a523760b288dc84d309a413681ae964b06ec15880c705812c8e2e185330ba92c860d6821894e3130c5384b1f821e215258ec5350bb12c6e4a481b7037e032438f4b1988d60c5c58bc0cf12912b762318adc8cb30c5c16182bd019203542d082af1172183c2ea846308e22b22304c6090cb20dea58ac46b16212c4e18b88c296230c5c2454b0f8ad20cec2f84b0d83760b0a441c2f111052c2e1c98a929613059c0964b0783e20bc416f4b058b4a208a57ec1b7037e1ebc57e4b0381920afa580c2bd0b4a134257fc1b70c1d2bf615f80c90c192bce0c58af295f715643084af9854a0bcc10d4af78ab2139a57ac29b11e12bce0bd809a911717044454af186720d7c565826495df2b542ea4aed894217e42f7492f855a24ba442c1131109283615682bc8c970a6c2c64621863a0c7c310864b141a117c2348abb050d2836310864b0bae17642e28a0d050d2bae0db82bc95d30a0c506c53714192b9e0ba811c95cb14d42bd4ae383b60c842dc897e95af0ab456b835295c303bc2114adf88be2b762e285d695b7175c2ea83cf15b3117c3344ad785a2080c15e4ad58b3a1332569c0cf05852b4616182bd159f03443d74acd93be0af24bcc53512f12b2e0b382e095672acc2664ac98a6619a2563c0af07412b160dd84d4958706ec1024ac183620b0a55fc0c505852af6191832510892ae62988ab8957709ec50688451573170c2ea4ab78a9a15244224ab589e216d42a5891493eb13c44fa4ab38b3a174a558c0230c592abe1b784cc955b07d41724aab86220d52554c3750f5d2876080842c87f70fec50e4a35837628d2553c31f06a92a8e1338aa2954b06fc1604aa18b722a82551c1ad046d234e15388d295430ab419082d2953f0e443308668953b06ec268462b89b613640ec862b07212a6e2d085e09533))) (q (ReplayFast.packedGroup 6 0xfcc4d7410383b616f435a85c10ba60f2c1a686e7083a182415a810305a924661f883f312a61f7c4778789168a0b9c176875b146a1c92477c5c109de13042ea88a90f96133420e85d28ad714643dd84f511de230a2a1c7db0fae14b41f883f30a86254c3ef85c10ae2144c2c487bb0ba624642b5878892330fcc1f889530fbe170429685d308ba0fb448284bf0fa515c61f983ef09c9150e3b987d70fb614b41df83b50a8608ec2b887250a2a0fcc1f6859312c21f7c2e0854503a6174c48c83210f1217fc505c34d1405246646183bd077e0ed448c87d30bfe1e2418a8a15059e04041f783f1085a06243e781070dcd270e3e5844512a32ccc3dd49198b8216cc4f087cb12fe228a482c9e10baa23be3e588a98626228e2d4875a8ae30efc1da85430fb608b43b987d70a5a026410081f90a8a16242b8885b966e1f7a2b8c7d70fb6151428987bb0a1216cc3cd85c10baa174c2b5878906420c4c2f089470eb611442d487cb06e611b453b84cd0cce09745f8456b869a14ae22686e6869b0ef41df83b5032a061c3e9846b142904ae57c893510b614640954305831621cc5bb427382e62de404d426387f215e2130c1050b56003c1168bfe8487142439741fd801e08b4121826303fa0c141398a7b04c109ce4ea853d04950986121822d03fa0c14451829d04c60eec007856b04e609840e3824504ea0d5c295426184c22f4c5ec852d049609d41a6852b8f221e545a78792869b2f141a6426183622f6c1228261180a2f5a139c32d04e507f613183bb001e08b412181fd051a26ac125853d0ad62464139c22d0486003c1468245035209ca0fec263001e090c0fe89d1015a08b44a8824b0a7a2cfc397426193aa2f320fecbdd03fa098c11682430496091429e81b1038e1e4c477876483fb080411682430a56071c12281af04c207f2295c00f045a090c2958bd7040209fc5f083068a572f4413f8bc11559098e00788a9045a090c00a89d1061a0c6c0998905049a092c29581b1038e09d414689d504c6270c5058571053a30245f98bd098131fe4421877c97e72ca4556c76310861d3a505c905045a0c340998aad1415270e116800f061a04cc12189050496275412681c7114627443978b3f17f61c5a482c243045a0c3409988a3120a270c5f9871a938708b400789c317ff071c4e8824318112fbe22386dc97af06c4122828d03761d424e1c9c3120a2fcc3a88bfb17a1270e48288a9002a14ec5f98792920b22a400a853b0a5a090c116830d0266228c4e8834f17fe1cbc4e1850917ae071c12281af04ea24125ebc00f045a0c6c3b28bef17f6176c5eb49c3801e2744116824313852ffe00788a9002a14ec121822d061a04cc45189d117fe2cfc5fd8717038e30260568244980f03b41644b3f8e5a301c0d88b3e980f0c6c11681af04d207f414e8bcc980b300c5948b4f0ecd300e0dd8762978b0d3c5e28b290ec5270e05689c298032b0c3f44bff93a20c6c50b42d78a0a06f41bc8bbe859f0b5c2cd82ce97f72fec0dd8aad17f62ffc60088ef862628343be83130a6a23bc2ea4c0197e604145fe4bff856e2f225fec8cd0f152fee5f98be9155a090c38d8719055a0c4c116830706362094122827506a52fe61898a6c955b08b40fa81af038e04142d5412583ea2ab409282de97ef14243934bf5919a1d825f9c00f15e60cbc4e8498d8ef226343764bc194f62ca2505c22d0486092c00788a9002a27445058bc091df141429a88ee97e316942cc82d097cf25542f14ae383a606ba561c4430fed29ee18d89d0820b003c454822d04862b8c5f48be70b522f740e889d1158606bc0d8824b0a5a142418d84d7020a1d943d88bef0b8216b45e189470bc229ec5f18ac508a2130c1e5866697df1d9418d87fd12320a743c98bef0ef90416116824315c62fa45f385a917ba274456181af0362092c2968509063605040828bf10ece26ac5f94bf186362fc45f9ca170ea12fc62d685c10eb21d4c18d834f1372230c18c89470bc219442288549177e0f2c3094105801e08b41218ae317d22f9c5ee89d1049614b4284831b0836050408285c10b5a2f7c4dc8947148617842a4891908a2092c2968781158a0f2c2588472820b2b8c5f4824317ce003c11689d1158606bc0d88bdd049614b4284831b083606840a0891917e20a7440a809d16521a9c3c387810ed216cc15688190f3e2b140598023020a18b25f8cb290f292f764e8800f01590d361a687649587274418d8ae317d2090c5f385a9001e08b40e981a9048a09d41468ac317b92fbe18985b315ad2b0e2848ac297db0b0c40c8beb86261da2121c24313a12fa60f58b6c97cf003c11685a90e2e2f9c2d487170d2e22a4116872308360684125824503a214b40d8872f0a022fa43988bdf0e362f0c5f184d50a5e16941e582c10046063c0c3872b0daa117c0638ab70c112fa64d5829d17a92f9e13a828d0e360c4c1838be586360d4a571cae313a1228e00789510532228a5f1c24b048a14b40d884ce97c30c6c5f08717069a1c6a5f0c31b03762f761ab875097b71cbc0dd876497b32f4c5ebcbd711921fe25ebcbc50ec62ca43c84bc5969e2f6a5e1c8ef0ba52b8e00788a9045a090c2d480ad178a092c12281d10a5a06c448c831b15c60d0c5e1871717ab1c6c5e7871897872f0c3b287930efa2f3e1898a0c9787) (q (ReplayFast.packedGroup 6 0x12f407e82c501ca03dc3aa807681fb12f417586e705d21c9427780070fb61ae404c8097011e03f416d857105b20c1c4e8875500e2093c13a862503a6134c0fd462587de0fc4172842b023d0b6616c8303035e093403883c48ae31ae404b808f06120c3418d875500e2093c13a835685b704d416d89d681fb073c0e383c5026a03f418642db85b6030a07ec0070fb60fb41f980fc897b001c3ed83ed07e603a416481cf038e0f1409a830d01fb08e411e8591097a0562074c6b9012e023c07280f70eaa0f140e380778c4a0932032c7db000e023c1da88ef0e4a146417487bb0ae21d040e482c9120a11143e580f501fa03a40328077078a08640d68248920b072404780ed01ca03dc03283c51642091a11dc5ad047617e43ef48ef871617542eb85a90f9611843e9838b0bae216c3ef83cf0f361ad41f1853314d5225e13a835890b7001c3ed83ed07e20fcc2fc85910bea206e13a8be48ca716a422187ca8c77076c167457185361d0203fc0070fb60fb41f9878900fe1c9428c82a50b2217fc500456b83962ec22a1c79b0d6a0f8c5b787af057d0e8e22f84c10b5e1e6c35a83e317160e8c5b78b230baa1ebc15e85a7036e02e438f43a38ba20aec5c34103839224d203fc789000e1f6c1f683f3020601fc3e94103895e0e8c0818a0289a70824289804d0f75040e3c481030ee60ef404b843b0f9e11940808111059e0c6c0c389b088cb0fbc1f884328747040c3b981d303b61f5c1f783f309d90dd61f783f11035040e3c481030427084c373434d838e073c1e2421387de0fc421f82128207001c3ed83ed07e6040c03fc5ff00fd0846177812b822e225a081c3ef07e204aa03fc5430b21001e003807f0f121f6c1088589020614b41a687d709a623bc3ef434d8a261eec59b87df118622a422287ca847716b442d407f8fb614b400382110b120e8c03f89610fbd01fe10887db0a5a16242e088c30ba6117411d87cb08ca1f4c235845f04221f6c28987bb0a5a001c2778a4d069e1e6c1f18571099e1354261837506e201fc337865306322c941a686e688cb0fb41f884be84770ef41df83b513c211bc11d87d287471f5c51a875b12c21f7c2e083a30ba61f4c232821487470fb41f885c10ba6117425f4211800e14b43ed83a30ad617ec2ff87df04221f4c2e089e10f9623242b8c1bb114515ae1f683f30b26150e14f87408747001c081852d0fb60fbc1d187df09a624f43eb44d38f1216bc26985a107161dcc18381db1285134e48287d307bf17e459b43a38f1214b42e085d506261d6c2d489c2842315c43eb41dd887e261c0ca86e6825727044c340278376081a003c7db0e82040c00380270e4a08443b985430fae13cc2d784c10a5a1e6c1f188c90baa16842e285c3099a176401283cb0c1619a431d812b038207744a18306825700943cd86b5036e207430780b312da1e7a013c7db02061c943a083bd000e150c3eb829b0a5a0efc1da88c90362091401383df0f1204ac3ad8317142a01c41d143df8fb60a6c1f983ed135e164a013c1030e4a1f6c3a0829b03620914003808f0b12087401383df07470c3409a81af078908462a187d7053614b410885890716175446481b104360bb4174878906261d6a1c5c3f107e617044a987de84230a6c1f683f30b260e8c28c85d5011e05443ad81c905d20b2410c802900ca03b41ef415186261e241768b44800f1f6c3a08725053614b41f683f3000e164c28a87d707161d6c10881508747170442d421187e60fb448c859282a30a6c1f983ed0b2614543eb821102a2074c1f8877312fe0c6c2fa87df0ad60d7c3c4438b85360fcc1f685930a321eec28a87d709ea08562d487ca842710ac3e740078e4a1f6c3a081030426001c3ad42138e4a134c0a8c5af0b660852003c589053607241de8097011e09140a883df000e04fc1864151839214b41f783ed0b5201c43e5838b061a04d40a883c5059207ac10987d70746256e27a87ba8c4b054418644d383a61f6c3a083bd0e4a0a6c081852d077e0ed44ad87df11860c4c18b8789142a189426987728c4b07c419687d706161304279814d17c5134e29687db077a1d044ad87df11860c4c3c485ff0fa60ed41df8317142a1624392829b02060ab44bf82d506360c9c18581350c4a130c50583ef07da232426784d30fae141c1b78be90f760e8c02c83c48c4b0ed41de83bf0fb61d0429688c3062e2854081830b026a0ab42e085d308d2119422f872505361e6c35a8a0b11920b043eb866701662fa42ef83c500321892505c1b1029a09124adc79b0d6a0f8c1f883f30bf617e43c487d3062617542ec8b230b42171423482bd057e19bc0db81bf12a6185c3b9895181660b5210ac7d703e21dca108c2150422256a474c31b11d1151618d85f68a8714542a2410382061d0211dc18f1429040e2a187db0a5a08ec081895b12a217ec2ff87df0b82282c2e94951898214b43c48951115213cc2d4875b099a17642ea8aad86de11742d082bf14f7031421149518f9614b427a895082071f6c2a1852d0b12040c3c488ef10b526be3ed83f107e614643dd84f50f9622a446187df14b217d2081c52d047e08ec2c484d712321dcc33983bd077e0ed44b087df02061464095875b11860c5c50a818f1401040e39289610fbe13bc26084d70a3a0e6c46484cd149a06f4081496187e2) (ReplayFast.packedGroup 6 0x1d6c1898b2911aa03943ef402b8e82023c10080070aea02641f982ab0f120f1401583bd077e0ed41a68375062a285411d830c87e7026410084d30a86018c01588630fbe001c3b985b307de0fcc06689a48a8700ac186452b81ee01c40ac44d389a6001c3c485350a561d6c189838b0ba914ae1c58007040215d404c808f0a6a134c3c482ab0baa0f1401583bd077e0ed418a8a150e820c341a6823a89a700ac47143c5816200ac003850d0f361ad41f183bd077e0ed41ba83c5062e0c4c50a878910c61f7c2e0853503762b1452685d3099e14bc1e585a50582063c01187d30c1e2b621f6c8910f3d0f161e2875b01620854003850d0f361ad41f18535149a0b5c2e986170b3a2a441bb84cc878b1d6c1ba8007016214343cd86b507c6174452685a90f96118423682d70c1e19a420e8a7686eb001c29a80070056230c3ef830910c60c6c593878881fb14dc23885d88057001c29a802b01fa1d6c04b83bd027e02c41da83bf142a0dd418a87890b520ec43e587df08de26e21d8c3f107e60ccc2fb4375800e143429a8a4d0f361ad41f18aef11ce1e9c012860e81fb025c1de813f01620ed41df8a15000e1e6c35a83e307e20fcc18b8ab915ba03f43ef89530ee60ab415e8b970f4e14dc33440fd969a001a015c0fd0eb6001c015878905b309fc109c31306b1081629a8bde8057061c01540fd805603f40c38135000e08042ba8099011e0aac3a0834d04760c1a07ec3bf076a0c0c003802b026a15d429f8187000e08042ba8099011e0aac109402b800e1434373879b0d6a0f8c07e875b06ea08140d882d90fbe16b44dc8b25177e277c52689db07960344069860d0c122cf45118a4f00550dd629a8006840b1b9c003850d01fa1d6c16c87df0b8216b42ba86b507de0ef41df83b507e61d045ef88c30f120c5c50a813506ea0b2c196832b13a2152c1e287d700e213b40e981bb040a09d44f643758dce2104232843f0f9d0b661f883f312a61dcc2d982ad0a8a00aa07ec0fd077a025c16c813f018216a43e58465086e1f3a16cc2d9060e1ae404b808f13ae0dd41d880f70eaa1d021d8c201000e0fbc04c83f107e60b24173877300c617dc27685b30fbe03343eb437581320efc1ba42d9860e001c1de8099077e0ed43c482db142a275c16c837583560d3411b42db862a2a0a16cc007011e08042ba809905560ef404b813f0e8208ee00385750d72025c04783bf076a1d5403889ec81fb0c6c07e8789142e001a109c741069a091a07ec31b0dce001c1f783f3065a0ccc3b988410fbe17044f387d708ca13b43e781d30b7d03360ed89f481032ef41614065819a0afa031c1ad03f100ae1ba891b0f9d001e3a080810dce001c3ed83ed07e601942c783ef011e0a6c22687bb10ce0e7c015806281030fcc1f680070fb601942c5858f010217fc3c48275077a0efc1da8359062a062450a40e587e20fcc2a240db821e0b8a040c3ef07e210ac4c3407f809e186c30a40658e8201fc032875b06261f6c3cd83e3010203f4257823b10b61f7c5ef83cf01ca084c0df82c301b6035416c421386260ef41df83b515ba28540c4821281cb0c4c42d87df17be0f3c2e080e50ee61f6c44b84ef000e1e6c35c86b507de0ef404b808f077e0fc41da82db057e0b0c2d282af05621ebc0d880030d06190c26983b115ba114450a8bad0bbe06ec2aa872503c2091c127851909ba01c43dd838f0eaa2dcc3e744d38f360f8c56442db8626216c3ef8bdf079e1e6c35a83e305b61f2c06684610a6619a43d78aeb0c1d0b6e189885b0fbe2f7c2e0845d095e13bc16d845309a60ae426385a689a7031425ec2bd0b4a0f7e26883a386de108a16dc3cf06261e6c35a83e305b60af43d78ac885b7106c1e7879b0d6a0f8c2998473019206dc40b42d98a6611ca07ec07f00ca1d6c0408313000e1ae41de8097011e0efc1da87d308d6285407e85a1057a06c41ac8275048e093c038875514b2275a07ec07f09de01943ad87db0fa6020418980fd0e4a145428c87d70f7613045c583a30a8503f603f80650eb60c4c3ed87d30f361ad41f180fd0fae2dbc0dd82bd058621dc162c0230f5d03f627787d30f361ad41f185130f762dbc0dd8b0517161ebc15e4081862627c418983f107e625242ec85d712ae22e42e285c307161f7c15e87730a8a00843cd86b507c625fc3cf81a301661c7a032c07f0fb6194c3e980650ee60b643a080fd058a020216cc3f107e60c6c19087df0bf217d2162c5c105b103f61df83bd076a01fc32987d300ca1dcc07280fd142a17441a787db11521f2c16285150a32256c3eb42c5897a062417f408180fe194c3e980650ee603f42e982c50a720202162c6530fa60efc1de83b500fe1f6c11d80650ee603f450a84bd058a251c16c42c58ee60b1439282db0f9e125416c42db87de0fc41f9842d0202269c16742c58a320bdc29587ba81031f4c3ed823b000e1e6c1f183ed07e60b14040807b06ae09d42c885f90fbe178c2f081610a3e29e4167860b03b624e2162c7d3077e0ef41da8a15097a0b141ab42d987be1f7a162c7db0fa608ec003879b0d6a0f8c1f683f304ea16442fc87df0bc6178428f8255108a184c13e867b0e4a126428c82f7084a20da07ec31501cb216c3ef807786420d52032c6530fa601fc00386b9077a025c04783bf076a019418a8741142a)))) (q (q (ReplayFast.packedGroup 6 0x23760c8817f0135192e28a864a9043129c2f7441181de20842088481176d235600986e091a70c7413d83529147061404d487385e221ca447c117094210ba439cb5f08ca0fca02ec05d01351f4e1788b588507015409680ad00620862090c51f14f1034e25385f28057048414185af0b6600ac2fe80d31056296c3bd40d381a60a0c015812110e61f4a42fc3170df51f4e3e9898080570a0c069890b005623fa3aac3390be50a0e2cd828310be16bc447885f0b5e16cc3bd812111fe20ac25080d308561d5421783970236228c2fc85190812151425f88cf88ea257a451c85f0b5e0a0c37387f8911f26d43f2485f90be242c14181210b2e16cc4c088df0fb61df2335c4470cd5217e42f80d303e20a0c090859b111e233c2af86e71145233e069885f050607c444781210b362bb446788a3857e033c4518710919f0a0c373488f8b62034c2cb888e916f237c3f748a989da1db4273415188ea054242fc5ad0b621fc406981f10246217c4574283850616bc1ba4283850616cc5f542838242034c2d6812312660a0c11d88a38eaa128445185f706920e2a451c56907152196189878a87bf20bc04d4121824216bc06983df0b661dec432860b85da182c0238b82905716bc2d887ec82430f7c2d9812110561de2090c5b307be04840698b1910561bec448c6a511221cd414b81cb00e20914115857091231cd41998be913ae1af2415c02b01a51f4e0f883f986720bb416f402b83e200aa1efc12101a616bc2d885b307be1e443c6876903e22dfc3c286b90f1e141c2d987690f26181c29a83f90af2151c5b143df8b5e165c3e986c70fe61eb43ea83de8fa716cc2cb882b0ef21a8c3b5877107bf0f7c06880c706261f4a415c89101a6048c5bf882a912b237c3fa4891862616c409080d30b2e26040f8888f91be1fbc35cc5150d711f5e28a88ce885314542af84e90b3210a44a942838b6216bc141461b8a02141c3e2459986860b92141c9810fda07c41a1828306110f7e1898958833f05640b380a7033d0a0e08f82e48243034c48588ff03e200ac2d687f70b5a1e5418987dd0f6a1b3c2cb859b0fad034e2d680d302421cc42d885b30e521c6419c82830bfa22aa141c12108961caa0a8c47b0c36002c009836d0855048606982830242054419c833b0b661a941df415181a60a0c09085fd115616c40a880cf031e1c2a090c2830b5a166c0dd812107be11f44888712824316b409043df8a1206ec2cd82c10b3203141ef48738bfa21ca43cc0cf12e121ce19988aa90db002c00980150d29219e009800b002a1c02432c7f30eb72c6438742838eb616cc2d780d308961fcc3bc8a1110220a0c3fa485b97661df2418c5b1130220443f74829823a002a40ac013002a0daa408c5fb0abe21e2406c013002a002c34647898aca21e21a6c50d050716641a6411d89020a0a069c0d30f1216c440687290b5e1cb408e87db0e5d0476406811d0e3520362d885af01a61e2422687cf0f221e3458587848fbf0e5c3edc55f15d907062af85130b15034e0e0844b0fc6034c0a8872a8383165c2cd81c10e361c8c38e86970e560c4c3ebc2bf01a2031c3e9cacf15fe2dba0e0c5990b3616bc3e78791037614240a880c5057a1344267836f0a6a1e4c0e084228f9f166c18988228f97144c54047bb8702108a3cdc0150ce91e262d687310ee716b42cd893310451d6e2d689fa824304843f44755808a01242184741872e10aa392caf110f11c1e06286b586de1ad2373c59711bd1ae62af84e68d6b1174211466583761c52329cae708550c162cb8936800f001c1824273800e09ca130c00704c107f600381fc8c87001c5fd463d800e21920e8c00703a118960038bc88c37001c5c64105800e041230bc00711b9182e00389788b7f001c5bd4571800e2bca2a2c00711a5002e003800a8027001c0094543800e281229bc0071021134e00389be851b001c1464015800e005219bc007066d02b600380ac88cb001c4ae4439800e205219ec00706790fce003889487e3001c4ea43ef800e21b21f6c00712890f8e0038664878b001c41843bf800e20a21dec007111d0ed600388b68763001c439409b800e026a1c5c00710190dd61898790869b06ec29a84ce85570c4c39b428381f20e0c211423b862e0c4c37e4215836e1c7a0eec2750445070618b86fd0e6e11e42408b43143d05462cd896e824306ec2cd88fa823b165c18988de81cb0a0c1ac409790820c22015c2ed1705001e00387df012e0ec43c44007800e15d42ed802b0c02025c3c4853501ca1d6c4618317031e1c1a072c0970f12001c2ba85db005618040ca86e7088e0852015c02b000e03943e985c11671039604b8789031e00ac383846f1322001a015c7cb1146001c2e080970f1200ac072877311be054414b874081cb001c29a80e50f9e16b42e080970f12175418b8707030e0b2c1f783f10866040442083ec81cb109404b81dd0f11000e001863d0381025e04b80e50ee6001c29a879b0d6a0f8c28085d50b3a171426683550bb20f2c18f80e995760d6204bc0070aea0efc1da853f0056025c18983150eb61d0438381c911521f2c07482c905d20bdc3738121023a119421c87ce82430fbc04b83f1026a030c2158120805700ac39240e58716237c00340998a6e2e6a047c5370bb100ae00384d30ee60fcc3c4827f0056) (q (ReplayFast.packedGroup 6 0x110c3f2412b82561c141758a0b144d1c160958a27022e04ac2148b2b0dea10c402483ed0e2904ae09582eb141616a4401412b8ee604aa373c7c90d761e84418412b887606e4095870f0e16045c218839308921c0a0fec4430e1104ae09581fd0ebd04ae09589810dce1f82095c117132e04ac1898bf912ae1174382842308620dbc02483ed0cca1424451cb0509a11c160c28179109d07f645a811713da10c40958049114506e60dc878f0e0a1cac0fe876105d603b407a870d0fc610dc3f5811705c2215e18d88fa83fb1b0c3d487d109ae20c438689a703fa1d1a382c7050fd61cac415876105d617045a882c90362215c480870c90af170417586c50d861ea426b8943116a0c6c19f88c90a7214cc2f1809b013a26a2415c6c30f521f44418870d0e8e1b141f647058e561b0c3d487d109ae045c50582eb0ec220c44f6870c83e7204441541b992b627ec509895b0372135c08b8431072e045c35484d705c6251417081f30682026c02e81850e0a0adc22188568e0b1bf4062875104761c12509c95b0372282c4fd495b9426285c07780f50372135c511811705c6251421781f31726256a50bc1b9142e284a513c43b0e51285e2d48a0b142e288e21d870b13862caa50bca0b08761d7c0c2831306aa0c6c3a289bd0769284e0dc880309ae045c2188b5f05c60b844a2838d03a607cc1a0809b030a284c3b987089427289c23386f4924b04b40218179025a2494054809a9417045c09680a907dd280e37e823b165506e60dc82eb0ea2271c26b86fd132e27ee21d878c932f045c4f648f5879a18220dcc2eb037223d408b899691eb0bac0dc871709fe23d44cbc43b0ebd248600283b491eb10c41c6842f091a251c18d88f48e0b11ac4a441b983721c1437a831116551c160dc843b0e52045c4fd41b98886135c49080c5132e08ec5338a6916560afc16186ff0d261c1415782b1037218345318622932f03bc1fc81fd0e8524864908117140608ec5958996940b0e0401b4a038876200c373c6e70e892806293886c9243110c500860504762cac490899788761c2a490cb2b089213fc3848703086217042ea8957071a14b422e84b11242108c1ac8b670e220e7413a8996940310ec4fd8803100a1d1418281050626255c34a845d07022b824fdc4d713db10c40fd804913d927d62208a6c93e310dc3c649ed86820cfc45148f591ea0b924edc4c109e61372490c54b09b2137c2ce81d31242279a4eac31b03f527263408556938b070c10c828b0532026a4e1c75f06221c2a4dfc1ed0431269e07589a6936f0d0443849af8c1a18fc0f049a781be1c024d2c1d3122d261e1aa831b11f926065fc875e92f32fe437c497182f2228a233c31508ce255a4b7cb79013525b650487448bbb16742ee84da92c328bc54c495d8b521c9a4adc5e7061925661f8824e928b0b8c51782e092870c1c16f893984ce2e4a48fc9c70e1120c61888811105620c20fdc91f03f524de22187e0924b0cfc16e8267060d0176021805c923f0b940d6830683f70b94183826703f5246e13888a89233038407886b29203170418a85d708de23fe2d487e291f70c541aa48e9862a247a448c90106a9217e17881f106221bdc1718b6d16be09cc08789090d1520c61ac835504fa28da415cb97010120461588b02841706ec10547cf8df21dce2358755862a255a040c0810579000600080dc8dcf03bc182810507da011400280470d2a23a4172459b81de0fe2220c3130e6510a6189871688232eb433385de87f3037c075869c860b043c458412b83ee0cfc172402b825620ac2d785b30ef600ac3778211025620ac2d785b30ef600ac377811711fe0c1417888a0869b0bc408b8907072e018442a812d01e621f43464305825616bc39682b7180624643c8412b8b6600ac3b983050256260436d87db0efa065409585b317d61b9a095c12b03e20d341fc811705e20b8a1fcc773060a0d3425084110fb600ac1fc86f0882317f43aa43f980562da4373412b860a04ac3b985b100561b544478728860b04ac3b985b300560fe44c086db0e3220c418284110efa17ec2af82a50a2a2d92208c5b307f21dcc0958719060a165c29a85d51122217a182c5b307f22fac3bc8773130200ac36d812b0e3220c43b785970b36110446f87750efa1cd42af851505360af418285d503621bec29684110b1d0fe63b987cf03e20fe43e7834d0852045c408891088531f3c0f8834d0ee600ac2cb8b6911be10a437847cf869a04ac395812b00561f3c36a434d8ee60d0c01585b1069a1baa46ac8fb0be520c61c980610a2e195450983a707a228c4253842a90230d0c3b947cf91961124390434d8b6204ac39481f105e21dcc4888677021e1a5443989090e8904ae2cd812b10461f3c2d983170df62ecc1a6877c825720443e78773067204ac08b89c88257165c09587cf0ee6237c418412b902216c43e782ef02560c5c0c3870a902300ac3b987cf0b661b6c46a85971022237c37848d586720c5c36986d7138a062c1da47d38016005446a47cf8fa61dcc2d9859b0f9e06ec15e876904760aac1a189c507d924662cd89248fa7080401589b70056166c5b482bc8ee71dcc2d6802b0de616c43f8821112151dce2d6802b0de616c43f8890b022e1dcc3e9873092230bc40f882dc920b12a42f948fb8952026a477c4a70bed) (ReplayFast.packedGroup 6 0x169415982b511821c7c2664625930e010c09286250d7b0c4c03b462597d617044e389570df611740778423118618cc29688df0efa1cd4312829b123e1af4017824e90f721ec3a740818c46185457e8080930f049402184430eea1e2c3b9870900ee0c4c3ae89810e8526160e482c893030bdc4bcc1c9180d25be02a812c92b713cc48a495587d60fa42f2491f8396070c35e442785162e92092c427024a22c4092878f0e56010c4028778884f04943f1878f0e56010c3bc8427130a1f8a213c321128e123409187d10f521b0c07587f3059e2672075c32109fe109c0754829818a03bc11d881c82532f9c3cf4125824a04a441486fd138e2242414c043024a04a44fd871b0ed22244082831b12ea0aac06fc3070612037c117813710510416156892481bf037c08286b2858b0c1c48f830c824b04a402182c5024a2eac2d4887b90f61d7a092c2c5025204944a2c5a90e2d049609482c500860492492c2d312aa251a092cbab0b52048c09283210ec6251c24682cf09a311243ab41258642109c09242c580860adc1628719085201da162c8050d461dac3b88beb0b8214240dd8b050baa14cc56d82bd17da0b1426848958a96225202bc057006d247e0b7813e922303c45204901822a10b2402c321100920b609a8b910025137e0ed84ff09be20b41c68a1c825304a41fc48b383b627ca449ca9b05a1190e0e38892825304a448881fd864223ea094c1fd1006190c488832102521c9c2e089e1128e14b4246871501be09843d58685000a073c03889008a3f0e3426e4493837a124a094c4250c8603b448883210246110c35d87c9123e2fdc4a3848d059e1ef428f81b1059204a4217451f891e1234190851f11660b4a28fc5a10b4a0acc15a89df0bc2134428f8ab6923f04943f248b3820210ba167c3931166040416746438c86200a48dc25d05a1190e32184430e4d190e48884430c850b3e16782d303a616844cd4643864222dc0918425024a1e843ae87e5154225fc06f891d03aa1d0c059862d0c86006434e491180862eba480c24f11b60fc206fc0df0c6522fe13e8356916f00f401f82ce916316a43b048918b521d4243dc4911519201e0178386900b0c4c56b4635839e1a72319c111116113961e784d4835313ac27281a91511109e0ed84ff172a18ec5f8842681d70c840ed8827172a18ec40382b3056a05842a9810b0c6618d4075860c89270de426841b986e61cf2092c4ff0642076c413863b100e2fc426e82b5117e00f41f5855306ca124c08586330c6a2a5c075c62704fa0072021c043024a06e42d4876705e21e540758713062220140f88890900b010c3ca8125037216a43b380eb0e260c4417888b700c221541cc835904ea201406280e301e60b0c34481b110f5201603082f10da204b4584810f033a02bc1d083810e9a2014344485580c20bc408b8907141621f442a48b78ff616a43b3831105e21f1c1cb89070fe20d5418d89a505bd03ae02181b901d627da0dcc1250b52010c3b3804303721fdc4fb88cb08921f1a42fcb05057a0b0c5c58833855e0ac431641b980861e540dc89f68f9f0af416182af05622ac20dcc74d022e10bc2f389970e260c441aa831b061e0b941158b92824b010c3f48ac300871f3c09282f10372010c02d85a9106607c41394833824a06e4030885e83731f3c2d4812505e21f3c41981b91005225626d859d147506e617881171416241c43e81b890bf0e5c483880290670384087812c900b07a44e247cf824a1f3c3b088050d8a244444a81f10f1e0bc4419885f112120ce0f886c505e222dc41981131202269a44ac1f10d8a0bc402a805b05c6043c08987010136246c33b48338d8a0bc4584896e900b1f3c3b0878f0d861ea43e8812505e21704189891f112a1c34492880500c2175429a87470fea196428c829b106524961788117141621f407180f30e01225636282f101d603bc1cc880500c224945848894923f200c48f80eb0e1922564a28894923f0c444c38802920327143a348b78d8a0bc409689a7030a05e448088708f9f1f3c3a88a03024a03ac4fd47cf824a0bc43e78b5f1222256c178891f022625ba3e7c7cf14461f3c1cc812505e210ec40188050ebe03bc03085c1062624940968b09008a251445b496f830a25ba48fc2f1030a0fba3e7c12505e2045c505890701d621f41cb80610f9e215642a80f306d91f3e3e78443123d256e21d81f105e2270c448491183e20bc408b8907121a244443e828306d903ae1788a0b01be03aa4a2c0610a321514468889910e903ae17881171416241c43e80eb06d9249608780df0259240619f809a905709fc5aa4125824a1e3c41585a90fc62404474870c92030bac07687470592073c0e38701021e2492415c1250f1e1d84415872a88cf03840dcc0f106d9049609281b90f2227ec465843588921e121fcc4430f1504ae4b4878c824b06e409583f90e5a049417580e101e203d44808434824b0fe438b81b90e5a04ac221872701de03cc07186f50d0a0c4409243f9825606e41fc82eb01c203b407880f508ce240440144678e1e119c3f24901822e10c4597836c87f304ac0dc877307f203bc07980e312021be43458313024b296409243f98ee60fe44bc870887f303ac06f83f90eba1ab413089f487f32fe41fc82610e85240636387ad0faa1d8c418870e8e0b))) (q (q (ReplayFast.packedGroup 6 0x135c260804115221efc47e811703f52a462608a2d171606ec0db871f0e3a23f43d249218b5a07740fa831b0d1e1b7c37286d70db217044f785d513d21b4c29c853314962af452b809d12420e22544c4f30a12141c3e18b070e41289e36b86d31496295c29e8a2683eb0c840fa86db0eea2a06474894f83121bea0fac31b03ea1ba431ac743100e0f040e3863483eb10dc0fa494385d6250c4a741f58636265c1758a7312861bac17581f494e70bac48148cf8e920984416868c9113233c4444a7195460b92090c8c312ae0f3c228812094db0f3c2394a69836e06fc1898a6894d714f42ca4a69857e2f7c5918add05621c7a533c0e701f21c0252dc5391579295e201853d14ad1eee07987ba949f00d41b5485185e2018447e890f10a1292e4b98ba30fa5291607380f90dc1067e0cf8a2f890211e4416494f945e07d647485ad100229040fa8a0b0b5a20040c4882a83eb03b407080f10dee1a2c0fa81c7129d29060c4870e937b03c433a4943945e250c2d689a51002135c21b8445137a240c5af8a40937b1ca43df80611379250e10084d70b5a20045af894314830cfc1e24041808200fc26e4a2f8b8216b440088350da61b5c5af89f5915a0e2a4e2c1f105c9270e174890e936b16b40ee49a58b5a269202ec05d074126962ba81dc932f111437140d981b20c4440e497f8a9a075c449492385760d522dec3b91245137e2de84de89ef16f427b46558a2e1952094c02b0251248e0458b84859f16e4167489596be248a2dac5b5112925e61b48a7085070014141427396be09ca1e0c2eb078122ce00289708bbb165c2ee44f789ee22ca494c00f138903362da80cc922f00ac494480785d62692182c0e7060916ee2dd89168f3f00ac3cf45e7805625fa1edc4af0bcd099e1ed880680c7099c03149258b420afa41fc05b0431168e2d18420905710dc38547ab886e1d12322c2b1057d16ae21b87ec88cf10dc3af4205808a046c04d41dd8b5608140ee42138dbe2c1c3d641dd888e07720f2c427071507760f287ab0c8a140440088e91406170440088e90bc2153452f89e71486080417b853513f626e42308467042613141b989c300c2062437b870f06ae072428b81dc88cf0bdc233464583ca1eac28088e90da61b9436f88010b8208044f385e114be1bbc2a3854d0c8a1b6c29a89b908c213141b986e30a2e25f427381ef07151eae0f2831b064223a44008213040219141788a03038b0f044d281c48c8b1b6416cc6d30dae0ba40e4899684271b6c3a782f712f107960f2831306aa079410987b10fb21b2c3978313136a079410987d90f621cbc36588310e2220040c486f08427189416c87230e3a1a5c1928313042617042ea8ae908c2255a0f2c1e50b57111c37885c1100220d452041e5888e20040f286d50b821eac2ea831506a3062437a41e586a2170452f827f0a12290c1ab827f1472079206fc31b05d60f040d880de83cb0c8c190827f0a6a26e44fd8a4d0afe1184337864503ca082401d80a313e90d46223835089e311b449243518b56135c27883510e5e1b2c3ec87b101d61df21a8c5c10a962d3441583510bc120ae29a883e8b5720042d58315145e20ac3788a4183121c42415c4d709e2152c520882b17962b92415c2eb1055290636a827f15c920ae2e084d71056045c52282e0945f135c2788a2f146f10dc3f74a2f8b82152c572835113cd20ae41586d48b57106c2d58b4d0de223a43a582eb0e222d7c1f644c5899a29dc2628bf10c5218fc0f1479b8026002c3cd4a27871205f4002803507e223c2511c1bd0c1d28760c683bc942f2dc403a882c94270c54501c1890df127ee1b18369099927de185822b071527d613f8a39157926d653189b5149623924f6c06d0779277e20f82c290571bc441586ee80bf14642a2805f013521461cc885092f3170439a81c9180e20d437d49638b821782233c4670b8225e40f88963115125e62e088350e1e25e43a44467822e282c483887d08cd270e38189790e7926f61cc87ef10a3146442849b1872e27043df4835862a20d24d4c36506d21362342c3c31361071634281c9038a073433e46858e2a073c0e38684878326944de82c901da03c417082df06120c1c08981ad078204fa4d2c10f05c1067e09a819f018520062ed834f1001266e08c842e911b151c44649978592098452449878a66174a492c5390ba5248e0b98545043115ce1358572923f151c2c748c18cb60dea291c4c30a452006021898a80cb0ac403245c993161f8a247c5c9091e178a272c3cb09c9179e225898b0dd1037e18d835114e5010e06f88011246200406f879500861dfc49987f712ea1cc44fb84490e9a1f1c1aa80610da20c6c184830713a2179c115896b085e1a2408a80f303960e0404d806b006d21ee07080f10d11200606f8c00824b110c3f440df81be049445880df0f1e010c35e8778824b037c3c780430ef2049440087e28c670bdc18a863301da1c32400c8e90e1a1af43b082f701da18ce4c287468c4b0c4c1aa41058362283206fc9870b52010c3128769130e1d4421d878d020a0c6c4e386fd01be1cda082c1050f1918964c385a90086189443d86bd100118960218987024a18943a7807706421dcc37c80ef0b821d643a9869f088218cc13086ad003201540e58071006e0dbc1c087570a0e2a2c24789250bc2) (ReplayFast.packedGroup 6 0x21ca47bc2c901e21a3208ac7f9063623bc2b1844f0faa1eb436486c711ee045c08a877b01360c7c18e809d030a1c3c2358315168e1762540c53b0a7a203425388ef0b0617ca535c9810e9127663f288bb888e1bba44fc1cf038e1a3242fc31706ea063c38747cf819e0c5c40e46cd862a2b7459185090faa1eb436386cd0fca11bc41a85d90b3a14e4337861f14c60d641aa849304a601a4422815d028d1b3618a8add16461f543d686c70d9a1fcc23585d90a7219a40f985a90ec51b362d48503869e1f543d686c90d8e1d8c6018375141a1dec3a4865913ea1c3a240c94f15a10fe629a85030999053e1fc814f112111e61758a0a82cb031c322415780ca1f3a0a7c89f0dba142439b82610376111c3c5885f0d52059422e8157029e120423c86cd06162f0c05688ba82cb1cdc13086a902ca1acc2dec13513b1059628481bb088e1e2c39b82b7040201c40ac81650b7a0e8c26a45bd826e01c4354852d0a6a1e4c1f881d1049e203c11586cd0136101c2de489f80561cdc354818912e2227c021421f80c2145c10f4a5b88a6169a46bc5d90bae170c56e8b1a891711742454627805610ac46b84a7008509e613c82810c4d0446088843094af0d7c0c883b082170b54168815f0215205655380e995ba03f4074437d87020df440a4a498d520c4c3504a45805616c43af4a438abe2d8a470c43911c217cc0b88308944f0a0413c8844930f170c4c34a1d860e14a42f84577948a098436b41218b8216b44a385e106a6230c2bb812094270cbc4e94a079746150a502c57104562ee2501c501177d27de29a89ed973e175242fc0f901ce1aca0cfc0e7033d1f7e0f489288f6f170418a8a6315ba296c2ea462382c21e7a27ec19311ba010a1c7c5b1071e13f426e444185ce0b7a0d1c73510be1edc22087b70fbe27b42fc84a10e9610bc080873f0e721a6c2d980e5154e234c31185a90e660ab415f8a0d05aa034406381a30c1927be1f58ba90aad11062d484408fbf1f7c4f6c44b0e8d276649c83bc8fbf1edc3ef885f887e1d123efc5a908820d5418d88aa82a312845498a7502a2217c3ef47b7888e1d0a31ac6350f6d264e0e58071084e00141c18053124e026a4c2c47916ad2566038895892fb01c401b8993140d20160e5880492b3016450249558cd2171456d494f837e2bfa4a1c2e91309017e02f853e9273029c0ac4921868a0c1c13585f6923f151414d800d000a003c33e48f7894e10ba474c59d10dd014e02981cb006d238604d84391681231620688f6917f20743be485f8bf22762428c6c9076a1d22423c34305bd14a6294826b0ad9201603582488543101c1508a6a8fa7132c2ea47cf93d2205a34cc7cd0d311b9e22c88468dc714f41c546ab92a6231442346998f4a1afc422463591c217c22a8c529154513d629c85d8811f11b404744f190260a1c3558b488987170452141e783ce06ba24bc4f50e05105609d8a1487db27b40ac438b800a01c40e7895886ff24e4183435184c21a32167c91f0bbd037e07582130dd2037c0c4870883bb0bdc28c892081bf037c47d41c58ec60e4c3af40eb81be0714075837f042623a41aa83130b5a077422283ed06a2284c030851905ee062444386f681d70dfc10988e9150216b44aa88b701d6251c246844507da0e2c3d682cf086e1e921c5c5ad12aa22dc075844507da251c2468a41059e0e2c0c4870a871716b42848955116e03ac4a385c10bc213c420a84970716130c2a884930b4e2a5c45f862287db0624381438b934a125453c835681d716b4075836514510dfe10986db06fe1af42d688e90da6170436a89a50de21b641c589470bc21b5c24685470536111437184090a32163c296853b0ba61f4c22e89e487171b5c0e48a8686ff1b6c1a7820105fe16b410985c1100a20d436c86d70da6098452481f50592073c37081351439071606f8625038a037c109837f14260d521bfc943038b037c31286d911d21b4c2d681dd04261b5c13081c5067e0e2c0fac00d000a1b820e2c6d30dae09845248a4b00ea11fc52b8b71144e0dfc4be83b681bf084c1a781f508ba18d42e080df0eba21942eb40df864218d43ba83ed042607d422e831b05d627bc4ab80df038918d610981f50c6a0c8418d88e90df611dc23f873512e628c231ac3ed042607d434c845d0c691a664a183ec8c6b217c4ab43ed842607d418d86e911d21b4c23f8a4b0dad084e2d685db069e010c40086e883eb07d4109863510be18d40fa821306420c6c1f686bb0f421dd43ae85c10d32175429a87e710a21c9c0dd86e70f9e228a34cc50117ee21443f343ed86422a042d681dd063621444a788e913ee142434c871507da1bd24fbc8e9063621444ab835113bf06ec4ef88a2929f170441a8a028c6b07d410983210636253c31a877493df13cc5fb89c30fc9253e2e08321128620d44a7492180c2221a109c5ad0dd2077418d86d711d21b4c525826114ae0dfc370800d026a27da0fac34f03ea084c5b5885f8626284a109c1f50642084c36d87750e9e27bc4a7421383ea0c6c10986e90f921aec3d087bd0eba2a2442f872711fa10f43f0485f837620c442f421383ea248418d89a5064a170459188c312ae20d427884611406019421b85ad0b82290c54484af15222a6c1b482130e3a0d8c54e4a9b948618a433c8410914706ec4514a919512)) (q (ReplayFast.packedGroup 6 0x156400341f183e2001a1bac515000d0b9628b800683ff135c28e41f58a26001a0f2c4d70ce5054626b856c8237135c0ff411589da001a068c4e9000d024e2738006812313ac003408989ae1ffa02fc55f000d012626b8398808f135c28d404589ae0e5a01cc809000d00b646480250999003e0688aa4801b17ec2f940058092003c0028045001a00b4380843b133d00b6024800f000a0114006802d086227f2016c0470b5200b435786b70072003c002800d0d420654524818900ea1a2a023c02d0b6601240078005008a003434e84370886111c36086c50d2210b424684a10da2251c19081950d5100b63528049008e01142cc86d105ca0c6c2d68433008a011c007800d000a0b9419686b3063600b454c8a4906a900b602280470b321b44007800d000a0b9419686b30b821b042d6831b009207d42f0854711f61a2c01684ed0d9100b602280470b321b44172831b0b8216b42f0854f0bc6125445284470d5e1adc0a0802d12ae29b4461402d8112024c0488045008e0b941968447109e16a45244007800e1fcc02f802d032a1e4207bc2bd0b42277c2eb407596462b7440e8a0d01aa032446b81b708e2205a016c749005a017c00387f30d92274c1e2402d800e1fcc02f8193005a1d8c1a783750f5a1b2418d843902421fea02fc02d00ea1e443b186ef000e1fcc3ea87ad0d8e03dc3fc81150e1e017c2fc87fb019e0c4c53482c280bf22ec3f2802d0dde01d408a843f0fda001c3f980f70ff2017c17d83010d920544226811b0f8615142048519069a222208ac0070fe6017c0168075022903de00387f3005a1d8c37780f7019e1c3c03a805f022b0bec0c6885081ef00b403a87630f220c4c2004075800e1fcc0c7870f00ea1dec0168763055a21e43774075800e1fcc36483bf115a1d2202fc02d0ec6001c3f9807510be1cb407b87f90dde1b242818c030f2217fc16180cf00be1c3a07bc02d0ec6001c3f987d50f5a1b1c42f8ab915061e4408a870f15ba03f40f9866880eb00b43b186ef000e1fcc3ea87ad0d8e217c03a85750ffe27dc29a81bf036e17542ce85c50b86059426685d90796205a03ac02d0ec6001c3f9885f0dde1b2407b85a10b821fec15f80cf0e1e0af403a87490362079207bc7f9005a1d8c4ec80070fe6217c37787d50f5a1b1c3a0852d0e920a6c07b870f0eb7033c299853902ca0afc16182af037e205c346c463129103de00387f30d9211f407b82610ad616f43464741805a1d8c00387f310be175208dc6ef087e1fb400387f30236128c47b473b822e21ac46e437f915a2372003c0070ff21cec1bf845d16391cee22586ef005a1d8c1ba8317030e1c3a382c5c50cd11b3619683068d0b016c439437f800e1fe401687630ffe0dfc387844b08861bbc3f28ae106de14d4266859d030e0dd42ea4401924a237a1efc1cb084d0dfe00387f9005a1d8c29a835b88d625021a8c06105f2088a119c94f0cd103de07c80e706a1001e0168763000e1cb407b879103761f543d686c70cb21c3c08ac7490d92062c1d88a1307bd017e0c585710762017a003c0f70f2200b43b186c9054a045420086ef0eb61b2407b8791022a11243e1800701ee1e4417c86ef0a3212bc1ad868506fe03dc3c88115054a2e8c183823304d62ed440646858d9203dc3c8802d0ec615c43ad440d867a2352200c2f914ad045607b8749022a1c3c3c882a50d9208dc502853d0a7604dc406434d881a023428c8593166a231211bc571140a08ac0a6824a822b03dc3c8802d0ec617ec4e387fa81ef03dc1a7802d06ea1d8a07bc43b0fda03dc3bd84430fca112c377834d022e00b43b181150e1e2754555411581ee1dec22586ef030a214207bc0770ff6110c3f2802d0ec62a9c07b870f15ea2aac016876308761fb418e831b08961bbc15682cb0aea1d2454081150802209411b4401805a244c3b142378e9211243e1870f08961bbc13a8575095e1f5436386cd0e5a204c28c8061013a087433982490e760ea42118401090d03de22187e5005a1d8c1568359057a0afc13a81b1018a1d2403a898501ed01d63a486c900e201b403a88cf08722e8a07bc24f0a7a14ec406402d8b5208dc3f9802d0ff203dc3c887e5088e037c3fd85f90dde1b2421b87ed032610e4455402d951203dc3c884470dde08dc3f9802d0ef61f543d686c7148216ae18a88148883171422f85d287830c9c4bf437f811a02540cd429588ba14b44dc42378b521c120e6c46f132103de364874912c21bbc50988dc80bf0a541af402d8b560cb401682e711c6017c07b81e905c2047c08781cd078103de2d582e7170500b62d582e71002277444f802d00bf16ac400837f088100b62d582e71002277422086c90cee07b4346888f01ee00b44e5863d0cee277447183070d0a04fc373823707721d0402f824e911f24d42d54801865a16aa219c9eb086516ae40087f314d616a43f284470dde223c2d485ab0fc92a4e2d480de94d71fec3c885a90fca03ae22380ea91ef10fc21787ec90031e4447b84af0b5a200454448f78ff623dc3778961888e2a2247bc2eb11ee1c3c0768a6b12c2227c16448f78f221b3439688f703921d2247bc2eb11ee2a4607082c891ef1e4417583150d9a1cb447b8677103620fa544c5a90fc925861758011021e258417041cd839a1a3244fc89f0e9120fe17881e9107e) (ReplayFast.packedGroup 6 0x1de21aec29f05ea17ec3f24335935a1f8a0d6c78f0e8e0cd41ef81ad0592071c0e7870106ba201a0d6c0f101c21c040d686cc87bf2e0c3c7419f85320a2c04d419b8d8e07b447c886a82a32bec2064075852e207a021c0430f1e1d1c14b81510ec20bcc0e48a130e5a022c03a870d0b521f8c23781030152029c43f824f048a14b411789b90fee218c19980bf06be04fc2c483b90a7d0546021878f00ea067c19682ed02a22b2c1f9819a82a3010c3c7874705da0a5c196835f0ce625cc03a870d011a064405386ed019e0f7c3fb85fb14c2218c0a880c10d550f7e03a870d062e1d1c021878f052e230c2968ac1049d067e021878f033e1b1c3a3804314261e3a0cfc77900ea1c3418b892f0dd901d6021878f0e8e09842b8870f026a05341ef870080871d1c0cf86ed00ea1ffc02180ef1002072c02a807112fa05e42138299013520063a382610e0218ce09a8a2f09a724e41de40a186861ae2021c6330ec200ac1a7819f0dda010c03a87f50e8e1f443d486c30e1a181c2d5877905e20d0c4508a09108e2de429381f1022621cc5b1870109a602823ffc7e30c661d8418980750fea1f443d486c300ca2ae44f4808f0cd214d44a789ec8c6701d43fa819f0dda1d1c2d489810c661f8c386878988de2c7203ac19f0dda1d1c03a87610b5207744ce87e2820b0bc42934075833e1bb4189878905e21de4082819f0dda1e241788779062601d418d87fb855a283449182be80eb067c376878905e21de418987470fa21ea436180750e1a09843fd47eb862628340db8021164601d431685d908da055a3c4c02b069e067c37680430e8e0a6c3c483f90f821ffc3bc8343108e240c16a81d30b761faa3ffc02b0f120d3c0cf86ed00860c4c3e887a90d8601d4386874704c2061421c87fb93ae1c043fcc8b300e2109a3c4c02b069e067c376804306261d1c0d881c303961c042938a0d0ef1149e08788a087f31464598419f869e1d1c09184470fc61e241fc81cb033d0fe61a78123088e1f8c3c4874707f21fd414d8a870a4e067e3a38261033e1c02293c74700e203e42b582450a4e261443343f9888e1f8c3e887a90d860fe41cd88b1042b140429a8447062627dc2ea81bf036e16742668165042a0f2c30443f9888e1f8c3e886c30f8216a43b0831313ee059455c88df036e16742e28ab707f11e2638687890ec21b0c3d487d10fe7033c18a82bf0b421d6c2ea46af83d61aba3f6c42b0bea011402f47a78a0217542ce84cd099e176407e87a7004a11bc46047e586be064419e454585ca15123edc1f105da252c19b86728aaf097c2ab47d787ae0f4c1d447d585f224fa3e5c05f0be11f0e18b87ad88de17623cec39302211e4602f85ee8f13111c47f427b84f60c741ab40d186ea03423bdc6d116c11d8e42a8749808a241a364c6c106111aa6386826114cd0fb61d88308866b0d7c19a86c686b7044c16e42d585e219ca10fc2f103e2087a118c261134e06141f684390266057e183822b0135028629486a9100901fe0ed82ad00560b544c4815f1086009c12980a100fd05fe364817f0a6d079e11881e68297052c1ad4741802208b413082c48e77047c53843bf8e2216a43e7876486b70d6c3c983070b521d941d883bf03161c421dfc3bf0ff90d6e3c9835b0ae208ac3a5435b86b61c42396c92701350d6e1ad87fc877f14b4589435b8a5a16a4589876482971e4c19983bf029617f44d5835b06110016002873a86ff00141bf440d800a103211bc005046d13f600284fc8b7b00142de4725800a2382387c00514090df6002837c8ddf00144b846d1800a293a364c00514ad0fb600283ec8d8f001446e46c5800a1c9231ec0050c79185e00286168b7f00142df4571800a15c2360c0050f3914de002853686d700141b54541800a21d2146c00505190ede00283b6866f001419b40ad800a02b2232c00508c910e60028438867b001419e43f3800a0fca1f8c00507e10996002826487c700141f143bd800a0ef21dac00507690ec600283b08137001404d435b8fea0d6c09980050316026c115854086b71c4429685a906b61d920a5c793066617cc3c98333077e218c4d9845914a60f741ec89ff0846052c37343bf8f2626ac360854104560efa360c7e708861fd232bc46b0bb10efe00283be8ca714d43f344d78ed2216c37d4361888e1a741b085a90d590d8626b83130ce2195c1b0821489af001415b84470d3a048c1b5845d13f227f421184d701fe19f400289f4842b2c8c0b288b90bae176415e800f0b8a0852273c37509cd135e1b6865308610d3626b834c8ae7135c2b9452989ae14a2003ca43000d1ae626b8a1c843f087c00346b78fae001a357c6b9000d1aa626b8a328d4b271400346a196ea001a348c9c3000d19ce48780068cab135c4d841fb89ae07ea0d4c1a9000d192e46580068c232cbc00345998c96001a271c4e3000d15be3c4800683830704003456d8f96001a2b4c7db000d159632a80068ac322a4003455f96fe001a2accb43000d153e5f480068a8b2d4c003451d961e001a28dc611000d145e2b780068a2b29f4003451395ee001a281c883000d13b6542800689d7253400344e992f6001a273c83b000d10ce49e8006885b220400341f783ee001a0f7c1ef000d07ae0f5800687270e4c00344018ac2001a1e2c569000d0e662b28006872f))))) (q (q (q (ReplayFast.packedGroup 6 0x28aa219c07d10890fae03e8472876701f41d943e980fa184a1f3c07d0c510f7e03e866e875f01f430c408780fa021a1d6c07d0cd10eae03e8614859b01f438f4265832e0cda109c0eb0e8507062d282cd09b906a61f8824e810b111c36b408383a6295203ec1a907d6084c0e087c9075e0eb41d58085010601f421b8443088a1a643dc839303ea10241ef83a7165a0f5c1ec80430b161654251826487bf07d40e087c9075e0eb41d58085010601f421b844307be1a621f2c393073d0f7e1c9839788120e7a19ac4a10855084e0e087c90886084a0e0c1c10056191a0e0c3eb075e01f4042808307560eb40e0843b0d3211243dc8647066a07d428d84c300be1f720e0c1c104270fa43ee856d07d507061cb84330b521d641ef833507ca1ee43ec840903821c8c10984e907cd07061ef87b908120cd421981bb09861f7425284e903820f8c1f8852d055627b2245c409093a0e4c28a837d073d10ce1d783ad07560214041807d0b5a16c430287dc872f0e5c0d4c4f3098216bc0d4439787d6193421981f50812010c23a848b12be14541cb80ad0f9a17d42d883e6886710cc3dc464d880611ec021443387be191a1f5c7d907cb0fac1f285350865191e2d4875887d30fa41f585c10c0118d61c9842a8c5702bc021461d894229d2303c4090b29181625086988c0316b42ef43d1874e0e941e8800a8bff12842f745fd81360f8c20085928bf314d43d343c18b720f022e4c03f135d066e17c819a8b2f0d0c31a458982d22b2a27ec08d09f912be25786008afb12bc302419d895e0672243c4af090d120e2578482897f12bc3034413895e104a256c4af095912ae25784aa890b12bc2424043897e010a0c9c1930085065e0cb804282fb05f402141818302010a0c1c1830085127624e804288ef11dc021447588ea010a0cac195008512ee25d8042880b1014021440f881e010a205c40b008510262048042897312e402144b5896a010a251c4a3008512962528042893f127c02144a18942010a25bc4b70085100e201804288f711ec021447f88fe010a1ffc3ff008515b62fc804288fb11f402141898312010a0c6c18d008515a62ff80428a4717f4021418f831e010a285cafb0ae1122e00a8013001619c2219c5010af110361c9809087bf0f7c285853514b90f7e224804307be1c8c1cd83350fb20dd420687dd0ad20e54219440d8056130a1efc02b089a1b94288839b089210f402183df07cf130c3ee43df8f9a12842178101022e1dc43cf831b07be1f642be827f032a1e1a1efc4a10bf21fb219ac4c1005613cc0d4421385361cfa0d4c3e707d6136202bc29b150e15ac29d8b88809f24cc0d6404380861cac02785a90ec2084c0d480570fea1d1c3e887a90d860cbc3868559100201c44c2811d10cd0b5e21c85f68427010c062872b05ae0f7a0d4c04f11620cd4021872b03761d1c02b87f5053e010c39587d10f521b0c32c8a350e1a14b410981a8866b010c395878f03760c4c021872b009e0b0c062833487bf1d840dd82c3009e1d1c18b86a8866b06ec189887706de122c211432f8376196202bc0570ec20b5e2d4804e851b14d4112c8e90ba5015e02b878f0e8e089418b870d0463284c2b8422580861cac0d6c535037627b202bc04f1162010c1898575178e0d62027c7e3088e1bb40d687f70e8e013c22e846f04621c32027c04f00861cac3fa850d044a1c3402787f50a6a1f8c22386ed0e8e09844d380430e561f443d486c30ba6167443784cd03620dbc1b983770f820a34058870100e2015a112c04f0fea08943c782898a6a2182112c1ad0fee013c3fa87e300861cac3a387d10f521b0c19989d1044a1c3423782890e021b240588543078e1434146c535149a0b5c4c385d30c1e1c12144c7e30e8e0a244c582f512210a263b087e3044a26b438642258e8e06b43fb833313a2275c3808071044a05ec2b88537174908960d687f70e8e0ccc4e889d70e020d3c3f180430e56073c3b08213047e0a7445e898c84271d1c11b8239051906a63a3824f11e206a20d6c7e317ea084c0d685c1009e1fd43f180430e56297c2d6850d134a1e3c3e887a9056e0b9c3bc83c10a6a237c4dc8a4d0632118432886470c2608942a485228427013c3fa81cd0fc506b63f1804f0fea176c3008747134a1e3c0d681cd0e1906b60bd85710a6e0cbc1af404f8b92013c38687e305121e3c09182130fee0cd43b081ad06bb0d14377433580861cac1898335037603da19ac04314210a262e4804f030e1c320d6c74704c2275c1848ba312e61c0409986e310cd06a63a3826100e201b438083b1140d013e3f18747066a1d841ef83150f1e013c3fb835d1315013e3a383df062a1e3c14f83350ec21f8c237857500861cac2e081a909fe174c29686431316048c17a81ad12221de438084c10926076c27b80e10aa60b2450981b10e5a28b44218207013a0a24027861d0c9906a63f1898b0e8e0f7c18a878f053e0cd43b087e308de17042e9852d0c860bd4488870101c226741ef83350ec20c543c782f505921d1c14f81ad008607d40d4839310050f7e3f1846f07be255c3fb43df8fc611bc19a8761088e1bb44ce839b0aea010c39587470fa21b0c2ed8803086e175c45c85970b3a170c1ae878f14c615b41ef8a730ef2209c18f831d13de13fc31543df80861cac18d8343104e) (q (ReplayFast.packedGroup 6 0x176418a87950e9a040c0ee829710f61d040338642847b146420483a88473045c27e83ee844b14d43fe81dd0e9907e62d481cf888a1fa20e3c37503e2144a0d6c3e7139100960128023058505c643281ac82c3063404d415f893e1e42055c2a706990146028874280f7249c31e407583920ba40f883750536086a033c3b9078614fa028c0ab00ce1e2c0b086e900a2071c03a87050fd217042e9845d0e3d01d60e3807b0e1202ac3f480670f1601440b086e900ea1dd42dc85c102e2174c235815e838f019c3c5805102c21ba405587e900ea1dd42dc852d02e2071c0afc18302bd071e033878b02c2112c37441718b82112c0b8415f832e057a0b8c31b06620ec42f0840f0a8e054a03dc0670f16014405587e9053e1704120845d0ba614b411b405180a21c24329807a80a31f9c033878b02c21ba4329805082c30bd40bf407b81561fa45d0824080eb0cb40b040518a0202ac3f480670f16014435d87a113721174238846b08c601ec18d80750e4e05843ba83290782278c1fa804282c30b9c1af85890a6d01ee05587e90b5a14044dc846308d611c42e080670f161aec3d089470bc215342a483e90cf605c403a872700f62a540b0815b0eea14dc1738b4480f701ec21f849882e3019c3c580ab0fd20cc419685370eea11cc14082f30e4d019e05587e900ce194c4dc88c308ba0c540b7c2410e11019e05587e90d761e842e080670e4e050c3848261048211744ab85d302de14b434e89270715050e38088fa80cf072414d81c70e120c540b888fb049e0c6c190806706121dd40978943018a050a0e3c5c1048211744ab85d302de14b42b582fe82e314b418a88c2815701442f9831b06661e2c0fc83330e1e1e2a028c0ab0f1605c425c82410e120c54028893a835316b44a3417181561e2c028830d061208ac18d844b0dd21bbc0fc415387e21642055c05101560c2207dc183032e026a055c05110c61fa419687750b720c6c24689470fd101460a980fb0352014421c80aa82a712343f481530b8216b45a5415382e211642568153091a274c04d81970f161fa42e081c712862a2c3ba41c78b5a037c35d87a10e4e251c38087090dda09020a9c153017e090409f41a982e206a407d80510872057a07dc5ed01f506a60e381cf0d3a04d438481c90e4e06c40d4878b0a4617ec23587e70ca608920d4c1710bd60c1c115809b047e08f40e381cf0d3a11642a181350e1206a418a809d078e17ac35d87a10472112c374880706061dd211cc7a10ada10143f383e107120e6c2fc41a9890a12da07dc30908b20c1c117878302e208ac04d806f13a217a4126878b0156073c11c869d0e4603043848315058d02ae1848459060e08bc3c181710456026c03789d1035204fc34e824101f61c8c1eb80aa83530c2422c8171060e08bc3c1822b013601bc0d487e7049a1e2c35d87a1017e04d438483150b561dd44a1872b95061c9a0d4c70503510b1e2a381b103921c9c5fb82c70eea239c32984f70f950b1e16382e08e4709044eb83dd0d3a073c127430388d60c5447d8aa715ba261c18e8432849b26ac11586c701360f6c0cb40518be211643a0831b06660c0c3c5805103f323ec3844051856e090409a806d0d3a073c1268a0f07ba0a64241872703f2014238fc43f0cd6112c3f08409093a010a387c31b067e0d520b7c16f13ad1c361208742867f1d0c0b7c34f02de21943ae416f867e098407d816f0246037c1ae87e8867f0d041a1833f0fd2026c06f81230e190bfe130869c82df0d3c18987430eba0984120870f060605bc09a81550d3a073c12282c9033e0bfa387c3bd0e1b0f6c0c643a788120e9a382c53d0a761e0a303c5190c0d185e25085f28a57247c2c944e5957211041fd447386be0f260cb83b085a700ac4a784c70562169c05c82be8483098407d84d3142e1a740e7852b00e204cc16983c9049e09141ec822b048202a404d43c9815a274c30b42d38f061e644b980ad04890a062e085b90bc215244a383c10a1a15d435d87a10ca6237c4dc845105a6058403d809d050211cc1d883eb062a1e2a169c3cb07921394266857f04062fc20b0ca4d08660eb40b082d30b4a0ad451184ce8e030c54591867289a704dc26946ed88fe11dc0fc45b1805616c43b387f10dcb064c175811707dd1b360c983ee8bfb15a40cb81830bf9122e1c9842b03ea122a364c469073b0dec32d83ac83f3048c3c1845d069e0984416879917220d840aa81cf049a1b2429689b90fd1014623e875d08fa11fc23b878308ba08043a181f90f322e440d88bf702aa093429680510ba60dbc56a41f98f060804130882d0f322e444b980df0d3a05543f481cf049a0a741a2852d0a4a07e44648051012604541ce83848d9309843cc80fb053a29fa028c78301be1ba43f480ed04c220b43cc830717221a7421c815500a200da03ec07d12a908ce03e8232865f01f419746c380fa1faa10ac07d04291aae03e87f28bf301f42fc407f80fa01fa354c07d0eb516ae03e85aa82af01f40ab427980fa09e234cc07d144d03a603e80e88ce701f43db467180fa205a278c07d09e119be03e8abc898b01f4262408180fa0202334c07d1025196603e88308c8f01f44bc428580fa0a12314c07d1731188603e8b6e8c3301f455b461580fa1962309c07d1575181603e8ada898701f4310447380fa) (ReplayFast.packedGroup 6 0xbc4089420f818621cc03082f1041e044e0f881130441083e03080490749044e14c87448187030c38580050f1a1fc409180df0e8a03bc107830504c2044c34a819f00e204740e5856b048a261450040c3800a1e343f8812301862a4c3af40c3800a030c3c6420f85e2228444d87f10b5a083c0fd887104870d0427e809a841f0bc444d820f025a016c1e0420f84861c2c10785a90ebd090e178889b060a0614459809b136e1a52107c2f11142271c3f840c38fe2083c1788243021e038c09680a90185090e3f8802b0622083c1788243022613f45bc809a84870bc41218a5910e1090e34a81fb12dd083e07587e0841b03c443984490325073e07882f1021e083443981cf0187083c061420d8b5e041427e41cf81c6073a078c5af01e20bc410682430a4e1f1a121c0e3021e030c17885db09fa083e09c889b0135083600287850246041406f87c683570a2c4df419b8a52254a078c19b0f8e03c417881ab03d219d4439804716ba1cf20d5c19b0f8e0bc4423419b800a1e1407887c509e616bc17885db134a1ef43b187bf09fa09cc0e981ed03360f02078c0f10cea282439e40f1835600143c280f10eae1e5c35884f3041a1f1c39e829b17be0a04296856b0e05083617880550e7a0a6c10c81ed00aa0bc410687bf0caa1d8c25084430f79083621b843b0f7a03cc584810883570c2c0d540f190160834178820f01e219d40f48894841f0bc4164420d800a1e14091805b10e62a4c3e341ab852219d2093c05516b500160028127041900160028443032906460e58732800b001443486c6821b10f434a4005844e0434178820f0486001428c804905ba0ea458f81ab07420ed40c88337082619dc1db43b5844e001402483a105e2102c19b82de83570bc458f810d0da206ac0c88337060d0ea61bf874285bb012401a81cb0e861eec0ca819107420f4c20942438752090c1138045120e0b74086843d0d2a070c3a243a985ba089c08681cb008a241c21e87448487043c12142dd821a083c17880db05ba19d4185c1c30e790b76086829183961cf2121c86b0d8d083608682f1041a016c19b82dc83f7038c0798694833712442da410d8522066a06cc1fb0fce1ec436583130752090c397830b0b4217043a580d9057a0afc3fe877d036203141a1810d0e2211ac163c2c70bb10c2e36587b106260ea412b87c504861cbc0fd87e70c42175c2ea874b01b2196c234877d076a0fb4264830b15a21bc21f6c2d316010ed6012837a84af175c28384690baa14cc12b82d30c09090e10083a906260adc3d886cb17b6090c4f683cd0a660af401287af00f90ea61d487110e9603643be818d07690ea636587b107521aac37843d783260f060c0809a87530ea43d886cb0c360a040c48710875306241d442438e5e090c45143a981b21df438881fb0fce1ec4365874b07520c2c140c615037e06dc14043a98e221cbc3d886cb065d0c2e277808900c20bc42818b1f0396070c00b41fb83f626d43fe8437088612843f741fb83f603643be84470de2045c51b41fb81b21df44da87fd088e1bc451b88a105e20d0c4e081fb09c504260c9809a81b31d2c15682b70f621b2c06c8313103a0af43fd80c5036206dc0df8bdb063604243f3810d0e220a0616382f4821b09844eb801700e2264c4c28a53045e09141858133033d04261568313057a06fc0db881d1646111c4f48065050103661e087ef0c36090c04484ef0e960ab43d886cb0a9e0f5c378806107da1c4418880d9103a0af43f380c5019206c44a783a9002e04340cf821d03a607bc04d809d122e179c084831d07550ea627787bb07021f5c01b83a900d6104c25d43ed8de201841f680df0ffa0fbc2a081cb0ff10fbe1ae89d687af1d2c22387e707ae1c441f6c313055a207415e80c503622564319801687af0c4449743c189de022430d842d020210341d9c1d3122d0e2e0f5840c85670acc21f86d285670acc37c85a907150ace21d81950dfa08ec159438b886e1c221c4c5c70a410de61908120869b10242c543318aee1b4a0a7c14f0df90c0e2d486e885ff16a4384429185221b1a168c84b0dba0bcc36a42638a8e098a159c3210ff509f613e8a8e854f0bb41528265054715a41af425793da14cc15e8b01155201f2113c2ed03e22e0a0eac317036b1d341188712834b261c151853907660eb43388649034e06940ea822704ae0b4206bc0d706f2168c24941a78c1e191c0da82b3034d0a8e4c38a4d0ba61674266849306ee19c2126c24d05461e52126c3170d9e1d34153824d036206ec0db81bf0e620a5c17a84ef0a0e140427987c70ffa1f6c1a8877f125e1bca17ac3170baa16842ce85c30b8a0afc26685d90f8603241e586190c110a9e18b87b50d9e14cc29c82a70f6a1b3c30a42a38f6a1b3c15182e98c2a0b1e29c8533062e0a9e56e881104650a8e18b87b50d9e09340db82a70f8e17e415187fc854f0c5c28385d50b4216742e185c5057e13340648618854706ec39883110f6a1b3c15186f3019e0afc2d086a90ba90a8e3a6829b0a321ed4367812300c20a8c3bf82f1044606c430a42a386222b743da86cf103a283406a80c9036e2c8c140c2cd0d85093618b89ec8483111c498423f866e259c2df41039262040c22386f2844b18f4151813307d9040e0fc87c7044a16a43f481f90f8e110c0c4871308de))) (q (ReplayFast.packedGroup 6 0xb8e4c385d30a720f7a16ec5a708a6175a151c43d0e8a113436b8449000a1cd4121874d0b8216a439981290642065439b429d862e08a2121c4450e8610f43a2844d0dae11241cd80050e6a1ce434d84a108560114121874b053a148c39b85ab03121bda14ec5ff078a0f5a142c4751431090e250856d14ea017c3268821143108462e182078b8a0eb200dc01b0042081a0f9c2b512a1003e2bd800f0af1073e15a84168373177c2f08329093103f62888a4680b315a407e835e800b001402c811f888e110c0e7410782ce026a07ec18307c500163a18229000a0cb402c4005800a1d2c02c834f01fa216402c82ed054607cc02c40fd8d361ce438a832f0dee01640c7843b0e8a0844057c44b0dad0016002874d00b200ac3a185010a6a26e422e80af044e1c54332886f158a16941b78a7b058102be2e08059069e0b2c34d8b4f0a9628ec0b1832b0af615e4129800f814a0a12002c00f00b20ce41768677000a1b5c30588a10dee2c642918617023e165a007c107015e1d2c02c87390d361c540078a190f661bdc07bc31701fa03da007c0af00b219941e1874b0e2a143419c87390d3613ec29a832f158a0a342b783990dee0f2c29185f7116a003c25582110dad041e02c81b9020e07ce002860b0dae2c6437b410780b202bc3a581b9078e0eec19c829d15460b7c083800f8e2a1a6c3328535001d06e61dd80590a460ce430b88e30d8a0a74177873a81ef0c5c56e81f315720eb2057c0590e721a6c57d850b0dee03ec58c86d7065e001438a4059815e016428481bb0d3606e407b82ab050503de05780590a1206ec12180f683730b7405780590a1206ec1cd82e303720aac58042e38a1206ec39c869b0556228c15e82c3004a0abc158832f0c590b7605780590a1206ec34d844705560a46226828284e715b4274412d84be09541a94059825a02143a186d70e6e02bc39c869b089610fc3a2829100b212744f282728523112c39c869b08fa09ce35586f680b309cc09686d7010a113439b80af05961ce434d8059042a1d2a02cc44d0e7a10fc3a2844b0e861c5439b87390d36122c02c836f04731304279844d087e00ac1898877037e06dc0b2860d0cbe18fc1c8823589b208e426e4059887e1d143a1844b089a1cf424584c109e6102428c873700561ce434d8423047a0e7c02c838d05561aac37b80e709ba0a0c1b081d3036208d2139c12d010a1d0c36b843f0e8a113439e844b0e2a1cdc057802b05961ce434d8a1906fa11ec1ff82ab08460854062855f0e9613cc2608519057e0e7c0b28283055e0e340df860d09b2137431f823984ba0782096c71505e21cdc11c873d00c2090c09681f105ca0b5440d8220825b090c38a82390e7a018417881230e6e02bc34d84f3025a1d3406f841b04e60a0c0d8889704310a0e15e8b01159a0abc158802511e909ce03082f1163e00bc212804903a607a459d867d0e961464468412d8e2a00bc212804904721cf403082f10a4e0d0c43986770cfa04b4122c4370e85090e15580ae84731c5421e802e845316a4399420f892a0faa057c733015e16a43a1420d8812010a0ecc55303b20c8c5a885dd0bc9080e172838a815f1ccc22180ae83f715b43e540af810a0bac21b8745120623b40578108839f065436b41af88460dbc43b400f964a14140d7886f09aa293430485a5001d06be29a850f164a2934562852f088218620cdc0e701f20eda0c8c2030af5041e17786d6817702ec083841882db0d7c25780fa82d305b422d41118a320442096c381158d044e14d83f88187030c498410f8a7210ca061c4430b62030c21b87f0821309b408440c385d608e2057c2eb114d00c60828193024600c406f81128063030c01880f301c61ab408282f1030202ba061c02f00c210f43ab4031820a030c02d83c10186015417881ed0e6600c40f681c3045206ba061c2f1025a2c2408780c303220bc40828b090326026c0d58732822721cc3b3411180c20e9a082c43b005d030e35680af8fbe1cca023c4f313e500c606d86ac805f014c0178031008e2962056c02f022e0bc4366405391fa00ba018c005005e0bc408b887d02221acc01888fd020a0a0a018c2f1018600cc2b2800500a61d44018802b022e1304481805505e20a0c056816903a607b4111809b09de02bc28f83a0822300bc00280530ea200ac178890d03a607c4088838d13b504163a481f081870bc4505405385e2045c43e80051232282a023c2f1022e21f4002804700a624644a1873680a7011c08b800505e21d4401588fd11422de41214047822e0bc409180470b52037c4508102808f0bc408b812311fa22845bc82e30682026c0f8876300a60c4c02340538622037c3b34047830a1be2017c96d01860bc42938745008e030c17886850da20dac01782191212067c232835a805f1d14061868505e206ac01786ef0e1500be3a280c30d0a00bc0f8814100730d0c18383090dce066a017c047005e0dbc178829b007213cc260898f0999011e08980470fde0dd428c820d0185011e3a2804703e2030c17880db0d0a21cc0b989090fbe1a52023c5750226011c03080c305e2073c439808b0fbe07ec082869500d6014a0fdc1fb126d073e2ba8113008e01843b680c30742102c43941138186176c178820f10e6022c02d81130e8a1f7c5ae81cf0d29044e061887300b6) (q (ReplayFast.packedGroup 6 0x11ac18b82c70c290c2e3ce839300c20b9410188d10a810c1649480048397072c00242fd8ed200bc38d41d583aa24ca0b7c16f0009003e00786d885d30d941b484dc858b11042348a6e85470fc4002407f80a21d7200dc1bb003601fa150c36f06fa13342ae89a2853f1b0409f422f845e0012048c3930122146c0e985471125096e12d86dc853b10240fa85fc852f14f4002429392ca0012142c56d09421e42135c5a90db1096e135834f16d2096a135c0050b82037c2eb845d04d61b4c1aa831b0662292c13084d3142e047437042798b822d44191812084d71b7c34788c305d2096e54986d884530c4c2ea413b8276079c04d41fd8b5e256a0a9c153000900c6018874e83c3284c363419b802a002c009836c819b1bac22387e08157226408d40978a0e1d5a007c43f0ebe112c0e28751001e1d9c014c52303f9003e0e28751088e1d7421f875f089a1d5c225812301561d94225843f0ebe111c3ae844d0eae07840e280050052025c3b2854b000a1d4414b82010a6a17042d685db0bbe279c0b1831b001e0bb45bc816c801f1a7c007874e812f17042d68544805314d4225843f0ebe111c3ae844d0eae07842e085ad038a048c34f87171372117406683930856123424e85e30636025c4b9802907fe288204bc097085900a61c984ed12e628841be83a108462744014819b01fd03362a580cd065502ae2ed85690916060c1f1800508e602ac17e88ad01f502ae0558a13013507862798278838b07140f08766838b10fc3af844d0eae112c250842b038a08a437c831509421d4c2fc83550eca0c6c2b685f2845316bc250842b071a13cc26084d90a8e063416b41e184521c5c12d826b0df207840024279891614043b241e1889a1d5c22381e10eb909ae2e085ad089a1d5c21f844b0ea60c542fc8765081214642ea835906aa14b4299853904ea0c942c78add0a8e0f9c33c85de84b71704223875d0896117423e86f9062a175a121c973000908a6223875d089608a422e847d12ae0c5437c4229889a1d5c223875d0ea61a7c0a180050df207861308b7d0b7a108c1c0836083730a7c002416196fa1be2034c0690c3e0f7a08fc2a10009045620481f507c902b638e876b015a1b7a087c25b03c102be0be8160809300243bd4005860a02bc3a180050e8a043c0248737087e1b5c0c38242815f1eac002c11f022a00140248737030e02bc0dc8ba3060e0c240998841085e063c2b884ad04d623620dcc0490e6e0c6c199874d0b82001439a8129045104560dc86f6815f043c08a84430e8602bc121c29d0ded02be08a80490e6e061c05741b9853a043a08ac42500921cdc00287350b661a6c29185690e9a1d2c2e0824309de0a141c982e50e2a14d44dc81b90a8e09e44a3831b022a0014031c063060d09e61c989ce8373177c2f0857b02c6114413c867b03710a1627780050e6a152c14281db06150a162a584ef0092001439a869b0a6a2d3c194800f864e003a121c24300921cdc2b4874b0a461d34142838d15690a16121842b00921cdc2b4874b0a461d342e0848d1475090e02487370ad2148c1c9818f081a146c28b855107860c3416280c10859084e0f787d483fb185c0cb833c821f043c08fc7430092047c39b410f821e08a20d1c57510b214642c6410f821e1d2c58e80050e6a043c3a58ab9055a0afc15e802103460e6c02487370e721a6c46f85f9055606dc2e286f7079619c40c380c70dad043e2ba80050e6a0ab415e81b1057e068c087874d00921cdc33288590a320d4436b80cf0a161bda0d1c2a30e79043e0028735055a16cc39c869b010b170446185330a720af44ab82d3098e296c1d64049800a1cd404280490e9a0c840d1804904261d32024c085000a1cd41a787390d360a1408781fd063e0c74024874b097e14d428085f10a8e13942bc40498092090c39e810f08861d0c114844b0dae02140a080050e6a16cc39c869b103a283401081b10cca06dc28c80610c5a07cc0e9821d05261bba087c049021e1d1421f81890dad0aae29a850115dd043e1558743050a090c39e80050e6a16cc250810f085617dc3a5838d0726151c280891485570a1404284370e8a185c2b6874b0a6a14042ea859d0bb21074266428580920c6c21c818d03fb0214002873508861d0c0d1c7fb04510216024834f055608a43a1808508860622087c409050901261ad80490d36001439a87390dee16ac3a58315069e0a8c39e81fd08d6112c36b87730e9a0e641aa8359063e0c7408781a305021c5404e873300c20bdc426816703390e6627784f30a120e4c3ce805f0e2a2344350867c83fb0d6c151873d00921a6c00287350e721bdc2d5874b08120a140fe874c850b15b4250838b0c9a0a14021435b80921a6c00287350e721bdc2d5874b0e86021422180eb0e9a09162b6835a80931d1412286f70d36001439a87390b561d2c024846b11f60c6c190874d0ada1f2c279839880931d141cf873d062a10ec024835483470c54087866880931a6c00287350e7216ac3a5831506360c8418f831d0e9a043c2b687150f96068c02481110dad0e7e283869b0e720e661408228871715b430e435b8c2e0d4e0c9843886830c7448d4339863e0d5a040c31115560394469831f0101043e53185d916462b740874337873217da182c3050e790c2e2da848d09bd0c1622282a30e85) (ReplayFast.packedGroup 6 0x18fc1aa823506360e340f186d300a6044409e41e3800e1bf4189881d0dfe0b0c15f85a10d26175426581bb047104f621e870280430c1c1848163027a04e404d824f033e01bc0e14007853e1be401580030dfe001c11d8b23057a28344fb85a111721bec38885d5079e008427785090a0e1bd438186b703e2157c38980930e16151c2ef85b7041d008615e88b908ba0b0c0628003097a1c22003c6fd053e1be418c823b004206fc37d8331000d008614f86f90dfa2074010831900561bfc34983790ff61c4c18d831d036e0cc438881fb03c60e9a003c6ff0d261bd40f881b10e220dd4070821b05e21b4c0b2894f0d0606fc0db8b23076a001c01585c104f22f7c4ab855505fe0b320f1c641129e078c0f9433180061bfc29a88df16460aac2ec85c507960fac224839c86330a7c37c82010f450bfe22885de810f17042d6827912ae0c94337808708a21a1c2aa85de853f0bfc001c8cd000615d414f89b50dfe0cc42e08a5f0a6a2d3459c85d306321184328866d07d229dc2a48a3906e615e405283fc853f110c38988cd07821bf422386d3053e111c36986fb078a0f4c41543c19356058c22180fa86631404001420385ca0184101879d0a810a762e1853113c1000e19887110886000c222829d0e050cc638886fd0006106c075871308860cc402f856d0f221c9424f82931429001e389856d000d0916002823a8367038430341a183660abc15e40a1886e00ba001c00307821bf418982450baa168415e86930dfe01942ec808988da00b64a782108007110c4158245092e0f0437e84470da61be412285af0dfe1a4c37286fb079a0f4c05086f505ee07744b5808906b61304464802d0d16073c0d0800287a712342508a8d0e25028627b854709fe16bc050831b064217dc38943cd8b821c4c25083c592420f5a122c4370e16110c1e086fd088e1b4c20d853501d61c441228712853f0d0c37c82eb0612201c147835b110a0a7a1e0c00507810f0e4d5816301f50f0622386d2877f09c41eb42c185822b1438385d287770bb417043b78b820acc094870a85430c9c04d42919172208a0dac1b50f29090614882410ecd0a460ea8290846308c43ca42918542048c457844b088e1fa421f87f109161ed42ba824d103a0afc389818f0f2a0b0c59182908543048c457844b088e1fa421f87f10916130427980b7081203140678713031e11f43ca804308460d64057849d04ea0a8205bc4470fd2048c457844b016e0314067871308fa108c1c082610b7a0daa05bcb0d089615a43ca8123115e111c3f4843f0fe2122c3da86cf016e207415f82390b421f4a1dac16509020e9a1d4c34f055a135a1d3c621173a08421d2c02f0eed0e7e151814b045e08aa055c0ab04410e660d881c286ff005c39742bb89e6130426685d90baa0f2c1084291837606dc0df84c109e600ac02082b10f5e1834341863f06aa043e2ab810f09b502de01584f306262c8c2608041119221dc16182bd0a720d8c01282af016e055c14082910c59078600a81e083831c0c21e870a82ab0aec121815502660a8c0e0437b8a6a2aca0f0c01300160d84370400583c20012093c127000906ae0d580048227044c0024231846200121b2c705000901d603a800482ff05fc002405780ae00121adc91100090d4e3a08004833f067c00243518a9e001219ec37f00090cc62ac800486571664002432794260012191c7df00090c364a18004858f109c00242bb9722001214dc56b00090a66371800483bb0774002426184c200120e8c1d100090a3e4e8800485172424002425f8f320012127c5430009092e443800480d701ac0024249851e0012123c28b000901c60388004845b08b4002422b84920012112c24b000901ce039800480df01bc00241c9848e00120e1c24f000907064078004829714ec002413b83860012080c2990009038614d800480cf1f9c11286f10886019c0ca87928143209c31d810114360702033c2250de21f9c22184450f8a10dc3f786e50efa26d43fe8353094218d400b872f134213da00bc0170de2089400b86f100ce02843c982270efa052c1df40a18576005e05080170ec9021616682f480cf0214378806701421d92033c0850de2005e17b80050392244409d82c900ce03843a0801682770bdc0e489110592038400b822d0e82190c18682990275028606c879302961c443d886cb058e0652042c5af02961c443d886cb04561d940678317014202144618615056214e4299868d04650286115876501b21e4c0a58711062e2c643fe85230142052c38880cf117d08de0e480048457111c191406d80da00120a5c22b0de2052c112c4470fcd052e12f8225000a0d3c0a5823684bf08ac378825f0f250c8e2d487e685771bc412fc4470fce03642d4876484bb1d9406c87928457061c3c980d90eca077e4c08004835b0ccc1af41638456001205cc25d04be179a03ec1630c45006e2218449089602e40df84f309820aec591801b0bb2133422089fb0d91006e279802b0886112422580b905762c8c0df81b70362001400d82ad11d610ec29a8539064618b4042807d03e6198416981df072217140d681fc86471c7436f82e90f2e1ec403081d310b902e6156802b09e623ac260881910ee23241418023079a17341bd85a70cba02e406ec63101b9006e156802b11d6076c00d891c858f)))) (q (q (ReplayFast.packedGroup 6 0x43a05bc1230cd616a4007802b106e01dc225848d09421274006879b0b82178c18d824280ef041c3c2811f0cd6048c41b844b0f2e1ac408a811d0b52003c18982150f8a19342b680b700ee1dbc4cd842b04c20db208ac66b0b52048c41b844b022a0cd402281070f0a1e5c358800f042a0a143e24115820e1e140018315024620dc335811f085e112c23d800d0b82237c3e2840302ce0664053829707c20e0c2d480770ede10ac4cd811506d9041e3358123089620dc05e800d024a041c09ec3170041041e2e088df0f8a100c2b4818307c6063c07d81970006033c2ea881d0a5a1dbc08382ed047d047e091866b023e04962d4800e823f112c0918837094200342e085ad0946123422387970d620c4c10a80770f8a0a8c14b8403023e06ec39082cf03760c4c1ba85d5099608e208fc297062617042d685df0a8e163c2778282822b048c00783b9002208b41308003027e0c3c18d8aaa821f0cbc39040bd88960f0a014c44b0052048c2d4800f017a117423e800304762c5a05ec1230b52003c22584a1085e00a40878115017a108c1b782aa822b112c01484a1024616a4007810f08560e4c27c88df024616a400785af071a112c2d0859d057e0af426c80c5019e06c42a38423000617dc1c0836b04d202ba087c23b124202ba083c5950b2207fc200410385be0b840fb810681df128c46d40e9888e1c9a072c3731601034e5fe8750819700ac2dc874e818700ac52840c1829e1c6a05dc1cb058d02e6223895c81531024139409982be0032041c0610a3214541c982030c4e0f42039c45d08d6108c077800280af03a400dc31f11f5003600680830de50036006876700ae1cc40ea89750035015e006876700ae01ca03ec2610005015e0068767049a000c22187e9046200343b3824d000603bc00d800d0ece093400181d5040201f450687fb06fe09840d8831b13ae1a24038898500ad01f6006876703aa006c56f80e511a62a9c55c809914c9006e03e801b0e621dfc04181050de5020e225807d803600343b387b50d9e075403e86f304820dfc04187c702ca2ae44fb82ab11be253c1b882068107006c03e86f304820dfc1cd800d0ece1ed43678215049a06d203ec00d0ece01ce126804f8312000a012c47d0005006e039801b0de6090402787fc803701cc00d8024809f00343b3834f009d0096091800d0ece0d3c3da86cf126606ec582850916022c8c16182bd099e009415782b10a72055c3164073803606d2037c5091145006e006824d0ecd003600681f90f8d003600d800d0f2900860c78002801b0034498401b82061cc428485a90fd2111c37980c30efe006c3fe827f0042000c29a857f0f6a1b3c29a84470de6062414e8339088209ec1fd402180361ff42d487e9088e1bcc061877f0f6a1b3c2d5401b8b521fa408184470de6030c485877f0e620e6c28487b50d9e006c0108003062a11bc41a8add0bb2035c2cf81a50a7210dc06582110fe21084330836f072228a408a4021888e0624379401b8b520492006c443088e06543794007869e0be442587168007000c384806f000e1e8c37a800d0e22140400187090a6a27dc146886f0b9e16941604007801a001c00d86d305f205fc0ca86c7027a12ba00dc00700360c6c199832d0e260edc37d401b86120034003801b044e0bb416f807b03da05b445080c10071006e09188410df6112c0068711000e000c384807b00361c4c159870b085e10c422c86e7071a093c05f8ab508f610b4211836f04ce0f641cc8a028037003400385230d72006a006c00700061c242d483270df203ec006824508961b4a006c007064e000c38485a90df203ec00687130b821bfc349802104ae1bd43d185090505008600687130b82175429680030e1216a437c807d060e08bc1478309000e0c9c0dc808303860084345806b00e6105404d408380061c242d486f900fa0a3c1848575000e06c40e582bd0d160ea406083ba80fb001c1d88197000e0ec404e832d0df6003438985ad021e01f434985c10636178405c83ab075e1e7c2ba83a900061bfc247862905c609142e886d3058a02ec1c4400d801a1c2c21d81c080df16a437c400d800e0ccc00686f50a12001c2fd87cb0be213042a3806f0b5e20e426d86f901061bea037c0070bf61f2c2f8854703fa0e344dd80d3142a054420382a9001a1bd43d18a3510ee14b41b7859503fe02a41d0400d800e0a942fd81e3137600342538151142a06b414b811f00de085c0e1400d801a001a0f1c333000d07061e18006827b058c4d5410f800e0c6c19989470e25014e1e480588037148c28e80fa800f000c38485a9000e130427985af0dfa1bfc37c813d0626014c59181c1074e2b7c5ce864107ce1a040f189571172176415e8535037606dc1aa801b021d078e37e83130d261bfc1d3800709e6000c22e81e30b96095c107c2d30505078e00384c109e6000c38483a30999070637e86f906262c8c09e8007098213cc00186ff03c6070426685d907960faa0e0c6f9027a078c37e83131646000c37f852d0a6a14e438883eb12ae0a4438986f506aa15b418d8617036607020f1c0530dfa0c4c00384c10b5e000c38485c50bae117422985a7057206ba09ec0c500a71bf400384c109e616bc37f86930626207415f82c316461bec2d082af05621e8c0dd81bf11be253c30687110c0a) (q (ReplayFast.packedGroup 6 0x340588049098216bc040813b02261ef4130822d011a1f840f3805a811b2b8c2dd405b80ea003409d80e1011a151c26d81d30432086c02d8587013610e4482408d845a04ec0018075001a0384046809510ae17da04ac4a7014e0d94115408d813612a416b408180ee038434e80550396049c10c811309c2074c0f2811b0f7a023404a826f04da16ec3f0833511de0d9411580710339012607084c105e200bc059869d00aa072c10c811303a60e3c3de4039817e1ba404880b100ea00340248775016602042ba807500720032059c2f1027607a441f8173033d0206178869d00aa072c0d588b2809302c426084f30f421aec02482f70eba020400182610d3a166c02a81cb00e205e401b8b810179012616580b10f421aec059875d0102000c130869d0b3601540e58071017605e401b811b033e0122059c7a10d76043a058c4f301621d7417b811c816301d400687a10d760fbc054c2810005024605f86e900ea00341a780db0eea02dc17b875d015202c404880df00ed02a605f86e9016e0bdc3ae8075001a036c3ba834f015201dc07083750d5e037c34e886500aa072c40e821d01660eca054c0bf0dd202dc17b875d00ea003406d877501521e8435d808106a2000c34e859b00e201540e58179006e02f41ec8384816f02dc02a80ff00ea003406d8775069e02c4080807701be1d7408ec2371521037e03a800d0f421aec1a788650ff6283418d894f074e07ea05bc075001a036c3ba834f016e07ac06f869d020201dc07083750446092c0d8875d10ca2832080c075001a036c3ba87a10d76024408e40df816e07bc03a800d01b61dd43d086bb069e0d6c3ae80df00ee0204459800281bf03841ba8126816f02dc06f80ff86a21a7206fc075001a036c3ba87a10d760d3c0e5821901c2067c03b835b0eba02040018347105d02de03a800d01b61dd407f80df048e02da048c075001a1e8435d80810121037e06f821881ff022c080828b060a086434e80df836208dc3ae8a0d0622037c00140db85e207c443980db0116016c14583230d3902a603a800d00c20b94054877505e207c44398101044102a63d086bb069e02a403b80ff023b1d74087c1df0b56000a07fc34f015201dc03a800d0f421aec040800306a20fbc34e807101761bba054c075001a0d3c07081dd01521d74041843b0fc1037e19f89d6817f037c014807f069e12fc03b875d01fe0c1c05f8ba3021e097a05fc34f00ee00a43ae8075001a1e8435d8003062a16ac3ba872b06120c3434880bf0071043e23f870c81ff01d400687a10d7610e41a187750b5603a60c6800281bf00a403f8075001a112c2b640d984c21c344eb898306121a742418133053101d606f8029069e176c03f86030aea15f41a7807700fe15b400685c10eba01d429685d50ba60c5422e816e80eb1d741a7807700fe15b40068a93069e01dc3ae812301b2000c03f856d001a23ec19087750cd60d3c03b807f0ada00342e0875d0812037c09180d900060c542ea80750bad0366386847708fe05540f04075801a1e8435d845d0ba21c34001814311f60d64393831b04ea146411b80750486163c2b981c8818f15b40064029889600a4223844d087e03fc0044029888e00ac225843f089a00241a782b7005214d412e80c701d214cc29c831302ca120415e828311721a0c10883ad09e6043c22883590bbe09d4054800c818f047427984c1008100a6225844d001210fc22380c701b208545ef86bb0d7e00a400640c7818e0c4c11485c1001a29640fd411d8d76122c35f411580562662087c12d0aa9031e189802b09e613042ea85a1057e031c0208481057503a60dd8447087e113400480ff062600ac29c8533098e132c0b2810f0e5203a434b848b090208cc11c8211055a0b72087c313005613240b284c70a6614e4296844d001210242ba81b7037e06ec223843f01fe038428c81b30b1e15b42a3800d0b8209e435e85e112ae177c19285c908a2136c54d40ff862600ac1b187a10f4a0aac3d8848b081213cc43b81bb0e3a038428c89a9111a27ea062c4a1001902f60cf829a816f10e404d8139061102461f7800280b30b9c132805880c70244206831b00c501de033825c806b17042db4011862a000a004c0110f0a02f4006844b0cd6002423e800308ba048c2d48995001d0046225866b001201dc23a879b0246004400680c502490046225866b0012117423e8755000500263358123024a112c0048123118e004400686bd0f0a063c22581230012231c008800d0d7a1e1409e892f00050046091800900ee20dc335844b017a128419a842f0f0a0114420845b0f360cdc2d4831b0c4a003a004c66b0246049415b80350012004409180770cd60e1c211826101fd00d609180770cd61e5c35885a9001e02dc2118387003200d400180cf062e2b7408740c5824620dc22587970d6202f41c58785042a1f1201ac077018a1e6c33580b708460e1c01a8267024616a4007844b0f2e1ac40c78785042a1f1445a839e818b19ac05b842300ee0e1c00c81230b52003c41b844b089e127422d80c5020f04dc00140c58f2e1ac4067810e816f048c33585a9001e20dc03b87970d62031405b899b085619d4022801901f2000c083879b089e043e18b8615129206dc0b28b2308e219c2083c1230f2e19ac2d4800f062e17e43e286b1038e) (ReplayFast.packedGroup 6 0xf5c059815280bb10240b5814500d6029c02e80b102de0df414b83e081a703140b3864d017a05bc23a81690c56051205ec0b102f501760ac829302dd014605880eb02bd00460a180510dba111c04585a9002101460a180110b52050c008808b01a6031c3c98535088a1e1421b805107ea102c29a846f0a121e0435380391566174c4c3857f01360ddc2e2815b0d3101463c680510ed20bac4768a73017a0422028c78d0f0a11bc284878100722acc2e9836f06ee0844330839114520e4c028805c81a7022c4f88013818a064c01c80d9021d00463a881bb062e00440098ad30db9004e3a8831703762afc069808b0ea20c5c3c086a701ee1e4c00981bb035d034e3a883170f021a9c07b87930026031c21b80e50f1a1e14062820c8027031c3a880d308ea11ec50f89750ed20f5c06f801281731b5401480b90e2d00562848313037600a458286df0d1e0052076c1bb01d902fe05f80fe8287050c074812a812b169404a40e583761424072417386e60aaa061ca45027e030a076c313057a0b0c037841f117101b601c80ed00d9055e13880d981b2026a06dc0db02ad05c6054817e8017002c0214155836601840058155047904fe08b8166827304d409d812a826f04dc09c82a0825f04dc09c812b8072026a086c5470305018e0fa806282170c6c08740ed81b203b2042c085072103b6097830880db01b404d40d5801e22940ca875111f6013a042c65f0cc62a5c31b810a80a303ac480404d81da0b22024c2130d8d011e014831303762c1432c801580922e2c1414011809a1c6a005c295002a04fc095800b002a11d4023801101a5005600585850b02021420480c712bd002e063817b018e05f41ee800b029621b2005c14b0015004e05f8100802303ec06a81708017021406383dd001607d428c8a3f002205e40b8401187ba14b450f88c903762884008843700a1002e00a801300160dac0cd8396810b031c04284f30a0e142402f81730e4102160a5810d018e0f74042879b02fb115408d4085821a1ac43cb852d07ba1494023805f0f361d5c464844f027e06fc042410d821a002422286e9032a022a0bdc0c50235043623a83dd0296066c005801500261e6c07e810c80a70bcc02941718ad212e40b880fa82f30a5405b41778cd6265a023c0470a5a11744dc80b301f5011e2d4804702f20bdc17585250a8e0f740bb817b027e28c427b8a3e82f705e41ee848908ae05ea0bbc52d08ba05da0bdc3bf061105e6292858307ba05bc23a813f00a22fbc095c52d08ba218202cc44704b5011e02380590b5204ac0238179003202cc1eb412b808e05e4292858307ba287c22a8475025601420bcc5250b060f74296845d02de11544dc80af021d011e2c285250b020f74296845d02fa05ec0bc81d304de03ec0b78475174e16cc2a389b9008e017a0bdc17d0a4a160c2a383dd0a5a11740bd80fb02de11d40288ba7030a1c6c27b8176830b151c22380190daa060e27b805e82fb14b422e83d702f726e40594179846e086a0bbc9b900bd05d628c84090ad221220b9c3750236040425a81770a5505c605980fe82df078450f412b886e04aa0b4c17502d1032e06585e082db16a404540d180be03420b3c0c5085d03f6062842a81f307d41a6404d81f21b7428481bb009a03f4472808a81fb1a9c20d8282809b06ec28480f90dba1e0435382bd009a25d40d085a50562082c07e8b8b04a22eea07cc0f9029e013a07cc7810d4e0cba073c0e701f21aca0a8c0af020102ee04684cc80e305440978127020e0d4c3598071017603a404d4085862e2c8c30a8811036e02120b2c8910115057e25a81598296054a0abc0b3020105562048519008605ac035891f125a0df20a8c0e9077905364fd84c482830504243414582820662001c1590005050e0be8002827f11dc001413b82f2000a09cc17b000501b6036800280e301c400140f981f2000a09bc18b000504d60c280028267061c00140e781ce000a076c0ed000504be0998002825b05340014127826a000a08fc5db0af904762ed8602801b17dc006411b8bde0032087c5f3001904062f8800c81ff17d400640eb894a003206fc5670019036e1a2800c81b30d1c00640d58676003205fc349001902f61a5800c816f0ccc00640b38ac60032058c55b0019017e02f800c815f0d0c00640a98bf6003204ac1bb0581024618a8656811b0d8c1ce4009889a002200cc0eb0031022e00c878a8023117423e80110bb1012e025827c8103184c1ac407f815e000a03ac47b03c101ae24f800c80d311d40f0405b81aa0324338403d807a00fc48b86a280ab022c0cf806b0396070a01cc055001900de2218019869e02fc37480370e4e006403b8039000605c403f84bf031101560b1889c80730d3c00c8077006e1c9c05f86e900ea00343d086bb02e216ac3ae877505d60d0c293828f06b61a7200cc0370e4e01d40068019000600e403f856d08d60c543d08a6311f60c6c184812f003f05140a3801f15ba2c8c5ce806880731e8435d832e803300dc39380bf0dd201d400687a10d760d3c0a083ef04c200e434e81bb00322194024c2c310660af201cc07f0ada1d741ae80d8806f02fc374834f012213cc26080b1007201dc070804905ee1d7402d82610d3a166c02a81cb00e20a6c5c0803680b71e8435d80a880930d3c03b84f300ea))) (q (q (ReplayFast.packedGroup 6 0x2a405b835e807300e4009406980be004c03486d90dbe1a3c03a406985f2001c38e869700e9017e0978012807300e4363404980c20b94584863d009100de36d80290e9d00ae0358784803f10dc17e4017826a04ec04d40138022112c00f8013002201a401b806d00f216a436c8079002e13cc02f84ef00561b6c0f8809280570adc00b80e105960bec189868f0dbe0e9c189802b103a2f3c0d8894f0166086a03cc50709e604e404080890402021404885330a7210ec03c831515be0f7c31c831515be11ac47d8aa706b2130c04f8149028e02d409840858b521a7a040c31508d6024445c84c9057901e63cb830b0f4901b601b801701c2112404080790dbe1a3c036807504d501b620d826b0d1e14b4189806d050501e622480810a7214cc100813900f20214044c5a90061021618a835911f6094c2358aa715be13c4052809f096605240a3843b016a04c433f849a80f30c541ac88fb04a611ac00b820115be22e415e81b1011201e43cb80850ed501e61ef80750c9e01e41434089862a11ac01588b9057a06c400b80e111d601d43cb80610a32087421d81d30f4a0ba4041400180560e9c31780010362131c169803d0d62010410f4001857a0a0c16182b10001021617881128103106c040826b012204e2040c31313da17642ea81bf08d2117c2ce85c3017501b60d8806c80d3007c00880810aea12fc01b841b04d61a3c36f85010a6a0c4c4f682ab0baa2c7403481bf0b8a170c23486db011a098c0a84081827211ac14440658ba2172c12b401f8022004c00f82010dba110c0458065046e212c07a82c880cb1d4403287810d4e01d203bc8990da101ae041878c80cb04e436e40138026007e22580108027004c2d48065003e1b5434b871d0e2e01dc09c406991be2c7404785c508d20c7c040401f802616a403280130836004400f80230db1007e008841b00461d4c34f813908d60c5447d8add130e0d645318b9d04ee10cc0ae801e8047142418981bb13da14cc29c882305862c0456f82b11172008c1b183df08d60372032c0130022015c060405d8f021a9c03a875080af1e043538075112101460518208805b13040ed8a29039e0212009c08b088600460098010803704340804013807203ea008c01b005a004c008812300120e6c0a1831500ae005c07080c7001601a4028805c80af0aac1b185f8805b004c016826b0d1e1b7c03a8142805b006c008806500ae00c4061801b0626004c008820100d6005c063804f02aa00b4212813f015a1a8c03b402d818e03841d28395011202bc01680d107aa052c0f880991461022627984c10082022403b406b8556237c5568b1c80cb16a400940578036004c008804f062a01ac0638017055601941b1869f00ad01ae00d804f002201ac3a9869f0b5602c400b406b8036004c0088313009e019400b815500d6031407e80bd0c9a011404c819a80d701ac165803d00ea022621e879680d71e9435f806a80cb0aac58e88290d6900362a3800c805b017c1ba85928027006c0458011005a03140098065002e0384063800b02ed0196009801b0116111c008802d00ca022405f82d88113111c34780890db1019604580c500ca005c06380c9021e0c6c47d80e8811f0c4c3fd4065888e1b6c34786df0b56050a009c011003600b40458013018e019400b400b8812002c30340658a6a013c18a87ac805b022c03280c7002e00b421b80cc805b0284016408986260222016c0bf009a00b2032c065019a10dc04540658116028403240898a0214d40444065809e111403280bf002e07740474065809e0c542378445163a005c03284f301be023e21b87be80cb2c7400b80e1088a01942ec87570a5a181a032c313007a019459189e9011214e421b87770f4a08cc5e7408980ca27ec56685d901121752026c23705ee0132016c4670a6a14044fd8313007a019456688df011e00b2064c0c502f6055c08740b383a607ca00dc01b0b5202ca00dc6a70f021d4400d8075862e01d205cc3170a6a14044fb81b7037e0bd2059c08b17de10dc3c6819301de04aa057c05f065501b603681c2803701c4008c0110e36006c05c40a78052251200dc0110e36050c00d808b0d2e1c744a28077862a01d60728615036e06fc56e8b230ce2016c322406b862a20740728bcf0192253c56e8b230759006e00d80c700d60dfa00dc01b0e3201ac1bf84370e520314059406b862a1c740b985f8803711bc18a86970e3a16ac222837f014e1c82008c01100ee036c0a185a9003501a6204806b0c9a01a4021406b80d601d402e401b8a120c0400d82db04ba031c0698a4501b202bc0a882df0a8e28f402f401b862a006c0728a6312ea2b7459187530d3e10cc18e88fa81b701dc2d480da81cb11c427a40db8022050c16d825d018e02c206cc74f0d461dac19740b181b60f5a03bc08b00ee2734008808b088e01dc0a180bf0de2031c062810b11f501de058808b0022050c03b80c7017e019a03bc0b1011600440a1831508de02fc03b80d9014f10240c085d90a5a029a06fc05f171e03e206cc445086e1efc062896b01b21dbc1758479022e195430889bc81b3043408d40bf862a1e22058c011028602c418a80c7011603b403b84450ea617e2058c0110286022c18a846f01da1d4c22287570bb217e429680b100ed02ce1eb80b3017d02c62048181014f) (ReplayFast.packedGroup 6 0xc4c006812100360c6c16a86968037000c004802900460c4c29c85330a6a0034090831b010e255c04e83f30035006600b852d002a04dc29a82b704ba007400180c1029e003408f82cb0042006412d843d05f9007609b80030182003408f832b0a8e100409b8003018200342d680350f1a0d444b1831b0d4a081408c80550d65005609b8017000600342d680090116005426084f30032096c2d4843b0ebe045c483801d071a0c6c49584dc802b04dc006801700060024045801904b616a400a875f0c96134200ec00d0b82000c45281a90ebe12344b44017803a005c27984c1001a04dc00180090116006412d89b9155e01ca00ec01709e6130409b8003001a16b4004808b0a6614e400e814f0082011c5d5800d03b2000c1908a29172a28940258a9e803b04dc29a801709e60034001811f06fe007401e801f12ae0c4c0608449004314e4299852d001a16b400187850346151c0fe8a9f16cd007600681370032096c29a837f0a5a000c08f85ad0042007402680e10e9e0c844b185470b1a1464268401d826e00240b24017801a04dc00180090116005c0a7801d13722f7c2d4874f064212c40d4401d800604dc00b814f0012022c0128023175614e42998535001a16b40018509064222dc4b1848f14f2199c1d6834103ae096415a801d034d009609b85390a6614d400b800d0b5a000c0a785c10012022c01485a90e9e0c841ab80cb091e29e200bc13700060034004808b002e006412d80250056009c21d878d061610d2015cbdf0e35009e5ef800c804b003409b80030b5a00240458021009a1d443a7832108761d7c18580971372117c234807306de258c0a6825506ad005e09b800d0006047c296853506fe006412d8025004e00f400f8957062603041958401002d009e29a837f0a5a141c2648bd5001a000c08f832b0a8e00d40158bcf0ede020c3bb4025826e0034001811f0b5a0084195804d0a8e1d44445874e8043002409b89450115007e001846908be00342e080090a6601942e8820f0759006e001846908be00342e085ad0a6a14cc03284110e42000c006848d092218d439440198896000a00ac43b0005004e38b875f00261d5a004c4430007000c00a80090042022a00ac009009e003400a80588013002400ac32701f5002e4c8800c8013002400680030032022c00580150ea225dc00f40158e36048c1688237088a1e14089801506fd002e006800300321a9c3c0800b065e1d42005c0030116002c00ac1cd0019002e28482010012048c006800300321a9c3c0808b0b5a019c2e0846f01ae111421b87850f1a1b943b4802d00210026006800300b2022a001c027009e002c00d80270b52097400480310836080400a800d04b60094019802f0846099c03f80030492058c08381d0806716a4012807d02c2108c0748381077a049c1b04031804e006c00485a90ea2002c3c980250a1201f4073842306de01fc0748ac50492058c1de852d025a0892013c0090036003428480330b5201744618533006e00c401d803f004e1a7a01bc36300de1d4a018c00d0ce623ea005c039004a006c0068575023a14d42e080090a1208042d4800b0ea209fc018857f07ea010c02780e9091a0d5c1808a8b0636040c01b40398a6a003400d88c300670c5402b401b832a006a018c509001a152c4648191167500be03e816080370494004802103760c5c03780e505860af456e8b2306c6033c157868f00b5002e0048509001a17040dd8535012a21ba004c00d0012002c00d871b0a6a230c2d484288037006c005c0090016065401785a90ea21d4c34f80310b56013a017c195001a14d45ef86a7017201c2005c02f001600342d480390ea1002e0048535001a00bc5ef800a805f049400685c1001204f446f400980122514004802f0d2e1c74024402f80121b5401780a70e3500be004801b8d2e1c742d480330e2d00261bf800d01c216b400d80090a320184088823d071a0dbc01784eb07ad00be26084f310ee06c4479821c801300bc00d80090b52011400685c100a61af4031405380621d7c19080d4808b003402985c1008a017c03183210251018e3b586a30091017e00680310ea60de2029c315009d011600685ad098213cc0228041085612344a383210ed601243a74009803600242d486a70f021d44024c075009d00be00d837f01c20bc4017851900c2044c58f8077047900be00d802f084a0dfc1ca84e7005e10f4078401b801a002400d85a90073096c01481c480372244005c6a70f0201d40384009832a0dfc2b480e1001a17042d6800902ea20f4005400986fe006c02980090db1006e1bf801b0d1e1b7c019c0750041006e1a7801b054e1dac351807509ad006e3e780208027214c2b2820300660122008c2cb00c5003e225825a801b00442258013001a00440028443060500360068123001e003402f8b190021003600980110072006c03486d902e21d9409980b7051e1424235828d037a14d42208987001a0dea034c1bb162a04ba00dc01300361b6436f868f00ea04ba00dc0390a12004400982ef027211ac06c8987016e0a3c034801b0eca14d4146837b088206f4006c4430eba01ac268836f0736023421183c707ee05042bc8455001901ae07180f30d59006e05b80a9003501a60dd8b108073004c008805f08d601a401c86d90daa0c5c03d8b1d06fe)) (q (ReplayFast.packedGroup 3 0x1d940dc8757000e004c38b80610a320c9c0554011801a16b4008400f801e0056001800d138e0002007c003024a0f6a000c0090006003409b800106ce0da43c080190246003c3a98023022a1c7415681050ed5003e004813702d900060068001002a2f7c000800d026e170400b82cb0006053c060801b119206c400782fd05e2124421e8a3b0f0a044c3c9401b826e000c060814f001a170400b82cb03e2006417e8425092218042a38560803304dc007c003001e0032000c137002e003400a80190052096c00084f30035000600180090052008c006813704b60c4c2e08957003e112400086968037000c00480290046) (ReplayFast.packedGroup 2 0x28003001a1dcc0004005800e003c00480050115001e00385a9002a1d42003c007067a003a003c0151122003c001800d000211ac0058449087616a43ab875f0d3e1d3c3b28007040214244dc85330a72004451484f703b62a7c1c88553172a198c19483af0966029402840078002000c235800b0b52))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2292763 : (runProg 6 (evenMask 217) (s2292763,get4 s2292763 0) p2292763).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1.H2 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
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
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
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
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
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
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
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
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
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
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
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
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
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
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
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
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h22 h28 h44 h50 h58 h60 h62 h64 h80 h93 h94 h122 h188
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u60 Z3052 60)
  have u126 := (R u62 Z3158 62)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2292763 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z970,Z2049,(R (R Z3311 u124 124) u126 126)⟩,⟨(R u7 Z314 7),Z1201,Z2373,Z3820⟩,⟨Z493,(R Z1446 u124 124),(R u60 (R u50 Z2658 50) 60),Z3967⟩,⟨(R u80 Z791 80),Z1753,Z2886,Z4065⟩⟩,⟨⟨(R u1 Z43 1),Z1021,(R (R Z2142 u58 58) u170 170),Z3382⟩,⟨(R u7 Z340 7),Z1224,Z2414,Z3904⟩,⟨Z544,Z1560,(R u37 Z2712 37),Z3987⟩,⟨Z811,(R Z1866 u108 108),(R u57 Z2925 57),Z4085⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1112,(R u44 Z2234 44),Z3501⟩,⟨(R u65 Z424 65),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u57 (R u50 Z2490 50) 57),Z3924⟩,⟨Z652,(R u93 Z1591 93),(R (R Z2801 u114 114) u126 126),(R Z4007 u22 22)⟩,⟨(R Z885 u22 22),(R u101 Z1898 101),(R u62 (R u57 Z3106 57) 62),Z4107⟩⟩,⟨⟨Z187,(R u71 Z1161 71),(R u62 Z2335 62),Z3645⟩,⟨Z469,(R (R Z1390 u89 89) u123 123),Z2630,Z3947⟩,⟨(R u7 Z723 7),Z1659,Z2839,Z4027⟩,⟨Z938,Z1957,(R (R Z3233 u64 64) u191 191),Z4132⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R Z995 u28 28) u148 148),Z2054,Z3317⟩,⟨(R u71 Z319 71),(R Z1206 u22 22),(R Z2380 u126 126),Z3854⟩,⟨Z512,(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R u60 (R u50 Z2662 50) 60),Z3971⟩,⟨(R u80 Z797 80),(R Z1762 u114 114),Z2896,Z4069⟩⟩,⟨⟨(R u65 Z63 65),Z1050,Z2214,Z3388⟩,⟨(R u80 (R u71 Z365 71) 80),Z1228,Z2427,Z3910⟩,⟨(R u80 Z578 80),Z1572,(R u101 Z2742 101),Z3991⟩,⟨(R u65 Z840 65),(R Z1870 u108 108),(R u122 (R u121 Z2982 121) 122),Z4089⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1125,(R u60 (R u44 Z2240 44) 60),Z3524⟩,⟨Z446,(R (R Z1335 u89 89) u94 94),(R u50 Z2554 50),Z3930⟩,⟨(R (R Z678 u16 16) u142 142),Z1597,Z2808,(R Z4012 u22 22)⟩,⟨Z901,(R u37 Z1907 37),(R u57 Z3117 57),Z4114⟩⟩,⟨⟨(R (R Z270 u5 5) u22 22),(R u71 Z1169 71),(R u62 Z2343 62),Z3665⟩,⟨Z476,Z1422,(R Z2643 u113 113),Z3951⟩,⟨(R u80 (R u71 Z739 71) 80),(R u37 (R u1 Z1678 1) 37),Z2850,Z4035⟩,⟨Z945,(R u37 (R u7 Z1973 7) 37),Z3245,Z4139⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1001,Z2059,Z3322⟩,⟨(R u71 Z327 71),Z1213,Z2388,Z3896⟩,⟨Z523,Z1512,(R u60 Z2667 60),Z3976⟩,⟨(R u80 Z801 80),Z1787,Z2909,Z4074⟩⟩,⟨⟨(R u65 Z69 65),(R u93 Z1060 93),(R (R (R Z2220 u105 105) u108 108) u123 123),Z3420⟩,⟨Z387,(R u57 Z1245 57),(R u44 Z2436 44),Z3915⟩,⟨(R (R Z625 u5 5) u29 29),(R u93 Z1582 93),(R u62 Z2755 62),Z3998⟩,⟨Z864,(R u37 Z1885 37),(R u60 (R u57 Z3002 57) 60),Z4095⟩⟩,⟨⟨Z178,(R u7 Z1135 7),(R u37 Z2278 37),Z3602⟩,⟨Z454,(R (R Z1363 u28 28) u155 155),(R (R (R u50 Z2565 50) u58 58) u178 178),Z3938⟩,⟨Z683,Z1608,Z2821,Z4019⟩,⟨(R Z914 u114 114),(R u101 Z1932 101),(R u62 Z3178 62),Z4118⟩⟩,⟨⟨Z290,(R u71 Z1175 71),(R u62 Z2349 62),Z3692⟩,⟨Z480,Z1428,(R u50 Z2648 50),Z3956⟩,⟨(R u71 Z746 71),(R u50 Z1724 50),Z2857,Z4039⟩,⟨Z952,(R u101 (R u71 Z1999 71) 101),(R (R Z3259 u123 123) u125 125),Z4146⟩⟩⟩,⟨⟨⟨Z35,Z1017,Z2086,Z3328⟩,⟨(R u71 Z332 71),Z1220,Z2404,Z3900⟩,⟨Z535,(R (R Z1521 u22 22) u29 29),Z2692,Z3982⟩,⟨(R u80 Z805 80),Z1817,(R u57 Z2920 57),Z4080⟩⟩,⟨⟨Z88,Z1103,(R u44 Z2227 44),Z3449⟩,⟨(R u1 Z396 1),Z1296,(R u80 Z2465 80),Z3920⟩,⟨(R u93 Z637 93),Z1586,(R u62 (R u50 Z2770 50) 62),(R Z4003 u22 22)⟩,⟨Z878,(R u101 Z1891 101),(R u57 Z3012 57),Z4103⟩⟩,⟨⟨Z183,(R u7 Z1145 7),(R u101 Z2317 101),Z3632⟩,⟨Z459,Z1372,(R Z2615 u179 179),Z3942⟩,⟨(R Z703 u94 94),(R (R (R (R Z1632 u16 16) u28 28) u64 64) u160 160),Z2833,Z4023⟩,⟨Z924,(R u101 Z1937 101),(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190),Z4124⟩⟩,⟨⟨(R u7 Z303 7),Z1189,Z2362,Z3752⟩,⟨Z484,Z1437,(R u60 Z2652 60),Z3962⟩,⟨(R u80 Z785 80),(R u50 Z1732 50),(R (R Z2880 u64 64) u184 184),Z4043⟩,⟨Z964,Z2028,Z3298,Z4158⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z971,Z2051,(R (R Z3312 u124 124) u126 126)⟩,⟨(R u7 Z315 7),Z1202,(R Z2376 u126 126),Z3821⟩,⟨Z496,(R u93 Z1487 93),(R u50 Z2659 50),Z3968⟩,⟨(R u80 Z794 80),Z1756,Z2887,Z4066⟩⟩,⟨⟨(R u1 Z44 1),Z1022,(R (R Z2165 u105 105) u108 108),Z3384⟩,⟨(R u7 Z341 7),Z1225,Z2415,Z3905⟩,⟨Z546,Z1562,(R Z2722 u181 181),Z3988⟩,⟨(R u1 Z814 1),Z1867,(R u57 Z2926 57),Z4086⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1121,(R u60 (R u44 Z2235 44) 60),Z3505⟩,⟨(R (R Z436 u89 89) u105 105),(R (R (R Z1314 u28 28) u58 58) u154 154),(R u57 (R u50 Z2493 50) 57),Z3925⟩,⟨(R (R Z673 u16 16) u142 142),(R u93 Z1592 93),(R (R Z2804 u114 114) u126 126),(R Z4008 u22 22)⟩,⟨Z891,(R u101 Z1901 101),(R u62 (R u57 Z3110 57) 62),Z4109⟩⟩,⟨⟨Z188,(R u71 Z1163 71),(R u62 Z2339 62),Z3651⟩,⟨Z470,(R (R Z1391 u89 89) u123 123),Z2639,Z3948⟩,⟨(R u7 Z725 7),(R u37 (R u1 Z1666 1) 37),Z2841,Z4029⟩,⟨Z940,Z1958,(R (R Z3234 u64 64) u191 191),Z4133⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z996 u28 28) u148 148),Z2055,Z3318⟩,⟨(R u71 Z320 71),Z1209,(R Z2381 u126 126),Z3866⟩,⟨Z515,(R (R (R u93 Z1497 93) u94 94) u125 125),(R u60 Z2664 60),Z3972⟩,⟨(R u80 Z798 80),(R Z1763 u114 114),Z2906,Z4070⟩⟩,⟨⟨(R u65 Z65 65),(R u93 Z1051 93),(R (R (R Z2217 u105 105) u108 108) u123 123),Z3390⟩,⟨(R u71 Z366 71),Z1233,Z2430,Z3911⟩,⟨(R u80 Z583 80),(R Z1574 u29 29),(R (R Z2748 u113 113) u125 125),Z3992⟩,⟨(R u65 Z843 65),(R u37 Z1873 37),(R (R (R u122 (R Z2998 u114 114) 122) u124 124) u126 126),Z4090⟩⟩,⟨⟨Z160,(R Z1126 u94 94),(R u60 (R u44 Z2242 44) 60),Z3545⟩,⟨Z447,Z1341,(R u50 Z2560 50),Z3931⟩,⟨(R u80 Z679 80),Z1598,Z2811,(R Z4013 u22 22)⟩,⟨Z902,(R u37 Z1910 37),(R u62 Z3166 62),Z4115⟩⟩,⟨⟨Z285,(R u71 Z1171 71),(R u62 Z2345 62),Z3666⟩,⟨Z477,Z1423,(R (R Z2644 u113 113) u123 123),Z3952⟩,⟨(R u80 (R u71 Z740 71) 80),(R u101 (R u65 Z1692 65) 101),Z2853,Z4036⟩,⟨Z947,(R u37 (R u7 Z1974 7) 37),Z3247,Z4140⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1004,Z2061,Z3324⟩,⟨(R u71 Z328 71),Z1215,Z2392,Z3897⟩,⟨Z525,(R u62 Z1513 62),Z2679,Z3979⟩,⟨(R u80 Z802 80),Z1799,Z2910,Z4075⟩⟩,⟨⟨(R u65 Z70 65),(R u93 Z1064 93),(R (R Z2222 u105 105) u123 123),Z3424⟩,⟨(R u1 Z389 1),(R u57 Z1250 57),(R (R (R Z2459 u16 16) u64 64) u176 176),Z3916⟩,⟨(R u93 Z628 93),(R u93 Z1583 93),(R u62 (R u50 Z2758 50) 62),(R Z3999 u22 22)⟩,⟨Z866,(R u37 (R Z1888 u5 5) 37),(R u60 (R u57 Z3003 57) 60),Z4096⟩⟩,⟨⟨Z179,(R u7 Z1137 7),(R u37 Z2281 37),Z3604⟩,⟨Z456,(R (R Z1364 u28 28) u155 155),(R (R (R u50 Z2566 50) u58 58) u178 178),Z3939⟩,⟨Z685,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2824,Z4020⟩,⟨Z917,(R u101 Z1933 101),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190),Z4119⟩⟩,⟨⟨Z292,Z1177,Z2351,Z3701⟩,⟨Z481,Z1431,(R u60 (R u50 Z2649 50) 60),Z3959⟩,⟨(R u71 Z748 71),(R u50 Z1726 50),Z2858,Z4040⟩,⟨Z954,(R u101 (R u71 Z2000 71) 101),(R (R Z3260 u123 123) u125 125),Z4148⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1018,Z2117,Z3353⟩,⟨(R u71 (R Z333 u69 69) 71),Z1221,Z2408,(R Z3901 u22 22)⟩,⟨Z538,Z1553,(R (R Z2694 u114 114) u124 124),Z3984⟩,⟨(R u80 Z806 80),Z1818,(R u57 Z2922 57),Z4082⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1106,(R u60 (R u44 Z2229 44) 60),Z3488⟩,⟨(R u1 Z402 1),Z1305,(R u80 Z2476 80),Z3921⟩,⟨(R u93 Z641 93),Z1588,Z2783,(R Z4004 u22 22)⟩,⟨(R u50 Z879 50),(R u101 Z1892 101),(R u57 Z3013 57),Z4104⟩⟩,⟨⟨Z184,(R u7 Z1146 7),(R (R Z2325 u105 105) u125 125),Z3635⟩,⟨Z460,Z1373,(R Z2616 u179 179),Z3943⟩,⟨Z705,(R u80 Z1638 80),Z2834,Z4024⟩,⟨Z926,(R u101 Z1938 101),Z3211,Z4125⟩⟩,⟨⟨(R u7 Z304 7),Z1191,Z2366,Z3754⟩,⟨Z485,(R Z1443 u124 124),Z2654,Z3963⟩,⟨(R u80 Z787 80),Z1734,(R (R Z2881 u64 64) u184 184),Z4045⟩,⟨Z966,Z2031,Z3299,Z4161⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z992 u28 28) u148 148),Z2052,(R (R Z3313 u124 124) u126 126)⟩,⟨(R u7 Z316 7),(R Z1203 u22 22),(R Z2378 u126 126),Z3823⟩,⟨Z499,(R (R u93 (R Z1494 u89 89) 93) u94 94),(R u50 Z2660 50),Z3969⟩,⟨(R u80 Z795 80),(R Z1759 u114 114),Z2889,Z4067⟩⟩,⟨⟨(R u1 Z45 1),(R (R (R Z1044 u5 5) u22 22) u29 29),Z2170,Z3385⟩,⟨(R u7 Z344 7),Z1226,Z2418,Z3906⟩,⟨Z575,Z1563,(R u101 Z2729 101),Z3989⟩,⟨(R u1 Z828 1),(R Z1868 u108 108),(R u57 Z2927 57),Z4087⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R Z1123 u94 94),(R u60 (R u44 Z2237 44) 60),Z3506⟩,⟨Z440,Z1328,(R u57 (R u50 Z2497 50) 57),Z3926⟩,⟨(R (R Z675 u16 16) u142 142),(R u93 Z1594 93),(R (R Z2805 u114 114) u126 126),(R Z4009 u22 22)⟩,⟨Z892,(R u101 (R Z1904 u69 69) 101),(R u62 (R u57 Z3111 57) 62),Z4110⟩⟩,⟨⟨Z189,(R u71 Z1165 71),(R u62 Z2341 62),Z3661⟩,⟨Z472,(R (R Z1393 u89 89) u123 123),(R (R Z2641 u113 113) u123 123),Z3949⟩,⟨(R u80 (R u71 Z733 71) 80),(R u37 (R u1 Z1672 1) 37),Z2843,Z4030⟩,⟨Z943,(R u37 (R u7 Z1962 7) 37),(R (R Z3235 u64 64) u191 191),Z4135⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z999,Z2056,Z3319⟩,⟨(R u71 Z321 71),Z1210,Z2382,Z3868⟩,⟨Z520,(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R u60 Z2665 60),Z3973⟩,⟨(R u80 Z799 80),Z1765,Z2907,Z4071⟩⟩,⟨⟨(R u65 Z66 65),(R u93 Z1054 93),(R (R Z2218 u105 105) u108 108),Z3412⟩,⟨(R u80 (R u71 Z368 71) 80),(R u57 Z1239 57),Z2432,Z3912⟩,⟨(R Z596 u108 108),(R u93 Z1580 93),Z2753,Z3994⟩,⟨(R u65 Z849 65),(R u37 Z1879 37),(R u60 (R u57 Z3000 57) 60),Z4093⟩⟩,⟨⟨Z161,(R Z1127 u94 94),(R u60 (R u44 Z2243 44) 60),Z3550⟩,⟨Z450,Z1355,(R (R (R u50 Z2562 50) u58 58) u178 178),Z3932⟩,⟨(R u80 Z680 80),Z1604,Z2815,(R Z4016 u22 22)⟩,⟨Z904,(R u37 Z1911 37),(R u62 Z3167 62),Z4116⟩⟩,⟨⟨Z287,(R u71 Z1172 71),(R u62 Z2346 62),Z3668⟩,⟨Z478,Z1425,(R (R Z2646 u113 113) u123 123),Z3953⟩,⟨(R u71 Z742 71),(R u101 (R u65 Z1698 65) 101),Z2855,Z4037⟩,⟨Z948,(R u101 (R u71 Z1988 71) 101),Z3257,Z4142⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1005,(R u57 Z2067 57),Z3325⟩,⟨(R u71 Z330 71),Z1217,Z2394,Z3898⟩,⟨Z526,(R u62 Z1516 62),Z2680,(R Z3980 u22 22)⟩,⟨(R u80 Z803 80),Z1813,Z2911,Z4078⟩⟩,⟨⟨(R u65 Z71 65),(R u93 Z1067 93),(R u44 Z2224 44),Z3427⟩,⟨(R u1 Z392 1),(R u57 Z1251 57),Z2463,Z3918⟩,⟨(R u93 Z631 93),Z1584,(R u62 (R u50 Z2764 50) 62),(R Z4000 u22 22)⟩,⟨(R u50 Z868 50),(R u101 Z1889 101),(R u57 Z3010 57),Z4101⟩⟩,⟨⟨Z181,(R u7 Z1139 7),(R u101 Z2304 101),Z3610⟩,⟨Z457,(R (R Z1365 u28 28) u155 155),(R (R (R u50 Z2567 50) u58 58) u178 178),Z3940⟩,⟨Z687,(R (R (R (R Z1629 u16 16) u28 28) u64 64) u160 160),Z2829,Z4021⟩,⟨Z919,(R u101 Z1934 101),(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190),Z4122⟩⟩,⟨⟨Z293,Z1182,Z2356,Z3703⟩,⟨Z482,Z1432,(R u50 Z2650 50),Z3960⟩,⟨(R u71 Z749 71),(R u50 Z1728 50),Z2859,Z4041⟩,⟨Z958,Z2011,(R Z3262 u123 123),Z4149⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1019,(R u44 Z2128 44),Z3357⟩,⟨Z334,Z1222,Z2409,(R Z3902 u22 22)⟩,⟨Z540,Z1558,(R (R Z2697 u114 114) u124 124),Z3985⟩,⟨(R u80 Z808 80),Z1847,(R u57 Z2923 57),Z4083⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1108,(R u60 (R u44 Z2231 44) 60),Z3495⟩,⟨(R u65 Z415 65),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u80 Z2477 80),Z3922⟩,⟨(R u93 Z644 93),Z1589,Z2795,(R Z4005 u22 22)⟩,⟨(R u50 Z880 50),(R u101 Z1895 101),(R u57 Z3014 57),Z4105⟩⟩,⟨⟨Z185,(R u7 Z1148 7),Z2329,Z3641⟩,⟨Z462,(R Z1388 u89 89),(R Z2618 u179 179),Z3945⟩,⟨(R u7 Z719 7),(R u80 Z1642 80),Z2836,Z4025⟩,⟨Z932,(R u101 Z1939 101),Z3225,Z4130⟩⟩,⟨⟨(R u7 Z306 7),Z1199,Z2368,Z3756⟩,⟨Z486,(R Z1444 u124 124),(R u60 Z2655 60),Z3965⟩,⟨(R u80 Z788 80),Z1749,(R (R Z2884 u64 64) u184 184),Z4046⟩,⟨Z968,Z2033,Z3300,Z4164⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z994 u28 28) u148 148),Z2053,(R (R Z3316 u124 124) u126 126)⟩,⟨(R u7 (R Z317 u5 5) 7),(R Z1205 u22 22),(R Z2379 u126 126),Z3824⟩,⟨Z503,(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R u60 (R u50 Z2661 50) 60),Z3970⟩,⟨(R u80 Z796 80),(R Z1761 u114 114),Z2890,Z4068⟩⟩,⟨⟨(R u65 Z62 65),(R (R (R Z1047 u5 5) u22 22) u29 29),Z2188,Z3386⟩,⟨(R u80 (R u71 Z362 71) 80),Z1227,Z2420,Z3909⟩,⟨(R u80 Z577 80),Z1571,(R u101 Z2736 101),Z3990⟩,⟨(R Z833 u145 145),(R Z1869 u108 108),(R (R (R u57 Z2929 57) u58 58) u185 185),Z4088⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R Z1124 u94 94),(R u60 (R u44 Z2239 44) 60),Z3522⟩,⟨Z443,(R u122 Z1329 122),(R u50 Z2548 50),Z3929⟩,⟨(R (R Z676 u16 16) u142 142),(R u93 Z1595 93),Z2806,(R Z4010 u22 22)⟩,⟨Z895,Z1905,(R u57 Z3116 57),Z4113⟩⟩,⟨⟨Z247,(R u71 Z1167 71),Z2342,Z3663⟩,⟨Z473,Z1421,(R (R Z2642 u113 113) u123 123),Z3950⟩,⟨(R u80 (R u71 Z736 71) 80),(R u37 (R u1 Z1677 1) 37),Z2847,Z4033⟩,⟨Z944,(R u37 (R u7 Z1971 7) 37),(R (R Z3236 u64 64) u191 191),Z4136⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1000,Z2057,Z3321⟩,⟨(R u71 Z322 71),Z1212,Z2385,Z3895⟩,⟨Z522,(R (R u93 (R Z1499 u89 89) 93) u125 125),Z2666,Z3975⟩,⟨(R u80 Z800 80),Z1773,Z2908,Z4072⟩⟩,⟨⟨(R u65 Z68 65),(R u93 Z1058 93),(R (R (R Z2219 u105 105) u108 108) u123 123),Z3415⟩,⟨(R u80 (R u71 Z369 71) 80),(R u57 Z1244 57),Z2435,Z3913⟩,⟨Z599,(R u93 Z1581 93),(R u50 Z2754 50),Z3995⟩,⟨(R (R Z859 u89 89) u113 113),(R u37 Z1880 37),(R u60 (R u57 Z3001 57) 60),Z4094⟩⟩,⟨⟨Z163,(R Z1128 u94 94),Z2276,Z3551⟩,⟨Z452,(R (R Z1362 u28 28) u155 155),(R (R (R u50 Z2563 50) u58 58) u178 178),Z3937⟩,⟨(R u80 Z682 80),Z1606,Z2817,Z4017⟩,⟨Z907,(R u37 Z1913 37),(R u62 Z3168 62),Z4117⟩⟩,⟨⟨Z289,(R u71 Z1174 71),(R u62 Z2348 62),Z3670⟩,⟨Z479,Z1426,Z2647,Z3955⟩,⟨(R u71 Z745 71),Z1712,Z2856,Z4038⟩,⟨Z950,(R u101 (R u71 Z1997 71) 101),(R (R Z3258 u123 123) u125 125),Z4143⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1011,(R u57 Z2074 57),Z3327⟩,⟨(R u71 Z331 71),Z1219,Z2401,Z3899⟩,⟨Z529,(R u62 Z1519 62),Z2683,Z3981⟩,⟨(R u80 Z804 80),Z1814,(R u57 Z2919 57),Z4079⟩⟩,⟨⟨Z87,(R Z1072 u69 69),(R u60 (R u44 Z2226 44) 60),Z3430⟩,⟨(R u1 Z395 1),Z1288,Z2464,Z3919⟩,⟨(R u93 Z635 93),Z1585,(R u62 Z2767 62),(R Z4002 u22 22)⟩,⟨(R u50 Z873 50),(R u101 Z1890 101),(R u57 Z3011 57),Z4102⟩⟩,⟨⟨Z182,(R u7 Z1143 7),(R u101 Z2311 101),Z3613⟩,⟨Z458,(R (R Z1366 u28 28) u155 155),Z2594,(R Z3941 u22 22)⟩,⟨(R u80 Z693 80),(R (R (R (R Z1631 u16 16) u28 28) u64 64) u160 160),Z2830,Z4022⟩,⟨Z922,(R u101 Z1936 101),(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190),Z4123⟩⟩,⟨⟨(R Z295 u69 69),Z1187,Z2359,Z3746⟩,⟨Z483,Z1434,(R u50 Z2651 50),(R Z3961 u22 22)⟩,⟨(R u71 Z751 71),(R u50 Z1729 50),Z2863,Z4042⟩,⟨Z961,Z2025,(R (R Z3263 u123 123) u125 125),Z4152⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z1020,Z2135,Z3380⟩,⟨(R u7 Z337 7),Z1223,Z2411,Z3903⟩,⟨Z541,Z1559,(R u37 Z2703 37),Z3986⟩,⟨(R u80 Z809 80),(R Z1865 u108 108),(R u57 Z2924 57),Z4084⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1109,(R u60 (R u44 Z2233 44) 60),Z3500⟩,⟨(R u65 Z418 65),(R (R (R Z1311 u28 28) u58 58) u154 154),(R Z2482 u108 108),Z3923⟩,⟨(R Z647 u69 69),(R u93 Z1590 93),(R (R Z2800 u114 114) u126 126),(R Z4006 u22 22)⟩,⟨(R u50 Z884 50),(R u101 Z1896 101),(R u57 Z3015 57),Z4106⟩⟩,⟨⟨Z186,(R u7 Z1149 7),(R u62 Z2332 62),Z3644⟩,⟨Z467,(R (R Z1389 u89 89) u123 123),(R Z2619 u179 179),Z3946⟩,⟨(R u7 Z722 7),(R Z1654 u94 94),Z2837,Z4026⟩,⟨Z935,(R u101 Z1941 101),(R (R Z3232 u64 64) u191 191),Z4131⟩⟩,⟨⟨(R u7 Z312 7),Z1200,Z2370,Z3757⟩,⟨Z487,(R Z1445 u124 124),(R u60 Z2656 60),Z3966⟩,⟨(R u80 Z790 80),Z1751,(R (R Z2885 u64 64) u184 184),Z4049⟩,⟨Z969,Z2048,Z3310,Z969⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2292763 ok2292763)
