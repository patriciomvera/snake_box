import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2488235 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3522861) (lf 155653) (lf 155653)) (lf 11208532131) (lf 12550856863) (lf 1876069)) (node (node (lf 1433759) (lf 3277151) (lf 1433759) (lf 1433759)) (lf 58827831894059) (lf 119310502125705) (lf 68726792429645)) (node (node (lf 117110136283269) (lf 102265050841116) (lf 117110136283269) (lf 117110136283269)) (lf 16174686383) (lf 1531272257522515988) (lf 679987)) (node (lf 18143888236557) (lf 35737953558581) (lf 15101288661) (lf 3285391))) (node (node (node (lf 78582687194285503361908741) (lf 3277113) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 55528894275589) (lf 12953559217) (lf 1062975421309026468)) (node (node (lf 14026940553) (lf 3424615) (lf 14026940553) (lf 14026940553)) (lf 24741897609229) (lf 1925339) (lf 132507057627309)) (node (node (lf 118207768879251) (lf 105565196386356) (lf 118207768879251) (lf 118207768879251)) (lf 3557187603) (lf 119311441748119) (lf 8523849851)) (node (lf 2080595991) (lf 33539064504349) (lf 1008926177527169180) (lf 3195149))) (node (node (node (lf 1188963496839159812) (lf 3211591) (lf 1188963496839159812) (lf 1188963496839159812)) (lf 125906229436549) (lf 112713432342661) (lf 130857387704486)) (node (node (lf 1220629) (lf 3359091) (lf 1220629) (lf 1220629)) (lf 8707709976289488486540) (lf 53331750395977) (lf 132507192090855)) (node (node (lf 84628054252200188107210772) (lf 116561118134336) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 31339638579237) (lf 48934106505241) (lf 2072701)) (node (lf 53328528777241) (lf 106115557187757) (lf 140202833862871) (lf 3424537))) (node (node (node (lf 42334217805837) (lf 3277139) (lf 42334217805837) (lf 42334217805837)) (lf 1035927981531652258) (lf 14362935495) (lf 15906726059)) (node (node (lf 46732801122309) (lf 3539325) (lf 46732801122309) (lf 46732801122309)) (lf 1433767) (lf 1728595) (lf 132507192107185)) (node (node (lf 1269787) (lf 1835104) (lf 1269787) (lf 1269787)) (lf 103366241058964) (lf 1008925627905638552) (lf 8523849793)) (node (lf 123708011454621) (lf 139100905971885) (lf 15101272225) (lf 3178785)))) (node (node (node (node (lf 1335429) (lf 3375413) (lf 1335429) (lf 1335429)) (lf 11476983971) (lf 17114259631) (lf 13134568226422340206660)) (node (node (lf 3288473613) (lf 3440993) (lf 3288473613) (lf 3288473613)) (lf 10994736881380318601250) (lf 972891882211819716) (lf 110016382146554406048989228)) (node (node (lf 1237015) (lf 139648446742556) (lf 1237015) (lf 1237015)) (lf 16174686381) (lf 14564368595) (lf 2056371)) (node (lf 10478020865789331144716) (lf 1405154423445291032) (lf 14698586269) (lf 3416479))) (node (node (node (lf 10000375941) (lf 3473723) (lf 10000375941) (lf 10000375941)) (lf 15369281699) (lf 46734412161093) (lf 1892455)) (node (node (lf 7674638256168252833928) (lf 3359083) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 59926403915789) (lf 5167947789) (lf 139104127393965)) (node (node (lf 100615985488019) (lf 125356405981236) (lf 100615985488019) (lf 100615985488019)) (lf 3959840803) (lf 122609976533143) (lf 8523833403)) (node (lf 10805829783) (lf 68723570860061) (lf 53332690034775) (lf 3244303))) (node (node (node (lf 10268778629) (lf 3408201) (lf 10268778629) (lf 10268778629)) (lf 56628003266595) (lf 125908377247941) (lf 62129454243941)) (node (node (lf 29139004465171) (lf 3506547) (lf 29139004465171) (lf 29139004465171)) (lf 3288719403) (lf 62127843385361) (lf 132507192058031)) (node (node (lf 84122774184073) (lf 138551351017536) (lf 84122774184073) (lf 84122774184073)) (lf 11363464596172608782372) (lf 53332287234073) (lf 139105000063164)) (node (lf 53330676293657) (lf 103916399665309) (lf 140202699579551) (lf 3195163))) (node (node (node (lf 95117487743109) (lf 3424597) (lf 95117487743109) (lf 95117487743109)) (lf 11879620745) (lf 48933166964745) (lf 9224444023324234498218)) (node (node (lf 99516339626131) (lf 3211649) (lf 99516339626131) (lf 99516339626131)) (lf 35737416622125) (lf 6107619411) (lf 1085498367919390896)) (node (node (lf 10404224882845128286226) (lf 2064508) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 65424633159703) (lf 8255168603) (lf 8389533793)) (node (lf 123708011454609) (lf 9298023808194401632412) (lf 6913040483) (lf 3178789)))) (node (node (node (node (lf 872488965) (lf 3506485) (lf 872488965) (lf 872488965)) (lf 8338730055520019054755) (lf 1144019870952112286) (lf 13134568224772871192612)) (node (node (lf 3288604689) (lf 3375461) (lf 3288604689) (lf 3288604689)) (lf 129205167038635) (lf 972891882211819656) (lf 139104127639781)) (node (node (lf 47832447000599) (lf 109962706092076) (lf 47832447000599) (lf 47832447000599)) (lf 12953460881) (lf 119311307415701) (lf 137454121795762)) (node (lf 12684894365) (lf 12685107371) (lf 15101239453) (lf 3490053))) (node (node (node (lf 13221666949) (lf 3408193) (lf 13221666949) (lf 13221666949)) (lf 12148121765) (lf 46734143692805) (lf 108203214782563847118798918)) (node (node (lf 82814444134824463330082835) (lf 3309933) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 130304812916909) (lf 1712333) (lf 1957999)) (node (node (lf 819742003801809042) (lf 139650057355316) (lf 819742003801809042) (lf 819742003801809042)) (lf 12148170899) (lf 999917878962077846) (lf 16980599019)) (node (lf 14966579351) (lf 35738221912093) (lf 69825498701855) (lf 3440913))) (node (node (node (lf 110511187435657) (lf 3162443) (lf 110511187435657) (lf 110511187435657)) (lf 1324114368627269666) (lf 954875284611965060) (lf 1925227)) (node (node (lf 29139004497941) (lf 3187075) (lf 29139004497941) (lf 29139004497941)) (lf 11142328842871013457958) (lf 123709085556881) (lf 140203773452463)) (node (node (lf 88520954912905) (lf 131954818023496) (lf 88520954912905) (lf 88520954912905)) (lf 11363464596172608667668) (lf 123709622509769) (lf 8523735135)) (node (lf 106113677910169) (lf 139100906021021) (lf 1843297) (lf 3391773))) (node (node (node (lf 918820095555379332) (lf 3359063) (lf 918820095555379332) (lf 918820095555379332)) (lf 11141415048) (lf 99135164195684672269221896) (lf 68726792478821)) (node (node (lf 99516339658901) (lf 102264782405656) (lf 99516339658901) (lf 99516339658901)) (lf 62126769446957) (lf 14698586323) (lf 974947)) (node (lf 102815008792731) (lf 93696104703966975552176150) (lf 1827035) (lf 1729451533659799616)) (node (lf 8265006124671624773776) (lf 12953542815) (lf 6913024035) (lf 3260711)))) (node (node (node (node (lf 2483134469) (lf 3424567) (lf 2483134469) (lf 2483134469)) (lf 55528894275619) (lf 1581121) (lf 125909316706469)) (node (node (lf 10805715085) (lf 3506533) (lf 10805715085) (lf 10805715085)) (lf 1053944579064422562) (lf 876635) (lf 132507057823949)) (node (node (lf 10256777031044749778962) (lf 1409068) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 8855301943827497320592) (lf 103367511432038939215151174) (lf 7986798679)) (node (lf 12684861581) (lf 35738222026797) (lf 16980287693) (lf 3383707))) (node (node (node (lf 13745036271621) (lf 3547567) (lf 13745036271621) (lf 13745036271621)) (lf 15369412773) (lf 55531042021381) (lf 108203214782563297027211302)) (node (node (lf 14161191059) (lf 3342703) (lf 14161191059) (lf 14161191059)) (lf 130304812884109) (lf 1941709) (lf 69826438324327)) (node (node (lf 1253401) (lf 109963645616186) (lf 1253401) (lf 1253401)) (lf 12550824099) (lf 48934106603593) (lf 17114816731)) (node (lf 35736342749213) (lf 68723570810925) (lf 12913288357932669026334) (lf 3227927))) (node (node (node (lf 1155085) (lf 3293515) (lf 1155085) (lf 1155085)) (lf 12282355879) (lf 56630687899719) (lf 109412288176133265261609002)) (node (node (lf 46732801155093) (lf 3416479) (lf 46732801155093) (lf 46732801155093)) (lf 16040468655) (lf 132506252353681) (lf 1974385)) (node (node (lf 972865490711134356) (lf 131955623329876) (lf 972865490711134356) (lf 972865490711134356)) (lf 103366241173668) (lf 123709622493337) (lf 17114718431)) (node (lf 106113677893785) (lf 106115557073053) (lf 15101321433) (lf 3522845))) (node (node (node (lf 385055) (lf 3490135) (lf 385055) (lf 385055)) (lf 32438747504683) (lf 99135754527527676485861384) (lf 62129722662989)) (node (node (lf 117110136316053) (lf 131951596797976) (lf 117110136316053) (lf 117110136316053)) (lf 11879702701) (lf 14698569875) (lf 1007699)) (node (lf 981871590655615122) (lf 12282388631) (lf 14967070931) (lf 3219847)) (node (lf 2886000675) (lf 17114341559) (lf 15772475619) (lf 3309867))))) (node (node (node (node (node (lf 286725) (lf 3359023) (lf 286725) (lf 286725)) (lf 11476967587) (lf 17114292407) (lf 57731139264581)) (node (node (lf 11678236816) (lf 3318163) (lf 11678236816) (lf 11678236816)) (lf 58827831861283) (lf 119311039013061) (lf 68726792429613)) (node (node (lf 6641530511650192507012) (lf 105563585773596) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 132504104607919) (lf 12544182333624451366932) (lf 13651140118577370775602)) (node (lf 85835946946058649289785356) (lf 31339772813337) (lf 16980386011) (lf 3293443))) (node (node (node (lf 10000343173) (lf 3359035) (lf 10000343173) (lf 10000343173)) (lf 10773348923200854310916) (lf 12953559201) (lf 125909249589412)) (node (node (lf 11879587985) (lf 3457383) (lf 11879587985) (lf 11879587985)) (lf 59926403964965) (lf 15705260236) (lf 139104127590605)) (node (node (lf 100615985504407) (lf 109963242962996) (lf 100615985504407) (lf 100615985504407)) (lf 3959873587) (lf 122610110881991) (lf 8389615723)) (node (lf 6375596059) (lf 68723570860085) (lf 1135030266031079580) (lf 3244301))) (node (node (node (lf 1188989885118226436) (lf 3260743) (lf 1188989885118226436) (lf 1188989885118226436)) (lf 8412526040113556504708) (lf 125908377215173) (lf 127008761233574)) (node (node (lf 15944596496403) (lf 3391859) (lf 15944596496403) (lf 15944596496403)) (lf 8707709974640019669132) (lf 62127843418185) (lf 140203907735787)) (node (node (lf 84628054252196339615170568) (lf 125357211287616) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 31339638579221) (lf 53332287332425) (lf 1711436586065690684)) (node (lf 35736342732817) (lf 106115557187741) (lf 123710025162911) (lf 3490073))) (node (node (node (lf 9887797112474236461060) (lf 3342675) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 11879637157) (lf 15436677319) (lf 16040943843)) (node (node (lf 86321931657363) (lf 3359103) (lf 86321931657363) (lf 86321931657363)) (lf 16040452263) (lf 5839167571) (lf 132507057660081)) (node (node (lf 32437673631771) (lf 1867876) (lf 32437673631771) (lf 32437673631771)) (lf 1499191) (lf 1008925627905540248) (lf 8523751521)) (node (lf 106113677861009) (lf 139100905971869) (lf 15101206689) (lf 3359011)))) (node (node (node (node (lf 1335443) (lf 3391797) (lf 1335443) (lf 1335443)) (lf 12013854883) (lf 17114259615) (lf 13134568226422340206628)) (node (node (lf 2214731785) (lf 3490145) (lf 2214731785) (lf 2214731785)) (lf 102816082665643) (lf 7969930299079227113608) (lf 132507057873125)) (node (node (lf 30238247673875) (lf 98967589650476) (lf 30238247673875) (lf 30238247673875)) (lf 106114751766673) (lf 117112149942421) (lf 1859795)) (node (lf 10478020867438799912972) (lf 1531963) (lf 16980336797) (lf 3424517))) (node (node (node (lf 11074117765) (lf 3522875) (lf 11074117765) (lf 11074117765)) (lf 99517413499043) (lf 55530505183301) (lf 57731273482279)) (node (node (lf 1204243) (lf 3441003) (lf 1204243) (lf 1204243)) (lf 90671650296583557193433100) (lf 7315496973) (lf 8855504637150434525356)) (node (node (lf 118208171532435) (lf 131953475846196) (lf 118208171532435) (lf 118208171532435)) (lf 12282405043) (lf 999917878962176198) (lf 8255266875)) (node (lf 1319071) (lf 35738221977645) (lf 69825498701915) (lf 3260687))) (node (node (node (lf 110511187370117) (lf 3424585) (lf 110511187370117) (lf 110511187370117)) (lf 56628540137507) (lf 117111747289221) (lf 57731273498697)) (node (node (lf 46731190509587) (lf 3539315) (lf 46731190509587) (lf 46731190509587)) (lf 3154468903) (lf 123709085556937) (lf 140203907735727)) (node (node (lf 119307280507029) (lf 139650862661696) (lf 119307280507029) (lf 119307280507029)) (lf 11363464596172608782356) (lf 123709622509781) (lf 2089087)) (node (lf 87046201075363972919820304) (lf 139100906021045) (lf 1008928926708973726) (lf 3244315))) (node (node (node (lf 95118293082253) (lf 3473749) (lf 95118293082253) (lf 95118293082253)) (lf 96768164659336) (lf 57729259986953) (lf 1941613)) (node (node (lf 117108525670547) (lf 3244417) (lf 117108525670547) (lf 117108525670547)) (lf 62125695688749) (lf 5839151123) (lf 132507124760752)) (node (node (lf 10404368998033204142098) (lf 2080894) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 11437233557518980268054) (lf 6376087579) (lf 8389533761)) (node (lf 7084274890716363292816) (lf 9298010295745849426076) (lf 7181475939) (lf 3227941)))) (node (node (node (node (lf 1409359877) (lf 3522869) (lf 1409359877) (lf 1409359877)) (lf 1351717) (lf 1144019870952046750) (lf 13134568226422339960868)) (node (node (lf 5436088337) (lf 3391845) (lf 5436088337) (lf 5436088337)) (lf 837765199746654370) (lf 972891882211803272) (lf 130307900350637)) (node (node (lf 47832446984211) (lf 116559775957036) (lf 47832446984211) (lf 47832446984211)) (lf 16174817457) (lf 14295802005) (lf 8523800679)) (node (lf 103914386137229) (lf 9224218816401005428890) (lf 16980385997) (lf 3514795))) (node (node (node (lf 13221798021) (lf 3440961) (lf 13221798021) (lf 13221798021)) (lf 11611185285) (lf 55530236715013) (lf 108203214782563847118798886)) (node (node (lf 10134659219) (lf 3211631) (lf 10134659219) (lf 10134659219)) (lf 103915460010125) (lf 1679557) (lf 62129856929895)) (node (node (lf 963857191877664914) (lf 102266795671606) (lf 963857191877664914) (lf 963857191877664914)) (lf 12550856883) (lf 999917328870719638) (lf 16980599003)) (node (lf 1826975) (lf 68723839311917) (lf 69825364451415) (lf 3490065))) (node (node (node (lf 13490069641) (lf 3195211) (lf 13490069641) (lf 13490069641)) (lf 11745419427) (lf 1026932878649892996) (lf 7315742763)) (node (node (lf 46731190542357) (lf 3219847) (lf 46731190542357) (lf 46731190542357)) (lf 11879702699) (lf 132506252353737) (lf 1080995317913796782)) (node (node (lf 119307280490633) (lf 1638472) (lf 119307280490633) (lf 119307280490633)) (lf 103915996995733) (lf 123709622509721) (lf 14093884496544902529118)) (node (lf 123705863954585) (lf 106115557138605) (lf 6510338129) (lf 3440925))) (node (node (node (lf 918828892453707908) (lf 3408215) (lf 918828892453707908) (lf 918828892453707908)) (lf 11812520072) (lf 99135754491495030974873608) (lf 59930565189677)) (node (node (lf 117108525703317) (lf 105563317338136) (lf 117108525703317) (lf 117108525703317)) (lf 62125695672337) (lf 14295916691) (lf 974931)) (node (lf 102814874558611) (lf 11437512781245968597014) (lf 1794259) (lf 3162371)) (node (lf 8265006124671490523280) (lf 17114341563) (lf 15504023779) (lf 3309863)))) (node (node (node (node (lf 4630618117) (lf 3473719) (lf 4630618117) (lf 4630618117)) (lf 29140078338053) (lf 4362575929) (lf 130307497435301)) (node (node (lf 11879456909) (lf 3539301) (lf 11879456909) (lf 11879456909)) (lf 1417261) (lf 181426532859980) (lf 132507057823917)) (node (node (lf 10256777044239291965458) (lf 138550008840236) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 3691421747) (lf 103367511432038939215151126) (lf 7986798647)) (node (lf 6936696433977169445004) (lf 35738222026781) (lf 14295867549) (lf 3178761))) (node (node (node (lf 40133315338245) (lf 3178821) (lf 40133315338245) (lf 40133315338245)) (lf 15369281669) (lf 11953940561512800755716) (lf 131407143526567)) (node (node (lf 12013723795) (lf 3375473) (lf 12013723795) (lf 12013723795)) (lf 6936768500368374268044) (lf 1679501) (lf 69826438291503)) (node (node (lf 48930482233353) (lf 1523770) (lf 48930482233353) (lf 48930482233353)) (lf 12550824083) (lf 48934106603545) (lf 17114816699)) (node (lf 53328528793629) (lf 68723570810909) (lf 12913288357382577635358) (lf 3277079))) (node (node (node (lf 24740152582149) (lf 3342667) (lf 24740152582149) (lf 24740152582149)) (lf 15503581351) (lf 179226167279687) (lf 16040960235)) (node (node (lf 29139004465157) (lf 3441021) (lf 29139004465157) (lf 29139004465157)) (lf 11745452199) (lf 1080987069898653896) (lf 7584211053)) (node (node (lf 972861642219094152) (lf 1736788) (lf 972861642219094152) (lf 972861642219094152)) (lf 103366241173652) (lf 119311307448473) (lf 140204511707358)) (node (lf 123705863938201) (lf 139101174472877) (lf 15101321425) (lf 3440927))) (node (node (node (lf 148437157003280) (lf 3539287) (lf 148437157003280) (lf 148437157003280)) (lf 32438613270563) (lf 114912455614661) (lf 62129722662957)) (node (node (lf 99516339626117) (lf 1245208) (lf 99516339626117) (lf 99516339626117)) (lf 106114751783085) (lf 981902380739747986) (lf 1007667)) (node (lf 981886983952629915) (lf 100617327796375) (lf 14967070875) (lf 3227907)) (node (lf 6644097059) (lf 17114341551) (lf 15504007331) (lf 3391789))))) (node (node (node (node (node (lf 141839281831940) (lf 3457327) (lf 141839281831940) (lf 141839281831940)) (lf 12013838499) (lf 17114292399) (lf 59930162520101)) (node (node (lf 1187857) (lf 3342687) (lf 1187857) (lf 1187857)) (lf 10994520702001000833058) (lf 114912455598217) (lf 59930162339885)) (node (node (lf 7822122132367603810436) (lf 1277980) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12953460909) (lf 1531270608053633044) (lf 2056419)) (node (lf 10477894764999764770828) (lf 35737953558553) (lf 15101288605) (lf 3326211))) (node (node (node (lf 11074084997) (lf 3391803) (lf 11074084997) (lf 11074084997)) (lf 11611185315) (lf 106115489988768) (lf 1062975421309026468)) (node (node (lf 14027071633) (lf 3506535) (lf 14027071633) (lf 14027071633)) (lf 59927477723179) (lf 1679437) (lf 139104127590573)) (node (node (lf 118208171548823) (lf 116560312827956) (lf 118208171548823) (lf 118208171548823)) (lf 3691405347) (lf 122610110881943) (lf 8389615707)) (node (lf 6375596055) (lf 33539064438813) (lf 1135026967093543068) (lf 3162383))) (node (node (node (lf 84122371432581) (lf 3293511) (lf 84122371432581) (lf 84122371432581)) (lf 1368103) (lf 117111478853765) (lf 130857387475110)) (node (node (lf 29138736029715) (lf 3424627) (lf 29138736029715) (lf 29138736029715)) (lf 8707709976289488437388) (lf 62128917192777) (lf 132507192090799)) (node (node (lf 84628054252200188107210760) (lf 131954281152576) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 31339638464533) (lf 53332287332377) (lf 16980598973)) (node (lf 53328528777233) (lf 139101174472891) (lf 140202833862815) (lf 3522841))) (node (node (node (lf 9887797121270329483268) (lf 3375445) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 11208532105) (lf 15436792007) (lf 16040943787)) (node (node (lf 99516071190675) (lf 3383707) (lf 99516071190675) (lf 99516071190675)) (lf 1958063) (lf 6107603027) (lf 132507124990160)) (node (node (lf 32437539397651) (lf 1884262) (lf 32437539397651) (lf 32437539397651)) (lf 31339772698647) (lf 1008925627771322520) (lf 8523751489)) (node (lf 123705863905425) (lf 139100905906333) (lf 1013431976446263456) (lf 3391779)))) (node (node (node (node (lf 10872832132) (lf 3424565) (lf 10872832132) (lf 10872832132)) (lf 15235080355) (lf 864793395251757214) (lf 107598382910851810972958756)) (node (node (lf 3288473609) (lf 3514795) (lf 3288473609) (lf 3288473609)) (lf 129204361732267) (lf 936859236700815496) (lf 139104396091627)) (node (node (lf 47830433718291) (lf 102266124582956) (lf 47830433718291) (lf 47830433718291)) (lf 132504104607917) (lf 14564368581) (lf 1859763)) (node (lf 10537361557) (lf 11585104750433446281258) (lf 15101239501) (lf 3449251))) (node (node (node (lf 13221601413) (lf 3350935) (lf 13221601413) (lf 13221601413)) (lf 125905692565667) (lf 42336097181701) (lf 57731273252903)) (node (node (lf 1543675923) (lf 3506539) (lf 1543675923) (lf 1543675923)) (lf 90673421238059478307651620) (lf 12249124497688531337228) (lf 9298240007368015970476)) (node (node (lf 118209782145171) (lf 1474612) (lf 118209782145171) (lf 118209782145171)) (lf 12550840499) (lf 999917878962176150) (lf 8255135803)) (node (lf 1302683) (lf 35738221977629) (lf 69825498701911) (lf 3293455))) (node (node (node (lf 13490004101) (lf 3457353) (lf 13490004101) (lf 13490004101)) (lf 56628540203047) (lf 125908377182341) (lf 62129454243913)) (node (node (lf 46732801122323) (lf 3252619) (lf 46732801122323) (lf 46732801122323)) (lf 7449468971) (lf 132505178579145) (lf 140203773485287)) (node (node (lf 88520954929289) (lf 116561655005256) (lf 88520954929289) (lf 88520954929289)) (lf 11363446580124630417428) (lf 119311441764553) (lf 8523833455)) (node (lf 88521357631641) (lf 103916399599773) (lf 1144037465621479582) (lf 3277083))) (node (node (node (lf 95118293049477) (lf 3490133) (lf 95118293049477) (lf 95118293049477)) (lf 11812520100) (lf 57729259970569) (lf 62129722712165)) (node (node (lf 117110136283283) (lf 94568200896536) (lf 117110136283283) (lf 117110136283283)) (lf 62126769446959) (lf 12470404365078758055954) (lf 132506990543024)) (node (node (lf 10404369013426501148690) (lf 139654889193596) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 11437512781245968695334) (lf 6107586587) (lf 8389402689)) (node (lf 8264866511433774596240) (lf 12953542839) (lf 6778806307) (lf 3211559)))) (node (node (node (node (lf 2483101701) (lf 3359031) (lf 2483101701) (lf 2483101701)) (lf 29140078338083) (lf 1144019870683611294) (lf 130307497681093)) (node (node (lf 82209907429036952849055752) (lf 3424613) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1053937981860438178) (lf 745549) (lf 139104127639725)) (node (node (lf 47832447049751) (lf 125355869110316) (lf 47832447049751) (lf 47832447049751)) (lf 16174686353) (lf 972894631594852500) (lf 8523800663)) (node (lf 10537312397) (lf 1548349) (lf 15101173917) (lf 3522821))) (node (node (node (lf 7231862348606289805445) (lf 3473729) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 15369347237) (lf 55531042086981) (lf 108203214755541699262988326)) (node (node (lf 10403094675) (lf 3285391) (lf 10403094675) (lf 10403094675)) (lf 130304812884133) (lf 15906480325) (lf 69826572574823)) (node (node (lf 963870386419859607) (lf 1490998) (lf 963870386419859607) (lf 963870386419859607)) (lf 12282388643) (lf 1777753) (lf 16980598971)) (node (lf 1318945) (lf 68723839311901) (lf 52232909938719) (lf 3358995))) (node (node (node (lf 13490135177) (lf 3244363) (lf 13490135177) (lf 13490135177)) (lf 12282290339) (lf 1026937276964839556) (lf 7449960491)) (node (node (lf 29138736029701) (lf 3375485) (lf 29138736029701) (lf 29138736029701)) (lf 11879702695) (lf 123709085524113) (lf 1144046262788374702)) (node (node (lf 720660063086346376) (lf 138551887888456) (lf 720660063086346376) (lf 720660063086346376)) (lf 99517816152213) (lf 119311441666201) (lf 17114816751)) (node (lf 123708011454623) (lf 106115557138589) (lf 6510338081) (lf 3473693))) (node (node (node (lf 253969) (lf 3424599) (lf 253969) (lf 253969)) (lf 11812503688) (lf 99135754527523827993837576) (lf 68726792478765)) (node (node (lf 99516071190661) (lf 116558433779736) (lf 99516071190661) (lf 99516071190661)) (lf 62126769446929) (lf 14698602707) (lf 974899)) (node (lf 120409073885339) (lf 11437512780695877238806) (lf 2056411) (lf 3187075)) (node (lf 1335331) (lf 12953510063) (lf 15772459235) (lf 3195179)))) (node (node (node (node (lf 2483200005) (lf 3506487) (lf 2483200005) (lf 2483200005)) (lf 55528894341157) (lf 4362477601) (lf 129757741859012)) (node (node (lf 10805715081) (lf 3359079) (lf 10805715081) (lf 10805715081)) (lf 26941055131661) (lf 1794253) (lf 139104396091597)) (node (node (lf 87421443301523) (lf 100067638165556) (lf 87421443301523) (lf 87421443301523)) (lf 3959857203) (lf 103367511405016791359471638) (lf 7986667575)) (node (lf 1302559) (lf 68723839311931) (lf 16980287645) (lf 3211529))) (node (node (node (lf 40133852209157) (lf 3195205) (lf 40133852209157) (lf 40133852209157)) (lf 99517413499013) (lf 11953940565911115702276) (lf 131407143297191)) (node (node (lf 14161207443) (lf 3408241) (lf 14161207443) (lf 14161207443)) (lf 8707709976289488486564) (lf 15906480269) (lf 13503521126143666995246)) (node (node (lf 84626873552489231146975240) (lf 138550948364346) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 6863008549520194945170) (lf 53332287348809) (lf 16846250171)) (node (lf 18143888220177) (lf 68723570745373) (lf 123710025195735) (lf 3375385))) (node (node (node (lf 24740957921293) (lf 3440973) (lf 24740957921293) (lf 24740957921293)) (lf 15503646887) (lf 179227241021511) (lf 15906726115)) (node (node (lf 46731190509573) (lf 3473789) (lf 46731190509573) (lf 46731190509573)) (lf 1433771) (lf 1008921229187940496) (lf 111225344864161882050265136)) (node (node (lf 972865490711134344) (lf 1753174) (lf 972865490711134344) (lf 972865490711134344)) (lf 99517749035156) (lf 123709622395033) (lf 8523849841)) (node (lf 106113677893777) (lf 139101174472861) (lf 123710025113761) (lf 3490079))) (node (node (node (lf 1302673) (lf 3211615) (lf 1302673) (lf 1302673)) (lf 58827831877675) (lf 119311039013063) (lf 68727060930605)) (node (node (lf 117108525670533) (lf 94568469331996) (lf 117108525670533) (lf 117108525670533)) (lf 132503030849709) (lf 1744981) (lf 811091)) (node (lf 981886983952621714) (lf 12282290327) (lf 14698569883) (lf 3252619)) (node (lf 6644129827) (lf 17114341535) (lf 15772442787) (lf 3440941))))) (node (node (node (node (node (lf 1204357) (lf 3178801) (lf 1204357) (lf 1204357)) (lf 15235063971) (lf 17114292383) (lf 59930162274341)) (node (node (lf 1140957193) (lf 3408225) (lf 1140957193) (lf 1140957193)) (lf 10994736874783114616866) (lf 119311039013001) (lf 68726792233005)) (node (node (lf 7822230220957683957892) (lf 138548935098396) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 11879686289) (lf 1531272257522401300) (lf 2056403)) (node (lf 10478020867438799962132) (lf 35737953542169) (lf 16980336853) (lf 3350935))) (node (node (node (lf 13221568645) (lf 3440955) (lf 13221568645) (lf 13221568645)) (lf 12148056227) (lf 1613893) (lf 129757741613220)) (node (node (lf 14027202705) (lf 3539303) (lf 14027202705) (lf 14027202705)) (lf 59926672416781) (lf 7315497029) (lf 130307497500845)) (node (node (lf 118209782161559) (lf 123157382692916) (lf 118209782161559) (lf 118209782161559)) (lf 3691405331) (lf 119311441649815) (lf 8389615675)) (node (lf 10551960966121102983190) (lf 68723570860077) (lf 1826911) (lf 3211535))) (node (node (node (lf 9731907717) (lf 3375433) (lf 9731907717) (lf 9731907717)) (lf 30239724199971) (lf 125907571875973) (lf 1071983720075411622)) (node (node (lf 46730922074131) (lf 3473779) (lf 46730922074131) (lf 46730922074131)) (lf 1433647) (lf 53331750363153) (lf 140203907735783)) (node (node (lf 84628054252200188107194376) (lf 1572928) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 93089501971846011145191444) (lf 48933972287513) (lf 16980484285)) (node (lf 53330676293661) (lf 103916399665325) (lf 140202699612375) (lf 3162395))) (node (node (node (lf 86321394720901) (lf 3391829) (lf 86321394720901) (lf 86321394720901)) (lf 11879637129) (lf 1646665) (lf 16846250155)) (node (node (lf 117108257235091) (lf 3408255) (lf 117108257235091) (lf 117108257235091)) (lf 1450033) (lf 5704933395) (lf 132507124990128)) (node (node (lf 50031738724379) (lf 1966192) (lf 50031738724379) (lf 50031738724379)) (lf 30239992635415) (lf 1794139) (lf 8523620417)) (node (lf 123708011454617) (lf 7084401006900703232156) (lf 1859683) (lf 3522851)))) (node (node (node (node (lf 1089541) (lf 3473717) (lf 1089541) (lf 1089541)) (lf 12013887651) (lf 1144019870952112302) (lf 13134550210374361710628)) (node (node (lf 5435957257) (lf 3539297) (lf 5435957257) (lf 5435957257)) (lf 102815948431523) (lf 972888033719779464) (lf 132507057873069)) (node (node (lf 30238650343447) (lf 105564659515436) (lf 30238650343447) (lf 30238650343447)) (lf 132503030833297) (lf 14564368533) (lf 1728691)) (node (lf 12684861595) (lf 11585104750433446281242) (lf 16980386005) (lf 3482023))) (node (node (node (lf 11074183301) (lf 3375425) (lf 11074183301) (lf 11074183301)) (lf 125906229436579) (lf 55531042054213) (lf 61029808136231)) (node (node (lf 1812127763) (lf 3539307) (lf 1812127763) (lf 1812127763)) (lf 90673421238059478307602444) (lf 14027432133) (lf 9298226494919463764140)) (node (node (lf 118209782210711) (lf 138550545711156) (lf 118209782210711) (lf 118209782210711)) (lf 12148170915) (lf 972895731106496662) (lf 17114833147)) (node (lf 1302679) (lf 68723839311925) (lf 53332690001951) (lf 3326223))) (node (node (node (lf 10268844169) (lf 3490121) (lf 10268844169) (lf 10268844169)) (lf 1324087980348203042) (lf 1026937276964864197) (lf 62129454227529)) (node (node (lf 15944596496389) (lf 3449251) (lf 15944596496389) (lf 15944596496389)) (lf 7449468967) (lf 132506252353741) (lf 140203773485231)) (node (node (lf 119307280507017) (lf 125357748158536) (lf 119307280507017) (lf 119307280507017)) (lf 11363464594523139899412) (lf 119311441764505) (lf 8523833439)) (node (lf 123705863954589) (lf 139100906021037) (lf 1144036915530088606) (lf 3326235))) (node (node (node (lf 112711552966797) (lf 3539285) (lf 112711552966797) (lf 112711552966797)) (lf 96768164659336) (lf 99135754527527676485877828) (lf 62129722712109)) (node (node (lf 86321931657349) (lf 98966247473176) (lf 86321931657349) (lf 86321931657349)) (lf 35737416605713) (lf 14430150867) (lf 1007735)) (node (lf 87421711769747) (lf 11437512781245968695318) (lf 8255135771) (lf 7584096321)) (node (lf 8265006124671624773784) (lf 12953542831) (lf 7181492323) (lf 3227943)))) (node (node (node (node (lf 4630585349) (lf 3408183) (lf 4630585349) (lf 4630585349)) (lf 55528357404707) (lf 1144016572148727966) (lf 130307497681061)) (node (node (lf 9731940489) (lf 3457381) (lf 9731940489) (lf 9731940489)) (lf 1053944579064430763) (lf 876621) (lf 139104396091621)) (node (node (lf 10256632915856673923090) (lf 131952938975276) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 132504104607889) (lf 1761367) (lf 8523800631)) (node (lf 12684861589) (lf 35738222026805) (lf 16980385949) (lf 3547567))) (node (node (node (lf 1122313) (lf 3522881) (lf 1122313) (lf 1122313)) (lf 12148056197) (lf 46734412128261) (lf 108203214782563847118569510)) (node (node (lf 12013707411) (lf 3309935) (lf 12013707411) (lf 12013707411)) (lf 130303739076749) (lf 13758931085) (lf 62129856897071)) (node (node (lf 963870386419851410) (lf 105565599039546) (lf 963870386419851410) (lf 963870386419851410)) (lf 12282388627) (lf 53332287348821) (lf 17114816747)) (node (lf 18144022470681) (lf 33538661785629) (lf 12913153249393756520478) (lf 3211543))) (node (node (node (lf 900803498022609028) (lf 3260747) (lf 900803498022609028) (lf 900803498022609028)) (lf 15503515811) (lf 1630279) (lf 8255266859)) (node (node (lf 46730922074117) (lf 3391869) (lf 46730922074117) (lf 46730922074117)) (lf 1450159) (lf 132505178546321) (lf 1144045712696983726)) (node (node (lf 7969714099905612644488) (lf 125358553464916) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 103915996881045) (lf 123709622493385) (lf 17114816735)) (node (lf 88521223381137) (lf 139101174472885) (lf 12986944728738332016672) (lf 3490077))) (node (node (node (lf 385041) (lf 3473751) (lf 385041) (lf 385041)) (lf 1400875) (lf 99135754527527676485877768) (lf 68727060930661)) (node (node (lf 117108257235077) (lf 125354526933016) (lf 117108257235077) (lf 117108257235077)) (lf 11216124826914795126800) (lf 14430134419) (lf 1007715)) (node (lf 120409073868947) (lf 12282388647) (lf 1794203) (lf 3195139)) (node (lf 2885984291) (lf 12953510047) (lf 15369789603) (lf 3260715)))) (node (node (node (node (lf 4630814725) (lf 3522871) (lf 4630814725) (lf 4630814725)) (lf 55528357404677) (lf 11806208974138999439392) (lf 129757741858980)) (node (node (lf 11879456905) (lf 3408231) (lf 11879456905) (lf 11879456905)) (lf 59926672416811) (lf 1925325) (lf 139104396091565)) (node (node (lf 100615582834835) (lf 102266661453876) (lf 100615582834835) (lf 100615582834835)) (lf 3557187619) (lf 103367511432038939215052822) (lf 2056315)) (node (lf 2214846491) (lf 33539064504365) (lf 16980222109) (lf 3178765))) (node (node (node (lf 40133852274697) (lf 3227973) (lf 40133852274697) (lf 40133852274697)) (lf 125906229502117) (lf 125907840344261) (lf 130857387704518)) (node (node (lf 7748434236364146507923) (lf 3482023) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 8707655931444491223180) (lf 1712209) (lf 13503584177088541573166)) (node (node (lf 84628054144109948558278664) (lf 109964048269376) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 1482805) (lf 53332287348761) (lf 16846119099)) (node (lf 35736342732825) (lf 106115557187765) (lf 140202833862875) (lf 3408153))) (node (node (node (lf 24740957888517) (lf 3457357) (lf 24740957888517) (lf 24740957888517)) (lf 127005875298467) (lf 127008023060679) (lf 16846266603)) (node (node (lf 46732801187861) (lf 3506557) (lf 46732801187861) (lf 46732801187861)) (lf 16040452267) (lf 1080978823225868432) (lf 132507192107217)) (node (node (lf 972865490711117960) (lf 125359358771296) (lf 972865490711117960) (lf 972865490711117960)) (lf 846776247694688404) (lf 1008925627905638600) (lf 8523849825)) (node (lf 123705863938193) (lf 103915996946589) (lf 15101272273) (lf 3522847))) (node (node (node (lf 1433745) (lf 3244383) (lf 1433745) (lf 1433745)) (lf 32438747488291) (lf 114912455614601) (lf 62129722466349)) (node (node (lf 117110136348821) (lf 98966515908636) (lf 117110136348821) (lf 117110136348821)) (lf 12953460911) (lf 1531272257522516036) (lf 811059)) (node (lf 1286173) (lf 100617260679318) (lf 16846119067) (lf 3260675)) (node (lf 87650737709102135901454371) (lf 12550856879) (lf 1053968771944571042) (lf 3457325))))))
set_option maxRecDepth 524288 in
private def p2488235 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xda2142c28900ea01dc01c89ff06ca02340458013002e000c0008893112e1e243c7883110d6107c1cd88bd050923de49f8923122223c6182823104d523be03b849500ea00e400a8013002e000c000880f10221e3c3c9889710da18443298287117b1fd43bc87b71436046224ac0030bd217ac1288287092a1fb232bc9190cae1e66118892c8caf09ac182894689331a943a442a580260054045808d00ea01dc01c89ff06ce0d94152860d0512091401b849911da23dc32b88f28933004c00a808b011a01d403b803913fe0d9c1b282a50c1a0a241228109007600dc00784990f3118361d6860d068e202e40388308f331e64138880b046a08a43fb89128fab156c3ea480b922a255c11287f78ab600343eac0e702b51266152828900ea01dc01c89ff06ca0d9c122808d01160054009834d101620443c48793106221b430684988f3324fc4a789110caf0c1411a826a8c1b0eb420f4499821202140098017006e12644b18235121e09cc17f808303a205742b7c5350a0d126601b8270892b234c3fa42a58512091401b82a504e10da6184892a854b0a94494823512150a96505823112290a2603a8077007227fc1b2836706d20914084803b006e000c0008a1f0232145c24a87d5072a0ef41db83b1074a0a9424c87790fda09443148657124e0a2447a88ef11e20cb44f442898bd209140b0808f011a00ec03b8075002a005c01b800300022564324860d1122224c3cc8789118222f436e86b305121fdc3c087cd02da15b42b7870293df24b449cca1112b5249e47d8a031419195e047808b007600e403b8075002a004c00b803714362194433886b0f321e243c788c1110e225c32b85e90c21195e4ff836706d2091432b88fa893301dc00187f50932281a32bc657124627bc49c88f9865a0d6232bc1090cae23e4493465789c6000c00085370bae16a40b687cd0f021fdc14485ef0cae1c0a3eac07500ee00e44ff8365011a022c00980110faa107c4188a258f122892513c4d3092128162ae896093df27bc49147d580ea01dc01c89ff06ce0d9404580150026004450287d4943b156c4ad4a1983a2020a50bc0e700191f56084824500ea00e40008a1f02320234045803b002a004c00b8011006e1f524acca1912b224fc4a68951062603e4135897b0662284e27980be928717a433d8649055e250c3064a0d924624a449284650886156c247495f855e18444a1c7fd112b233c44a49279242288449348f99416257c4a1855d02b91f5628b818b0fa61f543c6878f10d21ffc157866b14362834341867b11f228644ac893f129a25541eb89e90e121d224acca111282285c4ac4a0d8cd6283433e88fb1406248c49489250886156c30e848f0be61192501ca13127e25344aa894f07ae03e411c83609287250c0f3895e892b0234045807700ea00540098011006e000c0008495092e280c1d2816d05121f3445a87f6940728943c48831083e280c50e4a258fa2062a50eca1d14470abc3ff878f0faa062a47cc8f3142e23e2510c55d03ce057250fc07500ee00e44ff836506ce022c00a80130022000c00087b70ef21f243fa8a05093205b450383a500ea01dc01c89ff06ca0914046808b002a004c008803703161f443ea87890f1e20c43ff841f055e2876342867f1432282c4b14a1586261b9a506ca0d142a286250dc4e30a092866490892b142f0c4c1394a159426282c4a74a139422282c4ab4a1181f2156c0ad4a0f8aaa2572506c8f711de282e11c827094130c4c37544998932059c1444a0790a61f2403a800102da09f424d4a05876e280e1a3880d14031e343e9818a93ff000c0008117049e1eec3f8c8b50fe127f6386862293f7050440ac81511ca1ef24fcc07b09361e9c4fbc8d310a527d61bf81af026527ce3a48695132927c6397874893df08e44a7488b911a222a4f6c4ef0a5d27ae19880ed06b5228646788a0903f1e5c40f48e391ca238a4f4c35906b603b44bd49e78e6a1c424f2c5f30c81278e198832f00192786277852c9033233c40c4875919e21d2409c7971025277e277852a93bb202c4edc8d90f7d27664da881093af00342fb89d38c46274c30f49d5842609d24e9c4b508a127460f28082939f230438149cd80f6010c3d288d10f35272e07f835e8f5f01ac162478780f61e1c3d749c9843a0d224e3c20904c12716122826e938719ac3a149c18d3608fc30f49bf85ce1bb24c7c98f0a0126f618a804f04e526ee271870293730c743a1834b136f260446d49b58f2621b24d9c31d069526c616282c104060a6246bc8d911ad26be11c835c935b13e438849ab91222276472889c935320bc4d3c8e51029269611c831504ea028437649a3840e17fa4d0c18b030e017c0b28163133f001403d877711a61e9a3d1c18b030e01940b287a30efb00143bdc77d0ef52676305899b901e266645f8896932f0c6c1a548378f2e20da4cac58713271664251499187f2100c1f3498f9062263646c88669317160c4c4c5930945261e03e807f08192616002849b0ef6233442a498387ae1d224c0c78d101925fe26c83150dd51e1600287870f0925f6050826e900f236440542f786121b9a0efc07b05ee1e944688806839f077c0e7808292f7089c4bcc237001925de12e827292eb0d641ad823701ca00324b9c35906b6039407a8971844e00324b7c3811259) (ReplayFast.packedGroup 6 0x41c04180b5016e0a2a001c039000623ea03ac0e906b5000e03a8003021200dc007890512e703c40aa81d903b6251c4b089e312e60f8c51cc76d12d128de3988733094528d61d58397121901d6001803b0072021401b800f00ea23ec510c10912a624144a381d9144205544b080e3001a28d44b38313145d28d65188a338ec625aa518c3fb07fa020a517c273040209d203ac03b00ea254a50bc9d90a0501d601c88fb000604240428037001e285c03a855b1446241203aca170006042404280150026005c01b800f00ea28aa516c28f057928ae482892d12b6288c2ae82b112c221b43b3879312d620441a8834d072e0c6c514c93b080624d2511c15b02ba038c0e6800d0106094c50fc30104e5286e184823504e9285e0018109006e1f2648289670ede25843bcc55d03b605720b4c9d9069d01d6001803900ea00540098017000224b44b781170f6e1de43e4816b02d215b418e8397069e2044446895b10da1412508c2dd010528362f9861c940f1a9430f495984560a123e8c8d90fa1000e01c800311f5255e34b861e92470c2434f86ec8fef08c41848274850b0f841ac40038076254c01b8011002e004c00a808b00060a141d68955083205fc084808502ba1fdc0d581f08fef003c01b810912ae1fdc0088017002600540458003050a0eb44aa815d12460cfc04281d30106256416b892692af042401b8011002e004c00a808b00060a1400783ad12aa056c19f817f020e002c49f895692ab24fc50e4843916a210a4a8c45f0a5d24e64da85029247156c221893904520034073891189e61452479c9ab0c690d9e0e988f6856314d403b8a0e80070a140018161021200ec00a8017006e003c47982b11246278c118835904ea0f8418489550ed62542158c92d046209c413a830912ce0ac41b3855d11ef1dbc4b0436792c628440ad87fb01ca115c006825504ae24d44b2871b0bd2192431a89ab0c1d0ac64f1836706b20ac430f48f38076254c00780370022005c009808b0212058414288f312320ec449689ef13c625ec07288f691e7003c01b8011002e004c045810902c20a14046803900ea00540008271140e180448c892d13de0ec448889e3142225a41ae835901ca0f2c006893b04ae059c4b285e912be1a14339849b10a61de43db81190a2e138c23287fb0a6a23ca503c91912c624b41d883670c3e19ac511428580720a1447d4a03917e2372500c1ab08490a16142894693ff110c3114959844a0be4129826e929f095419a837e850b00ec14289528f33266c3074285806e0a140458085002a004c00b8011001e1e64084830504ea09cc112894f12af1fdc4ad494f927e0e8449d82e1129b0fc40414799806e1e641424945912e22fc43549438ed225a23ccc3050f3209d2142c2850076254a142c919050a251a4a0c2d711df06ac0414285806e04240078011002e004c00a8085011602340b0828511de180449382ff125a0edc49f8a1d14320572477c0370212003c008801700260054042808b011a05841428963125a0edc477893f83161f4c3c6880d10d20d3c380850491df28740ae81d112b6020c3ea82ff001a08a413a4285850a24623ecc7970fb10a1614288ef12c51ffe45f87fe9273110c144862292570bfc0414929872a25ca449c8d91125249e13a82730402090a48ac22706b1244e191836c92230ef43418a2291df278c49c88ef044e25ec4ba80e5072a23de0ad80bf0a6a1384479c503140221a2477c9e304e209d41ae835901ca0e540068257128e0c4c4b3894312c90a1611c83670c3e19ac14283bd14450a16505823904ea0b544778319050a25a419783d706b123be1898697129123b634f87488ff7124424784af08a90d9e385870d0bee003407280be868f0eec0c5428b85160e4a144c70b0bee285c28a407789c6140a001c00300ea01dc01c89ff06ca0d9c1228109011a022c04280150026004401b800f05120d1c00980150116023403a8077007227fc1b383650c1a091401b87fa917b101c4b547fd8b8214b23fdc2710f3224621a3c00f006e00440098015010a00e4045808d0212091403a807713fe0d9c1b2800305120d1c47688f3060a09ca32bc3bb0e850d1e01b8011002e004c00a8085007200ec0458109048a01d403b89ff06ca003c046836700060a2432b834d10221e4c436834712a51fd622a84b50dd90d1e1388273054a243c11282f9001a020c1a387d512810d1e2b781ab02b90a96182891885130a2415283b1083e0aac41888d90ff50a261db834705560a2440642a5854a23ea3c7c0ed14250a96152892c8f130f5c1ad42a5854a09c21b4c33101ca0d6a152c273044e251c142c2ff050a0032144c8cf0ff90a16072808303a20552001c03911f601dc14482a500ea00e44ff836506ce0424046808b007600540098037001e0a14001860d06d227bc491894d01f208c424ac9e306b90da61b48910800701dc24a8245007600540098017006e003c0018789069a203c3c788970c1e184432982870fea1de43f682510c9209cc45e83050612251245ec90f0626245a3c4c8f706d21e24182826b046208943fb89248f132484508894086d3242c5088912850b01dc14482a5092a01d401c89ff06ca0d9c12280150026005c01b800311de0d3432b82850c1e184432982870fea1de43f6825104e2192413989190462)) (q (ReplayFast.packedGroup 6 0x1ea23d2c88d0f491e0e446878290bf223443c484f911a213a3edc8bf0fb51ed645f87b490bb22fc451484d917e21323f1c8e50fc50b4647282d08f6723943d940b191ca02c2381c8c70e0521664648702900b232c3814803918a1c0a3f3c8c30e05196645586588fcb22b432c47e3915219623efc8af0cb113b643184ec8fbb218427644ad90ba12b23edc85f0959126e42c849a85a3200c16847b5900a0b420ffc7e703fd1ece3f181fe8f631f940ff41a78fbe069a3d6c7db034d1ea63ee81a681631ed405840958f6202523d2c7b3012901ee3d6807a8f2b1e9403d47918f5201ea010c79500411e2e3c580208f071e4401040058f0600123bfc77f0009288e38c8a2293430e944d04ac98a762ca220dc381083528ae2ad8a2a94cf1a54533486d864621b2505c055141525661978958938f0b6c4e3418d85be2b2205ac18d01692cae22f863e9653138c088851a964f117c55147ab8f5601ea508c00514221eda4fbc5b7093627dc43e47778eee0012592c04704d520ae41c882a90472394411494181462502009c30700252c8e2fb8210939f1c14320477b8dfe182a3b9c00504461dcc46887e8861f23944e742fd861e0bf4041441182d600143bd87ca881f1044040840e964301240ae4b1f809e2b640af84bb005201ca58eca9506952c6e25c84bb05812c663358b0a962f049c2984b15896212e43744b138d36189a588c20d161f082c3884b0d809e0552585c6c70dcd2c2603d87a511a21f82583c69b046a189a582c1250b8614c23d5c8b50f552c0e109826e96031b1c3754aff82fe169257ec0df15652bee02980a895f31b0c34786e895ef04740ac4af5824214b2310c2350be61882579c42701821412578c27d07192bbe271850095db009c3114aeb8dd61bb425c8ae98cb6128a573c02f020d2b962b985710a552b8e25984b109112b8602a815e95bf0fdc1fa808292570c444954add8812102c0414adb824e057256cc04f01512b36566861095af1a2c56ac5f50c3d2b4e271851c94b3013452c4ad18dea1bcc5594acf8be62ae2566c42709252b2e2f985f50dad2b263328294958f08ec30f4ac5844a0a3c15d4ac3862a2b060298272957f0c741d1834e8b5313a42d48518957b23443b98004907f233441f4abb80aa09ca55cc6c70c7d2ade2fd8710956b0274011815100ad2ace1a58ab193b2140242dc85b09352abe2a280d915590d7e19683c706bd2ab60a38aab93ba0d2a554c31d072e0d2a477c37f05c223ba553c35d0e1e1452552c4e30a7210bc28189450c112a8e02a848e954317bc2f8898493530e14191841f1352280a54fc6f90a012a7618d81789537043c085899e95330c6c1a649b3874626ca4ddc42f13752a5e1a68a958e021402494c74312521402501c1110e3a0dba4fac4590c69225e12a89f485f70c2c17d80828f8b280c44b47c1919e1f023cbc7970f891e9e3d3807a952727740a34a9188b22a3e2f48630951b266c1a74a8b899a1bb2544c2d3052d2a1e11c8358950b1cbc4b54a8384260d7242ac8550935276e339898490cf276c43349bb8bd21822460c5e909c61c6428189bb10ca23944604a81824e14ba53fc42f0c9e184a53ec5450392050253dc0df14ed29e633d860a94ef150c53a4077885e01da53ac42f0a0d29ce11a861e94e304b41bf4a6f81b2140a536c3130dd9215e22486248f03126c3c0885684130b6c10482988f8722343e14a6b8bea262a534c4470c45299e1e782910585290e2f98a4294cb295411d82710c3e188c25a802708a127460e989d094c7049c1bf4a618be6117c3214a5f8a16114252ec749096628da52dc0d906a121c6472887082f30ee41a440b5816a15dc0bc48f9877e23e252cc23b04e1295e2f989fe94ab08ec226862294a717043ad4a518e5e17cc36686910c8219a430f825704b60fcc11a8292949f1b0c526c68d0dc9292e36085f90c7d29262de8a4789ea14aa522c1230105290e114861e94830c040414a3f8d1628f62fa861c947703dc28a4a2b809611142474a29862e0c0c041485189ae020a3bac77510a2126a511c36f06da044c1268a218496267a508c8d30eed07ce22f89510e16190a0f7c1ef00fa07ca4f9c4e30a3527be23a808f08dd25ce06c854706961c0428149558e520e324a6c99b069124fe36583010dd524a646d8869919e21a2436c71706dd214e1ff84010105203618982748faf0b8413947c98886187201cc45f0a65000e01c800311f51e4e2fb861e8f1b214c24d47798f261f5a20dc397083d0ac6202840701050a2e112826a84a70a3c1c9418587de25320c1c1ab1421004e17c80828007000c084808b007602140098017002200dc007818512e6254c0848905067e27bc4f1892903061f4c3c688690ade05740ad80e5035625ec006808304a609c20c2c03b12a6003c01b801700260054042803b030a05fc5108109125a05fc3bc87c912c21d9c511896b0ab62874158886d0f262044145841b14550a2e1a8834f07020c74514418580060424045803b010a00540098017002200dc0078953120a24b4145839507420eec1d683b7127625a40c289190e6a27ca145c90503061f4c3c6880d120a24b44aa834f02ba0c6c18e8935127606ac1ff8082830b04244ad8947127e06141ca83a107760edc3e9893b12d224643c6873510d20ac40ae815b03a2) (ReplayFast.packedGroup 6 0x2dc428e4c738e4e24a2638c25d06fd31be10a877c98db09cc0298ade98d70134634c23b04e92456197891481f703ec633c23706c1319611c895698c712d422a4c6185ba0a5262fc5e90c92182a62ec98d1711316e1ef836098b3196c36b4c5786460dd262ac05504e9314e02982748f9b1eac3e689f902d61cac1c74c5181aa00f40a3428190aa0a043c84c4f804e1152626c26d013e09c247ac0df01a223d2538c33714e1312e11d8c49845200325adc69116b5311e34e868d0945311639f84a298870b74170821096c71ce45b14c41874a0e3a4e5c3df139530fe2818c3d8dfa18225b6c5eb16d930ee1888ade9873047c3ea4c37824e30d62a789ec9867048c0ae41a982be06a40ad4c3184ba09cc0af815b03522902617c2190ef930b636085f9165530ae189826c98531b04613c5f90c8129ce2f9869b14e521465808c1f10a130963468bcc98471a343a44c21802e10f260fc6c703661d6a60ec4bf0dd5306e029848c983309141384c178a7e051260ac07f00ad304e43e85b8836306c40984c11934e22741b886350212115c2974c0f8862140a43bc71b0222150422c88770a3a1c0437e8371175b2eb431a48778e3621ec43b881f10ba0dc437f8634981b1704295853109ee302e0d7813098130dc4603c7010a39301606380d70eed2d0e3048b4308dd300e2f985f704c1300642e886a9733169c5cc477b8ef60d225ffc4430c4d2ff6409834897f7008c0178270853308cc03682c50576198414c484d909a11e25fcc64d08b211da547c6490e261ad45474a918e2a1ad45484bf781f22a9a303c805061e204c43288d5069e1414303874297eb030428a49fb93f6218a5f9c52f0a5606c45f8c0b302612fbe2598454850b08c41424bed82be2fae059813697d3149c3214be789c614625f2c42b0c112f8e37e863097c3111451d4bdf93aa183a5eec6fd0c212f6e44e863097b31bb437282d90dad2f5e259803308a12aae555814097ab276453b4bd395be07745e8c31108492f3e1eb8b52979b1cc43a44bcb89c6140428c898d10e52f2606c88ae978f18245e2c94509fd2f0e10e835090cf06fc280886702812f061eb8a86977f0cbc44b4bbd8382050252ec6970e922974382861c97332e643ad4bb786ba2a9c198832f176d2eee2f986429773156c28a4bb7889a00325dac80311b52ec62a28bb097670ebc1ce891e97630c6c06c838315652e3e4ec834a803f07241c38aae802b035400a81470f7e201c4c6834d003e29ba50bc2210699005600a8017142d21165018b8f1089290618a8a4092e7201c4c68972942f285c1a64baf89a6124a5d6c85d10352eae05d813697530cac1bf4ba789d213ac4c245b58a3a147c275877d0b692e9609389ec97470cd419b800c8b6b21542da8790864b0c941938776974320e43ce4b9f88862e6c3114b9d8b82277a5cdc70b0a292e663588630972f0c341e98424972b182437e84fe972717dc4e04b91871e02bc329c38d071e194c0b587cf10b52de61e98b78971f217c40e4b8d825a13dc4a84b8b86560d72426c84d10d52e2629d8aee970f058c0db8186970b21a444a86130c12084c37e83610182140a27cc4f917070cc43884b8191b621a42834b7f91b621a427f4b7d8be627023d7c30b0f5d2dee273850296f310941858a3096ef00bc00648b391661af25bac5eb0c112dce191810f06dd2dc637e863496df1b0c39b875a96db21542f6877c96d717ec12f864091630e741d189208d131a2424d88b096d306841c74b67866200325b2c5f30c3d2d8e27a871096c300fc0a34b4d969a10925afc5f70c492d76194830e96b71a8c2514b59813610925abc31d14bd2d5607d800c96a70cac1ad4b51894e141a554c0d91551284627184e71422046a584cb0903952d3e11e8360968b10bc5a2834e968f0f6c5a34b4d87ee28a2336c66d0bd6182a5a5c4e50a012d2602c80a88f3f10fc30e47758e2a2572031c2af055a018c13e87750f3d2d1e21283f705f52d1640889b514dd2cf659e852e9687224c4244b419136183a0a1c10902852cfe32d86d282670dfc0d780b302652cf609785cd0a552cee2a280d30a012ce605e8710966f0cac1ac4b35885e183a263c4c7098216aa2d8c4e30a8a2ac22d5c5ab0b6227e23d9c27b0be21eca058c4e7021602c2599c9170d3a128a598c4e70a012cbe2b5816a965b1cac1c64b2984f60e32564c0fb01d2003252fc0d90695239633d8a7e80eb0cc403a48d9821221b2469c52d09ea128a468c655119f00143fc8286919b09f44c248cb8d52128a464c279133d231e21885068f4b017426387a4918b1c5c1b648c38d9a18fa45fc4d90dd922d636685f90cd122be18d8863069622b64038816915717d438848a986760ce4006431f863e0c843be48a3808e02a2446c5eb061d220e19c839290f3057c0aa854f026d218e18d836e90c30c6c1b647e9957a1df43f488550d02088a422c71d159120b60188a5e8f9f20b43e7449b9106126a03dc88300f500164418004907b220c422477f916a1dfa3f7c8cd0fdd1fae46687ea8f7323343dc478d91a61e323bbc8d30eed20e6469883c8f43234c3d0479591a21e523e3c8d10f8d07fe41c81fe834f20e40d3402190720082400c8391001200e46788028f17233c3c5484b919e212a3f3c8d90fcd1ec646c87b0904b236441247a9911a))) (q (q (ReplayFast.packedGroup 6 0x32041c38919128e0c146554d458e2e24d4389896504ba2cf44b481390e2a257469d84cb14e2296419f895b18c2152c6a289470eba16444b3831318f2040c2294d45967a2d126a1c3af0746251c6a0c3ed127534ee59e89691a531d7c4b04b458ec225a259ec717126a1c4c4b2825d0e2a257409c86f30dea2cf406c8b450996254c2a38a7114b2258c659886f102634ec4a383ed127634fc1a7821d12320f6c6944d3f872a0e7c69ecd29123134ee3798b3d0e26259438a895d0e2e24d45a284cb12a6151c09c825d14e229644b18cb310de204c37a838714be34e61d68c6d8b2e2412265c25d0aa22e3422f8a490c8617e42fd84a3099600325a2cb3d01b21c5c49a871312ca097438a895d02721bcc37a89610a8a29c469e89671a7224ec3b38947062631b4655826d12a6296448c821312c60e7c5a24d399a76258259ec95b0b1e1d2c38987170e2a1d044ad8b3d08ce24d44b2895d02720cfc4b08d390ece251c69f8d3d12cd34fe12e8a71062629641368cab18f2090c19a85fb17d134f63b189609a771c5c49a83ed1a6934e64b0874b0e261c5c38a874112b62cf42338c61126a259412e895d02720cfc53887670ec6251c4b3831314b225dc63c805708a602740818d3787ba109269ac767128d34ce0688d1a9a6326643044a598be6312c52c8ca49a5f1bcc2a38b309a5b028405382729a5730b422f89df15c615c42514b3d92d213f44ae89530a9a163c59e4be997d20dfa694c5930b06128c3988cc88997110426584889a4f151c4a94b3d92ca257449a8c6112b6254c22f8b3c9a4b00c45d14d2392ca25744a98a6112c5347668e895a9a431ee408d4b3d93be15c459e4d1f875e0eb468ec9691a3716744824d1986562f0268bc3c50e91331e22c8cc69a2b14d427f4d0b846e342a689c1310a65344606280d50f09343e0888bc88a33116428c4d0d89e60032685c0f506c1342638385329a0f09a40af4d05823e0dfa1afc23106bd340e1e5835a9a0308c41b048c58646231267fc54f13bd3116084853291e717a422c88f31375277611c8c2a935306fc4d4494d8b3e215e2c584a286e70eac18d838106d7328c10e894c86730c6c1c0834885870dcc37a836a82e327740a0406f879a0a3c03782c30672215c0b883930972311267ec6ff0de20db267dcabd0f35220e06c88fa85870f34147806f044a0b0a42bc0131589214e4b189670cee25a220ac22d0d4e215a15bc69319f505d618d8a0280df0a3c0048175079a0ce4037806b0946061415885fd11061cf40d68853082a310c17282b70cd133ee35384a2915312e43a4425393ba0d420bac3cd02ea1cfc45482529663036428040c7818e2cc267cc2dd057533de3458cf58d861ba2679c07b116d33c621283171461322e3418c8a952f263454b4cef87721a0c10e8cec91071cf44414ced8e4e2afc675c9b70e8533a62e085e5014228c2673c5c115eb13dc57a4ce58f561eec08d4ce39922084416e8412902b20541b74ce18e2e218a66fc6a10d1e128a66ec0df09c614dc5594cd58e161872666cb9b0c39219e0698866909b150c4264bc987062f22554c387155102c606380b097c71c6466a484d8c9e21324fdc38313f52efe1c08ccc94cb1c645f1429980120a623d2c00b177d07160e287a494b329645324a918c922a423d9c3290f6502c619380b082ef1cfc0bb4caf860e32ba4ddc64b1375315e38b8c568f3f17cc3cf47af87b21eba599c8cb1665336e34b8a0c91971a5446548b58e6e22d2461c5f91185311639e8c4499b315745d748059406207c40245cf8ae2173a66bc5e909c6116429c842f0c6a3006600850299ab14e422c84e30bd2192c217860f11222264438884f136a147423a8503021200dc060815a99a703d411b835c99a306a409b4ccf85220e4a666c397115d332e221851499931a543a44bbd822214fc5de4cc7898a19342374cc580fa013c09b815c998710cc110860e9557150455540fb80ea245407d800c998313642f280a315d531864ad84ef12b90a562f4864b0c15080e1f7839304060a525d2c5350a9214f42a188fb12ba2e944ad417782ee0cec00584a118c20e4a65fc64d08b22f8e438889d17c6147265ec25d177532ee1888c529973014c0238463192e003265bc6a505892c961888b2481fb03f40064cb5843a2462659c0d9196310bc2814caf84662c92656cc3b18d932ae63c826d195308940064c6d84ba31b2653c7310d221d22652cc4d00ae09c2651c21d0cf6317a5e9c3dd17a53286188804704e9327e496838312693276004802317f600c413a862305aa17cc1304c9b81a629da64cc5fb04ae190244bc00b112d1f8e13e87e2992f13dc0968532966b192c2f48b3493eb192c2f489f493fb008c01389fd06b932561b28634992710ac2198984992306bc1bf4c8f80621142646c64b0bd22d0a645c42f17291ec619185e90e36092c13d82170c6a1ec444f48598a3a217c42c46598d6609f432c4c8989c6034c494484d885e13144268a76990f217c44c4bad8e362eb41ba4c858cf608745468c5e9907085c4c24b958e86236c4348895172932061dc821d069d31fe55c86c708c2148c3ad4c7d89e625ec387835c98f7166c2c484a28897112c01a44538a2a12cc2294a838c1e03045414c7984da00941394897866a225a63bc307008e31d6119827496e3) (ReplayFast.packedGroup 6 0x264c37a84cb12d2348c6a9895b01b2297c4088981136a236c6b1896715a21bcc377855109a614143a184270cd6189c5d782690dd9358e4a384cb1ad9354e3b5858d0b02354c4b34d23899629be4b482c312ca1c6c49a8947002a0c144b5876b12ce25fc56e44cb802a264c37986f50b1e164c4ad80d914be20444da8d490d2217d428284270c390b0e5378305099625ac3148993002a1bd44a3893512b61c7452f8811136a358c4b182c31a5e348a6b1c9350e3a2574182896b02721bcc45889531a9b15446b142c3848a1bd452f8809134e005438e895d1a9a1b34363863d12ce0b0c6b6c76b12d10b0e2e0859309460b0c27a8c449a9b17cc37a8a5f102226d45958ad19a5e254a537c30512d600544a3858f12d2364426589350e3a257400a830512d6364c27e84cb126a1c74630830512d600544ae85c10a9614b412d8a530e7635324e7c6c70c89132e6b68ad11326251c4b48d8b12b61bd452f8811136a097400a86f3139e132c4a98547116229bc4b184270be6360c3aa8640939f1bd452f8811136a00546c2876b12ce362436389ce9b1725a46c5801504ba1dac4b386c71b27273c5294d8b84ba25a46c5846112d219146c8c6c71b1f1dac4b34d8b802a362c6c6c7370e72359a6c5c76b1b13259c36384d3183e25fc49f80829b0f1b342514d838be6188c11d8c4b174635aa568c0151326360c2c784cb12b6254c06c854715a1360e4c9895d1b06256c06c853b15a13616379895308c222c45dd8962984f1b346134d838b1e005207ec03704d503ae07580fc9abb193c32286c712cd356636685f90c8d264e4c9894714fb0ebc4b44993802a34e44a3419b867e066a481c903058f0eb41cb8900802b35b400a89650e3624d416387af87f2251a163c01512ca1c6c49a8d6d1326256c06c89610a8a35c456840159326256c06c89610a8a2b4400a8d6d058e0d3653c8968858f35b44c9895b01b2258400a83f9126a1c744ae8d5912c61bcc37886f5058e254c458842f10de21ac4098999069a084c10e891907e628c449d83a1120a1ebc335869f0c12193c4b342c788be230c1f9893b0742007e4a68904802b35b44b0899312b635644b180d90a8a357437986f5128e072400a8d83126a361400f8a5f102226043e189b5106629f4458810f0ede254c20f896705ce023442882c7139936166b689611326256c4a38d83126a1c744ae876d12d207246ac896301b2151437986f5075a0eac1cb8905123224ec15883071b0a254c458886f10261e5c1a68147042600dc13a4d8588be230c4a64d839ab2258c06c85451aba1bcc37a8d7114be20444da88b112a61dbc4b38c1f148210244284d5981b215146ae86f30dea360c4a38d5912d229e45594d838a8a1bcc37a876d12d21a9452f8811136a29bc2138cdb1afb1dbc4b34b498d2218924c9c993169235b46bbc9650e3635e2659c95d0e322592585c25d18f22e8a4c9cd7d169235b44b08b0b13260fe419f8d7f06261b1c58a8cb31aee1b1c1898b1509de1d6c1f985c7094617e4614871118fe095c19e8007016e114a6bfc9f112d12c2e4c9896916161cdc39c8d5f0946283434c89f09617264c4b4876912ce0c4c3638b0b162a1d6c34585c7094529e61d183f3127527c63b4896693271bd4397859d120a03440e0899312a615246bf896313e20d2c408880f1116266453c896706261b1c585875b0b8e311a53cc72f0de213143278d830d9a35441ed8919043a29e26c1c72f0eb6169c2eb49f18e5e16744828395076e35444f88d818d2a24626bfca51132935f65a48d6d1af7257438e8d7987f224d25a4c94712c21db45a44d778e6e1ce42514d338e7234ae6af8622996715346954b4989fa2d240688d1c969325844b48d6d0e5e35e44b2871912ba13f44a38c611aee23dc4b3871b126a2b7465989530a92118c18a81c902721bd41a58aad102200dc3e187791116050408485330b4e34742ce85d7031607bc25f8b4899670c5437886f51966153402984d712c634cc376849312460d2c33584271232203c10e89990c2135e66b689690e5e35d44b386c7183e1d6c52086e7188e171c4ae871d126a0974204864510a211826bbc3ad1a39264e277854d08be14ac46185c7132535d64b08d738ede251a6b8c3971adf100c49d4d6d860a25aa6b5c4f70e2135a62a585c10a5a0fe41fe8131017616044558d678b1a128a6b2c5510bc9358e22f8c0c9ac312fc3744d5f8892128a6aec6f30dea1cbc39d896912760e8c5594d599ab22b426adc3dd120935661ca89f109322d6c48c858b076e24126abc5f70e21355622486a70c4d354e36184a29aa322a42c384a29a9f1b1c5294d4d835e10326a5c95d18c217042a5852a9a93160c2514d478d8e1b92352c3ad07560e5c48289191276167c2c586a509460a4420188b5126a1c6c4b24cb389de15342218cb30a2a16642c3896509462d6c38d85f5115624d43128335066e2dda6a2c4f1094532ce2f987c90b0e2d6a4cec72f0eb5252636386409163151c65941b1836214aa2bbc99d0691066e49d8397116225220bec19b0aee05f2481c903074224ea6a1c75d12cd34ee625826c967b1d7c4b44a7d81b20e1c53e4a598ece2582182c717126a1c4c4b2825d0e2a257409c86f30dea2cf44b48d3b0996254c5388a5912c6350c6a280d90a8e32cc437881314be)) (q (ReplayFast.packedGroup 6 0x24d438e895d0be60a0c3978da307fa28c4027892b1b3209cc51787590c7a01142994da3802a23ec6ce828302ba013c5184da185060fe46ce4d758506005447d8717126a1c544ae81271aea367e0f18ade9b3b0a0c00a88fb12d61c5c49a8adf009e367269bc0c101be0554482809f1a6d367612e8c3b04e529862f98a611656014417180829b3701240af4d7582ba31fe0278ade808b13d427b800d16b601140aa8031005e18925fec0370182055250cc04f02b922c60f18a188d2b1454146c02708a50a0e00a88fb050624d438e895d0d2a154c4b0855512a6153c4ad871b12ca251c1c088b10dea35d44b386c70d4a31fc4b1876d12d21cbc6238749051a0e544c9891910de08745fe4c7f9aea259c00a88fb050624d438e895d0d2a154c4b085550e36259445885f31b2a31fc39789689aeb005447d8283126a1c744ae86950aa635d26ccc75b0a4618fa34ac283126a1c744ae871b12ca251c00a88fb11621a544b08d9912d2363c2e086c714a61a94383873b0e6e14b44c384a3024a020c16b8b149b3317044ce8d978d9a262a34ac9470d2a28e266fccdf123136563b689469a3f1a64378c68b09451a9639c85c70eb51a56458872f0d4a174414189350e3a257438d8965128e0e0437a8d7312ce1b1c3ad85c7188e1a544b186f112b60a3448c821d069220444da899312a6117c6168ae309450a363978c1f0d8e0a3417e88b5962a128a378c72f0e9213bc4ca85f9116a0a3438882dd041e0e4414946958be6336c59586e50dce12cc148c0a709b90a3639786cd0d2a22d4148875b051a06cc20646a5850624d438e895d0e3625944a388b1075e0eb41d583971a3e25a448289191276256c35289631b2a1a7c4b386f10cd61aa434a84a30b8e13d4295845708be254c32784c5085e150c5a14d9585222532503c235140d364e0ac815f1b1b049402780829b17075c0414291852222d245bc20f1169142e1e78748800b001445b42839162005447d89470a16049c201893b05060dfc6bb83351b150a0e00a88fb0a16049c6c68add0506013c4b4815d03ca36463b689608eaf1c1c3ab852c9b1b095400a88fb0a16049c201893b1b1714d42a7855312b6258456e8397002a23ec37986f500fa013c6c2890501be14044da8811069e36263b7821312ce290413a4d8583ae05546c1c0ef01c60032141c01511f6142c0938add009e05741418ab783ca2582141c01511f6142c56e8127009e057405180a5156e0a0c2318a810a6213d43ac876f12ce35c662386e88507005447d850b024e01540ae840312760e5c05189d5002a23ec093805502ba075c48280a3010a06d40ad80c104aa1bcc37786f5069e202440888230ef226d46b8800d0156039c4ad838f071a059c0b18505031609fe254801b05021df413f828313f135c602a8d5d805e09d255bc127156d142e00a88fb1966142c4b48d5d02462b740278a791b1d142e2858961002a23ec659825d12ba1bc46ae8123023e2b74027828b14f224644b38d710ab215744ad895308c22eec6ac89630c9e19ec55280df003d35c600a88fb1966357456e804f04ba047c0f2833f02be2fec2cb858f020d35766598ab784ba0dfc1a68ba28a1732cc55b850b14712ade109825d1273313456e450b802a23ec6598d710a1624e4091814f0ede259c53cca4112ed24e6659825d06fe1c3432086c71af9142e659825d002a23ec37886f515ba142c027895308c22eec6ac89631aba26544ad842f0c1e226c44c8813136a0d3c53d80c114f22412285c01511f632cc12e8d7715ba047c4ae86f30dea01541398d2d0146124c0af84270182142c1a7895b102214dc49c450b8e5e0de4222850b156e00326bbc37f195f0c145d1428b995e0c1c145800c9ad31b946b1c0a70dcd354e31286a70d2616042514d3f84be190a033c23b00ce00d2405c80b083d34be4558d5e9a4701140af4ceb80a229e60eb815e916322c44b587171269264e379842f0a8613fa458c01512d623ec4a387130e2a25944ae825d024e0dfc5d183050ece1ebe2a98960869b012412e837f16162fec4a08154860b0124590815b128200bc13542c39046255200ac33f060a00541c38c9f0f5e25aa0e7c76912c100560e7830512d635dc0e78015060a25ac09c86f30dea0b0c4ad8d7b07f235344a9899312c622c4437881314be0d344b583f31a7e24ea4c9c2c312b604e400a830512d6073c6bd83f91a9a254c37a899312d229e452f8811136a34ba528c75b0e6e1ce451884d10945264e00a81cf060a25ac2c98a511a910b0e0e78015060a25ac09c86f51af6163c277896914f20b0c2c8890501a20d2c4c986c712fe28c24c9c96910a61bbc67544cb91b61d0a161cd8d1ad1073e00a89930de61bbc37a89470996258c0e789690586256c52f8811130226d446d88b10ed6254c4b384d30e8619ac3418cc18dda29be1848918858729bc0e782c312ca1c6c49a8947002a0c144b58cb30b82152c277852d15a204bc36580830b023302537c1cf14dd2b466c78968839f132c4b182c312ca1c6c49a8947002a0c144b58cb30b82264c37986ef0dea163c4ad840308122b7406c8a5f1276021440488111302208c3bc89b510660e3c1c688b112a6154426a85e5036a073c2c98583083e241428284a305922e1c0b384350ca227e2265c2c3128e0054182896b1966) (ReplayFast.packedGroup 6 0x84416188649bff0c044bd826c987b30f42824cd980aa15742698a2719b211946ff823718c6115424f8bd89bff01542ae827104ea0b5452089d11bfb04940ae42a393760a8c3074dfb91b622544dd4df9809e057a6fbca79093201240064df592ca119c325864d12c6259c6f9c6971be229ac5638451093e133c5ec4df18d2e29ac30e43418a7210bc1a04def824e2a046bb894f09ee003412c89d116410d065f1834506822302671c32b19c537b62fd8cd30019338e5d48ce29bd708e45d44de9886a13fa6f3c71f0e5224ec1e587491bcb160c6234de38656154c0938b91129e1bba4bac3e112b225d26f0c32b12a6259c2ae80551a6e25ec61982749a7708e41ae86ef0bee34ea6efc23118b5377627185390a31376e53589569bb33244520808305ca1baa66bc64b19ad1e4e0118031175d0b0e13b82c2845f08bc3c94dd7864624ea5aacb55120d2ea61968ba89bab00b42284ac99592241258dc919163624126e9c69b0dd9374627b812d0a592c6e0378ac893631f443df42df963612ec58a82df1361373e6488a4104d5373648c8dcb86560a126e4c4e7061d1bc63788cda9b8f10d42834dc584c209ba54bc807152d362e1908d8a9b87084c4ab4c5b81e2316a6e0c0f705112e3e0668b8f16f536fe3cc83389b7b1c341ae4c9588b2192c2f487e710b2227c64a4dbb866203941ae4b498bea2d22276c78509d925c607c897109e614826dcc24518ad14861ae82390a4136de0ad810918ad36d644a886917ba13fa6d9c12112f536c62f98c649b5b038421c8dad1b5f27642834d8b819a362a6d6c0e1142d054e0a98049092936ae48a8da98dde369e1b0835b86b60cc44bd4da581e201d46d1c97b06c12dee0668b7a96070b9c581429185221b9a6d0c91b073a24326cec5871abd366622386269b1b138c2738118969f03d45a74ccf824a14c24d6c33b135905ce19d8173199e128a6c5c4e71565299e0368a66945b08ac51647fb8ff600cc2474d7b845e09040064d7981be265a681c32d1a0534c643586f71a6135d622980330a2925c607c835d19a625c26a9c53712b534fe32589529a7708e41ae80f513a534de072811f02b530ce5208315024623bc6194d2985da27e2674c7d51801339e221848e996b2b1c228861c980303dc00645778df61bdc2bb4bbb8bea19a25d9c4d709212ea61e583589723049c0ad8159013a23ba5bbc803104d2da63758966815b13ac056851c96b30894009826a9523138c2178c0115212c761cd839711fd2c660248a3505f208cc530c25904d5294669a8960948f1ddc3f6824e946b01240778a349477013c0eb8154946b05540e6c1cd1b1528662f4842f178a183a285c7350a15264e403898d163924be1d688fc918709745d4811f065625ec1ae48b781be2bba41ec1b903861e423bac83d0fe51bc625986f08e2b173429946f5946a247c1cc890a83372ecc0cd892e8de3336c34b845100662d92377c0e501ea00322d2c961128e1d9c4b5414f84ba190c386837f1922053c53c452796d22e42290c35d046e114a268c91506b62ddc1ac44998bf634fa21fc0250066123220ac0ed02020032141c77512d508b623a89ef0081073e1ed8498813f12fc2374045889a28ea00ac283002a2594389871b1af225aa00ac01511f60a0c04f896b008a05f60f18a30808b027c4b5804512d2005447d82830dde148428b817d12c6073c507854f0aa6254c4ad89610ed2264c4b3886919e2236c1ca874308422c620e7c521013e25ac00a88fb0506073c4b38cf107f628c4210804f1b26057413a8a2f02422dda0e7c521013e25ac00a88fb05060cfc518822d12c217046738ce90bca057c52884d10d9a128c52485810b0a18f45fd810682fb148404f896b008a25a400a88fb05060ff40e789670a4e05f20e7ca29087d05f6141809f12d60ff449580450506027c4b58a310a42005447d842502fa073c090822d12c2170467485e502be294426881970b4a292431e8d3a845b01144a141cf802a23ec04f896b0a420a0c022896902ba33a40e7417d8506109400a88fb013e25ac29083fd02fa0fcc2f98045067e1bc40ae815f024203dc079800d07d608b420a85131aa510562f984150506109436c809f12d628c426d80a90572290a378c283013e25ac5188015009e23ea293c553039d148604f896b1af60a0a21fc6c70d4a1b9c58a86f082fb17cc22f8a611656230c0be8759148e128a0bec45f087e123a04fc04512d2005447d871512ba35d42a98d28808b005447d8283067e36741fd88b1008a258c6d089350e3a257404f85210a6a283c4a9842f07fa0fcc51885270182037c69b890502420f745ac817c8a4f0a0c37986f50a0621bc409892b084a0e541ed8cb5069d148619f8283002a23ec6ce83fb1162368449a871d013e13f44ae83fd14621484090892b1b2610941ee8107005e3282290c015143223ea04fc95d0e5e256c63089950d9a17e43ad871107e628c404f81210a520cf41058d58813f153c1fd88b102ba2c840ac809f01ce10940068747116d01162f98d9d0e5e005447d8283067e368449a871d12ba01140908d8d1b321484293871107e60cf41058bba9b1b367414183fb002a23ec6d089350e3a25746c680449b33368449a871d12ba005447d804502420494141815f125628bc5bb8274808b368400a88fb1b3a)))) (q (q (q (ReplayFast.packedGroup 6 0xd7203dc74b00f61c4c38b892d11f60a0c4b28935024e0cac638407b925a10dc4b2876112d229643b28967179a0f8448c83cb12760f8c48283951bce23ec154874b0832097c49a832301560b9c177841d05d20464413881910da2314084824504da09cc1ab897b009e01ec0ce81150106257436485530dd62bd42ee815880f71eac03d87bb0fe6070a08cc32312aa0e3c13d829d02ca058c03d87910fe61df43a780dd144a205a055ca590eca259c5e683cb127610643a588fb12ca097c49a83231b62258c1f0891907c624141ca8de70552000c41388291046209440c87ff105e239c43688c5083e042412281b5037207ec13c8247059e1d4c08c80ab022625ec4ae85531512056208cc109072a23ec1558213043e09c43bb805502a61edc4a9815905860462155c2ab055a018402f86730efa1ddc42a87b70b6507ee0dc883d0f721fbc0e1cd8d04a207ec4014003864625541c7827904f609f40b2816302ce000c20f81c3107a06044fc87ef0efa1a143a7821f055e1ffc40d40038646255413d8279105e20cc4d3886d0e9e1fb43f9877700f6037402f821f0872000c3c544378c521d844b48a590eca259c5e683e112320f2c49d83e3120a0e546f388fb05521d2c27e8751126a0c8c1518cd912c6254c2f4864b085e093c40b886d118a09341258437104e2254401860f13761394273821f0d0a276a21bc24f10620aa44aa838f02ca058c4af841f038620f421b821f0ef9257e2f482ef053e1eac4dd87bb1122363418747518c521d844b4876512ce29643a584fd0656378c6f082a312ba37d44b1853908b217a42178751131a224c54187f08ea3227c43986310ea22f9a21bc5e912aa0e3c13c827b04fa05940b381810f4e1ddc4fc84370d0a257a687c6810c112c6e0d080af19c90d7e48c8b1b06bd20561c28815120d32fe2a8846280eb0f8c03a84d08e9f0c8c394874f118930f606f83ad132d19e621a86791879286647d8dab12590086067802091e7192c50c419b8766066a337c71911e519663378658916f14dc45b424f8c96093a64ac7191929181e00a8606900b1c74402441384ba104a010c43300412a4629c8a9083370ed40cd48f38c9623ca64ec719197d19663958658971f08ec64e49fb802a27ea457c015115d0c861908b8e80cf011c0334b278aaa2c9a676c71d1a1d26a61cd89a8977f00545df4cd78e32335a671c3a319d92f2600a8bc882530cdc0944ce18be6188a5f0c7191bb92ece2ad8be0945b014c5d949f58e3227d21e6c3c7145905ce1e6817298a70e046704b0d83c62c32431c01510c5218600a8860960b154c5824c3387ae2452618c3d31a01305639a8d1696ab17cc5034b41809e09aa53cc0cd06420d2a4f3c12f0105241e0df80d30281066e20c839d033636846ef89008a171a7c28540778a72265c4ec8076918719742ff47e182d61f1c3f048218636297a3f8c53900ed03a648380e916a916ce2d981188e9f0e343a2c1f904a105ce0b9873d09450aa652c8149070e0e14496893506562d141548953068a134c207c40f04ba1d12207c4d306561d2c207835d08261d165618dd8882709641318702881f2f341f184fd065604e4207841302091c0e37586ed0d1a1b5a207c031081d104e26980b90b26160c3a2874709461c4433186e4881f134c0268793091a154423243458eca259a154c149070e24b41c28935168a372c48c832b027229643a5841908ce1d944b382a3179a258c1ca83e3079624140df834506ba08dc154825d192229e460a84128553034c2a382a8868b04e43a584fd081e09741a2440f81a6151c6e5891905531d2c27e89651bea0aa2010c05f043e00f40108b40855310bc2f48a7510de21ac3ec89991376183c154818a868b0cac1bf8c91016625ec2688ba907c6104c08282d7004609aa0b7ca41068609641364129825205bc05f43439482314c04142a38472376a127c42f0bd2209444982a3071905260a489350ec225a44b788fb1b560f2c3a58419081d05263b2896711f629641278149029e157402a8c30829f09740a78d77024e047c09184611bed053e2a98461029d052612e8bfb17460dfc648814914f1093e52c87650ec225a44b388fb0e9613f43f8834112a6093c6f989628683157402a8a2702b6049c232424f92ca17a420c8a590eca1d844b4824f125a13f447d874b08ce37d4217834108c60d141a1860f11222664438870312ba154c6f7470389c637743a787028fe3106452c87650ec225a4127896711f61fc452e8df11bb600cc535823504522e8c00680b901c6279c1f347f18182106452c87650ec225a4127896711f6258c1a089530aba0154269874d8f26248c5d18c33124d0d064b285e9083229643b2876112d2093c49688fb0e9613f42338df508c61fc46f7895d08b20d0429c80770e9a2f6c43247f18bd223ec52c85350aa6257422c807710ca0e26438889d1bba1d44318424f86c6259c47d874b067e2f341c488210fe2093c12fc25f1185093e6f1895d09c60cac1b1874b09fa25946f084671bea14e469d8963049e0d741098a18849f17a429c845901821bbc03b8cd703ea2194127889d059e18c212fc6ef06ae097c2fd8ce2979b164c2c184a3188e2f32544cdab07c20f2c07286ef06a637b412b821104da30a454442c38a721bbc2fd839501821bbc1a9807704ae) (ReplayFast.packedGroup 6 0x1df418f821502f10a8e1b48915054603c46d142a3920225e45d4422d80aa1fda001cb45045a000a141c36d06de09341258a9a845b163c52c413d8dfe184203bc2f11b99000e5a2800300ee256c3b28967027a1a5c1168935070a29642698bcd14d6165c376839512ae24141738213037e107c418880714b60a8c496422d968a08b4482859714b108b652c895b00ee06fc14180030eca259c09e8b450d2e134c5e68a6b0dda0e544ab82e7042608b4496880b14b508b65a2855d027b256c5a2813d14b231b43b28967000624d452c84d3168a01dc1c281bf01a6103c496822d063618342698de5137d103e03b81bf0eca259c001871714b2134c5a283851bce2f341ca83cb07c224ec48c87670e8e26fc20f882f11c61d4c35886e4868b14d42a888150222257209ecb4514b231b403b895b081e24b41418b4514b21d944b38d390006134c1168a5b130220cc407899910221f0c06c874d12c606fc20f876112ba0d144b28793027a042426989bf188e1a7434685bd11a51e4e2f48037137e19ac566476180ee14ec3b0440f94b2103c4ad4767872a134c0df876710621d1c3c5c9bf083d1d9e4c687d10ba2034c2c9858317122e1c0c3818b0946059c030865113ed1d364ad82830eca259c5a2800300ee14d43b3896109a615444ae84e3081e24b41168d390e991d8627180770e9b296c40889b51661103e3b289670006134c5a280770656103a116c92d12c6087411645b38b661f2434581fa8b6717d40fd4441845e35ec6cc800c868b117c5c68499091212440068441189d000e52c8b4500060d120a9cbcd12cd000e52c815300ee000c4968b450832256c528876512ce16cc49d8aa9102226d43a647518592077a3a6c92d12b603644a985470e9a258c6f8874f884e141a3a6c0d90a8e29d22d9cb45000624b420c8a5112b61d944b3839512a601dc1e789190b66258c6f88bd71bb516ce06c8547070e08742178daf06a1000e0018a58849f339408d82790f6e0e3419487768007000c1a28b4480072d143b2896705462d142c7807712a62d141e5893b07c224641f18905037e258c2d98729072a256c2a3842f01a6000c17482ef0a0e219443788230fb226841948b288007034c2178547037e1ca420f882f106220cc411898d0f82140c48381470e0200f41c7824f071a058c001827b142118be17286d68b672d1403b8385126a0a0c23a455d8eca0a8c4b344758b1e256a239c32b13d10d165e6834488d319841c9438981a20e2220ec33b00190e26549835085531a1c33a885a85071d944b380770e960e1c154892d0e260a0c195896518e209741c4812d1bfd0e26638825d025a279c4bd8c4c85b31a6430e42c38bde18c212fc111134e21c412f42ab81a222ba12fcc07140508b6491891883f716046b3414f81ce30020a4c44313fe37045cf40778e9610642d2815300ed01ee5208a2e80ef1d2c20c85a50eca259c03b876112d201ec1098dda80f71d844b4807712b61d944b3807b125a00543a5841911f6169434b8a6b1a72052412f88091022238c4da814f0aba134c30e86ed0dca109c16c86b113a217942cb85a7120a037c1c4414f8ec225a403b876512ce1d2c20c85a50d2e29ac6f88ac708a2127c26786e5045a2f6203bc76512ce1d2c20c85a503f625945a2807709a608b46f286e480ef01ec496874b083216943b28967168a07ec4b2896300ee087448c869f12460bdc26786c11a9101de161807b125a23ec00a874b083216944ad81490eca259c5a28d3904be20244d381fb029e24d4629810910c2091440889b511c6258c4a9842f12ca01dc4ae8c29083a0aac482843781be141220ec4e10df214b42d385bd0b861d4c2518a4106831ac458a407791f601ec49680150e9610642d2895b0eca259c0fd814f126a258c4a98b451a72052403b42c380f624b400a895b029223ec3a584190b4a1d944b381fb029e24d45a28d3912c6254c2a9895d00ef01dc06f890505571d2c20c85a50b2e2d120a7c14f12c908b6360898a83f7258c4ad876512ce01ec496801502921d2c20c88fb0b4a18a42f4876112d208b449a8d39058607ec02a84d3175e248c2138919043a0ce4404880f134e26646298611021219ac3728bd9093e1b1422a89d10f26055a0fdc74b00f624b447d801512b605243b289670c5217a416184190b4a34e44a984631bea10bc1558dbf12ba0874582891914820d0440481fb132d0d064ad876512ce1a7c03d892d002a1d2c20c85a51a7205244d3889d11c6218462981090a62169c20e86310ea61be40fd8997068220444da84690a05107629886b10bb61ba21a0c69f002a265c408884f136a0d0431783898ea61be428243418c6211cc3588d60858710642d28d3912b615742a9895312ba0aae0fd8076845b1d944b3807b0e96106447d85a50ec225a44b18629058608b402a84d30e9a0d02116c2c311f618a403d895b125a1d2c20c85a512a6118c6fa842f1bde25745f1853908b20aac1108219108e21941168b7b19f50b0e47d85e90c5201ec4ad892d0e9610642d285350aba154c4a9895d1bea10bc22c82ab108e2194448847513de2dec661860f0082086467d42ab88b217a400a838884bf0d440fdc0df18d9070e2c58c46837303dc691407b867e01ec3a5841912b616940a9c7610b1e25a208cc0550092114a055c0f50482)) (q (ReplayFast.packedGroup 6 0x2644178832b083e26c4388410d92820274139408d92ce02342c180fb02a60b5c4ae80d3037e311c4c48add0d86136437482e7018f107c62e8830811b03ec0df896901a6259c063895d171221bc41b841f05ce14ec2718153011a1b1c2018add1276136439386e90cd624a2046c0fb037e25a40698967018e25745c4886f0fb2062c29d8797028e004441b841f011a25e42718867021a21940a98cb312ca100c49d872702ce24a415384ab0f462a845ae40c782a617045b780fb02fe106409c81c30e0e1ce425184cf018e14d42f2852d025e07ac05181fc818f054c39d893b0a2e03ec4b4836301a606fc56e80850592107c41880c7131a2a52164c7550b822dbc39c84a305ce2c520e1c1530b822dbc56e84d9038614d42a385e512a625040fe84a309ea14b41be8ac283fb127457541c382a62b7426c84031a9e17045b780fb0386128c27a82c90e02219c08481fd0a650b264b4893b0e4e021428b8363037e031c20f89bf0cd61d0c46a88e11046257c164838c818f1c9c06981bf1062031c3e888d705eb062c25587428387054c201893b15ba021428b80fb06c6034c0df84a503861c04194850110de20dc3cb87d912be107c0a3818b05d200443d141c3894a25a40a9840312762b7426c80850a2e03ec1b181bf09721e2c063c72701a620bc418883310461f443e0838d170e241c4c68501018e1394690828082a703ec0a9819d81a624d44ae853b0222241c62e87be82a7000c07d81531ada2a142e0899d05ca06fc20c8935064a24ec4f3840d0b26160c0ce81af094620a4328865b0d9a259438d8965126a0c8c2e08d6d133a1ac406981bf0272070c29a8547181a1794296895308ae11ec2708cd512c619242f48631114e227c41b898d11261f9c20f86790e5a0bd469441c392ca0c8c06981bf03862acc49683e112320bc420f882f106220cc4d387d1131a1f041b6818b0a0e051c1268087003629644e6432580062a142c18829079e0f2c48c8a8905e2202a0feccbf0a59054e2e880fb126a259c0fe815305ae2b1c4ae83cb0a76044438e893b0646205216bc5c116de262a0fec96912ce24d42e880fb0006106416b893b03fa2574192854712a6134c549893f13cd0c964ae89670b822dbc49a893b06460c94383873909460f244b281c30e36219c08485330a5a0d1423143c9899e1b1c25c86e4864b257449a893b0646259c06981bf0832294c6a786cb12ca070c206871b0a0206ac432886f1526269c3cb895314b2051a16bc967126a03ec27e813905ae14d42a3853b12a625742698a931a9a170420382b11282027457586ed092615cc2968325026202ec5b143258c2a318c00488c285af0b5c4ae84e30222219a16bc73b12ce034c0df851714a6353c20382b10d62259452080850e36070c4338501021e219443789a7113a20dc3cb87d9083e051c0c582d703be0044126828319fa11ac192884085af034c2808865134e1c6c04282d712521bec02f82828387259438d85c109c21c040e1881508c604241a2852c85af19ac45f41c389c21c042998109102903ee07d874d070e070c4b48075925a241419580748387364407d89e90e9903ee4828acd11ee03ea0ccc40b0b9503ee1e48003150a03ec06c82d7159a27bc4c988310f7e221c4b389610386253456e81c9032206645b78147083e169c01b82e70bae12fc0544acd920a165c1e442d787920b5c482859711ed2ac610e8a7e85af03ec19f83c9120a259c2cf858b15620f443a38ac70832128c3618b6f0b92103416b86e69563000c54281c292670c6c18e893281f724b407d890494b71c7412f49e78356103207dc3c907c603ea3f9c7f31afa25821e4c96913ce0f2452d4a9389a617046b24a5b925a036452d853b09c62ac45548d6e93cf0f244f34a118e0a096c1588c1f0819279e6c88d8f13ce2414496893515262f244ae81090b821544296870714212a2649688211269279e563890515121b1c6a786a513cd2b1e4ae8a93925a33b449a4a8988c617044968935179204246848a10950724b449a895312ca005406c88210636202455689a714b300fc01e8282900b06942dc41fd8e3a1c9c29d84e302220c8c1b78845100a205c412898d071a07f41c743c994a20f2452c896894eb184421c841094d71a643724a598eda25844f4cd8f120a102c56e8a4113d213643ac86ea879325a40018905126a0f241ef893b12321c9c191876d14b6138c29d88451406205c412898d071a0e3c13d856b034629624f3c73713cd296e3b589670eda2584482895d0b8227a62ca858509461cdc4f441fd8ad6068c0fe8a598b7221f4602850094a303ec4824a2592821ba2508ca530d8616542c284a293df15144b049e98eb61b0c4f3c5950945276e6c8896893a30c7455949b189c2263a4bcc1bf01a6061a4afc0d30f2e051c06981bf0f2e1f6448381870316021c58d4957800625aa491c4b30d462832480c395120a25841d88d3c82a7054c4b0483d811a2732414c8a915d21d223fbc1c901a6241c4d8818689f7002c10687110af213ea3f9c3e30387070c3a447ed8e5e1cec49e446b8c7218cc235845a8f27128c25289f88ecf04440b842fd85fa1ba23b2c23717151d861738afa8e9b0e1449a473d8e7625aa306cb6d0c1d1576194827b12a911a639e8468896f12dc6ea440f81c20c7e10d835082f3) (ReplayFast.packedGroup 6 0x424088895d18c2152c3fe412f8b22258208dc221185d03ee6e5890c818f372c47e408d811a24bc485408d87620eac47f406d80da33e414c407789c21c42037c8cb16661a3448b401180ee0234008839712760eac48c83ad120a167c2c5806f094605cc006823314cd023603b8003150a00441ca808d120a24041d8891911da35f2046c92d00ee000c54285970fe501de4b480770119011e02382330069023600883af125901de008896900cb0ed41d9839d06be24ea008c003002225aa00dc0d31711004600883870e9a24b400d85350a8e14ec4f7895312ba170456e8dd109aa014c4bd85e5014609d200dc0110e9a0e1c496832b00ca258400d825d19222b746be86c7148234b4375401b81f6004403289610e9a0e1c496800300ee2a146be8dcb12ca0cac20480d309fa04e400d866b0d2e1a3462389630bd2100c56e8297018e02342b0895d08ca28b44a9864b1549023656e840b065602345b189a302dd031e2e38579112e230c388401b9b9625944b0840902fe13f409c87490796102c56e8a4100361d6c5b786b1052e26944b185e9015e254c046864b19362574659886508b22f6a057c4d70dd90236195856508c63744298852b12f60df43858dcf042232e203bc9db00cb00443a6806500ee09746c78969184e262a03bc0110e9a0e1c07d892d065601946c7896900062a1456e8085080624ec6e5891912ce01dc4b280d30b26160c2518651011a034c0df886f10d61f644bc818b170e05940b3805f00c227e44c286b703d502362c1859309462e24280895d09c21704388866313390196008874d00ca2b742c184d9062a311c67a898880cb00443a680fb01a606fc4b480650cd6100c56e893b010a1c9c3a1892911aa238446d870109ca139c41187d910d20e340c58b8704fe141a032c0110e9a102c56e8a41117d006e3ac8571162a1682008c08d12c21dbc008800301f602344ed8a8512c227bc0df896700361b1c60f84090eb6169c52086c709fa21444a986f112c6326c4348889183a175a00dc0fb01a606fc00d895d018e006c232895d011a13f409c856112ca259c00880fb13b6034c032866b0d2e258c5c48add10d628b44cc89bb12a501964b38965003625742718011000603ec04689db150a10640bf813903de27bc069874900ca2dbc3ad840315ba1ac449d89d102ee24b4251832b0ae61c443d289a50bfd01962b88198803700441b180fb011a27bc06981bf0a2e2b74042812f083e20bc418883310461f444c687c1030e062c54f8507120e068405784a90036046c3db87a100ca093c6b7412f800603ec0bf808d13b62a14008896715ba145c4b2836312c2106409c81ef13de034c0df82e7025e1d6c35881310d3e1a7434b86df1232258c17485e912be21bc45385071676326c21386f312a6014c3b0848d00e6115c01589c50c7104c6008800301f602344ed8a85080624ec3ad86b116de0b9c0bf8add010a25944b08419027207bc4f780d3037e13f43a481770946159c27a819d02120de448387f716c61efc3e181630bce1f444c6899303162a7c283892d09520f84098419d8a5a14cc2b2847d0dd905de173808501a606fc25284b1097602a401b81470f7e1f0c3e8898d1326061c0c58b87153e141c496816702ca006c1f08aa10263246417482a7053a1f944fc412f85ce03ec046896702fe13f42e385a10eb22c52008c08d12c235f407d808d13b606740018a8502fe13f400886c7183e1a942d08a411629004649a80fb011a25844f780d3037e259438d812f083e20bc4188833134e1f444c687c10316051c008808705061c0459d412f81f602344ed819d12ca070c5b7812f094613d40018a850eb61b2c35889350e3627bc06981bf08320b9c098893b081a06bc299852d08ae118c23e86ed0cd61a7c34b891912c60ba417785e902ee205c40d87d110ba2684125863882ef0c8c38d80d306da0a0c125821f087226846da87d282630b9c07d808d13b606740e18b6f025e128c27a8003150a1d6c365841902fe04e40f782b1080e092434f87470dbe05dc09885330a5a118c240876100e600240158dc4849303ec04689db00062a1415889ef037e1d241e58a8309ae26fa097c965126a1c6c07d808d13b6000c54289ef01a606fc454869d096226fc20f882f106220cc4d387d1100e1f040c58a89028e004404383cb025d070e07d817f011a276c0ce84fd0b8e172462385a109621d640a9ca410dd104be49d832305050236001808d1ada2a1409781530a6a151c29d895312ba117c2e08a490eb6164c6c34153825e000c07d8153011a35b454280d3037e070c4ae84e3080624ec4e8892d00ee263c20f41c38b82365c3ad412f800603ec0a9808d1ada2a1436c80d3037e05fc4b2812f0a6a151c29d895312ba10242018add09aa17046e8893b010a1d6c2f286b10da6196c3328941013219443a481c3083e20c441a87d1100e2e1c4bc818b155205940b3892d07c22464030805f13f226140f5c27904921ed20e1c41900ee0f9c15f8233195104be07d8153011a35b406981bf025e25742718403127627444968077018d04be00180fb02a602346b68a850db20d8c06981bf02fe145c2e0875b0812100c56e86d31276021425086631052070c49683e1025d070e06981bf1552264c40888310f7e1de420f890712f20bb458d412f9232))) (q (q (ReplayFast.packedGroup 6 0x271a369c6290da5098631482608c8f191c4b246458c8a2592320c64112c9190e32189648c7f18fc4b246c78d8e259231dc63b12c91e8631489a28bff18a42ff45f98bf225922f9c5f312c9119631484648daf18a436b44638c52118a3ccc97712c91e3e69884fe86d70edc1b5478b86360eb457e47758d161b9222ec3a11af1094622e877504a11dce06a8a168ecf08740c74761878a12a4188818482af013c0ab47518776264a352c0551b3e1a92286c50d0a26057a045c08b08ed1bce1ed8cc88d67046c42a46a58aaa2b6a185c42506160612332c31d07460d2218bc425062e0612331c4d700fe1bac62c80ae8c730124634429184aa0a42234c6d91b1d0fc6198878e816305940584203821e06dc0a0418f831e239205ac32d1a062ea41f880b508d2080a30cc10106c1185661d84248b6709545a08adc8b4b19dc3278608871307041c4459f80aa09c22cdc0550a9e049c4a78ce902b5164627a852b1492171c2d2458f90ca269c0ba4579802a0c74394830e8a4708ec65044ab89ee04842974241889a09046de862485630ac43988994895310940f18184892b1ca41c7895502c60594464448183c6109223ec8930fce330c23dc4eb09d22e9c6498d0e88f327d44d5829488eb0cc407685208293052452a8c4888d7327c08882aa885b0914430406580ca25aa203c727061d0f7e0688bbc879316bc0b1851f10ea1eb21b8c52308c1035e06b88c686bf1e641a74345976a1d0a194c4d70dd50b5e14b8210859305943be42c38d660b0a15bc31d043a0e7c1a442a780ca23ea14ecac315b909261c882dd052508be542874883f7127425086aa83ef127425086ae823b001c005811d048603940aa418f928a1fc20bbc25516b104b6668815a81ff04b407f8c7c825b166c2c480ff025a0cac25187370e2217f43b2800c825b0cac07f8177025a284c0c78b5282ef166c2c484a309e60cac39b87110cc61644205817683cb0df413941c98c321c420dfc23904e906760f288b10b49066601e842d08f105c667986be828b1a6437641318d262b52067c1f70ee501b60b8899680cb033c03689691b1e25a40678065026224b40a281bf01a21b641d7829b15ba0214201893b0e4e0c744d988091302208c419838d071e107c0b18750828b00444ad8249120904c6008895b02720cac118835d020203b400681310f490196067806500db01b414c896680db00444ad869f06120b244ca406592d2363c49a82a712d20194496831b075e033c184895d00da084c19c80fd9012269c501406d8636044438e801112b609b413a8245006e0dc440b881d100e1f0c4cb80d1120a16444b081c9182d01964b480cf00ca258c1538d91019e00444ad830900da134c57c81fa80db033c008895b061201b40df823112ba24d420c895308c203f44b286c712fe0a7207ec541022211643258a5b10ee1ef412280fd02890196008895b00ca08c41848199045e06740df806c845f1c1439c8737056e357c31241318262363a0ccc30904622df434d86270dce355411786ed08861b2c130897d09b901b6118829b120a0d7c1ef89cb00da278a0bbc5cb0eb5033e06782d7033205da176c72f13220ac20ccc01112b60bb42c78587132a06645b7417792d205dc48c801112b6033c20c8329125a1db44b08d8f00220d144ad42d99abe0b621a8c25d139d0d1648280d115ba0c5426c81fb080633dc49d8cef12c50ca6239832588060fa216bc0cf0022256c15382d705db259c173c58f11ed0b5e3978add062a0ac44ca874705931b0c37342a792d21dac4b4801112ce04c60988d9084ff12c4575413184fe256a067c13102ee2464067829991ee004423a4291845209b2067c905037e0ec449a801112b6259c14c80cf125a0c6c06882a712ba04445de87bf100e07bc1a88aab12c6084c4a9869717fd033e397801112b6259c15889050532174449a83cb054e24ec4ae829108ce033a158cc231aa1033e29f81110e3a06fc4d4832305d20dbc40e87c3177a0514067883d0b5e058c3d442918b32161c4ca8c47149e1b0c14842a78b0e265462386c316de1b9c2e48a408533004412fc95b049f163c4b0413182ee004448c8935120a25a41d8824f12c61dac12f892d03de1db44048961134e04c4431425f92d2093c4b1891902ee1db44b389350022256c20c896104be2594363897f05320a7423084d3127e020c0fd8737183d0a763638ab91422191214cc6c70b821a945b783c90945097e482896112ce00444ad862904be254c269855704fe119451384890b02144c575804d04d2125213fc5c116de07ea12fc629002225840988683076206fc233846304fe192c43b824508b2150438d825f0f7a20bc4488145083e0a5401b8b0284ff352c4ad424f923205dc48283b112d224d4127892d0eda03444cb8809134e0c6c00a801112c204c41b7424f920a25a43b58919076206fc3b6801112b608e44b38ad7049e06744b0424f8e0a34ca0cec01112b616cc13f896504722b5c127819c84ff2b3c6a78460833b254c00889350262256c3148463033a25742a0845914b61ef44178145083e00dc173826f05c20982127c32f045e17dc34c8d450e2109262c88d9082ef05dc3a0817f002234720f7c21d067105de51c817683d71a0c0e1c21d052906762a58b9c82ef0044097895a82e71d9c4cb413192b6) (ReplayFast.packedGroup 6 0xc4421083f5116231fc0aa802f152a2b5456c82b30326301a60bc3f5116231fc0aa84670abe253c0a74c0d941e254a210cd9f18fe18542108274980f12ec0394c0580aa28140ae4c0187f22f5a522c8b1139629140ac4bff8ae2172a5fec14f12b52fce1cf8c84831f258c496895312ba256c48c890501be063a3cccc3b0f312fa64b58bdb8eba25a25ecc55912b52f5e5198966979b2adc0e9808297870a6c1f34bbd956e13542f24bb585de0ba43c84ae1940a2b825d7c4eb0226146a5aec30304b609b2543c32d077e2a1a534c23b14d1007600e8b5c975301542ad815e973f02a437684bd00e52e762678450971b07a40ea80830d92096c4204b7d866235aa5bdc70f066206c25b8c3d7164d2dae4f589150c3325ec30c800c96cb0b541304b6389a6124a50fc25b143d2d76342867319052d6612e87d296ab182406e80cb16d92d36197835c815708e400480490c7202ac138830104c126c6072811f136104a608f80e3147604a4041484b88b2235446d8871109621a45698bf9155204245fe4b458d862dbc2e282fc83e7091408481f2895f187425786e4968316fc4c74b3f8b062cee2c984a28b8707542e185e48cc70c543314b37940a134c0f38b338bca15c4575c31315d52cae0428282965312c42f24a95952a2d32593cadf03d2185258dc8230b1d2c2e0b2816713092c161fe892a9607118431f4b0184620974184826c946307a45184afd8d8e0bda57dc2c5057a02640c14af983aa07a4041449189a61242574c4d90bc92b6e1eb8a5c9337266c0f54ad589b22b7a4dcc72713712b3e52086ea959b0eec0b94ac787820c2c0f4818480a3049c0f3815d00a22b7a146c0f91aea057c1468aa68b9b15ec2e64ab989222b8c6274a4b83d207545254ab195ae34aa061c1650186061a421c84311011dd636087749557025c135483f87ae0d821a5c83f10a903f618e80fd06952aa627185390a01220e441895a896712cc51b4aa591120974538846095031d8c4b344b395021c14259861c952b07a456f4a938006251a544c3d7166d2a0e5ad862495031ccc5ad457f89aa122a2bec57d0afe1c42295c5c10f5e14aa539c4d503d21792535c2391b75299e11c8ad694b308e43d64a578b822dba529c4d30dd9293e2fd82570c85123e248848f095e128a525c08314521b24375458f874a25f2141c71b050511ae1c1858e87930cfc23541bb83760f220b9c38302e501b61c1806c94930eec57e478b87021e2a16cc49d05b1290e1c08c3c8a331c6428c43df87060f7a516c67b156126762aa899c921b078c4864175870605d24b0c4cd14d507be1d581ee90430e0c410419b8e82066a0cec07f03391746389896a8abf17442af45658ba215922b0c5d10ac107b62e881ec83e317440f845a38ba2168a2d0c5d10b41158e2e8856289bb174426e44db8ba2136a2e6c5d10b99172e2e885ca8bcb17944b041e983d225820e9c1d312c107560ea89608b7b16f44b045858b0a25822c1c58312c116062c089608bc317844b041e783ce25822a5c54b12c115462a889608bc7178c4b045df8bbe258226cc4d912c117762ee896089ab13544b044d389a625822edc5db12c1170e2e189608b8b17144b045bf8b7e25822e0c5c112c1133e26789608b1b16344b045958b2a25822c9c59312c1076e0ed89608b2f165c4b045d98bb225822acc55912c107860f089608aaf155c4b0479f8d461e7a513c3c50951190e22f864293930edc4e44a1786262aea359c00300c91a2635986888513110c2ad82888f3331fc3cc45a5885e141437e85a4922f0f0448b46bf88be2fca002c0050d7d28460278adc941b0cdc68249ef91ae26341de86fa93d3089c12b8c2a93cb17ec12b88fe93b70cbc113835c939f095c2cf44078646101a4e5c1e31bf1271e02489c4937f05f467844a9862612a24d8cb0d15bd26ae28b8461111126a612e8ac315bd26962fb800c934717cc38845118a220d724cec45f0955264634b87c081570cac055498f8d8e1d6a3d4c54d0f51262e22b863093131cc42fc86c10cd125fe189868d0d821b9a4bec55d092905262ad814892f317ec19a87108b37166c2318c3692ef0edc5e149658212218a4afc0850105254612e859e92930e841a7494586ca18da081c02f020524be22c871915a6321c4dd492390e222745b84917861612a40e882fa921b0c4456c471589de1c4224ac3a50929154e54081270aa61c52485c4d71835241e06883bb132d06c60d8852e92030f5c21246fb953e1d0a317c6fb0e0224a2314c6290c5d198e314866291ff25244b248fd8c522cfa1a8c35112c923de49189649193292c4b247038c521c0a463cc9912c9230e6f68964917f31c44b24889997a259243acb5512c9219e67089648de31bc44b248518c5232ca420c9e512c920f65858964906f351c4b248359ab2259224cc49912c920a65938964869b0d344b2481597d22592405ccad12c900e601c89648ffb29cc4b247f7965625923f9ca0d12c91f9661689648fa730a44b247d199b625923cfc79f12c91f065b289648f7b2dac4b246218c4225923dbcb0112c91ed652189648f5b295c4b241f383e625923d4c95112c9096e12d89648c7b18f44b2425784ae259222fc45f12c91b2636489648da31b444b246cd8d9a2592360c6c112c917ee2fd896484bb09744b247a58c52)) (q (ReplayFast.packedGroup 6 0xb4c1848d7c813f01a402380f3128e000c4b58337023e100c2048add0816073455b809f022e053c509817b0b0e28e208bc0190a2e03cc4a3800312d6283412e806915ba2adc4a9811f060e013c4ad855f02b603040cd8963143635f204fc069023e03cc4a3800312d610240e6890515ba2adc0278403127600643ea895b013e084c118892d116e037c4ec82b2813f03cc4a3800312d62b740348409156e102c1a18d7c80d3011c0798947000625ac00c8069023e100c56e893b009e0c1c6c28155120a03040728bfd125a000445b886f10262754159404781e6251c001896b1422011a034c00d01e6251c001896b18ee2b72023c00b04aa0a2c56e400180022adc0e9808305f208cc12c8177141a0032000c00100062b744b54001925a06b4000825d141a0a2a000ca0512a615644ad807d02ee00640008c7712c6003408f8a0d02aa09140608cd6800328144a9801908b2000c4b5855912b614d403e8177060e021414d801502720d8c3008a1b046a259c135864d048a011c084815508063614060893b120a2f2c55481a510ca21bc44e88130c6a18dc15985f10d6e1eac3c887bb0fd6045c0008222808f0c1c11a826b048a286c4b3864d0032116429a8923108e2194023815501822aa2023c53500fa05dc183811f0296003403480470152109c04f41ad833a047c03e817718ee00320cdcbe319ae084c4e24195956e013c054815f032a2c7a0a8c78d182504a602a8a05092103ee11489388067242c019834281d3059c0b189f8819f242c1a184d71482154a063c6ff0dee0e3a00cc95d024e03ec2aa801908c609744a78a71069a003200cc15112ba03ec2a785550a6a066c09480c7024e14cc2d381b303920cdc538842104b203a406080e50006254c4b58905125a100c3ac85c7038e24ec0d6888f110e204c3ec898d0566062c00c80ce83932574093894f001a257409381510a66012400781b30b4e257407d854f0aaa14d40cd8129018e049c4a7800312a625ac2018add0eb2171c49d8d85120a071c0d68887131a223c19a80cf92b624b406f8a7b153e037c18e881310561f64159818b030e05941c682a1019d06b60e3876f0bae259c3b684bf14820a8a0a8c95d01f614d40cd8129024e253c38784e109ee298c00682590092334c51a800318c224b44b589050806102c06f893b0a0221bc4098d89056503ee4ae8127129e0b1c07d84ab001903ee4ae82c7024e253c0068af5035a07245c881511a6e13dc531825d0b3623bc05281d7010a030412281ab128206d409480c70006118c496895b12d6241420187570eb224ec07d8963060a19245b443058bd20c7400a846308ae18d4453889f10261f644c68893069e084c10e8219044205bc3d1867912cd0b1e4ae81c9035a2e440a889411ab90a8e6b88968839325740938377195d06b64ae812702ba2c8402a804f1746298c12c825d035a020a0cdc95d024e1ebc0cd8ba314c6096412e819d11de020c60281ad8366118c58b419d809e2adc0ae419b92ba1ebc0938b21060a2adc1bb88ee825303cc4a340fb84ea072424940e997221ebc09384f7025202fc64b81ad0af61734201817a818f0e546d580c7024e03cc49080e9126e100c1ff84011296020c027819d02ba34d43d740e9818e049c4a780f307160e7c48186bb121d031e1ca8127129e03ec1c5839b073a0e640638b1d0d761bd2063c0e91b4a031a074c91b01d2340207dc2a3058e000c4b5840301f6066c49e42c7824e253c352891f0dea0b1c35dc42116320032352c4030d4a0eb400189308d4b049c20083ff0106013c201819d02aa1a9400189088d4b049c4a78d8285470e54093894f05360ec41d982a30dea02341ff84011b0628ec04142a38546000c49e840312d915e6135831515b9154e30d86ec88430cdc53184f704b204a219ac0f50ec90be617c8a60844b0c5455b84d904490b4e0248c7485230cd412a822916460a441698a410612100456b8296844b00ac4514201863a2fca091c42b0d0a2d0a079c12312a625240ec820101e62ea2100c9490842154c4bd892d1896258c3cc85e90246254c352895d12b6138c35d8d830402089450b891912ce328c44883f907da25ac2bc893a8d7725240ec812312a6015435d8ae113632b7c1fc837d15862f5a4a4c4210aa625ec4968c4b12c61e642f4812312a61a944ae8213120a0fb449d894912b6138c06f82b3101215e40f249498842154c4bd892d063a312c4b1812312a61e6427e894901822ff41008225142e24645f989669293048c4a9855b175229140f38259142e10245eb46bb87ea22c40aa45538246254c352895d00aa108410989b11872047c496895b07ea22c460281550182038c48288b710de204c6a082b3863a2522091c42104261e6423384630246166c09383ed07ea31fc4a7893b116205740aa8535018200bc4ad86ef1b060034496890507f22b7c05c8c9707ee005418e83a112d602142a985a7069e1ca42b388091022208c47189b5071e1d4c28381630d721aec21489f883cb0fe44b5419388b22b4c6438b34824731fc0c98123125607920c9c3f5116231fc0ae895d182e15644ad84e308420fd44588c7f02aa0fe44b585350182084c3cc8adf07da021449d819312ce2a444b18239046a08a449689191b0a0c741cf8905069e20244088823136a303c2c7419395be) (ReplayFast.packedGroup 6 0x25ac00c851708ca018c00e895300aa01a412c8067081600d204fc8b701be05a201aca410686020c01a892680cf003c4b3801d12a601a412a82590002026c00c851708ca018c0798947000625ac205816f018e2904041823709ae1fd4485401d8002003c03389670136006428b846500c6258c428891901e6251c49d8399000625ac2338ba508b2027c122825904aa27d444f88a51126217c2d480a3125a102c5208083018e013c4ad855f033619bc59a80ad0039031e19580f3128e000c4b5840b029e03fc3b2847318fa2e2c00683e9023e284c397817b0e2212843d040a393ea229442f889f1126229c409864b08b217a410e831d0386330c1a786850ce602b442d878504f607fa04fc4670002003c03389670136006428b80f3128e000c4b5809f06562e8c0248579005e0de46bb815515ba157c0eb83e7056228e204fc0f3128e000c4b58a0d0032145c2328001001e019c5d289670136018c4b18851123224ec1cc8add06fe021402781091b9e084c4bd8193125a256c04f868312d21674176409f863a192c22c847903862244411887114ca147428f82cf0df216bc578817080cf259c04d80190a2e1194031896310a203cc4a3800312d604a44a98067013e2b741bf804f062a13640848dcf032a084c29a85590326256a04fc0f3128e000c4b58ba3009215e41128adc80d303cc4a3800312d626f456e4067848a258c00c80f3128e000c4b589f5113e263456e831509b2065429a855912b6138c21784fe80c7019c034806300ce09645e6829101e6251c001896b15ba013c18a84d906fa18e437680a91b0a1a64039406980ce09640798947000625ac56e807d019d019e14880f3128e000c4b58a0d18960034024857880c70a4449d80f3128e000c4b580190a2e018c56e807d009e0c541be81bf04ea361449682131896019c2af814f142605540bd80a50afa185c376406782ba056c05280c10dda19ac34b8ce312d1018e00c85170e1a0cdc5d1837b14aa312c024855f0c4600c40ad403589ae10fa007c0f3128e000c4b58403000203cc4a3800f0db2000c4b58add009e00d4005811f1b0a018c4b182390145018e005811f000e180412186ef00ce055201ac0f3128e000c4b58add009e000448c800f042600644bd8c4b12c619ec01a800d005e018c0af8535022e2b842ac895312b6138c53f842f1789018e0798947000625ac0338adc806b2464625896301e6251c496800312d62b74027893b0032253c084803504020304031815f00cf1dbc55b4063802a0e64178806712a62874271806280cf14d433d892f0ede2f6201ac0f3128e1b64568820701e6251c001896b04aa006428b8add189624b432087550d9a00d4086894d12760c7448c89470732084c48283e71aa2256c57380df15c20d3c4ec88b6806b251c23489690ede084c2cb83e71aa2063a007c00101e6251c001896b0032145c0078ba30812026c01a825d0b3e28342308069001900d607989470136000c4b58add009e1b6401a896300ce003404f811f1b0a028e1f38d8f12d21dbc39787490b062d6a033c03512c603cc4a3800312d6095407d40358032145c2328851123203cc4a3809b12760e6403384e309fa000c4b58ba315ba013c1788601006a018c496809f129e16cc053835d02962fbc245409f9b76003204dc0f3128e000c046c40312d5018e33d821d1946226c4008899136a22442f48085063a080418780c101c2037c3968063120a10d468a8cea80cf03cc4a3800312d62b74027806704e101a62fd883505ad019e4ad80f3128e000c4b58add009e09540068bfd023e02340ad400f81e6251c001896b001e2b7201ac95312c619ec60c866e801f006428b800100d211844a980491232003c12e888904d6258c051809b00ce127404f84fd089e0cd401a892d01821d9a04fc0f3128e256c0dc808d8ede1562033c049001e0974135809b01e6251c001896b0032145c0348461106a0024251806712b62ff4225406781e6251c001896b001e097400c8517000201a4230883509462464444896309fa045c19a892d043a16540c7400f822e2adc007895b0ab206e2007c00f065624b455b807f000201a44a9804912320064046806702be030404f408d8656006403489530a720ccc49d80f3128e24b4384870d08b2145c42880490db22464001896b02aa030469282011796258c2d3862511fa1d6a033c53908b2145c428810902962b4c439898d1126019a007cab7000201a44a9801908b2145c42880491232003c0af81550a6a1564084895b15a621cc4c6889319a624b4033c4e31946258c046890500ce109c27f408d81be2aa2007c64d0032116428b8851010a003c00480f3128e000c4b580c101ea360c5fe8905011a14e404f814b08060dfc49d824509c614045e588651046227449186350c6e06942f880c70d6e0b243c8409f8a72116428b8851033a04245698873131a2aa2034c04901e6251c001896b0032145c4a88465022e281456e8ab70afe00c40af404783b62412000c04700d2027c006804904660be40008bcd02ee045c4b341778612315208bc0f31ae5000602480f3128e045c4b18335143635f4000411792a608cc02481170032256c2718539085e05dc135824504ba27d444f898d09fd05de03480f3128e0c24009836712cd045e024804701e6251c0a787650002))))) (q (q (q (q (ReplayFast.packedGroup 6 0x26e2a589ec803b007404d896707f22fa204dc3f912d600744b4875f018e2b7a03cc14b1231007627e892d04b223ec00e807912320fe44b583ed12762f4c48283a115be02143318953021a258c34b87031ad212c45658cb480f30f6c34f8b4707f22b7c57d80a5082500766a083f912ce25ac35a892d063a23ec06c8015048a00744b184b300f2254c2a3864d06ee2b7c0428a33164e0f741ed8905123205dc109821b042a12544138869114218cc31b85e70dfa1164388850312ba13d42138a8280f32b7c49680d9003a258c635896b0e520c7404280531976084c11a8919073e2f5c1a78b2703d2135440483dd0152208c4828073071e255424e849f02ce058c13c827d0f25019e03a8067002601d40008063013603fc4ad892d11062b7c47d816f07f20fb449d8117003a258c0b88919010a01e40bb4171846a2aac0b84177925a0c744b5839f17ae0d3c593880910220f7441189050b1e025e02f8431007a1e0a03cc063002601d404d892d01fe256c000888311f605bc08b89670c9a151c1fc83ed127600744b1896b0d6a1ca418e8adf010a00541b1821304d6025c0b88919043608545eb8b2707ba24142c78827104a21a4473875300f21bf459840799142200c31984e309ca139c3be8a4710fe01e42db417187b632da00ec967125a080400e8918822f0fb449d831d15be045c561896317a6254c2f4864b085e241409f83a112320d7c5a383db0d3e084c57d416f87f22b7c07dc0fb12d1056e0308b0a82970f64482413f873e04ce10e835e823f19c4340868881ff026c03a801300c6000447d80ff12d224b456f83f907da02144b5893b049e30045618bd30562254c482839507b624640868963022f1a5c69686ec821b034418e85e9043a192c1a780211636202207fc0750026018c56f83f901f725ac3af80cf8eba259c063c4d90dd61bb432d862880cf019c4a940ad8ebe25aa04dc07500c60fe44b5809b042608c411c897b044e24644b185e9015a256c239841509e60e541df83d7127625a439486830e86236c44a8611052a109c4a985150ebe155a05ec53b0d063222056c00111f601d404d897b14e2257429d823912c6084c03183f90ba225ac195837f15be04240c98953158626c44b3875d01472dc44b4409b802609b203ac013013609b404d8075128e000c4b5800111f600d449684030022256c23980ff046208e44bd8357046e0fa453884f308a6158c127409b800223ec4a38035125a0cac008895b000625ac12a841506ba102c118800111f6251c008895b006a24b4239800312d603fc031823912f60d5c19284f301fe0cac3978d030e221e84250817b06fa0fc203ac00111f6251c01a892d000625ac1958409002632445608082802730ec00088fb128e004401a895b125a0cac03a8c91002629044b3407584aa098c20a8b8a8027000447d8947006a24b41958c910026251c001896b000223ec01a892d080600444ad80ff013611ca031c00111f609740078063128e000c008803512d6256c49680ff065611cc648840300ea004c04dc2e707d101d647d89470022256c239800312d60cac56e825d080603fc03a896907d208c41358b8b013a028409987690b82152c2f2407591f60a644a340639016018c4a9406787ee2b7c4958ac080c70004007806307da0974233807512c6019c051809b06562e2c1fa810101da04cc00684ef0bf608444bc8667052d026e031891908ce01d44b188fb125a087404d40a384260004233807512c6019c0078063123223ec1fc809b08e60f5c5f4409b87da24ec1fc896b0e52258c327867b125a0c741cf8be9013620244078823133215741c7866d0c262f4c21584331616241204dc92d073e0c741a7876301a2356c593407584ba2a9456f8c4b1899019e00088fb12b6003c031891907da24ec12e806707f225ac04d80d300ea2fa204dc92d0656026c44c89b50fe21d744ae896914e20f5c268409b91ca084c5448bda80d3204440789b5133230fa033c95b063a08741cf8883151a28b2032c75d12d5018e1fc8be90db200761ed8bd7164d003e12e800111f6259c0078b01061224b400a8035128e0fb44d48cab107a09cc1368c791276254c02b8a71154a0dfc1fc8d2d12ba04cc2308963017a25ac32287290d6200742d685630ea635d4473895b110626343f8401d86122a5415a86ec801f259c12e800f065622fc6488a4104da25ec0598a71003a251c001896b06a20a74230401d84ba0cac6488a4104da08e45ac8adf1a5a2d4c1eb86ed09721aba007c91912ce097400088fb125a00540078035128e0fb44d483131276254c41e827304da31e418e803700ae0fe4042896b00c60e7c10984ef14e20074625800d0a92258c10384990f7a205422b86b100ca0d3c0608d7480cb1ca440488111046238c42789550ea609e413e85ab098e10ac2384063912e11844448242803b152c00e403580060e1c032401d84ba0c4c54a8a71107a31e4211800d06fe2b7c24c8d2d0a521792007c92d002a259c12e88fb12b6220c008894707da26a4189893b12a620f4139826d18f20e7c18e854706fe00dc109805707f204241a7808512d6202440887291046238c3e189b5071e0e3409f819f04f209f43c3888511721af43a98aef169617542db4001801e259c000825d00d1000600080f3128e003c04d89670006) (ReplayFast.packedGroup 6 0xe3c3a1827902ce058c25745ab8e32212a2cfc0c114ed167626987b68b372d044b545038dfa180c2814591885e0d3c1af88110dfa26d4658448f8aaa01543f2845f0b22123a2c7c90b010515fe06f89768937126c3fc457d809e02cc662457b854a15e61118424888f111c41441498886052407384f3177115b61db8d788ad30edc0cec19d120904be09789048ac70344482455b8a7a331a0f0c1e11209154e1978d56866f110c2ad80f912220cda294c4ef0f5108d615282348a47293c4ce800c8a3303d46cd45118e562232285c3bb120913461e083350e921c241424145899e0512263c0d90776141c4ec8820895f1e1c15444a7885e1a0c64644998a22188a09ec21d0d0621bc4358813133204f464040fd81b20e0c07e4317830a07a418b40bd877a02f224bc3bf0951125608a836e892710bc2a1847c84bb0d7407883d2800b116418d85e9002a1d2c1d5821d03de36fc4048433134e227412e836f0c62092c126811300091246148827288fb037c0e1447b8a7e0344566403380fa02bc485803318c500c6289803117dd032e27380cb0a0111e646b86770e4e11de1d4874287f328c41fc42d38e6211120e7c1cf123108d611a891885370b4c48c418d853606320fdc29b03f505be14d816e832b0a6c0ca42df85be246217ec2fd12310896112891888e72b1c48c44718a162462237cafd123111a657d891888a72d3c48c444f97262462225c621123102d614d80b4888b1bcc48c42f785ee2462185c30b1231092614d8248823b0a6c08e41f7853607da21fcdd3123110f64658918826304c448c4423960e2462116c22d1231108643a89188827316c48c440b92ea2462204c8ed1231100e503891888031ff448c43ff98622462142c28512310fe65bc891885f70bec48c43f7958a24621fac8f112310fb614d892680d701ac48c4073853601ca1f5c29b0d590ae615c891887d31a4c48c43e785361aba1f2c29b0d550a3e147891887c30f9448c431985360c62149c29b05250a5e14d8296857f0afc48c42c1858224621edc6a712310f66354891884870a6c12142bd857a2462162c2c512310f4e14d83e8879f0a6c1f543cd8d1e24621e3c6a112310f0634f8918856b0ad448c439d879e24621cdc3c7123108ae1158918847b08f448c4231846224621ccc3d312310e2e26f85e4870f0f3448c437f96560612146cc7d05190df611c8bb686f72e043a1437985ca1b4a1bbc36307420f221b3c70d1185070e393850710de21a440988db03860aca1adc0d1070622ba1a8c5e50962137a0e1c1c30c0a195a0e1c86911b6219410c8221002a1c9c18e8657061e19c434081c2839f12cc0e7434d8432088446742bb857624621a5c917123102ce0ae80b302bd0d160f38343972e2462144c70b17660a2219bc0f91af62a9a091c4c102450cd61f0891886670bcc157432b86460c3a099c5e9085e04ca193c699095d08fe11f8918864b256448c430d8d362462123c24710c10a2e269828a846b08d462a430988ee308423743078ae21792182c7d11b3a1bc217cc7210d061d0a176c3b719b90b9e6bd836085b716fc25c84a285af270448c42cf8bf60032129c3df01a2094a164c71b18210b1e10e809e85470c741d08cdc854308d448c429d8dd62c5414cc4dd1a5a01fc0508291945e0982049c5ef0cb1022e049808a85172f342f2428186462552131cb131231097638d89a7113a33f431a42598e321164438889d17322f8212ac30d123108ce1e08918844b1a3c5a242158a6e13fa0bec17d042906360c6829305b61902111c3db123108565828424840f03444bb41ff869610f20edc87109d20c3c2b4851883af1df408a8790839b152c4ef41c98ce61a143c641c389ce13944c2400f801e24d20dcc3a50e5231042ae8b0a835b139427f41a589a62e720cfcd6309b9031e11480c6833b16744ad419b867e064e64f88fa831f152447d4177802624d20b8c35b107d05be38285f90e9222a4355415b888a040428a414b8dfa11ea09fc0f91751045e0278184821b1fbc3c840ff8e461c9442a40fb864e3722067c4b313450146502805107f20fdc56f85cf1779031e2fb89fe815b1c74438889d124616a431a81131541028e02f805d064625f2033c067071e15b41a240679046018e46a8742803b1ae413e87df10562552009c01300ea019c12c801d00ca25ac0568af900c608c4132823701461d7430a896715be0f5426c8b9e80c701d40568065003a004c0318adf12d62a240678968815b019400e806704b201d4009806315be02b44b48bd7018e2402056c0ad00cb0fe403a401d80ea0fe40008063002601d4033801d00c9031e0528702803b23ec00e80c712b609541bb8adf0a46003427980fb096622ac4ca40c792d624b41228963018e04344b483dd07b60f1448289191276034410e8729056620243d9811701fe254a08dc18b030e017c0ad411781a20874159880f13322024411831d0bd2192c0e18021027e19cc2538b0b188104364b5895b01fe254c231875f072a09141be8adf07da021449d812f120a0344086809b12b9043618e864b0e4217a400a89f5114e227c409882b0fce2afc1c7895509d213ac10c811b02c60a0424b847c81ff198c56f40c792b60ac44b4896b0ebe2a52032c00100c6004c03a8067003a01944b4895b17ae093a032c06512cd)) (q (ReplayFast.packedGroup 6 0x7760ee890483b3076448243d187a224121e1c3c312090f8e1f1890487ab0f5448240e381c62412078c0f11209105e3a584168d131d2c36b46798e961b52336c75b12d517162e2896a8ccf1b344b546638d9e25aa202c40512d50ff61fe896a87f70fec4b545c78b8e25aa2e4c5c912d51966368896a87e70fcc4b546378d9625aa319c6c312d51886363896a8c2f1d644b5454d8e7225aa257c73712d50f262a689e081d30e940744315874e12ba019c3150065019e392806681470e94051401d8e56007205ac3c501690d3610e834c83b71c640ed42df893e0b7a1c1c3630791094e1c182528bd70e8c4dc44fb8a763222105c20b09f5148663e85208b830e0c483446f8e5611ba24ac71d09290a2e502828a86b70eec1ad45bf8a7224ba279c0df0ea111d627984748b7b1cfc4d6419f8462067a2cec3150651162e11c8c548b131c745d74469940a2ef2185c94108d108ce119830a8483040412040d78a8e035a21fca6f087d02be18a80ae86730e5c19c44138e62104a2c2c33f0bd5114e1cc84528aff1a344c4452b85961d12253c74d128d113e4b18953000a23ec22c8539125a129c09244138d222eea09bc13717562ce2207c13312cd0a263a488a91b0217420a4c2890291102e1cb85811372037c4ad43f993560062166c2cd11a10f662df896a875f160425143ad806a23ea1d5c4bf0bad0e5e4ab8a7d07560e541d68905072e0ebc3f687491b020f6442b43f792b6004447d43b58746220c4dc439b830e062c02f8b0a872709d41ae802713c50e1e46d839505f20e6219ac8b10a9e053c6c94325843a0ee454e89b705f10c1e06981c10315081650284d303ce0c1a075c20509fa2ff407542d9893e0b6216bc51708ce01546068c5503a324ac0e88dfc857f103c53c8c6f06910a3e3d282be847f16042218a3f0b1a128a11ec5c112d508b6189844482fb05f44b5419d81a203640ce422b925a24d464f8996833f0e6415282ba83131be438083a503160e3402e827b04f22a6a0b0c19f0dc90496000812512d201664b38d8f00b2251a092c3350816114c4f140598e821da41fc8be8800308f419289690002251c1cc89bf12d61d7c1a24001847a0c944b4822b0826241416b80f912b60304197823f12c6000449a841900060ed44b5822d14de27944a9846300b224ec19187270eda05844ae87af0b8214ac298870b024a310c2064161885e14e44604059865e0e6c147873b070e0fdc1c9866b00b205844dd81890fb2226a16bc23d04562d3211ec23d0dde08c41ae423d93c608f4537804904e908fe11f844f0dde0d7438682d68a171c74191880289371b24170864488df19cc3f1431793c635ec18b43c7918a22b422e435591f20efc1b48d7a862f2c8c00642db8aa216f42f2410398f62412075c20501d602dc1aa8102854f0e9c49d428781f215645db42598b162412112c589120908261df831682e308f41eb8171004600a40e1c3f5054a082415d413d8d820bda03ac947000a363a032c38d071e0a1c0b3849a800b0cfc4a3896f152625ac0e1813d000a295c3d785c10946133c2f28bcd09721b2c5124005952625ac00280651269001609e807508ca00140948952800b01d40e180050946133c4ae8947002a04cc4b48225078e0a9c453881304b10a9e32584590bd218c43588a6f0dd109662c6859512b6290c4824225843a266c54e40758386001425184cf128e2a4c4b580751012269c430824511fe1c144c782db106d01d60f783c708dd0016549896b0d862dbc2e28a41000a17e42ce8b02800b2a4c4b58b6f128e04f44ae8075126a194436c84650252254c32580050bb608920e1c947024e096447d8011038509662698a9312d616fc502893f0515049e09381c38b02256a09eca9312d60a9c4a34127827a049c06f8502824f21944048953085e1fc44ae812711f6151c283412789ea16f409989690f5e14b40938935132e1614285413d92a610bc0998969134e185c47d85850ae615c448280df027a09644b58a93069624ec0e185350a7225742968109024e21b449a425992a6185c47d85730aea1884231864b0bd214ac12c413d81be1a0c10e857f027a203c282899917b9096612c895c8c531a043a146218e722d0230bc42f026625a42a38013126a131c281c585120904ce2c1813280d301a4408880f136a266428186108c2b1b24373460581a60344492460389a604a402a86eb0c7a09ca0a9c27b119904ce0a9896b02662a4a2fbcbcd0f5e364a099c133188e0c4c2c886ed12a6133c251897f049e192c2f789628267165c0998904888b079c212413396761a343988983125a093c4ad80df088a004c49a831312fe164418d89530a8e23ec0f38a27127610941d082230bde04cc4b145ef8d1a127c2fa8cb4888b2cec222893b0d1a30522c8c31314a5111659d868d0e62260c49683a1063a093c4ad80df088a17bc4b1821d0b22254c2698aea8bdf0e8418e80df0bea370c1a78811136a141c2138a3e8bd7004c64f45638bd619cc30540e9871a310413c80e887bb0e541ee8563132d17565148a528ba3160c2514153967e1b0c39781530eb5173e008894682a71b0c34685c50bb6054a2e6c0d90a76138c3178ab2804b1c340128aec8b67005438b891c8b5f1b24386825b0c8116b6277854d1995122655c8488895f1c9c41388db071a) (ReplayFast.packedGroup 6 0x8ec310826100160024197820d05720f9c4d789d30b16041215cc12508fe090e57c83428477196c25186e10266142413682e304ea1b7c3448a93149627a431d834307ce219c27c80270019089e00286df0dc2196c00984b90266064c121822d05ca089c251850312a6143c486804f057209d41f3823b00e5143e496813312d20b940f386df030a020c0d985e50a6a15641e7830d1276256c4b184d7885e11f2148c2e50d12124411bc04f097d089e50b80550522180a002c013044e090c253823708c6004c1138193026612e400282430cd625a42518953125a1604281895b01be135c390865711b621a4554895d0f5e2b9226bc22d02660fcc25f83cf09b20ae44864243926a25bc4a3422789ae04cc25c80050a12089c11b824314de0c0452086e307ce06cc0558a6b051617942ac89d6848708dc1138133097200142848c55002609b413a82e10092098410684a30b02274c121450984720f9c11844d783a6089a121c3e70249089e0028237002612e423f8313044e178c3754227894e0c4c099834307ce08e44ee845505c200241304005802612e409984a10cbe19741218005032611fc189847515fe089c287850913b62e0c006447583c20f5421242278026001423f831303261a2c26b824308ea00341138454851b04cc11681e707aa0a342ac8afe897f0ff41fd8082800b004c34584d7079a128411b84b902660014189822d03ce1bac1ca84d90bbe061414683cf032e05640d7808307f6113e4b4895312c624b417c87c503d50a361ea8aff01f20a32002c0130d16001409c84b90486135c2508237026615bc25f85db0bbe15e4006847515ea256c4b48935089e25722bcc32f044e0d744b88aff01e115be0e9865f0dd629042b785d9152619b22b7c5e51526171226bc4a708fe074c01844a789a62822018ca0500aa2b840188b628487002411b801304860c4c63c82e104c1090e34584a1002612e4099847f0092090c2f085df0ab21bac57f8a4101de06bc0aa447f894e23ea121c1d30a3200164968935000a258a0e9c1d30bc62b3a11bc4d7079a197c250847f002612e409985630ade1b8c2f184d90bbe134c4638a93084a061411b800d0af2064c12183cf16ba038c57b80828af30f5423a8afe846f31e412d8083035e2c840c983d5046e2bfc13a810118fa1a522b7c6eb06262a4a2b1c66d0bb606cc56744d78972127423f813309720f9c53780130ac609b412d8257152611cc57c86eb082e10941a185db0bbe134c0d780790326135c0ac853112d22ff44a9893b12ba24b44b1842f0a7211f22b1c013056a08c40c9822d152511fe25c8133061a1a2c24e847f04722a4c1898b8d084a1bac26c8185079e158628184a288ff12e4345847f04da096c2f986eb0bb613642ef84d3010606bc31f84d7894611842b9852c893b0e7c2cd84a288ff12e41898a41152617141cf866c88ab1bac13a84d900ad0eae4ae853b11f50e7e2a684af09450c0e1538968806700cc3108a850cda15c435442c792760e7c496429f80120cf20e4c3030c2900ce0e48133053e00cc1ca83c51ab60f5c163879f0b42264410987d1084e256c49d892d063a037c159809f102225744da845f0ade2b92163c03307ae356c11183c5072a0a7c09982c708be11542aa853511f6258c4ad893b125a0704302858516ae0c7410e89d1155a2a5c40884e1006e1efc44389b50282141c0848427007212342d383aa88ab2b9457185a0858f257401983d71ab6088c1e283950266258c4ad893b125a0c7416340338ac61ccc3a48033053e0c4c21281ab09121bac23f8a1f08a91226364863d1586020a22ac4d70dc62804041412b8bf62c3a019c12b05620a7c52e825b08aa00cc041445586262802095c5630e6615c42b98749093a0ac414f8a5d0266191436486df091226a450b85610072302c003812b08aa163a151c95b12ba24ec151892c8ac70a7c61284a3099a1a7453643058d0a018421587da853f15e40e4c97f13290716394882311c60a042ae875304fa09e4182403b8e522024408880f104626641408c410aba158c13c816502c6059c64986130d0a0a7c30681c900760712182c7771165058609983050d2e23dc36081608b5f0c4c35545798d52254c2d7849d0de204cc36c896312b6003c189831b00d229b412c84dd02d202942bc406986360c4c099895b0a8610bc1e081691ab601a4355888280d30f0410e866b00d212a618d8a99069e0e7c2544169843a037c53b83b702d116be3548733125a004c2688983062616bc4808ab50356287c05a84168d5b24b41eb8a188d57076421245af86262f3c68189010f1216bc0d584168d5325fc251869d096229b2254c93b078a12a42c288fa83931e9c4fc81c916e91a9e31086448d4b13bc2a5823d0a591a8645e8a41080a020c04680530b3a1244310469f8f92058234dc3d906f11a661268b088d27269c4388c08842b138c10a404b809603bc0af46478bf2199c3368647047a1182347c98b0a61135602984d500d602a21bcc3790cd91a3631986e882ff05fc5e143d382fe0f4a0f6c17f03d907c60bf81f08b4305fc2d045a382fe168a1e7c17f079d04160bf8104820f05fc083407382fe01ca038c17f00e105ee0bf817a87c30f8448245978b2e24122cac595120901ae03589048323064448240ef81de24120cbc1971209))) (q (q (ReplayFast.packedGroup 6 0x1c2c38680bf06cd06b629c842f09c6263444987f1035a37a45aa40dd81ba107a0dac0190266251c4ad801111f60ae44a989670252004c49a895d0512286449683cb12c619ec54281b5055a179c2f4825d0417004c2e284890cb2199c09b82970106013c0aa86ef06ae0d4c1058210855b14e421784e3178d037629c842f0e3a138c4178831134e2634449836f0fe206b46f48609022603745b642898e3a0bc44b1867b072e08741c081ef0636202440789a70ffe125415682af0b2e017c02e836d06de0b2c0fc8113133d04a600c894712b6258c00888fb0266259c5428125002624b400a83970b2e037c49a896f1486202444e8129047a1ebc03386b1167e22bc33381090bd219243474129802223ec0098597024a24b449a8a431012269c4b780df12ba138c094832d086a10e41fb828912750fde00a831b0bd20c3c4d38bbf0a22244c39681130767092c4c2432d9486138c40889b5086d04a6542812904bb173c3364129824a24b449a831b002a0f642e7836d048a19042fc8b3a8033251c1fb895b0c0604a43d7823d15ea145c00c894712c625a403a892d12f6097419689530ed6259c30985730bc10cb628b80190f5e08f4233876b12ce184c03385730c6e188430a840c84bb1c2439e825d1b5504a64b4894712c60ecc31d8967065a04a44a9432d92ba119c2e6832d08c2192c2e283d90c42232452088b4865b14e421784e30d06173431e864b0e3e0cb2322c6210dd518f65bf87428c771dac4a3462f80aa28145f68c048c07258c30189468c2b118c1a14613956e2ba2306c00514a5180e1fb80130bf70494496807592d201d449a44898c820b84206438b82662a1411e87af00ce164c17289e7130e0e2a094c4d3025211941458489159d15ce39e857300cd16fe2df83650cdd178603382e513ce10342ecc1af18090bde31082f68b9f199c59f45cd89c614e42e64289950a0e7414445cd8d0610bc3c78c8a8b3712bc319806689171194245428b81020a2a2c7c6670cd115e62cb89688aeb12bc323457385ca22f40414329865212fa0cac559032915be32c8bcc8517171414544f7862613da2b1c42507fa0bea296c65d0cb61fda291c061085214042618869095911ae06c846a82fb088c0be446b88d62e22290cbb300aa0fb2287c0a3060d02d639a80b51829120651484808a130c4c23a41d987aa076421283fd145113de31086eb088f136425f440b83ba10921dfc4bd00e10c460f48bd085830c4425f41fb83f61682015c2c1057a00ac03843ab83ce17921a1c7af0b8a333a196c6210cd90c16260830485b72614585872d18810a4e197832d05ba0a4a15cc96712c6193c4a9428d8be61f041f58667095e0a1e31f806708c1090e0048bfb16ca18e211dc4f714d20032113c4470a4508162898c8e839b00143734195879e061426c8194824f260444a877a811b0f3c039818509b22432033c23d0cd9003e11e81cc800b001404684b90946196c32f8562800b04cc4b4808d1a3e258c66f80050db22a4c0338027125a0ee4192844f001d0236002808d1526019c102802712c6049c496408d8a0615d42b8813312d200143358227126a07943368947000224b4046840b1275089e09989690b02256c28185730aea15c4002866b044e25743368001125a0eec06f8d79115e20444c08109136a236c29685350df5089e2ba85710cda16044ad84e30a2e140c2b8813312d2001436f80010c6e24b418d8a490a6a17945e683aa82a304540a8420580ce04cc4b480050cd60c3468f85710aea1604281895b040a24b400080270cd908161de80df0bd624ec082898111b61d0c39083f2820b265c0bb40ed92b6037c47d81010c5e297c52489810df2236c32b4067826625a4002866b01da24b4033830d1a3e08fc1dc8571040a256c44188fb0bd6173449d895d0aa229cc0c24067826625a4076892d000a19ac033858103ee081444185eb08e624ea033c4b90946196c2534027804e0d1425c8133062611d40338aff051a1a2c1d740678266128411d81f6804f009c3898005097219ac082895b0b0204bc11387211a3e23ec4b189530946004c66f8b6b0bd2192c3288935077a0efc3a1893b11aa236c19189a7104622541b7855d00ce18240858c92844f04cc4b44105800204141898239037e27f422a4105804e041469f8962820b040401380050cd604cc4b488fb12c6254c39085e9137610bc5e3889111322e5438089a7136a0e5406b8507152a034c49a850319be0dfc18141019a4e23ea076c001094d009e0768001097204cc18984a708ea1bac57f85e309420d0c28483e7020a09d4433802708a903b60008101066203b418984a70a42177c3754101844e197432f868b0002090c32084a708c2152c277812b001a040434a8d751019090e464822789720eba000c65b026612e400083e7094616044ad8227050e1b8432d81330475089e00989350972196c251858112b6140c2b985750ae204cc00083e70dc2001411388fb0477142408242278cd604cc4b483bd041224ec393874311aa269c191865b09461b7c27d895d047618dc3108af90e360b6c1b7846318890006370865b097204cc000822705c6090c251858112b60a1e2e788fa844f1424136410584ea31546dd8049050e275a002c0050dc204cc25c865b044e142413682e30026128c2ba85810a06) (ReplayFast.packedGroup 6 0x87400a83b1038e0e041b983390636259c4048811130205a44d387791066254c0c3818b00be0174350893b0836244c0b1816505d22882052c2ad0022251c052876f01b902964a3892d006a23ec4b1806f125a0ab400880ef1a36251c0bb838103de20244d38861101e2664438821d002a2a144ad80a501c6055c319801e83bf171c2e48c47015e020a0abc5e9150a19b42d381b314821b9c3358c470c16171c316895d1aa62f9a071c95b002a1884247866d0b3a25742d381b30106354c5f38457093502960bb8953166a1884463866d01c606cc4318861148204241228645162a1a9c26e80a506e2055a077c9471afa0042037c011055a251c077806f12ce0f0417b8a6f09a22a140bb892d12de0b3c1ce893b0112256c4ca86330dcd02261cb871b038e290c06f8809102226044d387791066244c0c3818b083609340b1808903bd0b3e204896681df251c3b78010807313d42e3803881c703bc071800c80df2a1403742ad92d2251c3b680108557150c479425f950a26545ff86330cd907ee45481fb0e9103761f18a850e920964623896680df0f843a4825900dd02f63d087108023004405e825f01ba079415b83d71ab60e5464f892d126a04b4155425f802202f40f280dd12c60adc1eb8d5b0c0a0f1449d82230266259c54280fd055a019a06ec011017a258c47d8761056e356c49d81e70af603cc356825f043a04cc4b380df056608044078999145a254c06e8c0515c2171411e8bea856f0c4425f40fd92762574496893512b60b1c07e42ad967e24b41008666852f2574496893508d6256a144c7491152196c1f2427b85a6128a12ec8a9094502f605e8968836f2c4413041a7832e17da0c0c1e90ab215f208fc0d30a8e10bc1bd40bd92c6004408f801302ee0fcc1fe84bf127624ac04287270646069c0c0895d02221c741888395036e09741cc8683017a256c1968375048a163418a8743075e225446a8651104603a413d855714e509ee4a985750bd2192c5f2410d871a0e3c13c852b02c604320dbc07908ea24b464f8175115a0ada0c0c0851276004c0bb8311072a06dc12e83990276256c2a5800f14e6118c094413b8d060c8c39380d3062a1d0c43488d511c2237c41180b10fb20e341c78b8704f609f413c89a101d21e9c0c084350eee141c10f813b0f0509761ca893b06461c9c4968c9f079e00542e088091302269c41188db06da0e3432b862904b906de23a892d193e06da12ec1f9059619c403241b7810a03d44a9812f0746005409c83230e4e256c4418547085e2d5c5e48973064220244088981021e205c41189b511b60db41c68b4b0c520b2c3e641a780220fcc49d8727097e07a41fe892b12c6047c00988fb088a11a41ca8953034e257412e857d0ab2256c271842f036e0a24496863d0d060e620dbc96312a610bc271839500220fcc49d872700f21a0c31e41a792c6004408f84bf08d2254c1fe892b088a0e5402783f312761c9c1fd87af0bee184c060896710a61d0c46d8869112a16945178bfc823f00440f282970272171411e8135002224ac1ec896307e612fc30b893b0e4e047c156895d02ee327c088871d064611d40bd80bd12b60fc44bd82f1034e1674029896704d611e4122881706e9069e393896300221714495847502ee0c8c38e8111010a169c4a982cf12ce13dc2f4864b192a116401084eb0f62147c5d6877710f609343d381b702c6069a167c9530b4e258c0bb871d059e11e422c88730a3d0b3e4bd817706460214167824506ea0cb640c8314859f2c94167864085e3150465d8952855b00441f9893b023e0e9c4b186830e4e0a5c1568177035a082c40b42ad847a257208fc011097e0a5c08f83110732327a08fc01107e624ec14b823d0b4e258c156895d02ee06b4088871d0646205c40e884510be256c2c4851b09d2047c496821187322daa08fc8070422199433b811e855b00441f9893b0e4e12fc30b8297047a257429d854102ee254c4ad81ad0b3a205c42988d708ee04ba14bc011047a17140f284bf04ba0fcc49d8727052e0e9c47d81e912c61a0c317857d0ab2256c4ae895309c610bc31e429792c6004405f892d0b8a11cc49d823d097e07a4188807904ba23ec144c62f0afa15644ad84d712a509760f485350afa23ea108c3a30e4e082e46b8742836b0e640f38562835b0fcc6eb8a02825b042408886a512b904a62c68581094612bc333806681eb08f42a880e594e612fa05fc12511f500661c286b28023004412781770032251c1b188fb08fe1aca03ac3ad128d006600889630ab2004c2fd8075125a03e46d58c7d0a2a04bc08c850d07a610145e64011825200644a3895b002223ec0998967150a258c0098935017e019c59f866706e624b450c83cb0bc20e2a05fc019128e256c00888fb002624d4094813312ce2574144892d017e281402a80f517de0394096894712b6004447d8469179a1764041412d950a0b9433640e580aa281400985c50c5e177424580e481eb001c07a812c81cb2f3402a825b128209ca06eca8504b902fe00c894712b6004447d8013126a04cc4b3812912ba0a2450c892d079624ec19187410af20ec417889630cf62a144a982b90a7206d406e85bf035a21cc12e8013126a257438e895b0b4e17141ec89f302f60424105836701ca02fa105c5c50026082c2b78488817f)) (q (ReplayFast.packedGroup 6 0x101c27088db112a23740ad820d12a6192c0108295060a085c13986b1162a09a44b18969077a1a0c393874311aa070447087d90186192c2f4802111b6225414a82170efe1c6c20384a30ace023a106c0350626004c15586370c661244106804d13c61c4209dc3bd0d061c9c3a188e10fb20c1c02e813a831300d41898011019223ec0c4854d095e128c138854909722a2c4a9418982ae258c00880c911f6097c4b48177006a0c4c13385e90e360ef434187270e862354203818912b6070447087d90186138446d889510462374191815b04e2194431982ab12a6192c0108295060a085c16d42ab8b3a12fa138c15712c6004406488fb04be25a40bb80350626099c2f4871b077a1a0c393874311aa101c4d3818912b6070447087d90186138446d88950f2e2374009827112a6192c0108295060a085c3bf82730d622c542518567035a1f72149c323050509ce41183230bd211bc16d427182ae004401a831304ce070412f827109720f9a138c6e70dda18dc2488037090e12145fa814682b700d41898267002214d42a4895302b6278c388820d093e09a625085a2841b1e842ff820d185506261de86830e4e1d0c46d886911c21f643cb88d5104607042a280d30a0e050421c818884cf0f540eec42503ba12fa12fca85006a055c1eb80110402097c5b581fa84bf00d40ab81e50626240425f809d01dd08061eb8c3303df2b243c48c6716cd055e4b180c9006a055c0f741f1925a05dc4b4801303262a720f7c92d043a05dc4b4801303261a0c1dc8a9d130207c20efc88312b6151437d4157819200d4008896302ae076c49683b7043a17a44a988fb02ee004c0c9818f0c96008418d89c90712202401f89a70505076e01a8d5b07fa12fc495840a83b324b4158895302ba220c5ea895a82af24b40ab896702ee0c6c0ec801303260daa0ecc92d1946226c409821d03ca346c0aec92d02ee064c4418a9882af24b410e88fb02ee004c0c9815709fa0ac42b48d5b07ba094c404895d134e0fec0ef89650791055e18d88fb150a087400a85e91106256c2548545101220442d889a7136a25746e38b4b07f6077c33686b107e612fc1b6836f12760214126810f08de27e2071c74904b2311a064c963002200d407180c902ae35fc2f481d9092e254c4b483bd1276192c18986830e4e1d0c46a88db113a225414a89bb0c12084c4ad842717ee03e42a78dbb13b6257400689c713e9055e064803507ae06a40ae80dc823b08740b4870105550326008811d0ed225a401a892d023a07bc4b18ca3112a2264427889101e61d8449d89330402024c06080df019205dc01a82c112b6038c4a989630c9217a4008825f02ae153c4ae84590ab6076c3d88c9282af055c01a425f92b6254c29a853d18c204646ba827483df00444a181eb81ba00d208ec963125a038c01a895312ce05dc18981ef076e04744b4868303d622540f8c8db0e861c9c091c3f3127504764b1892d00220c6c01a831303de05a44ad821d01c62a1451385991276048c14a866b023a161c03e84a303e2145c12f41f1809e01fc4ad8c6112ba0cd42a78b110bfa272c13580eb0e21048e4b18011063600d418981ef02d2256c1db864b043a038c2f488911136208c40984a90182036c06481f10a6a153c4ae845903b6048c3d8898502a62cb20f8c035062600444e58587188e04720f7c0dd0d5625a41ca83c30d0607ac49d88950e4e132a047c08f0fb906a61fe8481097d057601a8011150a0f5c6198d0b03f627ac006413f81e6078c2be40e392c604fc4b38011006a04e407186ad1285038e079893501c608741db8ca30636226c409834f0182037c50e8157939612fa09fc03500aa03cc05e40e381ba03cc02a80bd1afd03766ad82c10d5502f618980ee806b00d44a340a58e1a0a4c334408f913a27d443888230bd21164091832303b60d9428e851f0df213ac2e9838d168610cc0a9408380c21304256406f8f3a21f402185bb011e175a01ac011147200d400cc8fb003205da01ac0110ede00d406e806f12b603e40ab80e312cd01be06e8953002200d45428967002636ac1e580831276029403783b1038e258c09f895312ce02f4071ca41035e046c133826901c504fe06086ef0b3e07d4437886b0fb2266418289bb0ce60e6a05ec0a5002213f454280131b560f2c0418963027e01244f1835d04260aac14e84e10c6602f209fc013130e046c0f8840d02aa057c170855f1b6609aa08dc1af0356055206ec967006a0294008805501ba256c50e80f9027e161c0d48c47015e07c206ec967002200d454280131b560f2c041893b014a00444b1805502ee1c6c1918013006a01bc1d881c701de0c045208941035e057406e81550a6a283c13080c109c607d4280886510de14443ec811a82af00444b380131b560f2c0ab8587188d059624a8a2282af261c08ec599132a137434640ef8fae1242041c6210cda261c0d98a410106191458a825b15761372071c35d13c601240aa894104d50376037805504e609c4520897b0356047201ac92d006a23ec03789630022029451c876f125a03744ad8967056205fc0718621072222f42bf8a410b0e22d2071c967043a05dc19c8809134e0e0454286a108c62654319866d117a218c5ff81091869037649680dd02ee0e0418d816905da254c4ae848f1af903760bb892d01be) (ReplayFast.packedGroup 6 0x860008763002100064b38001006a00ec066811912b60084008831313d2105404780270bbe29b2047cc7d0a2a35d41c9402181c6258c047800112a617a4061864b004200441de80350232256c0668683007605dc5b5820912760c8c1c3801d112a182421581b91046235417c41198002254c0618011011e1c844b1868301c60ef408f40018002033207dc5c314521832071c03b019a142401a40c3819a23ec01a803b03ce038c061895a81c700ec59b8953006a023c3a084970606079c008872112c61a0c21782f911b622544dd89e901f6257429c80e281f71bbc3d781590a32048400640e389c618f2066ca930021000601d8035094e00042c840c38ab203e40af80f918fa0462047c03b0107103c4b4405d8e520caa01dc96700221d7c01d8011006a25a4001894707ae01740098313120202d40d5841700fe07b202ec0e30e62007a01dc08f027200440018947006a0cfc3564035802200ec4b1892d02ee004c01a8193064900d64b1892d006a00ec008872102ee0c6c02e895b0006251c0418966815f00142c8408386261d0402181950459017634180df0cae26dc640403b925a25a40088003128e017404e83c51276259c4ad8133006a0edc0bb8013007623ec0c980d107ba0704404881110461de4051818a807700440bb8003128e259c189892d063a1ca44b180330bd204cc01a83b7043a005405789530c9600ec25480c101b6020c34286730372209c44a88030c1e138421385150a9e257422c87b1174d020e00889630bd2007414a8891112a208c0dc842b010502be290805509de0fb42328a2a80bb25a44b18967026624b401a80110006251c019811d12a6037c1db821d02ee004c18d84a9013e2024408895d134e1de405788fb193e15141838dad00ba0a0a057c31300221d846068055142e0b5c49d83ed048a00bc6db409d92ce0ac44ad4035813a00d4097895a806b00440018947013a07844b3892d006a25a41dc872112c61a0c0bb8013015e064c0618ae101f6033444a84ca819b258c0088003128e07845708953085e0c4c21283c312760ee439086830636087400a86110bda33bc06680e10efa1f2c0318823038a0e3c0d18b2e81f7113c00840c383c20c4c0cb8424815f00441928962813b00d4047c96900871d7c0084035925a05dc0088003128e259c189801312c608740998d5b00661aac15885e911f6064c4ad888302ba15144048811101e26d44cc8dc7169600d46ad873501c500d641189a7125a0c6c4b1821d002a004449d82c70e5221b41c7852701f615745b98a74802300d40478099125a02bc04e808f006a00444b181270ed2004c2c280d10776259c49a822b101220444c087c30ef2236c1ef812301a207041a383bb030e0c6c00a8727018617ac0b382f50cd619c417b878d0f0217a43ce84070fba124c2a28aaf1b5a021c02140af91f600d404780af00221da404e40af92ce004c0d48255097e013c0778275056a0bda04ec08f015e00d404cc231054a0e6421283f3097e0c2c04c809d033e19840e1414184620a1447c817113c502be0578969011e00d42c3859904f502be4b4817d011e00d4093801112c602bc0f2895b032624d449688f511f60a5c0a08219063615146d681c107e612fc4fd893b010a042c1d0845d157a2abc408879b136a29ec0214141863615146d6846b03822a6454b88110f7e221c4da81470282080c53d85071b8e2d2c01b806f0212254c213878d08be00e4328848d03b712c425140af83ca088c54280af0db208bc6c0825d031315c41bc40af854a088c4b388fb07820a5c05781d90aca118c1098ae5058a12ec2d040af815e12fa0bec08f02fa00d20b4cb2b097d056e03c82a50d55049e01a808f014301e415281dc811f056c0088d7f024e00d40ad808f0022188418986e7162a1bac0fb839f07ce12fc050866d0bf201f413a85cb16fa25ea0adc127011e00d40088a8507ae00cc0b782890cda0ff45ff8b7d040207ec38a832f0c3104ee31082aa824f049c4b1892d043a004c0bb815b03e2064c09d415b806a048c4b4801112c633bc06089f1011e00d400886210626191458a83290dce13741cf81f707fa2c344e5866d0a4a172a09dc809134e25a4047803500221da44b3862106262c5437383e7085a1f4a093c035024624b40bb831b03b60edc4b1821d027623ec068834f1012269c00880130326056c4ad825312ba023c01a80330636258c4b3867b002a023c01a84bf06de021408481270a520ae20adc2071022222c4da87790f8620244d383b7043a094c18d80d1038215140b48307155e362c6d682031696017403789cd048e1dda09dc03502761d8449d413b806a07ac079892d063a04ec4ad803507fa12fc49581e3009e0fb40abc00701ee21e2093c31d076e08741a48577024e202441389a7021a218209dc3b712c608740478035002213f40b4809f12a625746068055027504fe09f84be8277117c3fd82d6811f097c008808f1afd032604988a10585023e01a812304be25a4008803502ae0c4c13380c911f607041de817712c61a0c2f487270e86235447088db0fb22254061808f0a9a12bc25184a50276254c3258021052a085c1a08272827713340fe408f82ae258c00880350bd2032447d825f12d205dc18982670276256c0c483bd03821a0c393874311c21f64061871b11aa)))) (q (q (q (ReplayFast.packedGroup 6 0x2954000413d94160002093c3e9000104863488000823f188c000411d8452000208cc0030875044e1ed8000819b1a8c00040bf8892000205ac61b000102762268000812b1874000408f8c3e0002041c625000101fe313800080fb17d40004069861a0002032c6970001016611c80008087110c0004031925a010c018404d80020da41734043800203e42f98a5514d600ee4ed800c8063000452c80010be6295411c8ca504ae1054006833106b900ae00082a1054a08dc13a4021800217cc16c88c909390046200800080071804000c01100562a4c0108003000225a41118763013900ae02180028053096412e402189fa0084001c0030062256a001c02b0022000c4a38001009a00a4047896900ca066a014c04d00560044001894700021c840bb8013054a064c1cc806907fe08c402c803b12760ea43a188d510460a0413b819f057a12f4014807100bb01fc03e841680b30004026802b0026064c00880030106251a026c0110006251c00081e7012a0004092892d12c6004400189470e4205dc009831b00b2037c1dd804d127604744b38b3712a610bc23e85350a72257402e85e90c96181c1af84e509ce086411080b50ce21fa205acdfb0cad017600080110006251c002805d14da07242678417035e06cc469404d80020044001804d128d016600080110006056c4a3404d83ce08ca015c0010022000c4a3802b03c201e41528424807700440018947000200ec496820900b100ee47d80110e42258c0018947023a17044b3898111b6195c33585910202254c21784c6805700ac0088003128e0004239402b9276258c015804d125a037c4d985eb101219c43408823007605da026c3a900221ca44b18003128e000405f8231073205dc15280690e86047c46a8953134e208c4628281048a09dc1fa819f057a013402983be80d300440018947000219ac034402b8022000c4a38001005602562bd896880770c741d080110e5200041e38281059600ea015c0010022000c4a381d515f207a417d89690446160c2c982dd087a00aa047c92d12d20b4c0a04083854a11d2034c231054a0e64185842480cb088c593403b83f2019201bc11303ad00c6061811d00222a4c0008967010600dc2c6803102ee254c01d89630002056c1a2834b12760c8c018892d03ce08b41ca801101e616cc2ac87210bd2192c231806912ba1164047889111aa330c3a186710d0202544fa8bad113e04243f38159029607d40a74095864609341258065174e2dda047c45912c6192c2f4832300221c840008823113a0c3c4aa89f50c6213ac2748655049a092c166834d1926036c1af406980020d2c079858119be33fc00080110366176c20b82e505f900c60f3803080bb0f3409e403792ce0004537808302ee004c108860d12a600dc000858d0077160466f813d094500de496831b11f6327c00887170e42258c27e85e90c9600dc09785c10776202440789a710460c3c4cc8cc300760dfc49d403b90da23141c7810b0496059c276403792c6192c2f4831b00221c5c39085410222116443b8859049605d452d881b1012224442e87730c621ae40a5403587760e0a010c0110ebe25a40088a810002004400189470446008400982a512c60f04268803703b2084c16284bb006900de0088003128e00041e082231982133401aca370e910086008875f00420044001894712d2009e0198a808043256c4b18021085e192c2f480110006251c00082a5024a24b40bb8969004e259c0ad80df14f62134435803713322f7a013c0010022000c4a38223054a0494496896300d2289c16f815b0af6078c0c1802a80430044001894700021d8c4b3896912a6004c12a803300aa03ba00ec3d7186636a2000c00100221d7401d8001023a25a44b1801d12a6256c21780010db20ae40088003128e19ec0bb802100ba0cfc01a83d7004e0c442a38185170a24ec413872906460e94051838d04fa023c07481bd05e600fc2648094811f130c256405d8022000c4a3801302ee256c00e89530002258c496821d145a0c6c44d881302ba1d84163834f01be165a00ec0cd003a00ee4b48021049d00760088177002625a404784670006251c00086d912b6048419f83d71b56009c0698021016a24ec1d2801d02de00ec4ae84e30a76044402e88651711017638b89a7104621c462b82810aba147413c825080770f5c008803b02321c1c4c1401d811e0e940bb832300221ca40698dab0026258c000867b0bd2007402e895d09c614ec28588c1104e10e421a81b880bb00444b185e906460e94000867b003a192423385170aa201744488c5f0c12084c10f843506b206e45bd882708ae2284547405d92c617a400886b506461ca438b8823113a238c02e838f151e1d4c272816308b6210c2db412192b6004c0bb8969011e004400189470002258c496821d076e0c6c06f834f1012203c4d3899919460084090819303ce281402a876115c23014059893b020e04246dc8bfa824300440018947011e0edc0bb812711f633b44ae8551024224ec1e283110309049e001894703ce1d8460288d9127504861e381f310d904763ae80108233154422f86bf0c860d8413287fa81c70f5452840cd80221d74000408f800200443ae808e8187093c4b4408f92d200842cb403b8fee14b432182e30cf100d61ea891503de25a2013c6ad12d1) (ReplayFast.packedGroup 6 0x1c2c180dc8043001c54980dd019a00842cb81e70175033610e858302de260a010c00701ba164c00881f7019a23ec00380dd043a00440fb8297149e117c2a8823b00421c42026c3d501e2013206ec9690eba001c549896701ba0c4c0a2801103ee00140dc40dd92ce0c4c003860c819f160c0b740cd837204842e840bb802207dc1008a0500aa2b8405cc0b3020d02d605a81f700b2047c25a804b01320a0465d84be8097188402584d30392082424e407580d201d2046c313028a08b40fe808c816f134c12a80690dd9012e02581f70c4208641cf404b83ee18841434033800e01e40198113024e158201cc2a509aa12fa018c1e1140a0154059804b001a04744e74007800e04ac0fb815f017e35cc4b3402787a2087c00f4007825600e40b089671ae602dc01c812b125a0584008895b126a0c6c05c89530a8608bc1db80df0262033426d816f004e00c40fb80bb032622c4003895d0abe04a404f8b210426067a003c22f019e001c25f8073121902ee49d892d076e00444ad80df06361174559899310121be440b8823097e2184042810c816f04ac008895b125a24d418d80b90072254c2a1822f076e037c098816f03ee16f411181ed084e141c43788131af2290c0c98761128d00e649680dd127602e41d0801112b6037c49a831b004e04ac09b813102de00e41518193070202da01cc1f7040200e40678a4f0176003209bc01112b614dc2a2895d044e23ea05cc92d004e04ac49a81f70052251c4b780b9067209d46be40b99012269c05c8d7c81bb00444ad8137125a009c095893501ba257414b84e30a6e23ec3c580b7816e251a09bc12b002224b449a895b01ba00a44ae8947026e09640b7413783ee07ac04a8213084e0ce44ec8214826307ac0fa8213084e36bc1a740cf89ea033a013c027025503760fb8201149e08ec06e800c825725a40958d94817310b405c412b92d22cf44f881f70c420c4c09d86e7046218fc2a682b508c102e60fb86210c8102de05b8029843a356c10f8028816f00c4458801103ee080411380550252055408380b70172033a094c21d07fa04da018c6590061037619d80ce817f0f5c0a78c331b4e0cc40b1800c816b01640f54033802208d41528033045101d60a58033896e0b12003c007053d008629780bb03610046008824f0252004405f816112ce35cc0088033004201d40fb8149028203740f8807309b6243425f4021845e00460cd8969052a02d40108967002218ea018c25b03f1004614a80b5025600c419f8011025e0f3c15b40b580220a544b48031067e04ac4f880b500e904ae0088295026102d60a4807503ee188413d863f0c820e7c230854f09de1c54095818d067a039c57a85150b8e083425180b50cd104c60d6873d03ee050409882a1023a343420e8710835b1cf4310813183ee18fc03a81490282231c0d68460802304c44b4801113e104c611a8130835b107438a419b80ea099c05fc14900eb004c03a4021847e008203ac19b017e25a40f78075048607c40e781f703e630540c681ac8487161c0b741ef817e25a4496821d03ee050402c81eb03da04840c184f109f2090a0d6c21d03ee161c2c784a283370a541278129852a009e0138a92817f1d0405f825303de00c414a8213033624d403a88fb153a202409489a7035900860fb827b004212742cd846083df08d405fc253052a0aac0f781f70282329408f8257017e343400682ad08c21a941cf80bb0e210ab60fb8021054218fa155c13104a724d4018807500620a54155821311f607dc11a83b90562094c3b4895d12ce09ec31082ad073e0ad62e3866c856308944f882ad83ee09ec3108231050906b60d6895c855723ec018819b052a07ac33582ab01a217ac09142ab83d627c41128230826307dc2c08130852b0a5454942a183ee07ac08f865b017e0faa098c11f0262060a14ac9690eba259c3af800503ee025450a86c10b02060a01ac03512b9090e120800c8003090c000428d980600020b0c16100010a264d28000847708ec0004227844e0002142c69f00010a06146800084fb17bc000427b85b2000211fc23f000109d66e18000804b0094000427386aa0002138c413000109a618b800084cf0fe4000426595ae0002131ca870001097e4d78000829305240004145828a000212ec499000109462d68000848f0cdc00042418aa6000211cc37d000108d61508000846708d400042319a3e0002117c4210001073e0e780008007000c184422988960002111cc4b0001031e06380008443162c00040cf819e00020ffc00303fd087e6538000843b12cc0004219864e000210bcadb000102ae0558000842327fc000420d95620002104c7750001081e5338000840729ac000420194d200020fec639000107ee51f800083f3210400041f78be600020fac7f3000107ce3da800083e323dc00041ef8f5a00020f6c867000107ae3e0800083d3090400041bf837e00020ecc43f0001075e68c800083ab34bc00041c992c200020e2cb5f000104c609880008387108c00041b9996a00020d9c441000106ae6f580008347339c000419f93a600020cacb490001011602280008317100c00041839abe00020bec9dd000105d6666800082e328f4000416f96b600020b1cb8f0001057e632800082bb2974000414f978200020a5c2630001051e45580008283)) (q (ReplayFast.packedGroup 6 0x86c1594033800e0a9411a8079097e013c035826b0f4a0aea018c03903ca00cc01c8967006203cc02940318026001c49688fb0b0a00044a9818f007225a449a831b00620eec06881c10b822ab4404803d134e05a2018c00712d224b401c896700620ee449a831b11f616140008953031e0fcc49d872700be202440889810f8626d446d89c300da256c2b2888301fa077c0378d8b1762035c5a58b510cea138437e83b3059101be003892d077224d44a9818f11f6118c4ad8565110603f45d8850709c211b40a1852e80db0c4c3738a6d0c6608940ed405f92d224b44b38031077224d447d858510422a744ad821304ca089402bc231030601fa029c00700020c4c14e8633052100c603c801b803600c2025c00707de045c24840318002259c18980308073004c59e87630067001c000896700ca0c4c37684b1053100c611a807512cd006e0038313000201e403481c3046a0b1404e82bd00d61e9402b826e8003006c018801d000100be0178106800300c40798007006200e40f38a050066006c0008596807300c407980390062001c02a82c101dd00e63b180390061010e00384a1031100e605a89668063006c018859300720f5c2c1821f094500e60098007125a006c018802b078a24ec18e8597039e0edc00a803312b604cc4b388fb0c0a064c49a822b06ee2024407898112ba269c41188e301621ffc04980f5118a2dcc35a8729049a092c3a980a3071e059c2db887f10fa22043be878d0f56086c33f83328067093c00d40318062006c0eb80bf003500c601c88fb0066006c01880290072073c23385170026256c47d8545125a0edc0e08605032624d41158993063601b4408888715662abc0878779136a017a01cc01b0052073c47d892d007225740bb853f01a20edc0e081728073010c10e84ef04a226540ca80eb028d00ce00982968063004c3b18967032600c400d806502ba073c60a83951ab623ec496893512b624ec1ee88091022208c3bc850e8063010c00d8a8100ca166404a85870095006e4b48007007200c400d81e700a6091c03781b507e600cc1de895b08ca021c4b3867d1276257439384e30e86236c4348a0515c22bcc551406f8036014c3ae8007048e01ba029c01b00a603cc003803903ce28140008030806700e40f38a05006208f4594803315fd000602a8ae1000202e2037c06f08ca259c043c039140a00c42698ae3075615c457f406f807228144b384d301f5006e0188053003601bc4ad88fb01a6021c04f895d0a76138c057c263013224ec1de867d18e5027e037803901e9021e4b38039015d01be3ae801b0072259c003820702fa129c030c2e30d11006e02980390062006c47d892d0c0a0eec0308013032501864ad892d01ea257429d84e313a2048a00dc75d0e42014c01c803111f6259c496895b0c0a134c1dd8585020a20444c089b511b6006c32b895d0cd615442e185d480a7001c030846500de00e42ab81a300a612fa037c039047e350a030c039047e350c2ab823d01c9014647d8013045500e64b4803901e600e4018805112ba0184043824712b6138c6a9827312761c9c123895b00b2080c09e822103660bfc335828d00de18f2030c92d077605dc0a4831b12b6027c1098c55062627c2028c96900720184018803900aa08cc3af876900a2259a043c395077a0da448a8453001901862aa805503a20882028c00701e606a418983cf080a124201cc969000e018401c885100620164131805111f6256c4ae81771276006c271832307521c9c432830f09f6179c335808e80df109c08f405180b2031c028870d082a0d72030c969006200e447d892d02ee25740e0847a807300e44b4405f89ca0c1c283805f00c201bc41c8118807300e402c8cbb0ebe12fa028c059042100e600980070062119c0c98039125a0eec47a88fb126a256c0e08bb104560c6c2a284c713262abc37c84e709ca20444c0806d102e005c3bc88db021e0c1c17a81870232021c41d87c7052605b201cc9f104a200c4189875f0072171c1fe8bf1079100e613f85a2806300c401c81e112d202dc07a805107fa18ba05bcb371a8500e6071803112d223ec01c8013015e259c097875d07e603d407e4039816e259c0f0875d007100c60188969002627c405ac00700aa02f2018c0e3002602d401884fd032602ec4b488fb125a24ec181893501b2151400a89330e4e0ed45ab8bb11326362c343880909ca205c4118b730ca502ee0c980b5006225a447d892d127603642a289b30ed220444b389b50e9e070a05ac9690ebe0fca018c03112b5012e03e84a2806325a402181030ed207ec4b340078026001a015c21d019e1d22010c7e1039500464028ad2800f001c00880210b2608742c1816f09461d240f58667023a09c4124822e8023001c0088947004225a40258d8e8023001c01080b50042001c4b4801100620ff41f9802b12560f3c222403387b211a425f40318042001c01880330b2a0e7c25186670cda07dc11e84610c2e18fa019c0070a0500c60038031002324d4496831b0022256c00380210096259c47d81930176254c2a38033077617042638a491302109c37c88db0e8619ac33e8228806702ec49681930022220c01080070096259c1f9893b006619f42f540bb8042001c07a8011052e23ea010c007002207dc06e8593004202ec0b781b88177) (ReplayFast.packedGroup 6 0x3e411c832f04b9000e009800b000a24b400a800112a6000c49a801700a21b6401883b70036256c06f802f12ba00cc4b4806b127600844328aa88043001c1db84590a72193400a802109c6037c438889d00822b4c35b83650a0218d425f886f0be202144098045006d008627180df004100ce003853909c6116433e89ef0a4624a45e588730e461c940a88ad2805f001c0058003125a0014028801700361b640f3800108c600a41fd802e8063001c0288017126a0c6c0f380150002254c23181cf12d20eec00d895b01be00a44ae84e30a722aa45248865113a01041a5893b0e4e1b6c4944029847a1ebc5948ae515fd006e003800108c6003c0c084be802f079c00089530b2e25a402886d900660ee433e812f12b6005c4ae84e30a7208dc1f9893b0e4e006c494401180222f9a00dc0070a72116400a80c102aa0424569820b10e5005e0f38001047a1ebc2f2835107f6029c0d381dc8017004c00388fb000a00044a9892d126a064c18d800b01a2005c4ad801b12d2073c2b688091022269c0b4821b012d006e00388fb0002254c00b895b0a8e002c49689350636064c00284c709e610c440b8168802f24b447d800b126a0014001812d06b6030a005c92d126a0c6c0c988fb0006001400a800112a6165c1f9896912760e8c005895b0a8e00a2005c0070006165c4b4892d000a0fcc49d83a3126a064c0008953001623ec231800f025a2574050867d115e001c2a084590e4e0e8c00b80628017004c496800312ce04cc4b488fb0b0a00140008953083224d400583b9003603442e08811136a00c44ad8101098e2d2c3b8842901da23a433a878c8063001c4968003026625a4002800108c6003c01a401b925a000c4b3813312d2002c1dc8935063623ec2c28005002a00044a983f31276006c4ad8101005320844048811134e1f0c5b9804e8037001c00283f3127624b40018967026625a400583b9126a23ec2c2800112a6118c20c800f025a257422c8541115e23ec0968967026625a4496858501aa031400b880902f223ac3b84017800e00544d388710d262dcc28e851f049613a42dc8d111109002e0018967006200160098007000600044a9800b03ce24d44968005002e006c3ae89690b261ad436c80150ec224ec394824f12b6037c014805d09be0d442d3875311ce00f44c68aa912b900f63b085930b06128c2e1841705ca0b741384029800e037c35a80150a6a1ebc4ae84e3005200f44328500807b2274020402989c6037c1db802186362aca00dc1cf17b5005e001800b000a259c00b801a800b165c4b4875d12ce16bc0cb8313028a012c0f380050a06073453684a30d8a177c20b81af02b1006e01489668017004c00388fb125a00044a9800308c624d40c9800b12d204cc0e78597033a00ac4b383c51276001c394864d0d6a0edc18d8015020a0e0c4578809102226044ae8109021e042c41188e3109e024c620855d0ea6059c2d385b713ee14c443f84c30a6a06643be400b8006002c3ae8967000a178c536400b8eba001c49689350636064c47d800112a6002c2e080d10776202440889a70f860e0c4ae802112b60404263801b08620a0a010c00712ce000c0c989350002118c010893b10da042404d40218006152c0c284d91665002e4b38721125a24d418d819311f6005400089530006106400583b9025e256c441810110422024408880f134e208c4da87ff1696014c49d886d007a2dcc1c7855d021605ac01084110f9e016c048821b05520aba029c007104220443e18809134e0c6c20c818506fe2f24430808518a2043c34c402f800e164c10e8463001e08f43d78d9306f212ac01782050329014601f8966809f001c20c84bf02d20db4042869918a100fe25f84d9000a29b2018c44703b100a6003825500d2076400580f3046a0a6c0a284d904da01c4147401b837a2d8200bc1330119002e0ec84d902b601e456f801a8007017c01c892d00621b6403581cf058e00fc000800b0a2e000c27e855f027d000e36c806b1276073c000895302ee004c014895b002e000c04284be800704e436c80010006129426d83fd097e24ac02781e30152055c03940178db201ac49d81cf0002254c0bb80290272001c00a853d08b2014418e84bf010a005c40e88111446036c18f4041800e116432689451939000e0038015002e204432684590192011400384590a7a13143268053108e2fe40018ba10081014e0038871015a093412583650b69011606d8052802f001c3268459019214f4262884f10be2fe42ad85a9002e01040ff879b0cfe01443ca82eb04f21adc12682d111761b72005c03f02ee004c02f80390052073c01886d900d60b1c49d821d0002254c49680450582001c06f84fd063a005425f83fb009e01b4432886f134e204c159821304d609141308375001600240848107161901b6003854301be0c740658a9f1696140428384e1086210a40a9838d104e26041598213036e09aa028c115037501164ad8007043a0004231895d18c20b042a78c3519fe011425585c704460034144816f16221c440e2826b041e2654289814d04e2198c6c9403f806200044a9892d0db200e447d818f00be073c014819d076e0704035893b007b001c49681770636004c0c988fb00a22ab4404803f007a269c149406b843a3054021c04302dd017e4a1803080a7))) (q (q (ReplayFast.packedGroup 5 0x600083d2810303c40044047808e002203cc00102fd01d615f801a80e70494004407181660022037c221001101b600480ab000d01ae234800880cf080c00440639552006a030c7af0011017e521801a80bb1e2c00d400d801a363400d405b9b16006a02bcdab001101560038be10035014e00c819e80a31bbc004404f9566006a026c13d0011012e214801a8093138c00d40458496001a021c62b000d01062a1801a807f0124004403d8032114201dc539003500e602a8008806f000418c403580021032019c0e1003500c6282801a805f13fc00d402d88c6001a014c459000d009606f801a8043006401081c2804700241458a410c1900860d281d8803b00240038235009200b4147826e8037256c00cc01b0032093a00dc001128e25a43b5801b0012259c00c80f701ce0a2411185810419006e000894712d21dac0008009003216044b382311526156400d8175030618cc0e681d31a0d006e00480190b021564132820d03062e6a007c00f12d100660008d730002003c4b48a9312ce01944ca859900fa18cc1424017800e00244b38203015600ea007c76d0009003609c80088017005c0b7400980320016000894680072a4c000c013000e000c0008463000a002c092800903ce00740268953126a09cc181800d0e3624ec19187270042259c326867d001e257422c80c90036256c29c84e30e8618f446a85ab0852208c26480e880370024001800b01f2156411c400f801e00a2006c00b000600744b4400b926a006c00089530042259c47d800b000a00240018263013224ec153867d0e4e00344ae84fb12b623ec4ae81110002254c2a0800500120ff425f83fb026a008c2c6839e8047001c000895308b2000c131893b06460164002871b002e05ec1f880230b4e147c43d881f10560dd41c6824504ee2c941344023800e001400180010cda0de447e807d093e07a404189e303aa20b41ae4017800e128434d400d800e000c02c80050002118c007823d001a256c00b80d30a8e0de405783fd00fa13845be8d128043001401f80098012006e002800312d2087410b80431305002600380050006000402c876912ce05f4189829d0c6e0984146801b0012067a00dc007000605f4002800106260a7431b826100b2099402b854d09e2090200bc007000a000c00084630e121c1c257835d0a661b4c0408bf0801b001c002823d0006000423180670e121c1c1fe835d17e214ca002c005000600e40668968800b00343ae8004801b1d743af80030002259c02c826502fa0c4c0df800d08aa008c012825e801b0184003400b81c6000a002c0070006080c02c800112ce02ac144819f001a) (ReplayFast.packedGroup 4 0x1ea00ac007000a015c1f18a388023001c040800f802e001a006c073000f004c003800d0056003c00880790b2d0046002892d126a001c006802700be20444da80250056087459f874700fa05c40478427044600c419d8076801f001c0068b3f00fa062a006c0050ede000c002800f000e08744b380650e9204cc496893512de0e5c008802500be071c03c881113021de441986a1030e254c020805d115e107c0d0800d0f722ed2008c003043a259c0328749003e064400c863304ca05c401c8a4d0446120c038400f800a001c10e896700ca1d24099893512de24b41f08471010a24ea003c00512d21dac002800312ce003c4b48935125a008c0168953003a001c012805f102226d4031895d00c2166c0418ae5094629040a24007800a000c4b3802312a624b418d896f072e0054010895d009200ec014804f00b600cc0178831102e21cc4248055008e24ec3938913000e01141778785083622140458011008615ac2858827071d00be002892d063625bc1cb8807131a235c19c8075005e084c213804b00fe03fc4e14047800622f4202895f000d0086001804712ce018411e859b0a062ca4251401d804201a40e18a6f0039006e033806d0512057a008c0110035002608d8008800f059400340858036022400340838686002200cc01904f9)) (q (ReplayFast.packedGroup 2 0x198c0048034802f001c0068003002a019c026806f03660b5401b816f07b201aa002c007000a003c0d58d6c8023001c002800f00ae0f8c6b6400f802a001c006801112ce04cc0078016802b00143b78007001a259c00a800f0036005e0008056801f001c0018967001e019c02c806d00a20a240298039117a) (q (ReplayFast.packedGroup 1 0x3400180150022003c36c8057000a000410e800b001a001c00a8003001e1b6402b8011000a000400b8593043a016459f8195040a00f412f803f014a) (ReplayFast.packedGroup 0 0x13000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2488235 : (runProg 6 (evenMask 217) (s2488235,get4 s2488235 0) p2488235).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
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
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h58 h60 h64 h84 h92 h95 h110 h116 h122 h123 h124
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u31 := (R u95 Z1553 95)
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have good : Claims4 f s2488235 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3534,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u65 Z840 65),(R u95 Z1591 95),Z2541⟩,⟨⟨(R u71 Z330 71),Z3754,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1038,Z1853,Z2770⟩,⟨⟨Z486,Z3964,Z486,Z486⟩,(R u84 Z1215 84),(R (R Z2140 u46 46) u58 58),(R u57 Z2928 57)⟩,⟨Z654,Z1395,(R u110 Z2356 110),Z3324⟩⟩,⟨⟨⟨Z61,Z3585,Z61,Z61⟩,Z884,(R u95 Z1634 95),(R Z2590 u116 116)⟩,⟨⟨(R u71 Z367 71),Z3787,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1082,(R u101 Z1901 101),Z2795⟩,⟨⟨Z523,Z4019,Z523,Z523⟩,(R u57 Z1245 57),Z2200,(R u57 Z3106 57)⟩,⟨(R u7 Z716 7),Z1506,(R u110 Z2377 110),Z3373⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),Z3644,(R (R Z162 u3 3) u20 20),(R (R Z162 u3 3) u20 20)⟩,Z910,Z1751,(R (R Z2642 u116 116) u123 123)⟩,⟨⟨Z440,Z3833,Z440,Z440⟩,Z1126,Z2022,Z2833⟩,⟨⟨Z569,Z4070,Z569,Z569⟩,Z1290,Z2232,Z3158⟩,⟨Z771,Z1528,Z2414,Z3434⟩⟩,⟨⟨⟨Z267,Z3703,Z267,Z267⟩,(R Z969 u67 67),(R (R (R Z1813 u67 67) u97 97) u103 103),(R u101 Z2736 101)⟩,⟨⟨Z460,Z3879,Z460,Z460⟩,(R u95 (R u71 Z1172 71) 95),Z2064,Z2889⟩,⟨⟨Z599,(R (R Z4150 u60 60) u124 124),Z599,Z599⟩,(R (R Z1340 u92 92) u122 122),(R Z2272 u124 124),(R u64 Z3268 64)⟩,⟨Z800,Z1544,(R u110 Z2474 110),Z3469⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3563,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u65 Z849 65),(R u95 Z1597 95),(R Z2562 u58 58)⟩,⟨⟨(R u7 Z337 7),Z3760,(R u7 Z337 7),(R u7 Z337 7)⟩,(R Z1049 u5 5),(R Z1865 u116 116),Z2776⟩,⟨⟨Z493,Z3979,Z493,Z493⟩,(R u84 Z1221 84),(R u110 Z2144 110),(R u121 Z2941 121)⟩,⟨(R Z677 u46 46),(R (R Z1418 u20 20) u60 60),(R u110 Z2362 110),Z3331⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3594,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u84 Z894 84),Z1723,Z2594⟩,⟨⟨Z386,Z3801,Z386,Z386⟩,Z1095,(R u37 Z1912 37),Z2799⟩,⟨⟨Z531,Z4028,Z531,Z531⟩,(R u57 Z1253 57),Z2214,(R u57 Z3118 57)⟩,⟨(R u71 Z736 71),Z1510,Z2383,Z3385⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3653,(R u84 Z181 84),(R u84 Z181 84)⟩,Z930,Z1755,Z2648⟩,⟨⟨Z446,Z3840,Z446,Z446⟩,(R u7 Z1132 7),Z2030,Z2839⟩,⟨⟨Z574,Z4077,Z574,Z574⟩,(R Z1310 u58 58),Z2241,(R (R Z3206 u122 122) u128 128)⟩,⟨Z777,Z1532,Z2427,Z3443⟩⟩,⟨⟨⟨Z285,Z3710,Z285,Z285⟩,(R u84 Z1008 84),Z1827,Z2748⟩,⟨⟨Z472,Z3888,Z472,Z472⟩,Z1184,(R u57 Z2076 57),(R Z2909 u128 128)⟩,⟨⟨(R Z620 u5 5),(R (R Z4165 u60 60) u124 124),(R Z620 u5 5),(R Z620 u5 5)⟩,Z1361,(R u37 Z2290 37),(R u64 Z3278 64)⟩,⟨Z804,Z1550,(R u57 Z2490 57),Z3488⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3569,(R u1 Z36 1),(R u1 Z36 1)⟩,Z859,(R u95 Z1602 95),(R Z2566 u58 58)⟩,⟨⟨(R u7 Z342 7),Z3775,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1058,(R Z1869 u116 116),Z2784⟩,⟨⟨Z503,Z4005,Z503,Z503⟩,(R u84 Z1225 84),Z2158,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨(R u110 Z694 110),(R u95 Z1475 95),(R u110 Z2368 110),Z3336⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3615,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u84 Z901 84),Z1727,Z2615⟩,⟨⟨Z410,Z3816,Z410,Z410⟩,Z1117,(R u110 (R u101 Z1933 101) 110),Z2806⟩,⟨⟨(R Z540 u67 67),Z4033,(R Z540 u67 67),(R Z540 u67 67)⟩,(R u121 Z1271 121),(R Z2221 u123 123),(R u121 Z3136 121)⟩,⟨(R u71 Z749 71),Z1514,Z2392,Z3394⟩⟩,⟨⟨⟨Z185,Z3661,Z185,Z185⟩,(R (R Z940 u3 3) u20 20),(R Z1760 u97 97),Z2700⟩,⟨⟨Z452,Z3866,Z452,Z452⟩,(R Z1151 u31 31),Z2052,Z2850⟩,⟨⟨Z583,Z4110,Z583,Z583⟩,(R Z1314 u58 58),Z2254,(R u64 Z3219 64)⟩,⟨Z790,Z1536,Z2435,Z3452⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3716,(R Z295 u69 69),(R Z295 u69 69)⟩,(R (R (R u84 Z1020 84) u92 92) u116 116),Z1840,Z2758⟩,⟨⟨Z478,Z3944,Z478,Z478⟩,Z1197,(R u121 Z2096 121),(R u57 Z2920 57)⟩,⟨Z628,Z1365,(R u110 (R u101 Z2304 101) 110),(R u64 (R Z3289 u60 60) 64)⟩,⟨Z808,(R u95 Z1582 95),(R u57 Z2503 57),Z3503⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3575,(R u1 Z41 1),(R u1 Z41 1)⟩,Z873,Z1606,Z2577⟩,⟨⟨(R u71 Z362 71),Z3782,(R u71 Z362 71),(R u71 Z362 71)⟩,(R Z1075 u69 69),(R u37 Z1885 37),Z2791⟩,⟨⟨(R Z515 u3 3),(R (R Z4014 u60 60) u124 124),(R Z515 u3 3),(R Z515 u3 3)⟩,Z1232,Z2191,(R u57 Z3013 57)⟩,⟨(R u110 Z698 110),Z1502,(R u110 Z2372 110),Z3341⟩⟩,⟨⟨⟨Z152,Z3620,Z152,Z152⟩,(R u84 Z905 84),Z1732,Z2620⟩,⟨⟨(R u65 Z422 65),Z3825,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1122,(R u110 (R u101 Z1939 101) 110),Z2817⟩,⟨⟨Z546,Z4053,Z546,Z546⟩,(R u121 Z1279 121),Z2225,(R u121 Z3143 121)⟩,⟨Z761,Z1518,(R Z2406 u39 39),Z3425⟩⟩,⟨⟨⟨Z247,Z3668,Z247,Z247⟩,(R u84 Z948 84),Z1773,Z2722⟩,⟨⟨Z456,Z3875,Z456,Z456⟩,(R u71 Z1165 71),Z2057,Z2859⟩,⟨⟨(R Z595 u92 92),Z4136,(R Z595 u92 92),(R Z595 u92 92)⟩,(R (R Z1336 u92 92) u122 122),Z2262,(R u95 Z3257 95)⟩,⟨Z796,Z1540,(R u110 Z2462 110),Z3458⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3722,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1025,Z1844,Z2765⟩,⟨⟨Z482,Z3956,Z482,Z482⟩,(R u84 Z1209 84),(R u121 Z2109 121),(R u57 Z2924 57)⟩,⟨(R Z647 u69 69),(R u95 Z1379 95),(R u101 Z2313 101),Z3320⟩,⟨(R u1 Z823 1),(R u95 Z1586 95),(R u121 Z2525 121),Z3524⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3536,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u65 Z843 65),(R u95 Z1592 95),Z2544⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z3756,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,Z1041,Z1855,Z2771⟩,⟨⟨Z487,Z3965,Z487,Z487⟩,Z1217,(R Z2141 u58 58),(R (R u57 Z2929 57) u58 58)⟩,⟨Z673,Z1397,(R u110 Z2358 110),Z3325⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3589,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z887 u20 20),(R u95 Z1635 95),(R (R Z2591 u116 116) u122 122)⟩,⟨⟨(R u71 Z368 71),Z3789,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1083,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2796⟩,⟨⟨Z525,Z4022,Z525,Z525⟩,(R u57 Z1248 57),Z2201,(R u57 Z3110 57)⟩,⟨(R u7 Z720 7),Z1507,(R u110 Z2379 110),Z3375⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),Z3647,(R (R Z164 u3 3) u20 20),(R (R Z164 u3 3) u20 20)⟩,Z915,Z1752,(R (R Z2644 u116 116) u123 123)⟩,⟨⟨Z441,Z3835,Z441,Z441⟩,Z1127,Z2023,Z2834⟩,⟨⟨Z570,Z4073,Z570,Z570⟩,Z1291,Z2234,(R (R Z3183 u46 46) u58 58)⟩,⟨Z772,Z1529,Z2415,Z3437⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3706,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u84 Z997 84),(R (R (R Z1814 u67 67) u97 97) u103 103),(R u101 Z2738 101)⟩,⟨⟨Z467,Z3880,Z467,Z467⟩,(R u71 Z1174 71),(R u57 Z2067 57),Z2901⟩,⟨⟨Z602,(R (R Z4155 u60 60) u124 124),Z602,Z602⟩,Z1341,(R Z2274 u124 124),(R u64 Z3272 64)⟩,⟨Z801,Z1545,(R u110 Z2476 110),Z3477⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3564,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u65 Z851 65),(R u95 Z1598 95),(R Z2563 u58 58)⟩,⟨⟨(R u7 Z339 7),Z3762,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1051,Z1866,Z2780⟩,⟨⟨Z496,Z3999,Z496,Z496⟩,Z1222,Z2152,(R u121 Z2942 121)⟩,⟨(R Z678 u46 46),Z1447,(R u110 Z2365 110),Z3332⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3596,(R u65 Z67 65),(R u65 Z67 65)⟩,Z895,Z1724,Z2598⟩,⟨⟨Z387,Z3805,Z387,Z387⟩,Z1097,(R u37 Z1915 37),Z2802⟩,⟨⟨Z532,Z4030,Z532,Z532⟩,(R u121 Z1265 121),(R Z2217 u123 123),(R u57 Z3123 57)⟩,⟨(R u95 (R u71 Z739 71) 95),Z1511,Z2385,Z3386⟩⟩,⟨⟨⟨Z182,Z3654,Z182,Z182⟩,Z932,Z1756,Z2650⟩,⟨⟨Z447,Z3841,Z447,Z447⟩,(R u7 Z1141 7),Z2048,Z2841⟩,⟨⟨Z576,Z4078,Z576,Z576⟩,(R Z1311 u58 58),Z2250,Z3211⟩,⟨Z782,Z1533,(R Z2430 u103 103),Z3445⟩⟩,⟨⟨⟨Z287,Z3712,Z287,Z287⟩,(R (R u84 Z1017 84) u92 92),Z1828,Z2753⟩,⟨⟨Z473,Z3889,Z473,Z473⟩,Z1186,(R u57 Z2080 57),(R (R Z2910 u116 116) u128 128)⟩,⟨⟨(R Z621 u5 5),(R (R Z4166 u60 60) u124 124),(R Z621 u5 5),(R Z621 u5 5)⟩,(R Z1362 u31 31),(R u37 Z2291 37),(R u64 Z3279 64)⟩,⟨Z805,Z1551,(R u57 Z2493 57),Z3491⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3570,(R u1 Z37 1),(R u1 Z37 1)⟩,Z864,(R u95 Z1603 95),(R Z2567 u58 58)⟩,⟨⟨(R u7 Z343 7),Z3776,(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z1070 u69 69),(R Z1870 u116 116),Z2786⟩,⟨⟨Z509,Z4008,Z509,Z509⟩,(R u84 Z1226 84),(R u110 Z2161 110),(R u57 Z3010 57)⟩,⟨Z695,Z1498,(R u110 Z2369 110),Z3337⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3616,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u84 Z902 84),Z1728,Z2616⟩,⟨⟨(R u65 Z415 65),Z3820,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1119,(R u110 (R u101 Z1936 101) 110),Z2807⟩,⟨⟨(R Z541 u67 67),Z4034,(R Z541 u67 67),(R Z541 u67 67)⟩,(R u121 Z1274 121),(R Z2222 u123 123),(R u121 Z3137 121)⟩,⟨(R u95 (R u71 Z751 71) 95),Z1515,Z2394,Z3397⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3663,(R u84 Z186 84),(R u84 Z186 84)⟩,(R u84 Z944 84),(R Z1761 u97 97),(R u37 Z2710 37)⟩,⟨⟨Z453,Z3868,Z453,Z453⟩,(R u71 Z1158 71),Z2054,(R Z2855 u103 103)⟩,⟨⟨Z587,(R (R Z4111 u60 60) u124 124),Z587,Z587⟩,Z1320,Z2256,(R Z3237 u31 31)⟩,⟨Z791,Z1537,(R u64 Z2443 64),Z3454⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3718,(R Z298 u69 69),(R Z298 u69 69)⟩,(R (R (R u84 Z1021 84) u92 92) u116 116),Z1841,Z2760⟩,⟨⟨Z479,Z3945,Z479,Z479⟩,Z1198,(R u121 Z2100 121),(R u57 Z2921 57)⟩,⟨Z631,(R Z1366 u31 31),(R u110 (R u101 Z2307 101) 110),Z3317⟩,⟨Z810,(R u95 Z1583 95),(R u121 Z2516 121),Z3505⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3577,(R u1 Z42 1),(R u1 Z42 1)⟩,Z881,(R u64 Z1619 64),Z2586⟩,⟨⟨(R u71 Z363 71),Z3783,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1076,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2792⟩,⟨⟨(R Z519 u3 3),Z4015,(R Z519 u3 3),(R Z519 u3 3)⟩,(R u57 Z1239 57),Z2193,(R u57 Z3014 57)⟩,⟨Z699,Z1503,(R u110 Z2373 110),Z3351⟩⟩,⟨⟨⟨Z154,Z3632,Z154,Z154⟩,(R u84 Z906 84),(R Z1735 u33 33),Z2633⟩,⟨⟨(R u65 Z427 65),Z3826,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1123,(R u110 (R u101 Z1940 101) 110),Z2824⟩,⟨⟨Z564,(R (R Z4062 u60 60) u124 124),Z564,Z564⟩,(R u121 Z1280 121),Z2227,(R u121 Z3144 121)⟩,⟨Z762,Z1519,(R Z2408 u39 39),Z3427⟩⟩,⟨⟨⟨Z259,Z3670,Z259,Z259⟩,(R u84 Z950 84),(R (R (R Z1787 u3 3) u33 33) u39 39),(R u101 Z2729 101)⟩,⟨⟨Z457,Z3876,Z457,Z457⟩,(R u71 Z1167 71),(R Z2058 u103 103),(R u64 Z2861 64)⟩,⟨⟨(R Z596 u92 92),(R (R Z4137 u60 60) u124 124),(R Z596 u92 92),(R Z596 u92 92)⟩,(R (R Z1337 u92 92) u122 122),Z2264,(R (R Z3258 u123 123) u128 128)⟩,⟨Z797,Z1541,(R u110 Z2463 110),Z3463⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z3724,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,Z1028,Z1845,Z2766⟩,⟨⟨Z483,(R (R Z3957 u60 60) u124 124),Z483,Z483⟩,Z1210,(R Z2112 u97 97),(R u57 Z2925 57)⟩,⟨(R Z649 u69 69),Z1381,(R u101 Z2317 101),Z3321⟩,⟨(R u1 Z827 1),(R u95 Z1588 95),(R u121 Z2529 121),Z3528⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3540,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,(R u65 Z845 65),(R u95 Z1594 95),Z2548⟩,⟨⟨Z334,Z3757,Z334,Z334⟩,(R Z1044 u5 5),Z1857,Z2772⟩,⟨⟨Z488,(R (R Z3977 u60 60) u124 124),Z488,Z488⟩,(R u84 Z1219 84),(R (R Z2142 u46 46) u58 58),(R u121 Z2939 121)⟩,⟨(R Z674 u46 46),Z1400,(R u110 Z2359 110),Z3327⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3591,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u84 Z891 84),(R (R Z1658 u92 92) u128 128),(R Z2592 u122 122)⟩,⟨⟨(R u71 Z369 71),Z3791,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1085,Z1905,Z2797⟩,⟨⟨Z526,Z4025,Z526,Z526⟩,(R u57 Z1250 57),Z2203,(R u57 Z3111 57)⟩,⟨(R u7 Z723 7),Z1508,(R u110 Z2380 110),Z3382⟩⟩,⟨⟨⟨Z178,Z3649,Z178,Z178⟩,Z917,Z1753,(R (R Z2645 u116 116) u123 123)⟩,⟨⟨Z443,Z3837,Z443,Z443⟩,Z1128,Z2028,Z2836⟩,⟨⟨Z571,Z4075,Z571,Z571⟩,Z1302,Z2236,(R u110 Z3194 110)⟩,⟨Z773,Z1530,Z2418,Z3439⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3707,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u84 Z999 84),(R (R (R Z1817 u67 67) u97 97) u103 103),(R u101 Z2742 101)⟩,⟨⟨Z469,Z3881,Z469,Z469⟩,(R u95 (R u71 Z1175 71) 95),(R u57 Z2070 57),(R (R Z2906 u116 116) u128 128)⟩,⟨⟨Z605,(R (R Z4159 u60 60) u124 124),Z605,Z605⟩,Z1349,(R Z2275 u124 124),(R u64 Z3273 64)⟩,⟨Z802,Z1546,(R Z2486 u128 128),Z3479⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3566,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,(R u65 Z853 65),(R u95 Z1600 95),Z2564⟩,⟨⟨(R u7 Z340 7),Z3763,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1053,(R Z1867 u116 116),Z2781⟩,⟨⟨Z497,Z4001,Z497,Z497⟩,Z1223,(R u110 Z2154 110),(R u121 Z2943 121)⟩,⟨(R u110 Z685 110),(R Z1469 u31 31),(R u110 Z2366 110),Z3333⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3613,(R u65 Z68 65),(R u65 Z68 65)⟩,Z897,Z1725,Z2604⟩,⟨⟨(R u1 Z389 1),Z3808,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1098,(R Z1931 u46 46),Z2803⟩,⟨⟨Z535,(R (R Z4031 u60 60) u124 124),Z535,Z535⟩,(R u121 Z1268 121),(R Z2219 u123 123),(R u57 Z3124 57)⟩,⟨(R u95 (R u71 Z745 71) 95),Z1512,Z2388,Z3388⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3656,(R u84 Z183 84),(R u84 Z183 84)⟩,Z935,Z1758,Z2653⟩,⟨⟨Z450,Z3854,Z450,Z450⟩,(R u7 Z1145 7),Z2049,Z2843⟩,⟨⟨Z577,Z4105,Z577,Z577⟩,(R Z1312 u58 58),Z2251,(R u64 Z3213 64)⟩,⟨Z785,Z1534,(R Z2432 u103 103),Z3446⟩⟩,⟨⟨⟨Z290,Z3713,Z290,Z290⟩,(R (R (R u84 Z1018 84) u92 92) u116 116),Z1834,Z2754⟩,⟨⟨Z476,Z3941,Z476,Z476⟩,Z1191,(R Z2086 u33 33),(R (R Z2911 u116 116) u128 128)⟩,⟨⟨(R Z625 u5 5),Z4167,(R Z625 u5 5),(R Z625 u5 5)⟩,(R Z1363 u31 31),(R u37 Z2294 37),(R u64 Z3280 64)⟩,⟨Z806,(R u95 Z1580 95),(R u57 Z2497 57),Z3500⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3572,(R u1 Z38 1),(R u1 Z38 1)⟩,Z869,(R u95 Z1604 95),Z2573⟩,⟨⟨Z360,Z3778,Z360,Z360⟩,(R Z1072 u69 69),(R u37 Z1875 37),Z2788⟩,⟨⟨Z512,Z4011,Z512,Z512⟩,(R u84 Z1227 84),(R Z2167 u122 122),(R u57 Z3011 57)⟩,⟨(R u110 Z696 110),Z1500,(R u110 Z2370 110),Z3338⟩⟩,⟨⟨⟨Z87,Z3617,Z87,Z87⟩,(R u84 Z903 84),Z1729,Z2618⟩,⟨⟨(R u65 Z418 65),Z3823,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1120,(R u101 Z1937 101),Z2811⟩,⟨⟨(R Z544 u67 67),(R (R Z4047 u60 60) u124 124),(R Z544 u67 67),(R Z544 u67 67)⟩,(R u121 Z1276 121),Z2223,(R u121 Z3138 121)⟩,⟨Z758,Z1516,Z2395,Z3401⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3665,(R u84 Z187 84),(R u84 Z187 84)⟩,(R u84 Z945 84),(R Z1763 u97 97),(R u37 Z2716 37)⟩,⟨⟨Z454,Z3873,Z454,Z454⟩,(R u71 Z1161 71),Z2055,(R Z2856 u103 103)⟩,⟨⟨(R Z593 u92 92),Z4112,(R Z593 u92 92),(R Z593 u92 92)⟩,Z1322,Z2258,(R u95 Z3252 95)⟩,⟨Z794,Z1538,(R u64 Z2445 64),Z3455⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3719,(R u7 Z304 7),(R u7 Z304 7)⟩,(R (R (R u84 Z1022 84) u92 92) u116 116),Z1842,Z2762⟩,⟨⟨Z480,Z3951,Z480,Z480⟩,Z1202,(R u121 Z2102 121),(R u57 Z2922 57)⟩,⟨Z635,(R Z1367 u31 31),(R u110 (R u101 Z2310 101) 110),Z3318⟩,⟨Z811,(R u95 Z1584 95),(R u121 Z2519 121),Z3519⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3578,(R u1 Z43 1),(R u1 Z43 1)⟩,Z882,(R u64 Z1626 64),(R (R Z2588 u116 116) u122 122)⟩,⟨⟨(R u71 Z365 71),Z3784,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1079,(R u101 Z1891 101),Z2793⟩,⟨⟨Z520,Z4017,Z520,Z520⟩,(R u57 Z1242 57),Z2194,(R u57 Z3015 57)⟩,⟨Z705,Z1504,(R u110 Z2374 110),Z3352⟩⟩,⟨⟨⟨Z156,Z3633,Z156,Z156⟩,Z907,(R Z1737 u33 33),Z2639⟩,⟨⟨(R u65 Z428 65),Z3827,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1124,(R u101 Z1941 101),(R Z2829 u39 39)⟩,⟨⟨Z567,Z4063,Z567,Z567⟩,Z1282,Z2228,(R u121 Z3149 121)⟩,⟨Z769,Z1520,Z2409,Z3432⟩⟩,⟨⟨⟨Z261,Z3674,Z261,Z261⟩,(R u84 Z952 84),(R (R (R Z1788 u3 3) u33 33) u39 39),(R u101 Z2732 101)⟩,⟨⟨Z458,Z3877,Z458,Z458⟩,(R u95 (R u71 Z1169 71) 95),(R Z2059 u103 103),Z2882⟩,⟨⟨(R Z597 u92 92),(R (R Z4144 u60 60) u124 124),(R Z597 u92 92),(R Z597 u92 92)⟩,(R (R Z1338 u92 92) u122 122),Z2267,(R u64 Z3266 64)⟩,⟨Z798,Z1542,Z2470,Z3465⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3752,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1032,Z1849,Z2768⟩,⟨⟨Z484,Z3961,Z484,Z484⟩,Z1212,Z2117,(R u57 Z2926 57)⟩,⟨(R Z651 u69 69),(R u95 Z1384 95),(R u101 Z2320 101),Z3322⟩,⟨(R u1 Z830 1),(R u95 Z1589 95),(R u121 Z2532 121),Z3530⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3545,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u65 Z847 65),(R u95 Z1595 95),Z2560⟩,⟨⟨(R u7 Z335 7),Z3759,(R u7 Z335 7),(R u7 Z335 7)⟩,(R Z1046 u5 5),Z1862,Z2773⟩,⟨⟨Z491,Z3978,Z491,Z491⟩,(R u84 Z1220 84),(R (R Z2143 u46 46) u58 58),(R u121 Z2940 121)⟩,⟨(R Z675 u46 46),Z1406,(R u110 Z2361 110),Z3328⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3593,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u84 Z892 84),Z1712,(R (R Z2593 u116 116) u122 122)⟩,⟨⟨(R u71 Z370 71),Z3792,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1092,(R u37 Z1911 37),Z2798⟩,⟨⟨Z529,Z4027,Z529,Z529⟩,(R u57 Z1251 57),Z2205,(R u57 Z3112 57)⟩,⟨(R Z728 u31 31),Z1509,Z2382,Z3384⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3652,(R u84 Z179 84),(R u84 Z179 84)⟩,Z928,Z1754,(R Z2646 u123 123)⟩,⟨⟨Z444,Z3839,Z444,Z444⟩,Z1129,Z2029,Z2837⟩,⟨⟨Z572,(R (R Z4076 u60 60) u124 124),Z572,Z572⟩,Z1309,Z2238,(R u110 Z3204 110)⟩,⟨Z774,Z1531,Z2420,Z3441⟩⟩,⟨⟨⟨Z284,Z3708,Z284,Z284⟩,(R u84 Z1002 84),Z1818,(R u101 Z2746 101)⟩,⟨⟨Z470,Z3882,Z470,Z470⟩,Z1182,(R u57 Z2074 57),(R (R Z2907 u116 116) u128 128)⟩,⟨⟨Z609,(R (R Z4162 u60 60) u124 124),Z609,Z609⟩,Z1355,Z2276,(R u64 Z3274 64)⟩,⟨Z803,Z1547,Z2488,Z3486⟩⟩⟩,⟨⟨⟨⟨Z35,Z3568,Z35,Z35⟩,(R u65 Z854 65),(R u95 Z1601 95),(R Z2565 u58 58)⟩,⟨⟨(R u7 Z341 7),Z3764,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1054,(R Z1868 u116 116),Z2783⟩,⟨⟨Z499,Z4002,Z499,Z499⟩,Z1224,(R u110 Z2156 110),(R u121 Z2944 121)⟩,⟨(R u110 Z688 110),(R Z1470 u31 31),(R u110 Z2367 110),Z3335⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3614,(R u65 Z69 65),(R u65 Z69 65)⟩,Z899,Z1726,Z2613⟩,⟨⟨(R u1 Z398 1),Z3809,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1102,(R u101 Z1932 101),Z2804⟩,⟨⟨Z538,Z4032,Z538,Z538⟩,(R u121 Z1270 121),(R Z2220 u123 123),(R u121 Z3132 121)⟩,⟨(R u95 (R u71 Z748 71) 95),Z1513,Z2389,Z3390⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3658,(R u84 Z184 84),(R u84 Z184 84)⟩,(R (R Z938 u3 3) u20 20),(R Z1759 u97 97),Z2659⟩,⟨⟨Z451,Z3861,Z451,Z451⟩,(R u7 Z1148 7),Z2051,Z2847⟩,⟨⟨Z581,Z4108,Z581,Z581⟩,(R Z1313 u58 58),Z2253,(R u64 Z3214 64)⟩,⟨Z788,Z1535,(R Z2434 u103 103),Z3449⟩⟩,⟨⟨⟨Z293,Z3715,Z293,Z293⟩,(R (R u84 Z1019 84) u116 116),Z1839,Z2757⟩,⟨⟨Z477,Z3942,Z477,Z477⟩,Z1196,(R u121 Z2093 121),(R u57 Z2919 57)⟩,⟨Z626,(R Z1364 u31 31),(R u37 Z2296 37),(R u64 Z3284 64)⟩,⟨Z807,(R u95 Z1581 95),(R u57 Z2499 57),Z3501⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3574,(R u1 Z39 1),(R u1 Z39 1)⟩,Z871,(R u95 Z1605 95),Z2574⟩,⟨⟨(R u71 Z361 71),Z3780,(R u71 Z361 71),(R u71 Z361 71)⟩,(R Z1073 u69 69),(R u37 Z1876 37),Z2790⟩,⟨⟨(R Z514 u3 3),Z4013,(R Z514 u3 3),(R Z514 u3 3)⟩,Z1228,Z2170,(R u57 Z3012 57)⟩,⟨(R u110 Z697 110),Z1501,(R u110 Z2371 110),Z3339⟩⟩,⟨⟨⟨Z141,Z3619,Z141,Z141⟩,(R u84 Z904 84),Z1730,Z2619⟩,⟨⟨(R u65 Z421 65),Z3824,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1121,(R u101 Z1938 101),Z2813⟩,⟨⟨(R Z545 u67 67),Z4050,(R Z545 u67 67),(R Z545 u67 67)⟩,(R u121 Z1277 121),Z2224,(R u121 Z3142 121)⟩,⟨Z759,Z1517,(R Z2404 u39 39),Z3424⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3666,(R Z189 u67 67),(R Z189 u67 67)⟩,(R u84 Z947 84),Z1765,(R u37 Z2720 37)⟩,⟨⟨Z455,Z3874,Z455,Z455⟩,(R u95 (R u71 Z1163 71) 95),Z2056,(R Z2858 u103 103)⟩,⟨⟨Z594,Z4134,Z594,Z594⟩,Z1331,Z2260,(R u95 Z3253 95)⟩,⟨Z795,Z1539,(R Z2457 u46 46),Z3456⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3721,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1023,Z1843,Z2764⟩,⟨⟨Z481,Z3954,Z481,Z481⟩,(R Z1205 u20 20),(R u121 Z2106 121),(R u57 Z2923 57)⟩,⟨Z644,(R u95 Z1378 95),(R u110 (R u101 Z2311 101) 110),Z3319⟩,⟨(R u1 Z817 1),(R u95 Z1585 95),(R u121 Z2523 121),Z3522⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3579,(R u1 Z45 1),(R u1 Z45 1)⟩,Z883,(R Z1627 u31 31),(R (R Z2589 u116 116) u122 122)⟩,⟨⟨(R u71 Z366 71),Z3786,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1080,(R u101 Z1892 101),Z2794⟩,⟨⟨Z522,Z4018,Z522,Z522⟩,(R u57 Z1244 57),Z2195,Z3105⟩,⟨(R u7 Z707 7),Z1505,(R u110 Z2375 110),Z3372⟩⟩,⟨⟨⟨Z159,Z3635,Z159,Z159⟩,Z908,Z1750,(R (R Z2641 u116 116) u123 123)⟩,⟨⟨Z436,Z3830,Z436,Z436⟩,Z1125,Z2011,(R Z2830 u39 39)⟩,⟨⟨Z568,Z4067,Z568,Z568⟩,Z1288,Z2230,(R u121 Z3150 121)⟩,⟨Z770,Z1527,Z2411,Z3433⟩⟩,⟨⟨⟨Z264,Z3675,Z264,Z264⟩,Z958,Z1799,(R u101 Z2734 101)⟩,⟨⟨Z459,Z3878,Z459,Z459⟩,(R u71 Z1171 71),(R Z2060 u103 103),Z2888⟩,⟨⟨(R Z598 u92 92),Z4147,(R Z598 u92 92),(R Z598 u92 92)⟩,(R Z1339 u122 122),(R Z2270 u124 124),(R u64 Z3267 64)⟩,⟨Z799,Z1543,(R u110 Z2472 110),Z3467⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3753,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1034,Z1851,Z2769⟩,⟨⟨Z485,Z3962,Z485,Z485⟩,(R u84 Z1213 84),(R (R Z2138 u46 46) u58 58),(R u57 Z2927 57)⟩,⟨Z652,(R (R Z1391 u92 92) u123 123),(R u101 Z2322 101),Z3323⟩,⟨Z833,(R u95 Z1590 95),(R Z2537 u97 97),Z3531⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2488235 ok2488235)
